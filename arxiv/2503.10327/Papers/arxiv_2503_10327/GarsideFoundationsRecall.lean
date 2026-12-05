module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Ferri, Youichi Shibukawa, "Structure
   groupoids of quiver-theoretic Yang–Baxter maps", arXiv:2503.10327,
   https://arxiv.org/abs/2503.10327, DOI: https://doi.org/10.1016/j.jalgebra.2025.10.045. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_10327/README.md.
-/

public import PaperLib.Algebra.Semiheap.Pointed
public import PaperLib.Combinatorics.Quiver.Tensor
public import PaperLib.CategoryTheory.Garside.Divisibility
public import PaperLib.CategoryTheory.Garside.Family
public import PaperLib.CategoryTheory.Garside.CyclicSystem
public import PaperLib.CategoryTheory.Garside.Complemented
public import PaperLib.CategoryTheory.Garside.LeftComplemented
public import PaperLib.CategoryTheory.Garside.StructureCategory
public import PaperLib.CategoryTheory.Garside.StructureCategoryGarside
public import PaperLib.CategoryTheory.Garside.RCCalculus

/-!
# Foundations of Quivers, Garside Categories, and Weak RC-Systems (Sections 2--3)

One-to-one recall inside `namespace Papers.arxiv_2503_10327` of the paper-independent
definitions, lemmas, and propositions from Sections 2 and 3 (and the pointed-heap correspondence of
Section 7.1) of Davide Ferri and Youichi Shibukawa, *Structure groupoids of quiver-theoretic
Yang--Baxter maps* (`arXiv:2503.10327`), which are formalized in general universe-polymorphic form
across `PaperLib.Combinatorics.Quiver.Tensor`, `PaperLib.CategoryTheory.Garside.*`, and
`PaperLib.Algebra.Semiheap.Pointed`.

## Source correspondence

* `main.tex` (`arXiv:2503.10327`):
  - Section 2.1:
    `QuiverPath`, `QuiverTensor`, `quiverTensorAssoc`, `quiverTensorPow`, `OppositeQuiver`.
  - Section 2.2: `LeftDiv`, `RightDiv`, `IsFactor`, `IsRightLcm`,
    `IsLeftLcm`, `HasCondRightLcms`, `HasCondLeftLcms`, `IsLeftCancellative`,
    `IsRightCancellative`, `IsCancellative`, `HasNoNontrivialIso`, `IsRightCompl`, `IsLeftCompl`,
    `IsAtom`, `RightIsoEquiv`, `LeftIsoEquiv`, `isRightLcm_rightIsoEquiv`,
    `isLeftLcm_leftIsoEquiv`.
  - Section 2.3: `PathCategory`, `HomRelQuotient`, `ElemStep`, `ElemStepN`,
    `quotient_functor_map_eq_iff_exists_elemStepN`, `HasNoEpsRel`,
    `hasNoNontrivialIso_quotient_of_hasNoEpsRel`, `PresentedGroupoid`, `FreeGroupoidCat`,
    `freeGroupoidCatEquivPresentedEmpty`, `freeGroupoidCat_singleObj_unit_nontrivial`.
  - Section 2.4: `IsLeftNoetherian`, `IsRightNoetherian`,
    `IsNoetherian`, `IsHomogeneousRel`, `isNoetherian_quotient_of_isHomogeneousRel`,
    `isAtom_quotient_iff_length_eq_one`.
  - Section 2.5: `RightComplFn`, `IsRightComplemented`,
    `IsShortRightComplemented`, `varthetaStar`, `varthetaStar_eq_of_spec`, `HasSharpCube`,
    `HasSharpArrowCube`, `hasSharpCube_of_hasSharpArrowCube`,
    `isLeftCancellative_quotient_of_isShortRightComplemented`,
    `hasUniqueCondRightLcms_quotient_of_isShortRightComplemented`,
    `isRightCompl_quotient_of_varthetaStar`, `LeftComplFn`, `IsLeftComplemented`,
    `IsShortLeftComplemented`, `varthetaStarLeft`, `varthetaStarLeft_eq_of_spec`,
    `HasSharpLeftCube`, `HasSharpLeftArrowCube`, `hasSharpLeftCube_of_hasSharpLeftArrowCube`,
    `isRightCancellative_quotient_of_isShortLeftComplemented`,
    `hasUniqueCondLeftLcms_quotient_of_isShortLeftComplemented`,
    `isLeftCompl_quotient_of_varthetaStarLeft`.
  - Section 2.6: `EnvGroupoid`, `toFreeGroupoidQuotient`, `ofFreeGroupoidQuotient`,
    `toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient`,
    `ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient`, `IsLeftOre`, `IsRightOre`, `IsOre`,
    `isLeftOre_iff_freeGroupoid`, `isRightOre_iff_freeGroupoid`.
  - Section 2.7: `sharpMorphism`, `IsGreedyPair`, `IsGreedyPath`,
    `IsNormalPath`, `IsGarsideFamily`, `rightLcmComplClosure`, `rightLcmClosure`,
    `isGarsideFamily_rightLcmComplClosure`, `rightLcmComplClosure_le`,
    `isGarsideFamily_rightLcmClosure`, `rightLcmClosure_le`, `IsPerfectGarsideFamily`,
    `isPerfectGarsideFamily_of_leftCompl`, `exists_leftCoprime_normal_freeGroupoid`.
  - Section 3.1:
    `IsWeakRC`, `IsLeftNondegenerateWeakRC`, `IsWeakCoRC`, `IsLeftNondegenerateWeakCoRC`,
    `IsWeakLC`, `IsWeakRLC`, `IsUnitFamily`, `IsUnitalWeakRC`.
  - Section 3.2: `UnitCompletion`, `unitCompletion_isWeakRC`,
    `unitCompletion_isWeakCoRC`.
  - Section 3.3: `pathsStar`, `pathsStar_isWeakRC`,
    `unitEquiv`, `equivalence_unitEquiv`, `unitEquiv_comp_left`, `unitEquiv_comp_right`,
    `WeakRCStructureCategory`.
  - Section 3.4:
    `HasUnitFreeStarCond`, `structureCategoryEquivUnitFreePres`,
    `hasQuadraticIsoperimetric_structPresWithUnitsRel`,
    `hasNoNontrivialIso_weakRCStructureCategory`, `isLeftCancellative_weakRCStructureCategory`,
    `hasUniqueCondRightLcms_weakRCStructureCategory`, `isNoetherian_weakRCStructureCategory`,
    `weakRCStructureCategory_isAtom_iff`, `isGarsideFamily_rightLcmClosure_nonUnitMorphism`,
    `rightLcmClosure_nonUnitMorphism_le`.
  - Section 7.1: `PointedHeap`, `groupEquivPointedHeap`,
    `commGroupEquivAbelianPointedHeap`.

## Formalization notes

None.
-/

public section

universe u v v₁ v₂ v₃

namespace Papers.arxiv_2503_10327

open CategoryTheory Quiver CategoryTheory.Garside

/-! ### Section 2.1: Quivers, Paths, and Tensor Products -/

/-- Paths in a quiver `V`. -/
public abbrev QuiverPath (V : Type u) [Quiver.{v} V] : V → V → Type max u v :=
  Quiver.Path

/-- Tensor product of two quivers over the same vertex set `V`. -/
public abbrev QuiverTensor {V : Type u} (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) :
    Quiver.{max u v₁ v₂} V :=
  Quiver.tensor Q₁ Q₂

/-- Associativity of quiver tensor products. -/
public abbrev quiverTensorAssoc {V : Type u}
    (Q₁ : Quiver.{v₁} V) (Q₂ : Quiver.{v₂} V) (Q₃ : Quiver.{v₃} V) :
    Quiver.FixedEquiv (Quiver.tensor (Quiver.tensor Q₁ Q₂) Q₃)
      (Quiver.tensor Q₁ (Quiver.tensor Q₂ Q₃)) :=
  Quiver.tensorAssoc Q₁ Q₂ Q₃

/-- Iterated tensor powers of a quiver. -/
public abbrev quiverTensorPow {V : Type u} (Q : Quiver.{v} V) : ℕ → Quiver.{max u v} V :=
  Quiver.tensorPow Q

/-- Opposite quiver `Vᵒᵖ`. -/
public abbrev OppositeQuiver (V : Type u) : Type u := Vᵒᵖ

/-! ### Section 2.2: Divisibility, Conditional LCMs, Complements, and Atoms -/

/-- Left divisibility `f ≼_L g` in a category. -/
public abbrev LeftDiv {C : Type u} [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Prop :=
  CategoryTheory.Garside.LeftDiv f g

/-- Right divisibility `f ≼_R g` in a category. -/
public abbrev RightDiv {C : Type u} [Category.{v} C] {X Y Z : C} (f : Y ⟶ Z) (g : X ⟶ Z) : Prop :=
  CategoryTheory.Garside.RightDiv f g

/-- Factor relation in a category. -/
public abbrev IsFactor {C : Type u} [Category.{v} C] {X Y A B : C}
    (f : X ⟶ Y) (g : A ⟶ B) : Prop :=
  CategoryTheory.Garside.IsFactor f g

/-- Right least common multiple predicate. -/
public abbrev IsRightLcm {C : Type u} [Category.{v} C] {X Y Z W : C}
    (f : X ⟶ Y) (g : X ⟶ Z) (m : X ⟶ W) : Prop :=
  CategoryTheory.Garside.IsRightLcm f g m

/-- Left least common multiple predicate. -/
public abbrev IsLeftLcm {C : Type u} [Category.{v} C] {X Y Z W : C}
    (f : Y ⟶ Z) (g : W ⟶ Z) (m : X ⟶ Z) : Prop :=
  CategoryTheory.Garside.IsLeftLcm f g m

/-- Categories admitting conditional right-LCMs. -/
public abbrev HasCondRightLcms (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.HasCondRightLcms C

/-- Categories admitting conditional left-LCMs. -/
public abbrev HasCondLeftLcms (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.HasCondLeftLcms C

/-- Left-cancellative categories. -/
public abbrev IsLeftCancellative (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsLeftCancellative C

/-- Right-cancellative categories. -/
public abbrev IsRightCancellative (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsRightCancellative C

/-- Two-sided cancellative categories. -/
public abbrev IsCancellative (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsCancellative C

/-- Categories with no nontrivial isomorphisms (`C^× = {id}`). -/
public abbrev HasNoNontrivialIso (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.HasNoNontrivialIso C

/-- Right complementation predicate `\label{complementationop}`. -/
public abbrev IsRightCompl {C : Type u} [Category.{v} C] {X Y Z W : C}
    (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) : Prop :=
  CategoryTheory.Garside.IsRightCompl f g h

/-- Left complementation predicate `\label{complementationop}`. -/
public abbrev IsLeftCompl {C : Type u} [Category.{v} C] {X Y Z W : C}
    (f : Y ⟶ Z) (g : W ⟶ Z) (h : X ⟶ Y) : Prop :=
  CategoryTheory.Garside.IsLeftCompl f g h

/-- Atoms of a category. -/
public abbrev IsAtom {C : Type u} [Category.{v} C] {X Y : C} (a : X ⟶ Y) : Prop :=
  CategoryTheory.Garside.IsAtom a

/-- Equivalence `=^×` up to right-invertible factors. -/
public abbrev RightIsoEquiv {C : Type u} [Category.{v} C] {X : C}
    (x y : Quiver.Star X) : Prop :=
  CategoryTheory.Garside.RightIsoEquiv x y

/-- Equivalence `^×=` up to left-invertible factors. -/
public abbrev LeftIsoEquiv {C : Type u} [Category.{v} C] {Z : C}
    (x y : Quiver.Costar Z) : Prop :=
  CategoryTheory.Garside.LeftIsoEquiv x y

/-- Uniqueness of right-LCMs up to `=^×`. -/
public theorem isRightLcm_rightIsoEquiv {C : Type u} [Category.{v} C]
    [CategoryTheory.Garside.IsLeftCancellative C] {X Y Z W₁ W₂ : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {m₁ : X ⟶ W₁} {m₂ : X ⟶ W₂}
    (h₁ : CategoryTheory.Garside.IsRightLcm f g m₁)
    (h₂ : CategoryTheory.Garside.IsRightLcm f g m₂) :
    CategoryTheory.Garside.RightIsoEquiv (Quiver.Star.mk m₁) (Quiver.Star.mk m₂) :=
  CategoryTheory.Garside.IsRightLcm.rightIsoEquiv h₁ h₂

/-- Uniqueness of left-LCMs up to `^×=`. -/
public theorem isLeftLcm_leftIsoEquiv {C : Type u} [Category.{v} C]
    [CategoryTheory.Garside.IsRightCancellative C] {X₁ X₂ Y Z W : C}
    {f : Y ⟶ Z} {g : W ⟶ Z} {m₁ : X₁ ⟶ Z} {m₂ : X₂ ⟶ Z}
    (h₁ : CategoryTheory.Garside.IsLeftLcm f g m₁)
    (h₂ : CategoryTheory.Garside.IsLeftLcm f g m₂) :
    CategoryTheory.Garside.LeftIsoEquiv (Quiver.Costar.mk m₁) (Quiver.Costar.mk m₂) :=
  CategoryTheory.Garside.IsLeftLcm.leftIsoEquiv h₁ h₂

/-! ### Section 2.3: Presented Categories and Presented Groupoids -/

/-- Free path category `Paths V` on a quiver/precategory `V`. -/
public abbrev PathCategory (V : Type u) : Type u :=
  CategoryTheory.Paths V

/-- Presented quotient category `⟨V | R⟩^+`. -/
public abbrev HomRelQuotient {C : Type u} [Category.{v} C] (R : HomRel C) : Type u :=
  CategoryTheory.Quotient R

/-- Single elementary rewrite step for a relation `R`. -/
public abbrev ElemStep {C : Type u} [Category.{v} C] (R : HomRel C) : HomRel C :=
  CategoryTheory.Garside.ElemStep R

/-- `n`-step elementary rewrite chain for `R`. -/
public abbrev ElemStepN {C : Type u} [Category.{v} C] (R : HomRel C) : ℕ → HomRel C :=
  CategoryTheory.Garside.ElemStepN R

/-- Characterization of congruence equality via finite chains of elementary rewrite steps. -/
public theorem quotient_functor_map_eq_iff_exists_elemStepN
    {C : Type u} [Category.{v} C] (R : HomRel C) {X Y : C} (p q : X ⟶ Y) :
    (CategoryTheory.Quotient.functor R).map p = (CategoryTheory.Quotient.functor R).map q ↔
      ∃ n : ℕ, CategoryTheory.Garside.ElemStepN R n p q :=
  CategoryTheory.Garside.Quotient.functor_map_eq_iff_exists_elemStepN R p q

/-- Absence of `ε`-relations (`R` never relates a length-`0` path to a positive-length path). -/
public abbrev HasNoEpsRel {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) : Prop :=
  CategoryTheory.Garside.HasNoEpsRel R

/-- Presentations without `ε`-relations have no nontrivial isomorphisms. -/
public theorem hasNoNontrivialIso_quotient_of_hasNoEpsRel
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    (hR : CategoryTheory.Garside.HasNoEpsRel R) :
    CategoryTheory.Garside.HasNoNontrivialIso (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.hasNoNontrivialIso_quotient_of_hasNoEpsRel hR

/-- Presented groupoid `⟨V | R⟩` (Section 2.3, preceding `\label{defin:free-groupoid}`). -/
public abbrev PresentedGroupoid {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) : Type u :=
  CategoryTheory.Garside.PresentedGroupoid R

/-- Free groupoid `Free(V) = ⟨V | ∅⟩` on a quiver `V`. -/
public abbrev FreeGroupoidCat (V : Type u) [Quiver.{v} V] : Type u :=
  Quiver.FreeGroupoid V

private lemma freeGroupoid_unit_nat_of_comp_eq {C : Type*} [Category C] {F : C ⥤ C}
    (hF : F = 𝟭 C) {X Y : C} (f : X ⟶ Y) (hX : X = F.obj X) (hY : Y = F.obj Y) :
    f ≫ eqToHom hY = eqToHom hX ≫ F.map f := by
  subst hF; simp

private lemma freeGroupoid_counit_nat_of_comp_eq {C : Type*} [Category C] {F : C ⥤ C}
    (hF : F = 𝟭 C) {X Y : C} (f : X ⟶ Y) (hX : F.obj X = X) (hY : F.obj Y = Y) :
    F.map f ≫ eqToHom hY = eqToHom hX ≫ f := by
  subst hF; simp

/-- Equivalence between `FreeGroupoidCat V` (`Free(V)`) and the presented groupoid
`⟨V | ∅⟩` with empty relation. -/
public noncomputable def freeGroupoidCatEquivPresentedEmpty
    (V : Type u) [Quiver.{v} V] :
    FreeGroupoidCat V ≌
      CategoryTheory.Garside.PresentedGroupoid (fun _ _ _ _ ↦ False : HomRel (Paths V)) := by
  let R : HomRel (Paths V) := fun _ _ _ _ ↦ False
  let F : FreeGroupoidCat V ⥤ CategoryTheory.Garside.PresentedGroupoid R :=
    Quiver.FreeGroupoid.lift (CategoryTheory.Garside.PresentedGroupoid.of R)
  let G : CategoryTheory.Garside.PresentedGroupoid R ⥤ FreeGroupoidCat V :=
    CategoryTheory.Garside.PresentedGroupoid.lift (Quiver.FreeGroupoid.of V)
      (fun _ _ _ _ h ↦ False.elim h)
  have hFG_spec :
      Quiver.FreeGroupoid.of V ⋙q (F ⋙ G).toPrefunctor = Quiver.FreeGroupoid.of V := by
    change (Quiver.FreeGroupoid.of V ⋙q F.toPrefunctor) ⋙q G.toPrefunctor =
      Quiver.FreeGroupoid.of V
    dsimp only [F, G]
    rw [Quiver.FreeGroupoid.lift_spec, CategoryTheory.Garside.PresentedGroupoid.lift_spec]
  have hFG : F ⋙ G = 𝟭 (FreeGroupoidCat V) := by
    rw [Quiver.FreeGroupoid.lift_unique (Quiver.FreeGroupoid.of V) (F ⋙ G) hFG_spec]
    exact (Quiver.FreeGroupoid.lift_unique (Quiver.FreeGroupoid.of V) (𝟭 _) rfl).symm
  have hGF_spec :
      CategoryTheory.Garside.PresentedGroupoid.of R ⋙q (G ⋙ F).toPrefunctor =
        CategoryTheory.Garside.PresentedGroupoid.of R := by
    change (CategoryTheory.Garside.PresentedGroupoid.of R ⋙q G.toPrefunctor) ⋙q
        F.toPrefunctor = CategoryTheory.Garside.PresentedGroupoid.of R
    dsimp only [F, G]
    rw [CategoryTheory.Garside.PresentedGroupoid.lift_spec, Quiver.FreeGroupoid.lift_spec]
  have hGF : G ⋙ F = 𝟭 (CategoryTheory.Garside.PresentedGroupoid R) := by
    rw [CategoryTheory.Garside.PresentedGroupoid.lift_unique
      (CategoryTheory.Garside.PresentedGroupoid.of R) (fun _ _ _ _ h ↦ False.elim h)
      (G ⋙ F) hGF_spec]
    exact (CategoryTheory.Garside.PresentedGroupoid.lift_unique
      (CategoryTheory.Garside.PresentedGroupoid.of R) (fun _ _ _ _ h ↦ False.elim h)
      (𝟭 _) rfl).symm
  exact CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun X ↦ eqToIso (Functor.congr_obj hFG X).symm) fun {X Y} f ↦ by
      simp only [Functor.id_map]
      exact freeGroupoid_unit_nat_of_comp_eq hFG f
        (Functor.congr_obj hFG X).symm (Functor.congr_obj hFG Y).symm)
    (NatIso.ofComponents (fun Y ↦ eqToIso (Functor.congr_obj hGF Y)) fun {X Y} f ↦ by
      simp only [Functor.id_map]
      exact freeGroupoid_counit_nat_of_comp_eq hGF f
        (Functor.congr_obj hGF X) (Functor.congr_obj hGF Y))

/-- Non-triviality of `FreeGroupoidCat (Quiver.SingleObj Unit)`: the image of the loop `()` is
not the identity morphism (unlike `CategoryTheory.FreeGroupoid (CategoryTheory.SingleObj Unit)`,
where every endomorphism is `𝟙 _`). -/
public theorem freeGroupoidCat_singleObj_unit_nontrivial :
    (Quiver.FreeGroupoid.of (Quiver.SingleObj Unit)).map
      (X := Quiver.SingleObj.star Unit) (Y := Quiver.SingleObj.star Unit) () ≠ 𝟙 _ := by
  let φ : Quiver.SingleObj Unit ⥤q CategoryTheory.SingleObj (Multiplicative ℤ) :=
    { obj := fun _ ↦ CategoryTheory.SingleObj.star (Multiplicative ℤ)
      map := fun _ ↦ Multiplicative.ofAdd (1 : ℤ) }
  intro h
  have hs := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec φ)
    (X := Quiver.SingleObj.star Unit) (Y := Quiver.SingleObj.star Unit) ()
  have hl : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) =
      (Quiver.FreeGroupoid.lift φ).map
        ((Quiver.FreeGroupoid.of (Quiver.SingleObj Unit)).map
          (X := Quiver.SingleObj.star Unit) (Y := Quiver.SingleObj.star Unit) ()) :=
    eq_of_heq ((heq_of_eq hs).symm.trans (Quiver.homOfEq_heq _ _ _))
  have hmap : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = 1 :=
    calc (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ)
        = (Quiver.FreeGroupoid.lift φ).map
            ((Quiver.FreeGroupoid.of (Quiver.SingleObj Unit)).map
              (X := Quiver.SingleObj.star Unit) (Y := Quiver.SingleObj.star Unit) ()) := hl
      _ = (Quiver.FreeGroupoid.lift φ).map (𝟙 _) :=
            congrArg (Quiver.FreeGroupoid.lift φ).map h
      _ = 𝟙 (CategoryTheory.SingleObj.star (Multiplicative ℤ)) :=
            (Quiver.FreeGroupoid.lift φ).map_id _
      _ = (1 : Multiplicative ℤ) :=
            CategoryTheory.SingleObj.id_as_one (Multiplicative ℤ) _
  have h10 : (1 : ℤ) = 0 := _root_.ofAdd_eq_one.mp hmap
  omega

/-! ### Section 2.4: Noetherianity and Homogeneous Presentations -/

/-- Left-Noetherian categories. -/
public abbrev IsLeftNoetherian (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsLeftNoetherian C

/-- Right-Noetherian categories. -/
public abbrev IsRightNoetherian (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsRightNoetherian C

/-- Two-sided Noetherian categories. -/
public abbrev IsNoetherian (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsNoetherian C

/-- Homogeneous presentation relations. -/
public abbrev IsHomogeneousRel {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) : Prop :=
  CategoryTheory.Garside.IsHomogeneousRel R

/-- Homogeneous presentations yield Noetherian categories. -/
public theorem isNoetherian_quotient_of_isHomogeneousRel
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    (hR : CategoryTheory.Garside.IsHomogeneousRel R) :
    CategoryTheory.Garside.IsNoetherian (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.isNoetherian_quotient_of_isHomogeneousRel hR

/-- In a homogeneous presentation, atoms are precisely length-`1` morphisms. -/
public theorem isAtom_quotient_iff_length_eq_one
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    (hR : CategoryTheory.Garside.IsHomogeneousRel R)
    {X Y : CategoryTheory.Quotient R} (f : X ⟶ Y) :
    CategoryTheory.Garside.IsAtom f ↔ CategoryTheory.Garside.quotientLength hR f = 1 :=
  CategoryTheory.Garside.isAtom_quotient_iff_length_eq_one hR f

/-! ### Section 2.5: Right- and Left-Complemented Presentations -/

/-- Syntactic right-complement map type. -/
public abbrev RightComplFn (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  CategoryTheory.Garside.RightComplFn V

/-- Right-complemented presentation predicate. -/
public abbrev IsRightComplemented {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) (θ : CategoryTheory.Garside.RightComplFn V) : Prop :=
  CategoryTheory.Garside.IsRightComplemented R θ

/-- Short right-complemented presentation predicate. -/
public abbrev IsShortRightComplemented {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) (θ : CategoryTheory.Garside.RightComplFn V) : Prop :=
  CategoryTheory.Garside.IsShortRightComplemented R θ

/-- Extension `ϑ*` of a syntactic right-complement map to paths. -/
public noncomputable abbrev varthetaStar {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.RightComplFn V) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) : Option (Σ d : V, Quiver.Path b d) :=
  CategoryTheory.Garside.varthetaStar θ p q

/-- Uniqueness of the partial extension `ϑ*`. -/
public theorem varthetaStar_eq_of_spec {V : Type u} [Quiver.{v} V]
    {θ : CategoryTheory.Garside.RightComplFn V}
    (hθ : CategoryTheory.Garside.IsShortRightComplMap θ)
    (F : ∀ ⦃a b c : V⦄, Quiver.Path a b → Quiver.Path a c → Option (Σ d : V, Quiver.Path b d))
    (hF_arrows : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), F x.toPath y.toPath = θ x y)
    (hF_nil_left : ∀ ⦃a c : V⦄ (q : Quiver.Path a c), F (.nil : Quiver.Path a a) q = some ⟨c, q⟩)
    (hF_nil_right : ∀ ⦃a b : V⦄ (p : Quiver.Path a b),
      F p (.nil : Quiver.Path a a) = some ⟨b, .nil⟩)
    (hF_comp_left : ∀ ⦃a b₁ b₂ c : V⦄
      (p : Quiver.Path a b₁) (q : Quiver.Path b₁ b₂) (r : Quiver.Path a c),
      F (p.comp q) r = (F p r).bind fun ⟨_, u₀⟩ ↦ F q u₀)
    (hF_comp_right_none : ∀ ⦃a b c d : V⦄
      (p : Quiver.Path a b) (q : Quiver.Path a c) (r : Quiver.Path c d),
      F p q = none → F p (q.comp r) = none)
    (hF_comp_right_some : ∀ ⦃a b c d e₀ : V⦄
      (p : Quiver.Path a b) (q : Quiver.Path a c) (r : Quiver.Path c d)
      {u₀ : Quiver.Path b e₀} {v₀ : Quiver.Path c e₀},
      F p q = some ⟨e₀, u₀⟩ → F q p = some ⟨e₀, v₀⟩ →
      F p (q.comp r) = (F v₀ r).map fun ⟨e, u₁⟩ ↦ ⟨e, u₀.comp u₁⟩)
    {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path a c) :
    F p q = CategoryTheory.Garside.varthetaStar θ p q :=
  CategoryTheory.Garside.varthetaStar_eq_of_spec hθ F hF_arrows hF_nil_left hF_nil_right
    hF_comp_left hF_comp_right_none hF_comp_right_some p q

/-- Sharp cube condition for `ϑ*`. -/
public abbrev HasSharpCube {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.RightComplFn V) : Prop :=
  CategoryTheory.Garside.HasSharpCube θ

/-- Sharp arrow-cube condition for a short right-complement map `θ`. -/
public abbrev HasSharpArrowCube {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.RightComplFn V) : Prop :=
  CategoryTheory.Garside.HasSharpArrowCube θ

/-- The sharp arrow-cube condition implies the sharp cube condition on all paths. -/
public theorem hasSharpCube_of_hasSharpArrowCube {V : Type u} [Quiver.{v} V]
    {θ : CategoryTheory.Garside.RightComplFn V}
    (hθ : CategoryTheory.Garside.IsShortRightComplMap θ)
    (harrow : CategoryTheory.Garside.HasSharpArrowCube θ) :
    CategoryTheory.Garside.HasSharpCube θ :=
  CategoryTheory.Garside.hasSharpCube_of_hasSharpArrowCube hθ harrow

/-- Left-cancellativity of short right-complemented presentations with sharp arrow-cube. -/
public theorem isLeftCancellative_quotient_of_isShortRightComplemented
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.RightComplFn V}
    (hR : CategoryTheory.Garside.IsShortRightComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpArrowCube θ) :
    CategoryTheory.Garside.IsLeftCancellative (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.isLeftCancellative_quotient_of_isShortRightComplemented hR hcube

/-- Unique conditional right-LCMs for short right-complemented presentations with sharp
arrow-cube. -/
public theorem hasUniqueCondRightLcms_quotient_of_isShortRightComplemented
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.RightComplFn V}
    (hR : CategoryTheory.Garside.IsShortRightComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpArrowCube θ) :
    CategoryTheory.Garside.HasUniqueCondRightLcms (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.hasUniqueCondRightLcms_quotient_of_isShortRightComplemented hR hcube

/-- Categorical right-complement formula `[p] \ᵣ [q] = [ϑ*(p, q)]`. -/
public theorem isRightCompl_quotient_of_varthetaStar
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.RightComplFn V}
    (hR : CategoryTheory.Garside.IsShortRightComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpArrowCube θ)
    {a b c d : V} (p : Quiver.Path a b) (q : Quiver.Path a c) {u : Quiver.Path b d}
    (hp : CategoryTheory.Garside.varthetaStar θ p q = some ⟨d, u⟩) :
    CategoryTheory.Garside.IsRightCompl
      ((CategoryTheory.Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      ((CategoryTheory.Quotient.functor R).map (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c))
      ((CategoryTheory.Quotient.functor R).map (u : (Paths.of V).obj b ⟶ (Paths.of V).obj d)) :=
  CategoryTheory.Garside.isRightCompl_quotient_of_varthetaStar hR hcube p q hp

/-- Syntactic left-complement map type. -/
public abbrev LeftComplFn (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  CategoryTheory.Garside.LeftComplFn V

/-- Left-complemented presentation predicate. -/
public abbrev IsLeftComplemented {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) (θ : CategoryTheory.Garside.LeftComplFn V) : Prop :=
  CategoryTheory.Garside.IsLeftComplemented R θ

/-- Short left-complemented presentation predicate. -/
public abbrev IsShortLeftComplemented {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) (θ : CategoryTheory.Garside.LeftComplFn V) : Prop :=
  CategoryTheory.Garside.IsShortLeftComplemented R θ

/-- Extension `ϑ*` of a syntactic left-complement map to paths. -/
public noncomputable abbrev varthetaStarLeft {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.LeftComplFn V) {a b c : V}
    (p : Quiver.Path b a) (q : Quiver.Path c a) : Option (Σ d : V, Quiver.Path d b) :=
  CategoryTheory.Garside.varthetaStarLeft θ p q

/-- Uniqueness of the dual partial extension. -/
public theorem varthetaStarLeft_eq_of_spec {V : Type u} [Quiver.{v} V]
    {θ : CategoryTheory.Garside.LeftComplFn V}
    (hθ : CategoryTheory.Garside.IsShortLeftComplMap θ)
    (F : ∀ ⦃a b c : V⦄, Quiver.Path b a → Quiver.Path c a → Option (Σ d : V, Quiver.Path d b))
    (hF_arrows : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), F x.toPath y.toPath = θ x y)
    (hF_nil_left : ∀ ⦃a c : V⦄ (q : Quiver.Path c a), F (.nil : Quiver.Path a a) q = some ⟨c, q⟩)
    (hF_nil_right : ∀ ⦃a b : V⦄ (p : Quiver.Path b a),
      F p (.nil : Quiver.Path a a) = some ⟨b, .nil⟩)
    (hF_comp_right : ∀ ⦃a b₁ b₂ c : V⦄
      (p : Quiver.Path b₁ b₂) (q : Quiver.Path b₂ a) (r : Quiver.Path c a),
      F (p.comp q) r = (F q r).bind fun ⟨_, u₀⟩ ↦ F p u₀)
    (hF_comp_left_none : ∀ ⦃a b c d : V⦄
      (p : Quiver.Path b a) (q : Quiver.Path d c) (r : Quiver.Path c a),
      F p r = none → F p (q.comp r) = none)
    (hF_comp_left_some : ∀ ⦃a b c d e₀ : V⦄
      (p : Quiver.Path b a) (q : Quiver.Path d c) (r : Quiver.Path c a)
      {u₀ : Quiver.Path e₀ b} {v₀ : Quiver.Path e₀ c},
      F p r = some ⟨e₀, u₀⟩ → F r p = some ⟨e₀, v₀⟩ →
      F p (q.comp r) = (F v₀ q).map fun ⟨e, u₁⟩ ↦ ⟨e, u₁.comp u₀⟩)
    {a b c : V} (p : Quiver.Path b a) (q : Quiver.Path c a) :
    F p q = CategoryTheory.Garside.varthetaStarLeft θ p q :=
  CategoryTheory.Garside.varthetaStarLeft_eq_of_spec hθ F hF_arrows hF_nil_left hF_nil_right
    hF_comp_right hF_comp_left_none hF_comp_left_some p q

/-- Sharp left cube condition. -/
public abbrev HasSharpLeftCube {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.LeftComplFn V) : Prop :=
  CategoryTheory.Garside.HasSharpLeftCube θ

/-- Sharp left arrow-cube condition. -/
public abbrev HasSharpLeftArrowCube {V : Type u} [Quiver.{v} V]
    (θ : CategoryTheory.Garside.LeftComplFn V) : Prop :=
  CategoryTheory.Garside.HasSharpLeftArrowCube θ

/-- Sharp left arrow-cube implies sharp left cube. -/
public theorem hasSharpLeftCube_of_hasSharpLeftArrowCube {V : Type u} [Quiver.{v} V]
    {θ : CategoryTheory.Garside.LeftComplFn V}
    (hθ : CategoryTheory.Garside.IsShortLeftComplMap θ)
    (harrow : CategoryTheory.Garside.HasSharpLeftArrowCube θ) :
    CategoryTheory.Garside.HasSharpLeftCube θ :=
  CategoryTheory.Garside.hasSharpLeftCube_of_hasSharpLeftArrowCube hθ harrow

/-- Right-cancellativity of short left-complemented presentations with sharp left arrow-cube. -/
public theorem isRightCancellative_quotient_of_isShortLeftComplemented
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.LeftComplFn V}
    (hR : CategoryTheory.Garside.IsShortLeftComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpLeftArrowCube θ) :
    CategoryTheory.Garside.IsRightCancellative (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.isRightCancellative_quotient_of_isShortLeftComplemented hR hcube

/-- Unique conditional left-LCMs for short left-complemented presentations with sharp left
arrow-cube. -/
public theorem hasUniqueCondLeftLcms_quotient_of_isShortLeftComplemented
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.LeftComplFn V}
    (hR : CategoryTheory.Garside.IsShortLeftComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpLeftArrowCube θ) :
    CategoryTheory.Garside.HasUniqueCondLeftLcms (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.hasUniqueCondLeftLcms_quotient_of_isShortLeftComplemented hR hcube

/-- Categorical left-complement formula `[p] \ₗ [q]`. -/
public theorem isLeftCompl_quotient_of_varthetaStarLeft
    {V : Type u} [Quiver.{v} V] {R : HomRel (Paths V)}
    {θ : CategoryTheory.Garside.LeftComplFn V}
    (hR : CategoryTheory.Garside.IsShortLeftComplemented R θ)
    (hcube : CategoryTheory.Garside.HasSharpLeftArrowCube θ)
    {a b c d : V} (p : Quiver.Path b a) (q : Quiver.Path c a) {u : Quiver.Path d b}
    (hp : CategoryTheory.Garside.varthetaStarLeft θ p q = some ⟨d, u⟩) :
    CategoryTheory.Garside.IsLeftCompl
      ((CategoryTheory.Quotient.functor R).map (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a))
      ((CategoryTheory.Quotient.functor R).map (q : (Paths.of V).obj c ⟶ (Paths.of V).obj a))
      ((CategoryTheory.Quotient.functor R).map (u : (Paths.of V).obj d ⟶ (Paths.of V).obj b)) :=
  CategoryTheory.Garside.isLeftCompl_quotient_of_varthetaStarLeft hR hcube p q hp

/-! ### Section 2.6: Enveloping Groupoids and the Ore Criterion -/

/-- Enveloping groupoid `Env(C)` of a category `C` (Section 2.6). -/
public abbrev EnvGroupoid (C : Type u) [Category.{v} C] : Type u :=
  CategoryTheory.FreeGroupoid C

/-- Functor `⟨V | R⟩ → FreeGroupoid(⟨V | R⟩^+)`. -/
public noncomputable abbrev toFreeGroupoidQuotient {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) :
    CategoryTheory.Garside.PresentedGroupoid R ⥤ FreeGroupoid (CategoryTheory.Quotient R) :=
  CategoryTheory.Garside.PresentedGroupoid.toFreeGroupoidQuotient R

/-- Functor `FreeGroupoid(⟨V | R⟩^+) → ⟨V | R⟩`. -/
public noncomputable abbrev ofFreeGroupoidQuotient {V : Type u} [Quiver.{v} V]
    (R : HomRel (Paths V)) :
    FreeGroupoid (CategoryTheory.Quotient R) ⥤ CategoryTheory.Garside.PresentedGroupoid R :=
  CategoryTheory.Garside.PresentedGroupoid.ofFreeGroupoidQuotient R

/-- Left inverse identity for `Env(⟨V | R⟩^+) ≅ ⟨V | R⟩`. -/
public theorem toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient
    {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) :
    CategoryTheory.Garside.PresentedGroupoid.toFreeGroupoidQuotient R ⋙
      CategoryTheory.Garside.PresentedGroupoid.ofFreeGroupoidQuotient R =
      𝟭 (CategoryTheory.Garside.PresentedGroupoid R) :=
  CategoryTheory.Garside.PresentedGroupoid.toFreeGroupoidQuotient_comp_ofFreeGroupoidQuotient R

/-- Right inverse identity for `Env(⟨V | R⟩^+) ≅ ⟨V | R⟩`. -/
public theorem ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient
    {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V)) :
    CategoryTheory.Garside.PresentedGroupoid.ofFreeGroupoidQuotient R ⋙
      CategoryTheory.Garside.PresentedGroupoid.toFreeGroupoidQuotient R =
      𝟭 (FreeGroupoid (CategoryTheory.Quotient R)) :=
  CategoryTheory.Garside.PresentedGroupoid.ofFreeGroupoidQuotient_comp_toFreeGroupoidQuotient R

/-- Left-Ore category class. -/
public abbrev IsLeftOre (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsLeftOre C

/-- Right-Ore category class. -/
public abbrev IsRightOre (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsRightOre C

/-- Two-sided Ore category class. -/
public abbrev IsOre (C : Type u) [Category.{v} C] : Prop :=
  CategoryTheory.Garside.IsOre C

/-- Left-Ore equivalence with faithful embedding and left-fraction normal forms in
`FreeGroupoid`. -/
public theorem isLeftOre_iff_freeGroupoid (C : Type u) [Category.{v} C] :
    CategoryTheory.Garside.IsLeftOre C ↔
      (CategoryTheory.FreeGroupoid.of C).Faithful ∧
        ∀ ⦃X Y : C⦄ (f : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y),
          ∃ (W : C) (s : W ⟶ X) (t : W ⟶ Y),
            f = inv (FreeGroupoid.homMk s) ≫ FreeGroupoid.homMk t :=
  CategoryTheory.Garside.isLeftOre_iff_freeGroupoid

/-- Right-Ore equivalence with faithful embedding and right-fraction normal forms in
`FreeGroupoid`. -/
public theorem isRightOre_iff_freeGroupoid (C : Type u) [Category.{v} C] :
    CategoryTheory.Garside.IsRightOre C ↔
      (CategoryTheory.FreeGroupoid.of C).Faithful ∧
        ∀ ⦃X Y : C⦄ (f : FreeGroupoid.mk X ⟶ FreeGroupoid.mk Y),
          ∃ (W : C) (t : X ⟶ W) (s : Y ⟶ W),
            f = FreeGroupoid.homMk t ≫ inv (FreeGroupoid.homMk s) :=
  CategoryTheory.Garside.isRightOre_iff_freeGroupoid

/-! ### Section 2.7: Garside Families -/

/-- Right-invertible closure `S^#` of a subfamily `S`. -/
public abbrev sharpMorphism {C : Type u} [Category.{v} C] (S : MorphismProperty C) :
    MorphismProperty C :=
  CategoryTheory.Garside.sharp S

/-- `S`-greedy pairs of composable morphisms. -/
public abbrev IsGreedyPair {C : Type u} [Category.{v} C] (S : MorphismProperty C)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  CategoryTheory.Garside.IsGreedyPair S f g

/-- `S`-greedy paths in a category. -/
public abbrev IsGreedyPath {C : Type u} [Category.{v} C] (S : MorphismProperty C)
    {X Y : C} (p : Quiver.Path X Y) : Prop :=
  CategoryTheory.Garside.IsGreedyPath S p

/-- `S`-normal paths in a category. -/
public abbrev IsNormalPath {C : Type u} [Category.{v} C] (S : MorphismProperty C)
    {X Y : C} (p : Quiver.Path X Y) : Prop :=
  CategoryTheory.Garside.IsNormalPath S p

/-- Garside family predicate. -/
public abbrev IsGarsideFamily {C : Type u} [Category.{v} C] (S : MorphismProperty C) : Prop :=
  CategoryTheory.Garside.IsGarsideFamily S

/-- Smallest subfamily containing `S`, identities, and closed under right-LCMs and right
complements. -/
public abbrev rightLcmComplClosure {C : Type u} [Category.{v} C] (S : MorphismProperty C) :
    MorphismProperty C :=
  CategoryTheory.Garside.rightLcmComplClosure S

/-- Smallest subfamily containing `S`, identities, and closed under right-LCMs. -/
public abbrev rightLcmClosure {C : Type u} [Category.{v} C] (S : MorphismProperty C) :
    MorphismProperty C :=
  CategoryTheory.Garside.rightLcmClosure S

/-- `rightLcmComplClosure S` is a Garside family. -/
public theorem isGarsideFamily_rightLcmComplClosure (C : Type u) [Category.{v} C]
    [CategoryTheory.Garside.IsLeftCancellative C]
    [CategoryTheory.Garside.IsRightNoetherian C]
    [CategoryTheory.Garside.HasUniqueCondRightLcms C]
    {S : MorphismProperty C} (hgen : CategoryTheory.Garside.IsGenerating S) :
    CategoryTheory.Garside.IsGarsideFamily (CategoryTheory.Garside.rightLcmComplClosure S) :=
  CategoryTheory.Garside.isGarsideFamily_rightLcmComplClosure hgen

/-- `rightLcmComplClosure S` is the smallest right-iso-closed Garside family containing `S` and
identities. -/
public theorem rightLcmComplClosure_le {C : Type u} [Category.{v} C]
    [CategoryTheory.Garside.IsLeftCancellative C]
    {S G : MorphismProperty C}
    (hG : CategoryTheory.Garside.IsGarsideFamily G)
    (hGiso : CategoryTheory.Garside.IsRightIsoClosed G)
    (hSG : S ≤ G) (hGid : ∀ X : C, G (𝟙 X)) :
    CategoryTheory.Garside.rightLcmComplClosure S ≤ G :=
  CategoryTheory.Garside.rightLcmComplClosure_le hG hGiso hSG hGid

/-- When `S ∪ C^×` is closed under right complements, `rightLcmClosure S` is a Garside family. -/
public theorem isGarsideFamily_rightLcmClosure (C : Type u) [Category.{v} C]
    [CategoryTheory.Garside.IsLeftCancellative C]
    [CategoryTheory.Garside.IsRightNoetherian C]
    [CategoryTheory.Garside.HasUniqueCondRightLcms C]
    {S : MorphismProperty C} (hgen : CategoryTheory.Garside.IsGenerating S)
    (hS : ∀ ⦃X Y Z W : C⦄ (x : X ⟶ Y) (y : X ⟶ Z) (h : Y ⟶ W),
      S x → S y → CategoryTheory.Garside.IsRightCompl x y h → IsIso h ∨ S h) :
    CategoryTheory.Garside.IsGarsideFamily (CategoryTheory.Garside.rightLcmClosure S) :=
  CategoryTheory.Garside.isGarsideFamily_rightLcmClosure hgen hS

/-- `rightLcmClosure S` is the smallest right-iso-closed Garside family containing `S` and
identities. -/
public theorem rightLcmClosure_le {C : Type u} [Category.{v} C]
    [CategoryTheory.Garside.IsLeftCancellative C]
    {S G : MorphismProperty C}
    (hG : CategoryTheory.Garside.IsGarsideFamily G)
    (hGiso : CategoryTheory.Garside.IsRightIsoClosed G)
    (hSG : S ≤ G) (hGid : ∀ X : C, G (𝟙 X)) :
    CategoryTheory.Garside.rightLcmClosure S ≤ G :=
  CategoryTheory.Garside.rightLcmClosure_le hG hGiso hSG hGid

/-! ### Section 3.1: Weak RC-, co-RC-, LC-, and RLC-Systems and Unit Families -/

/-- Weak RC-system typeclass. -/
public abbrev IsWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop :=
  CategoryTheory.Garside.IsWeakRC star

/-- Left-non-degenerate weak RC-system typeclass. -/
public abbrev IsLeftNondegenerateWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) : Prop :=
  CategoryTheory.Garside.IsLeftNondegenerateWeakRC star

/-- Weak co-RC-system typeclass. -/
public abbrev IsWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) : Prop :=
  CategoryTheory.Garside.IsWeakCoRC bullet

/-- Left-non-degenerate weak co-RC-system typeclass. -/
public abbrev IsLeftNondegenerateWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a)) : Prop :=
  CategoryTheory.Garside.IsLeftNondegenerateWeakCoRC bullet

/-- Weak LC-system typeclass. -/
public abbrev IsWeakLC {V : Type u} [Quiver.{v} V]
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) : Prop :=
  CategoryTheory.Garside.IsWeakLC lstar

/-- Weak RLC-system typeclass. -/
public abbrev IsWeakRLC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (lstar : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar b)) : Prop :=
  CategoryTheory.Garside.IsWeakRLC star lstar

/-- Unit family structure for a weak RC-system. -/
public abbrev IsUnitFamily {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop :=
  CategoryTheory.Garside.IsUnitFamily star ε

/-- Unital weak RC-system structure. -/
public abbrev IsUnitalWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop :=
  CategoryTheory.Garside.IsUnitalWeakRC star ε

/-! ### Section 3.2: Unit Completions -/

/-- Unit completion quiver `Q̂`. -/
public abbrev UnitCompletion (V : Type u) : Type u :=
  CategoryTheory.Garside.UnitCompletion V

/-- Unit completion of a left-non-degenerate weak RC-system is a weak RC-system. -/
public theorem unitCompletion_isWeakRC {V : Type u} [Quiver.{v} V]
    (star₀ : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star₀]
    [CategoryTheory.Garside.IsLeftInjectiveWeakRC star₀] :
    CategoryTheory.Garside.IsWeakRC (CategoryTheory.Garside.UnitCompletion.star star₀) :=
  inferInstance

/-- Unit completion of a left-non-degenerate weak co-RC-system is a weak co-RC-system. -/
public theorem unitCompletion_isWeakCoRC {V : Type u} [Quiver.{v} V]
    (bullet₀ : ∀ ⦃a b c : V⦄, (a ⟶ c) → (b ⟶ c) → Option (Quiver.Costar a))
    [CategoryTheory.Garside.IsWeakCoRC bullet₀]
    [CategoryTheory.Garside.IsLeftInjectiveWeakCoRC bullet₀] :
    CategoryTheory.Garside.IsWeakCoRC (CategoryTheory.Garside.UnitCompletion.bullet bullet₀) :=
  inferInstance

/-! ### Section 3.3: Structure Category of a Unital Weak RC-System -/

/-- Extension of `star` to paths `Path(Q)`. -/
public abbrev pathsStar {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] :
    ∀ ⦃a b c : Paths V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b) :=
  CategoryTheory.Garside.pathsStar star

/-- `(Path(Q), star)` is a weak RC-system (`main.tex:807`). -/
public theorem pathsStar_isWeakRC {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] :
    CategoryTheory.Garside.IsWeakRC (CategoryTheory.Garside.pathsStar star) :=
  inferInstance

/-- Unit equivalence `≡` on paths (`main.tex:816`). -/
public abbrev unitEquiv {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] (ε : ∀ a : V, a ⟶ a)
    {a b : V} (p q : Quiver.Path a b) : Prop :=
  CategoryTheory.Garside.unitEquiv star ε p q

/-- `unitEquiv` is an equivalence relation (`main.tex:816`). -/
public theorem equivalence_unitEquiv {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε) (a b : V) :
    _root_.Equivalence (@CategoryTheory.Garside.unitEquiv V _ star _ ε a b) :=
  CategoryTheory.Garside.equivalence_unitEquiv star hU a b

/-- Left congruence of `unitEquiv` under path composition (`main.tex:816`). -/
public theorem unitEquiv_comp_left {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε) {a b c : V}
    (r : Quiver.Path c a) {p₁ p₂ : Quiver.Path a b}
    (h : CategoryTheory.Garside.unitEquiv star ε p₁ p₂) :
    CategoryTheory.Garside.unitEquiv star ε (r.comp p₁) (r.comp p₂) :=
  CategoryTheory.Garside.unitEquiv_comp_left star hU r h

/-- Right congruence of `unitEquiv` under path composition (`main.tex:816`). -/
public theorem unitEquiv_comp_right {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε) {a b c : V}
    (s : Quiver.Path b c) {p₁ p₂ : Quiver.Path a b}
    (h : CategoryTheory.Garside.unitEquiv star ε p₁ p₂) :
    CategoryTheory.Garside.unitEquiv star ε (p₁.comp s) (p₂.comp s) :=
  CategoryTheory.Garside.unitEquiv_comp_right star hU s h

/-- Structure category `C(Q)` of a unital weak RC-system. -/
public abbrev WeakRCStructureCategory {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] (ε : ∀ a : V, a ⟶ a) : Type u :=
  CategoryTheory.Garside.StructureCategory star ε

/-! ### Section 3.4: When `C(Q)` is Garside -/

/-- Unit-free star condition `\label{eqn:add_cond}`. -/
public abbrev HasUnitFreeStarCond {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop :=
  CategoryTheory.Garside.HasUnitFreeStarCond star ε

/-- Equivalence `C(Q) ≃ ⟨Q* | R*⟩^+`. -/
public noncomputable abbrev structureCategoryEquivUnitFreePres {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.StructureCategory star ε ≌
      CategoryTheory.Quotient (CategoryTheory.Garside.unitFreeStructRel star hUF) :=
  CategoryTheory.Garside.structureCategoryEquivUnitFreePres star hU hUF

/-- Quadratic isoperimetric bound on `StructPresWithUnitsRel`. -/
public theorem hasQuadraticIsoperimetric_structPresWithUnitsRel
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε) :
    CategoryTheory.Garside.HasQuadraticIsoperimetric
      (CategoryTheory.Garside.StructPresWithUnitsRel star ε) :=
  CategoryTheory.Garside.hasQuadraticIsoperimetric_structPresWithUnitsRel star hU

/-- `C(Q)` has no nontrivial isomorphisms under `\label{eqn:add_cond}`. -/
public theorem hasNoNontrivialIso_weakRCStructureCategory
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.HasNoNontrivialIso (CategoryTheory.Garside.StructureCategory star ε) :=
  CategoryTheory.Garside.hasNoNontrivialIso_structureCategory star hU hUF

/-- `C(Q)` is left-cancellative under `\label{eqn:add_cond}`. -/
public theorem isLeftCancellative_weakRCStructureCategory
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.IsLeftCancellative (CategoryTheory.Garside.StructureCategory star ε) :=
  CategoryTheory.Garside.isLeftCancellative_structureCategory star hU hUF

/-- `C(Q)` admits unique conditional right-LCMs under `\label{eqn:add_cond}`. -/
public theorem hasUniqueCondRightLcms_weakRCStructureCategory
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.HasUniqueCondRightLcms
      (CategoryTheory.Garside.StructureCategory star ε) :=
  CategoryTheory.Garside.hasUniqueCondRightLcms_structureCategory star hU hUF

/-- `C(Q)` is Noetherian under `\label{eqn:add_cond}`. -/
public theorem isNoetherian_weakRCStructureCategory
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.IsNoetherian (CategoryTheory.Garside.StructureCategory star ε) :=
  CategoryTheory.Garside.isNoetherian_structureCategory star hU hUF

/-- Atoms of `C(Q)` coincide with images of `Q*`. -/
public theorem weakRCStructureCategory_isAtom_iff
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε)
    {X Y : CategoryTheory.Garside.StructureCategory star ε} (f : X ⟶ Y) :
    CategoryTheory.Garside.IsAtom f ↔
      ∃ (x : X.vert ⟶ Y.vert), ¬ CategoryTheory.Garside.IsUnitEdge ε x ∧
        (CategoryTheory.Garside.StructureCategory.iota star ε).map x = f :=
  CategoryTheory.Garside.StructureCategory.isAtom_iff star hU hUF f

/-- Right-LCM closure of `Q*` is a Garside family in `C(Q)`. -/
public theorem isGarsideFamily_rightLcmClosure_nonUnitMorphism
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε) :
    CategoryTheory.Garside.IsGarsideFamily
      (CategoryTheory.Garside.rightLcmClosure
        (CategoryTheory.Garside.NonUnitMorphism star ε)) :=
  CategoryTheory.Garside.isGarsideFamily_rightLcmClosure_nonUnitMorphism star hU hUF

/-- Minimality of the Garside family `rightLcmClosure (NonUnitMorphism star ε)` in `C(Q)`. -/
public theorem rightLcmClosure_nonUnitMorphism_le
    {V : Type u} [Quiver.{v} V]
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [CategoryTheory.Garside.IsWeakRC star] {ε : ∀ a : V, a ⟶ a}
    (hU : CategoryTheory.Garside.IsUnitFamily star ε)
    (hUF : CategoryTheory.Garside.HasUnitFreeStarCond star ε)
    {G : MorphismProperty (CategoryTheory.Garside.StructureCategory star ε)}
    (hG : CategoryTheory.Garside.IsGarsideFamily G)
    (hSG : CategoryTheory.Garside.NonUnitMorphism star ε ≤ G)
    (hGid : ∀ X : CategoryTheory.Garside.StructureCategory star ε, G (𝟙 X)) :
    CategoryTheory.Garside.rightLcmClosure
      (CategoryTheory.Garside.NonUnitMorphism star ε) ≤ G :=
  CategoryTheory.Garside.rightLcmClosure_nonUnitMorphism_le star hU hUF hG hSG hGid

/-! ### Section 7.1: Pointed Heaps and Groups -/

/-- Pointed heap class. -/
public abbrev PointedHeap (H : Type*) : Type _ :=
  Heap.PointedHeap H

/-- Equivalence between group structures and pointed heap structures on a set. -/
public abbrev groupEquivPointedHeap (H : Type*) : Group H ≃ Heap.PointedHeap H :=
  Heap.groupEquivPointedHeap H

/-- Equivalence between abelian group structures and abelian pointed heap structures on a set. -/
public abbrev commGroupEquivAbelianPointedHeap (H : Type*) :
    CommGroup H ≃ { P : Heap.PointedHeap H // @_root_.Semiheap.IsAbelian H P.toTernar } :=
  Heap.commGroupEquivAbelianPointedHeap H

end Papers.arxiv_2503_10327
