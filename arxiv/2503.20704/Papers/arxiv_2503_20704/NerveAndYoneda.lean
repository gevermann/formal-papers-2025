module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, Emily Riehl, "Formalizing
   colimits in Cat", arXiv:2503.20704, https://arxiv.org/abs/2503.20704. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.SingleObj

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Nerve, Yoneda Adjunction, 2-Coskeletality, and Strict Segal Simplicial Sets

Formalization of the foundational nerve, Yoneda extension, `2`-coskeletality, and strict Segal
results from Sections 1, 2.1, and 3.5 of Mario Carneiro and Emily Riehl's *"Formalizing colimits
in Cat"* (`arXiv:2503.20704`), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Low-dimensional simplices of the nerve: `nerveObjectsEquiv`, `nerveObjectsEquiv_def`,
  `nerveArrowsEquiv`, `nerveArrowsEquiv_def`, `ComposablePair`, `nerveComposablePairsEquiv`,
  `nerveComposablePairsEquiv_symm_apply`, `nerve_δ₂_symm_composablePair`,
  `nerve_δ₀_symm_composablePair`, `nerve_δ₁_symm_composablePair`, `finThreeSamplePair`,
  `finThreeSamplePair_faces`, `singleObjNatSamplePair`, `singleObjNatSamplePair_comp`.
* Yoneda adjunctions and restricted Yoneda identification with the nerve:
  `yonedaAdjunctionOfLeftKanExtension`, `hasPointwiseLeftKanExtension_of_hasColimits`,
  `yonedaAdjunctionOfHasColimits`, `restrictedYonedaSimplexToCatIsoNerve`,
  `restrictedYonedaToCatIsoNerve`.
* Skeletal/coskeletal adjunctions and `2`-coskeletality of the nerve:
  `skTruncationAdjunction`, `truncationCoskAdjunction`, `sk_fullyFaithful`, `cosk_fullyFaithful`,
  `sSetSk₂Adj`, `sSetCosk₂Adj`, `nerveFunctor₂`, `upsilonNatTrans`, `nerveCosk₂Iso`,
  `nerveCosk₂Iso_hom_eq_upsilon`, `isCoskeletal_iff_isIso_coskAdj_unit`, `nerve_isCoskeletal`.
* Pointwise right Kan extensions and the strict Segal nerve characterization:
  `isCoskeletal_two_iff_isRightKanExtension`, `isCoskeletal_two_iff_forall_isLimit`,
  `strictSegal_isPointwiseRightKanExtension`, `strictSegal_isCoskeletal`, `strictSegal_tfae`,
  `strictSegal_iff_exists_iso_nerve`, `isoNerveHoFunctorOfIsStrictSegal`,
  `isStrictSegal_iff_isIso_nerveAdjunction_unit`, `nerve_strictSegal`,
  `isStrictSegal_of_iso_nerve`.

## Source correspondence

* Section 1 (low-dimensional nerve equivalences, lines 249–261): `nerveObjectsEquiv`,
  `nerveArrowsEquiv`, `ComposablePair`, `nerveComposablePairsEquiv`, and face lemmas.
* Section 1 (Yoneda adjunction and Footnote 3, lines 263–272):
  `yonedaAdjunctionOfLeftKanExtension`, `hasPointwiseLeftKanExtension_of_hasColimits`,
  `yonedaAdjunctionOfHasColimits`, `restrictedYonedaSimplexToCatIsoNerve`,
  `restrictedYonedaToCatIsoNerve`.
* Subsection 2.1 (`2`-coskeletality of the nerve and `\ref{prop:2-coskeletal}`, lines 342–386):
  `skTruncationAdjunction`, `truncationCoskAdjunction`, `sk_fullyFaithful`, `cosk_fullyFaithful`,
  `sSetSk₂Adj`, `sSetCosk₂Adj`, `nerveFunctor₂`, `upsilonNatTrans`, `nerveCosk₂Iso`,
  `nerveCosk₂Iso_hom_eq_upsilon`, `isCoskeletal_iff_isIso_coskAdj_unit`, `nerve_isCoskeletal`.
* Subsection 3.5 (`\ref{eq:cosk-kan-ext}`, pointwise right Kan extension via limit cones, and
  `\ref{prop:strict-segal}` including Footnote 7, lines 606–678):
  `isCoskeletal_two_iff_isRightKanExtension`, `isCoskeletal_two_iff_forall_isLimit`,
  `strictSegal_isPointwiseRightKanExtension`, `strictSegal_isCoskeletal`, `strictSegal_tfae`,
  `strictSegal_iff_exists_iso_nerve`, `isoNerveHoFunctorOfIsStrictSegal`,
  `isStrictSegal_iff_isIso_nerveAdjunction_unit`, `nerve_strictSegal`,
  `isStrictSegal_of_iso_nerve`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Opposite SimplexCategory Simplicial

namespace Papers.arxiv_2503_20704

section LowDimNerve

universe v u

/-- The `0`-simplices of `nerve C` are canonically equivalent to the objects of `C`. -/
def nerveObjectsEquiv (C : Type u) [Category.{v} C] : (nerve C) _⦋0⦌ ≃ C :=
  nerveEquiv

/-- Unfolding lemma for `nerveObjectsEquiv`. -/
theorem nerveObjectsEquiv_def (C : Type u) [Category.{v} C] :
    nerveObjectsEquiv C = nerveEquiv := rfl

@[simp]
theorem nerveObjectsEquiv_apply {C : Type u} [Category.{v} C] (x : (nerve C) _⦋0⦌) :
    nerveObjectsEquiv C x = x.obj 0 := rfl

@[simp]
theorem nerveObjectsEquiv_symm_apply {C : Type u} [Category.{v} C] (c : C) :
    (nerveObjectsEquiv C).symm c = ComposableArrows.mk₀ c := rfl

/-- The `1`-simplices of `nerve C` are canonically equivalent to `Arrow C`. -/
def nerveArrowsEquiv (C : Type u) [Category.{v} C] : (nerve C) _⦋1⦌ ≃ Arrow C :=
  ComposableArrows.arrowEquiv

/-- Unfolding lemma for `nerveArrowsEquiv`. -/
theorem nerveArrowsEquiv_def (C : Type u) [Category.{v} C] :
    nerveArrowsEquiv C = ComposableArrows.arrowEquiv := rfl

@[simp]
theorem nerveArrowsEquiv_apply {C : Type u} [Category.{v} C] (f : (nerve C) _⦋1⦌) :
    nerveArrowsEquiv C f = Arrow.mk f.hom := rfl

@[simp]
theorem nerveArrowsEquiv_symm_apply {C : Type u} [Category.{v} C] (f : Arrow C) :
    (nerveArrowsEquiv C).symm f = ComposableArrows.mk₁ f.hom := rfl

/-- A composable pair of morphisms `src ⟶ mid ⟶ tgt` in a category `C`. -/
@[ext]
structure ComposablePair (C : Type u) [Category.{v} C] where
  /-- The source object of the first morphism. -/
  src : C
  /-- The intermediate object shared by the two morphisms. -/
  mid : C
  /-- The target object of the second morphism. -/
  tgt : C
  /-- The first morphism `src ⟶ mid`. -/
  fst : src ⟶ mid
  /-- The second morphism `mid ⟶ tgt`. -/
  snd : mid ⟶ tgt

/-- The `2`-simplices of `nerve C` are canonically equivalent to `ComposablePair C`. -/
def nerveComposablePairsEquiv (C : Type u) [Category.{v} C] :
    (nerve C) _⦋2⦌ ≃ ComposablePair C where
  toFun (x : ComposableArrows C 2) := ⟨x.obj 0, x.obj 1, x.obj 2, x.map' 0 1, x.map' 1 2⟩
  invFun p := ComposableArrows.mk₂ p.fst p.snd
  left_inv (x : ComposableArrows C 2) :=
    ComposableArrows.ext₂ rfl rfl rfl (by simp) (by simp)
  right_inv _ := rfl

/-- Unfolding lemma for `(nerveComposablePairsEquiv C).symm`. -/
theorem nerveComposablePairsEquiv_symm_apply {C : Type u} [Category.{v} C]
    (p : ComposablePair C) :
    (nerveComposablePairsEquiv C).symm p = ComposableArrows.mk₂ p.fst p.snd := rfl

@[simp]
theorem nerveComposablePairsEquiv_apply_src {C : Type u} [Category.{v} C]
    (x : (nerve C) _⦋2⦌) :
    (nerveComposablePairsEquiv C x).src = x.obj 0 := rfl

@[simp]
theorem nerveComposablePairsEquiv_apply_mid {C : Type u} [Category.{v} C]
    (x : (nerve C) _⦋2⦌) :
    (nerveComposablePairsEquiv C x).mid = x.obj 1 := rfl

@[simp]
theorem nerveComposablePairsEquiv_apply_tgt {C : Type u} [Category.{v} C]
    (x : (nerve C) _⦋2⦌) :
    (nerveComposablePairsEquiv C x).tgt = x.obj 2 := rfl

@[simp]
theorem nerveComposablePairsEquiv_apply_fst {C : Type u} [Category.{v} C]
    (x : (nerve C) _⦋2⦌) :
    (nerveComposablePairsEquiv C x).fst = x.map (homOfLE (by decide) : (0 : Fin 3) ⟶ 1) := rfl

@[simp]
theorem nerveComposablePairsEquiv_apply_snd {C : Type u} [Category.{v} C]
    (x : (nerve C) _⦋2⦌) :
    (nerveComposablePairsEquiv C x).snd = x.map (homOfLE (by decide) : (1 : Fin 3) ⟶ 2) := rfl

@[simp]
theorem nerve_δ₂_symm_composablePair {C : Type u} [Category.{v} C] (p : ComposablePair C) :
    (nerve C).δ 2 ((nerveComposablePairsEquiv C).symm p) = ComposableArrows.mk₁ p.fst :=
  nerve.δ₂_mk₂_eq p.fst p.snd

@[simp]
theorem nerve_δ₀_symm_composablePair {C : Type u} [Category.{v} C] (p : ComposablePair C) :
    (nerve C).δ 0 ((nerveComposablePairsEquiv C).symm p) = ComposableArrows.mk₁ p.snd :=
  nerve.δ₀_mk₂_eq p.fst p.snd

@[simp]
theorem nerve_δ₁_symm_composablePair {C : Type u} [Category.{v} C] (p : ComposablePair C) :
    (nerve C).δ 1 ((nerveComposablePairsEquiv C).symm p) =
      ComposableArrows.mk₁ (p.fst ≫ p.snd) :=
  nerve.δ₁_mk₂_eq p.fst p.snd

/-- Concrete composable pair `0 ⟶ 1 ⟶ 2` in the ordinal category `Fin 3`. -/
def finThreeSamplePair : ComposablePair (Fin 3) where
  src := 0
  mid := 1
  tgt := 2
  fst := homOfLE (by decide)
  snd := homOfLE (by decide)

/-- Sanity check on `Fin 3`: the three faces of `finThreeSamplePair` recover the two generating
arrows and their composite `0 ⟶ 2`. -/
theorem finThreeSamplePair_faces :
    (nerve (Fin 3)).δ 2 ((nerveComposablePairsEquiv (Fin 3)).symm finThreeSamplePair) =
      ComposableArrows.mk₁ finThreeSamplePair.fst ∧
    (nerve (Fin 3)).δ 0 ((nerveComposablePairsEquiv (Fin 3)).symm finThreeSamplePair) =
      ComposableArrows.mk₁ finThreeSamplePair.snd ∧
    (nerve (Fin 3)).δ 1 ((nerveComposablePairsEquiv (Fin 3)).symm finThreeSamplePair) =
      ComposableArrows.mk₁ (homOfLE (by decide) : (0 : Fin 3) ⟶ 2) := by
  refine ⟨nerve_δ₂_symm_composablePair _, nerve_δ₀_symm_composablePair _, ?_⟩
  rw [nerve_δ₁_symm_composablePair]
  rfl

/-- Concrete composable pair of non-identity endomorphisms `1` and `2` in
`SingleObj (Multiplicative ℕ)`. -/
def singleObjNatSamplePair : ComposablePair (SingleObj (Multiplicative ℕ)) where
  src := SingleObj.star (Multiplicative ℕ)
  mid := SingleObj.star (Multiplicative ℕ)
  tgt := SingleObj.star (Multiplicative ℕ)
  fst := Multiplicative.ofAdd 1
  snd := Multiplicative.ofAdd 2

/-- Sanity check on `SingleObj (Multiplicative ℕ)`: the `1`-st face of `singleObjNatSamplePair`
composes `1` and `2` to `3`. -/
theorem singleObjNatSamplePair_comp :
    (nerve (SingleObj (Multiplicative ℕ))).δ 1
      ((nerveComposablePairsEquiv (SingleObj (Multiplicative ℕ))).symm singleObjNatSamplePair) =
      ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative ℕ))
        (X₁ := SingleObj.star (Multiplicative ℕ)) (Multiplicative.ofAdd (3 : ℕ)) := by
  rw [nerve_δ₁_symm_composablePair]
  rfl

end LowDimNerve

section YonedaAdjunction

/-- General Yoneda adjunction: if `L : (Cᵒᵖ ⥤ Type max w v₁ v₂) ⥤ D` is a left Kan extension of
`A : C ⥤ D` along `uliftYoneda` (assuming `A` admits a pointwise left Kan extension along
`uliftYoneda`), then `L` is left adjoint to `Presheaf.restrictedULiftYoneda A`. -/
noncomputable def yonedaAdjunctionOfLeftKanExtension.{u₁, v₁, u₂, v₂, w}
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (A : C ⥤ D) (L : (Cᵒᵖ ⥤ Type max w v₁ v₂) ⥤ D)
    (α : A ⟶ uliftYoneda.{max w v₂} ⋙ L)
    [uliftYoneda.{max w v₂}.HasPointwiseLeftKanExtension A]
    [L.IsLeftKanExtension α] :
    L ⊣ Presheaf.restrictedULiftYoneda.{max w v₁} A :=
  Presheaf.restrictedULiftYonedaAdjunction α

/-- Any functor out of a small category into a cocomplete category admits a pointwise left Kan
extension along `uliftYoneda`. -/
theorem hasPointwiseLeftKanExtension_of_hasColimits.{u, u₂, v₂}
    {A : Type u} [SmallCategory A] {E : Type u₂} [Category.{v₂} E]
    [Limits.HasColimitsOfSize.{max u v₂, max u v₂} E] (F : A ⥤ E) :
    uliftYoneda.{max u v₂}.HasPointwiseLeftKanExtension F := fun P ↦ by
  have : EssentiallySmall.{max u v₂} (CostructuredArrow uliftYoneda.{max u v₂} P) :=
    (essentiallySmall_congr
      (Functor.Elements.costructuredArrowULiftYonedaEquivalence P)).mp inferInstance
  have : Limits.HasColimitsOfShape (CostructuredArrow uliftYoneda.{max u v₂} P) E :=
    Limits.hasColimitsOfShape_of_essentiallySmall _ _
  infer_instance

/-- Yoneda adjunction under smallness and cocompleteness hypotheses: for `A` small and `E`
cocomplete, `uliftYoneda.leftKanExtension F` is left adjoint to
`Presheaf.restrictedULiftYoneda F`. -/
noncomputable def yonedaAdjunctionOfHasColimits.{u, u₂, v₂}
    {A : Type u} [SmallCategory A] {E : Type u₂} [Category.{v₂} E]
    [Limits.HasColimitsOfSize.{max u v₂, max u v₂} E] (F : A ⥤ E) :
    @Functor.leftKanExtension _ _ _ _ _ _ uliftYoneda.{max u v₂} F
      (let _ := hasPointwiseLeftKanExtension_of_hasColimits F; inferInstance) ⊣
      Presheaf.restrictedULiftYoneda.{max u v₂} F :=
  have := hasPointwiseLeftKanExtension_of_hasColimits F
  yonedaAdjunctionOfLeftKanExtension.{u, u, u₂, v₂, max u v₂} F _
    (uliftYoneda.{max u v₂}.leftKanExtensionUnit F)

/-- For `SimplexCategory.toCat : SimplexCategory ⥤ Cat.{0, 0}`, the restricted `ULift`-Yoneda
functor `Presheaf.restrictedULiftYoneda.{u} SimplexCategory.toCat` is naturally isomorphic to
`nerveFunctor.{0, 0} ⋙ SSet.uliftFunctor.{u}`. -/
def restrictedYonedaSimplexToCatIsoNerve.{u} :
    Presheaf.restrictedULiftYoneda.{u} SimplexCategory.toCat ≅
      nerveFunctor.{0, 0} ⋙ SSet.uliftFunctor.{u} :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun f ↦ ⟨f.down.toFunctor⟩
          invFun := fun g ↦ ⟨g.down.toCatHom⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl))
    (fun _ ↦ rfl)

/-- Lifting `SimplexCategory.toCat` into `Cat.{u, u}` via `Cat.asSmallFunctor.{u}`, the
restricted Yoneda functor `Presheaf.restrictedULiftYoneda.{u}` is naturally isomorphic to
`nerveFunctor.{u, u}`. -/
def restrictedYonedaToCatIsoNerve.{u} :
    Presheaf.restrictedULiftYoneda.{u} (SimplexCategory.toCat ⋙ Cat.asSmallFunctor.{u}) ≅
      nerveFunctor.{u, u} :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents
      (fun _ ↦ Equiv.toIso
        { toFun := fun f ↦ AsSmall.up ⋙ f.down.toFunctor
          invFun := fun g ↦ ⟨(AsSmall.down ⋙ g).toCatHom⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })
      (fun _ ↦ rfl))
    (fun _ ↦ rfl)

end YonedaAdjunction

section TwoCoskeletal

universe v u

/-- The adjunction `Truncated.sk n ⊣ truncation n` on `SimplicialObject C`. -/
noncomputable def skTruncationAdjunction
    {C : Type u} [Category.{v} C] (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasLeftKanExtension F] :
    SimplicialObject.Truncated.sk (C := C) n ⊣ SimplicialObject.truncation n :=
  SimplicialObject.skAdj n

/-- The adjunction `truncation n ⊣ Truncated.cosk n` on `SimplicialObject C`. -/
noncomputable def truncationCoskAdjunction
    {C : Type u} [Category.{v} C] (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    SimplicialObject.truncation (C := C) n ⊣ SimplicialObject.Truncated.cosk n :=
  SimplicialObject.coskAdj n

/-- The `n`-skeleton functor `SimplicialObject.Truncated.sk n` is fully faithful. -/
noncomputable def sk_fullyFaithful
    {C : Type u} [Category.{v} C] (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseLeftKanExtension F] :
    (SimplicialObject.Truncated.sk (C := C) n).FullyFaithful :=
  SimplicialObject.Truncated.sk.fullyFaithful n

/-- The `n`-coskeleton functor `SimplicialObject.Truncated.cosk n` is fully faithful. -/
noncomputable def cosk_fullyFaithful
    {C : Type u} [Category.{v} C] (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F] :
    (SimplicialObject.Truncated.cosk (C := C) n).FullyFaithful :=
  SimplicialObject.Truncated.cosk.fullyFaithful n

/-- Specialization of `skTruncationAdjunction` to `SSet.{u}` and `n = 2`. -/
noncomputable def sSetSk₂Adj : SSet.Truncated.sk.{u} 2 ⊣ SSet.truncation.{u} 2 :=
  SSet.skAdj 2

/-- Specialization of `truncationCoskAdjunction` to `SSet.{u}` and `n = 2`. -/
noncomputable def sSetCosk₂Adj : SSet.truncation.{u} 2 ⊣ SSet.Truncated.cosk.{u} 2 :=
  SSet.coskAdj 2

/-- The `2`-truncated nerve functor `Cat.{v, u} ⥤ SSet.Truncated.{max u v} 2`. -/
def nerveFunctor₂ : Cat.{v, u} ⥤ SSet.Truncated.{max u v} 2 :=
  Nerve.nerveFunctor₂

@[simp]
theorem nerveFunctor₂_obj (C : Cat.{v, u}) :
    nerveFunctor₂.obj C = (SSet.truncation 2).obj (nerve C) := rfl

@[simp]
theorem nerveFunctor₂_map {C D : Cat.{v, u}} (F : C ⟶ D) :
    nerveFunctor₂.map F = (SSet.truncation 2).map (nerveMap F.toFunctor) := rfl

/-- The canonical natural transformation `upsilon : nerveFunctor ⟶ nerveFunctor₂ ⋙ cosk 2`
obtained by left whiskering the unit of `SSet.coskAdj 2` with `nerveFunctor`. -/
noncomputable def upsilonNatTrans :
    nerveFunctor.{v, u} ⟶ nerveFunctor₂.{v, u} ⋙ SSet.Truncated.cosk 2 :=
  Functor.whiskerLeft nerveFunctor (SSet.coskAdj 2).unit

@[simp]
theorem upsilonNatTrans_app (C : Cat.{v, u}) :
    upsilonNatTrans.app C = (SSet.coskAdj 2).unit.app (nerve C) := rfl

/-- The natural isomorphism `nerveFunctor ≅ nerveFunctor₂ ⋙ SSet.Truncated.cosk 2`. -/
noncomputable def nerveCosk₂Iso :
    nerveFunctor.{v, u} ≅ nerveFunctor₂.{v, u} ⋙ SSet.Truncated.cosk 2 :=
  Nerve.cosk₂Iso

/-- The underlying morphism of `nerveCosk₂Iso` coincides with `upsilonNatTrans`. -/
theorem nerveCosk₂Iso_hom_eq_upsilon :
    nerveCosk₂Iso.{v, u}.hom = upsilonNatTrans.{v, u} := rfl

/-- A simplicial object `X` is `n`-coskeletal iff the unit of `coskAdj n` at `X` is an
isomorphism. -/
theorem isCoskeletal_iff_isIso_coskAdj_unit
    {C : Type u} [Category.{v} C] (X : SimplicialObject C) (n : ℕ)
    [∀ (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] :
    X.IsCoskeletal n ↔ IsIso ((SimplicialObject.coskAdj n).unit.app X) :=
  SimplicialObject.isCoskeletal_iff_isIso X n

/-- For any category `C`, `nerve C` is `2`-coskeletal. -/
theorem nerve_isCoskeletal (C : Type u) [Category.{v} C] :
    SimplicialObject.IsCoskeletal (nerve C) 2 :=
  inferInstance

end TwoCoskeletal

section PointwiseRanAndStrictSegal

universe v u

/-- A simplicial set `X` is `2`-coskeletal iff the identity natural transformation exhibits `X`
as a right Kan extension along `(SimplexCategory.Truncated.inclusion 2).op`. -/
theorem isCoskeletal_two_iff_isRightKanExtension (X : SSet.{u}) :
    SimplicialObject.IsCoskeletal X 2 ↔
      X.IsRightKanExtension (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ X)) :=
  SimplicialObject.isCoskeletal_iff X 2

/-- A simplicial set `X` is `2`-coskeletal iff for every `n : ℕ`, the canonical cone
`(SSet.Truncated.rightExtensionInclusion X 2).coneAt (op ⦋n⦌)` is a limit cone. -/
theorem isCoskeletal_two_iff_forall_isLimit (X : SSet.{u}) :
    SimplicialObject.IsCoskeletal X 2 ↔
      ∀ n : ℕ, Nonempty (Limits.IsLimit
        ((SSet.Truncated.rightExtensionInclusion X 2).coneAt (op ⦋n⦌))) := by
  rw [isCoskeletal_two_iff_isRightKanExtension]
  constructor
  · intro h n
    have hp := Functor.isPointwiseRightKanExtensionOfIsRightKanExtension
      X (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ X))
    exact ⟨hp (op ⦋n⦌)⟩
  · intro h
    have hp : (SSet.Truncated.rightExtensionInclusion X 2).IsPointwiseRightKanExtension := by
      intro Δ
      obtain ⟨r⟩ := Δ
      induction r using SimplexCategory.rec with | _ n =>
      exact Classical.choice (h n)
    exact hp.isRightKanExtension

/-- A strict Segal structure on `X` exhibits `rightExtensionInclusion X 2` as a pointwise right
Kan extension. -/
noncomputable def strictSegal_isPointwiseRightKanExtension {X : SSet.{u}}
    (sx : SSet.StrictSegal X) :
    (SSet.Truncated.rightExtensionInclusion X 2).IsPointwiseRightKanExtension :=
  sx.isPointwiseRightKanExtension

/-- A simplicial set equipped with a `SSet.StrictSegal` structure is `2`-coskeletal. -/
theorem strictSegal_isCoskeletal {X : SSet.{u}} (sx : SSet.StrictSegal X) :
    SimplicialObject.IsCoskeletal X 2 :=
  sx.isCoskeletal

/-- Four-way equivalence characterizing strict Segal simplicial sets: `X.IsStrictSegal`,
invertibility of `nerveAdjunction.unit.app X`, isomorphism to `nerve C` for a small category `C`,
and inhabitation of `SSet.StrictSegal X`. -/
theorem strictSegal_tfae (X : SSet.{u}) :
    [X.IsStrictSegal, IsIso (nerveAdjunction.unit.app X),
      ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C),
      Nonempty (SSet.StrictSegal X)].TFAE := by
  tfae_have 1 ↔ 2 := (SSet.isStrictSegal_tfae X).out 1 2
  tfae_have 2 ↔ 3 := (SSet.isStrictSegal_tfae X).out 2 3
  tfae_have 1 ↔ 4 := ⟨fun _ ↦ ⟨SSet.StrictSegal.ofIsStrictSegal X⟩, fun ⟨sx⟩ ↦ sx.isStrictSegal⟩
  tfae_finish

/-- A simplicial set `X : SSet.{u}` satisfies `IsStrictSegal` iff `X` is isomorphic to `nerve C`
for some small category `C : Type u`. -/
theorem strictSegal_iff_exists_iso_nerve (X : SSet.{u}) :
    X.IsStrictSegal ↔ ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C) :=
  (strictSegal_tfae X).out 1 3

/-- Any strict Segal simplicial set `X : SSet.{u}` is isomorphic to `nerve (SSet.hoFunctor.obj X)`
via the unit of `nerveAdjunction`. -/
noncomputable def isoNerveHoFunctorOfIsStrictSegal (X : SSet.{u}) [X.IsStrictSegal] :
    X ≅ nerve (SSet.hoFunctor.obj X) :=
  @asIso _ _ _ _ (nerveAdjunction.unit.app X)
    ((SSet.isStrictSegal_iff_isIso_nerveAdjunction_unit X).mp ‹_›)

@[simp]
theorem isoNerveHoFunctorOfIsStrictSegal_hom (X : SSet.{u}) [X.IsStrictSegal] :
    (isoNerveHoFunctorOfIsStrictSegal X).hom = nerveAdjunction.unit.app X := rfl

/-- A simplicial set `X : SSet.{u}` satisfies `IsStrictSegal` iff `nerveAdjunction.unit.app X` is
an isomorphism. -/
theorem isStrictSegal_iff_isIso_nerveAdjunction_unit (X : SSet.{u}) :
    X.IsStrictSegal ↔ IsIso (nerveAdjunction.unit.app X) :=
  (strictSegal_tfae X).out 1 2

/-- Explicit `SSet.StrictSegal` structure on `nerve C` for any category `C`. -/
def nerve_strictSegal (C : Type u) [Category.{v} C] : SSet.StrictSegal (nerve C) :=
  Nerve.strictSegal C

/-- Arbitrary-universe forward implication: any simplicial set isomorphic to `nerve C` for a
category `C : Type u` with `[Category.{v} C]` satisfies `IsStrictSegal`. -/
theorem isStrictSegal_of_iso_nerve {C : Type u} [Category.{v} C] {X : SSet.{max u v}}
    (e : X ≅ nerve C) :
    X.IsStrictSegal :=
  @SSet.IsStrictSegal.of_iso (nerve C) inferInstance X e.symm

end PointwiseRanAndStrictSegal

end Papers.arxiv_2503_20704
