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

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monad.Limits
public import Papers.arxiv_2503_20704.NerveAndYoneda
public import Papers.arxiv_2503_20704.RunningExamples
public import Papers.arxiv_2503_20704.TruncatedNerveAdjunction

/-!
# The Nerve Adjunction, Full Faithfulness, and Colimits in Cat

This module assembles the headline results of Mario Carneiro and Emily Riehl's paper
*"Formalizing colimits in $\mathcal{C}\mathrm{at}$"* (`arXiv:2503.20704`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Theorem (`nerveAdjunction`)**:
  `nerveAdjunction`, `nerveAdjunction_eq_ofNatIsoRight`, `hoFunctor_eq_truncation_comp_hoFunctor₂`,
  `nerveAdjunction_counit_isIso`, `nerveFunctorCompHoFunctorIso`,
  `nerveAdjunction_unit_app_isIso_iff_isStrictSegal`.
* **Theorem (`nerveFunctor.fullyfaithful`)**:
  `nerveFunctor_faithful`, `nerveFunctor_full`, `nerveFunctorFullyFaithful`,
  `nerveFunctorFullyFaithfulFromTruncated`, `nerveFunctorFullyFaithful_eq`.
* **Reflective subcategories and explicit reflective colimits**:
  `reflectiveNerveFunctor`, `reflectiveCounitIso`, `reflectiveColimitCocone`,
  `isColimitReflectiveColimitCocone`, `hasColimits_of_reflective_adjunction`.
* **Corollary (`Cat.instHasColimits`) and explicit colimit formula**:
  `cat_hasColimits`, `cat_hasColimits_eq_instHasColimits`, `hoNerveColimitCocone`,
  `isColimitHoNerveColimitCocone`, `colimitCatIsoHoColimitNerve`.
* **End-to-end verification on running examples and intended-domain non-vacuity**:
  `firstExampleDiagram`, `colimitFirstExampleDiagramIsoBBN`,
  `colimitNerveFirstExampleIsoS1`, `hoColimitNerveFirstExampleIsoBBN`,
  `colimitFirstExampleViaNerveIsoBBN`, `intendedDomainSanityWitness`.

## Source correspondence

* Section 1 & Section 2 (`\ref{thm:nerveAdj}`, lines 274–277, 327–340):
  `nerveAdjunction`, `nerveAdjunction_eq_ofNatIsoRight`, `hoFunctor_eq_truncation_comp_hoFunctor₂`.
* Section 1 & Subsection 2.2 (`\ref{thm:nerveFF}`, lines 279–280, 532–552):
  `nerveFunctor_faithful`, `nerveFunctor_full`, `nerveFunctorFullyFaithful`,
  `nerveFunctorFullyFaithfulFromTruncated`, `nerveFunctorFullyFaithful_eq`.
* Section 1 (`Reflective`, `hasColimits_of_reflective`, `\ref{cor:cat-colimits}`, lines 282–313):
  `reflectiveNerveFunctor`, `reflectiveCounitIso`, `reflectiveColimitCocone`,
  `isColimitReflectiveColimitCocone`, `hasColimits_of_reflective_adjunction`, `cat_hasColimits`,
  `hoNerveColimitCocone`, `isColimitHoNerveColimitCocone`, `colimitCatIsoHoColimitNerve`.
* Section 1 (connection between `\ref{cor:cat-colimits}`, `\eqref{eq:first-example}`, and $S^1$,
  lines 314–316):
  `firstExampleDiagram`, `colimitFirstExampleDiagramIsoBBN`, `colimitNerveFirstExampleIsoS1`,
  `hoColimitNerveFirstExampleIsoBBN`, `colimitFirstExampleViaNerveIsoBBN`,
  `intendedDomainSanityWitness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_20704

open CategoryTheory CategoryTheory.Limits Opposite

open scoped Simplicial

universe v u v₁ u₁ v₂ u₂

/-! ### 1. The Homotopy Category ⊣ Nerve Adjunction -/

/-- The homotopy category functor factors definitionally as 2-truncation followed by the
2-truncated homotopy category functor `SSet.Truncated.hoFunctor₂`. -/
theorem hoFunctor_eq_truncation_comp_hoFunctor₂ :
    SSet.hoFunctor.{u} = SSet.truncation 2 ⋙ SSet.Truncated.hoFunctor₂.{u} :=
  rfl

/-- The adjunction `SSet.hoFunctor ⊣ nerveFunctor` between the homotopy category functor and the
nerve embedding, constructed by composing `SSet.coskAdj 2` with `nerve₂Adjunction` along the
2-coskeletality natural isomorphism `nerveCosk₂Iso`. -/
noncomputable def nerveAdjunction : SSet.hoFunctor.{u} ⊣ nerveFunctor.{u, u} :=
  CategoryTheory.nerveAdjunction

/-- Explicit decomposition of `nerveAdjunction` as `Adjunction.ofNatIsoRight` applied to
`sSetCosk₂Adj.comp nerve₂Adjunction` and `nerveCosk₂Iso.symm`. -/
theorem nerveAdjunction_eq_ofNatIsoRight :
    nerveAdjunction.{u} =
      Adjunction.ofNatIsoRight (sSetCosk₂Adj.{u}.comp nerve₂Adjunction.{u})
        nerveCosk₂Iso.{u, u}.symm :=
  rfl

/-- The counit of `nerveAdjunction` is a natural isomorphism because `nerveFunctor` is fully
faithful. -/
theorem nerveAdjunction_counit_isIso : IsIso nerveAdjunction.{u}.counit :=
  CategoryTheory.nerveAdjunction.isIso_counit

/-- Natural isomorphism `nerveFunctor ⋙ SSet.hoFunctor ≅ 𝟭 Cat` induced by the counit of
`nerveAdjunction`. -/
noncomputable def nerveFunctorCompHoFunctorIso :
    nerveFunctor.{u, u} ⋙ SSet.hoFunctor.{u} ≅ 𝟭 Cat.{u, u} :=
  CategoryTheory.nerveFunctorCompHoFunctorIso

@[simp]
theorem nerveFunctorCompHoFunctorIso_hom :
    nerveFunctorCompHoFunctorIso.{u}.hom = nerveAdjunction.{u}.counit :=
  rfl

/-- The unit component `nerveAdjunction.unit.app X` is an isomorphism if and only if `X`
satisfies the strict Segal condition. -/
theorem nerveAdjunction_unit_app_isIso_iff_isStrictSegal (X : SSet.{u}) :
    IsIso (nerveAdjunction.{u}.unit.app X) ↔ X.IsStrictSegal :=
  (isStrictSegal_iff_isIso_nerveAdjunction_unit X).symm

/-! ### 2. Full Faithfulness of the Nerve Functor -/

/-- The nerve functor `nerveFunctor : Cat.{u, u} ⥤ SSet.{u}` is faithful. -/
theorem nerveFunctor_faithful : nerveFunctor.{u, u}.Faithful :=
  CategoryTheory.nerveFunctor.faithful

/-- The nerve functor `nerveFunctor : Cat.{u, u} ⥤ SSet.{u}` is full. -/
theorem nerveFunctor_full : nerveFunctor.{u, u}.Full :=
  CategoryTheory.nerveFunctor.full

/-- The nerve functor `nerveFunctor : Cat.{u, u} ⥤ SSet.{u}` is fully faithful. -/
noncomputable def nerveFunctorFullyFaithful : nerveFunctor.{u, u}.FullyFaithful :=
  CategoryTheory.nerveFunctor.fullyfaithful

/-- Explicit composite witness that `nerveFunctor` is fully faithful, assembled from
`nerveFunctor₂FullyFaithful`, full faithfulness of `SSet.Truncated.cosk 2`
(`cosk_fullyFaithful`), and the natural isomorphism `nerveCosk₂Iso`. -/
noncomputable def nerveFunctorFullyFaithfulFromTruncated :
    nerveFunctor.{u, u}.FullyFaithful :=
  (nerveFunctor₂FullyFaithful.{u}.comp (cosk_fullyFaithful (C := Type u) 2)).ofIso
    nerveCosk₂Iso.{u, u}.symm

/-- Because `nerveFunctor` is faithful, the two `FullyFaithful` witnesses
`nerveFunctorFullyFaithful` and `nerveFunctorFullyFaithfulFromTruncated` have identical
preimages. -/
theorem nerveFunctorFullyFaithful_eq {C D : Cat.{u, u}}
    (f : nerveFunctor.obj C ⟶ nerveFunctor.obj D) :
    nerveFunctorFullyFaithful.preimage f =
      nerveFunctorFullyFaithfulFromTruncated.preimage f := by
  apply nerveFunctor_faithful.map_injective
  rw [nerveFunctorFullyFaithful.map_preimage, nerveFunctorFullyFaithfulFromTruncated.map_preimage]

/-! ### 3. Reflective Subcategories and Explicit Reflective Colimits -/

/-- `nerveFunctor : Cat.{u, u} ⥤ SSet.{u}` exhibits `Cat.{u, u}` as a reflective subcategory of
`SSet.{u}`. -/
@[instance_reducible]
noncomputable def reflectiveNerveFunctor : Reflective nerveFunctor.{u, u} where
  L := SSet.hoFunctor.{u}
  adj := nerveAdjunction.{u}

section ReflectiveColimits

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
variable {L : C ⥤ D} (R : D ⥤ C) (adj : L ⊣ R) [R.Full] [R.Faithful]

/-- Natural isomorphism `R ⋙ L ≅ 𝟭 D` given by the counit of a reflective adjunction
`adj : L ⊣ R`. -/
noncomputable def reflectiveCounitIso : R ⋙ L ≅ 𝟭 D :=
  @asIso _ _ _ _ adj.counit (Adjunction.counit_isIso_of_R_fully_faithful adj)

theorem reflectiveCounitIso_hom_app (X : D) :
    (reflectiveCounitIso R adj).hom.app X = adj.counit.app X :=
  rfl

@[simp]
theorem reflectiveCounitIso_inv_comp_counit (X : D) :
    (reflectiveCounitIso R adj).inv.app X ≫ adj.counit.app X = 𝟙 X :=
  (reflectiveCounitIso R adj).inv_hom_id_app X

@[simp]
theorem counit_comp_reflectiveCounitIso_inv (X : D) :
    adj.counit.app X ≫ (reflectiveCounitIso R adj).inv.app X = 𝟙 ((R ⋙ L).obj X) :=
  (reflectiveCounitIso R adj).hom_inv_id_app X

/-- Given a reflective adjunction `adj : L ⊣ R`, a diagram `F : J ⥤ D`, and a cocone `c` over
`F ⋙ R`, the induced cocone over `F` has apex `L.obj c.pt` and legs
`(reflectiveCounitIso R adj).inv.app (F.obj j) ≫ L.map (c.ι.app j)`. -/
noncomputable def reflectiveColimitCocone {J : Type u} [Category.{v} J]
    (F : J ⥤ D) (c : Cocone (F ⋙ R)) : Cocone F where
  pt := L.obj c.pt
  ι :=
    { app := fun j => (reflectiveCounitIso R adj).inv.app (F.obj j) ≫ L.map (c.ι.app j)
      naturality := fun j j' f => by
        have hNat := (reflectiveCounitIso R adj).inv.naturality (F.map f)
        have hw := c.w f
        dsimp at hNat hw ⊢
        rw [Category.comp_id, ← Category.assoc, hNat, Category.assoc, ← L.map_comp, hw] }

@[simp]
theorem reflectiveColimitCocone_pt {J : Type u} [Category.{v} J]
    (F : J ⥤ D) (c : Cocone (F ⋙ R)) :
    (reflectiveColimitCocone R adj F c).pt = L.obj c.pt :=
  rfl

@[simp]
theorem reflectiveColimitCocone_ι_app {J : Type u} [Category.{v} J]
    (F : J ⥤ D) (c : Cocone (F ⋙ R)) (j : J) :
    (reflectiveColimitCocone R adj F c).ι.app j =
      (reflectiveCounitIso R adj).inv.app (F.obj j) ≫ L.map (c.ι.app j) :=
  rfl

/-- If `c` is a colimit cocone over `F ⋙ R` in `C` and `adj : L ⊣ R` has fully faithful right
adjoint `R`, then `reflectiveColimitCocone R adj F c` is a colimit cocone over `F` in `D`. -/
noncomputable def isColimitReflectiveColimitCocone {J : Type u} [Category.{v} J]
    (F : J ⥤ D) (c : Cocone (F ⋙ R)) (hc : IsColimit c) :
    IsColimit (reflectiveColimitCocone R adj F c) where
  desc s := (adj.homEquiv c.pt s.pt).symm (hc.desc (R.mapCocone s))
  fac s j := by
    dsimp
    rw [Adjunction.homEquiv_symm_apply, Category.assoc, ← Category.assoc (L.map (c.ι.app j)),
      ← L.map_comp, hc.fac (R.mapCocone s) j, Functor.mapCocone_ι_app]
    have hNat := adj.counit.naturality (s.ι.app j)
    dsimp at hNat
    rw [hNat, ← Category.assoc, reflectiveCounitIso_inv_comp_counit, Category.id_comp]
  uniq s m hm := by
    have hm' : ∀ j,
        ((reflectiveCounitIso R adj).inv.app (F.obj j) ≫ L.map (c.ι.app j)) ≫ m =
          s.ι.app j :=
      hm
    change L.obj c.pt ⟶ s.pt at m
    apply (adj.homEquiv c.pt s.pt).injective
    rw [Equiv.apply_symm_apply]
    apply hc.uniq (R.mapCocone s)
    intro j
    dsimp
    have hNat := adj.unit.naturality (c.ι.app j)
    dsimp at hNat
    rw [Adjunction.homEquiv_unit, ← Category.assoc, hNat, Category.assoc, ← R.map_comp]
    have hLeg : L.map (c.ι.app j) ≫ m = adj.counit.app (F.obj j) ≫ s.ι.app j := by
      have hComp := congrArg (adj.counit.app (F.obj j) ≫ ·) (hm' j)
      simp only [Category.assoc] at hComp
      rwa [← Category.assoc, counit_comp_reflectiveCounitIso_inv, Category.id_comp] at hComp
    rw [hLeg, R.map_comp, adj.right_triangle_components_assoc]

end ReflectiveColimits

/-- Any reflective subcategory `D` (via `adj : L ⊣ R` with `R` full and faithful) of a category
`C` with `HasColimitsOfSize.{v, u} C` also has `HasColimitsOfSize.{v, u} D`. -/
theorem hasColimits_of_reflective_adjunction
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    {L : C ⥤ D} (R : D ⥤ C) (adj : L ⊣ R) [R.Full] [R.Faithful]
    [HasColimitsOfSize.{v, u} C] : HasColimitsOfSize.{v, u} D where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F =>
        ⟨⟨⟨reflectiveColimitCocone R adj F (colimit.cocone (F ⋙ R)),
          isColimitReflectiveColimitCocone R adj F (colimit.cocone (F ⋙ R))
            (colimit.isColimit (F ⋙ R))⟩⟩⟩ }

/-! ### 4. Cocompleteness of Cat and Explicit Colimit Formula -/

/-- `Cat.{u, u}` has all `u`-small colimits as a reflective subcategory of `SSet.{u}` via
`nerveAdjunction` and `nerveFunctorFullyFaithful`. -/
theorem cat_hasColimits : HasColimits Cat.{u, u} :=
  hasColimits_of_reflective nerveFunctor

/-- `cat_hasColimits` agrees with `Cat.instHasColimits`. -/
theorem cat_hasColimits_eq_instHasColimits :
    cat_hasColimits.{u} = Cat.instHasColimits.{u} :=
  rfl

/-- Explicit reflective colimit cocone for any small diagram `D : J ⥤ Cat.{u, u}`, formed by
taking the colimit cocone of `D ⋙ nerveFunctor` in `SSet.{u}`, applying `SSet.hoFunctor`, and
precomposing with the inverse of the counit isomorphism `nerveAdjunction.counit`. -/
noncomputable def hoNerveColimitCocone {J : Type u} [SmallCategory J] (D : J ⥤ Cat.{u, u}) :
    Cocone D :=
  reflectiveColimitCocone nerveFunctor.{u, u} nerveAdjunction.{u} D
    (colimit.cocone (D ⋙ nerveFunctor.{u, u}))

/-- `hoNerveColimitCocone D` is a colimit cocone for `D` in `Cat.{u, u}`. -/
noncomputable def isColimitHoNerveColimitCocone {J : Type u} [SmallCategory J]
    (D : J ⥤ Cat.{u, u}) :
    IsColimit (hoNerveColimitCocone D) :=
  isColimitReflectiveColimitCocone nerveFunctor.{u, u} nerveAdjunction.{u} D
    (colimit.cocone (D ⋙ nerveFunctor.{u, u}))
    (colimit.isColimit (D ⋙ nerveFunctor.{u, u}))

/-- Canonical isomorphism `colimit D ≅ SSet.hoFunctor.obj (colimit (D ⋙ nerveFunctor))`
computing any `u`-small colimit in `Cat.{u, u}` as the homotopy category of the colimit of
nerves in `SSet.{u}`. -/
noncomputable def colimitCatIsoHoColimitNerve {J : Type u} [SmallCategory J]
    (D : J ⥤ Cat.{u, u}) :
    colimit D ≅ SSet.hoFunctor.{u}.obj (colimit (D ⋙ nerveFunctor.{u, u})) :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit D) (isColimitHoNerveColimitCocone D)

/-! ### 5. End-to-End Verification on Running Examples and Non-Vacuity -/

/-- The walking parallel pair diagram `Fin 1 ⇉ Fin 2` in `Cat.{0, 0}` from the running
example. -/
noncomputable def firstExampleDiagram : WalkingParallelPair ⥤ Cat.{0, 0} :=
  parallelPair inclZero inclOne

/-- The colimit of `firstExampleDiagram` in `Cat.{0, 0}` is isomorphic to `catBBN`. -/
noncomputable def colimitFirstExampleDiagramIsoBBN :
    colimit firstExampleDiagram ≅ catBBN :=
  coequalizerInclZeroInclOneIsoBBN

/-- Postcomposing `firstExampleDiagram` with `nerveFunctor.{0, 0}` yields a diagram whose
colimit in `SSet` is isomorphic to the simplicial circle `SSet.S1`. -/
noncomputable def colimitNerveFirstExampleIsoS1 :
    colimit (firstExampleDiagram ⋙ nerveFunctor.{0, 0}) ≅ SSet.S1 := by
  let uZero : nerve (Fin 1) ≅ nerve (ULift.{0} (Fin 1)) :=
    nerveFunctor.{0, 0}.mapIso
      { hom := ULift.upFunctor.toCatHom
        inv := ULift.downFunctor.toCatHom
        hom_inv_id := rfl
        inv_hom_id := rfl }
  let uOne : nerve (Fin 2) ≅ nerve (ULift.{0} (Fin 2)) :=
    nerveFunctor.{0, 0}.mapIso
      { hom := ULift.upFunctor.toCatHom
        inv := ULift.downFunctor.toCatHom
        hom_inv_id := rfl
        inv_hom_id := rfl }
  let e₀ : (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).obj WalkingParallelPair.zero ≅ Δ[0] :=
    uZero ≪≫ (SSet.stdSimplex.isoNerve.{0} 0).symm
  let e₁ : (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).obj WalkingParallelPair.one ≅ Δ[1] :=
    uOne ≪≫ (SSet.stdSimplex.isoNerve.{0} 1).symm
  have hNerveLeft :
      e₀.inv ≫ (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).map WalkingParallelPairHom.left =
        (SSet.stdSimplex.{0}.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫ e₁.inv := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl
  have hNerveRight :
      e₀.inv ≫ (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).map WalkingParallelPairHom.right =
        (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) ≫ e₁.inv := by
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₀
    rfl
  have hLeft :
      (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).map WalkingParallelPairHom.left ≫ e₁.hom =
        e₀.hom ≫ (SSet.stdSimplex.{0}.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1]) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, hNerveLeft, Category.assoc, e₁.inv_hom_id,
      Category.comp_id]
  have hRight :
      (firstExampleDiagram ⋙ nerveFunctor.{0, 0}).map WalkingParallelPairHom.right ≫ e₁.hom =
        e₀.hom ≫ (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1]) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, hNerveRight, Category.assoc, e₁.inv_hom_id,
      Category.comp_id]
  let natIso : firstExampleDiagram ⋙ nerveFunctor.{0, 0} ≅
      parallelPair (SSet.stdSimplex.{0}.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1])
        (SSet.stdSimplex.{0}.δ (0 : Fin 2)) :=
    NatIso.ofComponents
      (fun j => match j with
        | WalkingParallelPair.zero => e₀
        | WalkingParallelPair.one => e₁)
      (fun {j k} f => by
        rcases f with (_ | _ | _)
        · exact hLeft
        · exact hRight
        · rcases j with (_ | _) <;> exact Category.id_comp _)
  let s1SwappedCofork :
      Cofork (SSet.stdSimplex.{0}.δ (1 : Fin 2) : Δ[0] ⟶ Δ[1])
        (SSet.stdSimplex.{0}.δ (0 : Fin 2)) :=
    Cofork.ofπ
      (coequalizer.π (SSet.stdSimplex.{0}.δ (0 : Fin 2) : Δ[0] ⟶ Δ[1])
        (SSet.stdSimplex.{0}.δ (1 : Fin 2)))
      (coequalizer.condition _ _).symm
  have hs1Swapped : IsColimit s1SwappedCofork :=
    Cofork.IsColimit.mk _
      (fun s => coequalizer.desc s.π s.condition.symm)
      (fun s => coequalizer.π_desc _ _)
      (fun s m hm => coequalizer.hom_ext (hm.trans (coequalizer.π_desc _ _).symm))
  exact (HasColimit.isoOfNatIso natIso) ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hs1Swapped

/-- Applying `colimitCatIsoHoColimitNerve` to `firstExampleDiagram` and identifying the nerve
colimit with `SSet.S1` recovers `hoS1IsoBBN : SSet.hoFunctor.obj SSet.S1 ≅ catBBN`. -/
noncomputable def hoColimitNerveFirstExampleIsoBBN :
    SSet.hoFunctor.{0}.obj (colimit (firstExampleDiagram ⋙ nerveFunctor.{0, 0})) ≅ catBBN :=
  SSet.hoFunctor.{0}.mapIso colimitNerveFirstExampleIsoS1 ≪≫ hoS1IsoBBN

/-- End-to-end verification of the reflective colimit formula `colimitCatIsoHoColimitNerve` on
`firstExampleDiagram`, identifying `colimit firstExampleDiagram` with `catBBN` via the colimit of
nerves `SSet.S1` and its homotopy category. -/
noncomputable def colimitFirstExampleViaNerveIsoBBN :
    colimit firstExampleDiagram ≅ catBBN :=
  colimitCatIsoHoColimitNerve firstExampleDiagram ≪≫ hoColimitNerveFirstExampleIsoBBN

/-- Intended-domain non-vacuity and separation witness bundling the paper's key theorems on
concrete non-degenerate objects: `catFin2` has a non-identity morphism (`arrowFin2`), `catBBN`
has a non-identity endomorphism (`Multiplicative.ofAdd 1`), `nerve catBBN` is `2`-coskeletal and
strict Segal, whereas `SSet.S1` has a non-degenerate `1`-simplex (`s1Loop`), no non-degenerate
`2`-simplices, is not strict Segal, and has `SSet.hoFunctor.obj SSet.S1 ≅ catBBN`. -/
theorem intendedDomainSanityWitness :
    (Arrow.mk arrowFin2 ≠ Arrow.mk (𝟙 (0 : Fin 2))) ∧
      ((Multiplicative.ofAdd 1 : SingleObj.star (Multiplicative ℕ) ⟶
          SingleObj.star (Multiplicative ℕ)) ≠
        𝟙 (SingleObj.star (Multiplicative ℕ))) ∧
      SimplicialObject.IsCoskeletal (nerve catBBN) 2 ∧
      (nerve catBBN).IsStrictSegal ∧
      (s1Loop ∈ SSet.S1.nonDegenerate 1) ∧
      (SSet.S1.nonDegenerate 2 = ∅) ∧
      ¬ SSet.S1.IsStrictSegal ∧
      Nonempty (SSet.hoFunctor.{0}.obj SSet.S1 ≅ catBBN) := by
  refine ⟨?_, ?_, nerve_isCoskeletal catBBN, inferInstance, s1Loop_mem_nonDegenerate,
    s1_nonDegenerate_two, not_isStrictSegal_s1, ⟨hoS1IsoBBN⟩⟩
  · intro h
    have hObj : (1 : Fin 2) = 0 := congrArg (fun a : Arrow (Fin 2) => a.right) h
    exact absurd hObj (by decide)
  · intro h
    have hAdd := congrArg Multiplicative.toAdd h
    simp [SingleObj.id_as_one] at hAdd

end Papers.arxiv_2503_20704

end
