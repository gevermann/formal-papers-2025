module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Caramello, Axel Osmond, "Morphisms
   and comorphisms of sites I -- Double categories of sites", arXiv:2505.08766,
   https://arxiv.org/abs/2505.08766, DOI: https://doi.org/10.1007/s10485-026-09853-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08766.Defs
public import Papers.arxiv_2505_08766.ExtensionsAndSites
public import Papers.arxiv_2505_08766.DoubleCatOfSites
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.GuitartExact.Basic
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
import Mathlib.CategoryTheory.GuitartExact.Opposite
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Locally Exact Squares

This module formalizes Section 3.1 of O. Caramello and A. Osmond,
*Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766`),
entirely under standard Lean axioms:

- Exact squares (`IsExactSquare`, Definition 3.1.1) and their characterizations via Guitart
  exactness, finality of comma comparison functors, and twisted decompositions with zigzags.
- Locally exact squares (`IsLocallyExactSquare`, Definition 3.1.2) and exact → locally exact.
- Caramello's relative `L`-cofinality criterion for colimits of sheafified representables
  (`isIso_colimDiagramMap_iff_relativelyCofinal`, Proposition 3.1.3).
- Characterization of locally exact squares via pointwise relative `L`-cofinality of
  `commaComparison φ c` (`isLocallyExactSquare_iff_forall_relativelyCofinal`, Proposition 3.1.5).
- Invertibility of double cells under `sheafificationDoubleFunctor`
  (`isIso_sheafMapSq_iff_isLocallyExact`, Corollary 3.1.6).
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Limits StrictDoubleCategory

universe u v

/-! ## Private helper API: `lext` on representables and colimits of representables -/

section Helpers

private noncomputable def lextYonedaHom {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) : (lext f).obj (yoneda.obj c) ⟶ yoneda.obj (f.obj c) :=
  ((f.op.lanAdjunction (Type u)).homEquiv _ _).symm (yonedaEquiv.symm (𝟙 (f.obj c)))

private noncomputable def lextYonedaInv {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) : yoneda.obj (f.obj c) ⟶ (lext f).obj (yoneda.obj c) :=
  yonedaEquiv.symm (((f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c)).app (op c) (𝟙 c))

private lemma lextYoneda_unit_comp_hom {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) :
    (f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c) ≫
        (rest f).map (lextYonedaHom f c) =
      yonedaEquiv.symm (𝟙 (f.obj c)) := by
  have h := ((f.op.lanAdjunction (Type u)).homEquiv (yoneda.obj c)
    (yoneda.obj (f.obj c))).apply_symm_apply (yonedaEquiv.symm (𝟙 (f.obj c)))
  rwa [Adjunction.homEquiv_unit] at h

private lemma lextYoneda_inv_hom {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) :
    lextYonedaInv f c ≫ lextYonedaHom f c = 𝟙 (yoneda.obj (f.obj c)) := by
  apply yonedaEquiv.injective
  have h1 := congrArg (fun α : yoneda.obj c ⟶ _ ↦ α.app (op c) (𝟙 c))
    (lextYoneda_unit_comp_hom f c)
  simpa [lextYonedaInv, yonedaEquiv] using h1

private lemma lextYoneda_hom_inv {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) :
    lextYonedaHom f c ≫ lextYonedaInv f c = 𝟙 ((lext f).obj (yoneda.obj c)) := by
  apply ((f.op.lanAdjunction (Type u)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
    ← Category.assoc, lextYoneda_unit_comp_hom, CategoryTheory.Functor.map_id]
  change _ = (f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c)
  apply yonedaEquiv.injective
  simp [lextYonedaInv, yonedaEquiv]

/-- Canonical natural isomorphism `yoneda ⋙ lext f ≅ f ⋙ yoneda`. -/
noncomputable def lextYonedaIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) : yoneda ⋙ lext f ≅ f ⋙ yoneda :=
  NatIso.ofComponents
    (fun c ↦ ⟨lextYonedaHom f c, lextYonedaInv f c,
      lextYoneda_hom_inv f c, lextYoneda_inv_hom f c⟩)
    (fun {c₁ c₂} u ↦ by
      apply ((f.op.lanAdjunction (Type u)).homEquiv _ _).injective
      have hnat := (f.op.lanAdjunction (Type u)).unit.naturality (yoneda.map u)
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      dsimp only [Functor.comp_map]
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc]
      rw [← Category.assoc ((f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c₁))]
      change yoneda.map u ≫ ((f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c₂) ≫
          (rest f).map (lextYonedaHom f c₂)) =
        ((f.op.lanAdjunction (Type u)).unit.app (yoneda.obj c₁) ≫
          (rest f).map (lextYonedaHom f c₁)) ≫ _
      rw [lextYoneda_unit_comp_hom, lextYoneda_unit_comp_hom]
      apply yonedaEquiv.injective
      simp [yonedaEquiv])

private lemma lextYonedaIso_inv_app_id {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) :
    ((lextYonedaIso f).inv.app c).app (op (f.obj c)) (𝟙 (f.obj c)) =
      (f.op.lanUnit.app (yoneda.obj c)).app (op c) (𝟙 c) := by
  simp [lextYonedaIso, lextYonedaInv, yonedaEquiv, Functor.lanAdjunction_unit]

private lemma lextYonedaIso_hom_app_lanUnit {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (c : C) {a : C} (u : a ⟶ c) :
    ((lextYonedaIso f).hom.app c).app (op (f.obj a))
        ((f.op.lanUnit.app (yoneda.obj c)).app (op a) u) =
      f.map u := by
  have h := congrArg (fun α : yoneda.obj c ⟶ _ ↦ α.app (op a) u)
    (lextYoneda_unit_comp_hom f c)
  simpa [lextYonedaIso, yonedaEquiv, Functor.lanAdjunction_unit] using h

/-- Equivalence `CostructuredArrow G c ≌ ((rest G).obj (yoneda.obj c)).Elementsᵒᵖ`. -/
private def costructuredArrowElementsEquiv {A C : Type u} [SmallCategory A] [SmallCategory C]
    (G : A ⥤ C) (c : C) :
    CostructuredArrow G c ≌ ((rest G).obj (yoneda.obj c)).Elementsᵒᵖ where
  functor :=
    { obj := fun x ↦ op (Functor.elementsMk ((rest G).obj (yoneda.obj c)) (op x.left) x.hom)
      map := fun {x y} u ↦ Quiver.Hom.op ⟨u.left.op, by
        change G.map u.left ≫ y.hom = x.hom
        exact CostructuredArrow.w u⟩ }
  inverse :=
    { obj := fun x ↦ CostructuredArrow.mk (x.unop.2 : G.obj x.unop.1.unop ⟶ c)
      map := fun {x y} u ↦ CostructuredArrow.homMk u.unop.1.unop u.unop.2 }
  unitIso := NatIso.ofComponents (fun _ ↦ CostructuredArrow.isoMk (Iso.refl _))
    (fun _ ↦ by ext; simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    apply Quiver.Hom.unop_inj; ext; simp)
  functor_unitIso_comp := fun _ ↦ by
    apply Quiver.Hom.unop_inj; ext; simp

/-- Canonical cocone exhibiting `(rest G).obj (yoneda.obj c)` as the colimit of
`CostructuredArrow.proj G c ⋙ yoneda`. -/
private abbrev costructuredArrowCocone {A C : Type u} [SmallCategory A] [SmallCategory C]
    (G : A ⥤ C) (c : C) :
    Cocone (CostructuredArrow.proj G c ⋙ yoneda) where
  pt := (rest G).obj (yoneda.obj c)
  ι :=
    { app := fun x ↦ yonedaEquiv.symm x.hom
      naturality := fun {x y} u ↦ by
        apply yonedaEquiv.injective
        simp [yonedaEquiv, CostructuredArrow.w u] }

private noncomputable def isColimitCostructuredArrowCocone {A C : Type u}
    [SmallCategory A] [SmallCategory C] (G : A ⥤ C) (c : C) :
    IsColimit (costructuredArrowCocone G c) := by
  let e := costructuredArrowElementsEquiv G c
  let hc : IsColimit ((Functor.Elements.yonedaCocone ((rest G).obj (yoneda.obj c))).whisker
      e.functor) :=
    (IsColimit.whiskerEquivalenceEquiv e)
      (Functor.Elements.isColimitYonedaCocone ((rest G).obj (yoneda.obj c)))
  refine IsColimit.ofIsoColimit hc (Cocone.ext (Iso.refl _) (fun x ↦ ?_))
  apply yonedaEquiv.injective
  simp [e, costructuredArrowElementsEquiv, yonedaEquiv]

/-- The colimit cocone exhibiting `(lext f).obj ((rest G).obj (yoneda.obj c))` as the colimit of
`(CostructuredArrow.proj G c ⋙ f) ⋙ yoneda`. -/
private noncomputable abbrev lextRestYonedaCocone {A B C : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (f : A ⥤ B) (G : A ⥤ C) (c : C) :
    Cocone ((CostructuredArrow.proj G c ⋙ f) ⋙ yoneda) where
  pt := (lext f).obj ((rest G).obj (yoneda.obj c))
  ι :=
    { app := fun x ↦ (lextYonedaIso f).inv.app x.left ≫
        (lext f).map ((costructuredArrowCocone G c).ι.app x)
      naturality := fun {x y} u ↦ by
        have hnat := (lextYonedaIso f).inv.naturality u.left
        dsimp only [Functor.comp_map] at hnat
        dsimp
        rw [Category.comp_id, ← Category.assoc, hnat, Category.assoc]
        congr 1
        rw [← (lext f).map_comp]
        exact congrArg (lext f).map (by simpa using (costructuredArrowCocone G c).w u) }

private noncomputable def isColimitLextRestYonedaCocone {A B C : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (f : A ⥤ B) (G : A ⥤ C) (c : C) :
    IsColimit (lextRestYonedaCocone f G c) := by
  have : PreservesColimitsOfSize.{u, u} (lext f) :=
    (f.op.lanAdjunction (Type u)).leftAdjoint_preservesColimits
  let hc : IsColimit ((lext f).mapCocone (costructuredArrowCocone G c)) :=
    isColimitOfPreserves (lext f) (isColimitCostructuredArrowCocone G c)
  let α : (CostructuredArrow.proj G c ⋙ yoneda) ⋙ lext f ≅
      (CostructuredArrow.proj G c ⋙ f) ⋙ yoneda :=
    Functor.isoWhiskerLeft (CostructuredArrow.proj G c) (lextYonedaIso f)
  refine (IsColimit.equivOfNatIsoOfIso α _ _ ?_) hc
  refine Cocone.ext (Iso.refl _) (fun x ↦ ?_)
  dsimp [α]
  simp

/-- Evaluating `(colimit (F ⋙ yoneda)).obj (op b)` via `Functor.ColimitType`. -/
private noncomputable def evalColimitYonedaEquiv {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) (b : B) :
    (Limits.colimit (F ⋙ yoneda)).obj (op b) ≃
      ((F ⋙ yoneda) ⋙ (evaluation _ _).obj (op b)).ColimitType :=
  (preservesColimitIso ((evaluation Bᵒᵖ (Type u)).obj (op b)) (F ⋙ yoneda)).toEquiv.trans
    (Types.colimitEquivColimitType _)

private lemma evalColimitYonedaEquiv_ι {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) (b : B) (x : X) (v : b ⟶ F.obj x) :
    evalColimitYonedaEquiv F b (((colimit.ι (F ⋙ yoneda) x).app (op b)) v) =
      ((F ⋙ yoneda) ⋙ (evaluation _ _).obj (op b)).ιColimitType x v := by
  dsimp [evalColimitYonedaEquiv]
  have h1 := congrArg (fun g ↦ g v)
    (ι_preservesColimitIso_hom ((evaluation Bᵒᵖ (Type u)).obj (op b)) (F ⋙ yoneda) x)
  dsimp at h1
  rw [h1]
  exact Types.colimitEquivColimitType_apply
    ((F ⋙ yoneda) ⋙ (evaluation Bᵒᵖ (Type u)).obj (op b)) x v

/-- Relation `ColimitTypeRel` for `(F ⋙ yoneda) ⋙ ev_{op b}` matches `SameComponent` on
`StructuredArrow b F`. -/
private lemma colimitTypeRel_iff_sameComponent {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) (b : B)
    (x x' : X) (v : b ⟶ F.obj x) (v' : b ⟶ F.obj x') :
    Relation.EqvGen ((F ⋙ yoneda) ⋙ (evaluation Bᵒᵖ (Type u)).obj (op b)).ColimitTypeRel
        ⟨x, v⟩ ⟨x', v'⟩ ↔
      SameComponent (StructuredArrow.mk v : StructuredArrow b F)
        (StructuredArrow.mk v' : StructuredArrow b F) := by
  constructor
  · have hmain : ∀ p q : Σ x : X, ((F ⋙ yoneda) ⋙
        (evaluation Bᵒᵖ (Type u)).obj (op b)).obj x,
        Relation.EqvGen ((F ⋙ yoneda) ⋙ (evaluation Bᵒᵖ (Type u)).obj (op b)).ColimitTypeRel
          p q →
        SameComponent (StructuredArrow.mk (p.2 : b ⟶ F.obj p.1) : StructuredArrow b F)
          (StructuredArrow.mk (q.2 : b ⟶ F.obj q.1) : StructuredArrow b F) := by
      intro p q h
      induction h with
      | rel p q hpq =>
        rcases hpq with ⟨g, hg⟩
        refine Relation.EqvGen.rel _ _ ⟨StructuredArrow.homMk g ?_⟩
        simpa using hg.symm
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact hmain ⟨x, v⟩ ⟨x', v'⟩
  · intro h
    let e : StructuredArrow b F → Σ x : X, ((F ⋙ yoneda) ⋙
        (evaluation Bᵒᵖ (Type u)).obj (op b)).obj x :=
      fun s ↦ ⟨s.right, s.hom⟩
    have hmain : ∀ s t : StructuredArrow b F, SameComponent s t →
        Relation.EqvGen ((F ⋙ yoneda) ⋙ (evaluation Bᵒᵖ (Type u)).obj (op b)).ColimitTypeRel
          (e s) (e t) := by
      intro s t hst
      induction hst with
      | rel u w huw =>
        rcases huw with ⟨g⟩
        exact Relation.EqvGen.rel _ _ ⟨g.right, by simp [e]⟩
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    exact hmain (StructuredArrow.mk v) (StructuredArrow.mk v') h

private lemma colimit_ι_eq_iff_sameComponent {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) (b : B)
    (x x' : X) (v : b ⟶ F.obj x) (v' : b ⟶ F.obj x') :
    (colimit.ι (F ⋙ yoneda) x).app (op b) v = (colimit.ι (F ⋙ yoneda) x').app (op b) v' ↔
      SameComponent (StructuredArrow.mk v : StructuredArrow b F)
        (StructuredArrow.mk v' : StructuredArrow b F) := by
  rw [← (evalColimitYonedaEquiv F b).injective.eq_iff,
    evalColimitYonedaEquiv_ι, evalColimitYonedaEquiv_ι,
    Functor.ιColimitType_eq_iff, colimitTypeRel_iff_sameComponent]

private lemma colimit_ι_jointly_surjective {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) (b : B)
    (z : (Limits.colimit (F ⋙ yoneda)).obj (op b)) :
    ∃ (x : X) (v : b ⟶ F.obj x), (colimit.ι (F ⋙ yoneda) x).app (op b) v = z := by
  obtain ⟨x, v, h⟩ := Functor.ιColimitType_jointly_surjective _ (evalColimitYonedaEquiv F b z)
  refine ⟨x, v, (evalColimitYonedaEquiv F b).injective ?_⟩
  rw [evalColimitYonedaEquiv_ι, h]

private lemma colimit_map_ι_apply {X B : Type u}
    [SmallCategory X] [SmallCategory B] (F : X ⥤ B) {b b' : B} (s : b' ⟶ b)
    (x : X) (v : b ⟶ F.obj x) :
    (Limits.colimit (F ⋙ yoneda)).map s.op ((colimit.ι (F ⋙ yoneda) x).app (op b) v) =
      (colimit.ι (F ⋙ yoneda) x).app (op b') (s ≫ v) := by
  have h := congrArg (fun g ↦ g v) ((colimit.ι (F ⋙ yoneda) x).naturality s.op)
  simpa using h.symm

/-- If a natural transformation `τ : F₁ ⟶ F₂` between colimit-preserving functors on presheaves
is an isomorphism on representables, then it is an isomorphism on all presheaves. -/
private lemma isIso_of_isIso_yoneda {C : Type u} [SmallCategory C]
    {ℰ : Type*} [Category.{u} ℰ]
    {F₁ F₂ : (Cᵒᵖ ⥤ Type u) ⥤ ℰ}
    [PreservesColimitsOfSize.{u, u} F₁] [PreservesColimitsOfSize.{u, u} F₂]
    (τ : F₁ ⟶ F₂) (hτ : ∀ c : C, IsIso (τ.app (yoneda.obj c))) :
    IsIso τ := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro P
  let c := Functor.Elements.yonedaCocone P
  let hc : IsColimit c := Functor.Elements.isColimitYonedaCocone P
  let hc₁ : IsColimit (F₁.mapCocone c) := isColimitOfPreserves F₁ hc
  let hc₂ : IsColimit (F₂.mapCocone c) := isColimitOfPreserves F₂ hc
  have : IsIso (Functor.whiskerLeft ((Functor.Elements.π P).leftOp ⋙ yoneda) τ) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro j
    exact hτ j.unop.1.unop
  let α := asIso (Functor.whiskerLeft ((Functor.Elements.π P).leftOp ⋙ yoneda) τ)
  let c₂' : Cocone (((Functor.Elements.π P).leftOp ⋙ yoneda) ⋙ F₁) :=
    (Cocone.precompose α.hom).obj (F₂.mapCocone c)
  have hc₂' : IsColimit c₂' := (IsColimit.precomposeHomEquiv α (F₂.mapCocone c)).symm hc₂
  let isoP : F₁.obj P ≅ F₂.obj P := hc₁.coconePointUniqueUpToIso hc₂'
  have hEq : τ.app P = isoP.hom := by
    refine hc₁.hom_ext (fun j ↦ ?_)
    have hcomp := hc₁.comp_coconePointUniqueUpToIso_hom hc₂' j
    dsimp [isoP, c₂', α] at hcomp ⊢
    rw [hcomp]
    exact τ.naturality (c.ι.app j)
  rw [hEq]
  infer_instance

end Helpers

/-! ## Section 3.1: Exact squares and Guitart exactness (Definition 3.1.1 & Division 3.1.1) -/

section ExactSquares

/-- **Definition 3.1.1**: A lax square `φ : f ⋙ k ⟶ g ⋙ h` of functors between small categories
is *exact* (satisfies the Beck–Chevalley condition) if its canonical flat cross-adjoint
transformation `crossAdjointFlat φ : rest g ⋙ lext f ⟶ lext h ⋙ rest k` is an isomorphism. -/
@[expose]
def IsExactSquare {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) : Prop :=
  IsIso (crossAdjointFlat φ)

theorem isExactSquare_def {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ = IsIso (crossAdjointFlat φ) := rfl

@[simp] theorem isExactSquare_iff {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ ↔ IsIso (crossAdjointFlat φ) := Iff.rfl

/-- The comma comparison functor `φ ↓ c : (G ↓ c) ⥤ (K ↓ h(c))` associated to a lax square
`φ : f ⋙ K ⟶ G ⋙ h` and an object `c : C`, sending `(a, u : G(a) ⟶ c)` to
`(f(a), φ_a ≫ h(u) : K(f(a)) ⟶ h(c))`. It commutes strictly over `B`. -/
@[expose, simps]
def commaComparison {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {f : A ⥤ B} {G : A ⥤ C} {K : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ K ⟶ G ⋙ h) (c : C) :
    CostructuredArrow G c ⥤ CostructuredArrow K (h.obj c) where
  obj x := CostructuredArrow.mk (φ.app x.left ≫ h.map x.hom)
  map {x y} u := CostructuredArrow.homMk (f.map u.left) (by
    have hnat := φ.naturality u.left
    dsimp at hnat ⊢
    rw [← Category.assoc, hnat, Category.assoc, ← h.map_comp, CostructuredArrow.w u])

/-- Strict triangle over `B`: `CostructuredArrow.proj G c ⋙ f = commaComparison φ c ⋙
CostructuredArrow.proj K (h.obj c)`. -/
theorem commaComparison_comp_proj {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    {f : A ⥤ B} {G : A ⥤ C} {K : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ K ⟶ G ⋙ h) (c : C) :
    CostructuredArrow.proj G c ⋙ f =
      commaComparison φ c ⋙ CostructuredArrow.proj K (h.obj c) := rfl

/-- The presheaf-level colimit comparison morphism induced by a morphism of diagrams
`(G, ξ)` over `B`. -/
noncomputable def presheafColimDiagramMap {X Y B : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory B]
    {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H) :
    Limits.colimit (F ⋙ yoneda) ⟶ Limits.colimit (H ⋙ yoneda) :=
  colimit.desc (F ⋙ yoneda)
    { pt := Limits.colimit (H ⋙ yoneda)
      ι :=
        { app := fun x ↦ yoneda.map (ξ.app x) ≫ colimit.ι (H ⋙ yoneda) (G.obj x)
          naturality := fun {x₁ x₂} u ↦ by
            dsimp
            rw [Category.comp_id, ← Category.assoc, ← yoneda.map_comp, ξ.naturality u,
              yoneda.map_comp, Category.assoc]
            simpa using congrArg (yoneda.map (ξ.app x₁) ≫ ·)
              (colimit.w (H ⋙ yoneda) (G.map u)) } }

private lemma presheafColimDiagramMap_ι_app {X Y B : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory B]
    {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H)
    (b : B) (x : X) (v : b ⟶ F.obj x) :
    (presheafColimDiagramMap G ξ).app (op b) ((colimit.ι (F ⋙ yoneda) x).app (op b) v) =
      (colimit.ι (H ⋙ yoneda) (G.obj x)).app (op b) (v ≫ ξ.app x) := by
  change (colimit.ι (F ⋙ yoneda) x ≫ presheafColimDiagramMap G ξ).app (op b) v = _
  unfold presheafColimDiagramMap
  rw [colimit.ι_desc]
  simp

/-- Key action formula: under the canonical colimit identifications at `yoneda.obj c`, the
component `(crossAdjointFlat φ).app (yoneda.obj c)` agrees with
`presheafColimDiagramMap (commaComparison φ c) (𝟙 _)`. -/
private lemma crossAdjointFlat_yoneda_comm {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {G : A ⥤ C} {K : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ K ⟶ G ⋙ h) (c : C) :
    let F₀ := commaComparison φ c ⋙ CostructuredArrow.proj K (h.obj c)
    let eL : Limits.colimit (F₀ ⋙ yoneda) ≅
        (lext f).obj ((rest G).obj (yoneda.obj c)) :=
      (colimit.isColimit (F₀ ⋙ yoneda)).coconePointUniqueUpToIso
        (isColimitLextRestYonedaCocone f G c)
    let eR : Limits.colimit (CostructuredArrow.proj K (h.obj c) ⋙ yoneda) ≅
        (rest K).obj ((lext h).obj (yoneda.obj c)) :=
      (colimit.isColimit _).coconePointUniqueUpToIso
        (isColimitCostructuredArrowCocone K (h.obj c)) ≪≫
        (rest K).mapIso ((lextYonedaIso h).app c).symm
    eL.hom ≫ (crossAdjointFlat φ).app (yoneda.obj c) =
      presheafColimDiagramMap (F := F₀) (H := CostructuredArrow.proj K (h.obj c))
        (commaComparison φ c) (𝟙 F₀) ≫ eR.hom := by
  intro F₀ eL eR
  refine colimit.hom_ext (fun x ↦ ?_)
  have hL : colimit.ι (F₀ ⋙ yoneda) x ≫ eL.hom =
      (lextRestYonedaCocone f G c).ι.app x :=
    colimit.comp_coconePointUniqueUpToIso_hom (isColimitLextRestYonedaCocone f G c) x
  have hR : colimit.ι (CostructuredArrow.proj K (h.obj c) ⋙ yoneda)
        ((commaComparison φ c).obj x) ≫ eR.hom =
      (costructuredArrowCocone K (h.obj c)).ι.app ((commaComparison φ c).obj x) ≫
        (rest K).map ((lextYonedaIso h).inv.app c) := by
    dsimp [eR]
    rw [← Category.assoc]
    congr 1
    exact colimit.comp_coconePointUniqueUpToIso_hom
      (isColimitCostructuredArrowCocone K (h.obj c)) _
  have hdesc : colimit.ι (F₀ ⋙ yoneda) x ≫
      presheafColimDiagramMap (F := F₀) (H := CostructuredArrow.proj K (h.obj c))
        (commaComparison φ c) (𝟙 F₀) =
      colimit.ι (CostructuredArrow.proj K (h.obj c) ⋙ yoneda) ((commaComparison φ c).obj x) := by
    unfold presheafColimDiagramMap
    rw [colimit.ι_desc]
    simp
  rw [← Category.assoc, hL, ← Category.assoc, hdesc, hR]
  rw [← cancel_mono ((rest K).map ((lextYonedaIso h).hom.app c))]
  change ((lextYonedaIso f).inv.app x.left ≫ (lext f).map (yonedaEquiv.symm x.hom)) ≫
      (crossAdjointFlat φ).app (yoneda.obj c) ≫ (rest K).map ((lextYonedaIso h).hom.app c) =
    (yonedaEquiv.symm (φ.app x.left ≫ h.map x.hom) :
        yoneda.obj (f.obj x.left) ⟶ (rest K).obj (yoneda.obj (h.obj c))) ≫
      (rest K).map ((lextYonedaIso h).inv.app c) ≫ (rest K).map ((lextYonedaIso h).hom.app c)
  rw [← (rest K).map_comp, Iso.inv_hom_id_app,
    show (rest K).map (𝟙 ((h ⋙ yoneda).obj c)) = 𝟙 _ from (rest K).map_id _]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id]
  apply yonedaEquiv.injective
  dsimp [yonedaEquiv]
  rw [lextYonedaIso_inv_app_id]
  have hnat_f := congrArg (fun α : yoneda.obj x.left ⟶ _ ↦ α.app (op x.left) (𝟙 x.left))
    (f.op.lanUnit.naturality ((costructuredArrowCocone G c).ι.app x))
  dsimp [yonedaEquiv] at hnat_f
  rw [G.map_id, Category.id_comp] at hnat_f
  dsimp
  rw [← hnat_f]
  have huniv := ((crossAdjointFlat_universal φ (yoneda.obj c)
    ((crossAdjointFlat φ).app (yoneda.obj c))).mp rfl)
  have hstep2 := congrArg (fun α : (rest G).obj (yoneda.obj c) ⟶ _ ↦ α.app (op x.left) x.hom) huniv
  dsimp [Functor.LeftExtension.compTwoSquare] at hstep2
  rw [hstep2]
  have hnat_h := congrArg (fun g ↦ g ((h.op.lanUnit.app (yoneda.obj c)).app (op (G.obj x.left))
    x.hom)) (((lextYonedaIso h).hom.app c).naturality (φ.app x.left).op)
  dsimp at hnat_h
  rw [hnat_h, lextYonedaIso_hom_app_lanUnit]; simp

/-- Component formula at `op b` for `eL.hom ≫ (crossAdjointFlat φ).app (yoneda.obj c) ≫
(rest K).map ((lextYonedaIso h).hom.app c)`. -/
private lemma crossAdjointFlat_yoneda_eval {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {G : A ⥤ C} {K : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ K ⟶ G ⋙ h)
    (c : C) (b : B) (x : CostructuredArrow G c) (s : b ⟶ f.obj x.left) :
    let eL : Limits.colimit ((CostructuredArrow.proj G c ⋙ f) ⋙ yoneda) ≅
        (lext f).obj ((rest G).obj (yoneda.obj c)) :=
      (colimit.isColimit _).coconePointUniqueUpToIso (isColimitLextRestYonedaCocone f G c)
    ((eL.hom ≫ (crossAdjointFlat φ).app (yoneda.obj c) ≫
        (rest K).map ((lextYonedaIso h).hom.app c)).app (op b))
      ((colimit.ι ((CostructuredArrow.proj G c ⋙ f) ⋙ yoneda) x).app (op b) s) =
      K.map s ≫ φ.app x.left ≫ h.map x.hom := by
  intro eL
  let F₀ := commaComparison φ c ⋙ CostructuredArrow.proj K (h.obj c)
  have hcomp : ((colimit.isColimit (F₀ ⋙ yoneda)).coconePointUniqueUpToIso
        (isColimitLextRestYonedaCocone f G c)).hom ≫
      (crossAdjointFlat φ).app (yoneda.obj c) ≫
      (rest K).map ((lextYonedaIso h).hom.app c) =
      presheafColimDiagramMap (F := F₀) (H := CostructuredArrow.proj K (h.obj c))
        (commaComparison φ c) (𝟙 F₀) ≫
        ((colimit.isColimit _).coconePointUniqueUpToIso
          (isColimitCostructuredArrowCocone K (h.obj c))).hom := by
    rw [← Category.assoc, crossAdjointFlat_yoneda_comm φ c, Category.assoc]
    congr 1; dsimp; rw [Category.assoc, ← Functor.whiskerLeft_comp, Iso.inv_hom_id_app]; simp
  change ((((colimit.isColimit (F₀ ⋙ yoneda)).coconePointUniqueUpToIso
        (isColimitLextRestYonedaCocone f G c)).hom ≫
      (crossAdjointFlat φ).app (yoneda.obj c) ≫
      (rest K).map ((lextYonedaIso h).hom.app c)).app (op b))
    ((colimit.ι (F₀ ⋙ yoneda) x).app (op b) s) = _
  rw [hcomp]
  have hι1 := presheafColimDiagramMap_ι_app (F := F₀)
    (H := CostructuredArrow.proj K (h.obj c)) (commaComparison φ c) (𝟙 F₀) b x s
  change (((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitCostructuredArrowCocone K (h.obj c))).hom.app (op b))
    ((presheafColimDiagramMap (F := F₀) (H := CostructuredArrow.proj K (h.obj c))
        (commaComparison φ c) (𝟙 F₀)).app (op b)
      ((colimit.ι (F₀ ⋙ yoneda) x).app (op b) s)) = _
  rw [hι1]
  have hι := congrArg (fun α : yoneda.obj (f.obj x.left) ⟶ _ ↦ α.app (op b) s)
    (colimit.comp_coconePointUniqueUpToIso_hom
      (isColimitCostructuredArrowCocone K (h.obj c)) ((commaComparison φ c).obj x))
  dsimp only [F₀, commaComparison, Functor.comp_obj, CostructuredArrow.proj_obj,
    CostructuredArrow.mk_left, NatTrans.id_app]
  rw [Category.comp_id]; exact hι

/-- **Division 3.1.1 (Guitart exactness)**: A lax square `φ : f ⋙ k ⟶ g ⋙ h` is exact if and only
if the corresponding `TwoSquare f g k h` is Guitart exact. -/
theorem isExactSquare_iff_guitartExact {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ ↔ (TwoSquare.mk f g k h φ).GuitartExact := by
  let w₀ : TwoSquare f g k h := TwoSquare.mk f g k h φ
  constructor
  · intro hExact
    rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
    intro b c u
    have : IsIso (crossAdjointFlat φ) := hExact
    let eL := (colimit.isColimit
      ((CostructuredArrow.proj g c ⋙ f) ⋙ yoneda)).coconePointUniqueUpToIso
        (isColimitLextRestYonedaCocone f g c)
    let θ : Limits.colimit ((CostructuredArrow.proj g c ⋙ f) ⋙ yoneda) ⟶
        (rest k).obj (yoneda.obj (h.obj c)) :=
      eL.hom ≫ (crossAdjointFlat φ).app (yoneda.obj c) ≫ (rest k).map ((lextYonedaIso h).hom.app c)
    have : IsIso θ := inferInstance
    have hbij : Function.Bijective (θ.app (op b)) :=
      (isIso_iff_bijective _).mp (inferInstance : IsIso (θ.app (op b)))
    have hθ_eval : ∀ (x : CostructuredArrow g c) (s : b ⟶ f.obj x.left),
        θ.app (op b) ((colimit.ι ((CostructuredArrow.proj g c ⋙ f) ⋙ yoneda) x).app (op b) s) =
          k.map s ≫ φ.app x.left ≫ h.map x.hom := crossAdjointFlat_yoneda_eval φ c b
    have hNonempty : Nonempty (w₀.StructuredArrowRightwards u) := by
      obtain ⟨z, hz⟩ := hbij.2 u
      obtain ⟨x, s, rfl⟩ := colimit_ι_jointly_surjective (CostructuredArrow.proj g c ⋙ f) b z
      rw [hθ_eval x s] at hz
      exact ⟨TwoSquare.StructuredArrowRightwards.mk w₀ u x.left s x.hom hz⟩
    have hZig : ∀ d₁ d₂ : w₀.StructuredArrowRightwards u, Zigzag d₁ d₂ := fun d₁ d₂ ↦ by
      obtain ⟨a₁, s₁, t₁, h₁, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective d₁
      obtain ⟨a₂, s₂, t₂, h₂, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective d₂
      let x₁ : CostructuredArrow g c := CostructuredArrow.mk t₁
      let x₂ : CostructuredArrow g c := CostructuredArrow.mk t₂
      have heq_ι := hbij.1 (show θ.app (op b)
            ((colimit.ι ((CostructuredArrow.proj g c ⋙ f) ⋙ yoneda) x₁).app (op b) s₁) =
          θ.app (op b)
            ((colimit.ι ((CostructuredArrow.proj g c ⋙ f) ⋙ yoneda) x₂).app (op b) s₂) by
        rw [hθ_eval x₁ s₁, hθ_eval x₂ s₂]; exact h₁.trans h₂.symm)
      have hsc := (colimit_ι_eq_iff_sameComponent (CostructuredArrow.proj g c ⋙ f) b
        x₁ x₂ s₁ s₂).mp heq_ι
      let liftObj : ∀ (p : StructuredArrow b (CostructuredArrow.proj g c ⋙ f)),
          k.map p.hom ≫ φ.app p.right.left ≫ h.map p.right.hom = u →
          w₀.StructuredArrowRightwards u := fun p hp ↦
        TwoSquare.StructuredArrowRightwards.mk w₀ u p.right.left p.hom p.right.hom hp
      have hinv : ∀ {p q : StructuredArrow b (CostructuredArrow.proj g c ⋙ f)}, (p ⟶ q) →
          k.map p.hom ≫ φ.app p.right.left ≫ h.map p.right.hom =
            k.map q.hom ≫ φ.app q.right.left ≫ h.map q.right.hom := by
        intro p q m
        have hm1 : p.hom ≫ f.map m.right.left = q.hom := by simpa using StructuredArrow.w m
        have hm2 : g.map m.right.left ≫ q.right.hom = p.right.hom := CostructuredArrow.w m.right
        have hnat := φ.naturality m.right.left; dsimp at hnat
        rw [← hm1, k.map_comp, Category.assoc, ← Category.assoc (k.map (f.map _)), hnat,
          Category.assoc, ← h.map_comp, hm2]
      have hlift : ∀ {p q : StructuredArrow b (CostructuredArrow.proj g c ⋙ f)},
          SameComponent p q →
          ∀ (hp : k.map p.hom ≫ φ.app p.right.left ≫ h.map p.right.hom = u)
            (hq : k.map q.hom ≫ φ.app q.right.left ≫ h.map q.right.hom = u),
          Zigzag (liftObj p hp) (liftObj q hq) := by
        intro p q hpq
        induction hpq with
        | rel p q hrel =>
          intro hp hq; rcases hrel with ⟨m⟩
          refine Zigzag.of_hom (StructuredArrow.homMk (CostructuredArrow.homMk m.right.left
            (CostructuredArrow.w m.right)) ?_)
          ext; dsimp [liftObj]; simpa using StructuredArrow.w m
        | refl p => intro _ _; exact Zigzag.refl _
        | symm p q _ ih => intro hp hq; exact Zigzag.symm (ih hq hp)
        | trans p r q hpr hrq ih1 ih2 =>
          intro hp hq
          have hr : k.map r.hom ≫ φ.app r.right.left ≫ h.map r.right.hom = u := by
            have hconst : ∀ {p' q' : StructuredArrow b (CostructuredArrow.proj g c ⋙ f)},
                SameComponent p' q' →
                k.map p'.hom ≫ φ.app p'.right.left ≫ h.map p'.right.hom =
                  k.map q'.hom ≫ φ.app q'.right.left ≫ h.map q'.right.hom := by
              intro p' q' h'
              induction h' with
              | rel _ _ hm => rcases hm with ⟨m⟩; exact hinv m
              | refl _ => rfl
              | symm _ _ _ ih' => exact ih'.symm
              | trans _ _ _ _ _ ih'1 ih'2 => exact ih'1.trans ih'2
            exact (hconst hpr).symm.trans hp
          exact (ih1 hp hr).trans (ih2 hr hq)
      exact hlift hsc h₁ h₂
    exact @zigzag_isConnected _ _ hNonempty hZig
  · intro hGuitart
    have : w₀.GuitartExact := hGuitart
    have : w₀.op.GuitartExact := (TwoSquare.guitartExact_op_iff w₀).mpr hGuitart
    rw [IsExactSquare, crossAdjointFlat_eq_lanBaseChange]; infer_instance

/-- **Division 3.1.1 (Opposite Guitart exactness)**: `φ` is exact if and only if the transposed
opposite `TwoSquare g.op f.op h.op k.op φ.op` is Guitart exact. -/
theorem isExactSquare_iff_guitartExact_op {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ ↔ (TwoSquare.mk g.op f.op h.op k.op (NatTrans.op φ)).GuitartExact := by
  rw [isExactSquare_iff_guitartExact]
  exact (TwoSquare.guitartExact_op_iff (TwoSquare.mk f g k h φ)).symm

/-- **Division 3.1.1 (Finality characterization)**: A lax square `φ : f ⋙ k ⟶ g ⋙ h` is exact if
and only if for every `c : C`, the comma comparison functor `g ↓ c ⥤ k ↓ h(c)` is final. -/
theorem isExactSquare_iff_final_costructuredArrow {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ ↔
      ∀ c : C, ((TwoSquare.mk f g k h φ).costructuredArrowRightwards c).Final := by
  rw [isExactSquare_iff_guitartExact, TwoSquare.guitartExact_iff_final]

/-- **Division 3.1.1 (Twisted decomposition & zigzag characterization)**: A lax square
`φ : f ⋙ k ⟶ g ⋙ h` is exact if and only if every arrow `u : k(b) ⟶ h(c)` admits a twisted
decomposition `k(s) ≫ φ_a ≫ h(t) = u` and any two such decompositions are connected by a zigzag. -/
theorem isExactSquare_iff_twisted_decomposition_zigzag {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    IsExactSquare φ ↔
      ∀ {b : B} {c : C} (u : k.obj b ⟶ h.obj c),
        (∃ (a : A) (s : b ⟶ f.obj a) (t : g.obj a ⟶ c),
          k.map s ≫ φ.app a ≫ h.map t = u) ∧
        ∀ (d₁ d₂ : (TwoSquare.mk f g k h φ).StructuredArrowRightwards u), Zigzag d₁ d₂ := by
  rw [isExactSquare_iff_guitartExact, TwoSquare.guitartExact_iff_isConnected_rightwards]
  constructor
  · intro hG b c u
    have hConn := hG u
    obtain ⟨d⟩ := hConn.is_nonempty
    obtain ⟨a, s, t, hst, _⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective d
    exact ⟨⟨a, s, t, hst⟩, fun d₁ d₂ ↦ isPreconnected_zigzag d₁ d₂⟩
  · intro hCond b c u
    obtain ⟨⟨a, s, t, hst⟩, hzig⟩ := hCond u
    have : Nonempty ((TwoSquare.mk f g k h φ).StructuredArrowRightwards u) :=
      ⟨TwoSquare.StructuredArrowRightwards.mk _ u a s t hst⟩
    exact zigzag_isConnected hzig

end ExactSquares

/-! ## Section 3.1: Locally exact squares and relative `L`-cofinality -/

section LocallyExact

/-- **Definition 3.1.2**: A lax square `φ : f ⋙ K ⟶ G ⋙ h` between small sites (with `f, h`
morphisms of sites and `G, K` comorphisms of sites) is *locally exact* if its induced sheaf-level
cross-adjoint transformation `sheafCrossAdjointFlat φ` is an isomorphism. -/
@[expose]
def IsLocallyExactSquare {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) : Prop :=
  let _ := f.isSiteMorphism
  let _ := h.isSiteMorphism
  IsIso (sheafCrossAdjointFlat φ)

theorem isLocallyExactSquare_def {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    IsLocallyExactSquare φ =
      (let _ := f.isSiteMorphism; let _ := h.isSiteMorphism; IsIso (sheafCrossAdjointFlat φ)) :=
  rfl

@[simp] theorem isLocallyExactSquare_iff {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    IsLocallyExactSquare φ ↔
      (let _ := f.isSiteMorphism; let _ := h.isSiteMorphism; IsIso (sheafCrossAdjointFlat φ)) :=
  Iff.rfl

/-- A natural transformation `τ` out of `Sheaf J (Type u)` is an isomorphism if and only if
`Functor.whiskerLeft (presheafToSheaf J (Type u)) τ` is an isomorphism. -/
theorem isIso_iff_isIso_whiskerLeft_presheafToSheaf {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) {ℰ : Type*} [Category* ℰ]
    {F₁ F₂ : Sheaf J (Type u) ⥤ ℰ} (τ : F₁ ⟶ F₂) :
    IsIso τ ↔ IsIso (Functor.whiskerLeft (presheafToSheaf J (Type u)) τ) := by
  constructor
  · intro _; infer_instance
  · intro h
    rw [NatTrans.isIso_iff_isIso_app] at h ⊢
    intro X
    have hε : IsIso ((sheafificationAdjunction J (Type u)).counit.app X) := inferInstance
    let e : (presheafToSheaf J (Type u)).obj X.obj ≅ X :=
      asIso ((sheafificationAdjunction J (Type u)).counit.app X)
    have hnat := τ.naturality e.hom
    have : IsIso (τ.app ((presheafToSheaf J (Type u)).obj X.obj)) := h X.obj
    have hEq : τ.app X = F₁.map e.inv ≫ τ.app ((presheafToSheaf J (Type u)).obj X.obj) ≫
        F₂.map e.hom := by
      rw [← hnat, ← Category.assoc, ← F₁.map_comp, e.inv_hom_id, F₁.map_id, Category.id_comp]
    rw [hEq]
    infer_instance

private lemma isIso_comp_iff_left {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞}
    (u : X ⟶ Y) (v : Y ⟶ Z) [IsIso v] : IsIso (u ≫ v) ↔ IsIso u :=
  ⟨fun _ ↦ IsIso.of_isIso_comp_right u v, fun _ ↦ inferInstance⟩

private lemma isIso_comp_iff_right {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞}
    (u : X ⟶ Y) (v : Y ⟶ Z) [IsIso u] : IsIso (u ≫ v) ↔ IsIso v :=
  ⟨fun _ ↦ IsIso.of_isIso_comp_left u v, fun _ ↦ inferInstance⟩

/-- Key bridge: `IsLocallyExactSquare φ` holds if and only if `presheafToSheaf B.topology (Type u)`
inverts `(crossAdjointFlat φ).app P` for every presheaf `P : C.catᵒᵖ ⥤ Type u`. -/
theorem isLocallyExactSquare_iff_forall_isIso_sheafify_crossAdjointFlat
    {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    IsLocallyExactSquare φ ↔
      ∀ P : C.catᵒᵖ ⥤ Type u,
        IsIso ((presheafToSheaf B.topology (Type u)).map ((crossAdjointFlat φ).app P)) := by
  let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
  rw [isLocallyExactSquare_iff, isIso_iff_isIso_whiskerLeft_presheafToSheaf C.topology]
  have hcomp := sheafCrossAdjointFlat_comp_presheafToSheaf φ
  dsimp only at hcomp; rw [← crossAdjointFlat_eq_lanBaseChange] at hcomp
  let isoL₁ := Functor.isoWhiskerLeft (rest G.functor) (sheafPullbackPresheafIso f).symm
  let isoL₂ := Functor.isoWhiskerRight (sheafPullbackCocontinuousPresheafIso G)
    (f.functor.sheafPullback (Type u) A.topology B.topology)
  let isoR₁ := Functor.isoWhiskerLeft (lext h.functor) (sheafPullbackCocontinuousPresheafIso K)
  let isoR₂ := Functor.isoWhiskerRight (sheafPullbackPresheafIso h).symm
    (K.functor.sheafPullbackCocontinuous (Type u) B.topology D.topology)
  let τ := Functor.whiskerRight (crossAdjointFlat φ) (presheafToSheaf B.topology (Type u))
  have h1 : isoL₁.hom ≫ isoL₂.hom ≫
      Functor.whiskerLeft (presheafToSheaf C.topology (Type u)) (sheafCrossAdjointFlat φ) =
      τ ≫ isoR₁.hom ≫ isoR₂.hom := hcomp
  have hIsoIff : IsIso (Functor.whiskerLeft (presheafToSheaf C.topology (Type u))
      (sheafCrossAdjointFlat φ)) ↔ IsIso τ :=
    calc
      IsIso (Functor.whiskerLeft (presheafToSheaf C.topology (Type u)) (sheafCrossAdjointFlat φ))
          ↔ IsIso (isoL₁.hom ≫ isoL₂.hom ≫
              Functor.whiskerLeft (presheafToSheaf C.topology (Type u))
                (sheafCrossAdjointFlat φ)) := by
            rw [isIso_comp_iff_right, isIso_comp_iff_right]
      _ ↔ IsIso (τ ≫ isoR₁.hom ≫ isoR₂.hom) := by rw [h1]
      _ ↔ IsIso τ := by rw [isIso_comp_iff_left]
  exact hIsoIff.trans (NatTrans.isIso_iff_isIso_app τ)

/-- Every exact square between small sites is locally exact. -/
theorem isLocallyExactSquare_of_isExactSquare {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor)
    (hExact : IsExactSquare φ) : IsLocallyExactSquare φ := by
  rw [isLocallyExactSquare_iff_forall_isIso_sheafify_crossAdjointFlat]
  have : IsIso (crossAdjointFlat φ) := hExact
  intro P; infer_instance

/-- The sheaf-level colimit comparison morphism in `Sheaf L (Type u)` induced by a morphism of
diagrams `(G, ξ)` over a site `(B, L)`. -/
noncomputable def colimDiagramMap {X Y B : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory B]
    (L : GrothendieckTopology B) {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H) :
    Limits.colimit ((F ⋙ yoneda) ⋙ presheafToSheaf L (Type u)) ⟶
      Limits.colimit ((H ⋙ yoneda) ⋙ presheafToSheaf L (Type u)) :=
  colimit.desc ((F ⋙ yoneda) ⋙ presheafToSheaf L (Type u))
    { pt := Limits.colimit ((H ⋙ yoneda) ⋙ presheafToSheaf L (Type u))
      ι :=
        { app := fun x ↦ (presheafToSheaf L (Type u)).map (yoneda.map (ξ.app x)) ≫
            colimit.ι ((H ⋙ yoneda) ⋙ presheafToSheaf L (Type u)) (G.obj x)
          naturality := fun {x₁ x₂} u ↦ by
            dsimp
            rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, ← yoneda.map_comp,
              ξ.naturality u, yoneda.map_comp, Functor.map_comp, Category.assoc]
            simpa using congrArg
              ((presheafToSheaf L (Type u)).map (yoneda.map (ξ.app x₁)) ≫ ·)
              (colimit.w ((H ⋙ yoneda) ⋙ presheafToSheaf L (Type u)) (G.map u)) } }

/-- Compatibility of `colimDiagramMap` with sheafification of `presheafColimDiagramMap`. -/
private lemma colimDiagramMap_comp_preservesColimitIso {X Y B : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory B]
    (L : GrothendieckTopology B) {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H) :
    (preservesColimitIso (presheafToSheaf L (Type u)) (F ⋙ yoneda)).inv ≫
        (presheafToSheaf L (Type u)).map (presheafColimDiagramMap G ξ) ≫
        (preservesColimitIso (presheafToSheaf L (Type u)) (H ⋙ yoneda)).hom =
      colimDiagramMap L G ξ := by
  refine colimit.hom_ext (fun x ↦ ?_)
  rw [← Category.assoc, ι_preservesColimitIso_inv, ← Category.assoc, ← Functor.map_comp,
    presheafColimDiagramMap, colimit.ι_desc]
  dsimp [colimDiagramMap]
  rw [Functor.map_comp, Category.assoc, ι_preservesColimitIso_hom, colimit.ι_desc]

/-- **Proposition 3.1.3** (Caramello 2020, Lemma 2.21): For a morphism of diagrams `(G, ξ)` over a
small site `(B, L)`, the induced comparison morphism `colimDiagramMap L G ξ` between colimits of
sheafified representables is an isomorphism in `Sheaf L (Type u)` if and only if `(G, ξ)` is
relatively `L`-cofinal. -/
theorem isIso_colimDiagramMap_iff_relativelyCofinal {X Y B : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory B]
    (L : GrothendieckTopology B) {F : X ⥤ B} {H : Y ⥤ B} (G : X ⥤ Y) (ξ : F ⟶ G ⋙ H) :
    IsIso (colimDiagramMap L G ξ) ↔ RelativelyCofinal L G ξ := by
  have hIsoEquiv : IsIso (colimDiagramMap L G ξ) ↔
      IsIso ((presheafToSheaf L (Type u)).map (presheafColimDiagramMap G ξ)) := by
    rw [← colimDiagramMap_comp_preservesColimitIso L G ξ, isIso_comp_iff_right,
      isIso_comp_iff_left]
  rw [hIsoEquiv, (GrothendieckTopology.W_iff L (presheafColimDiagramMap G ξ)).symm,
    L.W_iff_isLocallyBijective (A := Type u)]
  let θ := presheafColimDiagramMap G ξ
  constructor
  · rintro ⟨hInj, hSurj⟩
    refine ⟨?_, ?_⟩
    · intro b y u
      let z := (colimit.ι (H ⋙ yoneda) y).app (op b) u
      refine ⟨⟨Presheaf.imageSieve θ z, hSurj.imageSieve_mem z, fun b' s hs ↦ ?_⟩⟩
      obtain ⟨w, hw⟩ := hs
      obtain ⟨x, t, rfl⟩ := colimit_ι_jointly_surjective F b' w
      refine ⟨x, t, (colimit_ι_eq_iff_sameComponent H b' (G.obj x) y
        (t ≫ ξ.app x) (s ≫ u)).mp ?_⟩
      rw [← presheafColimDiagramMap_ι_app G ξ b' x t, ← colimit_map_ι_apply H s y u]; exact hw
    · intro b x x' v v' hsc
      let z₁ := (colimit.ι (F ⋙ yoneda) x).app (op b) v
      let z₂ := (colimit.ι (F ⋙ yoneda) x').app (op b) v'
      have hθEq : θ.app (op b) z₁ = θ.app (op b) z₂ := by
        dsimp [z₁, z₂, θ]
        rw [presheafColimDiagramMap_ι_app, presheafColimDiagramMap_ι_app]
        exact (colimit_ι_eq_iff_sameComponent H b (G.obj x) (G.obj x')
          (v ≫ ξ.app x) (v' ≫ ξ.app x')).mpr hsc
      refine ⟨⟨Presheaf.equalizerSieve (F := Limits.colimit (F ⋙ yoneda)) z₁ z₂,
        hInj.equalizerSieve_mem z₁ z₂ hθEq, fun b' s hs ↦ ?_⟩⟩
      refine (colimit_ι_eq_iff_sameComponent F b' x x' (s ≫ v) (s ≫ v')).mp ?_
      rw [← colimit_map_ι_apply F s x v, ← colimit_map_ι_apply F s x' v']; exact hs
  · intro hRC
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · intro ⟨b⟩ z₁ z₂ hθEq
      obtain ⟨x, v, rfl⟩ := colimit_ι_jointly_surjective F b z₁
      obtain ⟨x', v', rfl⟩ := colimit_ι_jointly_surjective F b z₂
      have hsc : SameComponent
          (StructuredArrow.mk (v ≫ ξ.app x) : StructuredArrow b H)
          (StructuredArrow.mk (v' ≫ ξ.app x') : StructuredArrow b H) := by
        apply (colimit_ι_eq_iff_sameComponent H b (G.obj x) (G.obj x')
          (v ≫ ξ.app x) (v' ≫ ξ.app x')).mp
        rw [← presheafColimDiagramMap_ι_app G ξ b x v,
          ← presheafColimDiagramMap_ι_app G ξ b x' v']
        exact hθEq
      obtain ⟨⟨S, hS, hSprop⟩⟩ := hRC.inj v v' hsc
      refine L.superset_covering (fun b' s hs ↦ ?_) hS
      change (Limits.colimit (F ⋙ yoneda)).map s.op ((colimit.ι (F ⋙ yoneda) x).app (op b) v) =
        (Limits.colimit (F ⋙ yoneda)).map s.op ((colimit.ι (F ⋙ yoneda) x').app (op b) v')
      rw [colimit_map_ι_apply, colimit_map_ι_apply]
      exact (colimit_ι_eq_iff_sameComponent F b' x x' (s ≫ v) (s ≫ v')).mpr (hSprop s hs)
    · intro b z
      obtain ⟨y, u, rfl⟩ := colimit_ι_jointly_surjective H b z
      obtain ⟨⟨S, hS, hSprop⟩⟩ := hRC.surj u
      refine L.superset_covering (fun b' s hs ↦ ?_) hS
      obtain ⟨x, t, hsc⟩ := hSprop s hs
      refine ⟨(colimit.ι (F ⋙ yoneda) x).app (op b') t, ?_⟩
      change θ.app (op b') ((colimit.ι (F ⋙ yoneda) x).app (op b') t) =
        (Limits.colimit (H ⋙ yoneda)).map s.op ((colimit.ι (H ⋙ yoneda) y).app (op b) u)
      dsimp [θ]; rw [presheafColimDiagramMap_ι_app, colimit_map_ι_apply]
      exact (colimit_ι_eq_iff_sameComponent H b' (G.obj x) y (t ≫ ξ.app x) (s ≫ u)).mpr hsc

/-- **Proposition 3.1.5**: A lax square `φ : f ⋙ K ⟶ G ⋙ h` between small sites is locally exact
if and only if for every object `c : C.cat`, the comma comparison functor
`commaComparison φ c : (G ↓ c) ⥤ (K ↓ h(c))` is relatively `B.topology`-cofinal over `B.cat`. -/
theorem isLocallyExactSquare_iff_forall_relativelyCofinal {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    IsLocallyExactSquare φ ↔
      ∀ c : C.cat, RelativelyCofinal B.topology
        (F := commaComparison φ c ⋙ CostructuredArrow.proj K.functor (h.functor.obj c))
        (H := CostructuredArrow.proj K.functor (h.functor.obj c))
        (commaComparison φ c)
        (𝟙 (commaComparison φ c ⋙ CostructuredArrow.proj K.functor (h.functor.obj c))) := by
  rw [isLocallyExactSquare_iff_forall_isIso_sheafify_crossAdjointFlat]
  have hcolim_iff :
      (∀ P : C.catᵒᵖ ⥤ Type u,
        IsIso ((presheafToSheaf B.topology (Type u)).map ((crossAdjointFlat φ).app P))) ↔
      (∀ c : C.cat,
        IsIso ((presheafToSheaf B.topology (Type u)).map
          ((crossAdjointFlat φ).app (yoneda.obj c)))) := by
    constructor
    · intro hAll c; exact hAll (yoneda.obj c)
    · intro hRep P
      have : PreservesColimitsOfSize.{u, u} (rest G.functor) :=
        (G.functor.op.ranAdjunction (Type u)).leftAdjoint_preservesColimits
      have : PreservesColimitsOfSize.{u, u} (lext f.functor) :=
        (f.functor.op.lanAdjunction (Type u)).leftAdjoint_preservesColimits
      have : PreservesColimitsOfSize.{u, u} (lext h.functor) :=
        (h.functor.op.lanAdjunction (Type u)).leftAdjoint_preservesColimits
      have : PreservesColimitsOfSize.{u, u} (rest K.functor) :=
        (K.functor.op.ranAdjunction (Type u)).leftAdjoint_preservesColimits
      have : PreservesColimitsOfSize.{u, u} (presheafToSheaf B.topology (Type u)) :=
        (sheafificationAdjunction B.topology (Type u)).leftAdjoint_preservesColimits
      let τ := Functor.whiskerRight (crossAdjointFlat φ) (presheafToSheaf B.topology (Type u))
      have : IsIso τ := isIso_of_isIso_yoneda τ hRep
      exact (NatTrans.isIso_iff_isIso_app τ).mp inferInstance P
  rw [hcolim_iff]
  refine forall_congr' (fun c ↦ ?_)
  let H₀ := CostructuredArrow.proj K.functor (h.functor.obj c)
  let F₀ := commaComparison φ c ⋙ H₀
  rw [← isIso_colimDiagramMap_iff_relativelyCofinal,
    ← colimDiagramMap_comp_preservesColimitIso B.topology (F := F₀) (H := H₀)
      (commaComparison φ c) (𝟙 F₀), isIso_comp_iff_right, isIso_comp_iff_left]
  let eL : Limits.colimit (F₀ ⋙ yoneda) ≅
      (lext f.functor).obj ((rest G.functor).obj (yoneda.obj c)) :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitLextRestYonedaCocone f.functor G.functor c)
  let eR : Limits.colimit (H₀ ⋙ yoneda) ≅
      (rest K.functor).obj ((lext h.functor).obj (yoneda.obj c)) :=
    (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitCostructuredArrowCocone K.functor (h.functor.obj c)) ≪≫
      (rest K.functor).mapIso ((lextYonedaIso h.functor).app c).symm
  have hsh : (presheafToSheaf B.topology (Type u)).map eL.hom ≫
        (presheafToSheaf B.topology (Type u)).map ((crossAdjointFlat φ).app (yoneda.obj c)) =
      (presheafToSheaf B.topology (Type u)).map
          (presheafColimDiagramMap (F := F₀) (H := H₀) (commaComparison φ c) (𝟙 F₀)) ≫
        (presheafToSheaf B.topology (Type u)).map eR.hom := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (presheafToSheaf B.topology (Type u)).map (crossAdjointFlat_yoneda_comm φ c)
  calc
    IsIso ((presheafToSheaf B.topology (Type u)).map ((crossAdjointFlat φ).app (yoneda.obj c)))
        ↔ IsIso ((presheafToSheaf B.topology (Type u)).map eL.hom ≫
            (presheafToSheaf B.topology (Type u)).map ((crossAdjointFlat φ).app (yoneda.obj c))) :=
          (isIso_comp_iff_right _ _).symm
    _ ↔ IsIso ((presheafToSheaf B.topology (Type u)).map
            (presheafColimDiagramMap (F := F₀) (H := H₀) (commaComparison φ c) (𝟙 F₀)) ≫
          (presheafToSheaf B.topology (Type u)).map eR.hom) := by rw [hsh]
    _ ↔ IsIso ((presheafToSheaf B.topology (Type u)).map
          (presheafColimDiagramMap (F := F₀) (H := H₀) (commaComparison φ c) (𝟙 F₀))) :=
          isIso_comp_iff_left _ _

/-- A lax square `φ` in `(Site^♮_lax)^{h-op}` is sent by the sheafification pseudo double functor
to an invertible 2-cell in `GTopQuintetDouble` if and only if `φ` is locally exact. -/
theorem isIso_sheafMapSq_iff_isLocallyExact
    {B A D C : HorOpDouble SiteLaxDouble.{u}}
    {f : Pro B A} {K : B ⟶ D} {G : A ⟶ C} {h : Pro D C}
    (φ : Sq f K G h) :
    IsIso (sheafificationDoubleFunctor.mapSq φ) ↔ IsLocallyExactSquare φ := by
  change IsIso (sheafMapSq φ) ↔ IsLocallyExactSquare φ
  exact GeometricMorphism.isIso_iff_isIso_app (sheafMapSq φ)

end LocallyExact

end Papers.arxiv_2505_08766
