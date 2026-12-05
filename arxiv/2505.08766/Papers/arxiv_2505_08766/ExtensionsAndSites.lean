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
public import Mathlib.CategoryTheory.Functor.KanExtension.Yoneda
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Extensions, Restrictions, Morphisms, and Comorphisms of Sites

This module formalizes Section 1 of O. Caramello and A. Osmond,
*Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766`):

- **Section 1.1 (Extensions and restrictions)**:
  - Division 1.1.1: Nerve and Yoneda extensions (`rightNerve_isLeftKanExtension_yoneda`,
    `yonedaExtension_adj_rightNerve`).
  - Proposition 1.1.1: Formulas for restrictions and left/right extensions
    (`rest_iso_lan_yoneda_rightNerve`, `rest_iso_restrictedYoneda_leftNerve`,
    `rest_iso_lan_leftNerve_yoneda`, `lext_iso_lan_yoneda_leftNerve`), together with a
    standard-Lean-axioms disproof (`not_rext_iso_ran_yoneda_leftNerve`) of the fifth identity
    `rext_f = Ran_{y_C} D(1, f)` and its sharp repair (`rext_iso_restrictedYoneda_rightNerve`).
  - Division 1.1.2: Functoriality on 1-cells and 2-cells (`rest_comp_iso`, `lext_comp_iso`,
    `rext_comp_iso`, `restMap`, `lextMap`, `rextMap`).
  - Division 1.1.3 & Remark 1.1.2: Cross-adjoint squares (`crossAdjointFlat`, `crossAdjointSharp`),
    identification with `TwoSquare.lanBaseChange` / `TwoSquare.ranBaseChange`, and universal
    properties (`crossAdjointFlat_universal`, `crossAdjointSharp_universal`).
- **Sections 1.2–1.4 (Sieves, morphisms, `J`-continuous functors, comorphisms)**:
  - Pushforward and pullback of sieves (`sievePushforward_iff_exists_fac`, `sievePullback_iff`,
    `sievePullback_isPullback`).
  - Characterizations of cover-preserving, covering-flat, site morphisms, `J`-continuous functors
    (`IsJContinuous`), and cocontinuous functors.
  - Induced geometric morphisms (`shMorphism`, `comorphismGeometric`) and their compatibility
    squares with sheafification and sheaf inclusions.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Limits

universe u v w

/-! ## Section 1.1.1: Nerve and Yoneda extensions -/

/-- The canonical 2-cell `ν_F : y_C ⟶ F ⋙ restrictedYoneda F` for any functor `F : C ⥤ D`
between categories with the same morphism universe. -/
@[expose]
def restrictedYonedaUnit {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
    (F : C ⥤ D) : yoneda ⟶ F ⋙ Presheaf.restrictedYoneda F where
  app c := { app c' := ↾fun h ↦ F.map h }

theorem restrictedYonedaUnit_app_app {C : Type u} [Category.{v} C] {D : Type w} [Category.{v} D]
    (F : C ⥤ D) (c : C) (c' : Cᵒᵖ) (h : c'.unop ⟶ c) :
    ((restrictedYonedaUnit F).app c).app c' h = F.map h := rfl

/-- The canonical 2-cell `ν_f : y_C ⟶ f ⋙ D(f, 1)`, whose component at `c` is `yonedaMap f c`. -/
@[expose]
def rightNerveUnit {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) : yoneda ⟶ f ⋙ rightNerve f where
  app c := yonedaMap f c
  naturality c₁ c₂ g := by
    ext c' h
    exact f.map_comp h g

@[simp]
theorem rightNerveUnit_app {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) (c : C) : (rightNerveUnit f).app c = yonedaMap f c := rfl

/-- Natural isomorphism identifying `rightNerve f` with `Presheaf.restrictedYoneda f`. -/
def rightNerveIsoRestrictedYoneda {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) : rightNerve f ≅ Presheaf.restrictedYoneda f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl)

private def restrictedYonedaDesc {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] (F : C ⥤ D) (s : F.LeftExtension yoneda) :
    Presheaf.restrictedYoneda F ⟶ s.right where
  app d :=
    { app c := ↾fun u ↦ (s.right.map u).app c ((s.hom.app c.unop).app c (𝟙 c.unop))
      naturality c₁ c₂ h := by
        ext u
        dsimp [Presheaf.restrictedYoneda]
        have hnat := congrArg (fun τ ↦ (τ.app c₂) (𝟙 c₂.unop)) (s.hom.naturality h.unop)
        have hfun := ConcreteCategory.congr_hom ((s.hom.app c₁.unop).naturality h) (𝟙 c₁.unop)
        have hmap := ConcreteCategory.congr_hom ((s.right.map u).naturality h)
          ((s.hom.app c₁.unop).app c₁ (𝟙 c₁.unop))
        dsimp at hnat hfun hmap
        rw [Category.id_comp] at hnat
        rw [Category.comp_id] at hfun
        rw [Functor.map_comp, NatTrans.comp_app]
        dsimp
        rw [← hnat, hfun, hmap] }
  naturality d₁ d₂ g := by
    ext c u
    dsimp [Presheaf.restrictedYoneda]
    rw [Functor.map_comp, NatTrans.comp_app]
    rfl

private lemma restrictedYonedaDesc_fac {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] (F : C ⥤ D) (s : F.LeftExtension yoneda) :
    restrictedYonedaUnit F ≫ Functor.whiskerLeft F (restrictedYonedaDesc F s) = s.hom := by
  ext c c' h
  dsimp [restrictedYonedaUnit, restrictedYonedaDesc]
  have hnat := congrArg (fun τ ↦ (τ.app c') (𝟙 c'.unop)) (s.hom.naturality h)
  dsimp at hnat
  rw [Category.id_comp] at hnat
  exact hnat.symm

private lemma restrictedYonedaDesc_uniq {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] (F : C ⥤ D) (s : F.LeftExtension yoneda)
    (m : Functor.LeftExtension.mk (Presheaf.restrictedYoneda F) (restrictedYonedaUnit F) ⟶ s) :
    m = StructuredArrow.homMk (restrictedYonedaDesc F s) (restrictedYonedaDesc_fac F s) := by
  apply StructuredArrow.hom_ext
  ext d c u
  change F.obj c.unop ⟶ d at u
  have hcomm := congrArg (fun τ ↦ ((τ.app c.unop).app c) (𝟙 c.unop)) m.w
  have hnat := congrArg (fun τ ↦ (τ.app c) (𝟙 (F.obj c.unop))) (m.right.naturality u)
  dsimp at hcomm hnat
  rw [restrictedYonedaUnit_app_app, F.map_id] at hcomm
  change ((m.right.app d).app c) (𝟙 (F.obj c.unop) ≫ u) =
    ((s.right.map u).app c) (((m.right.app (F.obj c.unop)).app c) (𝟙 (F.obj c.unop))) at hnat
  have h1 : ((m.right.app d).app c) u = ((m.right.app d).app c) (𝟙 (F.obj c.unop) ≫ u) :=
    congrArg ((m.right.app d).app c) (Category.id_comp u).symm
  exact h1.trans (hnat.trans (congrArg ((s.right.map u).app c) hcomm))

/-- For any functor `F : C ⥤ D` between categories with the same hom universe, the nerve
`Presheaf.restrictedYoneda F` is the left Kan extension of `yoneda` along `F` via
`restrictedYonedaUnit F`. -/
theorem restrictedYoneda_isLeftKanExtension {C : Type u} [Category.{v} C]
    {D : Type w} [Category.{v} D] (F : C ⥤ D) :
    (Presheaf.restrictedYoneda F).IsLeftKanExtension (restrictedYonedaUnit F) :=
  ⟨⟨IsInitial.ofUniqueHom
    (fun s ↦ StructuredArrow.homMk (restrictedYonedaDesc F s) (restrictedYonedaDesc_fac F s))
    (fun s m ↦ restrictedYonedaDesc_uniq F s m)⟩⟩

/-- For any functor `f : C ⥤ D`, `rightNerve f` is a left Kan extension of `yoneda` along `f`
with unit `rightNerveUnit f`. -/
theorem rightNerve_isLeftKanExtension {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D] (f : C ⥤ D) :
    (rightNerve f).IsLeftKanExtension (rightNerveUnit f) := by
  have := restrictedYoneda_isLeftKanExtension f
  exact Functor.isLeftKanExtension_of_iso (rightNerveIsoRestrictedYoneda f).symm
    (restrictedYonedaUnit f) (rightNerveUnit f) (by ext c c' h; rfl)

/-- For any functor `f : C ⥤ D` between small categories, the right nerve `D(f, 1)` is isomorphic
to the left Kan extension `Lan_f y_C`. -/
noncomputable def rightNerve_isLeftKanExtension_yoneda {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    rightNerve f ≅ f.leftKanExtension yoneda :=
  have := rightNerve_isLeftKanExtension f
  Functor.leftKanExtensionUnique (rightNerve f) (rightNerveUnit f)
    (f.leftKanExtension yoneda) (f.leftKanExtensionUnit yoneda)

private lemma hasPointwiseLeftKanExtension_yoneda {C : Type u} [SmallCategory C]
    {D : Type v} [Category.{u} D] [HasColimitsOfSize.{u, u} D] (F : C ⥤ D) :
    yoneda.HasPointwiseLeftKanExtension F :=
  fun _ ↦ ⟨⟨_, colimit.isColimit _⟩⟩

private lemma hasPointwiseLeftKanExtension_shrinkYoneda {C : Type u} [SmallCategory C]
    {D : Type v} [Category.{u} D] [HasColimitsOfSize.{u, u} D] (F : C ⥤ D) :
    shrinkYoneda.{u}.HasPointwiseLeftKanExtension F :=
  fun _ ↦ ⟨⟨_, colimit.isColimit _⟩⟩

/-- For any locally `u`-small cocomplete category `D`, the Yoneda extension `Lan_{y_C} F` is left
adjoint to the nerve `Presheaf.restrictedYoneda F`. -/
noncomputable def yonedaExtension_adj_restrictedYoneda {C : Type u} [SmallCategory C]
    {D : Type v} [Category.{u} D] [HasColimitsOfSize.{u, u} D] (F : C ⥤ D) :
    yoneda.leftKanExtension F ⊣ Presheaf.restrictedYoneda F := by
  have : yoneda.HasPointwiseLeftKanExtension F := hasPointwiseLeftKanExtension_yoneda F
  have : shrinkYoneda.{u}.HasPointwiseLeftKanExtension F :=
    hasPointwiseLeftKanExtension_shrinkYoneda F
  let α : F ⟶ shrinkYoneda.{u} ⋙ yoneda.leftKanExtension F :=
    yoneda.leftKanExtensionUnit F ≫
      Functor.whiskerRight (shrinkYonedaIsoYoneda (C := C)).inv (yoneda.leftKanExtension F)
  have : (yoneda.leftKanExtension F).IsLeftKanExtension α := inferInstance
  exact (Presheaf.restrictedShrinkYonedaAdjunction.{u} α).ofNatIsoRight
    (Presheaf.restrictedYonedaIso F).symm

/-- When `D` is cocomplete, the Yoneda extension `Lan_{y_C} f` is left adjoint to the right nerve
`D(f, 1)`. -/
noncomputable def yonedaExtension_adj_rightNerve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] [HasColimitsOfSize.{u, u} D] (f : C ⥤ D) :
    yoneda.leftKanExtension f ⊣ rightNerve f :=
  (yonedaExtension_adj_restrictedYoneda f).ofNatIsoRight (rightNerveIsoRestrictedYoneda f).symm

/-! ## Section 1.1: Proposition 1.1.1 (Formulas for restrictions and extensions) -/

/-- The restriction functor `rest f` is isomorphic to `Lan_{y_D} D(f, 1)`. -/
noncomputable def rest_iso_lan_yoneda_rightNerve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    rest f ≅ yoneda.leftKanExtension (rightNerve f) := by
  have : yoneda.HasPointwiseLeftKanExtension (rightNerve f) :=
    hasPointwiseLeftKanExtension_yoneda (rightNerve f)
  have : shrinkYoneda.{u}.HasPointwiseLeftKanExtension (rightNerve f) :=
    hasPointwiseLeftKanExtension_shrinkYoneda (rightNerve f)
  have : PreservesColimitsOfSize.{u, u} (rest f) :=
    (f.op.ranAdjunction (Type u)).leftAdjoint_preservesColimits
  have hL : (rest f).IsLeftKanExtension
      (Functor.whiskerRight (shrinkYonedaIsoYoneda (C := D)).inv (rest f) :
        rightNerve f ⟶ shrinkYoneda.{u} ⋙ rest f) := by
    rw [Presheaf.isLeftKanExtension_along_shrinkYoneda_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hY : (rest f).IsLeftKanExtension (𝟙 (rightNerve f) : rightNerve f ⟶ yoneda ⋙ rest f) := by
    have h' : (rest f).IsLeftKanExtension
        (Functor.whiskerRight (shrinkYonedaIsoYoneda (C := D)).inv (rest f) ≫
          Functor.whiskerRight (shrinkYonedaIsoYoneda (C := D)).hom (rest f)) := inferInstance
    have h'' : (rest f).IsLeftKanExtension (𝟙 (yoneda ⋙ rest f)) := by
      simpa [← Functor.whiskerRight_comp] using h'
    exact h''
  exact Functor.leftKanExtensionUnique (rest f) (𝟙 (rightNerve f))
    (yoneda.leftKanExtension (rightNerve f)) (yoneda.leftKanExtensionUnit (rightNerve f))

/-- The restriction functor `rest f` is isomorphic to `Presheaf.restrictedYoneda (leftNerve f)`. -/
def rest_iso_restrictedYoneda_leftNerve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    rest f ≅ Presheaf.restrictedYoneda (leftNerve f) :=
  NatIso.ofComponents
    (fun Y ↦ NatIso.ofComponents
      (fun c ↦ (yonedaEquiv (F := Y) (X := f.obj c.unop)).symm.toIso)
      (fun {c₁ c₂} h ↦ by
        ext x
        dsimp [Presheaf.restrictedYoneda, yonedaEquiv]
        ext d g
        simp))
    (fun {Y₁ Y₂} α ↦ by
      ext c x
      dsimp [Presheaf.restrictedYoneda, yonedaEquiv]
      ext d g
      simp)

/-- The restriction functor `rest f` is isomorphic to `Lan_{D(1, f)} y_C`. -/
noncomputable def rest_iso_lan_leftNerve_yoneda {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    have : (Presheaf.restrictedYoneda (leftNerve f)).IsLeftKanExtension
        (restrictedYonedaUnit (leftNerve f)) :=
      restrictedYoneda_isLeftKanExtension (leftNerve f)
    have : (leftNerve f).HasLeftKanExtension yoneda :=
      Functor.HasLeftKanExtension.mk (Presheaf.restrictedYoneda (leftNerve f))
        (restrictedYonedaUnit (leftNerve f))
    rest f ≅ (leftNerve f).leftKanExtension yoneda := by
  have : (Presheaf.restrictedYoneda (leftNerve f)).IsLeftKanExtension
      (restrictedYonedaUnit (leftNerve f)) :=
    restrictedYoneda_isLeftKanExtension (leftNerve f)
  have : (leftNerve f).HasLeftKanExtension yoneda :=
    Functor.HasLeftKanExtension.mk (Presheaf.restrictedYoneda (leftNerve f))
      (restrictedYonedaUnit (leftNerve f))
  exact rest_iso_restrictedYoneda_leftNerve f ≪≫
    Functor.leftKanExtensionUnique (Presheaf.restrictedYoneda (leftNerve f))
      (restrictedYonedaUnit (leftNerve f))
      ((leftNerve f).leftKanExtension yoneda) ((leftNerve f).leftKanExtensionUnit yoneda)

/-- The left extension functor `lext f` is isomorphic to `Lan_{y_C} D(1, f)`. -/
noncomputable def lext_iso_lan_yoneda_leftNerve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    lext f ≅ yoneda.leftKanExtension (leftNerve f) :=
  let adj₁ : lext f ⊣ rest f := f.op.lanAdjunction (Type u)
  let adj₂ : yoneda.leftKanExtension (leftNerve f) ⊣ rest f :=
    (yonedaExtension_adj_restrictedYoneda (leftNerve f)).ofNatIsoRight
      (rest_iso_restrictedYoneda_leftNerve f).symm
  adj₁.leftAdjointUniq adj₂

/-! ### Disproof and sharp repair of the 5th identity in Proposition 1.1.1 -/

/-- Counterexample functor `Discrete Bool ⥤ Discrete PUnit` refuting
`rext f ≅ Ran_{y_C} D(1, f)`. -/
def counterexampleFunctor : Discrete Bool ⥤ Discrete PUnit :=
  Discrete.functor (fun _ ↦ Discrete.mk PUnit.unit)

/-- Non-vacuity witness: the counterexample categories are nonempty small categories and
`counterexampleFunctor` is surjective on objects. -/
theorem counterexampleFunctor_nonvacuous :
    Nonempty (Discrete Bool) ∧ Nonempty (Discrete PUnit) ∧
      Function.Surjective counterexampleFunctor.obj := by
  refine ⟨⟨⟨true⟩⟩, ⟨⟨PUnit.unit⟩⟩, fun d ↦ ⟨⟨true⟩, ?_⟩⟩
  cases d with
  | mk u => cases u; rfl

private lemma counterexample_hom_subsingleton (d₁ d₂ : Discrete PUnit) :
    Subsingleton (d₁ ⟶ d₂) := by
  refine ⟨fun u v ↦ ?_⟩
  cases u
  cases v
  rfl

private lemma counterexample_leftNerve_subsingleton (c : Discrete Bool) (d : (Discrete PUnit)ᵒᵖ) :
    Subsingleton (((leftNerve counterexampleFunctor).obj c).obj d) :=
  counterexample_hom_subsingleton d.unop (counterexampleFunctor.obj c)

/-- The constant functor at the terminal presheaf `yoneda.obj (Discrete.mk PUnit.unit)` is a
right Kan extension of `leftNerve counterexampleFunctor` along `yoneda`. -/
private theorem counterexample_const_isRightKanExtension :
    let d0 : Discrete PUnit := Discrete.mk PUnit.unit
    let T : ((Discrete Bool)ᵒᵖ ⥤ Type 0) ⥤ ((Discrete PUnit)ᵒᵖ ⥤ Type 0) :=
      (Functor.const _).obj (yoneda.obj d0)
    let ε : yoneda ⋙ T ⟶ leftNerve counterexampleFunctor :=
      { app _ := 𝟙 (yoneda.obj d0) }
    T.IsRightKanExtension ε := by
  intro d0 T ε
  refine ⟨⟨IsTerminal.ofUniqueHom (fun s ↦ CostructuredArrow.homMk
    { app P :=
        { app d := ↾fun _ ↦
            match d with
            | op ⟨PUnit.unit⟩ => 𝟙 d0 }
      naturality P₁ P₂ α := by
        ext d x
        dsimp [T] }
    (by
      ext c d x
      have := counterexample_leftNerve_subsingleton c d
      exact Subsingleton.elim _ _))
    (fun s m ↦ by
      ext P d x
      dsimp [T]
      have := counterexample_hom_subsingleton d.unop d0
      exact Subsingleton.elim _ _)⟩⟩

/-- For `f = counterexampleFunctor : Discrete Bool ⥤ Discrete PUnit`, no right Kan extension `R`
of `leftNerve f` along `yoneda` is isomorphic to `rext f`. -/
theorem counterexample_not_rext_iso_ran
    (R : ((Discrete Bool)ᵒᵖ ⥤ Type 0) ⥤ ((Discrete PUnit)ᵒᵖ ⥤ Type 0))
    (ε : yoneda ⋙ R ⟶ leftNerve counterexampleFunctor)
    [R.IsRightKanExtension ε] :
    IsEmpty (rext counterexampleFunctor ≅ R) := by
  refine ⟨fun e ↦ ?_⟩
  let d0 : Discrete PUnit := Discrete.mk PUnit.unit
  let T : ((Discrete Bool)ᵒᵖ ⥤ Type 0) ⥤ ((Discrete PUnit)ᵒᵖ ⥤ Type 0) :=
    (Functor.const _).obj (yoneda.obj d0)
  let εT : yoneda ⋙ T ⟶ leftNerve counterexampleFunctor :=
    { app _ := 𝟙 (yoneda.obj d0) }
  have : T.IsRightKanExtension εT := counterexample_const_isRightKanExtension
  let eRT : R ≅ T := Functor.rightKanExtensionUnique R ε T εT
  let X₀ : (Discrete Bool)ᵒᵖ ⥤ Type 0 := (Functor.const _).obj PEmpty
  let y : ((rext counterexampleFunctor).obj X₀).obj (op d0) :=
    ((e.inv.app X₀).app (op d0))
      (((eRT.inv.app X₀).app (op d0)) (𝟙 d0))
  let g : yoneda.obj d0 ⟶ (rext counterexampleFunctor).obj X₀ :=
    yonedaEquiv.symm y
  let h : (rest counterexampleFunctor).obj (yoneda.obj d0) ⟶ X₀ :=
    ((counterexampleFunctor.op.ranAdjunction (Type 0)).homEquiv _ _).symm g
  exact PEmpty.elim (h.app (op (Discrete.mk true)) (𝟙 d0))

/-- There exist small categories `C`, `D` and a functor `f : C ⥤ D` such that `rext f` is not
isomorphic to any right Kan extension of `leftNerve f` along `yoneda`. -/
theorem not_rext_iso_ran_yoneda_leftNerve :
    ∃ (C : Type 0) (_ : SmallCategory C) (D : Type 0) (_ : SmallCategory D) (f : C ⥤ D),
      ∀ (R : (Cᵒᵖ ⥤ Type 0) ⥤ (Dᵒᵖ ⥤ Type 0)) (ε : yoneda ⋙ R ⟶ leftNerve f),
        R.IsRightKanExtension ε → IsEmpty (rext f ≅ R) :=
  ⟨Discrete Bool, inferInstance, Discrete PUnit, inferInstance, counterexampleFunctor,
    fun R ε hR ↦ @counterexample_not_rext_iso_ran R ε hR⟩

/-- The right extension functor `rext f` is isomorphic to the nerve
`Presheaf.restrictedYoneda (rightNerve f)`. -/
noncomputable def rext_iso_restrictedYoneda_rightNerve {C : Type u} [SmallCategory C]
    {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    rext f ≅ Presheaf.restrictedYoneda (rightNerve f) :=
  let adj₁ : rest f ⊣ rext f := f.op.ranAdjunction (Type u)
  let adj₂ : rest f ⊣ Presheaf.restrictedYoneda (rightNerve f) :=
    (yonedaExtension_adj_restrictedYoneda (rightNerve f)).ofNatIsoLeft
      (rest_iso_lan_yoneda_rightNerve f).symm
  adj₁.rightAdjointUniq adj₂

/-! ## Section 1.1.2: Functoriality of `lext`, `rest`, and `rext` -/

/-- Functoriality of restriction: `rest (f ⋙ g) ≅ rest g ⋙ rest f`. -/
def rest_comp_iso {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {E : Type u} [Category.{v} E] (f : C ⥤ D) (g : D ⥤ E) :
    rest.{u, v, w} (f ⋙ g) ≅ rest g ⋙ rest f :=
  NatIso.ofComponents (fun Z ↦ Functor.associator f.op g.op Z) (fun _ ↦ by ext; rfl)

/-- Functoriality of left extension: `lext (f ⋙ g) ≅ lext f ⋙ lext g`. -/
noncomputable def lext_comp_iso {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {E : Type u} [SmallCategory E] (f : C ⥤ D) (g : D ⥤ E) :
    lext (f ⋙ g) ≅ lext f ⋙ lext g :=
  let adj₁ : lext (f ⋙ g) ⊣ rest (f ⋙ g) := (f ⋙ g).op.lanAdjunction (Type u)
  let adj₂ : lext f ⋙ lext g ⊣ rest (f ⋙ g) :=
    ((f.op.lanAdjunction (Type u)).comp (g.op.lanAdjunction (Type u))).ofNatIsoRight
      (rest_comp_iso f g).symm
  adj₁.leftAdjointUniq adj₂

/-- Functoriality of right extension: `rext (f ⋙ g) ≅ rext f ⋙ rext g`. -/
noncomputable def rext_comp_iso {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {E : Type u} [SmallCategory E] (f : C ⥤ D) (g : D ⥤ E) :
    rext (f ⋙ g) ≅ rext f ⋙ rext g :=
  let adj₁ : rest (f ⋙ g) ⊣ rext (f ⋙ g) := (f ⋙ g).op.ranAdjunction (Type u)
  let adj₂ : rest (f ⋙ g) ⊣ rext f ⋙ rext g :=
    ((g.op.ranAdjunction (Type u)).comp (f.op.ranAdjunction (Type u))).ofNatIsoLeft
      (rest_comp_iso f g).symm
  adj₁.rightAdjointUniq adj₂

/-- Contravariant 2-cell action on restriction: `φ : f ⟶ g` induces `restMap φ : rest g ⟶ rest f`
whose component at `Y` is `Functor.whiskerRight (NatTrans.op φ) Y`. -/
@[expose]
def restMap {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {f g : C ⥤ D} (φ : f ⟶ g) : rest.{u, v, w} g ⟶ rest.{u, v, w} f :=
  (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type w)).map (NatTrans.op φ)

@[simp]
theorem restMap_app_app {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {f g : C ⥤ D} (φ : f ⟶ g) (Y : Dᵒᵖ ⥤ Type w) (c : Cᵒᵖ) :
    ((restMap φ).app Y).app c = Y.map (φ.app c.unop).op := rfl

@[simp]
theorem restMap_id {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D] (f : C ⥤ D) :
    restMap.{u, v, w} (𝟙 f) = 𝟙 (rest f) := by
  ext Y c x
  simp

@[simp]
theorem restMap_comp {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {f g h : C ⥤ D} (φ : f ⟶ g) (ψ : g ⟶ h) :
    restMap.{u, v, w} (φ ≫ ψ) = restMap ψ ≫ restMap φ := by
  ext Y c x
  simp

/-- Covariant 2-cell action on left extension `lextMap φ : lext f ⟶ lext g`, defined as the
adjoint mate of `restMap φ : rest g ⟶ rest f`. -/
noncomputable def lextMap {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {f g : C ⥤ D} (φ : f ⟶ g) : lext f ⟶ lext g :=
  (conjugateEquiv (g.op.lanAdjunction (Type u)) (f.op.lanAdjunction (Type u))).symm (restMap φ)

@[simp]
theorem lextMap_id {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    lextMap (𝟙 f) = 𝟙 (lext f) := by
  simp [lextMap]

@[simp]
theorem lextMap_comp {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {f g h : C ⥤ D} (φ : f ⟶ g) (ψ : g ⟶ h) :
    lextMap (φ ≫ ψ) = lextMap φ ≫ lextMap ψ := by
  simp [lextMap, conjugateEquiv_symm_comp]

/-- Covariant 2-cell action on right extension `rextMap φ : rext f ⟶ rext g`, defined as the
adjoint mate of `restMap φ : rest g ⟶ rest f`. -/
noncomputable def rextMap {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {f g : C ⥤ D} (φ : f ⟶ g) : rext f ⟶ rext g :=
  conjugateEquiv (f.op.ranAdjunction (Type u)) (g.op.ranAdjunction (Type u)) (restMap φ)

@[simp]
theorem rextMap_id {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] (f : C ⥤ D) :
    rextMap (𝟙 f) = 𝟙 (rext f) := by
  simp [rextMap]

@[simp]
theorem rextMap_comp {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    {f g h : C ⥤ D} (φ : f ⟶ g) (ψ : g ⟶ h) :
    rextMap (φ ≫ ψ) = rextMap φ ≫ rextMap ψ := by
  simp [rextMap, conjugateEquiv_comp]

/-! ## Section 1.1.3 & Remark 1.1.2: Cross-adjoint squares -/

/-- The flat cross-adjoint transformation `rest g ⋙ lext f ⟶ lext h ⋙ rest k` associated to a
2-cell `φ : f ⋙ k ⟶ g ⋙ h`, defined as the mate composite `η_h ≫ restMap φ ≫ ε_f`. -/
noncomputable def crossAdjointFlat {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    rest g ⋙ lext f ⟶ lext h ⋙ rest k :=
  Functor.whiskerRight (h.op.lanAdjunction (Type u)).unit (rest g ⋙ lext f) ≫
    Functor.whiskerLeft (lext h)
      (Functor.whiskerRight ((rest_comp_iso g h).inv ≫ restMap φ ≫ (rest_comp_iso f k).hom)
        (lext f)) ≫
    Functor.whiskerLeft (lext h ⋙ rest k) (f.op.lanAdjunction (Type u)).counit

/-- Identification of `crossAdjointFlat φ` with `TwoSquare.lanBaseChange`. -/
theorem crossAdjointFlat_eq_lanBaseChange {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    crossAdjointFlat φ =
      (TwoSquare.mk g.op f.op h.op k.op (NatTrans.op φ)).lanBaseChange := by
  ext X : 2
  simp only [crossAdjointFlat, TwoSquare.lanBaseChange_app, Adjunction.homEquiv_counit,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.lanAdjunction_unit, Functor.comp_obj, Functor.id_obj]
  rw [Functor.comp_map, ← Functor.map_comp_assoc]
  congr 2

/-- The sharp cross-adjoint transformation `rext k ⋙ rest h ⟶ rest f ⋙ rext g` associated to a
2-cell `φ : f ⋙ k ⟶ g ⋙ h`, defined as the dual mate composite `η_g ≫ restMap φ ≫ ε_k`. -/
noncomputable def crossAdjointSharp {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    rext k ⋙ rest h ⟶ rest f ⋙ rext g :=
  Functor.whiskerLeft (rext k ⋙ rest h) (g.op.ranAdjunction (Type u)).unit ≫
    Functor.whiskerLeft (rext k)
      (Functor.whiskerRight ((rest_comp_iso g h).inv ≫ restMap φ ≫ (rest_comp_iso f k).hom)
        (rext g)) ≫
    Functor.whiskerRight (k.op.ranAdjunction (Type u)).counit (rest f ⋙ rext g)

/-- Identification of `crossAdjointSharp φ` with `TwoSquare.ranBaseChange`. -/
theorem crossAdjointSharp_eq_ranBaseChange {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h) :
    crossAdjointSharp φ =
      (TwoSquare.mk g.op f.op h.op k.op (NatTrans.op φ)).ranBaseChange := by
  ext X : 2
  simp only [crossAdjointSharp, TwoSquare.ranBaseChange_app, Adjunction.homEquiv_unit,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.ranAdjunction_counit, Functor.comp_obj, Functor.id_obj]
  rw [Functor.comp_map, ← Functor.map_comp]
  congr 2

/-- Universal property of `crossAdjointFlat φ`: at each presheaf `X`, `(crossAdjointFlat φ).app X`
is the unique morphism `(lext f).obj ((rest g).obj X) ⟶ (rest k).obj ((lext h).obj X)` making the
left Kan-extension pasting diagram commute. -/
theorem crossAdjointFlat_universal {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h)
    (X : Cᵒᵖ ⥤ Type u)
    (ψ : (lext f).obj ((rest g).obj X) ⟶ (rest k).obj ((lext h).obj X)) :
    ψ = (crossAdjointFlat φ).app X ↔
      f.op.lanUnit.app ((rest g).obj X) ≫ Functor.whiskerLeft f.op ψ =
        ((Functor.LeftExtension.mk _ (h.op.lanUnit.app X)).compTwoSquare
          (TwoSquare.mk g.op f.op h.op k.op (NatTrans.op φ))).hom := by
  rw [crossAdjointFlat_eq_lanBaseChange, TwoSquare.lanBaseChange_app]
  constructor
  · rintro rfl
    exact ((f.op.lanAdjunction (Type u)).homEquiv _ _).apply_symm_apply _
  · intro hψ
    exact (((f.op.lanAdjunction (Type u)).homEquiv _ _).eq_symm_apply).mpr hψ

/-- Dual universal property of `crossAdjointSharp φ`: at each presheaf `X`,
`(crossAdjointSharp φ).app X` is the unique morphism `(rest h).obj ((rext k).obj X) ⟶
(rext g).obj ((rest f).obj X)` making the right Kan-extension pasting diagram commute. -/
theorem crossAdjointSharp_universal {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {f : A ⥤ B} {g : A ⥤ C} {k : B ⥤ D} {h : C ⥤ D} (φ : f ⋙ k ⟶ g ⋙ h)
    (X : Bᵒᵖ ⥤ Type u)
    (ψ : (rest h).obj ((rext k).obj X) ⟶ (rext g).obj ((rest f).obj X)) :
    ψ = (crossAdjointSharp φ).app X ↔
      Functor.whiskerLeft g.op ψ ≫ g.op.ranCounit.app ((rest f).obj X) =
        ((Functor.RightExtension.mk _ (k.op.ranCounit.app X)).compTwoSquare
          (TwoSquare.mk g.op f.op h.op k.op (NatTrans.op φ))).hom := by
  rw [crossAdjointSharp_eq_ranBaseChange, TwoSquare.ranBaseChange_app]
  constructor
  · rintro rfl
    exact ((g.op.ranAdjunction (Type u)).homEquiv _ _).symm_apply_apply _
  · intro hψ
    exact (((g.op.ranAdjunction (Type u)).homEquiv _ _).symm_apply_eq).mp hψ

/-! ## Sections 1.2–1.4: Sieves, morphisms, `J`-continuous functors, and comorphisms -/

/-- Pushforward of a sieve: an arrow `v : d ⟶ f.obj c` belongs to `S.functorPushforward f` iff it
factors through `f.map u` for some `u ∈ S`. -/
theorem sievePushforward_iff_exists_fac {C : Type u} [Category.{v} C]
    {D : Type u} [Category.{v} D] (f : C ⥤ D) {c : C} (S : Sieve c)
    {d : D} (v : d ⟶ f.obj c) :
    S.functorPushforward f v ↔
      ∃ (c' : C) (u : c' ⟶ c) (w : d ⟶ f.obj c'), S u ∧ w ≫ f.map u = v := by
  constructor
  · rintro ⟨c', u, w, hu, hfac⟩
    exact ⟨c', u, w, hu, hfac.symm⟩
  · rintro ⟨c', u, w, hu, hfac⟩
    exact ⟨c', u, w, hu, hfac.symm⟩

/-- Pullback of a sieve: an arrow `u : c' ⟶ c` belongs to `R.functorPullback f` iff
`f.map u ∈ R`. -/
@[simp]
theorem sievePullback_iff {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) {c : C} (R : Sieve (f.obj c)) {c' : C} (u : c' ⟶ c) :
    R.functorPullback f u ↔ R (f.map u) := Iff.rfl

/-- Factorization characterization of `R.functorPullback f`. -/
theorem sievePullback_iff_exists_fac {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) {c : C} (R : Sieve (f.obj c)) {c' : C} (u : c' ⟶ c) :
    R.functorPullback f u ↔
      ∃ (d' : D) (v' : d' ⟶ f.obj c) (w : f.obj c' ⟶ d'), R v' ∧ w ≫ v' = f.map u := by
  constructor
  · intro hu
    exact ⟨f.obj c', f.map u, 𝟙 _, hu, Category.id_comp _⟩
  · rintro ⟨d', v', w, hv', hfac⟩
    change R (f.map u)
    rw [← hfac]
    exact R.downward_closed hv' w

/-- The canonical morphism `(R.functorPullback f).functor ⟶ (rest f).obj R.functor` mapping
`u ∈ f⁻¹(R)` to `f.map u ∈ (rest f) R`. -/
def sievePullbackToRest {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) {c : C} (R : Sieve (f.obj c)) :
    (R.functorPullback f).functor ⟶ (rest f).obj R.functor where
  app _ := ↾fun u ↦ ⟨f.map u.1, u.2⟩
  naturality _ _ g := by
    ext u
    apply Subtype.ext
    dsimp
    exact f.map_comp g.unop u.1

/-- Pullback square characterization: `f⁻¹(R)` is the pullback of `rest_f R ↪ D(f, f(c))` along
`ν_c = yonedaMap f c : y_c ⟶ D(f, f(c))`. -/
theorem sievePullback_isPullback {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    (f : C ⥤ D) {c : C} (R : Sieve (f.obj c)) :
    IsPullback (sievePullbackToRest f R) (R.functorPullback f).functorInclusion
      ((rest f).map R.functorInclusion) (yonedaMap f c) := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (sievePullbackToRest f R) (R.functorPullback f).functorInclusion
      (by ext c' u; rfl)) fun s ↦ ?_)
  have hcond : ∀ (c' : Cᵒᵖ) (x : s.pt.obj c'),
      R (f.map (s.snd.app c' x)) := by
    intro c' x
    have h := congrArg (fun τ ↦ (τ.app c') x) s.condition
    dsimp [sievePullbackToRest] at h
    rw [← h]
    exact (s.fst.app c' x).2
  refine ⟨{
    app c' := ↾fun x ↦ ⟨s.snd.app c' x, hcond c' x⟩
    naturality c₁ c₂ g := by
      ext x
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (s.snd.naturality g) x }, ?_, ?_, ?_⟩
  · ext c' x
    apply Subtype.ext
    have h := congrArg (fun τ ↦ (τ.app c') x) s.condition
    dsimp [sievePullbackToRest] at h ⊢
    exact h.symm
  · ext c' x
    rfl
  · intro m hm₁ hm₂
    ext c' x
    apply Subtype.ext
    exact congrArg (fun τ ↦ (τ.app c') x) hm₂

/-- Characterization of `CoverPreserving` via `Sieve.functorPushforward`. -/
theorem coverPreserving_iff {C : Type u} [Category.{v} C] {D : Type w} [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (f : C ⥤ D) :
    CoverPreserving J K f ↔
      ∀ ⦃c : C⦄ ⦃S : Sieve c⦄, S ∈ J c → S.functorPushforward f ∈ K (f.obj c) :=
  ⟨fun h _ _ hS ↦ h.cover_preserve hS, fun h ↦ ⟨fun hS ↦ h hS⟩⟩

/-- Characterization of morphisms of sites: `f` is a morphism of sites iff it is cover-preserving
and covering-flat. -/
theorem isSiteMorphism_iff_coverPreserving_isCoveringFlat
    {C : Type u} [Category.{v} C] {D : Type w} [Category* D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) :
    f.IsSiteMorphism J K ↔ CoverPreserving J K f ∧ f.IsCoveringFlat K :=
  Functor.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat f J K

/-- A functor `F : C ⥤ ℰ` from a site `(C, J)` is *`J`-continuous* if it is representably flat
and defines a morphism of sites into `(ℰ, J_can)`. -/
@[expose]
def IsJContinuous {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {ℰ : Type*} [Category* ℰ] (F : C ⥤ ℰ) : Prop :=
  RepresentablyFlat F ∧ F.IsSiteMorphism J (Sheaf.canonicalTopology ℰ)

theorem isJContinuous_def {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {ℰ : Type*} [Category* ℰ] (F : C ⥤ ℰ) :
    IsJContinuous J F = (RepresentablyFlat F ∧ F.IsSiteMorphism J (Sheaf.canonicalTopology ℰ)) :=
  rfl

@[simp]
theorem isJContinuous_iff {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {ℰ : Type*} [Category* ℰ] (F : C ⥤ ℰ) :
    IsJContinuous J F ↔ RepresentablyFlat F ∧ F.IsSiteMorphism J (Sheaf.canonicalTopology ℰ) :=
  Iff.rfl

/-- Since representable flatness implies covering-flatness, a functor `F : C ⥤ ℰ` is
`J`-continuous iff it is representably flat and cover-preserving into `(ℰ, J_can)`. -/
theorem isJContinuous_iff_representablyFlat_coverPreserving
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {ℰ : Type*} [Category* ℰ] (F : C ⥤ ℰ) :
    IsJContinuous J F ↔
      RepresentablyFlat F ∧ CoverPreserving J (Sheaf.canonicalTopology ℰ) F := by
  rw [isJContinuous_iff, Functor.isSiteMorphism_iff_coverPreserving_and_isCoveringFlat]
  constructor
  · rintro ⟨hflat, hcov, _⟩
    exact ⟨hflat, hcov⟩
  · rintro ⟨hflat, hcov⟩
    exact ⟨hflat, hcov, inferInstance⟩

/-- Non-vacuity witness: the identity functor on any category `C` is `J_can`-continuous. -/
theorem isJContinuous_id_canonical (C : Type*) [Category* C] :
    IsJContinuous (Sheaf.canonicalTopology C) (𝟭 C) :=
  ⟨inferInstance, inferInstance⟩

/-- Galois adjunction between `Sieve.functorPushforward` and `Sieve.functorPullback`. -/
theorem functorPushforward_le_iff_le_functorPullback {C : Type*} [Category* C]
    {D : Type*} [Category* D] (G : C ⥤ D) {c : C} (R : Sieve c) (S : Sieve (G.obj c)) :
    R.functorPushforward G ≤ S ↔ R ≤ S.functorPullback G := by
  constructor
  · intro h c' u hu
    exact h (G.map u) ⟨c', u, 𝟙 _, hu, (Category.id_comp _).symm⟩
  · intro h d v hv
    rcases hv with ⟨c', u, w, hu, hfac⟩
    rw [hfac]
    exact S.downward_closed (h u hu) w

/-- `G : (D, K) ⟶ (C, J)` is a comorphism of sites (cocontinuous / cover-lifting) iff for every
`J`-covering sieve `S` on `G(d)`, the pulled-back sieve `G⁻¹(S)` is `K`-covering. -/
theorem isCocontinuous_iff_functorPullback {D : Type*} [Category* D] {C : Type*} [Category* C]
    (G : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C) :
    G.IsCocontinuous K J ↔
      ∀ ⦃d : D⦄ ⦃S : Sieve (G.obj d)⦄, S ∈ J (G.obj d) → S.functorPullback G ∈ K d :=
  ⟨fun h _ _ hS ↦ h.cover_lift hS, fun h ↦ ⟨fun hS ↦ h hS⟩⟩

/-- `G : (D, K) ⟶ (C, J)` is cocontinuous iff for every `J`-covering sieve `S` on `G(d)`, there
exists a `K`-covering sieve `R` on `d` with `R.functorPushforward G ≤ S`. -/
theorem isCocontinuous_iff_exists_pushforward_le {D : Type*} [Category* D]
    {C : Type*} [Category* C] (G : D ⥤ C) (K : GrothendieckTopology D)
    (J : GrothendieckTopology C) :
    G.IsCocontinuous K J ↔
      ∀ ⦃d : D⦄ ⦃S : Sieve (G.obj d)⦄, S ∈ J (G.obj d) →
        ∃ R ∈ K d, R.functorPushforward G ≤ S := by
  rw [isCocontinuous_iff_functorPullback]
  constructor
  · intro h d S hS
    exact ⟨S.functorPullback G, h hS,
      (functorPushforward_le_iff_le_functorPullback G _ _).mpr le_rfl⟩
  · intro h d S hS
    rcases h hS with ⟨R, hR, hle⟩
    exact K.superset_covering
      ((functorPushforward_le_iff_le_functorPullback G R S).mp hle) hR

/-! ### Geometric morphisms from morphisms and comorphisms of sites -/

/-- The geometric morphism `Sh(f) : Sh(D, K) ⟶ Sh(C, J)` induced by a morphism of small sites
`f : (C, J) ⟶ (D, K)`. -/
noncomputable abbrev shMorphism {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    GeometricMorphism (Sheaf K (Type u)) (Sheaf J (Type u)) :=
  Functor.IsSiteMorphism.toGeometricMorphism f J K

/-- Compatibility square `a_J ⋙ Sh(f)^* ≅ lext f ⋙ a_K` for a morphism of sites. -/
noncomputable def shMorphism_inverseImage_comp_presheafToSheaf
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    presheafToSheaf J (Type u) ⋙ (shMorphism f J K).inverseImage ≅
      lext f ⋙ presheafToSheaf K (Type u) :=
  Functor.IsSiteMorphism.sheafPullbackCompPresheafToSheafIso f J K

/-- Compatibility square `Sh(f)^* ≅ i_J ⋙ lext f ⋙ a_K` for a morphism of sites. -/
noncomputable def shMorphism_inverseImage_iso
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    (shMorphism f J K).inverseImage ≅
      sheafToPresheaf J (Type u) ⋙ lext f ⋙ presheafToSheaf K (Type u) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction J (Type u)).counit).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J (Type u))
      (shMorphism_inverseImage_comp_presheafToSheaf f J K)

/-- Compatibility square `Sh(f)_* ⋙ i_J ≅ i_K ⋙ rest f` for a morphism of sites. -/
noncomputable def shMorphism_directImage_comp_sheafToPresheaf
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    (shMorphism f J K).directImage ⋙ sheafToPresheaf J (Type u) ≅
      sheafToPresheaf K (Type u) ⋙ rest f :=
  Iso.refl _

/-- Compatibility square with sheafified Yoneda:
`y_C ⋙ a_J ⋙ Sh(f)^* ≅ f ⋙ y_D ⋙ a_K`. -/
noncomputable def shMorphism_inverseImage_comp_sheafYoneda
    {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (f : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [f.IsSiteMorphism J K] :
    yoneda ⋙ presheafToSheaf J (Type u) ⋙ (shMorphism f J K).inverseImage ≅
      f ⋙ yoneda ⋙ presheafToSheaf K (Type u) :=
  let eYon : f ⋙ yoneda ≅ yoneda ⋙ lext f :=
    Functor.isoWhiskerLeft f (shrinkYonedaIsoYoneda (C := D)).symm ≪≫
      Presheaf.compShrinkYonedaIsoShrinkYonedaCompLan.{u} f ≪≫
      Functor.isoWhiskerRight (shrinkYonedaIsoYoneda (C := C)) (lext f)
  Functor.isoWhiskerLeft yoneda (shMorphism_inverseImage_comp_presheafToSheaf f J K) ≪≫
    (Functor.associator yoneda (lext f) (presheafToSheaf K (Type u))).symm ≪≫
    Functor.isoWhiskerRight eYon.symm (presheafToSheaf K (Type u)) ≪≫
    Functor.associator f yoneda (presheafToSheaf K (Type u))

/-- The geometric morphism `C_G : Sh(D, K) ⟶ Sh(C, J)` induced by a comorphism of small sites
`G : (D, K) ⟶ (C, J)`. -/
noncomputable abbrev comorphismGeometric {D : Type u} [SmallCategory D]
    {C : Type u} [SmallCategory C]
    (G : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    [G.IsCocontinuous K J] :
    GeometricMorphism (Sheaf K (Type u)) (Sheaf J (Type u)) :=
  Functor.IsCocontinuous.toGeometricMorphism G K J

/-- Compatibility identity `C_G^* = i_J ⋙ rest G ⋙ a_K` for a comorphism of sites. -/
theorem comorphismGeometric_inverseImage_eq {D : Type u} [SmallCategory D]
    {C : Type u} [SmallCategory C]
    (G : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    [G.IsCocontinuous K J] :
    (comorphismGeometric G K J).inverseImage =
      sheafToPresheaf J (Type u) ⋙ rest G ⋙ presheafToSheaf K (Type u) :=
  Functor.sheafPullbackCocontinuous_def G (Type u) K J

/-- Compatibility square `a_J ⋙ C_G^* ≅ rest G ⋙ a_K` for a comorphism of sites. -/
noncomputable def comorphismGeometric_inverseImage_comp_presheafToSheaf
    {D : Type u} [SmallCategory D] {C : Type u} [SmallCategory C]
    (G : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    [G.IsCocontinuous K J] :
    presheafToSheaf J (Type u) ⋙ (comorphismGeometric G K J).inverseImage ≅
      rest G ⋙ presheafToSheaf K (Type u) :=
  G.sheafPullbackCocontinuousCompPresheafToSheafIso (Type u) K J

/-- Compatibility square `C_{G*} ⋙ i_J ≅ i_K ⋙ rext G` for a comorphism of sites. -/
noncomputable def comorphismGeometric_directImage_comp_sheafToPresheaf
    {D : Type u} [SmallCategory D] {C : Type u} [SmallCategory C]
    (G : D ⥤ C) (K : GrothendieckTopology D) (J : GrothendieckTopology C)
    [G.IsCocontinuous K J] :
    (comorphismGeometric G K J).directImage ⋙ sheafToPresheaf J (Type u) ≅
      sheafToPresheaf K (Type u) ⋙ rext G :=
  G.sheafPushforwardCocontinuousCompSheafToPresheafIso (Type u) K J

end Papers.arxiv_2505_08766
