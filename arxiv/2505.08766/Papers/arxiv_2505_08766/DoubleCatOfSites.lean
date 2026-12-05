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
public import PaperLib.CategoryTheory.HigherDimensional.Quintet
public import PaperLib.CategoryTheory.Sites.GeometricMorphism

import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Double Categories of Sites and the Sheafification Double Functor

Formalization of Section 2 of O. Caramello and A. Osmond, *Morphisms and comorphisms of sites I --
Double categories of sites* (`arXiv:2505.08766`), proved under standard Lean axioms:

1. **Definition 2.2.3 (`GTop`, `GTopQuintetDouble`)**: Strict 2-category `GTop.{u}` of Grothendieck
   topoi, geometric morphisms, and geometric transformations, and its lax quintet double category
   `GTopQuintetDouble.{u} := LaxQuintetDouble GTop.{u}`.
2. **Definition 2.2.1 (`SiteLaxDouble`, `SiteOplaxDouble`)**: Strict double categories of small
   sites, comorphisms (vertical), morphisms (horizontal), and lax/oplax squares, with underlying
   2-categories `SiteFlatBicat` and `SiteSharpBicat`.
3. **Section 2.2 & Theorem 2.2.5 (`sheafCrossAdjointFlat`, `sheafificationDoubleFunctor`)**:
   Sheaf-level cross-adjoint transformation on lax squares, compatibility with presheaf left Kan
   base change, the pseudo double functor `(Site^♮_lax)^{h-op} → GTop^□_lax`, its horizontal and
   vertical restrictions, and a non-vacuity witness.
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Bicategory StrictDoubleCategory

universe u

/-! ## 1. Strict 2-category of Grothendieck topoi `GTop` and `GTopQuintetDouble` (Def 2.2.3) -/

private lemma adjunction_ext {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} {a₁ a₂ : L ⊣ R}
    (hu : a₁.unit = a₂.unit) (hc : a₁.counit = a₂.counit) : a₁ = a₂ := by
  cases a₁; cases a₂; congr
private lemma adjunction_id_comp {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) : Adjunction.id.comp a = a :=
  adjunction_ext (by ext X; simp [Adjunction.comp_unit_app])
    (by ext Y; simp [Adjunction.comp_counit_app])
private lemma adjunction_comp_id {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) : a.comp Adjunction.id = a :=
  adjunction_ext (by ext X; simp [Adjunction.comp_unit_app])
    (by ext Y; simp [Adjunction.comp_counit_app])
private lemma adjunction_comp_assoc {C D E F : Type*} [Category* C] [Category* D]
    [Category* E] [Category* F]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃) :
    (a₁.comp a₂).comp a₃ = a₁.comp (a₂.comp a₃) :=
  adjunction_ext (by ext X; simp [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc])
    (by ext Y; simp [Adjunction.comp_counit_app, Functor.map_comp, Category.assoc])

/-- Object wrapper for the strict 2-category `GTop.{u}` of Grothendieck topoi in universe `u`,
geometric morphisms, and geometric transformations. -/
@[ext]
structure GTop where
  /-- Wrap a Grothendieck topos as an object of `GTop`. -/
  of ::
  /-- The underlying bundled Grothendieck topos. -/
  toTopos : GrothendieckTopos.{u}

namespace GTop

@[simp] theorem of_toTopos (ℰ : GTop.{u}) : of ℰ.toTopos = ℰ := rfl

/-- Left unit law `(id ℰ).comp f = f` for geometric morphisms. -/
theorem geometricMorphism_id_comp {ℰ ℱ : Type*} [Category* ℰ] [Category* ℱ]
    (f : GeometricMorphism ℰ ℱ) : (GeometricMorphism.id ℰ).comp f = f := by
  cases f with | mk _ _ adj _ =>
    exact congrArg (GeometricMorphism.mk _ _ · _) (adjunction_comp_id adj)

/-- Right unit law `f.comp (id ℱ) = f` for geometric morphisms. -/
theorem geometricMorphism_comp_id {ℰ ℱ : Type*} [Category* ℰ] [Category* ℱ]
    (f : GeometricMorphism ℰ ℱ) : f.comp (GeometricMorphism.id ℱ) = f := by
  cases f with | mk _ _ adj _ =>
    exact congrArg (GeometricMorphism.mk _ _ · _) (adjunction_id_comp adj)

/-- Associativity `(f.comp g).comp h = f.comp (g.comp h)` for geometric morphisms. -/
theorem geometricMorphism_comp_assoc {ℰ ℱ 𝒢 ℋ : Type*} [Category* ℰ] [Category* ℱ]
    [Category* 𝒢] [Category* ℋ]
    (f : GeometricMorphism ℰ ℱ) (g : GeometricMorphism ℱ 𝒢) (h : GeometricMorphism 𝒢 ℋ) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  cases f with | mk _ _ adj₁ _ =>
  cases g with | mk _ _ adj₂ _ =>
  cases h with | mk _ _ adj₃ _ =>
    exact congrArg (GeometricMorphism.mk _ _ · _) (adjunction_comp_assoc adj₃ adj₂ adj₁).symm

private lemma eqToHom_app_aux {ℰ ℱ : Type*} [Category* ℰ] [Category* ℱ]
    {f g : GeometricMorphism ℰ ℱ} (h : f = g) :
    (eqToHom h).app = eqToHom (congrArg GeometricMorphism.inverseImage h) := by subst h; rfl
private lemma gtop_conj_eqToHom {ℰ ℱ : Type*} [Category* ℰ] [Category* ℱ]
    {f₁ f₂ g₁ g₂ : GeometricMorphism ℰ ℱ} (e₁ : f₁ = f₂) (α : f₂ ⟶ g₁) (e₂ : g₁ = g₂)
    (β : f₁ ⟶ g₂) (h : ∀ X, HEq (α.app.app X) (β.app.app X)) :
    β = eqToHom e₁ ≫ α ≫ eqToHom e₂ := by
  subst e₁ e₂; apply GeometricMorphism.hom_ext; apply NatTrans.ext; funext X
  simpa using (eq_of_heq (h X)).symm
private lemma gtop_five_eqToHom_app {ℰ ℱ : Type*} [Category* ℰ] [Category* ℱ]
    {f₁ f₂ f₃ f₄ f₅ f₆ : GeometricMorphism ℰ ℱ}
    (e₁ : f₁ = f₂) (α : f₂ ⟶ f₃) (e₂ : f₃ = f₄) (β : f₄ ⟶ f₅) (e₃ : f₅ = f₆)
    (X : ℱ) {Z : ℰ} (hZ : f₃.inverseImage.obj X = Z)
    (a : f₁.inverseImage.obj X ⟶ Z) (b : Z ⟶ f₆.inverseImage.obj X)
    (ha : HEq (α.app.app X) a) (hb : HEq (β.app.app X) b) :
    (eqToHom e₁ ≫ α ≫ eqToHom e₂ ≫ β ≫ eqToHom e₃).app.app X = a ≫ b := by
  subst e₁ e₂ e₃ hZ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, GeometricMorphism.hom_comp_app,
    NatTrans.comp_app]
  rw [eq_of_heq ha, eq_of_heq hb]
private lemma gtop_whiskerLeft_eqToHom {ℰ ℱ 𝒢 : Type*} [Category* ℰ] [Category* ℱ] [Category* 𝒢]
    (f : GeometricMorphism ℰ ℱ) {g₁ g₂ : GeometricMorphism ℱ 𝒢} (e : g₁ = g₂) :
    GeometricTrans.whiskerLeft f (eqToHom e) = eqToHom (congrArg f.comp e) := by
  subst e; apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerLeft_app]
private lemma gtop_whiskerRight_eqToHom {ℰ ℱ 𝒢 : Type*} [Category* ℰ] [Category* ℱ] [Category* 𝒢]
    {f₁ f₂ : GeometricMorphism ℰ ℱ} (e : f₁ = f₂) (g : GeometricMorphism ℱ 𝒢) :
    GeometricTrans.whiskerRight (eqToHom e) g = eqToHom (congrArg (·.comp g) e) := by
  subst e; apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerRight_app]

/-- Strict bicategory structure on `GTop.{u}` with geometric morphisms as 1-morphisms and
geometric transformations as 2-morphisms. -/
instance instBicategory : Bicategory.{u + 1, u + 1} GTop.{u} where
  Hom ℰ ℱ := GeometricMorphism ℰ.toTopos.cat ℱ.toTopos.cat
  id ℰ := GeometricMorphism.id ℰ.toTopos.cat; comp f g := f.comp g
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ β := GeometricTrans.whiskerLeft f β
  whiskerRight α g := GeometricTrans.whiskerRight α g
  associator f g h := eqToIso (geometricMorphism_comp_assoc f g h)
  leftUnitor f := eqToIso (geometricMorphism_id_comp f)
  rightUnitor f := eqToIso (geometricMorphism_comp_id f)
  whiskerLeft_id _ _ := by
    apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerLeft_app]
  whiskerLeft_comp _ := by
    intros; apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerLeft_app]
  id_whiskerLeft := by intros; dsimp [eqToIso]; exact gtop_conj_eqToHom _ _ _ _ fun _ ↦ HEq.rfl
  comp_whiskerLeft _ _ := by
    intros; dsimp [eqToIso]; exact gtop_conj_eqToHom _ _ _ _ fun _ ↦ HEq.rfl
  id_whiskerRight _ _ := by
    apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerRight_app]
  comp_whiskerRight := by
    intros; apply GeometricMorphism.hom_ext; ext X; simp [GeometricTrans.whiskerRight_app]
  whiskerRight_id := by intros; dsimp [eqToIso]; exact gtop_conj_eqToHom _ _ _ _ fun _ ↦ HEq.rfl
  whiskerRight_comp := by intros; dsimp [eqToIso]; exact gtop_conj_eqToHom _ _ _ _ fun _ ↦ HEq.rfl
  whisker_assoc := by intros; dsimp [eqToIso]; exact gtop_conj_eqToHom _ _ _ _ fun _ ↦ HEq.rfl
  whisker_exchange := by
    intros; apply GeometricMorphism.hom_ext; ext X
    simp [GeometricTrans.whiskerLeft_app, GeometricTrans.whiskerRight_app]
  pentagon _ _ _ _ := by simp [eqToIso.hom, gtop_whiskerLeft_eqToHom, gtop_whiskerRight_eqToHom]
  triangle _ _ := by simp [eqToIso.hom, gtop_whiskerLeft_eqToHom, gtop_whiskerRight_eqToHom]

/-- `GTop.{u}` is a strict 2-category (`Bicategory.Strict`). -/
instance instStrictBicategory : Bicategory.Strict GTop.{u} where
  id_comp := geometricMorphism_id_comp; comp_id := geometricMorphism_comp_id
  assoc := geometricMorphism_comp_assoc
  leftUnitor_eqToIso _ := rfl; rightUnitor_eqToIso _ := rfl; associator_eqToIso _ _ _ := rfl

@[simp] theorem id_eq (ℰ : GTop.{u}) :
    (𝟙 ℰ : ℰ ⟶ ℰ) = GeometricMorphism.id ℰ.toTopos.cat := rfl
@[simp] theorem comp_eq {ℰ ℱ 𝒢 : GTop.{u}} (f : ℰ ⟶ ℱ) (g : ℱ ⟶ 𝒢) :
    (f ≫ g : ℰ ⟶ 𝒢) = f.comp g := rfl
@[simp] theorem whiskerLeft_app {ℰ ℱ 𝒢 : GTop.{u}} (f : ℰ ⟶ ℱ) {g₁ g₂ : ℱ ⟶ 𝒢} (β : g₁ ⟶ g₂) :
    (f ◁ β).app = Functor.whiskerRight β.app f.inverseImage := rfl
@[simp] theorem whiskerRight_app {ℰ ℱ 𝒢 : GTop.{u}} {f₁ f₂ : ℰ ⟶ ℱ} (α : f₁ ⟶ f₂) (g : ℱ ⟶ 𝒢) :
    (α ▷ g).app = Functor.whiskerLeft g.inverseImage α.app := rfl
@[simp] theorem eqToHom_app {ℰ ℱ : GTop.{u}} {f g : ℰ ⟶ ℱ} (h : f = g) :
    (eqToHom h).app = eqToHom (congrArg GeometricMorphism.inverseImage h) := eqToHom_app_aux h

end GTop

/-- The lax quintet strict double category `GTop^□_lax` of Grothendieck topoi (Definition 2.2.3). -/
abbrev GTopQuintetDouble := LaxQuintetDouble GTop.{u}

/-! ## 2. Double categories of sites `SiteLaxDouble` and `SiteOplaxDouble` (Def 2.2.1) -/

@[simp] theorem SiteMorphism.id_functor (S : SmallSite.{u}) :
    (SiteMorphism.id S).functor = 𝟭 S.cat := rfl
@[simp] theorem SiteMorphism.comp_functor {S T U : SmallSite.{u}}
    (f : SiteMorphism S T) (g : SiteMorphism T U) :
    (f.comp g).functor = f.functor ⋙ g.functor := rfl
@[simp] theorem SiteComorphism.id_functor (S : SmallSite.{u}) :
    (SiteComorphism.id S).functor = 𝟭 S.cat := rfl
@[simp] theorem SiteComorphism.comp_functor {S T U : SmallSite.{u}}
    (G : SiteComorphism S T) (H : SiteComorphism T U) :
    (G.comp H).functor = G.functor ⋙ H.functor := rfl

/-- Object wrapper for the strict double category `Site^♮_lax` of small sites, comorphisms of
sites (vertical), morphisms of sites (horizontal), and lax squares `f ⋙ K ⟶ G ⋙ h`. -/
@[ext]
structure SiteLaxDouble where
  /-- Wrap a small site as an object of `SiteLaxDouble`. -/
  of ::
  /-- The underlying small site. -/
  toSite : SmallSite.{u}

namespace SiteLaxDouble

@[simp] theorem of_toSite (S : SiteLaxDouble.{u}) : of S.toSite = S := rfl

/-- Vertical category of `SiteLaxDouble` given by comorphisms of sites. -/
instance instCategory : Category.{u} SiteLaxDouble.{u} where
  Hom A C := SiteComorphism A.toSite C.toSite; id A := SiteComorphism.id A.toSite
  comp G G' := G.comp G'
  id_comp _ := (by ext1; rfl); comp_id _ := (by ext1; rfl); assoc _ _ _ := (by ext1; rfl)

@[simp] theorem id_functor (A : SiteLaxDouble.{u}) : (𝟙 A : A ⟶ A).functor = 𝟭 A.toSite.cat := rfl
@[simp] theorem comp_functor {A C E : SiteLaxDouble.{u}} (G : A ⟶ C) (G' : C ⟶ E) :
    (G ≫ G').functor = G.functor ⋙ G'.functor := rfl

/-- Strict double category structure on `SiteLaxDouble` (`Site^♮_lax`, Definition 2.2.1). -/
instance instStrictDoubleCategory : StrictDoubleCategory.{u, u, u} SiteLaxDouble.{u} where
  Pro A B := SiteMorphism A.toSite B.toSite; hId A := SiteMorphism.id A.toSite
  hComp f g := f.comp g
  hId_hComp _ := (by ext1; rfl); hComp_hId _ := (by ext1; rfl); hComp_assoc _ _ _ := (by ext1; rfl)
  Sq f G K h := f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor
  vIdSq f := 𝟙 f.functor; hIdSq G := 𝟙 G.functor; hIdSq_id _ := rfl
  vCompSq {A B A' B' A'' B'' f f' f'' G K G' K'} α β :=
    Functor.whiskerRight α K'.functor ≫ Functor.whiskerLeft G.functor β
  hCompSq {A B C A' B' C' f g f' g' G K L} α γ :=
    Functor.whiskerLeft f.functor γ ≫ Functor.whiskerRight α g'.functor
  vIdSq_vCompSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  vCompSq_vIdSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  vCompSq_assoc _ _ _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp [Category.assoc]
  hIdSq_comp _ _ := by apply NatTrans.ext; funext X; simp
  hIdSq_hCompSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  hCompSq_hIdSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  hCompSq_assoc _ _ _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp [Category.assoc]
  hCompSq_vIdSq _ _ := by apply NatTrans.ext; funext X; simp
  interchange α₁ α₂ γ₁ γ₂ := by
    apply NatTrans.ext; funext X
    simp only [comp_functor, SiteMorphism.comp_functor, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
    congr 1; rw [← Category.assoc, ← Category.assoc]; congr 1; exact (γ₂.naturality (α₁.app X)).symm

end SiteLaxDouble

/-- Object wrapper for the strict double category `Site^♮_oplax` of small sites, comorphisms of
sites (vertical), morphisms of sites (horizontal), and oplax squares `G ⋙ h ⟶ f ⋙ K`. -/
@[ext]
structure SiteOplaxDouble where
  /-- Wrap a small site as an object of `SiteOplaxDouble`. -/
  of ::
  /-- The underlying small site. -/
  toSite : SmallSite.{u}

namespace SiteOplaxDouble

@[simp] theorem of_toSite (S : SiteOplaxDouble.{u}) : of S.toSite = S := rfl

/-- Vertical category of `SiteOplaxDouble` given by comorphisms of sites. -/
instance instCategory : Category.{u} SiteOplaxDouble.{u} where
  Hom A C := SiteComorphism A.toSite C.toSite; id A := SiteComorphism.id A.toSite
  comp G G' := G.comp G'
  id_comp _ := (by ext1; rfl); comp_id _ := (by ext1; rfl); assoc _ _ _ := (by ext1; rfl)

@[simp] theorem id_functor (A : SiteOplaxDouble.{u}) :
    (𝟙 A : A ⟶ A).functor = 𝟭 A.toSite.cat := rfl
@[simp] theorem comp_functor {A C E : SiteOplaxDouble.{u}} (G : A ⟶ C) (G' : C ⟶ E) :
    (G ≫ G').functor = G.functor ⋙ G'.functor := rfl

/-- Strict double category structure on `SiteOplaxDouble` (`Site^♮_oplax`, Definition 2.2.1). -/
instance instStrictDoubleCategory : StrictDoubleCategory.{u, u, u} SiteOplaxDouble.{u} where
  Pro A B := SiteMorphism A.toSite B.toSite; hId A := SiteMorphism.id A.toSite
  hComp f g := f.comp g
  hId_hComp _ := (by ext1; rfl); hComp_hId _ := (by ext1; rfl); hComp_assoc _ _ _ := (by ext1; rfl)
  Sq f G K h := G.functor ⋙ h.functor ⟶ f.functor ⋙ K.functor
  vIdSq f := 𝟙 f.functor; hIdSq G := 𝟙 G.functor; hIdSq_id _ := rfl
  vCompSq {A B A' B' A'' B'' f f' f'' G K G' K'} α β :=
    Functor.whiskerLeft G.functor β ≫ Functor.whiskerRight α K'.functor
  hCompSq {A B C A' B' C' f g f' g' G K L} α γ :=
    Functor.whiskerRight α g'.functor ≫ Functor.whiskerLeft f.functor γ
  vIdSq_vCompSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  vCompSq_vIdSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  vCompSq_assoc _ _ _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp [Category.assoc]
  hIdSq_comp _ _ := by apply NatTrans.ext; funext X; simp
  hIdSq_hCompSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  hCompSq_hIdSq _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp
  hCompSq_assoc _ _ _ := by apply heq_of_eq; apply NatTrans.ext; funext X; simp [Category.assoc]
  hCompSq_vIdSq _ _ := by apply NatTrans.ext; funext X; simp
  interchange α₁ α₂ γ₁ γ₂ := by
    apply NatTrans.ext; funext X
    simp only [comp_functor, SiteMorphism.comp_functor, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
    congr 1; rw [← Category.assoc, ← Category.assoc]; congr 1; exact γ₂.naturality (α₁.app X)

end SiteOplaxDouble

/-- The underlying horizontal 2-category `Site^♭` of sites and morphisms of sites. -/
abbrev SiteFlatBicat := HorBicat SiteLaxDouble.{u}
/-- The underlying vertical 2-category `Site^♯` of sites and comorphisms of sites. -/
abbrev SiteSharpBicat := VerBicat SiteLaxDouble.{u}

/-! ## 3. Sheafification on double cells (Section 2.2) -/

/-- Geometric morphism `Sh(f) : Sh(B) ⟶ Sh(A)` induced by a morphism of small sites `f : A ⟶ B`. -/
@[expose] noncomputable def siteMorphismGeometric {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    GTop.of B.toTopos ⟶ GTop.of A.toTopos :=
  let _ := f.isSiteMorphism
  Functor.IsSiteMorphism.toGeometricMorphism f.functor A.topology B.topology

/-- Geometric morphism `C_G : Sh(A) ⟶ Sh(C)` induced by a comorphism of small sites `G : A ⟶ C`. -/
@[expose] noncomputable def siteComorphismGeometric {A C : SmallSite.{u}} (G : SiteComorphism A C) :
    GTop.of A.toTopos ⟶ GTop.of C.toTopos :=
  let _ := G.isCocontinuous
  Functor.IsCocontinuous.toGeometricMorphism G.functor A.topology C.topology

@[simp] theorem siteMorphismGeometric_inverseImage {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    let _ := f.isSiteMorphism
    (siteMorphismGeometric f).inverseImage =
      f.functor.sheafPullback (Type u) A.topology B.topology := rfl
@[simp] theorem siteMorphismGeometric_directImage {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    let _ := f.isSiteMorphism
    (siteMorphismGeometric f).directImage =
      f.functor.sheafPushforwardContinuous (Type u) A.topology B.topology := rfl
@[simp] theorem siteComorphismGeometric_inverseImage {A C : SmallSite.{u}}
    (G : SiteComorphism A C) :
    (siteComorphismGeometric G).inverseImage =
      G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology := rfl
@[simp] theorem siteComorphismGeometric_directImage {A C : SmallSite.{u}} (G : SiteComorphism A C) :
    let _ := G.isCocontinuous
    (siteComorphismGeometric G).directImage =
      G.functor.sheafPushforwardCocontinuous (Type u) A.topology C.topology := rfl

private noncomputable abbrev shPull {A B : SmallSite.{u}} (f : SiteMorphism A B) :=
  let _ := f.isSiteMorphism; f.functor.sheafPullback (Type u) A.topology B.topology
private noncomputable abbrev shPush {A B : SmallSite.{u}} (f : SiteMorphism A B) :=
  let _ := f.isSiteMorphism; f.functor.sheafPushforwardContinuous (Type u) A.topology B.topology
private noncomputable abbrev shAdj {A B : SmallSite.{u}} (f : SiteMorphism A B) :=
  let _ := f.isSiteMorphism; f.functor.sheafAdjunctionContinuous (Type u) A.topology B.topology
private noncomputable abbrev cocPull {A C : SmallSite.{u}} (G : SiteComorphism A C) :=
  G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology
private noncomputable abbrev shifyAdj (S : SmallSite.{u}) :=
  sheafificationAdjunction S.topology (Type u)
private noncomputable def localCocontinuousAdj {A C : SmallSite.{u}} (G : SiteComorphism A C) :
    cocPull G ⊣
      let _ := G.isCocontinuous
      G.functor.sheafPushforwardCocontinuous (Type u) A.topology C.topology :=
  let _ := G.isCocontinuous
  ((G.functor.op.ranAdjunction (Type u)).comp (shifyAdj A)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf C.topology (Type u)) (Functor.FullyFaithful.id _) (Iso.refl _)
    (G.functor.sheafPushforwardCocontinuousCompSheafToPresheafIso
      (Type u) A.topology C.topology).symm
private lemma sheaf_hom_ext_of_unit {A : SmallSite.{u}} {P : A.catᵒᵖ ⥤ Type u}
    {F : Sheaf A.topology (Type u)} {f g : (presheafToSheaf A.topology (Type u)).obj P ⟶ F}
    (h : (shifyAdj A).unit.app P ≫ f.hom = (shifyAdj A).unit.app P ≫ g.hom) : f = g :=
  ((shifyAdj A).homEquiv P F).injective
    (by rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]; exact h)
private lemma localCocontinuousAdj_unit_app_hom {A C : SmallSite.{u}} (G : SiteComorphism A C)
    (F : Sheaf C.topology (Type u)) :
    ((localCocontinuousAdj G).unit.app F).hom =
      ((G.functor.op.ranAdjunction (Type u)).comp (shifyAdj A)).unit.app F.obj := by
  let _ := G.isCocontinuous
  have h := ((G.functor.op.ranAdjunction (Type u)).comp
    (shifyAdj A)).map_restrictFullyFaithful_unit_app (L := cocPull G)
    (fullyFaithfulSheafToPresheaf C.topology (Type u)) (Functor.FullyFaithful.id _) (Iso.refl _)
    (G.functor.sheafPushforwardCocontinuousCompSheafToPresheafIso
      (Type u) A.topology C.topology).symm F
  apply NatTrans.ext; funext X; ext x
  have hmid := (sheafToPresheaf A.topology (Type u) ⋙ G.functor.op.ran).map_id
    ((presheafToSheaf A.topology (Type u)).obj ((rest G.functor).obj F.obj))
  exact congrArg (fun m ↦ m x) ((congr_app h X).trans (congrArg (fun τ ↦
    ((((G.functor.op.ranAdjunction (Type u)).comp (shifyAdj A)).unit.app F.obj) ≫
      τ ≫ 𝟙 _).app X) hmid))
private noncomputable def cocontinuousSheafifyHom {A C : SmallSite.{u}} (G : SiteComorphism A C) :
    rest G.functor ⋙ presheafToSheaf A.topology (Type u) ⟶
      presheafToSheaf C.topology (Type u) ⋙ cocPull G :=
  Functor.whiskerRight (shifyAdj C).unit (rest G.functor ⋙ presheafToSheaf A.topology (Type u))
private lemma cocontinuousSheafifyHom_eq_leftAdjointUniq {A C : SmallSite.{u}}
    (G : SiteComorphism A C) :
    let _ := G.isCocontinuous
    let adj₁ := (shifyAdj C).comp (localCocontinuousAdj G)
    let adj₂ := (G.functor.op.ranAdjunction (Type u)).comp (shifyAdj A)
    cocontinuousSheafifyHom G = (adj₂.leftAdjointUniq adj₁).hom := by
  let _ := G.isCocontinuous
  set adj₁ := (shifyAdj C).comp (localCocontinuousAdj G)
  set adj₂ := (G.functor.op.ranAdjunction (Type u)).comp (shifyAdj A)
  apply NatTrans.ext; funext P; apply (adj₂.homEquiv P _).injective
  rw [adj₂.homEquiv_unit, adj₂.homEquiv_unit, adj₂.unit_leftAdjointUniq_hom_app adj₁ P]
  change adj₂.unit.app P ≫ G.functor.op.ran.map ((sheafToPresheaf A.topology (Type u)).map
      ((presheafToSheaf A.topology (Type u)).map ((rest G.functor).map ((shifyAdj C).unit.app P))))
    = (shifyAdj C).unit.app P ≫
      ((localCocontinuousAdj G).unit.app ((presheafToSheaf C.topology (Type u)).obj P)).hom
  rw [localCocontinuousAdj_unit_app_hom G]
  dsimp only [adj₂]
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Category.assoc, ← Functor.map_comp,
    show (shifyAdj A).unit.app ((rest G.functor).obj P) ≫
        (sheafToPresheaf A.topology (Type u)).map ((presheafToSheaf A.topology (Type u)).map
          ((rest G.functor).map ((shifyAdj C).unit.app P))) =
        (rest G.functor).map ((shifyAdj C).unit.app P) ≫ (shifyAdj A).unit.app _ from
      ((shifyAdj A).unit.naturality ((rest G.functor).map ((shifyAdj C).unit.app P))).symm,
    Functor.map_comp, ← Category.assoc]
  exact congrArg (· ≫ G.functor.op.ran.map ((shifyAdj A).unit.app _))
    ((G.functor.op.ranAdjunction (Type u)).unit.naturality ((shifyAdj C).unit.app P)).symm
private instance isIso_cocontinuousSheafifyHom {A C : SmallSite.{u}} (G : SiteComorphism A C) :
    IsIso (cocontinuousSheafifyHom G) := by
  rw [cocontinuousSheafifyHom_eq_leftAdjointUniq G]; infer_instance

/-- Canonical sheafification compatibility isomorphism `rest G ⋙ a_A ≅ a_C ⋙ C_G^*` for a
comorphism of sites `G : A ⟶ C`, whose forward map is whiskering with the `C`-sheafification unit.
-/
noncomputable def sheafPullbackCocontinuousPresheafIso {A C : SmallSite.{u}}
    (G : SiteComorphism A C) :
    rest G.functor ⋙ presheafToSheaf A.topology (Type u) ≅
      presheafToSheaf C.topology (Type u) ⋙
        G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology :=
  asIso (cocontinuousSheafifyHom G)

@[simp] theorem sheafPullbackCocontinuousPresheafIso_hom_app {A C : SmallSite.{u}}
    (G : SiteComorphism A C) (P : C.catᵒᵖ ⥤ Type u) :
    (sheafPullbackCocontinuousPresheafIso G).hom.app P =
      (presheafToSheaf A.topology (Type u)).map
        ((rest G.functor).map ((sheafificationAdjunction C.topology (Type u)).unit.app P)) := by
  rfl

/-- Canonical sheafification compatibility isomorphism `a_A ⋙ Sh(f)^* ≅ lext f ⋙ a_B` for a
morphism of sites `f : A ⟶ B`. -/
noncomputable def sheafPullbackPresheafIso {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    let _ := f.isSiteMorphism
    presheafToSheaf A.topology (Type u) ⋙
        f.functor.sheafPullback (Type u) A.topology B.topology ≅
      lext f.functor ⋙ presheafToSheaf B.topology (Type u) :=
  let _ := f.isSiteMorphism
  ((shifyAdj A).comp (shAdj f)).leftAdjointUniq
    ((f.functor.op.lanAdjunction (Type u)).comp (shifyAdj B))

private noncomputable def directCrossCellAux {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) (F : Sheaf D.topology (Type u)) :
    (rest G.functor).obj ((sheafToPresheaf C.topology (Type u)).obj ((shPush h).obj F)) ⟶
      (sheafToPresheaf A.topology (Type u)).obj ((cocPull K ⋙ shPush f).obj F) where
  app X := F.obj.map (φ.app X.unop).op ≫
    ((shifyAdj B).unit.app (K.functor.op ⋙ F.obj)).app (op (f.functor.obj X.unop))
  naturality {X Y} u := by
    have hη := ((shifyAdj B).unit.app (K.functor.op ⋙ F.obj)).naturality (f.functor.map u.unop).op
    dsimp [shPush, cocPull, Functor.sheafPushforwardContinuous] at hη ⊢
    simp only [Functor.sheafPullbackCocontinuous_def] at hη ⊢; dsimp at hη ⊢
    rw [Category.assoc, ← hη, ← Category.assoc, ← F.obj.map_comp, ← Category.assoc,
      ← F.obj.map_comp]
    congr 2; exact (congrArg Quiver.Hom.op (φ.naturality u.unop)).symm
private noncomputable def directCrossCell {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    shPush h ⋙ cocPull G ⟶ cocPull K ⋙ shPush f where
  app F := ((shifyAdj A).homEquiv _ _).symm (directCrossCellAux φ F)
  naturality {F₁ F₂} g := by
    apply ((shifyAdj A).homEquiv _ _).injective
    have hL := (shifyAdj A).homEquiv_naturality_left ((rest G.functor).map ((shPush h).map g).hom)
      (((shifyAdj A).homEquiv _ _).symm (directCrossCellAux φ F₂))
    have hR := (shifyAdj A).homEquiv_naturality_right
      (((shifyAdj A).homEquiv _ _).symm (directCrossCellAux φ F₁)) ((cocPull K ⋙ shPush f).map g)
    rw [Equiv.apply_symm_apply] at hL hR
    refine hL.trans (Eq.trans ?_ hR.symm)
    apply NatTrans.ext; funext ⟨a⟩
    dsimp [directCrossCellAux, shPush, cocPull, Functor.sheafPushforwardContinuous]
    simp only [Functor.sheafPullbackCocontinuous_def]; dsimp
    have hη := congr_app ((shifyAdj B).unit.naturality (Functor.whiskerLeft K.functor.op g.hom))
      (op (f.functor.obj a))
    dsimp at hη; rw [Category.assoc, ← hη, ← Category.assoc, ← Category.assoc]
    congr 1; exact (g.hom.naturality (φ.app a).op).symm
private lemma directCrossCell_unit_app {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) (F : Sheaf D.topology (Type u)) :
    (shifyAdj A).unit.app _ ≫ ((directCrossCell φ).app F).hom = directCrossCellAux φ F := by
  have h1 := ((shifyAdj A).homEquiv _ _).apply_symm_apply (directCrossCellAux φ F)
  rwa [Adjunction.homEquiv_unit] at h1

/-- The canonical sheaf-level cross-adjoint transformation
`sheafCrossAdjointFlat φ : C_G^* ⋙ Sh(f)^* ⟶ Sh(h)^* ⋙ C_K^*` induced by a lax square
`φ : f ⋙ K ⟶ G ⋙ h` of morphisms and comorphisms of sites (Section 2.2). -/
noncomputable def sheafCrossAdjointFlat {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
    G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology ⋙
        f.functor.sheafPullback (Type u) A.topology B.topology ⟶
      h.functor.sheafPullback (Type u) C.topology D.topology ⋙
        K.functor.sheafPullbackCocontinuous (Type u) B.topology D.topology :=
  (mateEquiv (shAdj h) (shAdj f)).symm (directCrossCell φ)

private lemma mateEquiv_sheafCrossAdjointFlat {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    mateEquiv (shAdj h) (shAdj f) (sheafCrossAdjointFlat φ) = directCrossCell φ :=
  (mateEquiv (shAdj h) (shAdj f)).apply_symm_apply _

/-- Compatibility of `sheafCrossAdjointFlat φ` with presheaf-level left Kan base change
(`TwoSquare.lanBaseChange`, i.e., `crossAdjointFlat`) under sheafification. -/
theorem sheafCrossAdjointFlat_comp_presheafToSheaf {A B C D : SmallSite.{u}}
    {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor) :
    let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
    let w : TwoSquare G.functor.op f.functor.op h.functor.op K.functor.op := NatTrans.op φ
    Functor.whiskerLeft (rest G.functor) (sheafPullbackPresheafIso f).inv ≫
        Functor.whiskerRight (sheafPullbackCocontinuousPresheafIso G).hom
          (f.functor.sheafPullback (Type u) A.topology B.topology) ≫
        Functor.whiskerLeft (presheafToSheaf C.topology (Type u)) (sheafCrossAdjointFlat φ) =
      Functor.whiskerRight (w.lanBaseChange (D := Type u)) (presheafToSheaf B.topology (Type u)) ≫
        Functor.whiskerLeft (lext h.functor) (sheafPullbackCocontinuousPresheafIso K).hom ≫
        Functor.whiskerRight (sheafPullbackPresheafIso h).inv
          (K.functor.sheafPullbackCocontinuous (Type u) B.topology D.topology) := by
  let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
  let w : TwoSquare G.functor.op f.functor.op h.functor.op K.functor.op := NatTrans.op φ
  set adj_f_psh := (f.functor.op.lanAdjunction (Type u)).comp (shifyAdj B)
  set adj_f_sh := (shifyAdj A).comp (shAdj f)
  set adj_h_psh := (h.functor.op.lanAdjunction (Type u)).comp (shifyAdj D)
  set adj_h_sh := (shifyAdj C).comp (shAdj h)
  apply NatTrans.ext; funext P; apply (adj_f_psh.homEquiv ((rest G.functor).obj P) _).injective
  rw [adj_f_psh.homEquiv_unit, adj_f_psh.homEquiv_unit]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map]
  let aC := (presheafToSheaf C.topology (Type u)).obj P
  have hf_iso : adj_f_psh.unit.app ((rest G.functor).obj P) ≫
      (rest f.functor).map ((sheafPullbackPresheafIso f).inv.app ((rest G.functor).obj P)).hom =
      adj_f_sh.unit.app ((rest G.functor).obj P) :=
    adj_f_psh.unit_leftAdjointUniq_hom_app adj_f_sh ((rest G.functor).obj P)
  have hh_iso : adj_h_psh.unit.app P ≫
      (rest h.functor).map ((sheafPullbackPresheafIso h).inv.app P).hom = adj_h_sh.unit.app P :=
    adj_h_psh.unit_leftAdjointUniq_hom_app adj_h_sh P
  have hLHS : adj_f_psh.unit.app ((rest G.functor).obj P) ≫
      (rest f.functor).map (((sheafPullbackPresheafIso f).inv.app ((rest G.functor).obj P)).hom ≫
          ((shPull f).map ((sheafPullbackCocontinuousPresheafIso G).hom.app P)).hom ≫
          ((sheafCrossAdjointFlat φ).app aC).hom) =
      (rest G.functor).map (adj_h_sh.unit.app P) ≫ directCrossCellAux φ ((shPull h).obj aC) := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hf_iso]
    have hnat_f := (congrArg (fun m ↦ m.hom)
      ((shAdj f).unit.naturality ((sheafPullbackCocontinuousPresheafIso G).hom.app P))).symm
    have hnat_ηA : (shifyAdj A).unit.app ((rest G.functor).obj P) ≫
        ((sheafPullbackCocontinuousPresheafIso G).hom.app P).hom =
        (rest G.functor).map ((shifyAdj C).unit.app P) ≫
          (shifyAdj A).unit.app ((rest G.functor).obj aC.obj) := by
      rw [sheafPullbackCocontinuousPresheafIso_hom_app]
      exact ((shifyAdj A).unit.naturality ((rest G.functor).map ((shifyAdj C).unit.app P))).symm
    have hmate := (congrArg (fun m ↦ m.hom)
      (unit_mateEquiv_symm (shAdj h) (shAdj f) (directCrossCell φ) aC)).symm
    have hnat_ηA₂ := ((shifyAdj A).unit.naturality
      ((rest G.functor).map (((shAdj h).unit.app aC).hom))).symm
    apply NatTrans.ext; funext ⟨a⟩; ext x
    refine (congrArg (((rest f.functor).map (((sheafCrossAdjointFlat φ).app aC).hom)).app (op a))
      (congrArg (fun m ↦ m.app (op a)
        (((shifyAdj A).unit.app ((rest G.functor).obj P)).app (op a) x)) hnat_f)).trans ?_
    refine (congrArg (fun z ↦
        ((rest f.functor).map (((sheafCrossAdjointFlat φ).app aC).hom)).app (op a)
          (((shAdj f).unit.app ((cocPull G).obj aC)).hom.app (op a) z))
      (congrArg (fun m ↦ m.app (op a) x) hnat_ηA)).trans ?_
    refine (congrArg (fun m ↦ m.app (op a)
      (((shifyAdj A).unit.app ((rest G.functor).obj aC.obj)).app (op a)
        (((rest G.functor).map ((shifyAdj C).unit.app P)).app (op a) x))) hmate).trans ?_
    refine (congrArg (((directCrossCell φ).app ((shPull h).obj aC)).hom.app (op a))
      (congrArg (fun m ↦ m.app (op a)
        (((rest G.functor).map ((shifyAdj C).unit.app P)).app (op a) x)) hnat_ηA₂)).trans ?_
    exact congrArg (fun m ↦ m.app (op a)
      (((rest G.functor).map (((shAdj h).unit.app aC).hom)).app (op a)
        (((rest G.functor).map ((shifyAdj C).unit.app P)).app (op a) x)))
      (directCrossCell_unit_app φ ((shPull h).obj aC))
  have hRHS : adj_f_psh.unit.app ((rest G.functor).obj P) ≫
      (rest f.functor).map
        (((presheafToSheaf B.topology (Type u)).map ((w.lanBaseChange (D := Type u)).app P)).hom ≫
          ((sheafPullbackCocontinuousPresheafIso K).hom.app ((lext h.functor).obj P)).hom ≫
          ((cocPull K).map ((sheafPullbackPresheafIso h).inv.app P)).hom) =
      (rest G.functor).map (adj_h_sh.unit.app P) ≫ directCrossCellAux φ ((shPull h).obj aC) := by
    dsimp only [adj_f_psh]; rw [Adjunction.comp_unit_app, Category.assoc, ← Functor.map_comp]
    let m₁ := (w.lanBaseChange (D := Type u)).app P
    let m₂ := (rest K.functor).map ((shifyAdj D).unit.app ((lext h.functor).obj P))
    let m₃ := (rest K.functor).map (((sheafPullbackPresheafIso h).inv.app P).hom)
    let ηB := (shifyAdj B).unit.app ((lext f.functor).obj ((rest G.functor).obj P))
    let rhsH := ((presheafToSheaf B.topology (Type u)).map m₁).hom ≫
      ((sheafPullbackCocontinuousPresheafIso K).hom.app ((lext h.functor).obj P)).hom ≫
      ((cocPull K).map ((sheafPullbackPresheafIso h).inv.app P)).hom
    have hinside : ηB ≫ rhsH =
        m₁ ≫ m₂ ≫ m₃ ≫ (shifyAdj B).unit.app ((rest K.functor).obj (((shPull h).obj aC).obj)) := by
      have h1 := (shifyAdj B).unit.naturality m₁; have h2 := (shifyAdj B).unit.naturality m₂
      have h3 := (shifyAdj B).unit.naturality m₃
      dsimp only [ηB, rhsH]; rw [sheafPullbackCocontinuousPresheafIso_hom_app]
      dsimp [m₂, m₃, cocPull] at h1 h2 h3 ⊢
      simp only [Functor.sheafPullbackCocontinuous_def] at h1 h2 h3 ⊢; dsimp at h1 h2 h3 ⊢
      rw [← Category.assoc, ← h1, Category.assoc,
        ← Category.assoc _ ((presheafToSheaf B.topology (Type u)).map _).hom,
        ← h2, Category.assoc, ← h3]
    have hRHS1 : (f.functor.op.lanAdjunction (Type u)).unit.app ((rest G.functor).obj P) ≫
        (rest f.functor).map (ηB ≫ rhsH) =
        ((f.functor.op.lanAdjunction (Type u)).unit.app ((rest G.functor).obj P) ≫
          (rest f.functor).map m₁) ≫ (rest f.functor).map m₂ ≫ (rest f.functor).map m₃ ≫
          (rest f.functor).map
            ((shifyAdj B).unit.app ((rest K.functor).obj (((shPull h).obj aC).obj))) := by
      apply NatTrans.ext; funext ⟨a⟩
      have hcomp := congr_app hinside (f.functor.op.obj (op a))
      simp only [Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, NatTrans.comp_app,
        Category.assoc] at hcomp ⊢; rw [hcomp]; rfl
    refine hRHS1.trans ?_
    have hbc : (f.functor.op.lanAdjunction (Type u)).unit.app ((rest G.functor).obj P) ≫
        (rest f.functor).map m₁ = (rest G.functor).map (h.functor.op.lanUnit.app P) ≫
          Functor.whiskerRight (NatTrans.op φ) ((lext h.functor).obj P) := by
      have h0 := ((f.functor.op.lanAdjunction (Type u)).homEquiv _ _).apply_symm_apply
        ((Functor.LeftExtension.mk _ (h.functor.op.lanUnit.app P)).compTwoSquare w).hom
      rw [Adjunction.homEquiv_unit] at h0; apply NatTrans.ext; funext ⟨a⟩
      simpa [m₁, w, TwoSquare.lanBaseChange_app,
        Functor.LeftExtension.compTwoSquare] using congr_app h0 (op a)
    have hnat_φ : ∀ {Q₁ Q₂ : D.catᵒᵖ ⥤ Type u} (τ : Q₁ ⟶ Q₂),
        Functor.whiskerRight (NatTrans.op φ) Q₁ ≫ (rest f.functor).map ((rest K.functor).map τ) =
          (rest G.functor).map ((rest h.functor).map τ) ≫
            Functor.whiskerRight (NatTrans.op φ) Q₂ := fun τ ↦ by
      apply NatTrans.ext; funext ⟨a⟩; exact τ.naturality (φ.app a).op
    dsimp only [m₂, m₃]
    rw [hbc, Category.assoc ((rest G.functor).map _),
      ← Category.assoc (Functor.whiskerRight (NatTrans.op φ) _), hnat_φ,
      Category.assoc ((rest G.functor).map ((rest h.functor).map _)),
      ← Category.assoc (Functor.whiskerRight (NatTrans.op φ) _), hnat_φ,
      ← Category.assoc, ← Category.assoc]
    have hh_comp : (rest G.functor).map (h.functor.op.lanUnit.app P) ≫
        (rest G.functor).map ((rest h.functor).map ((shifyAdj D).unit.app ((lext h.functor).obj P)))
        ≫ (rest G.functor).map ((rest h.functor).map (((sheafPullbackPresheafIso h).inv.app P).hom))
        = (rest G.functor).map (adj_h_sh.unit.app P) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (rest G.functor).map ((Category.assoc _ _ _).symm.trans hh_iso)
    simp only [← Category.assoc] at hh_comp ⊢; rw [hh_comp]; apply NatTrans.ext; funext ⟨a⟩; rfl
  exact hLHS.trans hRHS.symm

/-- The square `sheafMapSq φ` in `GTopQuintetDouble.{u}` induced by a square `φ` in
`HorOpDouble SiteLaxDouble.{u}`. -/
@[expose] noncomputable def sheafMapSq {B A D C : HorOpDouble SiteLaxDouble.{u}}
    {f : Pro B A} {K : B ⟶ D} {G : A ⟶ C} {h : Pro D C} (φ : Sq f K G h) :
    Sq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f) (siteComorphismGeometric K)
      (siteComorphismGeometric G) (siteMorphismGeometric h) := ⟨sheafCrossAdjointFlat φ⟩

/-! ## 4. Theorem 2.2.5: The sheafification pseudo double functor -/

private lemma gtopQuintet_app_heq {a b a' b' : GTopQuintetDouble.{u}}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'} (h : HEq α₁ α₂) : HEq α₁.app α₂.app := by
  subst hM hu hv hM'; cases h; rfl
private lemma gtopQuintet_vIdSq_app {a b : GTopQuintetDouble.{u}} (f : Pro a b) :
    (vIdSq (D := GTopQuintetDouble.{u}) f).app = 𝟙 f.inverseImage :=
  GTop.eqToHom_app ((Bicategory.Strict.comp_id (a := a.as) (b := b.as) f).trans
    (Bicategory.Strict.id_comp (a := a.as) (b := b.as) f).symm)
private lemma gtopQuintet_hIdSq_app {a b : GTopQuintetDouble.{u}} (u : a ⟶ b) :
    (hIdSq (D := GTopQuintetDouble.{u}) u).app = 𝟙 u.inverseImage :=
  GTop.eqToHom_app ((Bicategory.Strict.id_comp (a := a.as) (b := b.as) u).trans
    (Bicategory.Strict.comp_id (a := a.as) (b := b.as) u).symm)
private lemma gtopQuintet_vCompSq_app_app {a b a' b' a'' b'' : GTopQuintetDouble.{u}}
    {f : Pro a b} {f' : Pro a' b'} {f'' : Pro a'' b''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''}
    (α : Sq f u v f') (β : Sq f' u' v' f'') (X : b''.as.toTopos.cat) :
    (vCompSq α β).app.app X =
      α.app.app (v'.inverseImage.obj X) ≫ u.inverseImage.map (β.app.app X) := by
  let f₀ : a.as ⟶ b.as := f; let f₁ : a'.as ⟶ b'.as := f'; let f₂ : a''.as ⟶ b''.as := f''
  let u₀ : a.as ⟶ a'.as := u; let v₀ : b.as ⟶ b'.as := v
  let u₁ : a'.as ⟶ a''.as := u'; let v₁ : b'.as ⟶ b''.as := v'
  exact GTop.gtop_five_eqToHom_app (Bicategory.Strict.assoc f₀ v₀ v₁).symm (α ▷ v₁)
    (Bicategory.Strict.assoc u₀ f₁ v₁) (u₀ ◁ β) (Bicategory.Strict.assoc u₀ u₁ f₂).symm
    X rfl (α.app.app (v₁.inverseImage.obj X)) (u₀.inverseImage.map (β.app.app X)) HEq.rfl HEq.rfl
private lemma gtopQuintet_hCompSq_app_app {a b c a' b' c' : GTopQuintetDouble.{u}}
    {f : Pro a b} {g : Pro b c} {f' : Pro a' b'} {g' : Pro b' c'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
    (α : Sq f u v f') (γ : Sq g v w g') (X : c'.as.toTopos.cat) :
    (hCompSq α γ).app.app X =
      f.inverseImage.map (γ.app.app X) ≫ α.app.app (g'.inverseImage.obj X) := by
  let f₀ : a.as ⟶ b.as := f; let g₀ : b.as ⟶ c.as := g
  let f₁ : a'.as ⟶ b'.as := f'; let g₁ : b'.as ⟶ c'.as := g'
  let u₀ : a.as ⟶ a'.as := u; let v₀ : b.as ⟶ b'.as := v; let w₀ : c.as ⟶ c'.as := w
  exact GTop.gtop_five_eqToHom_app (Bicategory.Strict.assoc f₀ g₀ w₀) (f₀ ◁ γ)
    (Bicategory.Strict.assoc f₀ v₀ g₁).symm (α ▷ g₁) (Bicategory.Strict.assoc u₀ f₁ g₁)
    X rfl (f₀.inverseImage.map (γ.app.app X)) (α.app.app (g₁.inverseImage.obj X)) HEq.rfl HEq.rfl
private lemma gtopQuintet_verComp_app {a b : GTopQuintetDouble.{u}}
    {u₁ u₂ u₃ : VerBicat.mk a ⟶ VerBicat.mk b} (α : u₁ ⟶ u₂) (β : u₂ ⟶ u₃) :
    (α ≫ β : u₁ ⟶ u₃).app = β.app ≫ α.app := by
  have hcomp : (α ≫ β : u₁ ⟶ u₃).app = (hCompSq (D := GTopQuintetDouble.{u}) α β).app :=
    eq_of_heq (gtopQuintet_app_heq (hId_hComp (hId a)).symm rfl rfl (hId_hComp (hId b)).symm
      (vCompGlobular_heq (D := TransposeDouble GTopQuintetDouble.{u}) α β))
  apply NatTrans.ext; funext X; exact (congr_app hcomp X).trans (gtopQuintet_hCompSq_app_app α β X)
private lemma gtopQuintet_horComp_app {a b : GTopQuintetDouble.{u}}
    {M₁ M₂ M₃ : HorBicat.mk a ⟶ HorBicat.mk b} (α : M₁ ⟶ M₂) (β : M₂ ⟶ M₃) :
    (α ≫ β : M₁ ⟶ M₃).app = α.app ≫ β.app := by
  have hcomp : (α ≫ β : M₁ ⟶ M₃).app = (vCompSq (D := GTopQuintetDouble.{u}) α β).app :=
    eq_of_heq (gtopQuintet_app_heq rfl (Category.id_comp (𝟙 a)).symm (Category.id_comp (𝟙 b)).symm
      rfl (vCompGlobular_heq (D := GTopQuintetDouble.{u}) α β))
  apply NatTrans.ext; funext X; exact (congr_app hcomp X).trans (gtopQuintet_vCompSq_app_app α β X)
private lemma gtopQuintet_verId_app {a b : GTopQuintetDouble.{u}}
    (u : VerBicat.mk a ⟶ VerBicat.mk b) :
    (𝟙 u : u ⟶ u).app = 𝟙 (u : a.as ⟶ b.as).inverseImage := gtopQuintet_hIdSq_app u
private lemma gtopQuintet_horId_app {a b : GTopQuintetDouble.{u}}
    (M : HorBicat.mk a ⟶ HorBicat.mk b) :
    (𝟙 M : M ⟶ M).app = 𝟙 (HorBicat.toPro M).inverseImage := gtopQuintet_vIdSq_app M
private lemma gtopQuintet_hCompSq_vCompSq_app_app {a b c b' c' a'' b'' c'' : GTopQuintetDouble.{u}}
    {f : Pro a b} {g : Pro b c} {g' : Pro b' c'} {f'' : Pro a'' b''} {g'' : Pro b'' c''}
    {U : a ⟶ a''} {v : b ⟶ b'} {w : c ⟶ c'} {v' : b' ⟶ b''} {w' : c' ⟶ c''}
    (α : Sq f U (v ≫ v') f'') (β : Sq g v w g') (γ : Sq g' v' w' g'') (X : c''.as.toTopos.cat) :
    (hCompSq α (vCompSq β γ)).app.app X = f.inverseImage.map (β.app.app (w'.inverseImage.obj X)) ≫
      f.inverseImage.map (v.inverseImage.map (γ.app.app X)) ≫ α.app.app (g''.inverseImage.obj X) :=
  ((gtopQuintet_hCompSq_app_app α (vCompSq β γ) X).trans (congrArg (· ≫ _)
    ((congrArg f.inverseImage.map (gtopQuintet_vCompSq_app_app β γ X)).trans
      (f.inverseImage.map_comp _ _)))).trans (Category.assoc _ _ _)
private lemma gtopQuintet_vCompSq_hCompSq_app_app {a c a' b' c' a'' b'' c'' : GTopQuintetDouble.{u}}
    {F : Pro a c} {f' : Pro a' b'} {g' : Pro b' c'} {f'' : Pro a'' b''} {g'' : Pro b'' c''}
    {u : a ⟶ a'} {w : c ⟶ c'} {u' : a' ⟶ a''} {v' : b' ⟶ b''} {w' : c' ⟶ c''}
    (α : Sq F u w (hComp f' g')) (β : Sq f' u' v' f'') (γ : Sq g' v' w' g'')
    (X : c''.as.toTopos.cat) :
    (vCompSq α (hCompSq β γ)).app.app X = α.app.app (w'.inverseImage.obj X) ≫
      u.inverseImage.map (f'.inverseImage.map (γ.app.app X)) ≫
      u.inverseImage.map (β.app.app (g''.inverseImage.obj X)) :=
  (gtopQuintet_vCompSq_app_app α (hCompSq β γ) X).trans (congrArg (_ ≫ ·)
    ((congrArg u.inverseImage.map (gtopQuintet_hCompSq_app_app β γ X)).trans
      (u.inverseImage.map_comp _ _)))
private lemma gtopQuintet_hCompSq_hCompSq_app_app {a b c d a' b' c' d' : GTopQuintetDouble.{u}}
    {f : Pro a b} {g : Pro b c} {h : Pro c d} {f' : Pro a' b'} {g' : Pro b' c'} {h' : Pro c' d'}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {z : d ⟶ d'}
    (α : Sq f u v f') (β : Sq g v w g') (γ : Sq h w z h') (X : d'.as.toTopos.cat) :
    (hCompSq α (hCompSq β γ)).app.app X = f.inverseImage.map (g.inverseImage.map (γ.app.app X)) ≫
      f.inverseImage.map (β.app.app (h'.inverseImage.obj X)) ≫
      α.app.app (g'.inverseImage.obj (h'.inverseImage.obj X)) :=
  ((gtopQuintet_hCompSq_app_app α (hCompSq β γ) X).trans (congrArg (· ≫ _)
    ((congrArg f.inverseImage.map (gtopQuintet_hCompSq_app_app β γ X)).trans
      (f.inverseImage.map_comp _ _)))).trans (Category.assoc _ _ _)
private lemma gtopQuintet_vCompSq_vCompSq_app_app
    {a b a' b' a'' b'' a''' b''' : GTopQuintetDouble.{u}}
    {f : Pro a b} {f' : Pro a' b'} {f'' : Pro a'' b''} {f''' : Pro a''' b'''}
    {u : a ⟶ a'} {v : b ⟶ b'} {u' : a' ⟶ a''} {v' : b' ⟶ b''} {u'' : a'' ⟶ a'''} {v'' : b'' ⟶ b'''}
    (α : Sq f u v f') (β : Sq f' u' v' f'') (γ : Sq f'' u'' v'' f''') (X : b'''.as.toTopos.cat) :
    (vCompSq α (vCompSq β γ)).app.app X = α.app.app (v'.inverseImage.obj (v''.inverseImage.obj X)) ≫
      u.inverseImage.map (β.app.app (v''.inverseImage.obj X)) ≫
      u.inverseImage.map (u'.inverseImage.map (γ.app.app X)) :=
  (gtopQuintet_vCompSq_app_app α (vCompSq β γ) X).trans (congrArg (_ ≫ ·)
    ((congrArg u.inverseImage.map (gtopQuintet_vCompSq_app_app β γ X)).trans
      (u.inverseImage.map_comp _ _)))
private def gtopQuintet_mkVerIso {a b : GTopQuintetDouble.{u}}
    {u v : VerBicat.mk a ⟶ VerBicat.mk b}
    (e : (v : a.as ⟶ b.as).inverseImage ≅ (u : a.as ⟶ b.as).inverseImage) : u ≅ v where
  hom := ⟨e.hom⟩; inv := ⟨e.inv⟩
  hom_inv_id := GeometricMorphism.hom_ext
    ((gtopQuintet_verComp_app _ _).trans (e.inv_hom_id.trans (gtopQuintet_verId_app u).symm))
  inv_hom_id := GeometricMorphism.hom_ext
    ((gtopQuintet_verComp_app _ _).trans (e.hom_inv_id.trans (gtopQuintet_verId_app v).symm))
private def gtopQuintet_mkHorIso {a b : GTopQuintetDouble.{u}}
    {M N : HorBicat.mk a ⟶ HorBicat.mk b}
    (e : (HorBicat.toPro M).inverseImage ≅ (HorBicat.toPro N).inverseImage) : M ≅ N where
  hom := ⟨e.hom⟩; inv := ⟨e.inv⟩
  hom_inv_id := GeometricMorphism.hom_ext
    ((gtopQuintet_horComp_app _ _).trans (e.hom_inv_id.trans (gtopQuintet_horId_app M).symm))
  inv_hom_id := GeometricMorphism.hom_ext
    ((gtopQuintet_horComp_app _ _).trans (e.inv_hom_id.trans (gtopQuintet_horId_app N).symm))
private lemma iso_inv_eq_of_hom_comp_eq {C : Type*} [Category* C] {X Y : C}
    (e : X ≅ Y) {g : Y ⟶ X} (h : e.hom ≫ g = 𝟙 X) : e.inv = g := by
  rw [← Category.comp_id e.inv, ← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- Vertical identity 2-isomorphism `C_{id A} ≅ 𝟙 Sh(A)` in `VerBicat GTopQuintetDouble`. -/
noncomputable def sheafVerIdIso (A : HorOpDouble SiteLaxDouble.{u}) :
    VerBicat.ofHom (D := GTopQuintetDouble.{u}) (siteComorphismGeometric (𝟙 A)) ≅
      𝟙 (VerBicat.mk (LaxQuintetDouble.of (GTop.of A.as.toSite.toTopos))) :=
  gtopQuintet_mkVerIso (asIso (shifyAdj A.as.toSite).counit).symm
private noncomputable def sheafVerCompInvIso {A C E : SmallSite.{u}}
    (G : SiteComorphism A C) (G' : SiteComorphism C E) :
    cocPull (G.comp G') ≅ cocPull G' ⋙ cocPull G :=
  Functor.isoWhiskerLeft (sheafToPresheaf E.topology (Type u) ⋙ rest G'.functor)
    (sheafPullbackCocontinuousPresheafIso G)
/-- Vertical composition 2-isomorphism `C_{G ≫ G'} ≅ C_G ≫ C_{G'}` in
`VerBicat GTopQuintetDouble`. -/
noncomputable def sheafVerCompIso {A C E : HorOpDouble SiteLaxDouble.{u}}
    (G : A ⟶ C) (G' : C ⟶ E) :
    VerBicat.ofHom (D := GTopQuintetDouble.{u}) (siteComorphismGeometric (G ≫ G')) ≅
      VerBicat.ofHom (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G) ≫
        VerBicat.ofHom (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G') :=
  gtopQuintet_mkVerIso (sheafVerCompInvIso G G').symm
private noncomputable def idDirectIso (A : SmallSite.{u}) :
    shPush (SiteMorphism.id A) ≅ 𝟭 (Sheaf A.topology (Type u)) :=
  NatIso.ofComponents (fun F ↦ ⟨⟨𝟙 F.obj⟩, ⟨𝟙 F.obj⟩,
      (by ext1; exact Category.comp_id _), (by ext1; exact Category.comp_id _)⟩)
    (fun _ ↦ by ext1; exact (Category.comp_id _).trans (Category.id_comp _).symm)
private lemma idDirectIso_inv_app_hom (A : SmallSite.{u}) (F : Sheaf A.topology (Type u)) :
    ((idDirectIso A).inv.app F).hom = 𝟙 F.obj := rfl
/-- Horizontal identity 2-isomorphism `Sh(id A) ≅ 𝟙 Sh(A)` in `HorBicat GTopQuintetDouble`. -/
noncomputable def sheafProIdIso (A : HorOpDouble SiteLaxDouble.{u}) :
    HorBicat.ofPro (D := GTopQuintetDouble.{u}) (siteMorphismGeometric (hId A)) ≅
      𝟙 (HorBicat.mk (LaxQuintetDouble.of (GTop.of A.as.toSite.toTopos))) :=
  gtopQuintet_mkHorIso
    ((conjugateIsoEquiv Adjunction.id (shAdj (SiteMorphism.id A.as.toSite))).symm
      (idDirectIso A.as.toSite).symm)

private noncomputable def compDirectIso {A B C : SmallSite.{u}}
    (f : SiteMorphism A B) (g : SiteMorphism B C) :
    shPush (f.comp g) ≅ shPush g ⋙ shPush f :=
  NatIso.ofComponents (fun _ ↦ ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩,
      (by ext1; exact Category.comp_id _), (by ext1; exact Category.comp_id _)⟩)
    (fun _ ↦ by ext1; exact (Category.comp_id _).trans (Category.id_comp _).symm)
private lemma compDirectIso_inv_app_hom {A B C : SmallSite.{u}}
    (f : SiteMorphism A B) (g : SiteMorphism B C) (F : Sheaf C.topology (Type u)) :
    ((compDirectIso f g).inv.app F).hom = 𝟙 _ := rfl

/-- Horizontal composition 2-isomorphism `Sh(f ⋙ g) ≅ Sh(g) ≫ Sh(f)` in
`HorBicat GTopQuintetDouble`. -/
noncomputable def sheafProCompIso {C B A : HorOpDouble SiteLaxDouble.{u}}
    (g : Pro C B) (f : Pro B A) :
    HorBicat.ofPro (D := GTopQuintetDouble.{u}) (siteMorphismGeometric (hComp g f)) ≅
      HorBicat.ofPro (D := GTopQuintetDouble.{u}) (siteMorphismGeometric g) ≫
        HorBicat.ofPro (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f) :=
  gtopQuintet_mkHorIso
    ((conjugateIsoEquiv ((shAdj f).comp (shAdj g)) (shAdj (f.comp g))).symm
      (compDirectIso f g).symm)

private lemma gtopQuintet_heq_of_app_eq {a b a' b' : GTopQuintetDouble.{u}}
    {M₁ M₂ : Pro a b} {u₁ u₂ : a ⟶ a'} {v₁ v₂ : b ⟶ b'} {M₁' M₂' : Pro a' b'}
    (hM : M₁ = M₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hM' : M₁' = M₂')
    {α₁ : Sq M₁ u₁ v₁ M₁'} {α₂ : Sq M₂ u₂ v₂ M₂'} (happ : HEq α₁.app α₂.app) : HEq α₁ α₂ := by
  subst hM hu hv hM'; exact heq_of_eq (GeometricMorphism.hom_ext (eq_of_heq happ))
private lemma sheafVerComp_id_left {A C : HorOpDouble SiteLaxDouble.{u}} (G : A ⟶ C) :
    HEq ((sheafVerCompIso (𝟙 A) G).hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
      (vCompSq (D := GTopQuintetDouble.{u}) (sheafVerIdIso A).inv
        (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G))) := by
  refine gtopQuintet_heq_of_app_eq rfl
    ((congrArg siteComorphismGeometric (Category.id_comp G)).trans
      (Category.id_comp (siteComorphismGeometric G)).symm) rfl rfl (heq_of_eq ?_)
  have hrhs : (vCompSq (D := GTopQuintetDouble.{u}) (sheafVerIdIso A).inv
      (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G))).app =
      Functor.whiskerLeft (cocPull G) (shifyAdj A.as.toSite).counit := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_vCompSq_app_app _ _ F).trans
      (by rw [gtopQuintet_hIdSq_app]; exact Category.comp_id _)
  rw [hrhs]; refine iso_inv_eq_of_hom_comp_eq (sheafVerCompInvIso (𝟙 A) G) ?_
  apply NatTrans.ext; funext F
  exact (congrArg (· ≫ (shifyAdj A.as.toSite).counit.app ((cocPull G).obj F))
    (sheafPullbackCocontinuousPresheafIso_hom_app (𝟙 A) ((rest G.functor).obj F.obj))).trans
    ((shifyAdj A.as.toSite).left_triangle_components ((rest G.functor).obj F.obj))
private lemma sheafVerComp_id_right {A C : HorOpDouble SiteLaxDouble.{u}} (G : A ⟶ C) :
    HEq ((sheafVerCompIso G (𝟙 C)).hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
      (vCompSq (D := GTopQuintetDouble.{u})
        (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G))
        (sheafVerIdIso C).inv) := by
  refine gtopQuintet_heq_of_app_eq rfl
    ((congrArg siteComorphismGeometric (Category.comp_id G)).trans
      (Category.comp_id (siteComorphismGeometric G)).symm) rfl rfl (heq_of_eq ?_)
  have hrhs : (vCompSq (D := GTopQuintetDouble.{u})
      (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G)) (sheafVerIdIso C).inv).app =
      Functor.whiskerRight (shifyAdj C.as.toSite).counit (cocPull G) := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_vCompSq_app_app _ _ F).trans
      (by rw [gtopQuintet_hIdSq_app]; exact Category.id_comp _)
  rw [hrhs]; refine iso_inv_eq_of_hom_comp_eq (sheafVerCompInvIso G (𝟙 C)) ?_
  apply NatTrans.ext; funext F
  have htri := (shifyAdj C.as.toSite).right_triangle_components F
  change (sheafPullbackCocontinuousPresheafIso G).hom.app F.obj ≫
      (cocPull G).map ((shifyAdj C.as.toSite).counit.app F) = 𝟙 _
  rw [sheafPullbackCocontinuousPresheafIso_hom_app G F.obj]
  dsimp [cocPull]; simp only [Functor.sheafPullbackCocontinuous_def]; dsimp
  rw [← Functor.map_comp, ← Functor.whiskerLeft_comp]; dsimp at htri
  rw [htri, Functor.whiskerLeft_id', CategoryTheory.Functor.map_id]
private lemma sheafVerComp_assoc {A C E X : HorOpDouble SiteLaxDouble.{u}}
    (G : A ⟶ C) (G' : C ⟶ E) (G'' : E ⟶ X) :
    HEq (hCompSq (D := GTopQuintetDouble.{u})
        ((sheafVerCompIso (G ≫ G') G'').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
        (vCompSq (D := GTopQuintetDouble.{u})
          ((sheafVerCompIso G G').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
          (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G''))))
      (hCompSq (D := GTopQuintetDouble.{u})
        ((sheafVerCompIso G (G' ≫ G'')).hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
        (vCompSq (D := GTopQuintetDouble.{u})
          (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G))
          ((sheafVerCompIso G' G'').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _))) := by
  refine gtopQuintet_heq_of_app_eq rfl (congrArg siteComorphismGeometric (Category.assoc G G' G''))
    (GTop.geometricMorphism_comp_assoc _ _ _) rfl (heq_of_eq ?_)
  let i₁ := sheafVerCompInvIso (G ≫ G') G''
  let i₂ := Functor.isoWhiskerLeft (cocPull G'') (sheafVerCompInvIso G G')
  let j₁ := sheafVerCompInvIso G (G' ≫ G'')
  let j₂ := Functor.isoWhiskerRight (sheafVerCompInvIso G' G'') (cocPull G)
  have hL : (hCompSq (D := GTopQuintetDouble.{u})
      ((sheafVerCompIso (G ≫ G') G'').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
      (vCompSq (D := GTopQuintetDouble.{u})
        ((sheafVerCompIso G G').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
        (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G'')))).app =
          (i₁ ≪≫ i₂).inv := by
    apply NatTrans.ext; funext F
    refine (gtopQuintet_hCompSq_vCompSq_app_app _ _ _ F).trans ?_; rw [gtopQuintet_hIdSq_app]
    exact congrArg (_ ≫ ·)
      ((congrArg (· ≫ _)
        ((cocPull (G ≫ G')).map_id ((cocPull G'').obj F))).trans (Category.id_comp _))
  have hR : (hCompSq (D := GTopQuintetDouble.{u})
      ((sheafVerCompIso G (G' ≫ G'')).hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
      (vCompSq (D := GTopQuintetDouble.{u})
        (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G))
        ((sheafVerCompIso G' G'').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _))).app =
      (j₁ ≪≫ j₂).inv := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_hCompSq_vCompSq_app_app _ _ _ F).trans
      (by rw [gtopQuintet_hIdSq_app]; exact Category.id_comp _)
  rw [hL, hR]; apply congrArg Iso.inv; apply Iso.ext; apply NatTrans.ext; funext F
  change (sheafPullbackCocontinuousPresheafIso (G ≫ G')).hom.app ((rest G''.functor).obj F.obj) ≫
      (sheafPullbackCocontinuousPresheafIso G).hom.app
        ((rest G'.functor).obj ((cocPull G'').obj F).obj) =
    (sheafPullbackCocontinuousPresheafIso G).hom.app ((rest (G' ≫ G'').functor).obj F.obj) ≫
      (cocPull G).map ((sheafPullbackCocontinuousPresheafIso G').hom.app
        ((rest G''.functor).obj F.obj))
  rw [sheafPullbackCocontinuousPresheafIso_hom_app (G ≫ G'),
    sheafPullbackCocontinuousPresheafIso_hom_app G,
    sheafPullbackCocontinuousPresheafIso_hom_app G,
    sheafPullbackCocontinuousPresheafIso_hom_app G']
  refine ((presheafToSheaf A.as.toSite.topology (Type u)).map_comp _ _).symm.trans ?_
  refine (congrArg (presheafToSheaf A.as.toSite.topology (Type u)).map ?_).trans
    ((presheafToSheaf A.as.toSite.topology (Type u)).map_comp _ _)
  apply NatTrans.ext; funext ⟨a⟩
  exact congr_app ((shifyAdj C.as.toSite).unit.naturality
    ((rest G'.functor).map ((shifyAdj E.as.toSite).unit.app ((rest G''.functor).obj F.obj))))
    (op (G.functor.obj a))
private lemma shAdj_comp_id {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    shAdj (f.comp (SiteMorphism.id B)) = (shAdj f).comp Adjunction.id := by
  cases f; exact (adjunction_comp_id (shAdj _)).symm
private lemma shAdj_id_comp {A B : SmallSite.{u}} (f : SiteMorphism A B) :
    shAdj ((SiteMorphism.id A).comp f) = Adjunction.id.comp (shAdj f) := by
  cases f; exact (adjunction_id_comp (shAdj _)).symm
private lemma sheafProComp_id_left {B A : HorOpDouble SiteLaxDouble.{u}} (f : Pro B A) :
    HEq (sheafProCompIso (hId B) f).hom (hCompSq (D := GTopQuintetDouble.{u})
      (sheafProIdIso B).inv (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f))) := by
  refine gtopQuintet_heq_of_app_eq ((congrArg siteMorphismGeometric (hId_hComp f)).trans
    (GTop.geometricMorphism_id_comp _).symm) rfl rfl rfl (heq_of_eq ?_)
  let adj₁ := (shAdj f).comp (shAdj (SiteMorphism.id B.as.toSite))
  let adj₂ := shAdj (f.comp (SiteMorphism.id B.as.toSite))
  have hrhs : (hCompSq (D := GTopQuintetDouble.{u}) (sheafProIdIso B).inv
      (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f))).app =
      Functor.whiskerLeft (shPull f)
        ((conjugateEquiv (shAdj (SiteMorphism.id B.as.toSite)) Adjunction.id).symm
          (idDirectIso B.as.toSite).hom) := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_hCompSq_app_app _ _ F).trans
      (by rw [gtopQuintet_vIdSq_app]; exact Category.id_comp _)
  rw [hrhs]; apply (conjugateEquiv adj₁ adj₂).injective
  have hw := conjugateEquiv_whiskerLeft (shAdj (SiteMorphism.id B.as.toSite)) Adjunction.id
    (shAdj f) ((conjugateEquiv (shAdj (SiteMorphism.id B.as.toSite)) Adjunction.id).symm
      (idDirectIso B.as.toSite).hom)
  rw [Equiv.apply_symm_apply] at hw
  have hR : conjugateEquiv adj₁ adj₂ (Functor.whiskerLeft (shPull f)
      ((conjugateEquiv (shAdj (SiteMorphism.id B.as.toSite)) Adjunction.id).symm
        (idDirectIso B.as.toSite).hom)) =
      Functor.whiskerRight (idDirectIso B.as.toSite).hom (shPush f) := by
    rw [show adj₂ = (shAdj f).comp Adjunction.id from shAdj_comp_id f]; exact hw
  refine ((conjugateEquiv adj₁ adj₂).apply_symm_apply _).trans (Eq.trans ?_ hR.symm)
  apply NatTrans.ext; funext F; ext1; rfl
private lemma sheafProComp_id_right {B A : HorOpDouble SiteLaxDouble.{u}} (f : Pro B A) :
    HEq (sheafProCompIso f (hId A)).hom (hCompSq (D := GTopQuintetDouble.{u})
      (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f)) (sheafProIdIso A).inv) := by
  refine gtopQuintet_heq_of_app_eq ((congrArg siteMorphismGeometric (hComp_hId f)).trans
    (GTop.geometricMorphism_comp_id _).symm) rfl rfl rfl (heq_of_eq ?_)
  let adj₁ := (shAdj (SiteMorphism.id A.as.toSite)).comp (shAdj f)
  let adj₂ := shAdj ((SiteMorphism.id A.as.toSite).comp f)
  have hrhs : (hCompSq (D := GTopQuintetDouble.{u})
      (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f)) (sheafProIdIso A).inv).app =
      Functor.whiskerRight
        ((conjugateEquiv (shAdj (SiteMorphism.id A.as.toSite)) Adjunction.id).symm
          (idDirectIso A.as.toSite).hom) (shPull f) := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_hCompSq_app_app _ _ F).trans
      (by rw [gtopQuintet_vIdSq_app]; exact Category.comp_id _)
  rw [hrhs]; apply (conjugateEquiv adj₁ adj₂).injective
  have hw := conjugateEquiv_whiskerRight (shAdj (SiteMorphism.id A.as.toSite)) Adjunction.id
    (shAdj f) ((conjugateEquiv (shAdj (SiteMorphism.id A.as.toSite)) Adjunction.id).symm
      (idDirectIso A.as.toSite).hom)
  rw [Equiv.apply_symm_apply] at hw
  have hR : conjugateEquiv adj₁ adj₂ (Functor.whiskerRight
      ((conjugateEquiv (shAdj (SiteMorphism.id A.as.toSite)) Adjunction.id).symm
        (idDirectIso A.as.toSite).hom) (shPull f)) =
      Functor.whiskerLeft (shPush f) (idDirectIso A.as.toSite).hom := by
    rw [show adj₂ = Adjunction.id.comp (shAdj f) from shAdj_id_comp f]; exact hw
  refine ((conjugateEquiv adj₁ adj₂).apply_symm_apply _).trans (Eq.trans ?_ hR.symm)
  apply NatTrans.ext; funext F; ext1; rfl
private lemma sheafProComp_assoc {D C B A : HorOpDouble SiteLaxDouble.{u}}
    (h : Pro D C) (g : Pro C B) (f : Pro B A) :
    HEq (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso (hComp h g) f).hom
        (hCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso h g).hom
          (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f))))
      (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso h (hComp g f)).hom
        (hCompSq (D := GTopQuintetDouble.{u})
          (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric h))
          (sheafProCompIso g f).hom)) := by
  refine gtopQuintet_heq_of_app_eq (congrArg siteMorphismGeometric (hComp_assoc h g f)) rfl rfl
    (GTop.geometricMorphism_comp_assoc _ _ _) (heq_of_eq ?_)
  let af := shAdj f; let ag := shAdj g; let ah := shAdj h
  let afg := shAdj (f.comp g); let agh := shAdj (g.comp h); let afgh := shAdj ((f.comp g).comp h)
  have hLsq : (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso (hComp h g) f).hom
      (hCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso h g).hom
        (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f)))).app =
      (conjugateEquiv (af.comp agh) afgh).symm (compDirectIso f (g.comp h)).inv ≫
        Functor.whiskerLeft (shPull f)
          ((conjugateEquiv (ag.comp ah) agh).symm (compDirectIso g h).inv) := by
    apply NatTrans.ext; funext F
    refine (gtopQuintet_vCompSq_hCompSq_app_app _ _ _ F).trans ?_; rw [gtopQuintet_vIdSq_app]
    exact congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) ((shPull (SiteMorphism.comp g h)).map_id ((shPull f).obj F))).trans
        (Category.id_comp _))
  have hRsq : (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso h (hComp g f)).hom
      (hCompSq (D := GTopQuintetDouble.{u})
        (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric h))
        (sheafProCompIso g f).hom)).app =
      (conjugateEquiv (afg.comp ah) afgh).symm (compDirectIso (f.comp g) h).inv ≫
        Functor.whiskerRight
          ((conjugateEquiv (af.comp ag) afg).symm (compDirectIso f g).inv) (shPull h) := by
    apply NatTrans.ext; funext F
    exact (gtopQuintet_vCompSq_hCompSq_app_app _ _ _ F).trans
      (by rw [gtopQuintet_vIdSq_app]; exact congrArg (_ ≫ ·) (Category.comp_id _))
  rw [hLsq, hRsq]; apply (conjugateEquiv ((af.comp ag).comp ah) afgh).injective
  have h1 : conjugateEquiv ((af.comp ag).comp ah) afgh
      ((conjugateEquiv (af.comp agh) afgh).symm (compDirectIso f (g.comp h)).inv ≫
        Functor.whiskerLeft (shPull f)
          ((conjugateEquiv (ag.comp ah) agh).symm (compDirectIso g h).inv)) =
      Functor.whiskerRight (compDirectIso g h).inv (shPush f) ≫
        (compDirectIso f (g.comp h)).inv :=
    (conjugateEquiv_comp ((af.comp ag).comp ah) (af.comp agh) afgh _ _).symm.trans
      (congrArg₂ (· ≫ ·)
        (by rw [adjunction_comp_assoc af ag ah, conjugateEquiv_whiskerLeft (ag.comp ah) agh af,
              Equiv.apply_symm_apply])
        ((conjugateEquiv (af.comp agh) afgh).apply_symm_apply _))
  have h2 : conjugateEquiv ((af.comp ag).comp ah) afgh
      ((conjugateEquiv (afg.comp ah) afgh).symm (compDirectIso (f.comp g) h).inv ≫
        Functor.whiskerRight
          ((conjugateEquiv (af.comp ag) afg).symm (compDirectIso f g).inv) (shPull h)) =
      Functor.whiskerLeft (shPush h) (compDirectIso f g).inv ≫
        (compDirectIso (f.comp g) h).inv :=
    (conjugateEquiv_comp ((af.comp ag).comp ah) (afg.comp ah) afgh _ _).symm.trans
      (congrArg₂ (· ≫ ·)
        (by rw [conjugateEquiv_whiskerRight (af.comp ag) afg ah, Equiv.apply_symm_apply])
        ((conjugateEquiv (afg.comp ah) afgh).apply_symm_apply _))
  rw [h1, h2]; apply NatTrans.ext; funext F; ext1; apply NatTrans.ext; funext ⟨a⟩; rfl

private lemma mateEquiv_comp_whiskerLeft {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
    {G : C₁ ⥤ C₂} {H₁ H₂ : D₁ ⥤ D₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : TwoSquare G L₁ L₂ H₁) (β : H₁ ⟶ H₂) :
    mateEquiv (G := G) (H := H₂) adj₁ adj₂ (α ≫ Functor.whiskerLeft L₁ β) =
      mateEquiv adj₁ adj₂ α ≫ Functor.whiskerRight β R₂ := by
  apply NatTrans.ext; funext F
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
    Category.id_comp, Category.comp_id]
  rw [Functor.map_comp, Category.assoc,
    show R₂.map (β.app (L₁.obj (R₁.obj F))) ≫ R₂.map (H₂.map (adj₁.counit.app F)) =
        R₂.map (H₁.map (adj₁.counit.app F)) ≫ R₂.map (β.app F) by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg R₂.map (β.naturality (adj₁.counit.app F)).symm]
  simp only [Category.assoc]
private lemma mateEquiv_whiskerRight_comp {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁} {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
    {G₁ G₂ : C₁ ⥤ C₂} {H : D₁ ⥤ D₂} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (γ : G₁ ⟶ G₂) (α : TwoSquare G₂ L₁ L₂ H) :
    mateEquiv (G := G₁) (H := H) adj₁ adj₂ (Functor.whiskerRight γ L₂ ≫ α) =
      Functor.whiskerLeft R₁ γ ≫ mateEquiv adj₁ adj₂ α := by
  apply NatTrans.ext; funext F
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
    Category.id_comp, Category.comp_id]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, adj₂.unit_naturality]
  simp only [Category.assoc]
private lemma mateEquiv_whiskerRight_id {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} {G : C ⥤ C} (adj : L ⊣ R) (γ : G ⟶ 𝟭 C) :
    mateEquiv (G := G) (H := 𝟭 D) adj adj (Functor.whiskerRight γ L) = Functor.whiskerLeft R γ := by
  apply NatTrans.ext; funext F
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
    Category.id_comp, Category.comp_id]
  rw [adj.unit_naturality_assoc, adj.right_triangle_components, Category.comp_id]
private lemma mateEquiv_whisker_conjugateIso {C A : Type*} [Category* C] [Category* A]
    {LC RC : C ⥤ C} {LA RA : A ⥤ A} (aC : LC ⊣ RC) (aA : LA ⊣ RA) (G : C ⥤ A)
    (iC : RC ≅ 𝟭 C) (iA : RA ≅ 𝟭 A) :
    let eC := (conjugateIsoEquiv Adjunction.id aC).symm iC.symm
    let eA := (conjugateIsoEquiv Adjunction.id aA).symm iA.symm
    mateEquiv (G := G) (H := G) aC aA
        (Functor.whiskerLeft G eA.hom ≫ Functor.whiskerRight eC.inv G) =
      Functor.whiskerRight iC.hom G ≫ Functor.whiskerLeft G iA.inv := by
  intro eC eA; apply NatTrans.ext; funext F
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Functor.id_obj,
    Category.id_comp, Category.comp_id]
  have hA' : iA.inv.app (G.obj (RC.obj F)) =
      aA.unit.app (G.obj (RC.obj F)) ≫ RA.map (eA.hom.app (G.obj (RC.obj F))) := by
    have hA := unit_conjugateEquiv_symm Adjunction.id aA iA.inv (G.obj (RC.obj F))
    change 𝟙 _ ≫ iA.inv.app (G.obj (RC.obj F)) = _ at hA; rwa [Category.id_comp] at hA
  have hC' : iC.hom.app F = eC.inv.app (RC.obj F) ≫ aC.counit.app F := by
    have hC := conjugateEquiv_counit_symm aC Adjunction.id iC.hom F
    change iC.hom.app F ≫ 𝟙 _ = _ at hC; rwa [Category.comp_id] at hC
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hA', Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← hC']
  exact (iA.inv.naturality (G.map (iC.hom.app F))).symm
private lemma sheafMapSq_vIdSq {B A : HorOpDouble SiteLaxDouble.{u}} (f : Pro B A) :
    HEq (hCompSq (D := GTopQuintetDouble.{u}) (sheafVerIdIso B).inv
        (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (vIdSq f)) (sheafVerIdIso A).hom))
      (vIdSq (D := GTopQuintetDouble.{u}) (siteMorphismGeometric f)) := by
  refine gtopQuintet_heq_of_app_eq
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)) rfl rfl
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)) (heq_of_eq ?_)
  let εA : cocPull (𝟙 A) ⟶ 𝟭 _ := (shifyAdj A.as.toSite).counit
  let εB : cocPull (𝟙 B) ⟶ 𝟭 _ := (shifyAdj B.as.toSite).counit
  let _ : IsIso εA := inferInstanceAs (IsIso (shifyAdj A.as.toSite).counit)
  have hLsq : (hCompSq (D := GTopQuintetDouble.{u}) (sheafVerIdIso B).inv
      (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (vIdSq f)) (sheafVerIdIso A).hom)).app =
      Functor.whiskerRight (asIso εA).inv (shPull f) ≫
        sheafCrossAdjointFlat (vIdSq f) ≫ Functor.whiskerLeft (shPull f) εB := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_hCompSq_hCompSq_app_app _ _ _ F).trans rfl
  rw [hLsq, gtopQuintet_vIdSq_app]
  have hgoal : Functor.whiskerRight εA (shPull f) ≫
      (Functor.whiskerRight (asIso εA).inv (shPull f) ≫
        sheafCrossAdjointFlat (vIdSq f) ≫ Functor.whiskerLeft (shPull f) εB) =
      Functor.whiskerRight εA (shPull f) := by
    rw [← Category.assoc, ← Functor.whiskerRight_comp,
      show εA ≫ (asIso εA).inv = 𝟙 _ from (asIso εA).hom_inv_id,
      Functor.whiskerRight_id', Category.id_comp]
    apply (mateEquiv (G := cocPull (𝟙 A)) (H := 𝟭 _) (shAdj f) (shAdj f)).injective
    rw [mateEquiv_comp_whiskerLeft (shAdj f) (shAdj f) (sheafCrossAdjointFlat (vIdSq f)) εB,
      mateEquiv_sheafCrossAdjointFlat, mateEquiv_whiskerRight_id (shAdj f) εA]
    apply NatTrans.ext; funext F; apply sheaf_hom_ext_of_unit
    change (shifyAdj A.as.toSite).unit.app _ ≫
        ((directCrossCell (vIdSq f)).app F ≫ (shPush f).map (εB.app F)).hom =
      (shifyAdj A.as.toSite).unit.app _ ≫ (εA.app ((shPush f).obj F)).hom
    rw [show (shifyAdj A.as.toSite).unit.app _ ≫
        ((directCrossCell (vIdSq f)).app F ≫ (shPush f).map (εB.app F)).hom =
        directCrossCellAux (vIdSq f) F ≫ (rest f.functor).map (εB.app F).hom from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (directCrossCell_unit_app (vIdSq f) F))]
    apply NatTrans.ext; funext ⟨a⟩
    have hA := congr_app ((shifyAdj A.as.toSite).right_triangle_components ((shPush f).obj F))
      (op a)
    have hB := congr_app ((shifyAdj B.as.toSite).right_triangle_components F) (op (f.functor.obj a))
    change F.obj.map (𝟙 (f.functor.obj a)).op ≫
        ((shifyAdj B.as.toSite).unit.app F.obj).app (op (f.functor.obj a)) ≫
        (εB.app F).hom.app (op (f.functor.obj a)) =
      ((shifyAdj A.as.toSite).unit.app ((shPush f).obj F).obj).app (op a) ≫
        (εA.app ((shPush f).obj F)).hom.app (op a)
    simp only [NatTrans.comp_app] at hA hB
    rw [op_id, F.obj.map_id, Category.id_comp]; exact hB.trans hA.symm
  apply NatTrans.ext; funext F
  have hF := congr_app (congrArg (Functor.whiskerRight (asIso εA).inv (shPull f) ≫ ·) hgoal) F
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hF ⊢
  rw [← Category.assoc, ← Functor.map_comp] at hF
  have hε2 : ((asIso εA).inv ≫ εA).app F = 𝟙 F := congr_app (asIso εA).inv_hom_id F
  rw [NatTrans.comp_app] at hε2; rw [hε2] at hF
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) ((shPull f).map_id F).symm).trans (hF.trans ((shPull f).map_id F)))
private lemma sheafMapSq_vCompSq {B A D C Y X : HorOpDouble SiteLaxDouble.{u}}
    {f : Pro B A} {h : Pro D C} {k : Pro Y X} {K : B ⟶ D} {G : A ⟶ C} {K' : D ⟶ Y} {G' : C ⟶ X}
    (α : Sq f K G h) (β : Sq h K' G' k) :
    HEq (vCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq α) (sheafMapSq β))
      (hCompSq (D := GTopQuintetDouble.{u})
        ((sheafVerCompIso K K').inv : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
        (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (vCompSq α β))
          ((sheafVerCompIso G G').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _))) := by
  refine gtopQuintet_heq_of_app_eq
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)).symm rfl rfl
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)).symm
    (heq_of_eq ?_)
  have hLsq : (vCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq α) (sheafMapSq β)).app =
      TwoSquare.hComp (sheafCrossAdjointFlat β) (sheafCrossAdjointFlat α) := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_vCompSq_app_app _ _ F).trans rfl
  have hRsq : (hCompSq (D := GTopQuintetDouble.{u})
      ((sheafVerCompIso K K').inv : Sq (D := GTopQuintetDouble.{u}) _ _ _ _)
      (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (vCompSq α β))
        ((sheafVerCompIso G G').hom : Sq (D := GTopQuintetDouble.{u}) _ _ _ _))).app =
      Functor.whiskerRight (sheafVerCompInvIso G G').inv (shPull f) ≫
        sheafCrossAdjointFlat (vCompSq α β) ≫
        Functor.whiskerLeft (shPull k) (sheafVerCompInvIso K K').hom := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_hCompSq_hCompSq_app_app _ _ _ F).trans rfl
  rw [hLsq, hRsq]
  have hmain : Functor.whiskerRight (sheafVerCompInvIso G G').hom (shPull f) ≫
      TwoSquare.hComp (sheafCrossAdjointFlat β) (sheafCrossAdjointFlat α) =
      sheafCrossAdjointFlat (vCompSq α β) ≫
        Functor.whiskerLeft (shPull k) (sheafVerCompInvIso K K').hom := by
    apply (mateEquiv (G := cocPull (G ≫ G')) (H := cocPull K' ⋙ cocPull K)
      (shAdj k) (shAdj f)).injective
    rw [mateEquiv_whiskerRight_comp (shAdj k) (shAdj f) (sheafVerCompInvIso G G').hom
        (TwoSquare.hComp (sheafCrossAdjointFlat β) (sheafCrossAdjointFlat α)),
      mateEquiv_vcomp (shAdj k) (shAdj h) (shAdj f)
        (sheafCrossAdjointFlat β) (sheafCrossAdjointFlat α),
      mateEquiv_comp_whiskerLeft (shAdj k) (shAdj f) (sheafCrossAdjointFlat (vCompSq α β))
        (sheafVerCompInvIso K K').hom,
      mateEquiv_sheafCrossAdjointFlat, mateEquiv_sheafCrossAdjointFlat,
      mateEquiv_sheafCrossAdjointFlat]
    apply NatTrans.ext; funext F; apply sheaf_hom_ext_of_unit
    let Q := (rest G'.functor).obj ((rest k.functor).obj F.obj)
    have hKK' := sheafPullbackCocontinuousPresheafIso_hom_app K ((rest K'.functor).obj F.obj)
    change (shifyAdj A.as.toSite).unit.app _ ≫
        ((sheafPullbackCocontinuousPresheafIso G).hom.app Q ≫
          (cocPull G).map ((directCrossCell β).app F) ≫
          (directCrossCell α).app ((cocPull K').obj F)).hom =
      (shifyAdj A.as.toSite).unit.app _ ≫
        ((directCrossCell (vCompSq α β)).app F ≫
          (shPush f).map ((sheafVerCompInvIso K K').hom.app F)).hom
    rw [show (shifyAdj A.as.toSite).unit.app _ ≫
        ((directCrossCell (vCompSq α β)).app F ≫
          (shPush f).map ((sheafVerCompInvIso K K').hom.app F)).hom =
        directCrossCellAux (vCompSq α β) F ≫
          (rest f.functor).map (((sheafVerCompInvIso K K').hom.app F).hom) from
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (directCrossCell_unit_app (vCompSq α β) F)),
      sheafPullbackCocontinuousPresheafIso_hom_app G Q]
    have hηA₁ := ((shifyAdj A.as.toSite).unit.naturality
      ((rest G.functor).map ((shifyAdj C.as.toSite).unit.app Q))).symm
    have hηA₂ := ((shifyAdj A.as.toSite).unit.naturality
      ((rest G.functor).map (((directCrossCell β).app F).hom))).symm
    have hstep1 : (shifyAdj A.as.toSite).unit.app _ ≫
        (((presheafToSheaf A.as.toSite.topology (Type u)).map
          ((rest G.functor).map ((shifyAdj C.as.toSite).unit.app Q))).hom ≫
        ((cocPull G).map ((directCrossCell β).app F)).hom ≫
        ((directCrossCell α).app ((cocPull K').obj F)).hom) =
      (rest G.functor).map (directCrossCellAux β F) ≫
        directCrossCellAux α ((cocPull K').obj F) := by
      apply NatTrans.ext; funext ⟨a⟩; ext x
      refine (congrArg (fun z ↦ ((directCrossCell α).app ((cocPull K').obj F)).hom.app (op a)
          (((cocPull G).map ((directCrossCell β).app F)).hom.app (op a) z))
        (congrArg (fun m ↦ m.app (op a) x) hηA₁)).trans ?_
      refine (congrArg (((directCrossCell α).app ((cocPull K').obj F)).hom.app (op a))
        (congrArg (fun m ↦ m.app (op a)
          (((rest G.functor).map ((shifyAdj C.as.toSite).unit.app Q)).app (op a) x)) hηA₂)).trans ?_
      refine (congrArg (fun m ↦ m.app (op a)
        (((rest G.functor).map (((directCrossCell β).app F).hom)).app (op a)
          (((rest G.functor).map ((shifyAdj C.as.toSite).unit.app Q)).app (op a) x)))
        (directCrossCell_unit_app α ((cocPull K').obj F))).trans ?_
      exact congrArg ((directCrossCellAux α ((cocPull K').obj F)).app (op a))
        (congrArg (fun m ↦ m.app (op (G.functor.obj a)) x) (directCrossCell_unit_app β F))
    refine hstep1.trans ?_; apply NatTrans.ext; funext ⟨a⟩; ext x
    let uB := (shifyAdj B.as.toSite).unit
    have hnat_ηD :=
      ((shifyAdj D.as.toSite).unit.app (K'.functor.op ⋙ F.obj)).naturality (α.app a).op
    have hηB := uB.naturality
      ((rest K.functor).map ((shifyAdj D.as.toSite).unit.app (K'.functor.op ⋙ F.obj)))
    refine (congrArg ((uB.app (K.functor.op ⋙ ((cocPull K').obj F).obj)).app (op (f.functor.obj a)))
      (congrArg (fun m ↦ m (F.obj.map (β.app (G.functor.obj a)).op x)) hnat_ηD.symm)).trans ?_
    refine (congrArg (fun m ↦ m.app (op (f.functor.obj a))
      (F.obj.map (K'.functor.map (α.app a)).op (F.obj.map (β.app (G.functor.obj a)).op x)))
      hηB).trans ?_
    refine (congrArg (fun m ↦ m.hom.app (op (f.functor.obj a))
      ((uB.app ((K ≫ K').functor.op ⋙ F.obj)).app (op (f.functor.obj a))
        (F.obj.map (K'.functor.map (α.app a)).op
          (F.obj.map (β.app (G.functor.obj a)).op x)))) hKK'.symm).trans ?_
    exact congrArg (fun z ↦
      ((sheafPullbackCocontinuousPresheafIso K).hom.app (K'.functor.op ⋙ F.obj)).hom.app
        (op (f.functor.obj a)) ((uB.app ((K ≫ K').functor.op ⋙ F.obj)).app
          (op (f.functor.obj a)) z))
      (congrArg (fun m ↦ m x) (F.obj.map_comp (β.app (G.functor.obj a)).op
        (K'.functor.map (α.app a)).op).symm)
  apply NatTrans.ext; funext F
  have hF := congr_app
    (congrArg (Functor.whiskerRight (sheafVerCompInvIso G G').inv (shPull f) ≫ ·) hmain) F
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hF ⊢
  rw [← Category.assoc, ← Functor.map_comp] at hF
  have hinv2 : ((sheafVerCompInvIso G G').inv ≫ (sheafVerCompInvIso G G').hom).app F = 𝟙 _ :=
    congr_app (sheafVerCompInvIso G G').inv_hom_id F
  rw [NatTrans.comp_app] at hinv2; simpa [hinv2] using hF
private lemma sheafMapSq_hIdSq {A C : HorOpDouble SiteLaxDouble.{u}} (G : A ⟶ C) :
    HEq (vCompSq (D := GTopQuintetDouble.{u}) (sheafProIdIso A).inv
        (vCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (hIdSq G)) (sheafProIdIso C).hom))
      (hIdSq (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G)) := by
  refine gtopQuintet_heq_of_app_eq rfl
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _))
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)) rfl (heq_of_eq ?_)
  let aA := shAdj (SiteMorphism.id A.as.toSite); let aC := shAdj (SiteMorphism.id C.as.toSite)
  let eA := (conjugateIsoEquiv Adjunction.id aA).symm (idDirectIso A.as.toSite).symm
  let eC := (conjugateIsoEquiv Adjunction.id aC).symm (idDirectIso C.as.toSite).symm
  have hLsq : (vCompSq (D := GTopQuintetDouble.{u}) (sheafProIdIso A).inv
      (vCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (hIdSq G)) (sheafProIdIso C).hom)).app =
      Functor.whiskerLeft (cocPull G) eA.inv ≫
        sheafCrossAdjointFlat (hIdSq G) ≫ Functor.whiskerRight eC.hom (cocPull G) := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_vCompSq_vCompSq_app_app _ _ _ F).trans rfl
  rw [hLsq, gtopQuintet_hIdSq_app]
  suffices h : sheafCrossAdjointFlat (hIdSq G) =
      Functor.whiskerLeft (cocPull G) eA.hom ≫ Functor.whiskerRight eC.inv (cocPull G) by
    apply NatTrans.ext; funext F; have hF := congr_app h F
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hF ⊢
    rw [hF, ← Category.assoc, ← Category.assoc]
    have hA : (eA.inv ≫ eA.hom).app ((cocPull G).obj F) = 𝟙 _ := congr_app eA.inv_hom_id _
    have hC : (eC.inv ≫ eC.hom).app F = 𝟙 _ := congr_app eC.inv_hom_id F
    rw [NatTrans.comp_app] at hA hC; rw [hA]
    change (𝟙 ((cocPull G).obj F) ≫ (cocPull G).map (eC.inv.app F)) ≫
      (cocPull G).map (eC.hom.app F) = 𝟙 ((cocPull G).obj F)
    rw [Category.id_comp, ← Functor.map_comp, hC]; exact (cocPull G).map_id F
  apply (mateEquiv aC aA).injective
  rw [mateEquiv_sheafCrossAdjointFlat, mateEquiv_whisker_conjugateIso aC aA (cocPull G)
      (idDirectIso C.as.toSite) (idDirectIso A.as.toSite)]
  apply NatTrans.ext; funext F; apply sheaf_hom_ext_of_unit; rw [directCrossCell_unit_app]
  have hGid : ((cocPull G).map ((idDirectIso C.as.toSite).hom.app F)).hom = 𝟙 _ := by
    change ((presheafToSheaf A.as.toSite.topology (Type u)).map
      (𝟙 ((rest G.functor).obj F.obj))).hom = 𝟙 _
    rw [(presheafToSheaf A.as.toSite.topology (Type u)).map_id]; rfl
  apply NatTrans.ext; funext ⟨a⟩
  change F.obj.map (𝟙 (G.functor.obj a)).op ≫
      ((shifyAdj A.as.toSite).unit.app ((rest G.functor).obj F.obj)).app (op a) =
    ((shifyAdj A.as.toSite).unit.app ((rest G.functor).obj F.obj)).app (op a) ≫
      (((cocPull G).map ((idDirectIso C.as.toSite).hom.app F)).hom.app (op a) ≫
        ((idDirectIso A.as.toSite).inv.app ((cocPull G).obj F)).hom.app (op a))
  rw [hGid, idDirectIso_inv_app_hom, op_id, F.obj.map_id]; ext x; rfl
private lemma sheafMapSq_hCompSq {C B A Z Y X : HorOpDouble SiteLaxDouble.{u}}
    {g : Pro C B} {f : Pro B A} {g' : Pro Z Y} {f' : Pro Y X}
    {L : C ⟶ Z} {K : B ⟶ Y} {G : A ⟶ X} (γ : Sq g L K g') (α : Sq f K G f') :
    HEq (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq γ) (sheafMapSq α))
      (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso g f).inv
        (vCompSq (D := GTopQuintetDouble.{u})
          (sheafMapSq (hCompSq γ α)) (sheafProCompIso g' f').hom)) := by
  refine gtopQuintet_heq_of_app_eq rfl
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)).symm
    ((GTop.geometricMorphism_id_comp _).trans (GTop.geometricMorphism_comp_id _)).symm rfl
    (heq_of_eq ?_)
  let af := shAdj f; let ag := shAdj g; let af' := shAdj f'; let ag' := shAdj g'
  let afg := shAdj (f.comp g); let afg' := shAdj (f'.comp g')
  let eTop := (conjugateIsoEquiv (af.comp ag) afg).symm (compDirectIso f g).symm
  let eBot := (conjugateIsoEquiv (af'.comp ag') afg').symm (compDirectIso f' g').symm
  let mid : (cocPull G ⋙ shPull f ⋙ shPull g) ⟶ ((shPull f' ⋙ shPull g') ⋙ cocPull L) :=
    TwoSquare.vComp (sheafCrossAdjointFlat α) (sheafCrossAdjointFlat γ)
  have hLsq : (hCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq γ) (sheafMapSq α)).app = mid := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_hCompSq_app_app _ _ F).trans rfl
  have hRsq : (vCompSq (D := GTopQuintetDouble.{u}) (sheafProCompIso g f).inv
      (vCompSq (D := GTopQuintetDouble.{u}) (sheafMapSq (hCompSq γ α))
        (sheafProCompIso g' f').hom)).app =
      Functor.whiskerLeft (cocPull G) eTop.inv ≫
        sheafCrossAdjointFlat (hCompSq (D := HorOpDouble SiteLaxDouble.{u}) γ α) ≫
        Functor.whiskerRight eBot.hom (cocPull L) := by
    apply NatTrans.ext; funext F; exact (gtopQuintet_vCompSq_vCompSq_app_app _ _ _ F).trans rfl
  rw [hLsq, hRsq]
  suffices h : TwoSquare.whiskerLeft (TwoSquare.whiskerRight mid eTop.hom) eBot.inv =
      sheafCrossAdjointFlat (hCompSq (D := HorOpDouble SiteLaxDouble.{u}) γ α) by
    apply NatTrans.ext; funext F; have hF := congr_app h F
    simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app] at hF ⊢
    rw [← hF, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    have hT : (eTop.inv ≫ eTop.hom).app ((cocPull G).obj F) = 𝟙 _ := congr_app eTop.inv_hom_id _
    have hB : (eBot.inv ≫ eBot.hom).app F = 𝟙 _ := congr_app eBot.inv_hom_id F
    rw [NatTrans.comp_app] at hT hB; rw [hT]
    change mid.app F =
      ((𝟙 _ ≫ mid.app F) ≫ (cocPull L).map (eBot.inv.app F)) ≫ (cocPull L).map (eBot.hom.app F)
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp, hB, (cocPull L).map_id]
    exact (Category.comp_id (mid.app F)).symm
  apply (mateEquiv afg' afg).injective; rw [mateEquiv_sheafCrossAdjointFlat]
  have hh := mateEquiv_hcomp af' af ag' ag (sheafCrossAdjointFlat α) (sheafCrossAdjointFlat γ)
  rw [mateEquiv_sheafCrossAdjointFlat, mateEquiv_sheafCrossAdjointFlat] at hh
  have hc1 := mateEquiv_conjugateEquiv_vcomp (af'.comp ag') (af.comp ag) afg mid eTop.hom
  have hc2 := conjugateEquiv_mateEquiv_vcomp afg' (af'.comp ag') afg eBot.inv
    (TwoSquare.whiskerRight mid eTop.hom)
  apply NatTrans.ext; funext F
  have hmc : (mateEquiv afg' afg
      (TwoSquare.whiskerLeft (TwoSquare.whiskerRight mid eTop.hom) eBot.inv)).app F =
      (cocPull G).map ((compDirectIso f' g').hom.app F) ≫
        (directCrossCell α).app ((shPush g').obj F) ≫ (shPush f).map ((directCrossCell γ).app F) ≫
        (compDirectIso f g).inv.app ((cocPull L).obj F) := by
    have heBot : conjugateEquiv afg' (af'.comp ag') eBot.inv = (compDirectIso f' g').hom :=
      (conjugateEquiv afg' (af'.comp ag')).apply_symm_apply _
    have heTop : conjugateEquiv (af.comp ag) afg eTop.hom = (compDirectIso f g).inv :=
      (conjugateEquiv (af.comp ag) afg).apply_symm_apply _
    have hc2' := congr_app hc2 F; rw [heBot] at hc2'
    have hc1' := congr_app hc1 F; rw [heTop] at hc1'
    have hh' := congr_app hh F
    simpa [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, TwoSquare.whiskerTop,
      TwoSquare.whiskerBottom, TwoSquare.hComp, TwoSquare.vComp, Category.assoc] using
      hc2'.trans (by
        simp only [TwoSquare.whiskerTop, NatTrans.comp_app, Functor.whiskerRight_app]; rw [hc1']
        simp only [TwoSquare.whiskerBottom, NatTrans.comp_app, Functor.whiskerLeft_app]; rw [hh']
        simp only [TwoSquare.hComp, NatTrans.comp_app, Functor.whiskerLeft_app,
          Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
          Category.id_comp, Category.comp_id, Category.assoc])
  rw [hmc]; apply sheaf_hom_ext_of_unit; rw [directCrossCell_unit_app]
  have hGcomp : ((cocPull G).map ((compDirectIso f' g').hom.app F)).hom = 𝟙 _ := by
    change ((presheafToSheaf A.as.toSite.topology (Type u)).map
      (𝟙 ((rest G.functor).obj ((shPush (f'.comp g')).obj F).obj))).hom = 𝟙 _
    rw [(presheafToSheaf A.as.toSite.topology (Type u)).map_id]; rfl
  apply NatTrans.ext; funext ⟨a⟩
  have h2 := congr_app (directCrossCell_unit_app α ((shPush g').obj F)) (op a)
  have h3 := congr_app (directCrossCell_unit_app γ F) (op (f.functor.obj a))
  have hstrip : ((shifyAdj A.as.toSite).unit.app _).app (op a) ≫
      (((cocPull G).map ((compDirectIso f' g').hom.app F)).hom.app (op a) ≫
        ((directCrossCell α).app ((shPush g').obj F)).hom.app (op a) ≫
        ((shPush f).map ((directCrossCell γ).app F)).hom.app (op a) ≫
        ((compDirectIso f g).inv.app ((cocPull L).obj F)).hom.app (op a)) =
      (((shifyAdj A.as.toSite).unit.app ((rest G.functor).obj
        ((shPush f').obj ((shPush g').obj F)).obj) ≫
        ((directCrossCell α).app ((shPush g').obj F)).hom).app (op a)) ≫
        ((directCrossCell γ).app F).hom.app (op (f.functor.obj a)) := by
    rw [hGcomp, compDirectIso_inv_app_hom]; ext x; rfl
  refine hstrip.trans ((congrArg (· ≫ _) h2).trans ?_); ext x
  refine (congrArg (fun m ↦ m (((shPush g').obj F).obj.map (α.app a).op x)) h3).trans ?_
  exact congrArg (((shifyAdj C.as.toSite).unit.app (L.functor.op ⋙ F.obj)).app
      (op (g.functor.obj (f.functor.obj a))))
    (congrArg (fun m ↦ m x) (F.obj.map_comp (g'.functor.map (α.app a)).op
      (γ.app (f.functor.obj a)).op).symm)

/-- **Theorem 2.2.5**: The sheafification pseudo double functor
`Sh^♮ : (Site^♮_lax)^{h-op} → GTop^□_lax` (horizontally contravariant, vertically covariant)
extending `Sh : (Site^♭)^op → GTop` on horizontal morphisms of sites and `C : (Site^♯)^co → GTop`
on vertical comorphisms of sites. -/
@[expose] noncomputable def sheafificationDoubleFunctor :
    PseudoDoubleFunctor (HorOpDouble SiteLaxDouble.{u}) GTopQuintetDouble.{u} where
  obj A := LaxQuintetDouble.of (GTop.of A.as.toSite.toTopos)
  mapVer G := siteComorphismGeometric G; mapPro f := siteMorphismGeometric f
  mapSq φ := sheafMapSq φ
  verIdIso A := sheafVerIdIso A; verCompIso G G' := sheafVerCompIso G G'
  proIdIso A := sheafProIdIso A; proCompIso g f := sheafProCompIso g f
  verComp_id_left G := (by exact sheafVerComp_id_left G)
  verComp_id_right G := (by exact sheafVerComp_id_right G)
  verComp_assoc G G' G'' := (by exact sheafVerComp_assoc G G' G'')
  proComp_id_left f := (by exact sheafProComp_id_left f)
  proComp_id_right f := (by exact sheafProComp_id_right f)
  proComp_assoc h g f := (by exact sheafProComp_assoc h g f)
  mapSq_vIdSq f := (by exact sheafMapSq_vIdSq f); mapSq_vCompSq α β :=
    (by exact sheafMapSq_vCompSq α β)
  mapSq_hIdSq G := (by exact sheafMapSq_hIdSq G); mapSq_hCompSq γ α :=
    (by exact sheafMapSq_hCompSq γ α)

/-- The horizontal pseudofunctor `(Site^♭)^op ⥤ᵖ HorBicat GTopQuintetDouble` induced by
`sheafificationDoubleFunctor` recovers `Sh` on objects and morphisms of sites. -/
theorem sheafificationDoubleFunctor_toHorPseudofunctor_obj
    (A : HorBicat (HorOpDouble SiteLaxDouble.{u})) :
    sheafificationDoubleFunctor.toHorPseudofunctor.obj A =
      HorBicat.mk (LaxQuintetDouble.of (GTop.of A.as.as.toSite.toTopos)) := rfl
theorem sheafificationDoubleFunctor_toHorPseudofunctor_map
    {B A : HorBicat (HorOpDouble SiteLaxDouble.{u})} (f : B ⟶ A) :
    sheafificationDoubleFunctor.toHorPseudofunctor.map f =
      HorBicat.ofPro (siteMorphismGeometric (HorBicat.toPro f)) := rfl

/-- The vertical pseudofunctor `VerBicat (HorOpDouble SiteLaxDouble) ⥤ᵖ VerBicat GTopQuintetDouble`
induced by `sheafificationDoubleFunctor` recovers `C` on objects and comorphisms of sites. -/
theorem sheafificationDoubleFunctor_toVerPseudofunctor_obj
    (A : VerBicat (HorOpDouble SiteLaxDouble.{u})) :
    sheafificationDoubleFunctor.toVerPseudofunctor.obj A =
      VerBicat.mk (LaxQuintetDouble.of (GTop.of A.as.as.as.toSite.toTopos)) := rfl
@[simp] theorem sheafificationDoubleFunctor_toVerPseudofunctor_map
    {A C : VerBicat (HorOpDouble SiteLaxDouble.{u})} (G : A ⟶ C) :
    sheafificationDoubleFunctor.toVerPseudofunctor.map G =
      VerBicat.ofHom (D := GTopQuintetDouble.{u}) (siteComorphismGeometric G) := rfl

/-- Non-vacuity witness for `SiteLaxDouble`, `GTopQuintetDouble`, and `sheafificationDoubleFunctor`:
on `ULift (Fin 2)` with dense topology (`dense ≠ ⊥, ⊤`) and trivial topology `⊥`, there is a
non-trivial lax square between `const 1 ≠ 𝟭` mapping to a genuine square in `GTopQuintetDouble`. -/
theorem sheafificationDoubleFunctor_nonvacuous :
    ∃ (A C : SiteLaxDouble.{u}) (f : Pro A A) (h : Pro C C) (G K : A ⟶ C) (_φ : Sq f G K h),
      A.toSite.topology ≠ ⊥ ∧ A.toSite.topology ≠ ⊤ ∧ G ≠ K ∧
      Nonempty (Sq (D := GTopQuintetDouble.{u})
        (sheafificationDoubleFunctor.mapPro (a := HorOpDouble.mk A) (b := HorOpDouble.mk A) f)
        (sheafificationDoubleFunctor.mapVer (a := HorOpDouble.mk A) (b := HorOpDouble.mk C) K)
        (sheafificationDoubleFunctor.mapVer (a := HorOpDouble.mk A) (b := HorOpDouble.mk C) G)
        (sheafificationDoubleFunctor.mapPro (a := HorOpDouble.mk C) (b :=
          HorOpDouble.mk C) h)) := by
  let Jdense : GrothendieckTopology (ULift.{u} (Fin 2)) := GrothendieckTopology.dense
  let Sdense : SmallSite.{u} := ⟨Cat.of (ULift.{u} (Fin 2)), Jdense⟩
  let Striv : SmallSite.{u} := ⟨Cat.of (ULift.{u} (Fin 2)), ⊥⟩
  let A : SiteLaxDouble.{u} := SiteLaxDouble.of Sdense; let C : SiteLaxDouble.{u} :=
    SiteLaxDouble.of Striv
  let Gfun : ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 2) := (Functor.const _).obj ⟨(1 : Fin 2)⟩
  let Kfun : ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 2) := 𝟭 _
  have hcoc : ∀ (F : ULift.{u} (Fin 2) ⥤ ULift.{u} (Fin 2)),
      F.IsCocontinuous Sdense.topology Striv.topology := fun F ↦ ⟨fun {U S} hS ↦ by
    have htop : S = ⊤ := hS; subst htop; rw [Sieve.functorPullback_top]
    exact fun _ _ ↦ ⟨_, 𝟙 _, trivial⟩⟩
  let G : A ⟶ C := ⟨Gfun, hcoc Gfun⟩; let K : A ⟶ C := ⟨Kfun, hcoc Kfun⟩
  let φ₀ : Kfun ⟶ Gfun :=
    { app := fun X ↦ homOfLE (ULift.up_le.mpr (Fin.le_last X.down))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  let φ : Sq (SiteMorphism.id Sdense) G K (SiteMorphism.id Striv) := φ₀
  refine ⟨A, C, SiteMorphism.id Sdense, SiteMorphism.id Striv, G, K, φ, ?_, ?_, ?_,
    ⟨sheafificationDoubleFunctor.mapSq (a := HorOpDouble.mk A) (b := HorOpDouble.mk A)
      (a' := HorOpDouble.mk C) (b' := HorOpDouble.mk C) φ⟩⟩
  · intro hbot
    let S₁ : Sieve (⟨(1 : Fin 2)⟩ : ULift.{u} (Fin 2)) :=
      { arrows := fun Y _ ↦ Y.down = 0
        downward_closed := fun {Y Z} _ hY g ↦ by have := ULift.up_le.mp g.le; omega }
    have hS₁_mem : S₁ ∈ Jdense ⟨(1 : Fin 2)⟩ := fun {Y} _ ↦
      ⟨⟨0⟩, homOfLE (ULift.up_le.mpr (Fin.zero_le Y.down)), rfl⟩
    have hS₁_bot : S₁ = ⊤ := by
      change S₁ ∈ A.toSite.topology ⟨(1 : Fin 2)⟩ at hS₁_mem; rwa [hbot] at hS₁_mem
    have h1 : (1 : Fin 2) = 0 := by
      change S₁.arrows (𝟙 (⟨(1 : Fin 2)⟩ : ULift.{u} (Fin 2))); rw [hS₁_bot]; trivial
    exact absurd h1 (by decide)
  · intro htop
    have hbot_mem : (⊥ : Sieve (⟨(0 : Fin 2)⟩ : ULift.{u} (Fin 2))) ∈ Jdense ⟨(0 : Fin 2)⟩ := by
      change (⊥ : Sieve _) ∈ A.toSite.topology ⟨(0 : Fin 2)⟩; rw [htop]; trivial
    obtain ⟨_, _, hZ⟩ := hbot_mem (𝟙 (⟨(0 : Fin 2)⟩ : ULift.{u} (Fin 2))); exact hZ
  · intro hGK
    exact absurd (show (1 : Fin 2) = 0 from
      congrArg (fun (M : A ⟶ C) ↦ (M.functor.obj ⟨(0 : Fin 2)⟩).down) hGK) (by decide)

end Papers.arxiv_2505_08766
