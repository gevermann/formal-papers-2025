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
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.GuitartExact.Basic
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.Logic.Relation

/-!
# Comma Squares and Cocomma Squares of Sites

This module formalizes Section 3.2 of O. Caramello and A. Osmond,
*Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766`):

- **Lemma 3.2.1** (`guitartExact_comma`, `isIso_crossAdjointFlat_comma`): exactness of the comma
  square `(π₀, π₁, G, f, λ_{G,f})` (Guitart Example 1.14(2)).
- **Lemma 3.2.2** (`commaTopology`, `commaFst_isSiteMorphism`, `commaSnd_isCocontinuous`,
  `commaDoubleCell`): the comma site topology `J_{G,f}` making `π₀` a morphism of sites and `π₁`
  a comorphism of sites.
- **Corollary 3.2.3** (`isIso_sheafCrossAdjointFlat_comma`, `commaGeometricIso`): invertibility
  of the induced 2-cell in `GTop`.
- **Division 3.2.4 & Lemma 3.2.4** (`Cocomma`, `guitartExact_cocomma`,
  `isIso_crossAdjointFlat_cocomma`): construction of the cocomma category `f ↑ G` and exactness
  of the cocomma square (Guitart Example 1.14(3)).
- **Lemma 3.2.5** (`cocommaTopology`, `cocommaInl_isCocontinuous`, `cocommaInr_isSiteMorphism`,
  `cocommaDoubleCell`, `isIso_sheafCrossAdjointFlat_cocomma`, `cocommaGeometricIso`): the
  cocomma site topology `J_{f,G}` making `ι₀` a comorphism of sites and `ι₁` a morphism of sites.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Limits StrictDoubleCategory

universe u

/-! ## Section 3.2.1: Exactness of comma squares (Lemma 3.2.1) -/

/-- The opposite `TwoSquare` associated to a comma square `Comma.natTrans G f`. -/
@[expose]
def commaTwoSquare {B C D : Type u} [Category.{u} B] [Category.{u} C] [Category.{u} D]
    (G : B ⥤ D) (f : C ⥤ D) :
    TwoSquare (Comma.snd G f).op (Comma.fst G f).op f.op G.op :=
  TwoSquare.mk (Comma.snd G f).op (Comma.fst G f).op f.op G.op
    (NatTrans.op (Comma.natTrans G f))

/-- **Lemma 3.2.1 (Guitart Example 1.14(2))**: The opposite comma square `commaTwoSquare G f` is
Guitart exact for any functors `G : B ⥤ D` and `f : C ⥤ D`. -/
theorem guitartExact_comma {B C D : Type u} [Category.{u} B] [Category.{u} C] [Category.{u} D]
    (G : B ⥤ D) (f : C ⥤ D) : (commaTwoSquare G f).GuitartExact := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro c b g
  let w := commaTwoSquare G f
  let u₀ : Comma G f := ⟨b.unop, c.unop, g.unop⟩
  let x₀ : w.StructuredArrowRightwards g :=
    TwoSquare.StructuredArrowRightwards.mk w g (op u₀) (𝟙 c) (𝟙 b) (by
      apply Quiver.Hom.unop_inj; simp [w, commaTwoSquare, u₀])
  have : Nonempty (w.StructuredArrowRightwards g) := ⟨x₀⟩
  refine zigzag_isConnected fun x y ↦ ?_
  have hto : ∀ z : w.StructuredArrowRightwards g, Zigzag z x₀ := by
    intro z
    obtain ⟨⟨u⟩, a, bmor, comm, rfl⟩ :=
      TwoSquare.StructuredArrowRightwards.mk_surjective z
    have hcomm : G.map bmor.unop ≫ u.hom ≫ f.map a.unop = g.unop := by
      simpa [w, commaTwoSquare, Category.assoc] using congrArg Quiver.Hom.unop comm
    let u₁ : Comma G f := ⟨b.unop, u.right, G.map bmor.unop ≫ u.hom⟩
    let x₁ : w.StructuredArrowRightwards g :=
      TwoSquare.StructuredArrowRightwards.mk w g (op u₁) a (𝟙 b) (by
        apply Quiver.Hom.unop_inj
        simpa [w, commaTwoSquare, u₁, Category.assoc] using hcomm)
    let m₁ : u₁ ⟶ u := ⟨bmor.unop, 𝟙 u.right, by simp [u₁]⟩
    let m₂ : u₁ ⟶ u₀ := ⟨𝟙 b.unop, a.unop, by
      simpa [u₁, u₀, Category.assoc] using hcomm.symm⟩
    let e₁ : TwoSquare.StructuredArrowRightwards.mk w g (op u) a bmor comm ⟶ x₁ :=
      StructuredArrow.homMk
        (CostructuredArrow.homMk m₁.op (Quiver.Hom.unop_inj (Category.id_comp _)))
        (by apply CostructuredArrow.hom_ext; exact Quiver.Hom.unop_inj (Category.id_comp _))
    let e₂ : x₀ ⟶ x₁ :=
      StructuredArrow.homMk
        (CostructuredArrow.homMk m₂.op (Quiver.Hom.unop_inj (Category.id_comp _)))
        (by apply CostructuredArrow.hom_ext; exact Quiver.Hom.unop_inj (Category.comp_id _))
    exact Zigzag.of_hom_inv e₁ e₂
  exact (hto x).trans (hto y).symm

/-- **Lemma 3.2.1 (presheaf cross-adjoint form)**: For any functors `G : B ⥤ D` and `f : C ⥤ D`
between small categories, the flat cross-adjoint transformation of the comma square is an
isomorphism. -/
theorem isIso_crossAdjointFlat_comma {B C D : Type u}
    [SmallCategory B] [SmallCategory C] [SmallCategory D]
    (G : B ⥤ D) (f : C ⥤ D) :
    IsIso (crossAdjointFlat (Comma.natTrans G f)) := by
  rw [crossAdjointFlat_eq_lanBaseChange]
  have : (commaTwoSquare G f).GuitartExact := guitartExact_comma G f
  change IsIso ((commaTwoSquare G f).lanBaseChange (D := Type u))
  infer_instance

/-! ## Section 3.2.2: Comma site topology `J_{G, f}` (Lemma 3.2.2) -/

/-- The generating sieve `G ↓ S` on `u : Comma G.functor f.functor` induced by `S : Sieve u.right`,
consisting of all comma morphisms `m : u' ⟶ u` whose right component lies in `S`. -/
@[expose]
def commaGenSieve {B C D : SmallSite.{u}} (G : SiteComorphism B D) (f : SiteMorphism C D)
    (u : Comma G.functor f.functor) (S : Sieve u.right) : Sieve u :=
  S.functorPullback (Comma.snd G.functor f.functor)

@[simp]
theorem commaGenSieve_apply {B C D : SmallSite.{u}} (G : SiteComorphism B D)
    (f : SiteMorphism C D) {u v : Comma G.functor f.functor} (S : Sieve u.right) (m : v ⟶ u) :
    commaGenSieve G f u S m ↔ S m.right := Iff.rfl

/-- The generating coverage on `Comma G.functor f.functor` given by `commaGenSieve G f u S`
for `S ∈ C.topology u.right`. -/
def commaCoverage {B C D : SmallSite.{u}} (G : SiteComorphism B D) (f : SiteMorphism C D) :
    Coverage (Comma G.functor f.functor) where
  coverings u := { R | ∃ S ∈ C.topology u.right, R = (commaGenSieve G f u S).arrows }
  pullback := by
    rintro u v p R ⟨S, hS, rfl⟩
    refine ⟨(commaGenSieve G f v (S.pullback p.right)).arrows,
      ⟨S.pullback p.right, C.topology.pullback_stable p.right hS, rfl⟩,
      fun w m hm ↦ ⟨w, 𝟙 w, m ≫ p, hm, Category.id_comp _⟩⟩

/-- The comma site topology `J_{G, f}` on `Comma G.functor f.functor` (Lemma 3.2.2). -/
def commaTopology {B C D : SmallSite.{u}} (G : SiteComorphism B D) (f : SiteMorphism C D) :
    GrothendieckTopology (Comma G.functor f.functor) :=
  (commaCoverage G f).toGrothendieck

/-- Every generating sieve `commaGenSieve G f u S` for `S ∈ C.topology u.right` is covering for
`commaTopology G f`. -/
theorem commaGenSieve_mem_commaTopology {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D)
    {u : Comma G.functor f.functor} {S : Sieve u.right} (hS : S ∈ C.topology u.right) :
    commaGenSieve G f u S ∈ commaTopology G f u :=
  Coverage.mem_toGrothendieck_sieves_of_superset (commaCoverage G f) le_rfl ⟨S, hS, rfl⟩

/-- **Lemma 3.2.2 (part 1)**: The second projection `π₁ : G ↓ f ⥤ C` is a comorphism of sites
from `(G ↓ f, J_{G, f})` to `(C, J)`. -/
theorem commaSnd_isCocontinuous {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    (Comma.snd G.functor f.functor).IsCocontinuous (commaTopology G f) C.topology :=
  ⟨fun hS ↦ commaGenSieve_mem_commaTopology G f hS⟩

private lemma functorPushforward_pullback_le {X Y : Type u} [Category.{u} X] [Category.{u} Y]
    (F : X ⥤ Y) {x₁ x₂ : X} (R : Sieve x₂) (m : x₁ ⟶ x₂) :
    (R.pullback m).functorPushforward F ≤ (R.functorPushforward F).pullback (F.map m) := by
  rintro y g ⟨z, n, h, hn, rfl⟩
  exact ⟨z, n ≫ m, h, hn, by simp [F.map_comp, Category.assoc]⟩

private lemma commaGenSieve_pushforward_mem {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D)
    {u : Comma G.functor f.functor} {S : Sieve u.right} (hS : S ∈ C.topology u.right) :
    (commaGenSieve G f u S).functorPushforward (Comma.fst G.functor f.functor) ∈
      B.topology u.left := by
  have := f.isSiteMorphism
  have h2 := D.topology.pullback_stable u.hom (f.isSiteMorphism.coverPreserving.cover_preserve hS)
  refine B.topology.superset_covering ?_ (G.isCocontinuous.cover_lift h2)
  rintro b' β ⟨c', γ, u', hγ, hfac⟩
  exact ⟨⟨b', c', u'⟩, ⟨β, γ, hfac⟩, 𝟙 b', hγ, (Category.id_comp β).symm⟩

private lemma commaFst_coverPreserving {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    CoverPreserving (commaTopology G f) B.topology (Comma.fst G.functor f.functor) := by
  refine ⟨fun {u R} hR ↦ ?_⟩
  rw [commaTopology, Coverage.mem_toGrothendieck] at hR
  induction hR with
  | of u P hP =>
    obtain ⟨S, hS, rfl⟩ := hP; rw [Sieve.generate_sieve]
    exact commaGenSieve_pushforward_mem G f hS
  | top u =>
    exact B.topology.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨u, 𝟙 u, 𝟙 u.left, trivial, by simp⟩)
  | transitive u R₁ R₂ _ _ ih₁ ih₂ =>
    refine B.topology.transitive ih₁ _ fun b' β hβ ↦ ?_
    obtain ⟨v, m, h, hm, rfl⟩ := hβ
    rw [Sieve.pullback_comp]
    exact B.topology.pullback_stable h (B.topology.superset_covering
      (functorPushforward_pullback_le (Comma.fst G.functor f.functor) R₂ m) (ih₂ hm))

private lemma commaFst_isCoveringFlat {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    (Comma.fst G.functor f.functor).IsCoveringFlat B.topology := by
  have := f.isSiteMorphism
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine B.topology.superset_covering ?_ (G.isCocontinuous.cover_lift
      (Functor.IsCoveringFlat.nonempty_mem (G := f.functor) (K := D.topology) (G.functor.obj b)))
    rintro b' w ⟨s⟩
    exact ⟨StructuredArrow.mk (Y := (⟨b', s.right, s.hom⟩ : Comma G.functor f.functor)) (𝟙 b')⟩
  · intro b u₁ u₂ g₁ g₂
    refine B.topology.superset_covering ?_ (G.isCocontinuous.cover_lift
      (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := D.topology)
        (G.functor.map g₁ ≫ u₁.hom) (G.functor.map g₂ ≫ u₂.hom)))
    rintro b' w ⟨c, a₁, a₂, s, h₁, h₂⟩
    let v : Comma G.functor f.functor := ⟨b', c, s⟩
    let m₁ : v ⟶ u₁ := ⟨w ≫ g₁, a₁, by dsimp [v]; rw [G.functor.map_comp, Category.assoc, ← h₁]⟩
    let m₂ : v ⟶ u₂ := ⟨w ≫ g₂, a₂, by dsimp [v]; rw [G.functor.map_comp, Category.assoc, ← h₂]⟩
    exact ⟨v, m₁, m₂, 𝟙 b', by simp [m₁], by simp [m₂]⟩
  · intro b u₁ u₂ g m₁ m₂ hm
    have hm' : g ≫ m₁.left = g ≫ m₂.left := hm
    have hgm : (G.functor.map g ≫ u₁.hom) ≫ f.functor.map m₁.right =
        (G.functor.map g ≫ u₁.hom) ≫ f.functor.map m₂.right := by
      rw [Category.assoc, ← m₁.w, ← Category.assoc, ← G.functor.map_comp,
        hm', G.functor.map_comp, Category.assoc, m₂.w, ← Category.assoc]
    refine B.topology.superset_covering ?_ (G.isCocontinuous.cover_lift
      (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := D.topology)
        (G.functor.map g ≫ u₁.hom) hgm))
    rintro b' w ⟨c, a, s, ha, hs⟩
    let v : Comma G.functor f.functor := ⟨b', c, s⟩
    let n : v ⟶ u₁ := ⟨w ≫ g, a, by dsimp [v]; rw [G.functor.map_comp, Category.assoc, ← hs]⟩
    refine ⟨v, n, 𝟙 b', CommaMorphism.ext ?_ ha, by simp [n]⟩
    dsimp [n]; rw [Category.assoc, hm', Category.assoc]

/-- **Lemma 3.2.2 (part 2)**: The first projection `π₀ : G ↓ f ⥤ B` is a morphism of sites
from `(G ↓ f, J_{G, f})` to `(B, L)`. -/
theorem commaFst_isSiteMorphism {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    (Comma.fst G.functor f.functor).IsSiteMorphism (commaTopology G f) B.topology := by
  have := commaFst_isCoveringFlat G f
  exact Functor.IsSiteMorphism.of_coverPreserving (commaFst_coverPreserving G f)

/-- The bundled comma site `(G ↓ f, J_{G, f})`. -/
@[expose] def commaSite {B C D : SmallSite.{u}} (G : SiteComorphism B D) (f : SiteMorphism C D) :
    SmallSite.{u} where
  cat := Cat.of (Comma G.functor f.functor)
  topology := commaTopology G f

/-- The horizontal morphism of sites `π₀ : (G ↓ f, J_{G, f}) ⟶ (B, L)`. -/
@[expose] def commaFstMorphism {B C D : SmallSite.{u}} (G : SiteComorphism B D)
    (f : SiteMorphism C D) : SiteMorphism (commaSite G f) B where
  functor := Comma.fst G.functor f.functor
  isSiteMorphism := commaFst_isSiteMorphism G f

/-- The vertical comorphism of sites `π₁ : (G ↓ f, J_{G, f}) ⟶ (C, J)`. -/
@[expose] def commaSndComorphism {B C D : SmallSite.{u}} (G : SiteComorphism B D)
    (f : SiteMorphism C D) : SiteComorphism (commaSite G f) C where
  functor := Comma.snd G.functor f.functor
  isCocontinuous := commaSnd_isCocontinuous G f

/-- The comma double cell `λ_{G, f}` in `SiteLaxDouble.{u}` (Lemma 3.2.2). -/
@[expose] def commaDoubleCell {B C D : SmallSite.{u}} (G : SiteComorphism B D)
    (f : SiteMorphism C D) :
    Sq (D := SiteLaxDouble.{u})
      (a := SiteLaxDouble.of (commaSite G f)) (b := SiteLaxDouble.of B)
      (a' := SiteLaxDouble.of C) (b' := SiteLaxDouble.of D)
      (commaFstMorphism G f) (commaSndComorphism G f) G f :=
  Comma.natTrans G.functor f.functor

/-! ## Section 3.2.3: Invertible 2-cell in `GTop` for exact squares (Corollary 3.2.3) -/

/-- Any lax square of sites whose presheaf flat cross-adjoint transformation is invertible induces
an invertible sheaf-level cross-adjoint transformation `sheafCrossAdjointFlat φ`. -/
theorem isIso_sheafCrossAdjointFlat_of_isIso_crossAdjointFlat
    {A B C D : SmallSite.{u}} {f : SiteMorphism A B} {G : SiteComorphism A C}
    {K : SiteComorphism B D} {h : SiteMorphism C D}
    (φ : f.functor ⋙ K.functor ⟶ G.functor ⋙ h.functor)
    [IsIso (crossAdjointFlat φ)] :
    let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
    IsIso (sheafCrossAdjointFlat φ) := by
  let _ := f.isSiteMorphism; let _ := h.isSiteMorphism
  have hcomp := sheafCrossAdjointFlat_comp_presheafToSheaf φ
  let w := TwoSquare.mk G.functor.op f.functor.op h.functor.op K.functor.op (NatTrans.op φ)
  have hwIso : IsIso (w.lanBaseChange (D := Type u)) := by
    rwa [← crossAdjointFlat_eq_lanBaseChange]
  let lhs₁ := Functor.whiskerLeft (rest G.functor) (sheafPullbackPresheafIso f).inv ≫
    Functor.whiskerRight (sheafPullbackCocontinuousPresheafIso G).hom
      (f.functor.sheafPullback (Type u) A.topology B.topology)
  have hRHS : IsIso (Functor.whiskerRight (w.lanBaseChange (D := Type u))
      (presheafToSheaf B.topology (Type u)) ≫
      Functor.whiskerLeft (lext h.functor) (sheafPullbackCocontinuousPresheafIso K).hom ≫
      Functor.whiskerRight (sheafPullbackPresheafIso h).inv
        (K.functor.sheafPullbackCocontinuous (Type u) B.topology D.topology)) := inferInstance
  rw [← hcomp] at hRHS
  have hwh : IsIso (Functor.whiskerLeft (presheafToSheaf C.topology (Type u))
      (sheafCrossAdjointFlat φ)) := by
    have : IsIso (lhs₁ ≫ Functor.whiskerLeft (presheafToSheaf C.topology (Type u))
        (sheafCrossAdjointFlat φ)) := by simpa [lhs₁, Category.assoc] using hRHS
    exact IsIso.of_isIso_comp_left lhs₁ _
  have : ∀ F : Sheaf C.topology (Type u), IsIso ((sheafCrossAdjointFlat φ).app F) := by
    intro F
    let ε : (presheafToSheaf C.topology (Type u)).obj F.obj ⟶ F :=
      (sheafificationAdjunction C.topology (Type u)).counit.app F
    have hsrc : IsIso ((sheafCrossAdjointFlat φ).app
        ((presheafToSheaf C.topology (Type u)).obj F.obj)) :=
      inferInstanceAs (IsIso ((Functor.whiskerLeft (presheafToSheaf C.topology (Type u))
        (sheafCrossAdjointFlat φ)).app F.obj))
    have hprod : IsIso ((G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology ⋙
        f.functor.sheafPullback (Type u) A.topology B.topology).map ε ≫
        (sheafCrossAdjointFlat φ).app F) := by
      rw [(sheafCrossAdjointFlat φ).naturality ε]; infer_instance
    exact IsIso.of_isIso_comp_left
      ((G.functor.sheafPullbackCocontinuous (Type u) A.topology C.topology ⋙
        f.functor.sheafPullback (Type u) A.topology B.topology).map ε)
      ((sheafCrossAdjointFlat φ).app F)
  exact NatIso.isIso_of_isIso_app (sheafCrossAdjointFlat φ)

/-- **Corollary 3.2.3**: For any morphism of sites `f : (C, J) ⟶ (D, K)` and comorphism of sites
`G : (B, L) ⟶ (D, K)`, the induced sheaf-level cross-adjoint transformation for the comma square
is an isomorphism. -/
theorem isIso_sheafCrossAdjointFlat_comma {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    let _ := (commaFstMorphism G f).isSiteMorphism; let _ := f.isSiteMorphism
    IsIso (sheafCrossAdjointFlat (commaDoubleCell G f)) := by
  have : IsIso (crossAdjointFlat (commaDoubleCell G f)) :=
    isIso_crossAdjointFlat_comma G.functor f.functor
  exact isIso_sheafCrossAdjointFlat_of_isIso_crossAdjointFlat (commaDoubleCell G f)

/-- **Corollary 3.2.3 (geometric-morphism form)**: The invertible 2-cell
`C_{π₁} ∘ Sh(π₀) ≃ Sh(f) ∘ C_G` in `GTop` induced by the comma square. -/
noncomputable def commaGeometricIso {B C D : SmallSite.{u}}
    (G : SiteComorphism B D) (f : SiteMorphism C D) :
    (siteMorphismGeometric (commaFstMorphism G f)).comp
        (siteComorphismGeometric (commaSndComorphism G f)) ≅
      (siteComorphismGeometric G).comp (siteMorphismGeometric f) :=
  let _ := (commaFstMorphism G f).isSiteMorphism; let _ := f.isSiteMorphism
  GeometricMorphism.mkIso (@asIso _ _ _ _ (sheafCrossAdjointFlat (commaDoubleCell G f))
    (isIso_sheafCrossAdjointFlat_comma G f))

/-! ## Section 3.2.4: Cocomma category `f ↑ G` and exactness (Lemma 3.2.4) -/

/-- Objects of the cocomma category `f ↑ G` for `f : C ⥤ B` and `G : C ⥤ D`: the disjoint union
of objects of `B` (`inl`) and objects of `D` (`inr`). -/
inductive Cocomma {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : Type u
  | inl : B → Cocomma f G
  | inr : D → Cocomma f G

/-- Formal composite generators `(0, v) ≫ λ_c ≫ (1, w)` for morphisms `inl b ⟶ inr d` in
`Cocomma f G`. -/
@[ext] structure CocommaGen {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) (b : B) (d : D) where
  /-- The mediating object `c : C`. -/
  mid : C
  /-- The morphism `v : b ⟶ f.obj mid` in `B`. -/
  left : b ⟶ f.obj mid
  /-- The morphism `w : G.obj mid ⟶ d` in `D`. -/
  right : G.obj mid ⟶ d

/-- Elementary naturality relation equating `(c, v, G u ≫ w)` with `(c', v ≫ f u, w)` in
`Cocomma f G`. -/
inductive CocommaRel {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) (b : B) (d : D) : CocommaGen f G b d → CocommaGen f G b d → Prop
  | step {c c' : C} (u : c ⟶ c') (v : b ⟶ f.obj c) (w : G.obj c' ⟶ d) :
      CocommaRel f G b d ⟨c, v, G.map u ≫ w⟩ ⟨c', v ≫ f.map u, w⟩

/-- Morphisms in the cocomma category `Cocomma f G`. -/
abbrev CocommaHom {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : Cocomma f G → Cocomma f G → Type u
  | .inl b, .inl b' => b ⟶ b'
  | .inr d, .inr d' => d ⟶ d'
  | .inr _, .inl _ => PEmpty
  | .inl b, .inr d => Quot (CocommaRel f G b d)

/-- Small category structure on the cocomma category `Cocomma f G`. -/
instance Cocomma.instSmallCategory {C B D : Type u}
    [SmallCategory C] [SmallCategory B] [SmallCategory D] (f : C ⥤ B) (G : C ⥤ D) :
    SmallCategory (Cocomma f G) where
  Hom := CocommaHom f G
  id x := match x with
    | .inl b => 𝟙 b
    | .inr d => 𝟙 d
  comp {x y z} := match x, y, z with
    | .inl _, .inl _, .inl _ => fun v₁ v₂ ↦ v₁ ≫ v₂
    | .inr _, .inr _, .inr _ => fun w₁ w₂ ↦ w₁ ≫ w₂
    | .inl b, .inl b', .inr d => fun v q ↦
        let v₀ : b ⟶ b' := v
        Quot.lift (fun g ↦ Quot.mk (CocommaRel f G b d) ⟨g.mid, v₀ ≫ g.left, g.right⟩)
          (fun _ _ h ↦ by
            cases h with
            | step u v' w =>
              have hs := Quot.sound (CocommaRel.step (f := f) (G := G) u (v₀ ≫ v') w)
              rw [Category.assoc] at hs; exact hs) q
    | .inl b, .inr d, .inr d' => fun q w' ↦
        let w₀ : d ⟶ d' := w'
        Quot.lift (fun g ↦ Quot.mk (CocommaRel f G b d') ⟨g.mid, g.left, g.right ≫ w₀⟩)
          (fun _ _ h ↦ by
            cases h with
            | step u v w =>
              have hs := Quot.sound (CocommaRel.step (f := f) (G := G) u v (w ≫ w₀))
              rw [← Category.assoc] at hs; exact hs) q
    | .inl _, .inr _, .inl _ => fun _ p ↦ PEmpty.elim p
    | .inr _, .inl _, _ => fun p _ ↦ PEmpty.elim p
    | .inr _, .inr _, .inl _ => fun _ p ↦ PEmpty.elim p
  id_comp := by
    intro x y m; cases x <;> cases y <;> dsimp only
    · exact Category.id_comp m
    · obtain ⟨g, rfl⟩ := Quot.exists_rep (m : Quot (CocommaRel f G _ _))
      change Quot.mk _ ⟨g.mid, 𝟙 _ ≫ g.left, g.right⟩ = Quot.mk _ g; rw [Category.id_comp]
    · exact PEmpty.elim m
    · exact Category.id_comp m
  comp_id := by
    intro x y m; cases x <;> cases y <;> dsimp only
    · exact Category.comp_id m
    · obtain ⟨g, rfl⟩ := Quot.exists_rep (m : Quot (CocommaRel f G _ _))
      change Quot.mk _ ⟨g.mid, g.left, g.right ≫ 𝟙 _⟩ = Quot.mk _ g; rw [Category.comp_id]
    · exact PEmpty.elim m
    · exact Category.comp_id m
  assoc := by
    intro w x y z m₁ m₂ m₃
    cases w <;> cases x <;> cases y <;> cases z <;> dsimp only
    all_goals try exact PEmpty.elim m₁
    all_goals try exact PEmpty.elim m₂
    all_goals try exact PEmpty.elim m₃
    · exact Category.assoc m₁ m₂ m₃
    · obtain ⟨g, rfl⟩ := Quot.exists_rep (m₃ : Quot (CocommaRel f G _ _))
      change Quot.mk (CocommaRel f G _ _) ⟨g.mid, (m₁ ≫ m₂) ≫ g.left, g.right⟩ =
        Quot.mk (CocommaRel f G _ _) ⟨g.mid, m₁ ≫ m₂ ≫ g.left, g.right⟩
      rw [Category.assoc]
    · obtain ⟨g, rfl⟩ := Quot.exists_rep (m₂ : Quot (CocommaRel f G _ _)); rfl
    · obtain ⟨g, rfl⟩ := Quot.exists_rep (m₁ : Quot (CocommaRel f G _ _))
      change Quot.mk (CocommaRel f G _ _) ⟨g.mid, g.left, (g.right ≫ m₂) ≫ m₃⟩ =
        Quot.mk (CocommaRel f G _ _) ⟨g.mid, g.left, g.right ≫ m₂ ≫ m₃⟩
      rw [Category.assoc]
    · exact Category.assoc m₁ m₂ m₃

namespace Cocomma

/-- Left inclusion functor `ι₀ : B ⥤ f ↑ G`. -/
abbrev inlFunctor {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : B ⥤ Cocomma f G where
  obj := Cocomma.inl
  map v := v
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right inclusion functor `ι₁ : D ⥤ f ↑ G`. -/
abbrev inrFunctor {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : D ⥤ Cocomma f G where
  obj := Cocomma.inr
  map w := w
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical cocomma 2-cell `λ_{f, G} : f ⋙ ι₀ ⟶ G ⋙ ι₁`. -/
@[expose]
def natTrans {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : f ⋙ inlFunctor f G ⟶ G ⋙ inrFunctor f G where
  app c := Quot.mk (CocommaRel f G (f.obj c) (G.obj c)) ⟨c, 𝟙 (f.obj c), 𝟙 (G.obj c)⟩
  naturality c c' u := by
    change Quot.mk (CocommaRel f G (f.obj c) (G.obj c'))
        ⟨c', f.map u ≫ 𝟙 (f.obj c'), 𝟙 (G.obj c')⟩ =
      Quot.mk (CocommaRel f G (f.obj c) (G.obj c'))
        ⟨c, 𝟙 (f.obj c), 𝟙 (G.obj c) ≫ G.map u⟩
    rw [Category.comp_id, Category.id_comp]
    have h := Quot.sound (CocommaRel.step (f := f) (G := G) u (𝟙 (f.obj c)) (𝟙 (G.obj c')))
    rw [Category.comp_id, Category.id_comp] at h; exact h.symm

@[simp] theorem inl_comp_mk {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    {f : C ⥤ B} {G : C ⥤ D} {b b' : B} {d : D} (v : b ⟶ b') (g : CocommaGen f G b' d) :
    ((inlFunctor f G).map v ≫
      (Quot.mk (CocommaRel f G b' d) g : (inlFunctor f G).obj b' ⟶ (inrFunctor f G).obj d) :
      (inlFunctor f G).obj b ⟶ (inrFunctor f G).obj d) =
      Quot.mk (CocommaRel f G b d) ⟨g.mid, v ≫ g.left, g.right⟩ := rfl

@[simp] theorem mk_comp_inr {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    {f : C ⥤ B} {G : C ⥤ D} {b : B} {d d' : D} (g : CocommaGen f G b d) (w : d ⟶ d') :
    ((Quot.mk (CocommaRel f G b d) g : (inlFunctor f G).obj b ⟶ (inrFunctor f G).obj d) ≫
      (inrFunctor f G).map w : (inlFunctor f G).obj b ⟶ (inrFunctor f G).obj d') =
      Quot.mk (CocommaRel f G b d') ⟨g.mid, g.left, g.right ≫ w⟩ := rfl

/-- Factorization of a quotient generator `⟨c, v, w⟩` as `ι₀(v) ≫ λ_c ≫ ι₁(w)`. -/
theorem mk_eq_comp {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    {f : C ⥤ B} {G : C ⥤ D} {b : B} {d : D} (g : CocommaGen f G b d) :
    (Quot.mk (CocommaRel f G b d) g : (inlFunctor f G).obj b ⟶ (inrFunctor f G).obj d) =
      (inlFunctor f G).map g.left ≫ (natTrans f G).app g.mid ≫ (inrFunctor f G).map g.right := by
  change Quot.mk (CocommaRel f G b d) g =
    Quot.mk (CocommaRel f G b d) ⟨g.mid, g.left ≫ 𝟙 _, 𝟙 _ ≫ g.right⟩; simp

end Cocomma

/-- The opposite `TwoSquare` associated to a cocomma square `Cocomma.natTrans f G`. -/
@[expose]
def cocommaTwoSquare {C B D : Type u} [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) :
    TwoSquare G.op f.op (Cocomma.inrFunctor f G).op (Cocomma.inlFunctor f G).op :=
  TwoSquare.mk G.op f.op (Cocomma.inrFunctor f G).op (Cocomma.inlFunctor f G).op
    (NatTrans.op (Cocomma.natTrans f G))

/-- **Lemma 3.2.4 (Guitart Example 1.14(3))**: The opposite cocomma square `cocommaTwoSquare f G`
is Guitart exact for any functors `f : C ⥤ B` and `G : C ⥤ D`. -/
theorem guitartExact_cocomma {C B D : Type u}
    [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) : (cocommaTwoSquare f G).GuitartExact := by
  rw [TwoSquare.guitartExact_iff_isConnected_rightwards]
  intro d b g
  let w := cocommaTwoSquare f G
  let hmk : ∀ (gen : CocommaGen f G b.unop d.unop),
      (Quot.mk (CocommaRel f G b.unop d.unop) gen :
        Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop →
      w.StructuredArrowRightwards g := fun gen hgen ↦
    TwoSquare.StructuredArrowRightwards.mk w g (op gen.mid) gen.right.op gen.left.op (by
      apply Quiver.Hom.unop_inj
      simpa [w, cocommaTwoSquare, Cocomma.mk_eq_comp] using hgen)
  obtain ⟨gen₀, hgen₀⟩ := Quot.exists_rep (g.unop : Quot (CocommaRel f G b.unop d.unop))
  have : Nonempty (w.StructuredArrowRightwards g) := ⟨hmk gen₀ hgen₀⟩
  refine zigzag_isConnected fun x y ↦ ?_
  obtain ⟨⟨c₁⟩, a₁, b₁, comm₁, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective x
  obtain ⟨⟨c₂⟩, a₂, b₂, comm₂, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective y
  have h1 : (Quot.mk (CocommaRel f G b.unop d.unop) ⟨c₁, b₁.unop, a₁.unop⟩ :
      Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop := by
    simpa [w, cocommaTwoSquare, Cocomma.mk_eq_comp] using congrArg Quiver.Hom.unop comm₁
  have h2 : (Quot.mk (CocommaRel f G b.unop d.unop) ⟨c₂, b₂.unop, a₂.unop⟩ :
      Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop := by
    simpa [w, cocommaTwoSquare, Cocomma.mk_eq_comp] using congrArg Quiver.Hom.unop comm₂
  have heqv : Relation.EqvGen (CocommaRel f G b.unop d.unop)
      ⟨c₁, b₁.unop, a₁.unop⟩ ⟨c₂, b₂.unop, a₂.unop⟩ :=
    Quot.eqvGen_exact (h1.trans h2.symm)
  suffices hgen_zz : ∀ {p q : CocommaGen f G b.unop d.unop},
      Relation.EqvGen (CocommaRel f G b.unop d.unop) p q →
      ∀ (hp : (Quot.mk (CocommaRel f G b.unop d.unop) p :
          Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop)
        (hq : (Quot.mk (CocommaRel f G b.unop d.unop) q :
          Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop),
      Zigzag (hmk p hp) (hmk q hq) by
    exact hgen_zz heqv h1 h2
  intro p q hpq
  induction hpq with
  | rel p q hrel =>
    cases hrel with
    | step u v w' =>
      intro hp hq
      let mor : hmk ⟨_, v ≫ f.map u, w'⟩ hq ⟶ hmk ⟨_, v, G.map u ≫ w'⟩ hp :=
        StructuredArrow.homMk
          (CostructuredArrow.homMk u.op (Quiver.Hom.unop_inj rfl))
          (by apply CostructuredArrow.hom_ext; exact Quiver.Hom.unop_inj rfl)
      exact Zigzag.of_inv mor
  | refl _ => intro _ _; exact Zigzag.refl _
  | symm _ _ _ ih => intro hp hq; exact (ih hq hp).symm
  | trans p q r hpq _ ih₁ ih₂ =>
    intro hp hr
    have hq : (Quot.mk (CocommaRel f G b.unop d.unop) q :
        Cocomma.inl b.unop ⟶ Cocomma.inr d.unop) = g.unop :=
      (Quot.eqvGen_sound hpq).symm.trans hp
    exact (ih₁ hp hq).trans (ih₂ hq hr)

/-- **Lemma 3.2.4 (presheaf cross-adjoint form)**: For any functors `f : C ⥤ B` and `G : C ⥤ D`
between small categories, the flat cross-adjoint transformation of the cocomma square is an
isomorphism. -/
theorem isIso_crossAdjointFlat_cocomma {C B D : Type u}
    [SmallCategory C] [SmallCategory B] [SmallCategory D]
    (f : C ⥤ B) (G : C ⥤ D) :
    IsIso (crossAdjointFlat (Cocomma.natTrans f G)) := by
  rw [crossAdjointFlat_eq_lanBaseChange]
  have : (cocommaTwoSquare f G).GuitartExact := guitartExact_cocomma f G
  change IsIso ((cocommaTwoSquare f G).lanBaseChange (D := Type u))
  infer_instance

/-! ## Section 3.2.5: Cocomma site topology `J_{f, G}` (Lemma 3.2.5) -/

/-- The generating coverage on `Cocomma f.functor G.functor` (Lemma 3.2.5). -/
def cocommaCoverage {C B D : SmallSite.{u}} (f : SiteMorphism C B) (G : SiteComorphism C D) :
    Coverage (Cocomma f.functor G.functor) where
  coverings x :=
    match x with
    | .inl b =>
        { P | (∃ S ∈ B.topology b,
            P = (S.functorPushforward (Cocomma.inlFunctor f.functor G.functor)).arrows) ∨
          (∃ (c : C.cat) (a : b ⟶ f.functor.obj c) (R : Sieve (G.functor.obj c)),
            R ∈ D.topology (G.functor.obj c) ∧
            P = ((R.functorPushforward (Cocomma.inrFunctor f.functor G.functor)).pullback
              ((Cocomma.inlFunctor f.functor G.functor).map a ≫
                (Cocomma.natTrans f.functor G.functor).app c)).arrows) }
    | .inr d =>
        { P | ∃ R ∈ D.topology d,
            P = (R.functorPushforward (Cocomma.inrFunctor f.functor G.functor)).arrows }
  pullback := by
    let ι₀ := Cocomma.inlFunctor f.functor G.functor
    let ι₁ := Cocomma.inrFunctor f.functor G.functor
    let η := Cocomma.natTrans f.functor G.functor
    intro x y p P hP
    cases x with
    | inl b =>
      cases y with
      | inl b' =>
        let p' : b' ⟶ b := p
        rcases hP with ⟨S, hS, rfl⟩ | ⟨c, a, R, hR, rfl⟩
        · refine ⟨((S.pullback p').functorPushforward ι₀).arrows,
            Or.inl ⟨S.pullback p', B.topology.pullback_stable p' hS, rfl⟩, ?_⟩
          rintro z m ⟨b'', u, h, hu, rfl⟩
          refine ⟨z, 𝟙 z, h ≫ ι₀.map (u ≫ p'), ⟨b'', u ≫ p', h, hu, rfl⟩, ?_⟩
          change 𝟙 z ≫ h ≫ ι₀.map (u ≫ p') = (h ≫ ι₀.map u) ≫ ι₀.map p'
          simp [Category.assoc]
        · refine ⟨((R.functorPushforward ι₁).pullback (ι₀.map (p' ≫ a) ≫ η.app c)).arrows,
            Or.inr ⟨c, p' ≫ a, R, hR, rfl⟩, ?_⟩
          intro z m hm
          refine ⟨z, 𝟙 z, m ≫ ι₀.map p', ?_, Category.id_comp _⟩
          change (R.functorPushforward ι₁).arrows ((m ≫ ι₀.map p') ≫ ι₀.map a ≫ η.app c)
          have hm' : (R.functorPushforward ι₁).arrows (m ≫ (ι₀.map p' ≫ ι₀.map a) ≫ η.app c) :=
            hm
          simpa [Category.assoc] using hm'
      | inr _ => exact PEmpty.elim p
    | inr d =>
      obtain ⟨R, hR, rfl⟩ := hP
      cases y with
      | inr d' =>
        let p' : d' ⟶ d := p
        refine ⟨((R.pullback p').functorPushforward ι₁).arrows,
          ⟨R.pullback p', D.topology.pullback_stable p' hR, rfl⟩, ?_⟩
        rintro z m ⟨d'', v, h, hv, rfl⟩
        refine ⟨z, 𝟙 z, h ≫ ι₁.map (v ≫ p'), ⟨d'', v ≫ p', h, hv, rfl⟩, ?_⟩
        change 𝟙 z ≫ h ≫ ι₁.map (v ≫ p') = (h ≫ ι₁.map v) ≫ ι₁.map p'
        simp [Category.assoc]
      | inl b =>
        obtain ⟨⟨c, a, w⟩, hp⟩ := Quot.exists_rep (p : Quot (CocommaRel f.functor G.functor b d))
        refine ⟨(((R.pullback w).functorPushforward ι₁).pullback (ι₀.map a ≫ η.app c)).arrows,
          Or.inr ⟨c, a, R.pullback w, D.topology.pullback_stable w hR, rfl⟩, ?_⟩
        rintro z m ⟨d'', v, h, hv, hfac⟩
        refine ⟨z, 𝟙 z, m ≫ p, ⟨d'', v ≫ w, h, hv, ?_⟩, Category.id_comp _⟩
        have hp' : p = ι₀.map a ≫ η.app c ≫ ι₁.map w := by rw [← hp, Cocomma.mk_eq_comp]
        calc
          m ≫ p = (m ≫ ι₀.map a ≫ η.app c) ≫ ι₁.map w := by rw [hp']; simp [Category.assoc]
          _ = (h ≫ ι₁.map v) ≫ ι₁.map w := by rw [hfac]
          _ = h ≫ ι₁.map (v ≫ w) := by simp [Category.assoc]

/-- The cocomma site topology `J_{f, G}` on `Cocomma f.functor G.functor` (Lemma 3.2.5). -/
def cocommaTopology {C B D : SmallSite.{u}} (f : SiteMorphism C B) (G : SiteComorphism C D) :
    GrothendieckTopology (Cocomma f.functor G.functor) :=
  (cocommaCoverage f G).toGrothendieck

private lemma pullback_inrPushforward_mem_B {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D)
    {b : B.cat} {c : C.cat} {d : D.cat}
    (a : b ⟶ f.functor.obj c) (w : G.functor.obj c ⟶ d)
    {R : Sieve d} (hR : R ∈ D.topology d) :
    (((R.functorPushforward (Cocomma.inrFunctor f.functor G.functor)).pullback
      ((Cocomma.inlFunctor f.functor G.functor).map a ≫
        (Cocomma.natTrans f.functor G.functor).app c ≫
        (Cocomma.inrFunctor f.functor G.functor).map w)).functorPullback
      (Cocomma.inlFunctor f.functor G.functor)) ∈ B.topology b := by
  let ι₀ := Cocomma.inlFunctor f.functor G.functor
  let ι₁ := Cocomma.inrFunctor f.functor G.functor
  let η := Cocomma.natTrans f.functor G.functor
  have := f.isSiteMorphism
  have h2 := G.isCocontinuous.cover_lift (D.topology.pullback_stable w hR)
  have h4 := B.topology.pullback_stable a (f.isSiteMorphism.coverPreserving.cover_preserve h2)
  refine B.topology.superset_covering ?_ h4
  rintro b' u ⟨c', γ, v, hγ, hfac⟩
  refine ⟨G.functor.obj c', G.functor.map γ ≫ w, ι₀.map v ≫ η.app c', hγ, ?_⟩
  have hnat : ι₀.map (f.functor.map γ) ≫ η.app c = η.app c' ≫ ι₁.map (G.functor.map γ) :=
    η.naturality γ
  symm
  calc
    (ι₀.map v ≫ η.app c') ≫ ι₁.map (G.functor.map γ ≫ w)
      = ι₀.map v ≫ (η.app c' ≫ ι₁.map (G.functor.map γ)) ≫ ι₁.map w := by simp [Category.assoc]
    _ = ι₀.map v ≫ (ι₀.map (f.functor.map γ) ≫ η.app c) ≫ ι₁.map w := by rw [← hnat]
    _ = ι₀.map (v ≫ f.functor.map γ) ≫ η.app c ≫ ι₁.map w := by simp [Category.assoc]
    _ = ι₀.map u ≫ ι₀.map a ≫ η.app c ≫ ι₁.map w := by rw [← hfac]; simp [Category.assoc]

private def cocommaUpperTopology {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    GrothendieckTopology (Cocomma f.functor G.functor) where
  sieves x :=
    match x with
    | .inl b => { T | T.functorPullback (Cocomma.inlFunctor f.functor G.functor) ∈ B.topology b }
    | .inr d => { T | ∀ (b : B.cat) (φ : Cocomma.inl b ⟶ Cocomma.inr d),
        (T.pullback φ).functorPullback (Cocomma.inlFunctor f.functor G.functor) ∈ B.topology b }
  top_mem' x := by
    cases x with
    | inl b => exact B.topology.top_mem b
    | inr _ => exact fun b _ ↦ B.topology.top_mem b
  pullback_stable' x y S p hS := by
    cases x with
    | inl b =>
      cases y with
      | inl b' => exact B.topology.pullback_stable (p : b' ⟶ b) hS
      | inr _ => exact PEmpty.elim p
    | inr d =>
      cases y with
      | inl b => exact hS b p
      | inr _ => intro b φ; simpa [Sieve.pullback_comp] using hS b (φ ≫ p)
  transitive' x S hS R hR := by
    cases x with
    | inl b => exact B.topology.transitive hS _ fun _ _ hu ↦ hR hu
    | inr d =>
      intro b φ
      refine B.topology.transitive (hS b φ) _ fun _ u hu ↦ ?_
      have hRu := hR (f := (Cocomma.inlFunctor f.functor G.functor).map u ≫ φ) hu
      have hEq : ((R.pullback φ).functorPullback (Cocomma.inlFunctor f.functor G.functor)).pullback
          u = (R.pullback ((Cocomma.inlFunctor f.functor G.functor).map u ≫ φ)).functorPullback
          (Cocomma.inlFunctor f.functor G.functor) := by
        ext b' v
        change R.arrows (((Cocomma.inlFunctor f.functor G.functor).map v ≫
            (Cocomma.inlFunctor f.functor G.functor).map u) ≫ φ) ↔
          R.arrows ((Cocomma.inlFunctor f.functor G.functor).map v ≫
            (Cocomma.inlFunctor f.functor G.functor).map u ≫ φ)
        rw [Category.assoc]
      rw [hEq]; exact hRu

/-- **Lemma 3.2.5 (part 1)**: The left inclusion `ι₀ : B ⥤ f ↑ G` is a comorphism of sites
from `(B, L)` to `(f ↑ G, J_{f, G})`. -/
theorem cocommaInl_isCocontinuous {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    (Cocomma.inlFunctor f.functor G.functor).IsCocontinuous B.topology (cocommaTopology f G) := by
  have hle : cocommaTopology f G ≤ cocommaUpperTopology f G := by
    rw [cocommaTopology, (Coverage.gi (C := Cocomma f.functor G.functor)).gc]
    intro x P hP
    rw [GrothendieckTopology.mem_toCoverage_iff]
    cases x with
    | inl b =>
      rcases hP with ⟨S, hS, rfl⟩ | ⟨c, a, R, hR, rfl⟩
      · rw [Sieve.generate_sieve]
        refine B.topology.superset_covering ?_ hS
        exact fun b' u hu ↦ ⟨b', u, 𝟙 (Cocomma.inl b'), hu, (Category.id_comp _).symm⟩
      · rw [Sieve.generate_sieve]
        have h := pullback_inrPushforward_mem_B f G a (𝟙 (G.functor.obj c)) hR
        have hid : (Cocomma.natTrans f.functor G.functor).app c ≫
            (Cocomma.inrFunctor f.functor G.functor).map (𝟙 (G.functor.obj c)) =
            (Cocomma.natTrans f.functor G.functor).app c := Category.comp_id _
        rw [hid] at h
        exact h
    | inr d =>
      obtain ⟨R, hR, rfl⟩ := hP
      rw [Sieve.generate_sieve]
      intro b φ
      obtain ⟨⟨c, a, w⟩, hφ⟩ := Quot.exists_rep (φ : Quot (CocommaRel f.functor G.functor b d))
      rw [← hφ, Cocomma.mk_eq_comp]
      exact pullback_inrPushforward_mem_B f G a w hR
  exact ⟨fun {b T} hT ↦ hle (Cocomma.inl b) hT⟩

private lemma cocommaInlPushforward_mem {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D)
    {b : B.cat} {S : Sieve b} (hS : S ∈ B.topology b)
    {T : Sieve (Cocomma.inl b : Cocomma f.functor G.functor)}
    (hle : ∀ ⦃b' : B.cat⦄ (w : b' ⟶ b), S w → T ((Cocomma.inlFunctor f.functor G.functor).map w)) :
    T ∈ cocommaTopology f G (Cocomma.inl b) := by
  have hgen : S.functorPushforward (Cocomma.inlFunctor f.functor G.functor) ∈
      cocommaTopology f G (Cocomma.inl b) :=
    Coverage.mem_toGrothendieck_sieves_of_superset (cocommaCoverage f G) le_rfl
      (Or.inl ⟨S, hS, rfl⟩)
  refine (cocommaTopology f G).superset_covering ?_ hgen
  rintro z m ⟨b', w, h, hw, rfl⟩
  exact T.downward_closed (hle w hw) h

private def equalizeGenSieve {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) {b : B.cat} {d : D.cat}
    (x₁ x₂ : CocommaGen f.functor G.functor b d) : Sieve b where
  arrows b' w := ∃ (c : C.cat) (a₁ : c ⟶ x₁.mid) (a₂ : c ⟶ x₂.mid) (s : b' ⟶ f.functor.obj c),
    s ≫ f.functor.map a₁ = w ≫ x₁.left ∧
    s ≫ f.functor.map a₂ = w ≫ x₂.left ∧
    G.functor.map a₁ ≫ x₁.right = G.functor.map a₂ ≫ x₂.right
  downward_closed := by
    rintro b' b'' w ⟨c, a₁, a₂, s, h₁, h₂, hG⟩ p
    exact ⟨c, a₁, a₂, p ≫ s, by rw [Category.assoc, h₁, Category.assoc],
      by rw [Category.assoc, h₂, Category.assoc], hG⟩

private lemma equalizeGenSieve_mem {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) {b : B.cat} {d : D.cat}
    {x₁ x₂ : CocommaGen f.functor G.functor b d}
    (heqv : Relation.EqvGen (CocommaRel f.functor G.functor b d) x₁ x₂) :
    equalizeGenSieve f G x₁ x₂ ∈ B.topology b := by
  have := f.isSiteMorphism
  induction heqv with
  | rel p q hrel =>
    cases hrel with
    | step u v w' =>
      exact B.topology.covering_of_eq_top
        (Sieve.id_mem_iff_eq_top.mp ⟨_, 𝟙 _, u, v, by simp, by simp, by simp⟩)
  | refl p =>
    exact B.topology.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨p.mid, 𝟙 p.mid, 𝟙 p.mid, p.left, by simp, by simp, rfl⟩)
  | symm _ _ _ ih =>
    refine B.topology.superset_covering ?_ ih
    rintro _ _ ⟨c, a₁, a₂, s, h₁, h₂, hG⟩; exact ⟨c, a₂, a₁, s, h₂, h₁, hG.symm⟩
  | trans p q r _ _ ih₁ ih₂ =>
    refine B.topology.transitive (B.topology.intersection_covering ih₁ ih₂) _ ?_
    rintro b' w ⟨⟨c, a₁, a₂, s, h₁, h₂, hG₁⟩, ⟨c', a₂', a₃, s', h₂', h₃, hG₂⟩⟩
    refine B.topology.transitive
      (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := B.topology) s s') _ ?_
    rintro b'' p₀ ⟨d₀, q₁, q₂, t, ht₁, ht₂⟩
    have hpar : t ≫ f.functor.map (q₁ ≫ a₂) = t ≫ f.functor.map (q₂ ≫ a₂') := by
      rw [f.functor.map_comp, ← Category.assoc, ht₁, Category.assoc, h₂,
        ← h₂', ← Category.assoc, ← ht₂, Category.assoc, ← f.functor.map_comp]
    refine B.topology.superset_covering ?_
      (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := B.topology) t hpar)
    rintro b''' r₀ ⟨e, k, t', hk, ht'⟩
    refine ⟨e, k ≫ q₁ ≫ a₁, k ≫ q₂ ≫ a₃, t', ?_, ?_, ?_⟩
    · calc
        t' ≫ f.functor.map (k ≫ q₁ ≫ a₁)
          = (t' ≫ f.functor.map k) ≫ f.functor.map q₁ ≫ f.functor.map a₁ := by simp [Category.assoc]
        _ = r₀ ≫ (t ≫ f.functor.map q₁) ≫ f.functor.map a₁ := by rw [ht']; simp [Category.assoc]
        _ = r₀ ≫ p₀ ≫ (s ≫ f.functor.map a₁) := by rw [ht₁]; simp [Category.assoc]
        _ = ((r₀ ≫ p₀) ≫ w) ≫ p.left := by rw [h₁]; simp [Category.assoc]
    · calc
        t' ≫ f.functor.map (k ≫ q₂ ≫ a₃)
          = (t' ≫ f.functor.map k) ≫ f.functor.map q₂ ≫ f.functor.map a₃ := by simp [Category.assoc]
        _ = r₀ ≫ (t ≫ f.functor.map q₂) ≫ f.functor.map a₃ := by rw [ht']; simp [Category.assoc]
        _ = r₀ ≫ p₀ ≫ (s' ≫ f.functor.map a₃) := by rw [ht₂]; simp [Category.assoc]
        _ = ((r₀ ≫ p₀) ≫ w) ≫ r.left := by rw [h₃]; simp [Category.assoc]
    · calc
        G.functor.map (k ≫ q₁ ≫ a₁) ≫ p.right
          = G.functor.map (k ≫ q₁) ≫ G.functor.map a₁ ≫ p.right := by simp [Category.assoc]
        _ = G.functor.map (k ≫ q₁) ≫ G.functor.map a₂ ≫ q.right := by rw [hG₁]
        _ = G.functor.map (k ≫ q₁ ≫ a₂) ≫ q.right := by simp [Category.assoc]
        _ = G.functor.map (k ≫ q₂ ≫ a₂') ≫ q.right := by rw [hk]
        _ = G.functor.map (k ≫ q₂) ≫ G.functor.map a₂' ≫ q.right := by simp [Category.assoc]
        _ = G.functor.map (k ≫ q₂) ≫ G.functor.map a₃ ≫ r.right := by rw [hG₂]
        _ = G.functor.map (k ≫ q₂ ≫ a₃) ≫ r.right := by simp [Category.assoc]

private lemma cocommaInr_coverPreserving {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    CoverPreserving D.topology (cocommaTopology f G) (Cocomma.inrFunctor f.functor G.functor) :=
  ⟨fun hR ↦ Coverage.mem_toGrothendieck_sieves_of_superset (cocommaCoverage f G) le_rfl
    ⟨_, hR, rfl⟩⟩

private lemma cocommaInr_isCoveringFlat {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    (Cocomma.inrFunctor f.functor G.functor).IsCoveringFlat (cocommaTopology f G) := by
  let ι₀ := Cocomma.inlFunctor f.functor G.functor
  let ι₁ := Cocomma.inrFunctor f.functor G.functor
  let η := Cocomma.natTrans f.functor G.functor
  have := f.isSiteMorphism
  refine ⟨?_, ?_, ?_⟩
  · intro x; cases x with
    | inr d =>
      rw [Functor.nonemptyStructuredSieve_obj ι₁ d]; exact (cocommaTopology f G).top_mem _
    | inl b =>
      refine cocommaInlPushforward_mem f G
        (Functor.IsCoveringFlat.nonempty_mem (G := f.functor) (K := B.topology) b) ?_
      rintro b' w ⟨s⟩
      exact ⟨StructuredArrow.mk (Y := G.functor.obj s.right) (ι₀.map s.hom ≫ η.app s.right)⟩
  · intro x d₁ d₂ g₁ g₂; cases x with
    | inr d =>
      exact (cocommaTopology f G).covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp
        ⟨d, (g₁ : d ⟶ d₁), (g₂ : d ⟶ d₂), 𝟙 (Cocomma.inr d), rfl, rfl⟩)
    | inl b =>
      obtain ⟨⟨c₁, u₁, v₁⟩, hg₁⟩ :=
        Quot.exists_rep (g₁ : Quot (CocommaRel f.functor G.functor b d₁))
      obtain ⟨⟨c₂, u₂, v₂⟩, hg₂⟩ :=
        Quot.exists_rep (g₂ : Quot (CocommaRel f.functor G.functor b d₂))
      refine cocommaInlPushforward_mem f G
        (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := B.topology) u₁ u₂) ?_
      rintro b' w ⟨c, a₁, a₂, s, h₁, h₂⟩
      refine ⟨G.functor.obj c, G.functor.map a₁ ≫ v₁, G.functor.map a₂ ≫ v₂,
        ι₀.map s ≫ η.app c, ?_, ?_⟩
      · have hs₁ : ι₀.map s ≫ η.app c ≫ ι₁.map (G.functor.map a₁ ≫ v₁) = ι₀.map w ≫ g₁ := by
          rw [← Cocomma.mk_eq_comp ⟨c, s, G.functor.map a₁ ≫ v₁⟩,
            Quot.sound (CocommaRel.step (f := f.functor) (G := G.functor) a₁ s v₁),
            h₁, ← hg₁, Cocomma.inl_comp_mk]
        simpa [ι₀, ι₁, η, Category.assoc] using hs₁
      · have hs₂ : ι₀.map s ≫ η.app c ≫ ι₁.map (G.functor.map a₂ ≫ v₂) = ι₀.map w ≫ g₂ := by
          rw [← Cocomma.mk_eq_comp ⟨c, s, G.functor.map a₂ ≫ v₂⟩,
            Quot.sound (CocommaRel.step (f := f.functor) (G := G.functor) a₂ s v₂),
            h₂, ← hg₂, Cocomma.inl_comp_mk]
        simpa [ι₀, ι₁, η, Category.assoc] using hs₂
  · intro x d₁ d₂ g α β hαβ; cases x with
    | inr d =>
      exact (cocommaTopology f G).covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp
        ⟨d, (g : d ⟶ d₁), 𝟙 (Cocomma.inr d), hαβ, rfl⟩)
    | inl b =>
      obtain ⟨⟨c₀, u₀, v₀⟩, hg⟩ :=
        Quot.exists_rep (g : Quot (CocommaRel f.functor G.functor b d₁))
      have heq : Quot.mk (CocommaRel f.functor G.functor b d₂) ⟨c₀, u₀, v₀ ≫ α⟩ =
          Quot.mk (CocommaRel f.functor G.functor b d₂) ⟨c₀, u₀, v₀ ≫ β⟩ := by
        rw [← hg] at hαβ; exact hαβ
      have hB := equalizeGenSieve_mem f G (Quot.eqvGen_exact heq)
      have hS_B : (ι₁.coneMapsStructuredSieve g α β).functorPullback ι₀ ∈ B.topology b := by
        refine B.topology.transitive hB _ ?_
        rintro b' w ⟨c, a₁, a₂, s, h₁, h₂, hG⟩
        refine B.topology.superset_covering ?_
          (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := B.topology) s
            (h₁.trans h₂.symm))
        rintro b'' p ⟨e, k, t, hk, ht⟩
        refine ⟨G.functor.obj e, G.functor.map (k ≫ a₁) ≫ v₀, ι₀.map t ≫ η.app e, ?_, ?_⟩
        · calc
            (G.functor.map (k ≫ a₁) ≫ v₀) ≫ α
              = G.functor.map k ≫ (G.functor.map a₁ ≫ v₀ ≫ α) := by simp [Category.assoc]
            _ = G.functor.map k ≫ (G.functor.map a₂ ≫ v₀ ≫ β) := by rw [hG]
            _ = G.functor.map (k ≫ a₂) ≫ v₀ ≫ β := by simp [Category.assoc]
            _ = (G.functor.map (k ≫ a₁) ≫ v₀) ≫ β := by rw [hk]; simp [Category.assoc]
        · have hfac : t ≫ f.functor.map (k ≫ a₁) = (p ≫ w) ≫ u₀ := by
            rw [f.functor.map_comp, ← Category.assoc, ht, Category.assoc, h₁, Category.assoc]
          have hs : ι₀.map t ≫ η.app e ≫ ι₁.map (G.functor.map (k ≫ a₁) ≫ v₀) =
              ι₀.map (p ≫ w) ≫ g := by
            rw [← Cocomma.mk_eq_comp ⟨e, t, G.functor.map (k ≫ a₁) ≫ v₀⟩,
              Quot.sound (CocommaRel.step (f := f.functor) (G := G.functor) (k ≫ a₁) t v₀),
              hfac, ← hg, Cocomma.inl_comp_mk]
          simpa [ι₀, ι₁, η, Category.assoc] using hs
      exact cocommaInlPushforward_mem f G hS_B fun _ _ hw ↦ hw

/-- **Lemma 3.2.5 (part 2)**: The right inclusion `ι₁ : D ⥤ f ↑ G` is a morphism of sites
from `(D, K)` to `(f ↑ G, J_{f, G})`. -/
theorem cocommaInr_isSiteMorphism {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    (Cocomma.inrFunctor f.functor G.functor).IsSiteMorphism D.topology (cocommaTopology f G) := by
  have := cocommaInr_isCoveringFlat f G
  exact Functor.IsSiteMorphism.of_coverPreserving (cocommaInr_coverPreserving f G)

/-- The bundled cocomma site `(f ↑ G, J_{f, G})`. -/
@[expose] def cocommaSite {C B D : SmallSite.{u}} (f : SiteMorphism C B) (G : SiteComorphism C D) :
    SmallSite.{u} := ⟨Cat.of (Cocomma f.functor G.functor), cocommaTopology f G⟩

/-- The vertical comorphism of sites `ι₀ : (B, L) ⟶ (f ↑ G, J_{f, G})`. -/
@[expose] def cocommaInlComorphism {C B D : SmallSite.{u}} (f : SiteMorphism C B)
    (G : SiteComorphism C D) : SiteComorphism B (cocommaSite f G) :=
  ⟨Cocomma.inlFunctor f.functor G.functor, cocommaInl_isCocontinuous f G⟩

/-- The horizontal morphism of sites `ι₁ : (D, K) ⟶ (f ↑ G, J_{f, G})`. -/
@[expose] def cocommaInrMorphism {C B D : SmallSite.{u}} (f : SiteMorphism C B)
    (G : SiteComorphism C D) : SiteMorphism D (cocommaSite f G) :=
  ⟨Cocomma.inrFunctor f.functor G.functor, cocommaInr_isSiteMorphism f G⟩

/-- The cocomma double cell `λ_{f, G}` in `SiteLaxDouble.{u}` (Lemma 3.2.5). -/
@[expose] def cocommaDoubleCell {C B D : SmallSite.{u}} (f : SiteMorphism C B)
    (G : SiteComorphism C D) :
    Sq (D := SiteLaxDouble.{u}) (a := SiteLaxDouble.of C) (b := SiteLaxDouble.of B)
      (a' := SiteLaxDouble.of D) (b' := SiteLaxDouble.of (cocommaSite f G))
      f G (cocommaInlComorphism f G) (cocommaInrMorphism f G) :=
  Cocomma.natTrans f.functor G.functor

/-- Invertibility of the sheaf-level cross-adjoint transformation for the cocomma square. -/
theorem isIso_sheafCrossAdjointFlat_cocomma {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    let _ := f.isSiteMorphism; let _ := (cocommaInrMorphism f G).isSiteMorphism
    IsIso (sheafCrossAdjointFlat (cocommaDoubleCell f G)) := by
  have : IsIso (crossAdjointFlat (cocommaDoubleCell f G)) :=
    isIso_crossAdjointFlat_cocomma f.functor G.functor
  exact isIso_sheafCrossAdjointFlat_of_isIso_crossAdjointFlat (cocommaDoubleCell f G)

/-- Invertible geometric 2-cell in `GTop` induced by the cocomma square. -/
noncomputable def cocommaGeometricIso {C B D : SmallSite.{u}}
    (f : SiteMorphism C B) (G : SiteComorphism C D) :
    (siteMorphismGeometric f).comp (siteComorphismGeometric G) ≅
      (siteComorphismGeometric (cocommaInlComorphism f G)).comp
        (siteMorphismGeometric (cocommaInrMorphism f G)) :=
  let _ := f.isSiteMorphism; let _ := (cocommaInrMorphism f G).isSiteMorphism
  GeometricMorphism.mkIso (@asIso _ _ _ _ (sheafCrossAdjointFlat (cocommaDoubleCell f G))
    (isIso_sheafCrossAdjointFlat_cocomma f G))

end Papers.arxiv_2505_08766
