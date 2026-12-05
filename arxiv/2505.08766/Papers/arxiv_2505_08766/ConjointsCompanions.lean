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
public import Papers.arxiv_2505_08766.LocallyExactSquares
public import Mathlib.CategoryTheory.GuitartExact.Basic
import Mathlib.CategoryTheory.GuitartExact.KanExtension
import Mathlib.CategoryTheory.GuitartExact.Opposite
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Conjoints to Companions and Companions to Conjoints

This module formalizes Section 3.3 of O. Caramello and A. Osmond,
*Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766`),
entirely under standard Lean axioms:

- Characterization of right-adjoint flat functors by equality of induced geometric morphisms
  (`representablyFlat_isRightAdjoint_iff_geomIso`, Corollary 3.3.3).
- Mapping of conjoints to companions under `sheafificationDoubleFunctor`
  (`sheafification_maps_conjoint_to_companion`, Corollary 3.3.4).
- Weak `K`-right adjoints (`WeaklyRightAdjoint`, Definition 3.3.5) and induced geometric
  isomorphisms (`geomIso_of_weaklyRightAdjoint`, Proposition 3.3.6).
- Local geometric morphisms (`shMorphism_isLocal_iff_idSquare_locallyExact`, Proposition 3.3.7)
  and totally connected geometric morphisms
  (`comorphismGeometric_isTotallyConnected_iff_idSquare_locallyExact`, Proposition 3.3.8)
  characterized via local exactness of identity squares.
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Limits StrictDoubleCategory

universe u v

/-! ## Section 3.3: Conjoints to companions, companions to conjoints -/

section ConjointsAndCompanions

private lemma isIso_comp_iff_left {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞}
    (u : X ⟶ Y) (v : Y ⟶ Z) [IsIso v] : IsIso (u ≫ v) ↔ IsIso u :=
  ⟨fun _ ↦ IsIso.of_isIso_comp_right u v, fun _ ↦ inferInstance⟩

private lemma isIso_comp_iff_right {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞}
    (u : X ⟶ Y) (v : Y ⟶ Z) [IsIso u] : IsIso (u ≫ v) ↔ IsIso v :=
  ⟨fun _ ↦ IsIso.of_isIso_comp_left u v, fun _ ↦ inferInstance⟩

private lemma isIso_presheafToSheaf_map_unit {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type u) :
    IsIso ((presheafToSheaf J (Type u)).map
      ((sheafificationAdjunction J (Type u)).unit.app P)) := by
  have hCou : IsIso (sheafificationAdjunction J (Type u)).counit :=
    (sheafificationAdjunction J (Type u)).counit_isIso_of_R_fully_faithful
  have : IsIso ((sheafificationAdjunction J (Type u)).counit.app
      ((presheafToSheaf J (Type u)).obj P)) :=
    (NatTrans.isIso_iff_isIso_app _).mp hCou _
  have htri : (presheafToSheaf J (Type u)).map
        ((sheafificationAdjunction J (Type u)).unit.app P) ≫
      (sheafificationAdjunction J (Type u)).counit.app
        ((presheafToSheaf J (Type u)).obj P) = 𝟙 _ :=
    (sheafificationAdjunction J (Type u)).left_triangle_components P
  have : IsIso ((presheafToSheaf J (Type u)).map
        ((sheafificationAdjunction J (Type u)).unit.app P) ≫
      (sheafificationAdjunction J (Type u)).counit.app
        ((presheafToSheaf J (Type u)).obj P)) := by
    rw [htri]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((sheafificationAdjunction J (Type u)).counit.app _)

/-- A functor `G : D ⥤ C` is left adjoint to `f : C ⥤ D` if and only if `rest G ≅ lext f`. -/
theorem isRightAdjoint_iff_rest_iso_lext {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (G : D ⥤ C) :
    Nonempty (G ⊣ f) ↔ Nonempty (rest G ≅ lext f) := by
  constructor
  · rintro ⟨adj⟩
    let adjRest : rest.{u, u, u} G ⊣ rest.{u, u, u} f :=
      Adjunction.mkOfUnitCounit
        { unit :=
            { app := fun P ↦
                { app := fun c ↦ P.map (adj.counit.app c.unop).op
                  naturality := fun {c₁ c₂} u ↦ by
                    dsimp
                    rw [← P.map_comp, ← P.map_comp]
                    exact congrArg P.map
                      (congrArg Quiver.Hom.op (adj.counit.naturality u.unop).symm) }
              naturality := fun {P Q} α ↦ by
                ext c x
                exact (congrArg (fun g ↦ g x) (α.naturality (adj.counit.app c.unop).op)).symm }
          counit :=
            { app := fun Q ↦
                { app := fun d ↦ Q.map (adj.unit.app d.unop).op
                  naturality := fun {d₁ d₂} u ↦ by
                    dsimp
                    rw [← Q.map_comp, ← Q.map_comp]
                    exact congrArg Q.map
                      (congrArg Quiver.Hom.op (adj.unit.naturality u.unop).symm) }
              naturality := fun {P Q} α ↦ by
                ext d x
                exact (congrArg (fun g ↦ g x) (α.naturality (adj.unit.app d.unop).op)).symm }
          left_triangle := by
            ext P d x
            dsimp
            have h := congrArg (fun m ↦ P.map m.op x) (adj.left_triangle_components d.unop)
            rw [op_comp, P.map_comp, op_id] at h
            simpa using h
          right_triangle := by
            ext Q c x
            dsimp
            have h := congrArg (fun m ↦ Q.map m.op x) (adj.right_triangle_components c.unop)
            rw [op_comp, Q.map_comp, op_id] at h
            simpa using h }
    exact ⟨adjRest.leftAdjointUniq (f.op.lanAdjunction (Type u))⟩
  · rintro ⟨e⟩
    let φIso : ∀ (d : D) (c : C), (G.obj d ⟶ c) ≃ (d ⟶ f.obj c) := fun d c ↦
      ((e.app (yoneda.obj c)).app (op d) ≪≫
        ((lextYonedaIso f).app c).app (op d)).toEquiv
    refine ⟨Adjunction.mkOfHomEquiv
      { homEquiv := φIso
        homEquiv_naturality_left_symm := fun {d' d c} u v ↦ by
          dsimp [φIso]
          have h1 := congrArg (fun g ↦ g v) (((lextYonedaIso f).inv.app c).naturality u.op)
          have h2 := congrArg (fun g ↦ g (((lextYonedaIso f).inv.app c).app (op d) v))
            ((e.inv.app (yoneda.obj c)).naturality u.op)
          dsimp at h1 h2
          exact (h2.symm.trans (congrArg ((e.inv.app (yoneda.obj c)).app (op d')) h1.symm)).symm
        homEquiv_naturality_right := fun {d c c'} u v ↦ by
          dsimp [φIso]
          have h1 := congrArg (fun α : (rest G).obj (yoneda.obj c) ⟶ _ ↦ α.app (op d) u)
            (e.hom.naturality (yoneda.map v))
          have h2 := congrArg (fun α : (lext f).obj (yoneda.obj c) ⟶ _ ↦
              α.app (op d) ((e.hom.app (yoneda.obj c)).app (op d) u))
            ((lextYonedaIso f).hom.naturality v)
          dsimp at h1 h2
          exact (congrArg (((lextYonedaIso f).hom.app c').app (op d)) h1).trans h2 }⟩

/-- Canonical isomorphism `lext (𝟭 C) ≅ 𝟭 (Cᵒᵖ ⥤ Type u)`. -/
private noncomputable def lextIdIso (C : Type u) [SmallCategory C] :
    lext (𝟭 C) ≅ 𝟭 (Cᵒᵖ ⥤ Type u) :=
  ((𝟭 C).op.lanAdjunction (Type u)).leftAdjointUniq Adjunction.id

/-- **Division 3.3.2**: A functor `f : C ⥤ D` is right adjoint to `G : D ⥤ C` if and only if
there exists a 2-cell `ε : f ⋙ G ⟶ 𝟭 C` whose square `(top := f, left := 𝟭 C, right := G,
bottom := 𝟭 C)` is exact. -/
theorem isRightAdjoint_iff_exists_exactSquare {C D : Type u} [SmallCategory C] [SmallCategory D]
    (f : C ⥤ D) (G : D ⥤ C) :
    Nonempty (G ⊣ f) ↔
      ∃ ε : f ⋙ G ⟶ 𝟭 C ⋙ 𝟭 C, IsExactSquare (f := f) (g := 𝟭 C) (k := G) (h := 𝟭 C) ε := by
  constructor
  · rintro ⟨adj⟩
    refine ⟨adj.counit, ?_⟩
    rw [isExactSquare_iff_guitartExact, TwoSquare.guitartExact_iff_isConnected_rightwards]
    intro d c u
    let t₀ : (TwoSquare.mk f (𝟭 C) G (𝟭 C) adj.counit).StructuredArrowRightwards u :=
      TwoSquare.StructuredArrowRightwards.mk _ u c (adj.homEquiv d c u) (𝟙 c) (by
        have hnat := adj.counit.naturality u
        dsimp [TwoSquare.mk] at hnat ⊢
        rw [Category.comp_id, adj.homEquiv_apply, G.map_comp, Category.assoc,
          hnat, ← Category.assoc, adj.left_triangle_components, Category.id_comp])
    have hTerm : ∀ x : (TwoSquare.mk f (𝟭 C) G (𝟭 C) adj.counit).StructuredArrowRightwards u,
        Nonempty (x ⟶ t₀) := fun x ↦ by
      obtain ⟨a, s, t, hst, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective x
      refine ⟨StructuredArrow.homMk (CostructuredArrow.homMk t (by simp [t₀])) ?_⟩
      ext
      have hnat := adj.unit.naturality s
      dsimp [t₀, TwoSquare.mk] at hst hnat ⊢
      rw [← hst, adj.homEquiv_apply, f.map_comp, f.map_comp,
        ← Category.assoc (adj.unit.app d), ← hnat, Category.assoc,
        ← Category.assoc (adj.unit.app (f.obj a)), adj.right_triangle_components]
      simp
    have : Nonempty ((TwoSquare.mk f (𝟭 C) G (𝟭 C) adj.counit).StructuredArrowRightwards u) :=
      ⟨t₀⟩
    exact zigzag_isConnected (fun x y ↦
      (Zigzag.of_hom (hTerm x).some).trans (Zigzag.of_inv (hTerm y).some))
  · rintro ⟨ε, hExact⟩
    have : IsIso (crossAdjointFlat (f := f) (g := 𝟭 C) (k := G) (h := 𝟭 C) ε) := hExact
    have hIso : rest G ≅ lext f :=
      (Functor.leftUnitor (rest G)).symm ≪≫
        Functor.isoWhiskerRight (lextIdIso C).symm (rest G) ≪≫
        (asIso (crossAdjointFlat (f := f) (g := 𝟭 C) (k := G) (h := 𝟭 C) ε)).symm
    exact (isRightAdjoint_iff_rest_iso_lext f G).mpr ⟨hIso⟩

/-- Any functor between categories equipped with the trivial topology `⊥` is a comorphism of
sites. -/
theorem isCocontinuous_bot {C D : Type u} [SmallCategory C] [SmallCategory D] (G : D ⥤ C) :
    G.IsCocontinuous (⊥ : GrothendieckTopology D) (⊥ : GrothendieckTopology C) := by
  refine ⟨fun {U S} hS ↦ ?_⟩
  have htop : S = ⊤ := hS
  subst htop
  rw [Sieve.functorPullback_top]
  exact rfl

/-- Any representably flat functor between categories equipped with the trivial topology `⊥` is a
morphism of sites. -/
theorem isSiteMorphism_bot_of_representablyFlat {C D : Type u}
    [SmallCategory C] [SmallCategory D] (f : C ⥤ D) [RepresentablyFlat f] :
    f.IsSiteMorphism (⊥ : GrothendieckTopology C) (⊥ : GrothendieckTopology D) := by
  have : f.IsCoveringFlat (⊥ : GrothendieckTopology D) :=
    (Functor.isCoveringFlat_bot_iff_representablyFlat f).mpr inferInstance
  refine Functor.IsSiteMorphism.of_coverPreserving ⟨fun {U S} hS ↦ ?_⟩
  have htop : S = ⊤ := hS
  subst htop
  change Sieve.functorPushforward f ⊤ = ⊤
  ext Y g
  simp only [Sieve.top_apply, iff_true]
  exact ⟨U, 𝟙 U, g, trivial, by simp⟩

/-- For the trivial topology `⊥`, `presheafToSheaf ⊥ (Type u)` is quasi-inverse to
`sheafToPresheaf ⊥ (Type u)`. -/
private noncomputable def presheafToSheafBotIso (C : Type u) [SmallCategory C] :
    presheafToSheaf (⊥ : GrothendieckTopology C) (Type u) ≅
      (sheafBotEquivalence (C := C) (A := Type u)).inverse :=
  (sheafificationAdjunction (⊥ : GrothendieckTopology C) (Type u)).leftAdjointUniq
    (sheafBotEquivalence (C := C) (A := Type u)).symm.toAdjunction

/-- **Corollary 3.3.3**: Let `f : C ⥤ D` be a representably flat functor between small categories
(equipped with trivial topologies `⊥`) and `G : D ⥤ C` any functor. Then `G` is left adjoint to `f`
if and only if `G` and `f` induce isomorphic geometric morphisms `C_G ≅ Sh(f)` between presheaf
topoi. -/
theorem representablyFlat_isRightAdjoint_iff_geomIso {C D : Type u}
    [SmallCategory C] [SmallCategory D] (f : C ⥤ D) [RepresentablyFlat f] (G : D ⥤ C) :
    let SC : SmallSite.{u} := ⟨Cat.of C, ⊥⟩
    let SD : SmallSite.{u} := ⟨Cat.of D, ⊥⟩
    let fM : SiteMorphism SC SD := ⟨f, isSiteMorphism_bot_of_representablyFlat f⟩
    let GC : SiteComorphism SD SC := ⟨G, isCocontinuous_bot G⟩
    Nonempty (G ⊣ f) ↔ Nonempty (siteComorphismGeometric GC ≅ siteMorphismGeometric fM) := by
  intro SC SD fM GC
  let _ := fM.isSiteMorphism
  let _ := GC.isCocontinuous
  rw [isRightAdjoint_iff_rest_iso_lext]
  let eC := sheafBotEquivalence (C := C) (A := Type u)
  let eD := sheafBotEquivalence (C := D) (A := Type u)
  have hInvG : (siteComorphismGeometric GC).inverseImage ≅
      eC.functor ⋙ rest G ⋙ eD.inverse :=
    Functor.isoWhiskerLeft (eC.functor ⋙ rest G) (presheafToSheafBotIso D)
  have hInvf : (siteMorphismGeometric fM).inverseImage ≅
      eC.functor ⋙ lext f ⋙ eD.inverse :=
    shMorphism_inverseImage_iso f ⊥ ⊥ ≪≫
      Functor.isoWhiskerLeft (eC.functor ⋙ lext f) (presheafToSheafBotIso D)
  constructor
  · rintro ⟨e⟩
    let isoInv : (siteComorphismGeometric GC).inverseImage ≅
        (siteMorphismGeometric fM).inverseImage :=
      hInvG ≪≫ Functor.isoWhiskerLeft eC.functor (Functor.isoWhiskerRight e eD.inverse) ≪≫
        hInvf.symm
    exact ⟨GeometricMorphism.mkIso isoInv⟩
  · rintro ⟨isoG⟩
    let isoInv : (siteComorphismGeometric GC).inverseImage ≅
        (siteMorphismGeometric fM).inverseImage :=
      ⟨isoG.hom.app, isoG.inv.app, congrArg GeometricTrans.app isoG.hom_inv_id,
        congrArg GeometricTrans.app isoG.inv_hom_id⟩
    let isoMid : eC.functor ⋙ rest G ⋙ eD.inverse ≅ eC.functor ⋙ lext f ⋙ eD.inverse :=
      hInvG.symm ≪≫ isoInv ≪≫ hInvf
    let e : rest G ≅ lext f :=
      (Functor.leftUnitor (rest G)).symm ≪≫
        Functor.isoWhiskerRight eC.counitIso.symm (rest G) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft eC.inverse
          ((Functor.rightUnitor _).symm ≪≫
            Functor.isoWhiskerLeft (eC.functor ⋙ rest G) eD.counitIso.symm ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight isoMid eD.functor ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (eC.functor ⋙ lext f) eD.counitIso ≪≫
            Functor.rightUnitor _) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight eC.counitIso (lext f) ≪≫
        Functor.leftUnitor (lext f)
    exact ⟨e⟩

/-- **Corollary 3.3.4**: The sheafification pseudo double functor `sheafificationDoubleFunctor`
sends every conjoint pair `(f, G)` in `SiteLaxDouble` to a companion pair in
`GTopQuintetDouble`. -/
noncomputable def sheafification_maps_conjoint_to_companion
    {A B : SiteLaxDouble.{u}} {f : Pro A B} {G : B ⟶ A}
    (C : DoubleConjoint f G) :
    DoubleCompanion (D := GTopQuintetDouble.{u})
      (a := sheafificationDoubleFunctor.obj (HorOpDouble.mk B))
      (b := sheafificationDoubleFunctor.obj (HorOpDouble.mk A))
      (siteMorphismGeometric f) (siteComorphismGeometric G) :=
  sheafificationDoubleFunctor.mapHorOpConjointToCompanion C

/-- **Definition 3.3.5**: A morphism of sites `f : C ⟶ D` is *weakly `D.topology`-right adjoint*
to a comorphism of sites `G : D ⟶ C` if there exists a natural transformation
`ε : f.functor ⋙ G.functor ⟶ 𝟙 C.cat` whose square `(top := f, left := id_C, right := G,
bottom := id_C)` is locally exact. -/
@[expose]
def WeaklyRightAdjoint {C D : SmallSite.{u}}
    (f : SiteMorphism C D) (G : SiteComorphism D C) : Prop :=
  ∃ ε : f.functor ⋙ G.functor ⟶
      (SiteComorphism.id C).functor ⋙ (SiteMorphism.id C).functor,
    IsLocallyExactSquare (f := f) (G := SiteComorphism.id C) (K := G)
      (h := SiteMorphism.id C) ε

theorem weaklyRightAdjoint_def {C D : SmallSite.{u}}
    (f : SiteMorphism C D) (G : SiteComorphism D C) :
    WeaklyRightAdjoint f G =
      (∃ ε : f.functor ⋙ G.functor ⟶
          (SiteComorphism.id C).functor ⋙ (SiteMorphism.id C).functor,
        IsLocallyExactSquare (f := f) (G := SiteComorphism.id C) (K := G)
          (h := SiteMorphism.id C) ε) := rfl

@[simp] theorem weaklyRightAdjoint_iff {C D : SmallSite.{u}}
    (f : SiteMorphism C D) (G : SiteComorphism D C) :
    WeaklyRightAdjoint f G ↔
      ∃ ε : f.functor ⋙ G.functor ⟶
          (SiteComorphism.id C).functor ⋙ (SiteMorphism.id C).functor,
        IsLocallyExactSquare (f := f) (G := SiteComorphism.id C) (K := G)
          (h := SiteMorphism.id C) ε := Iff.rfl

/-- Canonical isomorphism `(siteComorphismGeometric (SiteComorphism.id C)).inverseImage ≅ 𝟭 _`. -/
private noncomputable def siteComorphismIdInverseImageIso (C : SmallSite.{u}) :
    (siteComorphismGeometric (SiteComorphism.id C)).inverseImage ≅
      𝟭 (Sheaf C.topology (Type u)) :=
  @asIso _ _ _ _ (sheafificationAdjunction C.topology (Type u)).counit
    (sheafificationAdjunction C.topology (Type u)).counit_isIso_of_R_fully_faithful

/-- Canonical isomorphism `(siteMorphismGeometric (SiteMorphism.id C)).inverseImage ≅ 𝟭 _`. -/
private noncomputable def siteMorphismIdInverseImageIso (C : SmallSite.{u}) :
    (siteMorphismGeometric (SiteMorphism.id C)).inverseImage ≅
      𝟭 (Sheaf C.topology (Type u)) :=
  let _ := (SiteMorphism.id C).isSiteMorphism
  ((SiteMorphism.id C).functor.sheafAdjunctionContinuous (Type u) C.topology
    C.topology).leftAdjointUniq Adjunction.id

/-- **Proposition 3.3.6**: If a morphism of sites `f : C ⟶ D` is weakly `D.topology`-right adjoint
to a comorphism of sites `G : D ⟶ C`, then `f` and `G` induce isomorphic geometric morphisms
`Sh(f) ≅ C_G`. -/
theorem geomIso_of_weaklyRightAdjoint {C D : SmallSite.{u}}
    (f : SiteMorphism C D) (G : SiteComorphism D C) (hW : WeaklyRightAdjoint f G) :
    Nonempty (siteMorphismGeometric f ≅ siteComorphismGeometric G) := by
  let _ := f.isSiteMorphism
  let _ := (SiteMorphism.id C).isSiteMorphism
  obtain ⟨ε, hLoc⟩ := hW
  let isoInv : (siteMorphismGeometric f).inverseImage ≅
      (siteComorphismGeometric G).inverseImage :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (siteComorphismIdInverseImageIso C).symm _ ≪≫
      @asIso _ _ _ _ (sheafCrossAdjointFlat (f := f) (G := SiteComorphism.id C) (K := G)
        (h := SiteMorphism.id C) ε) hLoc ≪≫
      Functor.isoWhiskerRight (siteMorphismIdInverseImageIso C) _ ≪≫
      Functor.leftUnitor _
  exact ⟨GeometricMorphism.mkIso isoInv⟩

/-- For the identity square `(top := 𝟭 C, left := 𝟭 C, right := f, bottom := f, φ := 𝟙 f)`,
`crossAdjointFlat (𝟙 f)` agrees with `f.op.lanUnit` up to `lext (𝟭 C) ≅ 𝟭 _`. -/
private lemma crossAdjointFlat_id_right_eq_lanUnit {C D : Type u}
    [SmallCategory C] [SmallCategory D] (f : C ⥤ D) (P : Cᵒᵖ ⥤ Type u) :
    (lextIdIso C).inv.app P ≫
        (crossAdjointFlat (f := 𝟭 C) (g := 𝟭 C) (k := f) (h := f) (𝟙 f)).app P =
      f.op.lanUnit.app P := by
  have huniv := (crossAdjointFlat_universal (f := 𝟭 C) (g := 𝟭 C) (k := f) (h := f) (𝟙 f) P
    ((crossAdjointFlat (f := 𝟭 C) (g := 𝟭 C) (k := f) (h := f) (𝟙 f)).app P)).mp rfl
  have hunit : (lextIdIso C).inv.app P = ((𝟭 C).op.lanAdjunction (Type u)).unit.app P := by
    have h := Adjunction.id.unit_leftAdjointUniq_hom_app ((𝟭 C).op.lanAdjunction (Type u)) P
    change (Adjunction.id.leftAdjointUniq ((𝟭 C).op.lanAdjunction (Type u))).hom.app P = _
    simpa [Functor.lanAdjunction_unit] using h
  rw [hunit]
  apply NatTrans.ext; funext X
  have hX := congr_app huniv X
  rw [NatTrans.comp_app, Functor.lanAdjunction_unit,
    show ((𝟭 C).op.lanUnit.app P).app X = ((𝟭 C).op.lanUnit.app ((𝟭 C).op ⋙ P)).app X from rfl]
  simpa [Functor.LeftExtension.compTwoSquare] using hX

/-- For the identity square `(top := f, left := f, right := 𝟭 D, bottom := 𝟭 D, φ := 𝟙 f)`,
`crossAdjointFlat (𝟙 f)` agrees with `(f.op.lanAdjunction (Type u)).counit` up to
`lext (𝟭 D) ≅ 𝟭 _`. -/
private lemma crossAdjointFlat_id_left_eq_lanCounit {C D : Type u}
    [SmallCategory C] [SmallCategory D] (f : C ⥤ D) (Q : Dᵒᵖ ⥤ Type u) :
    (crossAdjointFlat (f := f) (g := f) (k := 𝟭 D) (h := 𝟭 D) (𝟙 f)).app Q ≫
        (lextIdIso D).hom.app Q =
      (f.op.lanAdjunction (Type u)).counit.app Q := by
  apply ((f.op.lanAdjunction (Type u)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
    ← Category.assoc]
  have huniv := (crossAdjointFlat_universal (f := f) (g := f) (k := 𝟭 D) (h := 𝟭 D) (𝟙 f) Q
    ((crossAdjointFlat (f := f) (g := f) (k := 𝟭 D) (h := 𝟭 D) (𝟙 f)).app Q)).mp rfl
  have hL : (f.op.lanAdjunction (Type u)).unit.app ((rest f).obj Q) ≫
      (rest f).map ((crossAdjointFlat (f := f) (g := f) (k := 𝟭 D) (h := 𝟭 D) (𝟙 f)).app Q) =
      (rest f).map ((𝟭 D).op.lanUnit.app Q) := by
    apply NatTrans.ext; funext X
    have hX := congr_app huniv X
    simpa [Functor.LeftExtension.compTwoSquare, Functor.lanAdjunction_unit] using hX
  rw [hL, ← CategoryTheory.Functor.map_comp]
  have hunit : (𝟭 D).op.lanUnit.app Q ≫ (lextIdIso D).hom.app Q = 𝟙 Q := by
    have h := ((𝟭 D).op.lanAdjunction (Type u)).unit_leftAdjointUniq_hom_app Adjunction.id Q
    apply NatTrans.ext; funext X
    have hX := congr_app h X
    simpa [lextIdIso, Functor.lanAdjunction_unit] using hX
  rw [hunit]
  exact ((rest f).map_id Q).trans ((f.op.lanAdjunction (Type u)).right_triangle_components Q).symm

/-- **Proposition 3.3.7**: Suppose `f : C.cat ⥤ D.cat` is both a morphism and a comorphism of
sites. Then the geometric morphism `Sh(f)` is local if and only if the identity square
`(top := id_C, left := id_C, right := f, bottom := f, φ := 𝟙 f)` is `C.topology`-locally exact. -/
theorem shMorphism_isLocal_iff_idSquare_locallyExact {C D : SmallSite.{u}}
    (f : C.cat ⥤ D.cat)
    (hf : f.IsSiteMorphism C.topology D.topology)
    (hG : f.IsCocontinuous C.topology D.topology) :
    (siteMorphismGeometric (⟨f, hf⟩ : SiteMorphism C D)).IsLocal ↔
      IsLocallyExactSquare
        (f := SiteMorphism.id C) (G := SiteComorphism.id C)
        (K := (⟨f, hG⟩ : SiteComorphism C D)) (h := (⟨f, hf⟩ : SiteMorphism C D))
        (𝟙 f) := by
  let fM : SiteMorphism C D := ⟨f, hf⟩
  let fC : SiteComorphism C D := ⟨f, hG⟩
  let _ := fM.isSiteMorphism
  let _ := fC.isCocontinuous
  have hDirLeft : (siteMorphismGeometric fM).directImage.IsLeftAdjoint := by
    have e : f.sheafPushforwardContinuous (Type u) C.topology D.topology ≅
        f.sheafPullbackCocontinuous (Type u) C.topology D.topology :=
      (f.sheafPullbackCocontinuousIsoPushforwardContinuous (Type u) C.topology D.topology).symm
    exact ((f.sheafAdjunctionPullbackCocontinuous (Type u) C.topology D.topology).ofNatIsoLeft
      e.symm).isLeftAdjoint
  rw [GeometricMorphism.isLocal_iff, and_iff_right hDirLeft]
  have hLocIff := isLocallyExactSquare_iff_forall_isIso_sheafify_crossAdjointFlat
    (f := SiteMorphism.id C) (G := SiteComorphism.id C) (K := fC) (h := fM) (𝟙 f)
  rw [hLocIff]
  let shifyC := sheafificationAdjunction C.topology (Type u)
  let shifyD := sheafificationAdjunction D.topology (Type u)
  let shAdjF := f.sheafAdjunctionContinuous (Type u) C.topology D.topology
  let adjSh := shifyC.comp shAdjF
  let adjPsh := (f.op.lanAdjunction (Type u)).comp shifyD
  let β := adjPsh.leftAdjointUniq adjSh
  have hP_iff : ∀ P : C.catᵒᵖ ⥤ Type u,
      IsIso ((presheafToSheaf C.topology (Type u)).map
          ((crossAdjointFlat (f := 𝟭 C.cat) (g := 𝟭 C.cat) (k := f) (h := f) (𝟙 f)).app P)) ↔
        IsIso (shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)) := fun P ↦ by
    have h1 : IsIso ((presheafToSheaf C.topology (Type u)).map
          ((crossAdjointFlat (f := 𝟭 C.cat) (g := 𝟭 C.cat) (k := f) (h := f) (𝟙 f)).app P)) ↔
        IsIso ((presheafToSheaf C.topology (Type u)).map (f.op.lanUnit.app P)) := by
      have hEq := congrArg (presheafToSheaf C.topology (Type u)).map
        (crossAdjointFlat_id_right_eq_lanUnit f P)
      rw [CategoryTheory.Functor.map_comp] at hEq
      have : IsIso ((presheafToSheaf C.topology (Type u)).map ((lextIdIso C.cat).inv.app P)) :=
        inferInstance
      rw [← hEq, isIso_comp_iff_right]
    have h2 : IsIso ((presheafToSheaf C.topology (Type u)).map (f.op.lanUnit.app P)) ↔
        IsIso ((presheafToSheaf C.topology (Type u)).map (adjPsh.unit.app P)) := by
      have hEq : (presheafToSheaf C.topology (Type u)).map (adjPsh.unit.app P) =
          (presheafToSheaf C.topology (Type u)).map (f.op.lanUnit.app P) ≫
            (sheafPullbackCocontinuousPresheafIso fC).hom.app ((lext f).obj P) := by
        rw [sheafPullbackCocontinuousPresheafIso_hom_app]
        exact (presheafToSheaf C.topology (Type u)).map_comp _ _
      have : IsIso ((sheafPullbackCocontinuousPresheafIso fC).hom.app ((lext f).obj P)) :=
        inferInstanceAs (IsIso ((sheafPullbackCocontinuousPresheafIso fC).app _).hom)
      rw [hEq]
      exact (isIso_comp_iff_left ((presheafToSheaf C.topology (Type u)).map (f.op.lanUnit.app P))
        ((sheafPullbackCocontinuousPresheafIso fC).hom.app ((lext f).obj P))).symm
    have h3 : IsIso ((presheafToSheaf C.topology (Type u)).map (adjPsh.unit.app P)) ↔
        IsIso ((presheafToSheaf C.topology (Type u)).map (adjSh.unit.app P)) := by
      have hEq : (presheafToSheaf C.topology (Type u)).map (adjSh.unit.app P) =
          (presheafToSheaf C.topology (Type u)).map (adjPsh.unit.app P) ≫
            (presheafToSheaf C.topology (Type u)).map ((rest f).map (β.hom.app P).hom) := by
        rw [← CategoryTheory.Functor.map_comp]
        exact congrArg (presheafToSheaf C.topology (Type u)).map
          (adjPsh.unit_leftAdjointUniq_hom_app adjSh P).symm
      have : IsIso (β.hom.app P).hom :=
        inferInstanceAs (IsIso ((sheafToPresheaf D.topology (Type u)).map (β.hom.app P)))
      have : IsIso ((rest f).map (β.hom.app P).hom) := inferInstance
      have : IsIso ((presheafToSheaf C.topology (Type u)).map ((rest f).map (β.hom.app P).hom)) :=
        inferInstance
      rw [hEq]
      exact (isIso_comp_iff_left ((presheafToSheaf C.topology (Type u)).map (adjPsh.unit.app P))
        ((presheafToSheaf C.topology (Type u)).map ((rest f).map (β.hom.app P).hom))).symm
    have h4 : IsIso ((presheafToSheaf C.topology (Type u)).map (adjSh.unit.app P)) ↔
        IsIso (shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)) := by
      have hEq : (presheafToSheaf C.topology (Type u)).map (adjSh.unit.app P) =
          (presheafToSheaf C.topology (Type u)).map (shifyC.unit.app P) ≫
            (presheafToSheaf C.topology (Type u)).map
              ((shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)).hom) := by
        rw [← CategoryTheory.Functor.map_comp]
        rfl
      have hCouIso : IsIso shifyC.counit := shifyC.counit_isIso_of_R_fully_faithful
      have : IsIso (shifyC.counit.app ((presheafToSheaf C.topology (Type u)).obj P)) :=
        (NatTrans.isIso_iff_isIso_app _).mp hCouIso _
      have : IsIso (shifyC.counit.app
          ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj
            ((f.sheafPullback (Type u) C.topology D.topology).obj
              ((presheafToSheaf C.topology (Type u)).obj P)))) :=
        (NatTrans.isIso_iff_isIso_app _).mp hCouIso _
      have : IsIso ((presheafToSheaf C.topology (Type u)).map (shifyC.unit.app P)) :=
        isIso_presheafToSheaf_map_unit C.topology P
      have hnat' : (presheafToSheaf C.topology (Type u)).map
            ((shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)).hom) ≫
          shifyC.counit.app
            ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj
              ((f.sheafPullback (Type u) C.topology D.topology).obj
                ((presheafToSheaf C.topology (Type u)).obj P))) =
          shifyC.counit.app ((presheafToSheaf C.topology (Type u)).obj P) ≫
            shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P) :=
        shifyC.counit.naturality
          (shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P))
      rw [hEq, isIso_comp_iff_right]
      calc
        IsIso ((presheafToSheaf C.topology (Type u)).map
            ((shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)).hom))
            ↔ IsIso ((presheafToSheaf C.topology (Type u)).map
                  ((shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)).hom) ≫
                shifyC.counit.app
                  ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj
                    ((f.sheafPullback (Type u) C.topology D.topology).obj
                      ((presheafToSheaf C.topology (Type u)).obj P)))) :=
              (isIso_comp_iff_left _ _).symm
        _ ↔ IsIso (shifyC.counit.app ((presheafToSheaf C.topology (Type u)).obj P) ≫
              shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)) := by rw [hnat']
        _ ↔ IsIso (shAdjF.unit.app ((presheafToSheaf C.topology (Type u)).obj P)) :=
              isIso_comp_iff_right _ _
    exact h1.trans (h2.trans (h3.trans h4))
  constructor
  · intro hIso P
    have : IsIso shAdjF.unit := hIso
    exact (hP_iff P).mpr ((NatTrans.isIso_iff_isIso_app shAdjF.unit).mp inferInstance _)
  · intro hAll
    change IsIso shAdjF.unit
    rw [isIso_iff_isIso_whiskerLeft_presheafToSheaf C.topology, NatTrans.isIso_iff_isIso_app]
    intro P
    exact (hP_iff P).mp (hAll P)

/-- **Proposition 3.3.8**: Suppose `f : C.cat ⥤ D.cat` is both a morphism and a comorphism of
sites. Then the geometric morphism `C_f` is totally connected if and only if the identity square
`(top := f, left := f, right := id_D, bottom := id_D, φ := 𝟙 f)` is `D.topology`-locally exact. -/
theorem comorphismGeometric_isTotallyConnected_iff_idSquare_locallyExact {C D : SmallSite.{u}}
    (f : C.cat ⥤ D.cat)
    (hf : f.IsSiteMorphism C.topology D.topology)
    (hG : f.IsCocontinuous C.topology D.topology) :
    (siteComorphismGeometric (⟨f, hG⟩ : SiteComorphism C D)).IsTotallyConnected ↔
      IsLocallyExactSquare
        (f := (⟨f, hf⟩ : SiteMorphism C D)) (G := (⟨f, hG⟩ : SiteComorphism C D))
        (K := SiteComorphism.id D) (h := SiteMorphism.id D)
        (𝟙 f) := by
  let fM : SiteMorphism C D := ⟨f, hf⟩
  let fC : SiteComorphism C D := ⟨f, hG⟩
  let _ := fM.isSiteMorphism
  let _ := fC.isCocontinuous
  let shifyC := sheafificationAdjunction C.topology (Type u)
  let shifyD := sheafificationAdjunction D.topology (Type u)
  let shAdjF := f.sheafAdjunctionContinuous (Type u) C.topology D.topology
  let ePush : f.sheafPullbackCocontinuous (Type u) C.topology D.topology ≅
      f.sheafPushforwardContinuous (Type u) C.topology D.topology :=
    f.sheafPullbackCocontinuousIsoPushforwardContinuous (Type u) C.topology D.topology
  have hTC_iff : (siteComorphismGeometric fC).IsTotallyConnected ↔ IsIso shAdjF.counit := by
    rw [GeometricMorphism.isTotallyConnected_iff_exists_counit_iso]
    constructor
    · rintro ⟨L, adjL, _, hIsoCounit⟩
      have : IsIso adjL.counit := hIsoCounit
      have hFF_coc : (f.sheafPullbackCocontinuous (Type u) C.topology D.topology).FullyFaithful :=
        adjL.fullyFaithfulROfIsIsoCounit
      have hFF_push : (f.sheafPushforwardContinuous (Type u) C.topology D.topology).FullyFaithful :=
        hFF_coc.ofIso ePush
      have := hFF_push.full
      have := hFF_push.faithful
      exact shAdjF.counit_isIso_of_R_fully_faithful
    · intro hIsoCounit
      have : IsIso shAdjF.counit := hIsoCounit
      let adjL : f.sheafPullback (Type u) C.topology D.topology ⊣
          f.sheafPullbackCocontinuous (Type u) C.topology D.topology :=
        shAdjF.ofNatIsoRight ePush.symm
      have hFF_push : (f.sheafPushforwardContinuous (Type u) C.topology D.topology).FullyFaithful :=
        shAdjF.fullyFaithfulROfIsIsoCounit
      have hFF_coc : (f.sheafPullbackCocontinuous (Type u) C.topology D.topology).FullyFaithful :=
        hFF_push.ofIso ePush.symm
      have := hFF_coc.full
      have := hFF_coc.faithful
      exact ⟨f.sheafPullback (Type u) C.topology D.topology, adjL,
        f.sheafPullback_preservesFiniteLimits_of_isCoveringFlat C.topology D.topology,
        adjL.counit_isIso_of_R_fully_faithful⟩
  have hLocIff := isLocallyExactSquare_iff_forall_isIso_sheafify_crossAdjointFlat
    (f := fM) (G := fC) (K := SiteComorphism.id D) (h := SiteMorphism.id D) (𝟙 f)
  rw [hTC_iff, hLocIff]
  let adjSh := shifyC.comp shAdjF
  let adjPsh := (f.op.lanAdjunction (Type u)).comp shifyD
  let β := adjPsh.leftAdjointUniq adjSh
  have hCouC : IsIso shifyC.counit := shifyC.counit_isIso_of_R_fully_faithful
  have hCouD : IsIso shifyD.counit := shifyD.counit_isIso_of_R_fully_faithful
  have hQ_iff : ∀ Q : D.catᵒᵖ ⥤ Type u,
      IsIso ((presheafToSheaf D.topology (Type u)).map
          ((crossAdjointFlat (f := f) (g := f) (k := 𝟭 D.cat) (h := 𝟭 D.cat) (𝟙 f)).app Q)) ↔
        IsIso (shAdjF.counit.app ((presheafToSheaf D.topology (Type u)).obj Q)) := fun Q ↦ by
    have h1 : IsIso ((presheafToSheaf D.topology (Type u)).map
          ((crossAdjointFlat (f := f) (g := f) (k := 𝟭 D.cat) (h := 𝟭 D.cat) (𝟙 f)).app Q)) ↔
        IsIso ((presheafToSheaf D.topology (Type u)).map
          ((f.op.lanAdjunction (Type u)).counit.app Q)) := by
      have hEq := congrArg (presheafToSheaf D.topology (Type u)).map
        (crossAdjointFlat_id_left_eq_lanCounit f Q)
      rw [CategoryTheory.Functor.map_comp] at hEq
      have : IsIso ((presheafToSheaf D.topology (Type u)).map ((lextIdIso D.cat).hom.app Q)) :=
        inferInstance
      rw [← hEq, isIso_comp_iff_left]
    let aDQ := (presheafToSheaf D.topology (Type u)).obj Q
    have h2 : IsIso ((presheafToSheaf D.topology (Type u)).map
          ((f.op.lanAdjunction (Type u)).counit.app Q)) ↔
        IsIso ((presheafToSheaf D.topology (Type u)).map
          ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj)) := by
      have hnat := congrArg (presheafToSheaf D.topology (Type u)).map
        ((f.op.lanAdjunction (Type u)).counit.naturality (shifyD.unit.app Q))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hnat
      dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hnat
      have : IsIso (shifyD.counit.app aDQ) := (NatTrans.isIso_iff_isIso_app _).mp hCouD _
      have : IsIso ((presheafToSheaf D.topology (Type u)).map (shifyD.unit.app Q)) :=
        isIso_presheafToSheaf_map_unit D.topology Q
      have : IsIso ((presheafToSheaf D.topology (Type u)).map
          ((lext f).map ((rest f).map (shifyD.unit.app Q)))) := by
        have hnatP := (sheafPullbackPresheafIso fM).hom.naturality
          ((rest f).map (shifyD.unit.app Q))
        dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hnatP
        have : IsIso ((presheafToSheaf C.topology (Type u)).map
            ((rest f).map (shifyD.unit.app Q))) := by
          rw [← sheafPullbackCocontinuousPresheafIso_hom_app fC Q]
          exact inferInstanceAs (IsIso ((sheafPullbackCocontinuousPresheafIso fC).app Q).hom)
        have : IsIso ((sheafPullbackPresheafIso fM).hom.app ((rest f).obj Q)) :=
          inferInstanceAs (IsIso ((sheafPullbackPresheafIso fM).app _).hom)
        have : IsIso ((sheafPullbackPresheafIso fM).hom.app ((rest f).obj aDQ.obj)) :=
          inferInstanceAs (IsIso ((sheafPullbackPresheafIso fM).app _).hom)
        have hIsoLHS : IsIso ((sheafPullbackPresheafIso fM).hom.app ((rest f).obj Q) ≫
            (presheafToSheaf D.topology (Type u)).map
              ((lext f).map ((rest f).map (shifyD.unit.app Q)))) := by
          change IsIso ((sheafPullbackPresheafIso fM).hom.app ((rest f).obj Q) ≫
            (presheafToSheaf D.topology (Type u)).map
              ((lext fM.functor).map ((rest f).map (shifyD.unit.app Q))))
          rw [← hnatP]; infer_instance
        exact IsIso.of_isIso_comp_left ((sheafPullbackPresheafIso fM).hom.app ((rest f).obj Q)) _
      calc
        IsIso ((presheafToSheaf D.topology (Type u)).map
            ((f.op.lanAdjunction (Type u)).counit.app Q))
            ↔ IsIso ((presheafToSheaf D.topology (Type u)).map
                ((f.op.lanAdjunction (Type u)).counit.app Q) ≫
                (presheafToSheaf D.topology (Type u)).map (shifyD.unit.app Q)) :=
              (isIso_comp_iff_left _ _).symm
        _ ↔ IsIso ((presheafToSheaf D.topology (Type u)).map
                ((lext f).map ((rest f).map (shifyD.unit.app Q))) ≫
              (presheafToSheaf D.topology (Type u)).map
                ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj)) := by
              rw [show (presheafToSheaf D.topology (Type u)).map
                    ((f.op.lanAdjunction (Type u)).counit.app Q) ≫
                  (presheafToSheaf D.topology (Type u)).map (shifyD.unit.app Q) =
                (presheafToSheaf D.topology (Type u)).map
                    ((lext f).map ((rest f).map (shifyD.unit.app Q))) ≫
                  (presheafToSheaf D.topology (Type u)).map
                    ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj) from hnat.symm]
        _ ↔ IsIso ((presheafToSheaf D.topology (Type u)).map
              ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj)) :=
              isIso_comp_iff_right _ _
    have h3 : IsIso ((presheafToSheaf D.topology (Type u)).map
          ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj)) ↔
        IsIso (adjPsh.counit.app aDQ) := by
      have hEq : adjPsh.counit.app aDQ =
          (presheafToSheaf D.topology (Type u)).map
              ((f.op.lanAdjunction (Type u)).counit.app aDQ.obj) ≫
            shifyD.counit.app aDQ := rfl
      have : IsIso (shifyD.counit.app aDQ) := (NatTrans.isIso_iff_isIso_app _).mp hCouD _
      rw [hEq, isIso_comp_iff_left]
    have h4 : IsIso (adjPsh.counit.app aDQ) ↔ IsIso (adjSh.counit.app aDQ) := by
      have hEq : adjPsh.counit.app aDQ =
          β.hom.app ((rest f).obj aDQ.obj) ≫ adjSh.counit.app aDQ := by
        simpa [β] using (adjPsh.leftAdjointUniq_hom_app_counit adjSh aDQ).symm
      have : IsIso (β.hom.app ((rest f).obj aDQ.obj)) :=
        inferInstanceAs (IsIso (β.app _).hom)
      rw [hEq]
      exact isIso_comp_iff_right (β.hom.app ((rest f).obj aDQ.obj)) (adjSh.counit.app aDQ)
    have h5 : IsIso (adjSh.counit.app aDQ) ↔ IsIso (shAdjF.counit.app aDQ) := by
      have hEq : adjSh.counit.app aDQ =
          (f.sheafPullback (Type u) C.topology D.topology).map
              (shifyC.counit.app
                ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj aDQ)) ≫
            shAdjF.counit.app aDQ := rfl
      have : IsIso (shifyC.counit.app
          ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj aDQ)) :=
        (NatTrans.isIso_iff_isIso_app _).mp hCouC _
      have : IsIso ((f.sheafPullback (Type u) C.topology D.topology).map
          (shifyC.counit.app
            ((f.sheafPushforwardContinuous (Type u) C.topology D.topology).obj aDQ))) :=
        inferInstance
      rw [hEq, isIso_comp_iff_right]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  constructor
  · intro hIso Q
    have : IsIso shAdjF.counit := hIso
    exact (hQ_iff Q).mpr ((NatTrans.isIso_iff_isIso_app shAdjF.counit).mp inferInstance _)
  · intro hAll
    rw [isIso_iff_isIso_whiskerLeft_presheafToSheaf D.topology, NatTrans.isIso_iff_isIso_app]
    intro Q
    exact (hQ_iff Q).mp (hAll Q)

end ConjointsAndCompanions

/-! ## Non-vacuity witness -/

section NonVacuity

/-- Non-vacuity witness instantiating Propositions 3.1.5, 3.3.7, and 3.3.8 on the non-trivial site
`(ULift (Fin 2), dense)` with `dense ≠ ⊥`, `dense ≠ ⊤`, and `f = 𝟭 _`. -/
theorem locallyExactSquares_nonvacuous :
    ∃ (S : SmallSite.{u}) (f : S.cat ⥤ S.cat)
      (hf : f.IsSiteMorphism S.topology S.topology)
      (hG : f.IsCocontinuous S.topology S.topology),
      S.topology ≠ ⊥ ∧ S.topology ≠ ⊤ ∧
      IsLocallyExactSquare (f := SiteMorphism.id S) (G := SiteComorphism.id S)
        (K := ⟨f, hG⟩) (h := ⟨f, hf⟩) (𝟙 f) ∧
      (∀ c : S.cat, RelativelyCofinal S.topology
        (F := commaComparison (f := (SiteMorphism.id S).functor)
          (G := (SiteComorphism.id S).functor) (K := f) (h := f) (𝟙 f) c ⋙
          CostructuredArrow.proj f (f.obj c))
        (H := CostructuredArrow.proj f (f.obj c))
        (commaComparison (f := (SiteMorphism.id S).functor)
          (G := (SiteComorphism.id S).functor) (K := f) (h := f) (𝟙 f) c)
        (𝟙 _)) ∧
      (siteMorphismGeometric ⟨f, hf⟩).IsLocal ∧
      (siteComorphismGeometric ⟨f, hG⟩).IsTotallyConnected := by
  let Jdense : GrothendieckTopology (ULift.{u} (Fin 2)) := GrothendieckTopology.dense
  let S : SmallSite.{u} := ⟨Cat.of (ULift.{u} (Fin 2)), Jdense⟩
  let f : S.cat ⥤ S.cat := 𝟭 S.cat
  let hf : f.IsSiteMorphism S.topology S.topology := Functor.isSiteMorphism_id S.topology
  let hG : f.IsCocontinuous S.topology S.topology := isCocontinuous_id S.topology
  have hne_bot : S.topology ≠ ⊥ := by
    intro hbot
    let S₁ : Sieve (⟨(1 : Fin 2)⟩ : ULift.{u} (Fin 2)) :=
      { arrows := fun Y _ ↦ Y.down = 0
        downward_closed := fun {Y Z} _ hY g ↦ by have := ULift.up_le.mp g.le; omega }
    have hS₁_mem : S₁ ∈ Jdense ⟨(1 : Fin 2)⟩ := fun {Y} _ ↦
      ⟨⟨0⟩, homOfLE (ULift.up_le.mpr (Fin.zero_le Y.down)), rfl⟩
    have hS₁_bot : S₁ = ⊤ := by
      change S₁ ∈ S.topology ⟨(1 : Fin 2)⟩ at hS₁_mem
      rwa [hbot] at hS₁_mem
    have h1 : (1 : Fin 2) = 0 := by
      change S₁.arrows (𝟙 (⟨(1 : Fin 2)⟩ : ULift.{u} (Fin 2)))
      rw [hS₁_bot]
      trivial
    exact absurd h1 (by decide)
  have hne_top : S.topology ≠ ⊤ := by
    intro htop
    have hbot_mem : (⊥ : Sieve (⟨(0 : Fin 2)⟩ : ULift.{u} (Fin 2))) ∈ Jdense ⟨(0 : Fin 2)⟩ := by
      change (⊥ : Sieve _) ∈ S.topology ⟨(0 : Fin 2)⟩
      rw [htop]
      trivial
    obtain ⟨_, _, hZ⟩ := hbot_mem (𝟙 (⟨(0 : Fin 2)⟩ : ULift.{u} (Fin 2)))
    exact hZ
  have hExact : IsExactSquare (f := 𝟭 S.cat) (g := 𝟭 S.cat) (k := f) (h := f) (𝟙 f) := by
    rw [isExactSquare_iff_guitartExact]
    exact TwoSquare.guitartExact_id (𝟭 S.cat)
  have hLoc : IsLocallyExactSquare (f := SiteMorphism.id S) (G := SiteComorphism.id S)
      (K := ⟨f, hG⟩) (h := ⟨f, hf⟩) (𝟙 f) :=
    isLocallyExactSquare_of_isExactSquare (f := SiteMorphism.id S) (G := SiteComorphism.id S)
      (K := ⟨f, hG⟩) (h := ⟨f, hf⟩) (𝟙 f) hExact
  have hRC := (isLocallyExactSquare_iff_forall_relativelyCofinal
    (f := SiteMorphism.id S) (G := SiteComorphism.id S)
    (K := ⟨f, hG⟩) (h := ⟨f, hf⟩) (𝟙 f)).mp hLoc
  have hLocal : (siteMorphismGeometric ⟨f, hf⟩).IsLocal :=
    (shMorphism_isLocal_iff_idSquare_locallyExact f hf hG).mpr hLoc
  have hTC : (siteComorphismGeometric ⟨f, hG⟩).IsTotallyConnected :=
    (comorphismGeometric_isTotallyConnected_iff_idSquare_locallyExact f hf hG).mpr hLoc
  exact ⟨S, f, hf, hG, hne_bot, hne_top, hLoc, hRC, hLocal, hTC⟩

end NonVacuity

end Papers.arxiv_2505_08766
