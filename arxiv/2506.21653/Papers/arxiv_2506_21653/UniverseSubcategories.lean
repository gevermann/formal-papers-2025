module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "Existence Theorem for Cumulative Universe Towers and Its Applications",
   arXiv:2506.21653 (GF1__1_.tex), https://arxiv.org/abs/2506.21653v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Papers.arxiv_2506_21653.Defs
public import Papers.arxiv_2506_21653.ZFCFiniteFormers
public import Papers.arxiv_2506_21653.ZFCDependentAndWTypes
public import Papers.arxiv_2506_21653.ZFSetCategory

/-!
# Small Universe Subcategories and Propositional Subcategories (`arXiv:2506.21653`)

Category-theoretic API for small universe full subcategories `UniverseSetCat U` (`Set_U ⊂ Set`) and
propositional full subcategories `PropInU U` (`U^{\le 0}`), including creation and preservation of
finite limits and finite colimits over nonempty Grothendieck universes, internal ZFC function
graphs in `U`, universe-lifting inclusion functors `UniverseSetCat.liftFunctor` and
`PropInU.liftFunctor`, and unconditional non-vacuity witnesses in `ZFSet.{1}` over
`V_ (Cardinal.univ.{0, 1}).ord`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory CategoryTheory.Limits

/-! ### 1. Small universe full subcategories `UniverseSetCat U` and finite limits -/

section UniverseSubcategory

/-- Unfolding equation for `universeSetProp`. -/
theorem universeSetProp_def (U : ZFSet.{u}) :
    universeSetProp U = fun X ↦ X.val ∈ U :=
  rfl

/-- Membership characterization for `universeSetProp`. -/
@[simp, grind =]
theorem universeSetProp_iff {U : ZFSet.{u}} {X : ZFSetCat.{u}} :
    universeSetProp U X ↔ X.val ∈ U :=
  Iff.rfl

/-- Extensionality for morphisms in `UniverseSetCat U`. -/
@[ext]
theorem universeSetCat_hom_ext {U : ZFSet.{u}} {X Y : UniverseSetCat U} {f g : X ⟶ Y}
    (h : ∀ x : X.obj.val, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (zfSetCat_hom_ext h)

/-- Every morphism `f : X ⟶ Y` in `UniverseSetCat U` over a Grothendieck universe `U` has its
ZFC graph in `U`. -/
theorem internalGraph_mem_universe {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {X Y : UniverseSetCat U} (f : X ⟶ Y) :
    zfGraph (fun a : X.obj.val ↦ (f.hom a).1) ∈ U :=
  zfGraph_mem_of_isGrothendieckUniverse (universeSetProp_iff.1 X.property) _ fun a ↦
    IsGrothendieckUniverse.isTransitive.mem_trans (f.hom a).2 (universeSetProp_iff.1 Y.property)

/-- The internal ZFC function representation `(zfSetCatHomEquivFuns X.obj Y.obj f.hom).1` of a
morphism `f : X ⟶ Y` in `UniverseSetCat U` belongs to `U`. -/
theorem zfSetCatHomEquivFuns_mem_universe {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {X Y : UniverseSetCat U} (f : X ⟶ Y) :
    (zfSetCatHomEquivFuns X.obj Y.obj f.hom : ZFSet.{u}) ∈ U := by
  rw [zfSetCatHomEquivFuns_apply]
  exact internalGraph_mem_universe f

section UniverseLimits

variable {U : ZFSet.{u}} [IsGrothendieckUniverse U]

/-- The inclusion `(universeSetProp U).ι` creates terminal objects when `U` is a nonempty
Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsTerminalUniverseSetInclusion (hU : U.Nonempty) :
    CreatesLimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι where
  CreatesLimit {F} :=
    let c : Cone (F ⋙ (universeSetProp U).ι) :=
      { pt := ZFSetCat.mk zfStar.{u}
        π := { app := fun ⟨x⟩ ↦ x.elim } }
    have hc : IsLimit c := (isLimitEquivIsTerminalOfIsEmpty ZFSetCat.{u} c).symm zfStarIsTerminal
    createsLimitFullSubcategoryInclusion' F hc
      (universeSetProp_iff.2 (zfStar_mem_of_isGrothendieckUniverse hU))

/-- The inclusion `(universeSetProp U).ι` creates binary products when `U` is a Grothendieck
universe. -/
@[instance_reducible]
noncomputable def createsBinaryProductsUniverseSetInclusion :
    CreatesLimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι where
  CreatesLimit {F} := by
    let X := (F.obj ⟨WalkingPair.left⟩).obj
    let Y := (F.obj ⟨WalkingPair.right⟩).obj
    let c : Cone (F ⋙ (universeSetProp U).ι) :=
      (Cone.postcompose (diagramIsoPair (F ⋙ (universeSetProp U).ι)).inv).obj
        (BinaryFan.mk (zfProdFst X Y) (zfProdSnd X Y))
    have hc : IsLimit c :=
      (IsLimit.postcomposeInvEquiv (diagramIsoPair (F ⋙ (universeSetProp U).ι)) _).symm
        (zfProdIsLimit X Y)
    have hmem : universeSetProp U c.pt :=
      universeSetProp_iff.2 (zfProd_mem_of_isGrothendieckUniverse
        (universeSetProp_iff.1 (F.obj ⟨WalkingPair.left⟩).property)
        (universeSetProp_iff.1 (F.obj ⟨WalkingPair.right⟩).property))
    exact createsLimitFullSubcategoryInclusion' F hc hmem

/-- The inclusion `(universeSetProp U).ι` creates equalizers when `U` is a Grothendieck
universe. -/
@[instance_reducible]
noncomputable def createsEqualizersUniverseSetInclusion :
    CreatesLimitsOfShape WalkingParallelPair (universeSetProp U).ι where
  CreatesLimit {F} := by
    let X := (F.obj WalkingParallelPair.zero).obj
    let Y := (F.obj WalkingParallelPair.one).obj
    let f : X ⟶ Y := (universeSetProp U).ι.map (F.map WalkingParallelPairHom.left)
    let g : X ⟶ Y := (universeSetProp U).ι.map (F.map WalkingParallelPairHom.right)
    let c : Cone (F ⋙ (universeSetProp U).ι) :=
      (Cone.postcompose (diagramIsoParallelPair (F ⋙ (universeSetProp U).ι)).inv).obj
        (Fork.ofι (zfEqualizerι X Y f g) (zfEqualizerι_condition X Y f g))
    have hc : IsLimit c :=
      (IsLimit.postcomposeInvEquiv (diagramIsoParallelPair (F ⋙ (universeSetProp U).ι)) _).symm
        (zfEqualizerIsLimit X Y f g)
    have hmem : universeSetProp U c.pt :=
      universeSetProp_iff.2 (zfEqualizer_mem_of_isGrothendieckUniverse
        (universeSetProp_iff.1 (F.obj WalkingParallelPair.zero).property) f g)
    exact createsLimitFullSubcategoryInclusion' F hc hmem

/-- `UniverseSetCat U` has a terminal object when `U` is a nonempty Grothendieck universe. -/
theorem hasTerminal_universeSetCat (hU : U.Nonempty) :
    HasTerminal (UniverseSetCat U) := by
  have : CreatesLimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
    createsTerminalUniverseSetInclusion hU
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has binary products when `U` is a Grothendieck universe. -/
theorem hasBinaryProducts_universeSetCat :
    HasBinaryProducts (UniverseSetCat U) := by
  have : CreatesLimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
    createsBinaryProductsUniverseSetInclusion
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has equalizers when `U` is a Grothendieck universe. -/
theorem hasEqualizers_universeSetCat :
    HasEqualizers (UniverseSetCat U) := by
  have : CreatesLimitsOfShape WalkingParallelPair (universeSetProp U).ι :=
    createsEqualizersUniverseSetInclusion
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has all finite products when `U` is a nonempty Grothendieck universe. -/
theorem hasFiniteProducts_universeSetCat (hU : U.Nonempty) :
    HasFiniteProducts (UniverseSetCat U) := by
  have : HasTerminal (UniverseSetCat U) := hasTerminal_universeSetCat hU
  have : HasBinaryProducts (UniverseSetCat U) := hasBinaryProducts_universeSetCat
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- The inclusion `(universeSetProp U).ι` creates finite products when `U` is a nonempty
Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsFiniteProductsUniverseSetInclusion (hU : U.Nonempty) :
    CreatesFiniteProducts (universeSetProp U).ι where
  creates J _ := by
    have : CreatesLimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
      createsTerminalUniverseSetInclusion hU
    have : CreatesLimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
      createsBinaryProductsUniverseSetInclusion
    have : HasFiniteProducts (UniverseSetCat U) := hasFiniteProducts_universeSetCat hU
    have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _
    have : PreservesLimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _
    have : PreservesFiniteProducts (universeSetProp U).ι :=
      PreservesFiniteProducts.of_preserves_binary_and_terminal _
    exact ⟨fun {K} ↦ createsLimitOfReflectsIsomorphismsOfPreserves⟩

/-- The inclusion `(universeSetProp U).ι : UniverseSetCat U ⥤ ZFSetCat.{u}` creates all finite
limits when `U` is a nonempty Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsFiniteLimitsUniverseSetInclusion (hU : U.Nonempty) :
    CreatesFiniteLimits (universeSetProp U).ι := by
  have : CreatesLimitsOfShape WalkingParallelPair (universeSetProp U).ι :=
    createsEqualizersUniverseSetInclusion
  have : CreatesFiniteProducts (universeSetProp U).ι :=
    createsFiniteProductsUniverseSetInclusion hU
  exact createsFiniteLimitsOfCreatesEqualizersAndFiniteProducts (universeSetProp U).ι

/-- `UniverseSetCat U` has all finite limits when `U` is a nonempty Grothendieck universe. -/
theorem hasFiniteLimits_universeSetCat (hU : U.Nonempty) :
    HasFiniteLimits (UniverseSetCat U) := by
  have : CreatesFiniteLimits (universeSetProp U).ι :=
    createsFiniteLimitsUniverseSetInclusion hU
  exact hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (universeSetProp U).ι

/-- The inclusion `(universeSetProp U).ι : UniverseSetCat U ⥤ ZFSetCat.{u}` preserves all finite
limits when `U` is a nonempty Grothendieck universe. -/
theorem preservesFiniteLimits_universeSetInclusion (hU : U.Nonempty) :
    PreservesFiniteLimits (universeSetProp U).ι := by
  have : CreatesFiniteLimits (universeSetProp U).ι :=
    createsFiniteLimitsUniverseSetInclusion hU
  exact preservesFiniteLimits_of_createsFiniteLimits_and_hasFiniteLimits (universeSetProp U).ι

end UniverseLimits

/-! ### 2. Finite colimits in `UniverseSetCat U` -/

section UniverseColimits

variable {U : ZFSet.{u}} [IsGrothendieckUniverse U]

/-- The inclusion `(universeSetProp U).ι` creates initial objects when `U` is a nonempty
Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsInitialUniverseSetInclusion (hU : U.Nonempty) :
    CreatesColimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι where
  CreatesColimit {F} :=
    let c : Cocone (F ⋙ (universeSetProp U).ι) :=
      { pt := ZFSetCat.mk zfEmpty.{u}
        ι := { app := fun ⟨x⟩ ↦ x.elim } }
    have hc : IsColimit c :=
      (isColimitEquivIsInitialOfIsEmpty ZFSetCat.{u} c).symm zfEmptyIsInitial
    createsColimitFullSubcategoryInclusion' F hc
      (universeSetProp_iff.2 (zfEmpty_mem_of_isGrothendieckUniverse hU))

/-- The inclusion `(universeSetProp U).ι` creates binary coproducts when `U` is a Grothendieck
universe. -/
@[instance_reducible]
noncomputable def createsBinaryCoproductsUniverseSetInclusion :
    CreatesColimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι where
  CreatesColimit {F} := by
    let X := (F.obj ⟨WalkingPair.left⟩).obj
    let Y := (F.obj ⟨WalkingPair.right⟩).obj
    let c : Cocone (F ⋙ (universeSetProp U).ι) :=
      (Cocone.precompose (diagramIsoPair (F ⋙ (universeSetProp U).ι)).hom).obj
        (BinaryCofan.mk (zfCoprodInl X Y) (zfCoprodInr X Y))
    have hc : IsColimit c :=
      (IsColimit.precomposeHomEquiv (diagramIsoPair (F ⋙ (universeSetProp U).ι)) _).symm
        (zfCoprodIsColimit X Y)
    have hmem : universeSetProp U c.pt :=
      universeSetProp_iff.2 (zfCoprod_mem_of_isGrothendieckUniverse
        (universeSetProp_iff.1 (F.obj ⟨WalkingPair.left⟩).property)
        (universeSetProp_iff.1 (F.obj ⟨WalkingPair.right⟩).property))
    exact createsColimitFullSubcategoryInclusion' F hc hmem

/-- The inclusion `(universeSetProp U).ι` creates coequalizers when `U` is a Grothendieck
universe. -/
@[instance_reducible]
noncomputable def createsCoequalizersUniverseSetInclusion :
    CreatesColimitsOfShape WalkingParallelPair (universeSetProp U).ι where
  CreatesColimit {F} := by
    let R := (F.obj WalkingParallelPair.zero).obj
    let S := (F.obj WalkingParallelPair.one).obj
    let p : R ⟶ S := (universeSetProp U).ι.map (F.map WalkingParallelPairHom.left)
    let q : R ⟶ S := (universeSetProp U).ι.map (F.map WalkingParallelPairHom.right)
    let c : Cocone (F ⋙ (universeSetProp U).ι) :=
      (Cocone.precompose (diagramIsoParallelPair (F ⋙ (universeSetProp U).ι)).hom).obj
        (Cofork.ofπ (zfCoequalizerπ R S p q) (zfCoequalizerπ_condition R S p q))
    have hc : IsColimit c :=
      (IsColimit.precomposeHomEquiv (diagramIsoParallelPair (F ⋙ (universeSetProp U).ι)) _).symm
        (zfCoequalizerIsColimit R S p q)
    have hmem : universeSetProp U c.pt :=
      universeSetProp_iff.2 (zfCoequalizer_mem_of_isGrothendieckUniverse
        (universeSetProp_iff.1 (F.obj WalkingParallelPair.one).property) p q)
    exact createsColimitFullSubcategoryInclusion' F hc hmem

/-- `UniverseSetCat U` has an initial object when `U` is a nonempty Grothendieck universe. -/
theorem hasInitial_universeSetCat (hU : U.Nonempty) :
    HasInitial (UniverseSetCat U) := by
  have : CreatesColimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
    createsInitialUniverseSetInclusion hU
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has binary coproducts when `U` is a Grothendieck universe. -/
theorem hasBinaryCoproducts_universeSetCat :
    HasBinaryCoproducts (UniverseSetCat U) := by
  have : CreatesColimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
    createsBinaryCoproductsUniverseSetInclusion
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has coequalizers when `U` is a Grothendieck universe. -/
theorem hasCoequalizers_universeSetCat :
    HasCoequalizers (UniverseSetCat U) := by
  have : CreatesColimitsOfShape WalkingParallelPair (universeSetProp U).ι :=
    createsCoequalizersUniverseSetInclusion
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (universeSetProp U).ι

/-- `UniverseSetCat U` has all finite coproducts when `U` is a nonempty Grothendieck universe. -/
theorem hasFiniteCoproducts_universeSetCat (hU : U.Nonempty) :
    HasFiniteCoproducts (UniverseSetCat U) := by
  have : HasInitial (UniverseSetCat U) := hasInitial_universeSetCat hU
  have : HasBinaryCoproducts (UniverseSetCat U) := hasBinaryCoproducts_universeSetCat
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- The inclusion `(universeSetProp U).ι` creates finite coproducts when `U` is a nonempty
Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsFiniteCoproductsUniverseSetInclusion (hU : U.Nonempty) :
    CreatesFiniteCoproducts (universeSetProp U).ι where
  creates J _ := by
    have : CreatesColimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
      createsInitialUniverseSetInclusion hU
    have : CreatesColimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
      createsBinaryCoproductsUniverseSetInclusion
    have : HasFiniteCoproducts (UniverseSetCat U) := hasFiniteCoproducts_universeSetCat hU
    have : PreservesColimitsOfShape (Discrete.{0} PEmpty) (universeSetProp U).ι :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
    have : PreservesColimitsOfShape (Discrete WalkingPair) (universeSetProp U).ι :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
    have : PreservesFiniteCoproducts (universeSetProp U).ι :=
      ⟨fun _ ↦ PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩
    exact ⟨fun {K} ↦ createsColimitOfReflectsIsomorphismsOfPreserves⟩

/-- The inclusion `(universeSetProp U).ι : UniverseSetCat U ⥤ ZFSetCat.{u}` creates all finite
colimits when `U` is a nonempty Grothendieck universe. -/
@[instance_reducible]
noncomputable def createsFiniteColimitsUniverseSetInclusion (hU : U.Nonempty) :
    CreatesFiniteColimits (universeSetProp U).ι := by
  have : CreatesColimitsOfShape WalkingParallelPair (universeSetProp U).ι :=
    createsCoequalizersUniverseSetInclusion
  have : CreatesFiniteCoproducts (universeSetProp U).ι :=
    createsFiniteCoproductsUniverseSetInclusion hU
  exact createsFiniteColimitsOfCreatesCoequalizersAndFiniteCoproducts (universeSetProp U).ι

/-- `UniverseSetCat U` has all finite colimits when `U` is a nonempty Grothendieck universe. -/
theorem hasFiniteColimits_universeSetCat (hU : U.Nonempty) :
    HasFiniteColimits (UniverseSetCat U) := by
  have : CreatesFiniteColimits (universeSetProp U).ι :=
    createsFiniteColimitsUniverseSetInclusion hU
  exact hasFiniteColimits_of_hasColimits_of_createsFiniteColimits (universeSetProp U).ι

/-- The inclusion `(universeSetProp U).ι : UniverseSetCat U ⥤ ZFSetCat.{u}` preserves all finite
colimits when `U` is a nonempty Grothendieck universe. -/
theorem preservesFiniteColimits_universeSetInclusion (hU : U.Nonempty) :
    PreservesFiniteColimits (universeSetProp U).ι := by
  have : CreatesFiniteColimits (universeSetProp U).ι :=
    createsFiniteColimitsUniverseSetInclusion hU
  exact preservesFiniteColimits_of_createsFiniteColimits_and_hasFiniteColimits (universeSetProp U).ι

end UniverseColimits

end UniverseSubcategory

/-! ### 3. Universe lifting functor `UniverseSetCat.liftFunctor` -/

namespace UniverseSetCat

/-- Monotonicity of `universeSetProp` with respect to subset inclusion `U ⊆ V`. -/
theorem universeSetProp_mono {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    universeSetProp U ≤ universeSetProp V :=
  fun _ hX ↦ hUV hX

/-- Universe-lifting inclusion functor `UniverseSetCat U ⥤ UniverseSetCat V` induced by `U ⊆ V`. -/
@[expose] def liftFunctor {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    UniverseSetCat U ⥤ UniverseSetCat V :=
  ObjectProperty.ιOfLE (universeSetProp_mono hUV)

/-- Unfolding equation for `UniverseSetCat.liftFunctor`. -/
theorem liftFunctor_def {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    liftFunctor hUV = ObjectProperty.ιOfLE (universeSetProp_mono hUV) :=
  rfl

/-- Object action of `UniverseSetCat.liftFunctor`. -/
@[simp]
theorem liftFunctor_obj {U V : ZFSet.{u}} (hUV : U ⊆ V) (X : UniverseSetCat U) :
    (liftFunctor hUV).obj X = ⟨X.obj, hUV X.property⟩ :=
  rfl

/-- Morphism action of `UniverseSetCat.liftFunctor`. -/
@[simp]
theorem liftFunctor_map {U V : ZFSet.{u}} (hUV : U ⊆ V) {X Y : UniverseSetCat U}
    (f : X ⟶ Y) :
    (liftFunctor hUV).map f =
      ObjectProperty.homMk (X := (liftFunctor hUV).obj X) (Y := (liftFunctor hUV).obj Y) f.hom :=
  rfl

/-- `UniverseSetCat.liftFunctor` is full. -/
instance liftFunctor_full {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    (liftFunctor hUV).Full :=
  ObjectProperty.full_ιOfLE _

/-- `UniverseSetCat.liftFunctor` is faithful. -/
instance liftFunctor_faithful {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    (liftFunctor hUV).Faithful :=
  ObjectProperty.faithful_ιOfLE _

/-- Composition of `UniverseSetCat.liftFunctor hUV` with `(universeSetProp V).ι` is naturally
isomorphic to `(universeSetProp U).ι`. -/
def liftFunctorCompιIso {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    liftFunctor hUV ⋙ (universeSetProp V).ι ≅ (universeSetProp U).ι :=
  ObjectProperty.ιOfLECompιIso (universeSetProp_mono hUV)

/-- For nonempty Grothendieck universes `U ⊆ V`, `UniverseSetCat.liftFunctor hUV` preserves all
finite limits. -/
theorem preservesFiniteLimits_liftFunctor {U V : ZFSet.{u}}
    [IsGrothendieckUniverse U] [IsGrothendieckUniverse V]
    (hU : U.Nonempty) (hV : V.Nonempty) (hUV : U ⊆ V) :
    PreservesFiniteLimits (liftFunctor hUV) := by
  have : HasFiniteLimits (UniverseSetCat V) := hasFiniteLimits_universeSetCat hV
  have : PreservesFiniteLimits (universeSetProp U).ι :=
    preservesFiniteLimits_universeSetInclusion hU
  have : PreservesFiniteLimits (universeSetProp V).ι :=
    preservesFiniteLimits_universeSetInclusion hV
  have : PreservesFiniteLimits (liftFunctor hUV ⋙ (universeSetProp V).ι) :=
    preservesFiniteLimits_of_natIso (liftFunctorCompιIso hUV).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (liftFunctor hUV) (universeSetProp V).ι

/-- For nonempty Grothendieck universes `U ⊆ V`, `UniverseSetCat.liftFunctor hUV` preserves all
finite colimits. -/
theorem preservesFiniteColimits_liftFunctor {U V : ZFSet.{u}}
    [IsGrothendieckUniverse U] [IsGrothendieckUniverse V]
    (hU : U.Nonempty) (hV : V.Nonempty) (hUV : U ⊆ V) :
    PreservesFiniteColimits (liftFunctor hUV) := by
  have : HasFiniteColimits (UniverseSetCat V) := hasFiniteColimits_universeSetCat hV
  have : PreservesFiniteColimits (universeSetProp U).ι :=
    preservesFiniteColimits_universeSetInclusion hU
  have : PreservesFiniteColimits (universeSetProp V).ι :=
    preservesFiniteColimits_universeSetInclusion hV
  have : PreservesFiniteColimits (liftFunctor hUV ⋙ (universeSetProp V).ι) :=
    preservesFiniteColimits_of_natIso (liftFunctorCompιIso hUV).symm
  exact preservesFiniteColimits_of_reflects_of_preserves (liftFunctor hUV) (universeSetProp V).ι

end UniverseSetCat

/-! ### 4. Full subcategory `PropInU` of `(-1)`-truncated types -/

section PropSubcategory

/-- Unfolding equation for `propInUProp`. -/
theorem propInUProp_def (U : ZFSet.{u}) :
    propInUProp U = fun X ↦ IsHProp X.obj.val :=
  rfl

/-- Membership characterization for `propInUProp`. -/
@[simp, grind =]
theorem propInUProp_iff {U : ZFSet.{u}} {X : UniverseSetCat U} :
    propInUProp U X ↔ IsHProp X.obj.val :=
  Iff.rfl

/-- Between any two h-propositions in `PropInU U`, there is at most one morphism. -/
instance instSubsingletonHomPropInU {U : ZFSet.{u}} (P Q : PropInU U) :
    Subsingleton (P ⟶ Q) where
  allEq f g := by
    have hsub : Subsingleton Q.obj.obj.val :=
      isHProp_iff_subsingleton.1 (propInUProp_iff.1 Q.property)
    exact ObjectProperty.hom_ext _ (universeSetCat_hom_ext fun _ ↦ Subsingleton.elim _ _)

/-- Every morphism `f : P ⟶ Q` in `PropInU U` over a Grothendieck universe `U` has its ZFC graph
in `U`. -/
theorem propInU_hom_mem_universe {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    {P Q : PropInU U} (f : P ⟶ Q) :
    zfGraph (fun a : P.obj.obj.val ↦ (f.hom.hom a).1) ∈ U :=
  internalGraph_mem_universe f.hom

/-- If `B` is an h-proposition, then `ZFSet.funs A B` is also an h-proposition. -/
theorem isHProp_funs_of_isHProp (A : ZFSet.{u}) {B : ZFSet.{u}} (hB : IsHProp B) :
    IsHProp (ZFSet.funs A B) := by
  have : Subsingleton B := isHProp_iff_subsingleton.1 hB
  rw [isHProp_iff]
  intro g₁ hg₁ g₂ hg₂
  have hsub : (⟨g₁, hg₁⟩ : ZFSet.funs A B) = ⟨g₂, hg₂⟩ := by
    apply (zfFuncEquiv A B).symm.injective
    exact Subsingleton.elim _ _
  exact congrArg Subtype.val hsub

/-- For any two objects `P, Q` in `PropInU U` over a Grothendieck universe `U`, the internal
function set `ZFSet.funs P.obj.obj.val Q.obj.obj.val` belongs to `U` and is an h-proposition. -/
theorem propInU_funs_mem_universe {U : ZFSet.{u}} [IsGrothendieckUniverse U]
    (P Q : PropInU U) :
    ZFSet.funs P.obj.obj.val Q.obj.obj.val ∈ U ∧
      IsHProp (ZFSet.funs P.obj.obj.val Q.obj.obj.val) :=
  ⟨IsGrothendieckUniverse.funs_mem
      (universeSetProp_iff.1 P.obj.property) (universeSetProp_iff.1 Q.obj.property),
    isHProp_funs_of_isHProp _ (propInUProp_iff.1 Q.property)⟩

namespace PropInU

/-- Inclusion functor `PropInU U ⥤ PropInU V` induced by `U ⊆ V`. -/
@[expose] def liftFunctor {U V : ZFSet.{u}} (hUV : U ⊆ V) : PropInU U ⥤ PropInU V :=
  (propInUProp V).lift ((propInUProp U).ι ⋙ UniverseSetCat.liftFunctor hUV)
    fun P ↦ P.property

/-- Unfolding equation for `PropInU.liftFunctor`. -/
theorem liftFunctor_def {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    liftFunctor hUV =
      (propInUProp V).lift ((propInUProp U).ι ⋙ UniverseSetCat.liftFunctor hUV)
        fun P ↦ P.property :=
  rfl

/-- Object action of `PropInU.liftFunctor`. -/
@[simp]
theorem liftFunctor_obj {U V : ZFSet.{u}} (hUV : U ⊆ V) (P : PropInU U) :
    (liftFunctor hUV).obj P =
      ⟨(UniverseSetCat.liftFunctor hUV).obj P.obj, P.property⟩ :=
  rfl

/-- Morphism action of `PropInU.liftFunctor`. -/
@[simp]
theorem liftFunctor_map {U V : ZFSet.{u}} (hUV : U ⊆ V) {P Q : PropInU U} (f : P ⟶ Q) :
    (liftFunctor hUV).map f =
      ObjectProperty.homMk ((UniverseSetCat.liftFunctor hUV).map f.hom) :=
  rfl

/-- `PropInU.liftFunctor` is full. -/
instance liftFunctor_full {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    (liftFunctor hUV).Full where
  map_surjective {P Q} f :=
    ⟨ObjectProperty.homMk (X := P) (Y := Q)
      (ObjectProperty.homMk (X := P.obj) (Y := Q.obj) f.hom.hom), rfl⟩

/-- `PropInU.liftFunctor` is faithful. -/
instance liftFunctor_faithful {U V : ZFSet.{u}} (hUV : U ⊆ V) :
    (liftFunctor hUV).Faithful where
  map_injective {P Q} _ _ h :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (congrArg (fun k : (liftFunctor hUV).obj P ⟶ (liftFunctor hUV).obj Q ↦ k.hom.hom) h))

end PropInU

end PropSubcategory

/-! ### 5. Unconditional non-vacuity benchmark in `ZFSet.{1}` -/

section Benchmark

private lemma isGrothendieckUniverse_univ01 :
    IsGrothendieckUniverse (V_ (Cardinal.univ.{0, 1}).ord) :=
  Cardinal.IsInaccessible.univ.{0, 1}.isGrothendieckUniverse_vonNeumann_ord

private lemma nonempty_univ01 : (V_ (Cardinal.univ.{0, 1}).ord).Nonempty :=
  ⟨ZFSet.omega.{1}, Cardinal.IsInaccessible.univ.{0, 1}.omega_mem_vonNeumann_ord⟩

/-- Unconditional finite completeness of `UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)` in
`ZFSet.{1}`. -/
theorem hasFiniteLimits_universeSetCat_univ :
    HasFiniteLimits (UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)) := by
  have : IsGrothendieckUniverse (V_ (Cardinal.univ.{0, 1}).ord) := isGrothendieckUniverse_univ01
  exact hasFiniteLimits_universeSetCat nonempty_univ01

/-- Unconditional finite cocompleteness of `UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)` in
`ZFSet.{1}`. -/
theorem hasFiniteColimits_universeSetCat_univ :
    HasFiniteColimits (UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)) := by
  have : IsGrothendieckUniverse (V_ (Cardinal.univ.{0, 1}).ord) := isGrothendieckUniverse_univ01
  exact hasFiniteColimits_universeSetCat nonempty_univ01

/-- The ZFC natural numbers `zfNat.{1}` as an object of
`UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)`. -/
def zfNatUnivObj : UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord) :=
  ⟨⟨zfNat.{1}⟩, universeSetProp_iff.2
    (zfNat_mem_vonNeumann_ord Cardinal.IsInaccessible.univ.{0, 1})⟩

/-- The two-element ZFC set `zfBool.{1}` as an object of
`UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)`. -/
def zfBoolUnivObj : UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord) :=
  ⟨⟨zfBool.{1}⟩, universeSetProp_iff.2 <| by
    have : IsGrothendieckUniverse (V_ (Cardinal.univ.{0, 1}).ord) :=
      Cardinal.IsInaccessible.univ.{0, 1}.isGrothendieckUniverse_vonNeumann_ord
    exact zfBool_mem_of_isGrothendieckUniverse
      ⟨ZFSet.omega.{1}, Cardinal.IsInaccessible.univ.{0, 1}.omega_mem_vonNeumann_ord⟩⟩

/-- The singleton ZFC set `zfStar.{1}` as an object of
`PropInU (V_ (Cardinal.univ.{0, 1}).ord)`. -/
def zfStarUnivPropObj : PropInU (V_ (Cardinal.univ.{0, 1}).ord) :=
  ⟨⟨⟨zfStar.{1}⟩, universeSetProp_iff.2 <| by
      have : IsGrothendieckUniverse (V_ (Cardinal.univ.{0, 1}).ord) :=
        Cardinal.IsInaccessible.univ.{0, 1}.isGrothendieckUniverse_vonNeumann_ord
      exact zfStar_mem_of_isGrothendieckUniverse
        ⟨ZFSet.omega.{1}, Cardinal.IsInaccessible.univ.{0, 1}.omega_mem_vonNeumann_ord⟩⟩,
    propInUProp_iff.2 (by
      rw [isHProp_iff]
      intro x hx y hy
      rw [mem_zfStar_iff] at hx hy
      exact hx.trans hy.symm)⟩

/-- `zfNatUnivObj` and `zfBoolUnivObj` are genuinely nontrivial (`Nontrivial` carriers, `zfBool`
is not an h-proposition, and `zfStarUnivPropObj.obj ⟶ zfBoolUnivObj` has two distinct morphisms),
witnessing non-vacuity of `UniverseSetCat (V_ (Cardinal.univ.{0, 1}).ord)`. -/
theorem universeSetCat_univ_nontrivial_witnesses :
    Nontrivial zfNatUnivObj.obj.val ∧ Nontrivial zfBoolUnivObj.obj.val ∧
      ¬ IsHProp zfBool.{1} ∧
      ∃ f g : zfStarUnivPropObj.obj ⟶ zfBoolUnivObj, f ≠ g := by
  have h0_nat : (∅ : ZFSet.{1}) ∈ zfNatUnivObj.obj.val :=
    mem_zfNat_iff.2 ⟨0, by simp⟩
  have h1_nat : ({∅} : ZFSet.{1}) ∈ zfNatUnivObj.obj.val := by
    refine mem_zfNat_iff.2 ⟨1, ?_⟩
    ext z
    rw [Ordinal.mem_toZFSet_iff, mem_singleton]
    refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun hz ↦ ⟨(0 : Ordinal.{1}), by simp, by simp [hz]⟩⟩
    have ha' : a < (0 : Ordinal.{1}) + 1 := by simpa using ha
    rw [Order.lt_add_one_iff, le_zero_iff] at ha'
    rw [ha'] at h
    simpa using h.symm
  have h01 : (∅ : ZFSet.{1}) ≠ {∅} := fun h ↦ by
    have hm : (∅ : ZFSet.{1}) ∈ ({∅} : ZFSet.{1}) := mem_singleton.2 rfl
    rw [← h] at hm
    exact notMem_empty _ hm
  have h0_bool : (∅ : ZFSet.{1}) ∈ zfBoolUnivObj.obj.val :=
    mem_zfBool_iff.2 (Or.inl rfl)
  have h1_bool : ({∅} : ZFSet.{1}) ∈ zfBoolUnivObj.obj.val :=
    mem_zfBool_iff.2 (Or.inr rfl)
  refine ⟨⟨⟨⟨∅, h0_nat⟩, ⟨{∅}, h1_nat⟩, fun h ↦ h01 (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨∅, h0_bool⟩, ⟨{∅}, h1_bool⟩, fun h ↦ h01 (congrArg Subtype.val h)⟩⟩,
    fun h ↦ h01 (isHProp_iff.1 h ∅ h0_bool {∅} h1_bool),
    ObjectProperty.homMk (fun _ ↦ ⟨∅, h0_bool⟩),
    ObjectProperty.homMk (fun _ ↦ ⟨{∅}, h1_bool⟩),
    fun h ↦ h01 <| by
      have h0 : zfStarUnivPropObj.obj.obj.val = zfStar.{1} := rfl
      have hs := congrFun (congrArg InducedCategory.Hom.hom h) ⟨∅, mem_zfStar_iff.2 rfl⟩
      exact congrArg Subtype.val hs⟩

end Benchmark

end Papers.arxiv_2506_21653

end
