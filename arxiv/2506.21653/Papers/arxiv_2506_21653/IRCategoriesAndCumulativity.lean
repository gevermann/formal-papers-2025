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
public import Papers.arxiv_2506_21653.IRCodeSyntaxAndRank
public import Papers.arxiv_2506_21653.IRUniverseAndClosure
public import Papers.arxiv_2506_21653.ZFSetCategory
public import Papers.arxiv_2506_21653.UniverseSubcategories

/-!
# Inductive-Recursive Set Categories and Cumulative Universe Towers (`arXiv:2506.21653`)

This module formalizes the inductive-recursive set subcategories `IRSetCat hasId hasZeroQuot κ`
(`El(U_i) ⊂ Set`), proving that the inclusion `(irSetProp true hasZeroQuot κ).ι` creates and
preserves all finite limits (`lem:closure-finite`) and `(irSetProp true true κ).ι` creates and
preserves all finite colimits (`lem:finite-colim`), together with the cumulative universe tower
`(V_{κ_i})_{i : ℕ}` (`def:universe-tower`), the lifting operator `liftMap` and functor
`towerLiftFunctor` (`def:lift`), preservation and naturality of dependent type formers
(`cor:lift-pi`), and strict cumulativity `isCumulative_universeTower` (`def:cumulativity`).
-/

@[expose] public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory CategoryTheory.Limits

/-! ### 1. Inductive-recursive set categories `IRSetCat` (`lem:closure-finite`,
  `lem:finite-colim`) -/

section IRSetCategory

/-- Object property picking out sets in `ZFSetCat.{u}` realized as decodings `c.el` of codes
`c ∈ irUniverse hasId hasZeroQuot κ`. -/
def irSetProp (hasId hasZeroQuot : Bool) (κ : Cardinal.{u}) : ObjectProperty ZFSetCat.{u} :=
  fun X ↦ ∃ c ∈ irUniverse hasId hasZeroQuot κ, c.el = X.val

/-- Unfolding equation for `irSetProp`. -/
theorem irSetProp_def (hasId hasZeroQuot : Bool) (κ : Cardinal.{u}) :
    irSetProp hasId hasZeroQuot κ =
      fun X ↦ ∃ c ∈ irUniverse hasId hasZeroQuot κ, c.el = X.val :=
  rfl

/-- Membership characterization for `irSetProp`. -/
@[simp, grind =]
theorem irSetProp_iff {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}} {X : ZFSetCat.{u}} :
    irSetProp hasId hasZeroQuot κ X ↔ ∃ c ∈ irUniverse hasId hasZeroQuot κ, c.el = X.val :=
  Iff.rfl

/-- Full subcategory `Set_{U_i} := El(U_i) ⊂ Set` of decoded inductive-recursive sets. -/
abbrev IRSetCat (hasId hasZeroQuot : Bool) (κ : Cardinal.{u}) : Type (u + 1) :=
  (irSetProp hasId hasZeroQuot κ).FullSubcategory

/-- Extensionality for morphisms in `IRSetCat hasId hasZeroQuot κ`. -/
@[ext]
theorem irSetCat_hom_ext {hasId hasZeroQuot : Bool} {κ : Cardinal.{u}}
    {X Y : IRSetCat hasId hasZeroQuot κ} {f g : X ⟶ Y}
    (h : ∀ x : X.obj.val, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (zfSetCat_hom_ext h)

/-- Canonical equivalence `A ≃ B` induced by a set equality `A = B` in `ZFSet.{u}`. -/
def zfEquivOfEq {A B : ZFSet.{u}} (h : A = B) : A ≃ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section IRSetLimits

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι` creates terminal objects when `κ` is
strongly inaccessible (`lem:closure-finite`). -/
@[instance_reducible]
noncomputable def createsTerminalIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesLimitsOfShape (Discrete.{0} PEmpty) (irSetProp true hasZeroQuot κ).ι where
  CreatesLimit {F} :=
    let c : Cone (F ⋙ (irSetProp true hasZeroQuot κ).ι) :=
      { pt := ZFSetCat.mk zfStar.{u}
        π := { app := fun ⟨x⟩ ↦ x.elim } }
    have hc : IsLimit c := (isLimitEquivIsTerminalOfIsEmpty ZFSetCat.{u} c).symm zfStarIsTerminal
    createsLimitFullSubcategoryInclusion' F hc
      (irSetProp_iff.2 ⟨IRCode.unit, IRCode.unit_mem_irUniverse hκ, IRCode.el_unit⟩)

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι` creates binary products when `κ` is
strongly inaccessible (`lem:closure-finite`). -/
@[instance_reducible]
noncomputable def createsBinaryProductsIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesLimitsOfShape (Discrete WalkingPair) (irSetProp true hasZeroQuot κ).ι where
  CreatesLimit {F} := by
    let X := (F.obj ⟨WalkingPair.left⟩).obj
    let Y := (F.obj ⟨WalkingPair.right⟩).obj
    let c : Cone (F ⋙ (irSetProp true hasZeroQuot κ).ι) :=
      (Cone.postcompose (diagramIsoPair (F ⋙ (irSetProp true hasZeroQuot κ).ι)).inv).obj
        (BinaryFan.mk (zfProdFst X Y) (zfProdSnd X Y))
    have hc : IsLimit c :=
      (IsLimit.postcomposeInvEquiv
        (diagramIsoPair (F ⋙ (irSetProp true hasZeroQuot κ).ι)) _).symm
        (zfProdIsLimit X Y)
    let hX_ex := irSetProp_iff.1 (F.obj ⟨WalkingPair.left⟩).property
    let hY_ex := irSetProp_iff.1 (F.obj ⟨WalkingPair.right⟩).property
    let cX := hX_ex.choose
    let cY := hY_ex.choose
    have hcX : cX ∈ irUniverse true hasZeroQuot κ := hX_ex.choose_spec.1
    have hX : cX.el = X.val := hX_ex.choose_spec.2
    have hcY : cY ∈ irUniverse true hasZeroQuot κ := hY_ex.choose_spec.1
    have hY : cY.el = Y.val := hY_ex.choose_spec.2
    have hmem : irSetProp true hasZeroQuot κ c.pt :=
      irSetProp_iff.2 ⟨IRCode.prod cX cY, IRCode.prod_mem_irUniverse hκ hcX hcY, by
        change (IRCode.prod cX cY).el = ZFSet.prod X.val Y.val
        rw [IRCode.el_prod_eq_zfProd, hX, hY]⟩
    exact createsLimitFullSubcategoryInclusion' F hc hmem

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι` creates equalizers when `κ` is strongly
inaccessible (`lem:closure-finite`). -/
@[instance_reducible]
noncomputable def createsEqualizersIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesLimitsOfShape WalkingParallelPair (irSetProp true hasZeroQuot κ).ι where
  CreatesLimit {F} := by
    let X := (F.obj WalkingParallelPair.zero).obj
    let Y := (F.obj WalkingParallelPair.one).obj
    let f : X ⟶ Y := (irSetProp true hasZeroQuot κ).ι.map (F.map WalkingParallelPairHom.left)
    let g : X ⟶ Y := (irSetProp true hasZeroQuot κ).ι.map (F.map WalkingParallelPairHom.right)
    let hX_ex := irSetProp_iff.1 (F.obj WalkingParallelPair.zero).property
    let hY_ex := irSetProp_iff.1 (F.obj WalkingParallelPair.one).property
    let cX := hX_ex.choose
    let cY := hY_ex.choose
    have hcX : cX ∈ irUniverse true hasZeroQuot κ := hX_ex.choose_spec.1
    have hX : cX.el = X.val := hX_ex.choose_spec.2
    have hcY : cY ∈ irUniverse true hasZeroQuot κ := hY_ex.choose_spec.1
    have hY : cY.el = Y.val := hY_ex.choose_spec.2
    let eX : cX.el ≃ X.val := zfEquivOfEq hX
    let eY : cY.el ≃ Y.val := zfEquivOfEq hY
    let f' : cX.el → cY.el := fun a ↦ eY.symm (f (eX a))
    let g' : cX.el → cY.el := fun a ↦ eY.symm (g (eX a))
    let cE := IRCode.eqCode cX cY f' g'
    let eEq : { a : cX.el // f' a = g' a } ≃ { a : X.val // f a = g a } :=
      { toFun := fun a ↦ ⟨eX a.1, eY.symm.injective a.2⟩
        invFun := fun a ↦ ⟨eX.symm a.1, by
          dsimp only [f', g']
          rw [Equiv.apply_symm_apply]
          exact congrArg eY.symm a.2⟩
        left_inv := fun a ↦ Subtype.ext (eX.symm_apply_apply a.1)
        right_inv := fun a ↦ Subtype.ext (eX.apply_symm_apply a.1) }
    let eE : cE.el ≃ zfEqualizer X.val Y.val f g :=
      ((IRCode.elEqCodeEquiv cX cY f' g').trans (zfEqualizerEquiv cX.el cY.el f' g')).trans
        (eEq.trans (zfEqualizerEquiv X.val Y.val f g).symm)
    have heq_iso : ZFSetCat.mk cE.el ≅ ZFSetCat.mk (zfEqualizer X.val Y.val f g) :=
      { hom := fun z ↦ (zfEqualizerEquiv X.val Y.val f g).symm
          ⟨(zfEqualizerEquiv X.val Y.val f g (eE z)).1,
           (zfEqualizerEquiv X.val Y.val f g (eE z)).2⟩
        inv := fun z ↦ eE.symm z
        hom_inv_id := funext fun z ↦ by
          change eE.symm ((zfEqualizerEquiv X.val Y.val f g).symm
            ⟨(zfEqualizerEquiv X.val Y.val f g (eE z)).1, _⟩) = z
          simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
        inv_hom_id := funext fun z ↦ by
          change (zfEqualizerEquiv X.val Y.val f g).symm
            ⟨(zfEqualizerEquiv X.val Y.val f g (eE (eE.symm z))).1, _⟩ = z
          simp only [eE.apply_symm_apply, Subtype.coe_eta, Equiv.symm_apply_apply] }
    let c₀ : Cone (F ⋙ (irSetProp true hasZeroQuot κ).ι) :=
      (Cone.postcompose (diagramIsoParallelPair (F ⋙ (irSetProp true hasZeroQuot κ).ι)).inv).obj
        (Fork.ofι (zfEqualizerι X Y f g) (zfEqualizerι_condition X Y f g))
    have hc₀ : IsLimit c₀ :=
      (IsLimit.postcomposeInvEquiv
        (diagramIsoParallelPair (F ⋙ (irSetProp true hasZeroQuot κ).ι)) _).symm
        (zfEqualizerIsLimit X Y f g)
    let c : Cone (F ⋙ (irSetProp true hasZeroQuot κ).ι) :=
      { pt := ZFSetCat.mk cE.el
        π := { app := fun j ↦ heq_iso.hom ≫ c₀.π.app j
               naturality := fun j j' u ↦ by
                 simpa using congrArg (heq_iso.hom ≫ ·) (c₀.π.naturality u) } }
    have hc : IsLimit c :=
      IsLimit.ofIsoLimit hc₀ (Cone.ext heq_iso.symm fun j ↦ by
        change c₀.π.app j = heq_iso.inv ≫ heq_iso.hom ≫ c₀.π.app j
        rw [← Category.assoc, heq_iso.inv_hom_id, Category.id_comp])
    have hmem : irSetProp true hasZeroQuot κ c.pt :=
      irSetProp_iff.2 ⟨cE, IRCode.eqCode_mem_irUniverse hκ hcX hcY f' g', rfl⟩
    exact createsLimitFullSubcategoryInclusion' F hc hmem

/-- `IRSetCat true hasZeroQuot κ` has a terminal object when `κ` is strongly inaccessible. -/
theorem hasTerminal_irSetCat_of_hasId {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : HasTerminal (IRSetCat true hasZeroQuot κ) := by
  have : CreatesLimitsOfShape (Discrete.{0} PEmpty) (irSetProp true hasZeroQuot κ).ι :=
    createsTerminalIRSetInclusion hκ
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (irSetProp true hasZeroQuot κ).ι

/-- `IRSetCat true hasZeroQuot κ` has binary products when `κ` is strongly inaccessible. -/
theorem hasBinaryProducts_irSetCat_of_hasId {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : HasBinaryProducts (IRSetCat true hasZeroQuot κ) := by
  have : CreatesLimitsOfShape (Discrete WalkingPair) (irSetProp true hasZeroQuot κ).ι :=
    createsBinaryProductsIRSetInclusion hκ
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (irSetProp true hasZeroQuot κ).ι

/-- `IRSetCat true hasZeroQuot κ` has equalizers when `κ` is strongly inaccessible. -/
theorem hasEqualizers_irSetCat_of_hasId {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : HasEqualizers (IRSetCat true hasZeroQuot κ) := by
  have : CreatesLimitsOfShape WalkingParallelPair (irSetProp true hasZeroQuot κ).ι :=
    createsEqualizersIRSetInclusion hκ
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (irSetProp true hasZeroQuot κ).ι

/-- `IRSetCat true hasZeroQuot κ` has all finite products when `κ` is strongly inaccessible. -/
theorem hasFiniteProducts_irSetCat_of_hasId {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : HasFiniteProducts (IRSetCat true hasZeroQuot κ) := by
  have : HasTerminal (IRSetCat true hasZeroQuot κ) := hasTerminal_irSetCat_of_hasId hκ
  have : HasBinaryProducts (IRSetCat true hasZeroQuot κ) :=
    hasBinaryProducts_irSetCat_of_hasId hκ
  exact hasFiniteProducts_of_has_binary_and_terminal

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι` creates finite products when `κ` is
strongly inaccessible (`lem:closure-finite`). -/
@[instance_reducible]
noncomputable def createsFiniteProductsIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesFiniteProducts (irSetProp true hasZeroQuot κ).ι where
  creates J _ := by
    have : CreatesLimitsOfShape (Discrete.{0} PEmpty) (irSetProp true hasZeroQuot κ).ι :=
      createsTerminalIRSetInclusion hκ
    have : CreatesLimitsOfShape (Discrete WalkingPair) (irSetProp true hasZeroQuot κ).ι :=
      createsBinaryProductsIRSetInclusion hκ
    have : HasFiniteProducts (IRSetCat true hasZeroQuot κ) :=
      hasFiniteProducts_irSetCat_of_hasId hκ
    have : PreservesLimitsOfShape (Discrete.{0} PEmpty) (irSetProp true hasZeroQuot κ).ι :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _
    have : PreservesLimitsOfShape (Discrete WalkingPair) (irSetProp true hasZeroQuot κ).ι :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape _
    have : PreservesFiniteProducts (irSetProp true hasZeroQuot κ).ι :=
      PreservesFiniteProducts.of_preserves_binary_and_terminal _
    exact ⟨fun {K} ↦ createsLimitOfReflectsIsomorphismsOfPreserves⟩

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι : IRSetCat true hasZeroQuot κ ⥤ ZFSetCat.{u}`
creates all finite limits when `κ` is strongly inaccessible (`lem:closure-finite`). -/
@[instance_reducible]
noncomputable def createsFiniteLimitsIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesFiniteLimits (irSetProp true hasZeroQuot κ).ι := by
  have : CreatesLimitsOfShape WalkingParallelPair (irSetProp true hasZeroQuot κ).ι :=
    createsEqualizersIRSetInclusion hκ
  have : CreatesFiniteProducts (irSetProp true hasZeroQuot κ).ι :=
    createsFiniteProductsIRSetInclusion hκ
  exact createsFiniteLimitsOfCreatesEqualizersAndFiniteProducts (irSetProp true hasZeroQuot κ).ι

/-- Every inductive-recursive set category `IRSetCat true hasZeroQuot κ` with identity codes below
an inaccessible cardinal `κ` has all finite limits (`lem:closure-finite`). -/
theorem hasFiniteLimits_irSetCat_of_hasId {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : HasFiniteLimits (IRSetCat true hasZeroQuot κ) := by
  have : CreatesFiniteLimits (irSetProp true hasZeroQuot κ).ι :=
    createsFiniteLimitsIRSetInclusion hκ
  exact hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (irSetProp true hasZeroQuot κ).ι

/-- The inductive-recursive set category `IRSetCat true false κ` has all finite limits when `κ` is
strongly inaccessible (`lem:closure-finite`). -/
theorem hasFiniteLimits_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasFiniteLimits (IRSetCat true false κ) :=
  hasFiniteLimits_irSetCat_of_hasId hκ

/-- The inclusion `(irSetProp true hasZeroQuot κ).ι : IRSetCat true hasZeroQuot κ ⥤ ZFSetCat.{u}`
preserves all finite limits when `κ` is strongly inaccessible (`lem:closure-finite`). -/
theorem preservesFiniteLimitsIRSetInclusion {hasZeroQuot : Bool} {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    PreservesFiniteLimits (irSetProp true hasZeroQuot κ).ι := by
  have : CreatesFiniteLimits (irSetProp true hasZeroQuot κ).ι :=
    createsFiniteLimitsIRSetInclusion hκ
  exact preservesFiniteLimits_of_createsFiniteLimits_and_hasFiniteLimits
    (irSetProp true hasZeroQuot κ).ι

/-- Every finite diagram `D : J ⥤ IRSetCat true false κ` has a limit decoded from a code
`c ∈ irUniverse true false κ` (`lem:closure-finite`). -/
theorem exists_irCode_limit_of_finiteDiagram {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {J : Type} [SmallCategory J] [FinCategory J] (D : J ⥤ IRSetCat true false κ) :
    let : HasFiniteLimits (IRSetCat true false κ) := hasFiniteLimits_irSetCat hκ
    ∃ c ∈ irUniverse true false κ, (limit D).obj.val = c.el := by
  have : HasFiniteLimits (IRSetCat true false κ) := hasFiniteLimits_irSetCat hκ
  obtain ⟨c, hc, hce⟩ := irSetProp_iff.1 (limit D).property
  exact ⟨c, hc, hce.symm⟩

end IRSetLimits

section IRSetColimits

/-- Transport of a quotient type along equivalences `eR : R ≃ R'` and `eS : S ≃ S'` intertwining
parallel pairs `(p, q)` and `(p', q')`. -/
def quotCongrOfEquiv {R S R' S' : Type*} (eR : R ≃ R') (eS : S ≃ S')
    (p q : R → S) (p' q' : R' → S')
    (hp : ∀ r, eS (p r) = p' (eR r)) (hq : ∀ r, eS (q r) = q' (eR r)) :
    Quot (fun s₁ s₂ : S ↦ ∃ r : R, p r = s₁ ∧ q r = s₂) ≃
      Quot (fun s₁ s₂ : S' ↦ ∃ r' : R', p' r' = s₁ ∧ q' r' = s₂) where
  toFun := Quot.lift (fun s ↦ Quot.mk _ (eS s)) fun _ _ ⟨r, h1, h2⟩ ↦
    Quot.sound ⟨eR r, h1 ▸ (hp r).symm, h2 ▸ (hq r).symm⟩
  invFun := Quot.lift (fun s' ↦ Quot.mk _ (eS.symm s')) fun _ _ ⟨r', h1, h2⟩ ↦
    Quot.sound ⟨eR.symm r', by
      rw [← h1, Equiv.eq_symm_apply, hp, eR.apply_symm_apply], by
      rw [← h2, Equiv.eq_symm_apply, hq, eR.apply_symm_apply]⟩
  left_inv q₀ := Quot.inductionOn q₀ fun s ↦ by simp
  right_inv q₀' := Quot.inductionOn q₀' fun s' ↦ by simp

/-- The inclusion `(irSetProp true true κ).ι` creates initial objects when `κ` is strongly
inaccessible (`lem:finite-colim`, `lem:init`). -/
@[instance_reducible]
noncomputable def createsInitialIRSetInclusion {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    CreatesColimitsOfShape (Discrete.{0} PEmpty) (irSetProp true true κ).ι where
  CreatesColimit {F} :=
    let c : Cocone (F ⋙ (irSetProp true true κ).ι) :=
      { pt := ZFSetCat.mk zfEmpty.{u}
        ι := { app := fun ⟨x⟩ ↦ x.elim } }
    have hc : IsColimit c :=
      (isColimitEquivIsInitialOfIsEmpty ZFSetCat.{u} c).symm zfEmptyIsInitial
    createsColimitFullSubcategoryInclusion' F hc
      (irSetProp_iff.2 ⟨IRCode.zeroCode, IRCode.zeroCode_mem_irUniverse hκ, IRCode.el_zeroCode⟩)

/-- The inclusion `(irSetProp true true κ).ι` creates binary coproducts when `κ` is strongly
inaccessible (`lem:finite-colim`, `lem:sum`). -/
@[instance_reducible]
noncomputable def createsBinaryCoproductsIRSetInclusion {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesColimitsOfShape (Discrete WalkingPair) (irSetProp true true κ).ι where
  CreatesColimit {F} := by
    let X := (F.obj ⟨WalkingPair.left⟩).obj
    let Y := (F.obj ⟨WalkingPair.right⟩).obj
    let hX_ex := irSetProp_iff.1 (F.obj ⟨WalkingPair.left⟩).property
    let hY_ex := irSetProp_iff.1 (F.obj ⟨WalkingPair.right⟩).property
    let cX := hX_ex.choose
    let cY := hY_ex.choose
    have hcX : cX ∈ irUniverse true true κ := hX_ex.choose_spec.1
    have hX : cX.el = X.val := hX_ex.choose_spec.2
    have hcY : cY ∈ irUniverse true true κ := hY_ex.choose_spec.1
    have hY : cY.el = Y.val := hY_ex.choose_spec.2
    let eX : cX.el ≃ X.val := zfEquivOfEq hX
    let eY : cY.el ≃ Y.val := zfEquivOfEq hY
    let cS := IRCode.coprodCode cX cY
    let eS : cS.el ≃ zfCoprod X.val Y.val :=
      ((IRCode.elCoprodCodeEquiv cX cY).trans (Equiv.sumCongr eX eY)).trans
        (zfCoprodEquiv X.val Y.val).symm
    let hcoprod_iso : ZFSetCat.mk (zfCoprod X.val Y.val) ≅ ZFSetCat.mk cS.el :=
      { hom := fun z ↦ eS.symm z
        inv := fun z ↦ eS z
        hom_inv_id := funext fun z ↦ eS.apply_symm_apply z
        inv_hom_id := funext fun z ↦ eS.symm_apply_apply z }
    let c₀ : Cocone (F ⋙ (irSetProp true true κ).ι) :=
      (Cocone.precompose (diagramIsoPair (F ⋙ (irSetProp true true κ).ι)).hom).obj
        (BinaryCofan.mk (zfCoprodInl X Y) (zfCoprodInr X Y))
    have hc₀ : IsColimit c₀ :=
      (IsColimit.precomposeHomEquiv
        (diagramIsoPair (F ⋙ (irSetProp true true κ).ι)) _).symm
        (zfCoprodIsColimit X Y)
    let c : Cocone (F ⋙ (irSetProp true true κ).ι) :=
      { pt := ZFSetCat.mk cS.el
        ι := { app := fun j ↦ c₀.ι.app j ≫ hcoprod_iso.hom
               naturality := fun j j' u ↦ by
                 simpa using congrArg (· ≫ hcoprod_iso.hom) (c₀.ι.naturality u) } }
    have hc : IsColimit c :=
      IsColimit.ofIsoColimit hc₀ (Cocone.ext hcoprod_iso fun _ ↦ rfl)
    have hmem : irSetProp true true κ c.pt :=
      irSetProp_iff.2 ⟨cS, IRCode.coprodCode_mem_irUniverse hκ hcX hcY, rfl⟩
    exact createsColimitFullSubcategoryInclusion' F hc hmem

/-- The inclusion `(irSetProp true true κ).ι` creates coequalizers when `κ` is strongly
inaccessible (`lem:finite-colim`, `lem:coeq`). -/
@[instance_reducible]
noncomputable def createsCoequalizersIRSetInclusion {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    CreatesColimitsOfShape WalkingParallelPair (irSetProp true true κ).ι where
  CreatesColimit {F} := by
    let R := (F.obj WalkingParallelPair.zero).obj
    let S := (F.obj WalkingParallelPair.one).obj
    let p : R ⟶ S := (irSetProp true true κ).ι.map (F.map WalkingParallelPairHom.left)
    let q : R ⟶ S := (irSetProp true true κ).ι.map (F.map WalkingParallelPairHom.right)
    let hR_ex := irSetProp_iff.1 (F.obj WalkingParallelPair.zero).property
    let hS_ex := irSetProp_iff.1 (F.obj WalkingParallelPair.one).property
    let cR := hR_ex.choose
    let cS := hS_ex.choose
    have hcR : cR ∈ irUniverse true true κ := hR_ex.choose_spec.1
    have hR : cR.el = R.val := hR_ex.choose_spec.2
    have hcS : cS ∈ irUniverse true true κ := hS_ex.choose_spec.1
    have hS : cS.el = S.val := hS_ex.choose_spec.2
    let eR : cR.el ≃ R.val := zfEquivOfEq hR
    let eS : cS.el ≃ S.val := zfEquivOfEq hS
    let p' : cR.el → cS.el := fun r ↦ eS.symm (p (eR r))
    let q' : cR.el → cS.el := fun r ↦ eS.symm (q (eR r))
    let cQ := IRCode.coeqCode cR cS p' q'
    have hrel_eqv : ∀ a b : cS.el,
        Relation.EqvGen (fun s₁ s₂ : cS.el ↦ ∃ r : cR.el, p' r = s₁ ∧ q' r = s₂) a b ↔
          Relation.EqvGen (fun s₁ s₂ : S.val ↦ ∃ r : R.val, p r = s₁ ∧ q r = s₂)
            (eS a) (eS b) := by
      intro a b
      constructor
      · intro h
        induction h with
        | rel x y hxy =>
          obtain ⟨r, rfl, rfl⟩ := hxy
          exact Relation.EqvGen.rel _ _ ⟨eR r, eS.apply_symm_apply _, eS.apply_symm_apply _⟩
        | refl x => exact Relation.EqvGen.refl _
        | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · intro h
        suffices ∀ x y : S.val,
            Relation.EqvGen (fun s₁ s₂ : S.val ↦ ∃ r : R.val, p r = s₁ ∧ q r = s₂) x y →
            Relation.EqvGen (fun s₁ s₂ : cS.el ↦ ∃ r : cR.el, p' r = s₁ ∧ q' r = s₂)
              (eS.symm x) (eS.symm y) by
          simpa only [eS.symm_apply_apply] using this (eS a) (eS b) h
        intro x y hxy
        induction hxy with
        | rel x y hxy =>
          obtain ⟨r, rfl, rfl⟩ := hxy
          exact Relation.EqvGen.rel _ _
            ⟨eR.symm r, congrArg (fun z ↦ eS.symm (p z)) (eR.apply_symm_apply r),
              congrArg (fun z ↦ eS.symm (q z)) (eR.apply_symm_apply r)⟩
        | refl x => exact Relation.EqvGen.refl _
        | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hrel_eqv' : ∀ x y : S.val,
        Relation.EqvGen (fun s₁ s₂ : S.val ↦ ∃ r : R.val, p r = s₁ ∧ q r = s₂) x y ↔
          Relation.EqvGen (fun s₁ s₂ : cS.el ↦ ∃ r : cR.el, p' r = s₁ ∧ q' r = s₂)
            (eS.symm x) (eS.symm y) := by
      intro x y
      simpa only [eS.apply_symm_apply] using (hrel_eqv (eS.symm x) (eS.symm y)).symm
    have hcoeq_set : cQ.el = zfCoequalizer R.val S.val p q := by
      rw [IRCode.el_coeqCode_eq, zfCoequalizer_def, zfCoequalizer_def]
      ext z
      rw [mem_zfQuot_iff, mem_zfQuot_iff]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨eS a, ?_⟩
        ext b
        rw [mem_sep, mem_sep]
        constructor
        · rintro ⟨hb, hb', hrel⟩
          have hb_cS : b ∈ cS.el := hS.symm ▸ hb
          have hsub_eq : (⟨b, hb'⟩ : S.val) = eS ⟨b, hb_cS⟩ := rfl
          exact ⟨hb_cS, hb_cS, (hrel_eqv a ⟨b, hb_cS⟩).2 (hsub_eq ▸ hrel)⟩
        · rintro ⟨hb, hb', hrel⟩
          have hb_S : b ∈ S.val := hS ▸ hb
          have hsub_eq : eS ⟨b, hb⟩ = (⟨b, hb_S⟩ : S.val) := rfl
          exact ⟨hb_S, hb_S, hsub_eq ▸ (hrel_eqv a ⟨b, hb⟩).1 hrel⟩
      · rintro ⟨s, rfl⟩
        refine ⟨eS.symm s, ?_⟩
        ext b
        rw [mem_sep, mem_sep]
        constructor
        · rintro ⟨hb, hb', hrel⟩
          have hb_S : b ∈ S.val := hS ▸ hb
          have hsub_eq : (⟨b, hb'⟩ : cS.el) = eS.symm ⟨b, hb_S⟩ := rfl
          exact ⟨hb_S, hb_S, (hrel_eqv' s ⟨b, hb_S⟩).2 (hsub_eq ▸ hrel)⟩
        · rintro ⟨hb, hb', hrel⟩
          have hb_cS : b ∈ cS.el := hS.symm ▸ hb
          have hsub_eq : eS.symm ⟨b, hb⟩ = (⟨b, hb_cS⟩ : cS.el) := rfl
          exact ⟨hb_cS, hb_cS, hsub_eq ▸ (hrel_eqv' s ⟨b, hb⟩).1 hrel⟩
    let c : Cocone (F ⋙ (irSetProp true true κ).ι) :=
      (Cocone.precompose (diagramIsoParallelPair (F ⋙ (irSetProp true true κ).ι)).hom).obj
        (Cofork.ofπ (zfCoequalizerπ R S p q) (zfCoequalizerπ_condition R S p q))
    have hc : IsColimit c :=
      (IsColimit.precomposeHomEquiv
        (diagramIsoParallelPair (F ⋙ (irSetProp true true κ).ι)) _).symm
        (zfCoequalizerIsColimit R S p q)
    have hmem : irSetProp true true κ c.pt :=
      irSetProp_iff.2 ⟨cQ, IRCode.coeqCode_mem_irUniverse hκ hcR hcS p' q', hcoeq_set⟩
    exact createsColimitFullSubcategoryInclusion' F hc hmem

/-- `IRSetCat true true κ` has an initial object when `κ` is strongly inaccessible. -/
theorem hasInitial_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasInitial (IRSetCat true true κ) := by
  have : CreatesColimitsOfShape (Discrete.{0} PEmpty) (irSetProp true true κ).ι :=
    createsInitialIRSetInclusion hκ
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (irSetProp true true κ).ι

/-- `IRSetCat true true κ` has binary coproducts when `κ` is strongly inaccessible. -/
theorem hasBinaryCoproducts_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasBinaryCoproducts (IRSetCat true true κ) := by
  have : CreatesColimitsOfShape (Discrete WalkingPair) (irSetProp true true κ).ι :=
    createsBinaryCoproductsIRSetInclusion hκ
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (irSetProp true true κ).ι

/-- `IRSetCat true true κ` has coequalizers when `κ` is strongly inaccessible. -/
theorem hasCoequalizers_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasCoequalizers (IRSetCat true true κ) := by
  have : CreatesColimitsOfShape WalkingParallelPair (irSetProp true true κ).ι :=
    createsCoequalizersIRSetInclusion hκ
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (irSetProp true true κ).ι

/-- `IRSetCat true true κ` has all finite coproducts when `κ` is strongly inaccessible. -/
theorem hasFiniteCoproducts_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasFiniteCoproducts (IRSetCat true true κ) := by
  have : HasInitial (IRSetCat true true κ) := hasInitial_irSetCat hκ
  have : HasBinaryCoproducts (IRSetCat true true κ) := hasBinaryCoproducts_irSetCat hκ
  exact hasFiniteCoproducts_of_has_binary_and_initial

/-- The inclusion `(irSetProp true true κ).ι` creates finite coproducts when `κ` is strongly
inaccessible (`lem:finite-colim`). -/
@[instance_reducible]
noncomputable def createsFiniteCoproductsIRSetInclusion {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesFiniteCoproducts (irSetProp true true κ).ι where
  creates J _ := by
    have : CreatesColimitsOfShape (Discrete.{0} PEmpty) (irSetProp true true κ).ι :=
      createsInitialIRSetInclusion hκ
    have : CreatesColimitsOfShape (Discrete WalkingPair) (irSetProp true true κ).ι :=
      createsBinaryCoproductsIRSetInclusion hκ
    have : HasFiniteCoproducts (IRSetCat true true κ) := hasFiniteCoproducts_irSetCat hκ
    have : PreservesColimitsOfShape (Discrete.{0} PEmpty) (irSetProp true true κ).ι :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
    have : PreservesColimitsOfShape (Discrete WalkingPair) (irSetProp true true κ).ι :=
      preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
    have : PreservesFiniteCoproducts (irSetProp true true κ).ι :=
      ⟨fun _ ↦ PreservesFiniteCoproducts.of_preserves_binary_and_initial _ _⟩
    exact ⟨fun {K} ↦ createsColimitOfReflectsIsomorphismsOfPreserves⟩

/-- The inclusion `(irSetProp true true κ).ι : IRSetCat true true κ ⥤ ZFSetCat.{u}` creates all
finite colimits when `κ` is strongly inaccessible (`lem:finite-colim`). -/
@[instance_reducible]
noncomputable def createsFiniteColimitsIRSetInclusion {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) :
    CreatesFiniteColimits (irSetProp true true κ).ι := by
  have : CreatesColimitsOfShape WalkingParallelPair (irSetProp true true κ).ι :=
    createsCoequalizersIRSetInclusion hκ
  have : CreatesFiniteCoproducts (irSetProp true true κ).ι :=
    createsFiniteCoproductsIRSetInclusion hκ
  exact createsFiniteColimitsOfCreatesCoequalizersAndFiniteCoproducts (irSetProp true true κ).ι

/-- The inductive-recursive set category `IRSetCat true true κ` has all finite colimits when `κ` is
strongly inaccessible (`lem:finite-colim`). -/
theorem hasFiniteColimits_irSetCat {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    HasFiniteColimits (IRSetCat true true κ) := by
  have : CreatesFiniteColimits (irSetProp true true κ).ι :=
    createsFiniteColimitsIRSetInclusion hκ
  exact hasFiniteColimits_of_hasColimits_of_createsFiniteColimits (irSetProp true true κ).ι

/-- The inclusion `(irSetProp true true κ).ι : IRSetCat true true κ ⥤ ZFSetCat.{u}` preserves all
finite colimits when `κ` is strongly inaccessible (`lem:finite-colim`). -/
theorem preservesFiniteColimitsIRSetInclusion {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    PreservesFiniteColimits (irSetProp true true κ).ι := by
  have : CreatesFiniteColimits (irSetProp true true κ).ι :=
    createsFiniteColimitsIRSetInclusion hκ
  exact preservesFiniteColimits_of_createsFiniteColimits_and_hasFiniteColimits
    (irSetProp true true κ).ι

/-- Every finite diagram `D : J ⥤ IRSetCat true true κ` has a colimit decoded from a code
`c ∈ irUniverse true true κ` (`lem:finite-colim`). -/
theorem exists_irCode_colimit_of_finiteDiagram {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {J : Type} [SmallCategory J] [FinCategory J] (D : J ⥤ IRSetCat true true κ) :
    let : HasFiniteColimits (IRSetCat true true κ) := hasFiniteColimits_irSetCat hκ
    ∃ c ∈ irUniverse true true κ, (colimit D).obj.val = c.el := by
  have : HasFiniteColimits (IRSetCat true true κ) := hasFiniteColimits_irSetCat hκ
  obtain ⟨c, hc, hce⟩ := irSetProp_iff.1 (colimit D).property
  exact ⟨c, hc, hce.symm⟩

end IRSetColimits

end IRSetCategory

/-! ### 2. Universe tower, lift operator, cumulativity, and `cor:lift-pi` -/

section UniverseTower

/-- Unfolding equation for `universeTowerAt`. -/
theorem universeTowerAt_def (κ : ℕ → Cardinal.{u}) (i : ℕ) :
    universeTowerAt κ i = V_ (κ i).ord :=
  rfl

/-- Membership characterization for `universeTowerAt`. -/
@[simp, grind =]
theorem mem_universeTowerAt_iff {κ : ℕ → Cardinal.{u}} {i : ℕ} {x : ZFSet.{u}} :
    x ∈ universeTowerAt κ i ↔ x.rank < (κ i).ord := by
  rw [universeTowerAt_def, mem_vonNeumann]

/-- When `(κ i).IsInaccessible`, `universeTowerAt κ i` is a Grothendieck universe. -/
theorem isGrothendieckUniverse_universeTowerAt {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hκ : (κ i).IsInaccessible) : IsGrothendieckUniverse (universeTowerAt κ i) :=
  universeTowerAt_def κ i ▸ hκ.isGrothendieckUniverse_vonNeumann_ord

/-- When `(κ i).IsInaccessible`, `universeTowerAt κ i` is nonempty. -/
theorem nonempty_universeTowerAt {κ : ℕ → Cardinal.{u}} {i : ℕ}
    (hκ : (κ i).IsInaccessible) : (universeTowerAt κ i).Nonempty :=
  ⟨ZFSet.omega, universeTowerAt_def κ i ▸ hκ.omega_mem_vonNeumann_ord⟩

/-- For `i < j`, `universeTowerAt κ i` is an element of `universeTowerAt κ j`. -/
theorem universeTowerAt_mem_of_lt {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i < j) : universeTowerAt κ i ∈ universeTowerAt κ j := by
  rw [mem_universeTowerAt_iff, universeTowerAt_def, rank_vonNeumann, Cardinal.ord_lt_ord]
  exact hκ hij

/-- For `i < j`, `universeTowerAt κ i` is a strict subset of `universeTowerAt κ j`
(`def:universe-tower`). -/
theorem universeTowerAt_ssubset_of_lt {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i < j) : universeTowerAt κ i ⊂ universeTowerAt κ j :=
  ⟨universeTowerAt_subset_of_le hκ hij.le, fun hsub ↦
    mem_irrefl _ (hsub (universeTowerAt_mem_of_lt hκ hij))⟩

/-- Unfolding equation for `liftMap`. -/
theorem liftMap_def {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (x : universeTowerAt κ i) :
    liftMap hκ hij x = ⟨x.1, universeTowerAt_subset_of_le hκ hij x.2⟩ :=
  rfl

/-- `liftMap` acts as the identity on underlying `ZFSet` values. -/
@[simp]
theorem liftMap_coe {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (x : universeTowerAt κ i) :
    ((liftMap hκ hij x : universeTowerAt κ j) : ZFSet.{u}) = x.1 :=
  rfl

/-- `liftMap` on `i ≤ i` is the identity map. -/
@[simp]
theorem liftMap_id {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i : ℕ}
    (x : universeTowerAt κ i) :
    liftMap hκ (le_refl i) x = x :=
  rfl

/-- Composition of `liftMap` along `i ≤ j ≤ k` equals `liftMap` along `i ≤ k`. -/
@[simp]
theorem liftMap_comp {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (x : universeTowerAt κ i) :
    liftMap hκ hjk (liftMap hκ hij x) = liftMap hκ (hij.trans hjk) x :=
  rfl

/-- Unfolding equation for `towerLiftFunctor` (`def:lift`). -/
theorem towerLiftFunctor_def {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j) :
    towerLiftFunctor hκ hij = UniverseSetCat.liftFunctor (universeTowerAt_subset_of_le hκ hij) :=
  rfl

/-- Object action of `towerLiftFunctor`. -/
@[simp]
theorem towerLiftFunctor_obj {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (X : UniverseSetCat (universeTowerAt κ i)) :
    (towerLiftFunctor hκ hij).obj X = ⟨X.obj, universeTowerAt_subset_of_le hκ hij X.property⟩ :=
  rfl

/-- Morphism action of `towerLiftFunctor`. -/
@[simp]
theorem towerLiftFunctor_map {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    {X Y : UniverseSetCat (universeTowerAt κ i)} (f : X ⟶ Y) :
    (towerLiftFunctor hκ hij).map f =
      ObjectProperty.homMk (X := (towerLiftFunctor hκ hij).obj X)
        (Y := (towerLiftFunctor hκ hij).obj Y) f.hom :=
  rfl

/-- Preservation of `zfPi` under `liftMap` as an equality in `ZFSet.{u}` (`cor:lift-pi`). -/
theorem liftMap_zfPi_coe {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (hpi : zfPi A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i) :
    ((liftMap hκ hij ⟨zfPi A.1 (fun a ↦ (B a).1), hpi⟩ : universeTowerAt κ j) : ZFSet.{u}) =
      zfPi (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1) :=
  rfl

/-- Preservation of `zfPi` under `liftMap` as an equality in `universeTowerAt κ j`
(`cor:lift-pi`). -/
theorem liftMap_zfPi {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (hpi : zfPi A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i) :
    liftMap hκ hij ⟨zfPi A.1 (fun a ↦ (B a).1), hpi⟩ =
      ⟨zfPi (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hpi⟩ :=
  rfl

/-- Unconditional `cor:lift-pi` for `zfPi` when `(κ i).IsInaccessible`, discharging membership
in `universeTowerAt κ i` automatically. -/
theorem liftMap_zfPi_of_isInaccessible {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i ≤ j) (hκi : (κ i).IsInaccessible)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i) :
    have hpi : zfPi A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i :=
      @zfPi_mem_of_isGrothendieckUniverse (universeTowerAt κ i)
        (isGrothendieckUniverse_universeTowerAt hκi) A.1 A.2
        (fun a ↦ (B a).1) (fun a ↦ (B a).2)
    liftMap hκ hij ⟨zfPi A.1 (fun a ↦ (B a).1), hpi⟩ =
      ⟨zfPi (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hpi⟩ :=
  rfl

/-- Preservation of `zfSigma` under `liftMap`. -/
theorem liftMap_zfSigma {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (hsig : zfSigma A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i) :
    liftMap hκ hij ⟨zfSigma A.1 (fun a ↦ (B a).1), hsig⟩ =
      ⟨zfSigma (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hsig⟩ :=
  rfl

/-- Unconditional preservation of `zfSigma` under `liftMap` when `(κ i).IsInaccessible`. -/
theorem liftMap_zfSigma_of_isInaccessible {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i ≤ j) (hκi : (κ i).IsInaccessible)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i) :
    have hsig : zfSigma A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i :=
      @zfSigma_mem_of_isGrothendieckUniverse (universeTowerAt κ i)
        (isGrothendieckUniverse_universeTowerAt hκi) A.1 A.2
        (fun a ↦ (B a).1) (fun a ↦ (B a).2)
    liftMap hκ hij ⟨zfSigma A.1 (fun a ↦ (B a).1), hsig⟩ =
      ⟨zfSigma (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hsig⟩ :=
  rfl

/-- Preservation of `zfId` under `liftMap`. -/
theorem liftMap_zfId {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (U : universeTowerAt κ i) (s t : ZFSet.{u})
    (hid : zfId U.1 s t ∈ universeTowerAt κ i) :
    liftMap hκ hij ⟨zfId U.1 s t, hid⟩ =
      ⟨zfId (liftMap hκ hij U).1 s t, universeTowerAt_subset_of_le hκ hij hid⟩ :=
  rfl

/-- Unconditional preservation of `zfId` under `liftMap` when `(κ i).IsInaccessible`. -/
theorem liftMap_zfId_of_isInaccessible {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i ≤ j) (hκi : (κ i).IsInaccessible)
    (U : universeTowerAt κ i) (s t : ZFSet.{u}) :
    have hid : zfId U.1 s t ∈ universeTowerAt κ i :=
      @zfId_mem_of_isGrothendieckUniverse (universeTowerAt κ i)
        (isGrothendieckUniverse_universeTowerAt hκi) (nonempty_universeTowerAt hκi) U.1 s t
    liftMap hκ hij ⟨zfId U.1 s t, hid⟩ =
      ⟨zfId (liftMap hκ hij U).1 s t, universeTowerAt_subset_of_le hκ hij hid⟩ :=
  rfl

/-- Preservation of `zfW` under `liftMap`. -/
theorem liftMap_zfW {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i)
    (hw : zfW A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i) :
    liftMap hκ hij ⟨zfW A.1 (fun a ↦ (B a).1), hw⟩ =
      ⟨zfW (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hw⟩ :=
  rfl

/-- Unconditional preservation of `zfW` under `liftMap` when `(κ i).IsInaccessible`. -/
theorem liftMap_zfW_of_isInaccessible {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ)
    {i j : ℕ} (hij : i ≤ j) (hκi : (κ i).IsInaccessible)
    (A : universeTowerAt κ i) (B : A.1 → universeTowerAt κ i) :
    have hw : zfW A.1 (fun a ↦ (B a).1) ∈ universeTowerAt κ i :=
      @zfW_mem_of_isGrothendieckUniverse (universeTowerAt κ i)
        (isGrothendieckUniverse_universeTowerAt hκi)
        (universeTowerAt_def κ i ▸ hκi.omega_mem_vonNeumann_ord)
        A.1 A.2 (fun a ↦ (B a).1) (fun a ↦ (B a).2)
    liftMap hκ hij ⟨zfW A.1 (fun a ↦ (B a).1), hw⟩ =
      ⟨zfW (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1),
        universeTowerAt_subset_of_le hκ hij hw⟩ :=
  rfl

/-- Naturality of `liftMap` on maps, categorical morphisms, and internal function graphs
(`cor:lift-pi`). -/
theorem liftMap_fun_naturality {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    {A B : universeTowerAt κ i} (f : A.1 → B.1)
    (hf : zfGraph (fun a ↦ (f a).1) ∈ universeTowerAt κ i) :
    (liftMap hκ hij ⟨zfGraph (fun a ↦ (f a).1), hf⟩ : ZFSet.{u}) =
        zfGraph (fun a : (liftMap hκ hij A).1 ↦ (f a).1) ∧
      (∀ (X Y : UniverseSetCat (universeTowerAt κ i)) (g : X ⟶ Y),
        ((towerLiftFunctor hκ hij).map g).hom = g.hom) ∧
      (∀ {C : universeTowerAt κ i} (g : B.1 → C.1)
          (hgf : zfGraph (fun x ↦ (g (f x)).1) ∈ universeTowerAt κ i) (a : A.1),
        zfApply (liftMap hκ hij ⟨zfGraph (fun x ↦ (g (f x)).1), hgf⟩).1 a.1 =
          zfApply (zfGraph (fun y ↦ (g y).1))
            (zfApply (liftMap hκ hij ⟨zfGraph (fun x ↦ (f x).1), hf⟩).1 a.1)) := by
  refine ⟨rfl, fun _ _ _ ↦ rfl, fun g hgf a ↦ ?_⟩
  rw [liftMap_coe, liftMap_coe, zfApply_zfGraph, zfApply_zfGraph, zfApply_zfGraph]

/-- Naturality of `cor:lift-pi` with respect to reindexing `u : A' → A` and fiberwise maps
`v : ∀ a', B (u a') → B' a'` on `zfPi`. -/
theorem liftMap_zfPi_naturality {κ : ℕ → Cardinal.{u}} (hκ : StrictMono κ) {i j : ℕ} (hij : i ≤ j)
    {A A' : universeTowerAt κ i} {B : A.1 → universeTowerAt κ i}
    {B' : A'.1 → universeTowerAt κ i} (u : A'.1 → A.1)
    (v : ∀ a' : A'.1, (B (u a')).1 → (B' a').1)
    (hpi' : zfPi A'.1 (fun a' ↦ (B' a').1) ∈ universeTowerAt κ i)
    (s : zfPi A.1 (fun a ↦ (B a).1)) :
    let reindex : zfPi A.1 (fun a ↦ (B a).1) → zfPi A'.1 (fun a' ↦ (B' a').1) := fun f ↦
      (zfPiEquiv A'.1 fun a' ↦ (B' a').1).symm fun a' ↦
        v a' (zfPiEquiv A.1 (fun a ↦ (B a).1) f (u a'))
    (liftMap hκ hij ⟨(reindex s).1,
        (isTransitive_vonNeumann (κ i).ord).mem_trans (reindex s).2 hpi'⟩ : ZFSet.{u}) =
      ((zfPiEquiv (liftMap hκ hij A').1 (fun a' ↦ (liftMap hκ hij (B' a')).1)).symm
        (fun a' ↦ v a' (zfPiEquiv (liftMap hκ hij A).1 (fun a ↦ (liftMap hκ hij (B a)).1)
          s (u a'))) : ZFSet.{u}) :=
  rfl

/-- Every strictly increasing sequence of strongly inaccessible cardinals defines a cumulative
universe tower (`thm:universe-tower-existence` (1)). -/
theorem isCumulative_universeTower (κ : ℕ → Cardinal.{u}) (hκ_mono : StrictMono κ)
    (hκ_inacc : ∀ i, (κ i).IsInaccessible) : IsCumulative κ hκ_mono where
  preserves_zfPi hij A B hpi := liftMap_zfPi_coe hκ_mono hij.le A B hpi
  preserves_zfSigma _ _ _ _ := rfl
  preserves_zfId _ _ _ _ _ := rfl
  preserves_zfW _ _ _ _ := rfl
  preserves_finiteLimits {i j} hij := by
    have : IsGrothendieckUniverse (universeTowerAt κ i) :=
      isGrothendieckUniverse_universeTowerAt (hκ_inacc i)
    have : IsGrothendieckUniverse (universeTowerAt κ j) :=
      isGrothendieckUniverse_universeTowerAt (hκ_inacc j)
    exact UniverseSetCat.preservesFiniteLimits_liftFunctor
      (nonempty_universeTowerAt (hκ_inacc i))
      (nonempty_universeTowerAt (hκ_inacc j))
      (universeTowerAt_subset_of_le hκ_mono hij.le)
  preserves_finiteColimits {i j} hij := by
    have : IsGrothendieckUniverse (universeTowerAt κ i) :=
      isGrothendieckUniverse_universeTowerAt (hκ_inacc i)
    have : IsGrothendieckUniverse (universeTowerAt κ j) :=
      isGrothendieckUniverse_universeTowerAt (hκ_inacc j)
    exact UniverseSetCat.preservesFiniteColimits_liftFunctor
      (nonempty_universeTowerAt (hκ_inacc i))
      (nonempty_universeTowerAt (hκ_inacc j))
      (universeTowerAt_subset_of_le hκ_mono hij.le)

end UniverseTower

end Papers.arxiv_2506_21653

end
