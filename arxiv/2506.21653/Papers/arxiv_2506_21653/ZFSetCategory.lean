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
public import Papers.arxiv_2506_21653.Defs
public import Papers.arxiv_2506_21653.ZFCFiniteFormers

/-!
# The Category `ZFSetCat` and Its Finite Limits and Colimits (`arXiv:2506.21653`)

Morphism API for `ZFSetCat` (including the canonical bijection between `ZFSetCat` morphisms and
internal ZFC function spaces `ZFSet.funs`), explicit primitive limits and colimits (terminal and
initial objects, binary products and coproducts, equalizers and coequalizers), Mac Lane's finite
(co)limit generation theorems (`lem:maclane`), finite completeness and cocompleteness of
`ZFSetCat`, and explicit pullback limit cones and pushout colimit cocones built from `zfPullback`
and `zfPushout`.
-/

public section

universe u

namespace Papers.arxiv_2506_21653

open ZFSet CategoryTheory CategoryTheory.Limits

/-! ### 1. Morphism API for `ZFSetCat` -/

section Morphisms

/-- Extensionality for morphisms in `ZFSetCat`. -/
@[ext]
theorem zfSetCat_hom_ext {X Y : ZFSetCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.val, f x = g x) : f = g :=
  funext h

/-- Evaluation of the identity morphism in `ZFSetCat`. -/
@[simp]
theorem zfSetCat_id_apply (X : ZFSetCat.{u}) (x : X.val) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Evaluation of composition of morphisms in `ZFSetCat`. -/
@[simp]
theorem zfSetCat_comp_apply {X Y Z : ZFSetCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.val) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Canonical equivalence between `ZFSetCat` morphisms `X ⟶ Y` and internal ZFC function graphs
`ZFSet.funs X.val Y.val`. -/
noncomputable def zfSetCatHomEquivFuns (X Y : ZFSetCat.{u}) :
    (X ⟶ Y) ≃ ZFSet.funs X.val Y.val :=
  zfFuncEquiv X.val Y.val

/-- Unfolding equation for `zfSetCatHomEquivFuns`. -/
theorem zfSetCatHomEquivFuns_def (X Y : ZFSetCat.{u}) :
    zfSetCatHomEquivFuns X Y = zfFuncEquiv X.val Y.val := by
  rfl

/-- Forward evaluation of `zfSetCatHomEquivFuns` as a ZFC function graph. -/
@[simp]
theorem zfSetCatHomEquivFuns_apply (X Y : ZFSetCat.{u}) (f : X ⟶ Y) :
    (zfSetCatHomEquivFuns X Y f : ZFSet.{u}) = zfGraph fun a ↦ (f a).1 :=
  zfFuncEquiv_apply X.val Y.val f

/-- Inverse evaluation of `zfSetCatHomEquivFuns` via internal ZFC function application. -/
@[simp]
theorem zfSetCatHomEquivFuns_symm_apply (X Y : ZFSetCat.{u})
    (g : ZFSet.funs X.val Y.val) (a : X.val) :
    ((zfSetCatHomEquivFuns X Y).symm g a : ZFSet.{u}) = zfApply g.1 a.1 :=
  zfFuncEquiv_symm_apply X.val Y.val g a

end Morphisms

/-! ### 2. Primitive Limits and Finite Limits in `ZFSetCat` -/

section Limits

/-- The singleton ZFC set `ZFSetCat.mk zfStar.{u}` is terminal in `ZFSetCat.{u}`. -/
def zfStarIsTerminal : IsTerminal (ZFSetCat.mk zfStar.{u}) :=
  IsTerminal.ofUniqueHom
    (fun _ _ ↦ ⟨∅, mem_zfStar_iff.2 rfl⟩)
    (fun _ m ↦ funext fun x ↦ Subtype.ext (mem_zfStar_iff.1 (m x).2))

/-- `ZFSetCat.{u}` has a terminal object. -/
instance instHasTerminalZFSetCat : HasTerminal ZFSetCat.{u} :=
  zfStarIsTerminal.hasTerminal

/-- First projection from the ZFC product `ZFSet.prod X.val Y.val` in `ZFSetCat`. -/
noncomputable def zfProdFst (X Y : ZFSetCat.{u}) :
    ZFSetCat.mk (ZFSet.prod X.val Y.val) ⟶ X :=
  fun p ↦ (zfProdEquiv X.val Y.val p).1

/-- Second projection from the ZFC product `ZFSet.prod X.val Y.val` in `ZFSetCat`. -/
noncomputable def zfProdSnd (X Y : ZFSetCat.{u}) :
    ZFSetCat.mk (ZFSet.prod X.val Y.val) ⟶ Y :=
  fun p ↦ (zfProdEquiv X.val Y.val p).2

/-- Unfolding equation for `zfProdFst`. -/
theorem zfProdFst_def (X Y : ZFSetCat.{u}) :
    zfProdFst X Y = fun p ↦ (zfProdEquiv X.val Y.val p).1 := by
  rfl

/-- Unfolding equation for `zfProdSnd`. -/
theorem zfProdSnd_def (X Y : ZFSetCat.{u}) :
    zfProdSnd X Y = fun p ↦ (zfProdEquiv X.val Y.val p).2 := by
  rfl

/-- The binary fan over `ZFSetCat.mk (ZFSet.prod X.val Y.val)` is a limit cone. -/
noncomputable def zfProdIsLimit (X Y : ZFSetCat.{u}) :
    IsLimit (BinaryFan.mk (zfProdFst X Y) (zfProdSnd X Y)) :=
  BinaryFan.IsLimit.mk _
    (fun {T} (f : T ⟶ X) (g : T ⟶ Y) t ↦ (zfProdEquiv X.val Y.val).symm (f t, g t))
    (fun _ _ ↦ funext fun t ↦ by simp [zfProdFst_def])
    (fun _ _ ↦ funext fun t ↦ by simp [zfProdSnd_def])
    (fun {T} f g m hm₁ hm₂ ↦ funext fun t ↦ by
      apply (zfProdEquiv X.val Y.val).injective
      apply Prod.ext
      · simpa [zfProdFst_def] using congrFun hm₁ t
      · simpa [zfProdSnd_def] using congrFun hm₂ t)

/-- `ZFSetCat.{u}` has binary products. -/
instance instHasBinaryProductsZFSetCat : HasBinaryProducts ZFSetCat.{u} := by
  have : ∀ {X Y : ZFSetCat.{u}}, HasLimit (Limits.pair X Y) :=
    fun {X Y} ↦ HasLimit.mk ⟨_, zfProdIsLimit X Y⟩
  exact hasBinaryProducts_of_hasLimit_pair ZFSetCat.{u}

/-- Canonical inclusion of `zfEqualizer X.val Y.val f g` into `X`. -/
def zfEqualizerι (X Y : ZFSetCat.{u}) (f g : X ⟶ Y) :
    ZFSetCat.mk (zfEqualizer X.val Y.val f g) ⟶ X :=
  fun a ↦ (zfEqualizerEquiv X.val Y.val f g a).1

/-- Unfolding equation for `zfEqualizerι`. -/
theorem zfEqualizerι_def (X Y : ZFSetCat.{u}) (f g : X ⟶ Y) :
    zfEqualizerι X Y f g = fun a ↦ (zfEqualizerEquiv X.val Y.val f g a).1 := by
  rfl

/-- Compatibility condition of `zfEqualizerι` with `f` and `g`. -/
theorem zfEqualizerι_condition (X Y : ZFSetCat.{u}) (f g : X ⟶ Y) :
    zfEqualizerι X Y f g ≫ f = zfEqualizerι X Y f g ≫ g :=
  funext fun a ↦ (zfEqualizerEquiv X.val Y.val f g a).2

/-- The fork over `ZFSetCat.mk (zfEqualizer X.val Y.val f g)` is a limit cone. -/
def zfEqualizerIsLimit (X Y : ZFSetCat.{u}) (f g : X ⟶ Y) :
    IsLimit (Fork.ofι (zfEqualizerι X Y f g) (zfEqualizerι_condition X Y f g)) :=
  Fork.IsLimit.mk' _ fun s ↦
    ⟨fun t ↦ (zfEqualizerEquiv X.val Y.val f g).symm ⟨s.ι t, congrFun s.condition t⟩,
      funext fun t ↦ by
        change (zfEqualizerι X Y f g)
          ((zfEqualizerEquiv X.val Y.val f g).symm ⟨s.ι t, congrFun s.condition t⟩) = s.ι t
        rw [zfEqualizerι_def]
        exact congrArg Subtype.val
          ((zfEqualizerEquiv X.val Y.val f g).apply_symm_apply ⟨s.ι t, congrFun s.condition t⟩),
      fun {m} hm ↦ funext fun t ↦ (zfEqualizerEquiv X.val Y.val f g).injective <| Subtype.ext <| by
        have hm' := congrFun hm t
        rw [zfSetCat_comp_apply, Fork.ι_ofι, zfEqualizerι_def] at hm'
        exact hm'.trans (congrArg Subtype.val
          ((zfEqualizerEquiv X.val Y.val f g).apply_symm_apply
            ⟨s.ι t, congrFun s.condition t⟩)).symm⟩

/-- `ZFSetCat.{u}` has equalizers. -/
instance instHasEqualizersZFSetCat : HasEqualizers ZFSetCat.{u} := by
  have : ∀ {X Y : ZFSetCat.{u}} {f g : X ⟶ Y}, HasLimit (parallelPair f g) :=
    fun {X Y f g} ↦ HasLimit.mk ⟨_, zfEqualizerIsLimit X Y f g⟩
  exact hasEqualizers_of_hasLimit_parallelPair ZFSetCat.{u}

/-- `ZFSetCat.{u}` has all finite products. -/
instance instHasFiniteProductsZFSetCat : HasFiniteProducts ZFSetCat.{u} :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- Dual of Mac Lane's finite limit generation theorem: any category with a terminal object,
binary products, and equalizers has all finite limits. -/
theorem hasFiniteLimits_of_terminal_binaryProducts_equalizers
    {C : Type*} [Category* C] [HasTerminal C] [HasBinaryProducts C] [HasEqualizers C] :
    HasFiniteLimits C := by
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- `ZFSetCat.{u}` has all finite limits. -/
instance instHasFiniteLimitsZFSetCat : HasFiniteLimits ZFSetCat.{u} :=
  hasFiniteLimits_of_terminal_binaryProducts_equalizers

end Limits

/-! ### 3. Primitive Colimits and Finite Colimits in `ZFSetCat` -/

section Colimits

/-- The empty ZFC set `ZFSetCat.mk zfEmpty.{u}` is initial in `ZFSetCat.{u}`. -/
def zfEmptyIsInitial : IsInitial (ZFSetCat.mk zfEmpty.{u}) :=
  IsInitial.ofUniqueHom
    (fun _ x ↦ (mem_zfEmpty_iff.1 x.2).elim)
    (fun _ _ ↦ funext fun x ↦ (mem_zfEmpty_iff.1 x.2).elim)

/-- `ZFSetCat.{u}` has an initial object. -/
instance instHasInitialZFSetCat : HasInitial ZFSetCat.{u} :=
  zfEmptyIsInitial.hasInitial

/-- Left coprojection into `ZFSetCat.mk (zfCoprod X.val Y.val)`. -/
noncomputable def zfCoprodInl (X Y : ZFSetCat.{u}) :
    X ⟶ ZFSetCat.mk (zfCoprod X.val Y.val) :=
  fun x ↦ (zfCoprodEquiv X.val Y.val).symm (Sum.inl x)

/-- Right coprojection into `ZFSetCat.mk (zfCoprod X.val Y.val)`. -/
noncomputable def zfCoprodInr (X Y : ZFSetCat.{u}) :
    Y ⟶ ZFSetCat.mk (zfCoprod X.val Y.val) :=
  fun y ↦ (zfCoprodEquiv X.val Y.val).symm (Sum.inr y)

/-- Unfolding equation for `zfCoprodInl`. -/
theorem zfCoprodInl_def (X Y : ZFSetCat.{u}) :
    zfCoprodInl X Y = fun x ↦ (zfCoprodEquiv X.val Y.val).symm (Sum.inl x) := by
  rfl

/-- Unfolding equation for `zfCoprodInr`. -/
theorem zfCoprodInr_def (X Y : ZFSetCat.{u}) :
    zfCoprodInr X Y = fun y ↦ (zfCoprodEquiv X.val Y.val).symm (Sum.inr y) := by
  rfl

/-- The binary cofan over `ZFSetCat.mk (zfCoprod X.val Y.val)` is a colimit cocone. -/
noncomputable def zfCoprodIsColimit (X Y : ZFSetCat.{u}) :
    IsColimit (BinaryCofan.mk (zfCoprodInl X Y) (zfCoprodInr X Y)) :=
  BinaryCofan.IsColimit.mk _
    (fun {T} (f : X ⟶ T) (g : Y ⟶ T) z ↦ Sum.elim f g (zfCoprodEquiv X.val Y.val z))
    (fun _ _ ↦ funext fun x ↦ by simp [zfCoprodInl_def])
    (fun _ _ ↦ funext fun y ↦ by simp [zfCoprodInr_def])
    (fun {T} f g m hm₁ hm₂ ↦ funext fun z ↦ by
      obtain ⟨s, rfl⟩ := (zfCoprodEquiv X.val Y.val).symm.surjective z
      cases s with
      | inl x => simpa [zfCoprodInl_def] using congrFun hm₁ x
      | inr y => simpa [zfCoprodInr_def] using congrFun hm₂ y)

/-- `ZFSetCat.{u}` has binary coproducts. -/
instance instHasBinaryCoproductsZFSetCat : HasBinaryCoproducts ZFSetCat.{u} := by
  have : ∀ {X Y : ZFSetCat.{u}}, HasColimit (Limits.pair X Y) :=
    fun {X Y} ↦ HasColimit.mk ⟨_, zfCoprodIsColimit X Y⟩
  exact hasBinaryCoproducts_of_hasColimit_pair ZFSetCat.{u}

/-- Canonical quotient map from `S` to `ZFSetCat.mk (zfCoequalizer R.val S.val p q)`. -/
noncomputable def zfCoequalizerπ (R S : ZFSetCat.{u}) (p q : R ⟶ S) :
    S ⟶ ZFSetCat.mk (zfCoequalizer R.val S.val p q) :=
  fun s ↦ (zfCoequalizerEquiv R.val S.val p q).symm (Quot.mk _ s)

/-- Unfolding equation for `zfCoequalizerπ`. -/
theorem zfCoequalizerπ_def (R S : ZFSetCat.{u}) (p q : R ⟶ S) :
    zfCoequalizerπ R S p q = fun s ↦ (zfCoequalizerEquiv R.val S.val p q).symm (Quot.mk _ s) := by
  rfl

/-- Coequalizing relation for `zfCoequalizerπ`. -/
theorem zfCoequalizerπ_condition (R S : ZFSetCat.{u}) (p q : R ⟶ S) :
    p ≫ zfCoequalizerπ R S p q = q ≫ zfCoequalizerπ R S p q :=
  funext fun r ↦ congrArg (zfCoequalizerEquiv R.val S.val p q).symm (Quot.sound ⟨r, rfl, rfl⟩)

/-- The cofork over `ZFSetCat.mk (zfCoequalizer R.val S.val p q)` is a colimit cocone. -/
noncomputable def zfCoequalizerIsColimit (R S : ZFSetCat.{u}) (p q : R ⟶ S) :
    IsColimit (Cofork.ofπ (zfCoequalizerπ R S p q) (zfCoequalizerπ_condition R S p q)) :=
  Cofork.IsColimit.mk' _ fun s ↦
    ⟨fun z ↦ Quot.lift s.π (by rintro _ _ ⟨r, rfl, rfl⟩; exact congrFun s.condition r)
        (zfCoequalizerEquiv R.val S.val p q z),
      funext fun x ↦ by
        rw [zfSetCat_comp_apply, Cofork.π_ofπ, zfCoequalizerπ_def, Equiv.apply_symm_apply],
      fun {m} hm ↦ funext fun z ↦ by
        obtain ⟨q₀, rfl⟩ := (zfCoequalizerEquiv R.val S.val p q).symm.surjective z
        refine Quot.inductionOn q₀ fun x ↦ ?_
        have hm' := congrFun hm x
        rw [zfSetCat_comp_apply, Cofork.π_ofπ, zfCoequalizerπ_def] at hm'
        rw [Equiv.apply_symm_apply]
        exact hm'⟩

/-- `ZFSetCat.{u}` has coequalizers. -/
instance instHasCoequalizersZFSetCat : HasCoequalizers ZFSetCat.{u} := by
  have : ∀ {R S : ZFSetCat.{u}} {p q : R ⟶ S}, HasColimit (parallelPair p q) :=
    fun {R S p q} ↦ HasColimit.mk ⟨_, zfCoequalizerIsColimit R S p q⟩
  exact hasCoequalizers_of_hasColimit_parallelPair ZFSetCat.{u}

/-- Mac Lane finite colimit generation: any category with an initial object, binary coproducts,
and coequalizers has all finite colimits. -/
theorem hasFiniteColimits_of_initial_binaryCoproducts_coequalizers
    {C : Type*} [Category* C] [HasInitial C] [HasBinaryCoproducts C] [HasCoequalizers C] :
    HasFiniteColimits C := by
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_has_binary_and_initial
  exact hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

/-- `ZFSetCat.{u}` has all finite coproducts. -/
instance instHasFiniteCoproductsZFSetCat : HasFiniteCoproducts ZFSetCat.{u} :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- `ZFSetCat.{u}` has all finite colimits. -/
instance instHasFiniteColimitsZFSetCat : HasFiniteColimits ZFSetCat.{u} :=
  hasFiniteColimits_of_initial_binaryCoproducts_coequalizers

end Colimits

/-! ### 4. Explicit Pullback Cone and Pushout Cocone in `ZFSetCat` -/

section PullbacksAndPushouts

/-- First projection from the explicit ZFC pullback
`ZFSetCat.mk (zfPullback X.val Y.val Z.val f g)`. -/
noncomputable def zfPullbackFst (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    ZFSetCat.mk (zfPullback X.val Y.val Z.val f g) ⟶ X :=
  fun p ↦ (zfPullbackEquiv X.val Y.val Z.val f g p).1.1

/-- Second projection from the explicit ZFC pullback
`ZFSetCat.mk (zfPullback X.val Y.val Z.val f g)`. -/
noncomputable def zfPullbackSnd (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    ZFSetCat.mk (zfPullback X.val Y.val Z.val f g) ⟶ Y :=
  fun p ↦ (zfPullbackEquiv X.val Y.val Z.val f g p).1.2

/-- Unfolding equation for `zfPullbackFst`. -/
theorem zfPullbackFst_def (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    zfPullbackFst X Y Z f g = fun p ↦ (zfPullbackEquiv X.val Y.val Z.val f g p).1.1 := by
  rfl

/-- Unfolding equation for `zfPullbackSnd`. -/
theorem zfPullbackSnd_def (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    zfPullbackSnd X Y Z f g = fun p ↦ (zfPullbackEquiv X.val Y.val Z.val f g p).1.2 := by
  rfl

/-- Commutativity of the explicit ZFC pullback square `zfPullbackFst ≫ f = zfPullbackSnd ≫ g`. -/
theorem zfPullbackCondition (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    zfPullbackFst X Y Z f g ≫ f = zfPullbackSnd X Y Z f g ≫ g :=
  funext fun p ↦ (zfPullbackEquiv X.val Y.val Z.val f g p).2

/-- The pullback cone over `ZFSetCat.mk (zfPullback X.val Y.val Z.val f g)` is a limit cone. -/
noncomputable def zfPullbackIsLimit (X Y Z : ZFSetCat.{u}) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (PullbackCone.mk (zfPullbackFst X Y Z f g) (zfPullbackSnd X Y Z f g)
      (zfPullbackCondition X Y Z f g)) :=
  PullbackCone.IsLimit.mk _
    (fun s t ↦ (zfPullbackEquiv X.val Y.val Z.val f g).symm
      ⟨(s.fst t, s.snd t), congrFun s.condition t⟩)
    (fun s ↦ funext fun t ↦ by simp [zfPullbackFst_def])
    (fun s ↦ funext fun t ↦ by simp [zfPullbackSnd_def])
    (fun s m hm₁ hm₂ ↦ funext fun t ↦ by
      apply (zfPullbackEquiv X.val Y.val Z.val f g).injective
      apply Subtype.ext
      apply Prod.ext
      · simpa [zfPullbackFst_def] using congrFun hm₁ t
      · simpa [zfPullbackSnd_def] using congrFun hm₂ t)

/-- Left injection into the explicit ZFC pushout `ZFSetCat.mk (zfPushout Z.val X.val Y.val f g)`. -/
noncomputable def zfPushoutInl (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    X ⟶ ZFSetCat.mk (zfPushout Z.val X.val Y.val f g) :=
  fun x ↦ (zfPushoutEquiv Z.val X.val Y.val f g).symm (Quot.mk _ (Sum.inl x))

/-- Right injection into the explicit ZFC pushout `ZFSetCat.mk (zfPushout Z.val X.val Y.val f g)`.
-/
noncomputable def zfPushoutInr (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    Y ⟶ ZFSetCat.mk (zfPushout Z.val X.val Y.val f g) :=
  fun y ↦ (zfPushoutEquiv Z.val X.val Y.val f g).symm (Quot.mk _ (Sum.inr y))

/-- Unfolding equation for `zfPushoutInl`. -/
theorem zfPushoutInl_def (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    zfPushoutInl Z X Y f g =
      fun x ↦ (zfPushoutEquiv Z.val X.val Y.val f g).symm (Quot.mk _ (Sum.inl x)) := by
  rfl

/-- Unfolding equation for `zfPushoutInr`. -/
theorem zfPushoutInr_def (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    zfPushoutInr Z X Y f g =
      fun y ↦ (zfPushoutEquiv Z.val X.val Y.val f g).symm (Quot.mk _ (Sum.inr y)) := by
  rfl

/-- Commutativity of the explicit ZFC pushout square `f ≫ zfPushoutInl = g ≫ zfPushoutInr`. -/
theorem zfPushoutCondition (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    f ≫ zfPushoutInl Z X Y f g = g ≫ zfPushoutInr Z X Y f g :=
  funext fun z ↦ congrArg (zfPushoutEquiv Z.val X.val Y.val f g).symm (Quot.sound ⟨z, rfl, rfl⟩)

/-- The pushout cocone over `ZFSetCat.mk (zfPushout Z.val X.val Y.val f g)` is a colimit cocone.
-/
noncomputable def zfPushoutIsColimit (Z X Y : ZFSetCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y) :
    IsColimit (PushoutCocone.mk (zfPushoutInl Z X Y f g) (zfPushoutInr Z X Y f g)
      (zfPushoutCondition Z X Y f g)) :=
  PushoutCocone.IsColimit.mk _
    (fun s w ↦ Quot.lift (Sum.elim s.inl s.inr)
      (by
        rintro _ _ ⟨r, rfl, rfl⟩
        exact congrFun s.condition r)
      (zfPushoutEquiv Z.val X.val Y.val f g w))
    (fun s ↦ funext fun x ↦ by
      rw [zfSetCat_comp_apply, zfPushoutInl_def, Equiv.apply_symm_apply]; rfl)
    (fun s ↦ funext fun y ↦ by
      rw [zfSetCat_comp_apply, zfPushoutInr_def, Equiv.apply_symm_apply]; rfl)
    (fun s m hm₁ hm₂ ↦ funext fun w ↦ by
      obtain ⟨q₀, rfl⟩ := (zfPushoutEquiv Z.val X.val Y.val f g).symm.surjective w
      refine Quot.inductionOn q₀ fun u ↦ ?_
      rw [Equiv.apply_symm_apply]
      cases u with
      | inl x => simpa [zfPushoutInl_def] using congrFun hm₁ x
      | inr y => simpa [zfPushoutInr_def] using congrFun hm₂ y)

end PullbacksAndPushouts

end Papers.arxiv_2506_21653

end
