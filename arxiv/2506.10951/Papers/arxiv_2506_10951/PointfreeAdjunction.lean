module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ConvergenceFramePoints
public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.Pointfree
public import Papers.arxiv_2506_10951.Defs


/-!
# Pointfree Convergence, the Powerset Adjunction, and `V^{(-)}-Cap`

This module formalizes Section 3.1 of Frédéric Mynard's *"On (pre)-approach spaces within
convergence approach spaces"* (`arXiv:2506.10951v1`), excluding the point-space identification
`pt (V^X)`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`:

1. **Pointfree convergence, `P ⊣ pt` adjunction, and refutation of `pt ⊣ P` (Discrepancy #2)**:
   - Identification of `C.Point` with continuous morphisms `C → P(PUnit)`
     (`pointEquivContinuousHomPUnit`), naturality of `powersetHomEquivContinuous` in both
     arguments, the unit isomorphism `pt (P X) ≅ X` (`ptPowerset_isInitial`), and injectivity
     of `preimageFrameHom` and `powersetFrame`.
   - Explicit disproof of the reversed `pt ⊣ P` adjunction on the atomless Boolean frame
     `TopologicalSpace.Opens.regularOpensSublocale ℚ` with constant-`⊥` convergence frame
     `constBotConvergenceFrameRat` and `Bool` equipped with
     `FilterConvergence.topologicalLimit Bool`.
2. **The contravariant embedding `V^{(-)}`**:
   - Injectivity of `compFrameHom`, the contravariant functor
     `pointfreeFunctor : CapCat ⥤ (ConvergenceFrameCat)ᵒᵖ` (`prop:Vfunctor`, `eq:limlambda`), and
     its faithfulness (`pointfreeFunctor_faithful`).
3. **Regularity, adherence, and `V^{(-)}-Cap`**:
   - Adherence identities (`adh_eq_formulas`, `eq:adh`), the characterization of `V^{(-)}-Cap`
     via `**`-regularity and centeredness (`characterization_V_cap`, `cor:Vcapcharacterization`,
     `eq:lambdalim`), and a separation witness on `Bool → unitInterval` showing centeredness
     alone does not force `lambdaOfFrame C (pure true) true = 1`.

## Main declarations

- `Papers.«arxiv-2506.10951».pointEquivContinuousHomPUnit`,
  `Papers.«arxiv-2506.10951».powersetHomEquivContinuous_natural_frame`,
  `Papers.«arxiv-2506.10951».powersetHomEquivContinuous_natural_kent`,
  `Papers.«arxiv-2506.10951».ptPowerset_isInitial`,
  `Papers.«arxiv-2506.10951».preimageFrameHom_injective`,
  `Papers.«arxiv-2506.10951».powersetFrame_injective`: `P ⊣ pt` adjunction naturality, unit
  initiality, and injectivity of `preimageFrameHom` and `powersetFrame`.
- `Papers.«arxiv-2506.10951».constBotConvergenceFrameRat`,
  `Papers.«arxiv-2506.10951».isEmpty_point_constBotConvergenceFrameRat`,
  `Papers.«arxiv-2506.10951».subsingleton_continuous_point_to_bool`,
  `Papers.«arxiv-2506.10951».boolIndicatorFrameHom`,
  `Papers.«arxiv-2506.10951».boolIndicatorContinuousHom`,
  `Papers.«arxiv-2506.10951».nontrivial_continuousHom_powerset_bool_to_constBot`,
  `Papers.«arxiv-2506.10951».isEmpty_equiv_refuting_pt_left_adj_powerset`: Discrepancy #2
  refutation of `pt ⊣ P` on regular opens of `ℚ` and `Bool`.
- `Papers.«arxiv-2506.10951».compFrameHom_injective`,
  `Papers.«arxiv-2506.10951».pointfreeFunctor`,
  `Papers.«arxiv-2506.10951».pointfreeFunctor_faithful`: contravariant embedding `V^{(-)}` and
  faithfulness (`prop:Vfunctor`).
- `Papers.«arxiv-2506.10951».adh_eq_formulas`,
  `Papers.«arxiv-2506.10951».characterization_V_cap`,
  `Papers.«arxiv-2506.10951».exists_isCentered_lambdaOfFrame_pure_ne_one`: adherence calculus,
  `V^{(-)}-Cap` characterization (`cor:Vcapcharacterization`, `eq:lambdalim`), and centered
  non-`**`-regular witness on `Bool → unitInterval`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), Section 3.1
  (lines 1227–1419, excluding lines 1310–1328 on `pt (V^X)`):
  - Lines 1249–1279: `eq:ptfreeCont`, `eq:ptconv`, `P ⊣ pt` adjunction
    (`pointEquivContinuousHomPUnit`, `powersetHomEquivContinuous_natural_frame`,
    `powersetHomEquivContinuous_natural_kent`, `ptPowerset_isInitial`,
    `preimageFrameHom_injective`, `powersetFrame_injective`, and Discrepancy #2 refutation
    `isEmpty_equiv_refuting_pt_left_adj_powerset`).
  - Lines 1280–1306: `prop:Vfunctor` and `eq:limlambda` (`compFrameHom_injective`,
    `pointfreeFunctor`, `pointfreeFunctor_faithful`).
  - Lines 1330–1419: `eq:filter**`, `eq:doublestarlim`, `eq:adh`,
    `cor:Vcapcharacterization`, and `eq:lambdalim` (`adh_eq_formulas`, `characterization_V_cap`,
    `exists_isCentered_lambdaOfFrame_pure_ne_one`).

## Formalization notes

- Lines 1263–1270 (Discrepancy #2): the source text reverses the adjunction between Kent
  convergence spaces and `(ConvergenceFrameCat)ᵒᵖ`, writing `pt ⊣ P` and calling `Conv`
  coreflective. In fact `P ⊣ pt` (`ConvergenceFrame.powersetHomEquivContinuous`), and `pt ⊣ P`
  is refuted on `TopologicalSpace.Opens.regularOpensSublocale ℚ` with constant-`⊥` limit
  (`constBotConvergenceFrameRat`) and `Bool` equipped with
  `FilterConvergence.topologicalLimit Bool` (`isEmpty_equiv_refuting_pt_left_adj_powerset`).
-/

@[expose] public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order Order.ConvergenceFrame

universe u v

section PointfreeConvergenceAndAdjunction

/-- Points of a convergence frame `C` correspond bijectively to continuous homomorphisms
`C → P(PUnit)`. -/
def pointEquivContinuousHomPUnit {L : Type u} [Order.Frame L] (C : ConvergenceFrame L) :
    C.Point ≃
      ConvergenceFrame.ContinuousHom C
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)).1) :=
  let h1 := FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)
  { toFun p :=
      (ConvergenceFrame.powersetHomEquivContinuous h1 C).symm
        ⟨fun _ ↦ p, fun {F} _ _ hmap ↦ by
          have hle : Filter.map (fun _ : PUnit ↦ p) F ≤ pure p := by
            intro s hs
            rw [Filter.mem_map]
            have huniv : (fun _ : PUnit ↦ p) ⁻¹' s = Set.univ := by
              ext u
              exact iff_true_intro (Filter.mem_pure.mp hs)
            rw [huniv]
            exact Filter.univ_mem
          exact (ConvergenceFrame.isKentSpace_ptLimit C).1 hle
            ((ConvergenceFrame.isKentSpace_ptLimit C).2 p) hmap⟩
    invFun φ := (ConvergenceFrame.powersetHomEquivContinuous h1 C φ).1 PUnit.unit
    left_inv _ := Point.ext fun _ ↦ Iff.rfl
    right_inv _ := ContinuousHom.ext fun _ ↦ by
      ext u
      cases u
      rfl }

/-- Evaluation of `pointEquivContinuousHomPUnit`. -/
@[simp]
lemma pointEquivContinuousHomPUnit_apply {L : Type u} [Order.Frame L] (C : ConvergenceFrame L)
    (p : C.Point) (l : L) :
    pointEquivContinuousHomPUnit C p l = { _u : PUnit | p.1 l } := rfl

/-- Evaluation of `(pointEquivContinuousHomPUnit C).symm`. -/
@[simp]
lemma pointEquivContinuousHomPUnit_symm_apply_coe {L : Type u} [Order.Frame L]
    (C : ConvergenceFrame L)
    (φ : ConvergenceFrame.ContinuousHom C
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := PUnit)).1))
    (l : L) :
    ((pointEquivContinuousHomPUnit C).symm φ).1 l ↔ PUnit.unit ∈ φ l := Iff.rfl

/-- Naturality of the `P ⊣ pt` adjunction bijection `powersetHomEquivContinuous` in the
convergence-frame argument. -/
lemma powersetHomEquivContinuous_natural_frame {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) {L : Type*} {L' : Type*} [Order.Frame L]
    [Order.Frame L'] {C : ConvergenceFrame L} {C' : ConvergenceFrame L'}
    (g : ConvergenceFrame.ContinuousHom C' C)
    (φ : ConvergenceFrame.ContinuousHom C (ConvergenceFrame.powersetFrame hX.1)) :
    (ConvergenceFrame.powersetHomEquivContinuous hX C' (φ.comp g)).1 =
      ConvergenceFrame.ptMap g ∘ (ConvergenceFrame.powersetHomEquivContinuous hX C φ).1 :=
  funext fun _ ↦ Point.ext fun _ ↦ Iff.rfl

/-- Naturality of the `P ⊣ pt` adjunction bijection `powersetHomEquivContinuous` in the Kent
convergence-space argument. -/
lemma powersetHomEquivContinuous_natural_kent {X : Type*} {X' : Type*}
    {L_X : Filter X → Set X} {L_X' : Filter X' → Set X'}
    (hX : FilterConvergence.IsKentSpace L_X) (hX' : FilterConvergence.IsKentSpace L_X')
    {k : X' → X} (hk : FilterConvergence.IsContinuous L_X' L_X k)
    {L : Type*} [Order.Frame L] (C : ConvergenceFrame L)
    (φ : ConvergenceFrame.ContinuousHom C (ConvergenceFrame.powersetFrame hX.1)) :
    let pk : ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame hX.1) (ConvergenceFrame.powersetFrame hX'.1) :=
      ⟨ConvergenceFrame.preimageFrameHom k,
        (ConvergenceFrame.isContinuous_powersetFrame_iff hX'.1 hX k).mpr hk⟩
    (ConvergenceFrame.powersetHomEquivContinuous hX' C (pk.comp φ)).1 =
      (ConvergenceFrame.powersetHomEquivContinuous hX C φ).1 ∘ k :=
  funext fun _ ↦ Point.ext fun _ ↦ Iff.rfl

/-- The unit `ptPowersetEquiv hX : Point (powersetFrame hX.1) ≃ X` is a convergence
isomorphism in Kent convergence spaces (`pt (P X) ≅ X`). -/
theorem ptPowerset_isInitial {X : Type*} {L_X : Filter X → Set X}
    (hX : FilterConvergence.IsKentSpace L_X) :
    Function.Bijective (ConvergenceFrame.ptPowersetEquiv hX) ∧
      FilterConvergence.IsInitial (ConvergenceFrame.powersetFrame hX.1).ptLimit L_X
        (ConvergenceFrame.ptPowersetEquiv hX) :=
  ⟨(ConvergenceFrame.ptPowersetEquiv hX).bijective,
    ConvergenceFrame.isInitial_ptPowersetEquiv hX⟩

/-- `preimageFrameHom` is injective on maps `X → Y`. -/
lemma preimageFrameHom_injective {X Y : Type*} :
    Function.Injective (@ConvergenceFrame.preimageFrameHom X Y) := by
  intro f g h
  funext x
  have hx : x ∈ ConvergenceFrame.preimageFrameHom f {f x} := Set.mem_singleton (f x)
  rw [h, ConvergenceFrame.preimageFrameHom_apply] at hx
  exact (Set.mem_singleton_iff.mp hx).symm

/-- `powersetFrame` is injective on Kent convergence structures on `X`. -/
lemma powersetFrame_injective {X : Type*} {L₁ L₂ : Filter X → Set X}
    (h₁ : FilterConvergence.IsKentSpace L₁) (h₂ : FilterConvergence.IsKentSpace L₂)
    (h : ConvergenceFrame.powersetFrame h₁.1 = ConvergenceFrame.powersetFrame h₂.1) :
    L₁ = L₂ := by
  funext F
  by_cases hF : F.NeBot
  · have hlim := congrArg (fun C : ConvergenceFrame (Set X) ↦
      C.lim (Order.ProperPFilter.ofFilter F)) h
    rw [ConvergenceFrame.powersetFrame_lim, ConvergenceFrame.powersetFrame_lim,
      Order.ProperPFilter.toFilter_ofFilter] at hlim
    exact hlim
  · rw [Filter.not_neBot.mp hF, h₁.apply_bot, h₂.apply_bot]

/-- The constant-`⊥` convergence frame on the atomless Boolean frame of regular opens of `ℚ`. -/
def constBotConvergenceFrameRat :
    ConvergenceFrame (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  lim _ := ⊥
  monotone_lim _ _ _ := le_rfl

/-- Evaluation formula for `constBotConvergenceFrameRat`. -/
@[simp]
lemma constBotConvergenceFrameRat_lim
    (F : Order.ProperPFilter (TopologicalSpace.Opens.regularOpensSublocale ℚ)) :
    constBotConvergenceFrameRat.lim F = ⊥ := rfl

/-- `constBotConvergenceFrameRat` has no convergence-frame points. -/
theorem isEmpty_point_constBotConvergenceFrameRat :
    IsEmpty constBotConvergenceFrameRat.Point :=
  ⟨fun p ↦ TopologicalSpace.Opens.instIsEmptyPTRegularOpensSublocaleRat.false p.1⟩

/-- Every type of continuous maps from `constBotConvergenceFrameRat.Point` to `Bool` is a
subsingleton. -/
theorem subsingleton_continuous_point_to_bool :
    Subsingleton
      {f : constBotConvergenceFrameRat.Point → Bool //
        FilterConvergence.IsContinuous constBotConvergenceFrameRat.ptLimit
          (FilterConvergence.topologicalLimit Bool) f} :=
  ⟨fun _ _ ↦ Subtype.ext (funext fun p ↦ isEmpty_point_constBotConvergenceFrameRat.elim p)⟩

/-- Frame homomorphism `Set Bool → regularOpensSublocale ℚ` sending `s` to `⊤` iff `b ∈ s`. -/
noncomputable def boolIndicatorFrameHom (b : Bool) :
    FrameHom (Set Bool) (TopologicalSpace.Opens.regularOpensSublocale ℚ) where
  toFun s := by
    classical
    exact if b ∈ s then ⊤ else ⊥
  map_inf' s t := by
    classical
    by_cases hs : b ∈ s <;> by_cases ht : b ∈ t
    · have hst : b ∈ s ⊓ t := ⟨hs, ht⟩
      rw [ite_eq_left hst, ite_eq_left hs, ite_eq_left ht, top_inf_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ ht h.2
      rw [ite_eq_right hst, ite_eq_left hs, ite_eq_right ht, inf_bot_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ hs h.1
      rw [ite_eq_right hst, ite_eq_right hs, ite_eq_left ht, bot_inf_eq]
    · have hst : b ∉ s ⊓ t := fun h ↦ hs h.1
      rw [ite_eq_right hst, ite_eq_right hs, ite_eq_right ht, bot_inf_eq]
  map_top' := by
    classical
    exact ite_eq_left (Set.mem_univ b)
  map_sSup' S := by
    classical
    by_cases hb : b ∈ sSup S
    · obtain ⟨s, hsS, hbs⟩ := Set.mem_sUnion.mp hb
      conv_lhs => rw [ite_eq_left hb]
      refine (top_unique ?_).symm
      have htop : (if b ∈ s then
          (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) else ⊥) = ⊤ := ite_eq_left hbs
      exact htop.symm.le.trans (le_sSup ⟨s, hsS, rfl⟩)
    · rw [ite_eq_right hb]
      refine (le_bot_iff.mp (sSup_le ?_)).symm
      rintro _ ⟨s, hsS, rfl⟩
      have hbs : b ∉ s := fun h ↦ hb (Set.mem_sUnion.mpr ⟨s, hsS, h⟩)
      have hbot : (if b ∈ s then
          (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) else ⊥) = ⊥ := ite_eq_right hbs
      exact hbot.le

/-- Evaluation formula for `boolIndicatorFrameHom`. -/
lemma boolIndicatorFrameHom_apply (b : Bool) (s : Set Bool) :
    boolIndicatorFrameHom b s =
      @ite (TopologicalSpace.Opens.regularOpensSublocale ℚ) (b ∈ s)
        (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Continuous frame homomorphism from `powersetFrame (topologicalLimit Bool)` to
`constBotConvergenceFrameRat` induced by `b : Bool`. -/
noncomputable def boolIndicatorContinuousHom (b : Bool) :
    ConvergenceFrame.ContinuousHom
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
      constBotConvergenceFrameRat where
  toFrameHom := boolIndicatorFrameHom b
  continuous' _ := bot_le

/-- Evaluation formula for `boolIndicatorContinuousHom`. -/
@[simp]
lemma boolIndicatorContinuousHom_apply (b : Bool) (s : Set Bool) :
    boolIndicatorContinuousHom b s = boolIndicatorFrameHom b s := rfl

/-- There are at least two distinct continuous frame homomorphisms from
`powersetFrame (topologicalLimit Bool)` to `constBotConvergenceFrameRat`. -/
theorem nontrivial_continuousHom_powerset_bool_to_constBot :
    Nontrivial
      (ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
        constBotConvergenceFrameRat) := by
  refine ⟨⟨boolIndicatorContinuousHom true, boolIndicatorContinuousHom false, fun heq ↦ ?_⟩⟩
  have h := congrArg
    (fun φ : ConvergenceFrame.ContinuousHom
      (ConvergenceFrame.powersetFrame
        (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
      constBotConvergenceFrameRat ↦ φ {true}) heq
  have htrue : boolIndicatorContinuousHom true {true} = ⊤ := by
    classical
    exact ite_eq_left (Set.mem_singleton true)
  have hfalse : boolIndicatorContinuousHom false {true} = ⊥ := by
    classical
    exact ite_eq_right (by decide : false ∉ ({true} : Set Bool))
  rw [htrue, hfalse] at h
  have hne : (⊤ : TopologicalSpace.Opens.regularOpensSublocale ℚ) ≠ ⊥ :=
    @top_ne_bot (TopologicalSpace.Opens.regularOpensSublocale ℚ) _ _
      TopologicalSpace.Opens.nontrivial_regularOpensSublocale_rat
  exact hne h

/-- Refutation of `pt ⊣ P`: there is no bijection between continuous frame homomorphisms
`P(Bool) → C_B` and continuous maps `pt(C_B) → Bool` for
`C_B = constBotConvergenceFrameRat`. -/
theorem isEmpty_equiv_refuting_pt_left_adj_powerset :
    IsEmpty
      (ConvergenceFrame.ContinuousHom
        (ConvergenceFrame.powersetFrame
          (FilterConvergence.isKentSpace_topologicalLimit (X := Bool)).1)
        constBotConvergenceFrameRat ≃
        {f : constBotConvergenceFrameRat.Point → Bool //
          FilterConvergence.IsContinuous constBotConvergenceFrameRat.ptLimit
            (FilterConvergence.topologicalLimit Bool) f}) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨φ₁, φ₂, hne⟩ := nontrivial_continuousHom_powerset_bool_to_constBot
  exact hne (e.injective (subsingleton_continuous_point_to_bool.elim (e φ₁) (e φ₂)))

end PointfreeConvergenceAndAdjunction

section PointfreeFunctor

/-- `compFrameHom` is injective on functions `X → Y`. -/
lemma compFrameHom_injective {X Y : Type*} :
    Function.Injective (@compFrameHom X Y) := by
  intro f g h
  funext x
  have hx := congrFun (congrArg (fun φ : FrameHom (Y → unitInterval) (X → unitInterval) ↦
    φ (theta {f x})) h) x
  rw [compFrameHom_apply, compFrameHom_apply, Function.comp_apply, Function.comp_apply,
    theta_apply_mem (Set.mem_singleton (f x))] at hx
  by_contra hne
  have h0 : theta {f x} (g x) = 0 :=
    theta_apply_notMem (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem).symm)
  rw [h0] at hx
  exact one_ne_zero hx

/-- Contravariant functor `V^{(-)} : CapCat ⥤ (ConvergenceFrameCat)ᵒᵖ`. -/
noncomputable def pointfreeFunctor :
    CategoryTheory.Functor CategoryTheory.CapCat.{u}
      (CategoryTheory.ConvergenceFrameCat.{u})ᵒᵖ where
  obj X := Opposite.op (CategoryTheory.ConvergenceFrameCat.of (pointfreeLimit X))
  map f :=
    Quiver.Hom.op
      (⟨compFrameHom f.toFun,
        (isContraction_iff_isContinuous_compFrameHom f.toFun).mp f.isContraction⟩ :
        ConvergenceFrame.ContinuousHom (pointfreeLimit _) (pointfreeLimit _))
  map_id _ := Quiver.Hom.unop_inj (CategoryTheory.ConvergenceFrameCat.hom_ext fun _ ↦ rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (CategoryTheory.ConvergenceFrameCat.hom_ext fun _ ↦ rfl)

/-- `pointfreeFunctor` is faithful. -/
theorem pointfreeFunctor_faithful : pointfreeFunctor.{u}.Faithful where
  map_injective {X Y f g} h := by
    have hunop : (pointfreeFunctor.map f).unop = (pointfreeFunctor.map g).unop := by rw [h]
    change (⟨compFrameHom f.toFun,
      (isContraction_iff_isContinuous_compFrameHom f.toFun).mp f.isContraction⟩ :
      ConvergenceFrame.ContinuousHom (pointfreeLimit Y) (pointfreeLimit X)) =
      ⟨compFrameHom g.toFun,
        (isContraction_iff_isContinuous_compFrameHom g.toFun).mp g.isContraction⟩ at hunop
    have hframe : compFrameHom f.toFun = compFrameHom g.toFun := by
      refine FrameHom.ext fun k ↦ ?_
      exact congrArg (fun φ : ConvergenceFrame.ContinuousHom
        (pointfreeLimit Y) (pointfreeLimit X) ↦ φ k) hunop
    exact Contraction.ext (compFrameHom_injective hframe)

end PointfreeFunctor

section RegularityCenterednessAndVcap

/-- Adherence identities in any convergence frame `C`: `adhFilter F` equals the join over
meshing proper filters, over finer proper filters, and over maximal proper filters containing `F`,
with `adhFilter U = C.lim U` on maximal proper filters and
`adhElem l = ⨆ (U maximal, l ∈ U), lim U`. -/
theorem adh_eq_formulas {L : Type*} [Order.Frame L] (C : ConvergenceFrame L)
    (F : Order.ProperPFilter L) (l : L) :
    C.adhFilter F = (⨆ H : Order.ProperPFilter L, ⨆ (_ : H.Mesh F), C.lim H) ∧
    C.adhFilter F = (⨆ H : Order.ProperPFilter L, ⨆ (_ : F ≤ H), C.lim H) ∧
    C.adhFilter F =
      (⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : F ≤ U), C.lim U) ∧
    (∀ U : Order.ProperPFilter L, U.IsMaximal → C.adhFilter U = C.lim U) ∧
    C.adhElem l =
      (⨆ U : Order.ProperPFilter L, ⨆ (_ : U.IsMaximal), ⨆ (_ : l ∈ U), C.lim U) :=
  ⟨C.adhFilter_eq_iSup_mesh F, C.adhFilter_eq_iSup_le F, C.adhFilter_eq_iSup_isMaximal F,
    fun _ hU ↦ C.adhFilter_isMaximal hU, C.adhElem_eq_iSup_isMaximal l⟩

/-- When `C` is `**`-regular and centered, `lambdaOfFrame C` gives the `limit` of
`approachOfPointfree C hreg hcent` and satisfies `(pointfreeLimit _).lim = C`. -/
theorem characterization_V_cap {X : Type u} (C : ConvergenceFrame (X → unitInterval)) :
    (C.IsDoubleStarRegular ∧ C.IsCentered ↔
      ∃ inst : ConvergenceApproachSpace X, @pointfreeLimit X inst = C) ∧
    (∀ (hreg : C.IsDoubleStarRegular) (hcent : C.IsCentered),
      @limit X (approachOfPointfree C hreg hcent) = lambdaOfFrame C ∧
      (∀ x : X, lambdaOfFrame C (pure x) x = 1) ∧
      @pointfreeLimit X (approachOfPointfree C hreg hcent) = C) :=
  ⟨isDoubleStarRegular_and_isCentered_iff_exists_approach C,
    fun hreg hcent ↦
      ⟨rfl, fun x ↦ @pure_limit X (approachOfPointfree C hreg hcent) x,
        pointfreeLimit_approachOfPointfree C hreg hcent⟩⟩

/-- Separation witness showing centeredness alone (without `**`-regularity) does not ensure
`lambdaOfFrame C (pure x) x = 1`: `maximalTopFrame (Bool → unitInterval)` is centered, yet
`lambdaOfFrame C (pure true) true = 0`. -/
theorem exists_isCentered_lambdaOfFrame_pure_ne_one :
    ∃ C : ConvergenceFrame (Bool → unitInterval),
      C.IsCentered ∧ lambdaOfFrame C (pure true) true ≠ 1 := by
  let C := ConvergenceFrame.maximalTopFrame (Bool → unitInterval)
  refine ⟨C, ConvergenceFrame.isCentered_maximalTopFrame (Bool → unitInterval), ?_⟩
  rw [lambdaOfFrame_of_neBot C Filter.pure_neBot, thetaImage_pure]
  let f : Bool → unitInterval := fun b ↦ if b then ⟨1 / 2, by norm_num, by norm_num⟩ else 0
  have hf_ne : f ≠ ⊥ := fun h ↦ by
    have ht := congrFun h true
    rw [Pi.bot_apply] at ht
    have hval := congrArg Subtype.val ht
    norm_num [f] at hval
  let P := Order.ProperPFilter.principal (theta ({true} : Set Bool))
    (theta_ne_bot (Set.singleton_nonempty true))
  let Q := Order.ProperPFilter.principal f hf_ne
  have hPQ : P ≤ Q := by
    rw [Order.ProperPFilter.principal_le_principal_iff]
    intro b
    cases b
    · rw [theta_apply_notMem (by decide : false ∉ ({true} : Set Bool))]
      exact bot_le
    · rw [theta_apply_mem (Set.mem_singleton true)]
      exact unitInterval.le_one _
  have hnotmax : ¬ P.IsMaximal := fun hmax ↦ by
    have heq : P = Q := hmax Q hPQ
    have hfP : f ∈ P := heq ▸ Order.ProperPFilter.mem_principal.mpr le_rfl
    have hle := Order.ProperPFilter.mem_principal.mp hfP true
    rw [theta_apply_mem (Set.mem_singleton true)] at hle
    have hval := Subtype.coe_le_coe.mpr hle
    norm_num [f] at hval
  have hbot : C.lim P = ⊥ := by
    classical
    exact ite_eq_right hnotmax
  rw [hbot, Pi.bot_apply]
  exact zero_ne_one

end RegularityCenterednessAndVcap

end Papers.arxiv_2506_10951
