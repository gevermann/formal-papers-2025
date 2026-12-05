module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Hamdi Al Alakkad,
   "Transordinal Fixed-Point Operators and Self-Referential Games: A Categorical Framework for
   Reflective Semantic Convergence", arXiv:2507.16620, https://arxiv.org/abs/2507.16620.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Order.Interval.Set.SuccOrder
import Mathlib.Order.SuccPred.Limit

/-!
# Transordinal Structures and the Transordinal Fixed-Point Operator

This module formalizes Definitions 3.1 and 3.2 of `arXiv:2507.16620`
(`main.tex`, `\label{def:transordinal}` and
`\label{def:transordinalfp}`), together with the categorical machinery for Adámek's transfinite
initial-algebra chain via colimit creation in `CategoryTheory.Endofunctor.Coalgebra`.

## Main definitions

* `Papers.arxiv_2507_16620.TransordinalStructure`: an ordinal-indexed functor
  `Ordinal.{w} ⥤ C` that stabilizes up to isomorphism beyond a stabilization rank `Θ`
  (Definition 3.1).
* `Papers.arxiv_2507_16620.adamekSuccStruct`: the successor structure on
  `Endofunctor.Coalgebra F` sending `(V, str)` to `(F V, F str)` with connecting morphism `str`.
* `Papers.arxiv_2507_16620.adamekCoalgebraChain`, `adamekChain`, and `adamekChainStr`: the
  transfinite initial-algebra chain `X₀ = I`, `X_{α+1} = F(X_α)`, `X_λ = colim_{α < λ} X_α` on
  `Set.Iic κ` together with its connecting morphisms `X_α ⟶ F(X_α)` (Definition 3.2).
* `Papers.arxiv_2507_16620.StabilizesAt`: the connecting morphism `X_α ⟶ F(X_α)` is an
  isomorphism.
* `Papers.arxiv_2507_16620.stabilizationRank` and `transordinalFixedPoint`: the least ordinal
  `Θ ≤ κ` at which the chain stabilizes, and the resulting transordinal fixed point `F^∞ = X_Θ`
  (Definition 3.2).

## Main results

* `Papers.arxiv_2507_16620.coalgebraColimitCocone`: the forgetful functor
  `Endofunctor.Coalgebra.forget F` creates all colimits existing in `C`.
* `Papers.arxiv_2507_16620.adamekChain_map_succ_succ`: naturality `w_{α+1, β+1} = F(w_{α, β})`
  along the Adámek chain.
* `Papers.arxiv_2507_16620.adamekChain_isIso_of_stabilizes`: once `StabilizesAt F κ Θ` holds,
  every connecting morphism `X_Θ ⟶ X_α` (`Θ ≤ α ≤ κ`) is an isomorphism.
* `Papers.arxiv_2507_16620.clampedTransordinalStructure`: extending a stabilized Adámek
  chain to a full `TransordinalStructure C` on all ordinals `Ordinal.{w}` with rank `Θ`.
-/

public section

namespace Papers.arxiv_2507_16620

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

universe w v u

/-! ### Definition 3.1: Transordinal Structure -/

/-- A transordinal structure in a category `C` (Definition 3.1):
an ordinal-indexed functor `diagram : Ordinal.{w} ⥤ C` together with a stabilization rank `Θ`
such that every connecting morphism `f_Θ^α : A_Θ ⟶ A_α` for `α ≥ Θ` is an isomorphism. -/
@[ext]
structure TransordinalStructure (C : Type u) [Category.{v} C] where
  /-- The functor encoding the objects `A_α` and connecting morphisms `f_α^β` with identity and
  functoriality laws (conditions 1 and 2 of Definition 3.1). -/
  diagram : Ordinal.{w} ⥤ C
  /-- The stabilization rank `Θ` beyond which the structure is constant up to isomorphism. -/
  stabilizationRank : Ordinal.{w}
  /-- Regularity (condition 3 of Definition 3.1): `f_Θ^α` is an isomorphism for all `α ≥ Θ`. -/
  isIso_from_rank : ∀ ⦃α : Ordinal.{w}⦄ (h : stabilizationRank ≤ α),
    IsIso (diagram.map (homOfLE h))

namespace TransordinalStructure

variable {C : Type u} [Category.{v} C] (A : TransordinalStructure.{w} C)

/-- The stage-`α` object `A_α` of a transordinal structure. -/
@[expose] def obj (α : Ordinal.{w}) : C :=
  A.diagram.obj α

/-- The connecting morphism `f_α^β : A_α ⟶ A_β` for `α ≤ β`. -/
@[expose] def map {α β : Ordinal.{w}} (h : α ≤ β) : A.obj α ⟶ A.obj β :=
  A.diagram.map (homOfLE h)

/-- The stabilized object `A_∞ := A_Θ` at the stabilization rank `Θ`. -/
@[expose] def stabilizedObj : C :=
  A.obj A.stabilizationRank

@[simp]
theorem map_self (α : Ordinal.{w}) : A.map (le_refl α) = 𝟙 (A.obj α) :=
  A.diagram.map_id α

theorem map_comp {α β γ : Ordinal.{w}} (h₁ : α ≤ β) (h₂ : β ≤ γ) :
    A.map h₁ ≫ A.map h₂ = A.map (h₁.trans h₂) :=
  (A.diagram.map_comp (homOfLE h₁) (homOfLE h₂)).symm

/-- The canonical isomorphism `A_Θ ≅ A_α` for every `α ≥ Θ`. -/
noncomputable def isoFromRank {α : Ordinal.{w}} (h : A.stabilizationRank ≤ α) :
    A.stabilizedObj ≅ A.obj α :=
  @asIso _ _ _ _ (A.map h) (A.isIso_from_rank h)

/-- Any two stages `α, β ≥ Θ` of a transordinal structure are canonically isomorphic. -/
noncomputable def isoBetweenOfGe {α β : Ordinal.{w}}
    (hα : A.stabilizationRank ≤ α) (hβ : A.stabilizationRank ≤ β) :
    A.obj α ≅ A.obj β :=
  (A.isoFromRank hα).symm ≪≫ A.isoFromRank hβ

/-- Every connecting morphism `f_α^β` with `Θ ≤ α ≤ β` is an isomorphism. -/
theorem isIso_map_of_ge {α β : Ordinal.{w}}
    (hα : A.stabilizationRank ≤ α) (hαβ : α ≤ β) :
    IsIso (A.map hαβ) := by
  have : IsIso (A.map hα) := A.isIso_from_rank hα
  have hcomp_iso : IsIso (A.map hα ≫ A.map hαβ) := by
    rw [A.map_comp hα hαβ]
    exact A.isIso_from_rank (hα.trans hαβ)
  exact IsIso.of_isIso_comp_left (A.map hα) (A.map hαβ)

end TransordinalStructure

/-! ### Colimit Creation for Endofunctor Coalgebras -/

section CoalgebraColimits

variable {C : Type u} [Category.{v} C] {J : Type*} [Category* J] (F : C ⥤ C)

/-- Lift a colimit cocone in `C` along `Endofunctor.Coalgebra.forget F` to a colimit cocone
in `Endofunctor.Coalgebra F`. -/
noncomputable def coalgebraColimitCocone (D : J ⥤ Coalgebra F)
    (c : Cocone (D ⋙ Coalgebra.forget F)) (hc : IsColimit c) :
    ColimitCocone D :=
  let ι (j : J) : (D.obj j).V ⟶ c.pt := c.ι.app j
  let hw {j₁ j₂ : J} (u : j₁ ⟶ j₂) : (D.map u).f ≫ ι j₂ = ι j₁ := c.w u
  let strCocone : Cocone (D ⋙ Coalgebra.forget F) :=
    { pt := F.obj c.pt
      ι :=
        { app j := (D.obj j).str ≫ F.map (ι j)
          naturality j₁ j₂ u := by
            change (D.map u).f ≫ (D.obj j₂).str ≫ F.map (ι j₂) =
              ((D.obj j₁).str ≫ F.map (ι j₁)) ≫ 𝟙 (F.obj c.pt)
            rw [Category.comp_id, ← Category.assoc, ← (D.map u).h, Category.assoc,
              ← F.map_comp, hw u] } }
  let strPt : c.pt ⟶ F.obj c.pt := hc.desc strCocone
  { cocone :=
      { pt := ⟨c.pt, strPt⟩
        ι :=
          { app j :=
              { f := ι j
                h := (hc.fac strCocone j).symm }
            naturality j₁ j₂ u := by
              apply Coalgebra.Hom.ext
              change (D.map u).f ≫ ι j₂ = ι j₁ ≫ 𝟙 c.pt
              rw [Category.comp_id, hw u] } }
    isColimit :=
      { desc s :=
          { f := hc.desc ((Coalgebra.forget F).mapCocone s)
            h := hc.hom_ext fun j => by
              let d : c.pt ⟶ s.pt.V := hc.desc ((Coalgebra.forget F).mapCocone s)
              have hfac : ι j ≫ d = (s.ι.app j).f := hc.fac ((Coalgebra.forget F).mapCocone s) j
              have hstr : ι j ≫ strPt = (D.obj j).str ≫ F.map (ι j) := hc.fac strCocone j
              change ι j ≫ strPt ≫ F.map d = ι j ≫ d ≫ s.pt.str
              rw [← Category.assoc, hstr, Category.assoc, ← F.map_comp, hfac, ← Category.assoc,
                hfac, (s.ι.app j).h]; rfl }
        fac s j := by
          apply Coalgebra.Hom.ext
          exact hc.fac ((Coalgebra.forget F).mapCocone s) j
        uniq s m hm := by
          apply Coalgebra.Hom.ext
          refine hc.uniq ((Coalgebra.forget F).mapCocone s) m.f fun j => ?_
          exact congrArg Coalgebra.Hom.f (hm j) } }

/-- If `C` has colimits of shape `J`, then `Endofunctor.Coalgebra F` has colimits of shape `J`. -/
theorem hasColimitsOfShape_coalgebra [HasColimitsOfShape J C] :
    HasColimitsOfShape J (Coalgebra F) where
  has_colimit D :=
    ⟨⟨coalgebraColimitCocone F D (colimit.cocone _) (colimit.isColimit _)⟩⟩

/-- The forgetful functor `Endofunctor.Coalgebra.forget F` preserves every colimit that exists
in `C`. -/
noncomputable def isColimitForgetOfIsColimit (D : J ⥤ Coalgebra F)
    [HasColimit (D ⋙ Coalgebra.forget F)] {s : Cocone D} (hs : IsColimit s) :
    IsColimit ((Coalgebra.forget F).mapCocone s) := by
  let cc := coalgebraColimitCocone F D (colimit.cocone _) (colimit.isColimit _)
  let e : cc.cocone ≅ s := IsColimit.uniqueUpToIso cc.isColimit hs
  refine IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ Coalgebra.forget F)) ?_
  refine Cocone.ext ((Coalgebra.forget F).mapIso (Cocone.forget _ |>.mapIso e)) fun j => ?_
  exact congrArg Coalgebra.Hom.f (e.hom.w j)

/-- If `C` has colimits of shape `J`, then `Endofunctor.Coalgebra.forget F` preserves colimits
of shape `J`. -/
theorem preservesColimitsOfShape_coalgebraForget [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (Coalgebra.forget F) where
  preservesColimit {D} :=
    { preserves hc := ⟨isColimitForgetOfIsColimit F D hc⟩ }

/-- Lift `HasIterationOfShape K C` to `Endofunctor.Coalgebra F`. -/
theorem hasIterationOfShape_coalgebra {K : Type*} [LinearOrder K]
    [HasIterationOfShape K C] :
    HasIterationOfShape K (Coalgebra F) where
  hasColimitsOfShape_of_isSuccLimit j hj := by
    have := HasIterationOfShape.hasColimitsOfShape_of_isSuccLimit (C := C) j hj
    exact hasColimitsOfShape_coalgebra F
  hasColimitsOfShape := hasColimitsOfShape_coalgebra F

end CoalgebraColimits

/-! ### Ordinal-Indexed Iteration Hypotheses -/

/-- A category `C` has colimits of all ordinal-indexed chains of limit length `≤ κ`. -/
class HasOrdinalColimitsUpTo (C : Type u) [Category.{v} C] (κ : Ordinal.{w}) : Prop where
  /-- Every limit ordinal `λ ≤ κ` admits colimits of shape `Set.Iio λ` in `C`. -/
  hasColimitsOfShape_Iio :
    ∀ ⦃α : Ordinal.{w}⦄, α ≤ κ → Order.IsSuccLimit α → HasColimitsOfShape (Set.Iio α) C

/-- Order isomorphism between `Set.Iio ⟨α, hα⟩` inside `Set.Iic κ` and `Set.Iio α` in `Ordinal`. -/
def iioIicOrderIso (κ : Ordinal.{w}) {α : Ordinal.{w}} (hα : α ≤ κ) :
    Set.Iio (⟨α, hα⟩ : Set.Iic κ) ≃o Set.Iio α where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, x.2.le.trans hα⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- An element `⟨α, hα⟩ : Set.Iic κ` in any linearly ordered type with `⊥` is a successor limit
only if `α` is a successor limit in the ambient order. -/
theorem isSuccLimit_val_of_iic {α : Type*} [LinearOrder α] [OrderBot α]
    {κ : α} {j : Set.Iic κ} (hj : Order.IsSuccLimit j) : Order.IsSuccLimit j.1 := by
  rw [Order.isSuccLimit_iff_of_orderBot] at hj ⊢
  refine ⟨fun h0 => hj.1 (Subtype.ext h0), ?_⟩
  intro b hb
  have hble : b ≤ κ := hb.lt.le.trans j.2
  have hcov' : CovBy (⟨b, hble⟩ : Set.Iic κ) j :=
    ⟨hb.lt, fun c hbc hcj => hb.2 hbc hcj⟩
  exact hj.2 ⟨b, hble⟩ hcov'

/-- `HasOrdinalColimitsUpTo C κ` yields `HasIterationOfShape (Set.Iic κ) C`. -/
theorem hasIterationOfShape_iic (C : Type u) [Category.{v} C] (κ : Ordinal.{w})
    [HasOrdinalColimitsUpTo C κ] :
    HasIterationOfShape (Set.Iic κ) C where
  hasColimitsOfShape_of_isSuccLimit j hj := by
    have := HasOrdinalColimitsUpTo.hasColimitsOfShape_Iio (C := C) j.2
      (isSuccLimit_val_of_iic hj)
    exact hasColimitsOfShape_of_equivalence (iioIicOrderIso κ j.2).equivalence.symm
  hasColimitsOfShape := inferInstance

/-- Having colimits of all ordinal-indexed chains `Set.Iio α` supplies `HasOrdinalColimitsUpTo`
for every `κ`. -/
theorem hasOrdinalColimitsUpTo_of_forall (C : Type u) [Category.{v} C]
    (h : ∀ α : Ordinal.{w}, HasColimitsOfShape (Set.Iio α) C) (κ : Ordinal.{w}) :
    HasOrdinalColimitsUpTo C κ where
  hasColimitsOfShape_Iio α _ _ := h α

/-! ### Definition 3.2: Adámek Chain and Transordinal Fixed-Point Operator -/

section AdamekChain

variable {C : Type u} [Category.{v} C] (F : C ⥤ C)

local instance instHasIterationOfShapeIic (κ : Ordinal.{w}) [HasOrdinalColimitsUpTo C κ] :
    HasIterationOfShape (Set.Iic κ) C :=
  hasIterationOfShape_iic C κ

local instance instHasIterationOfShapeIicCoalgebra (κ : Ordinal.{w})
    [HasOrdinalColimitsUpTo C κ] :
    HasIterationOfShape (Set.Iic κ) (Coalgebra F) :=
  hasIterationOfShape_coalgebra F

variable [HasInitial C]

/-- The successor structure on `Endofunctor.Coalgebra F` generating the Adámek initial-algebra
chain: `X₀ = (I, ! : I ⟶ F I)`, `succ (V, str) = (F V, F str)`, and `toSucc = str`. -/
@[expose] noncomputable def adamekSuccStruct : SmallObject.SuccStruct (Coalgebra F) where
  X₀ := ⟨⊥_ C, initial.to (F.obj (⊥_ C))⟩
  succ A := ⟨F.obj A.V, F.map A.str⟩
  toSucc A := ⟨A.str, rfl⟩

variable (κ : Ordinal.{w}) [HasOrdinalColimitsUpTo C κ]

/-- The Adámek transfinite chain lifted to `Endofunctor.Coalgebra F` on `Set.Iic κ`. -/
@[expose] noncomputable def adamekCoalgebraChain : Set.Iic κ ⥤ Coalgebra F :=
  (adamekSuccStruct F).iterationFunctor (Set.Iic κ)

/-- The Adámek transfinite initial-algebra chain `X_0 ⟶ X_1 ⟶ ⋯ ⟶ X_κ` in `C`
(Definition 3.2). -/
@[expose] noncomputable def adamekChain : Set.Iic κ ⥤ C :=
  adamekCoalgebraChain F κ ⋙ Coalgebra.forget F

/-- The stage-`α` coalgebra structure morphism `X_α ⟶ F(X_α)` along the Adámek chain, typed
directly on `(adamekChain F κ).obj α`. -/
@[expose] noncomputable def adamekChainStr (α : Set.Iic κ) :
    (adamekChain F κ).obj α ⟶ F.obj ((adamekChain F κ).obj α) :=
  ((adamekCoalgebraChain F κ).obj α).str

/-- Naturality of `adamekChainStr` along connecting morphisms `X_α ⟶ X_β`. -/
theorem adamekChainStr_naturality {α β : Set.Iic κ} (h : α ≤ β) :
    adamekChainStr F κ α ≫ F.map ((adamekChain F κ).map (homOfLE h)) =
      (adamekChain F κ).map (homOfLE h) ≫ adamekChainStr F κ β :=
  ((adamekCoalgebraChain F κ).map (homOfLE h)).h

/-- Stage `0` of the Adámek chain is canonically isomorphic to the initial object `⊥_ C`. -/
noncomputable def adamekChainBotIso :
    (adamekChain F κ).obj ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ ≅ ⊥_ C :=
  (Coalgebra.forget F).mapIso ((adamekSuccStruct F).iterationFunctorObjBotIso (Set.Iic κ))

private lemma iic_not_isMax_of_lt {α : Ordinal.{w}} (hα : α < κ) :
    ¬ IsMax (⟨α, hα.le⟩ : Set.Iic κ) := by
  intro hmax
  exact (not_le_of_gt hα) (hmax (b := ⟨κ, le_refl κ⟩) hα.le)

private lemma iic_succ_eq_of_lt {α : Ordinal.{w}} (hα : α < κ) :
    Order.succ (⟨α, hα.le⟩ : Set.Iic κ) = ⟨Order.succ α, Order.succ_le_of_lt hα⟩ := by
  apply Subtype.ext
  exact Set.Iic.coe_succ_of_not_isMax (iic_not_isMax_of_lt κ hα)

/-- For `α < κ`, stage `Order.succ α` of the coalgebra chain is canonically isomorphic to
`succ (A_α)`. -/
noncomputable def adamekCoalgebraChainSuccIso (α : Ordinal.{w}) (hα : α < κ) :
    (adamekCoalgebraChain F κ).obj ⟨Order.succ α, Order.succ_le_of_lt hα⟩ ≅
      (adamekSuccStruct F).succ ((adamekCoalgebraChain F κ).obj ⟨α, hα.le⟩) :=
  let e₁ : (adamekCoalgebraChain F κ).obj ⟨Order.succ α, Order.succ_le_of_lt hα⟩ ≅
      (adamekCoalgebraChain F κ).obj (Order.succ (⟨α, hα.le⟩ : Set.Iic κ)) :=
    eqToIso (congrArg (adamekCoalgebraChain F κ).obj (iic_succ_eq_of_lt κ hα).symm)
  let e₂ : (adamekCoalgebraChain F κ).obj (Order.succ (⟨α, hα.le⟩ : Set.Iic κ)) ≅
      (adamekSuccStruct F).succ ((adamekCoalgebraChain F κ).obj ⟨α, hα.le⟩) :=
    (adamekSuccStruct F).iterationFunctorObjSuccIso (J := Set.Iic κ)
      ⟨α, hα.le⟩ (iic_not_isMax_of_lt κ hα)
  e₁ ≪≫ e₂

/-- For `α < κ`, stage `Order.succ α` of the Adámek chain is canonically isomorphic to
`F(X_α)`. -/
@[expose] noncomputable def adamekChainSuccIso (α : Ordinal.{w}) (hα : α < κ) :
    (adamekChain F κ).obj ⟨Order.succ α, Order.succ_le_of_lt hα⟩ ≅
      F.obj ((adamekChain F κ).obj ⟨α, hα.le⟩) :=
  (Coalgebra.forget F).mapIso (adamekCoalgebraChainSuccIso F κ α hα)

/-- The connecting morphism `X_α ⟶ X_{α+1}` factors as `adamekChainStr` followed by the inverse
of `adamekChainSuccIso`. -/
theorem adamekChain_map_succ (α : Ordinal.{w}) (hα : α < κ) :
    (adamekChain F κ).map
        (homOfLE (Order.le_succ α) :
          (⟨α, hα.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α, Order.succ_le_of_lt hα⟩) =
      adamekChainStr F κ ⟨α, hα.le⟩ ≫ (adamekChainSuccIso F κ α hα).inv := by
  have hnotmax := iic_not_isMax_of_lt κ hα
  have hcoalg := (adamekSuccStruct F).iterationFunctor_map_succ (J := Set.Iic κ)
    ⟨α, hα.le⟩ hnotmax
  have hsucc : Order.succ (⟨α, hα.le⟩ : Set.Iic κ) = ⟨Order.succ α, Order.succ_le_of_lt hα⟩ :=
    iic_succ_eq_of_lt κ hα
  have hhom :
      (adamekCoalgebraChain F κ).map
          (homOfLE (Order.le_succ α) :
            (⟨α, hα.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α, Order.succ_le_of_lt hα⟩) =
        (adamekCoalgebraChain F κ).map (homOfLE (Order.le_succ (⟨α, hα.le⟩ : Set.Iic κ))) ≫
          eqToHom (congrArg (adamekCoalgebraChain F κ).obj hsucc) := by
    have : (homOfLE (Order.le_succ α) :
          (⟨α, hα.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α, Order.succ_le_of_lt hα⟩) =
        homOfLE (Order.le_succ (⟨α, hα.le⟩ : Set.Iic κ)) ≫ eqToHom hsucc := by
      subsingleton
    rw [this, Functor.map_comp, eqToHom_map]
  dsimp only [adamekChain, adamekChainStr, Functor.comp_map, Coalgebra.forget_map]
  rw [hhom]
  dsimp only [adamekChainSuccIso, adamekCoalgebraChainSuccIso, adamekCoalgebraChain,
    Functor.mapIso_inv, Iso.trans_inv, eqToIso.inv, Coalgebra.forget_map, Coalgebra.comp_f]
  rw [hcoalg]
  simp only [Category.assoc]
  rfl

/-- The coalgebra structure morphism at stage `Order.succ α` identifies with `F.map (str α)`
under `adamekChainSuccIso`. -/
theorem adamekChainStr_succ (α : Ordinal.{w}) (hα : α < κ) :
    adamekChainStr F κ ⟨Order.succ α, Order.succ_le_of_lt hα⟩ ≫
      F.map (adamekChainSuccIso F κ α hα).hom =
      (adamekChainSuccIso F κ α hα).hom ≫
        F.map (adamekChainStr F κ ⟨α, hα.le⟩) :=
  (adamekCoalgebraChainSuccIso F κ α hα).hom.h

/-- Naturality of the successor isomorphisms: for `α₁ ≤ α₂ < κ`, the connecting map
`X_{α₁+1} ⟶ X_{α₂+1}` identifies with `F(w_{α₁, α₂})`. -/
theorem adamekChain_map_succ_succ {α₁ α₂ : Ordinal.{w}} (h₁₂ : α₁ ≤ α₂) (h₂ : α₂ < κ) :
    (adamekChain F κ).map
        (homOfLE (Order.succ_le_succ h₁₂) :
          (⟨Order.succ α₁, Order.succ_le_of_lt (h₁₂.trans_lt h₂)⟩ : Set.Iic κ) ⟶
            ⟨Order.succ α₂, Order.succ_le_of_lt h₂⟩) ≫
      (adamekChainSuccIso F κ α₂ h₂).hom =
      (adamekChainSuccIso F κ α₁ (h₁₂.trans_lt h₂)).hom ≫
        F.map ((adamekChain F κ).map
          (homOfLE h₁₂ : (⟨α₁, (h₁₂.trans_lt h₂).le⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩)) := by
  rcases h₁₂.eq_or_lt with rfl | hlt
  · simp [homOfLE_refl]
  · have hsucc_le : Order.succ α₁ ≤ α₂ := Order.succ_le_of_lt hlt
    have h₁ : α₁ < κ := hlt.trans h₂
    have hsplit_top :
        (adamekChain F κ).map
          (homOfLE (Order.succ_le_succ hlt.le) :
            (⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ : Set.Iic κ) ⟶
              ⟨Order.succ α₂, Order.succ_le_of_lt h₂⟩) =
        (adamekChain F κ).map
          (homOfLE hsucc_le :
            (⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩) ≫
        (adamekChain F κ).map
          (homOfLE (Order.le_succ α₂) :
            (⟨α₂, h₂.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α₂, Order.succ_le_of_lt h₂⟩) :=
      (adamekChain F κ).map_comp
        (homOfLE hsucc_le : (⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩)
        (homOfLE (Order.le_succ α₂) :
          (⟨α₂, h₂.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α₂, Order.succ_le_of_lt h₂⟩)
    have hsplit_bot :
        (adamekChain F κ).map
          (homOfLE hlt.le : (⟨α₁, h₁.le⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩) =
        (adamekChain F κ).map
          (homOfLE (Order.le_succ α₁) :
            (⟨α₁, h₁.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩) ≫
        (adamekChain F κ).map
          (homOfLE hsucc_le :
            (⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩) :=
      (adamekChain F κ).map_comp
        (homOfLE (Order.le_succ α₁) :
          (⟨α₁, h₁.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩)
        (homOfLE hsucc_le : (⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ : Set.Iic κ) ⟶ ⟨α₂, h₂.le⟩)
    rw [hsplit_top, Category.assoc, adamekChain_map_succ F κ α₂ h₂, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← adamekChainStr_naturality F κ hsucc_le]
    have hstr := adamekChainStr_succ F κ α₁ h₁
    have hstr' : adamekChainStr F κ ⟨Order.succ α₁, Order.succ_le_of_lt h₁⟩ =
        (adamekChainSuccIso F κ α₁ h₁).hom ≫
          F.map (adamekChainStr F κ ⟨α₁, h₁.le⟩) ≫
          F.map (adamekChainSuccIso F κ α₁ h₁).inv := by
      have h := congrArg (fun m => m ≫ F.map (adamekChainSuccIso F κ α₁ h₁).inv) hstr
      rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id,
        Category.assoc] at h
      exact h
    rw [hstr', Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      ← Category.assoc, ← adamekChain_map_succ F κ α₁ h₁, ← hsplit_bot]

/-- At every limit ordinal `λ ≤ κ`, stage `X_λ` is the colimit of the restricted chain
`X|_{α < λ}` in `C`. -/
noncomputable def adamekChainIsColimit (α : Ordinal.{w}) (hα : α ≤ κ)
    (hlim : Order.IsSuccLimit α) :
    IsColimit
      ((Set.principalSegIio (⟨α, hα⟩ : Set.Iic κ)).cocone (adamekChain F κ)) := by
  have hlim' : Order.IsSuccLimit (⟨α, hα⟩ : Set.Iic κ) := by
    rw [Order.isSuccLimit_iff_of_orderBot] at hlim ⊢
    refine ⟨fun h0 => hlim.1 (congrArg Subtype.val h0), ?_⟩
    intro b hb
    exact hlim.2 b.1 ⟨hb.lt, fun c hbc hca => hb.2 (c := ⟨c, hca.le.trans hα⟩) hbc hca⟩
  have hcoalgCont : (adamekCoalgebraChain F κ).IsWellOrderContinuous := by
    dsimp only [adamekCoalgebraChain]
    infer_instance
  have hcoalgLim : IsColimit
      ((Set.principalSegIio (⟨α, hα⟩ : Set.Iic κ)).cocone (adamekCoalgebraChain F κ)) :=
    (adamekCoalgebraChain F κ).isColimitOfIsWellOrderContinuous ⟨α, hα⟩ hlim'
  have : HasColimitsOfShape (Set.Iio (⟨α, hα⟩ : Set.Iic κ)) C :=
    HasIterationOfShape.hasColimitsOfShape_of_isSuccLimit (J := Set.Iic κ) (C := C)
      ⟨α, hα⟩ hlim'
  have : PreservesColimitsOfShape (Set.Iio (⟨α, hα⟩ : Set.Iic κ)) (Coalgebra.forget F) :=
    preservesColimitsOfShape_coalgebraForget F
  exact isColimitOfPreserves (Coalgebra.forget F) hcoalgLim

/-- Stabilization of the Adámek chain at stage `α ≤ κ`: the connecting morphism
`adamekChainStr F κ α : X_α ⟶ F(X_α)` is an isomorphism. -/
@[expose] def StabilizesAt (α : Set.Iic κ) : Prop :=
  IsIso (adamekChainStr F κ α)

/-- Characterization of `StabilizesAt`: the canonical morphism `X_α ⟶ F(X_α)` is an isomorphism. -/
theorem stabilizesAt_iff (α : Set.Iic κ) :
    StabilizesAt F κ α ↔ IsIso (adamekChainStr F κ α) :=
  Iff.rfl

/-- If the Adámek chain stabilizes at `α < κ`, then the connecting map `X_α ⟶ X_{α+1}` is an
isomorphism. -/
theorem isIso_map_succ_of_stabilizesAt {α : Ordinal.{w}} (hα : α < κ)
    (hstab : StabilizesAt F κ ⟨α, hα.le⟩) :
    IsIso ((adamekChain F κ).map
      (homOfLE (Order.le_succ α) :
        (⟨α, hα.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α, Order.succ_le_of_lt hα⟩)) := by
  have : IsIso (adamekChainStr F κ ⟨α, hα.le⟩) := hstab
  rw [adamekChain_map_succ F κ α hα]
  infer_instance

/-- Conversely, if `α < κ` and the connecting map `X_α ⟶ X_{α+1}` is an isomorphism, then
`StabilizesAt F κ ⟨α, hα.le⟩` holds. -/
theorem stabilizesAt_of_isIso_map_succ {α : Ordinal.{w}} (hα : α < κ)
    (hiso : IsIso ((adamekChain F κ).map
      (homOfLE (Order.le_succ α) :
        (⟨α, hα.le⟩ : Set.Iic κ) ⟶ ⟨Order.succ α, Order.succ_le_of_lt hα⟩))) :
    StabilizesAt F κ ⟨α, hα.le⟩ := by
  rw [adamekChain_map_succ F κ α hα] at hiso
  have heq : adamekChainStr F κ ⟨α, hα.le⟩ =
      (adamekChainStr F κ ⟨α, hα.le⟩ ≫ (adamekChainSuccIso F κ α hα).inv) ≫
        (adamekChainSuccIso F κ α hα).hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [StabilizesAt, heq]
  infer_instance

/-- Once `StabilizesAt F κ Θ` holds, every connecting morphism `X_Θ ⟶ X_α` (`Θ ≤ α ≤ κ`) in the
Adámek chain is an isomorphism (and every subsequent stage `α` also stabilizes). -/
theorem adamekChain_isIso_of_stabilizes {Θ : Set.Iic κ} (hstab : StabilizesAt F κ Θ) :
    ∀ (α : Set.Iic κ) (hΘα : Θ ≤ α),
      IsIso ((adamekChain F κ).map (homOfLE hΘα)) ∧ StabilizesAt F κ α := by
  intro α
  induction α using SuccOrder.limitRecOn with
  | isMin j hj =>
    intro hΘj
    have hEq : Θ = j := le_antisymm hΘj (hj.eq_bot ▸ bot_le)
    subst hEq
    refine ⟨?_, hstab⟩
    simp only [homOfLE_refl]
    infer_instance
  | succ j hj ih =>
    intro hΘs
    rcases hΘs.eq_or_lt with hEq | hlt
    · subst hEq
      refine ⟨?_, hstab⟩
      simp only [homOfLE_refl]
      infer_instance
    · have hΘj : Θ ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 hlt
      obtain ⟨hiso_j, hstab_j⟩ := ih hΘj
      have hjlt : j.1 < κ := by
        by_contra hge
        have hjEq : j = ⟨κ, le_refl κ⟩ := Subtype.ext (le_antisymm j.2 (not_lt.1 hge))
        exact hj (hjEq ▸ isMax_top)
      have hsuccVal : Order.succ j = ⟨Order.succ j.1, Order.succ_le_of_lt hjlt⟩ :=
        iic_succ_eq_of_lt κ hjlt
      have : IsIso ((adamekChain F κ).map (homOfLE hΘj)) := hiso_j
      have : IsIso (adamekChainStr F κ j) := hstab_j
      have hiso_step : IsIso ((adamekChain F κ).map (homOfLE (Order.le_succ j))) := by
        have hstep := isIso_map_succ_of_stabilizesAt F κ hjlt hstab_j
        have hhom :
            (homOfLE (Order.le_succ j) : j ⟶ Order.succ j) =
              (homOfLE (Order.le_succ j.1) :
                j ⟶ ⟨Order.succ j.1, Order.succ_le_of_lt hjlt⟩) ≫ eqToHom hsuccVal.symm := by
          subsingleton
        rw [hhom, Functor.map_comp]
        infer_instance
      have hiso_comp : IsIso ((adamekChain F κ).map (homOfLE hΘs)) := by
        have hcomp : (adamekChain F κ).map (homOfLE hΘj) ≫
            (adamekChain F κ).map (homOfLE (Order.le_succ j)) =
            (adamekChain F κ).map (homOfLE hΘs) := by
          rw [← Functor.map_comp]; rfl
        rw [← hcomp]
        infer_instance
      have hstab_succ : StabilizesAt F κ (Order.succ j) := by
        rw [StabilizesAt, hsuccVal]
        have hstr := adamekChainStr_succ F κ j.1 hjlt
        have heq : adamekChainStr F κ ⟨Order.succ j.1, Order.succ_le_of_lt hjlt⟩ =
            (adamekChainSuccIso F κ j.1 hjlt).hom ≫
              F.map (adamekChainStr F κ j) ≫
              F.map (adamekChainSuccIso F κ j.1 hjlt).inv := by
          have h := congrArg (fun m => m ≫ F.map (adamekChainSuccIso F κ j.1 hjlt).inv) hstr
          rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id,
            Category.assoc] at h
          exact h
        rw [heq]
        infer_instance
      exact ⟨hiso_comp, hstab_succ⟩
  | isSuccLimit j hj ih =>
    intro hΘj
    rcases hΘj.eq_or_lt with hEq | hlt
    · subst hEq
      refine ⟨?_, hstab⟩
      simp only [homOfLE_refl]
      infer_instance
    · have hlimVal : Order.IsSuccLimit j.1 := isSuccLimit_val_of_iic hj
      have hc : IsColimit ((Set.principalSegIio j).cocone (adamekChain F κ)) :=
        adamekChainIsColimit F κ j.1 j.2 hlimVal
      let leg (i : Set.Iio j) : (adamekChain F κ).obj i.1 ⟶ (adamekChain F κ).obj Θ :=
        if hi : Θ ≤ i.1 then
          @inv _ _ _ _ ((adamekChain F κ).map (homOfLE hi)) (ih i.1 i.2 hi).1
        else
          (adamekChain F κ).map (homOfLE (le_of_not_ge hi))
      let toThetaCocone : Cocone ((Set.principalSegIio j).monotone.functor ⋙ adamekChain F κ) :=
        { pt := (adamekChain F κ).obj Θ
          ι :=
            { app i := leg i
              naturality i₁ i₂ u := by
                dsimp [leg]
                rw [Category.comp_id]
                have h₁₂ : i₁.1 ≤ i₂.1 := leOfHom u
                split_ifs with h₂ h₁ h₁
                · have := (ih i₁.1 i₁.2 h₁).1
                  have := (ih i₂.1 i₂.2 h₂).1
                  rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
                  rw [← Functor.map_comp]; rfl
                · have := (ih i₂.1 i₂.2 h₂).1
                  rw [IsIso.comp_inv_eq]
                  rw [← Functor.map_comp]; rfl
                · exact (h₂ (h₁.trans h₁₂)).elim
                · rw [← Functor.map_comp]; rfl } }
      let invMap : (adamekChain F κ).obj j ⟶ (adamekChain F κ).obj Θ := hc.desc toThetaCocone
      have hleft : (adamekChain F κ).map (homOfLE hΘj) ≫ invMap = 𝟙 _ := by
        have hfac := hc.fac toThetaCocone ⟨Θ, hlt⟩
        dsimp [toThetaCocone, leg] at hfac
        simpa [le_refl, homOfLE_refl] using hfac
      have hright : invMap ≫ (adamekChain F κ).map (homOfLE hΘj) = 𝟙 _ := by
        refine hc.hom_ext fun i => ?_
        rw [← Category.assoc, hc.fac]
        dsimp [toThetaCocone, leg]
        rw [Category.comp_id]
        split_ifs with hi
        · have := (ih i.1 i.2 hi).1
          rw [IsIso.inv_comp_eq]
          rw [← Functor.map_comp]; rfl
        · rw [← Functor.map_comp]; rfl
      have hiso : IsIso ((adamekChain F κ).map (homOfLE hΘj)) :=
        ⟨⟨invMap, hleft, hright⟩⟩
      have : IsIso (adamekChainStr F κ Θ) := hstab
      have hstr_j : adamekChainStr F κ j =
          inv ((adamekChain F κ).map (homOfLE hΘj)) ≫
            adamekChainStr F κ Θ ≫ F.map ((adamekChain F κ).map (homOfLE hΘj)) := by
        rw [IsIso.eq_inv_comp, adamekChainStr_naturality F κ hΘj]
      have hstab_j : StabilizesAt F κ j := by
        rw [StabilizesAt, hstr_j]
        infer_instance
      exact ⟨hiso, hstab_j⟩

/-- The minimal ordinal `Θ ≤ κ` at which the Adámek chain stabilizes (Definition 3.2(4)). -/
noncomputable def stabilizationRank (h : ∃ α : Set.Iic κ, StabilizesAt F κ α) : Set.Iic κ :=
  WellFoundedLT.min {α : Set.Iic κ | StabilizesAt F κ α} h

/-- The Adámek chain stabilizes at `stabilizationRank F κ h`. -/
theorem stabilizesAt_stabilizationRank (h : ∃ α : Set.Iic κ, StabilizesAt F κ α) :
    StabilizesAt F κ (stabilizationRank F κ h) :=
  wellFounded_lt.min_mem {α : Set.Iic κ | StabilizesAt F κ α} h

/-- `stabilizationRank F κ h` is minimal among all stabilization stages `α ≤ κ`. -/
theorem stabilizationRank_le (h : ∃ α : Set.Iic κ, StabilizesAt F κ α)
    {α : Set.Iic κ} (hα : StabilizesAt F κ α) :
    stabilizationRank F κ h ≤ α :=
  WellFoundedLT.min_le hα

/-- The transordinal fixed point `transop_F = F^∞ := X_Θ` (Definition 3.2(4)). -/
@[expose] noncomputable def transordinalFixedPoint
    (h : ∃ α : Set.Iic κ, StabilizesAt F κ α) : C :=
  (adamekChain F κ).obj (stabilizationRank F κ h)

/-- The canonical fixed-point isomorphism `F^∞ ≅ F(F^∞)`. -/
noncomputable def transordinalFixedPointIso (h : ∃ α : Set.Iic κ, StabilizesAt F κ α) :
    transordinalFixedPoint F κ h ≅ F.obj (transordinalFixedPoint F κ h) :=
  @asIso _ _ _ _ (adamekChainStr F κ (stabilizationRank F κ h))
    (stabilizesAt_stabilizationRank F κ h)

/-- Extend the prefix of `adamekChain F κ` up to `Θ ≤ κ` by clamping beyond `Θ`, yielding a
`TransordinalStructure C` on all ordinals `Ordinal.{w}` with stabilization rank `Θ.1`. -/
noncomputable def clampedTransordinalStructure (Θ : Set.Iic κ) : TransordinalStructure.{w} C where
  diagram :=
    { obj α := (adamekChain F κ).obj ⟨min α Θ.1, (min_le_right α Θ.1).trans Θ.2⟩
      map {α β} f :=
        (adamekChain F κ).map
          (homOfLE (min_le_min_right Θ.1 (leOfHom f)) :
            (⟨min α Θ.1, (min_le_right α Θ.1).trans Θ.2⟩ : Set.Iic κ) ⟶
              ⟨min β Θ.1, (min_le_right β Θ.1).trans Θ.2⟩)
      map_id α := by
        simp
      map_comp {α β γ} f g :=
        (adamekChain F κ).map_comp
          (homOfLE (min_le_min_right Θ.1 (leOfHom f)) :
            (⟨min α Θ.1, (min_le_right α Θ.1).trans Θ.2⟩ : Set.Iic κ) ⟶
              ⟨min β Θ.1, (min_le_right β Θ.1).trans Θ.2⟩)
          (homOfLE (min_le_min_right Θ.1 (leOfHom g)) :
            (⟨min β Θ.1, (min_le_right β Θ.1).trans Θ.2⟩ : Set.Iic κ) ⟶
              ⟨min γ Θ.1, (min_le_right γ Θ.1).trans Θ.2⟩) }
  stabilizationRank := Θ.1
  isIso_from_rank α hα := by
    have hmin : min α Θ.1 = Θ.1 := min_eq_right hα
    have heq : (⟨min Θ.1 Θ.1, (min_le_right Θ.1 Θ.1).trans Θ.2⟩ : Set.Iic κ) =
        ⟨min α Θ.1, (min_le_right α Θ.1).trans Θ.2⟩ := by
      apply Subtype.ext
      simp [hmin]
    dsimp
    have hEqHom : (homOfLE (min_le_min_right Θ.1 hα) :
        (⟨min Θ.1 Θ.1, (min_le_right Θ.1 Θ.1).trans Θ.2⟩ : Set.Iic κ) ⟶
          ⟨min α Θ.1, (min_le_right α Θ.1).trans Θ.2⟩) = eqToHom heq := by
      subsingleton
    rw [hEqHom, eqToHom_map]
    infer_instance

/-- The stabilization rank of `clampedTransordinalStructure F κ Θ` is `Θ.1`. -/
@[simp]
theorem clampedTransordinalStructure_stabilizationRank (Θ : Set.Iic κ) :
    (clampedTransordinalStructure F κ Θ).stabilizationRank = Θ.1 := by
  rfl

/-- The stabilized object of `clampedTransordinalStructure F κ Θ` equals
`(adamekChain F κ).obj Θ`. -/
theorem clampedTransordinalStructure_stabilizedObj (Θ : Set.Iic κ) :
    (clampedTransordinalStructure F κ Θ).stabilizedObj = (adamekChain F κ).obj Θ := by
  exact congrArg (adamekChain F κ).obj (Subtype.ext (min_self Θ.1))

/-- For `α ≤ Θ`, `clampedTransordinalStructure` agrees canonically with `adamekChain F κ`. -/
noncomputable def clampedTransordinalStructure_objIso (Θ : Set.Iic κ)
    {α : Ordinal.{w}} (hα : α ≤ Θ.1) :
    (clampedTransordinalStructure F κ Θ).obj α ≅
      (adamekChain F κ).obj ⟨α, hα.trans Θ.2⟩ :=
  eqToIso (congrArg (adamekChain F κ).obj (Subtype.ext (min_eq_left hα)))

/-- When `StabilizesAt F κ Θ` holds, `clampedTransordinalStructure F κ Θ` satisfies
`X_{α+1} ≅ F(X_α)` for every ordinal `α : Ordinal.{w}`. -/
noncomputable def clampedTransordinalStructure_succIso {Θ : Set.Iic κ}
    (hstab : StabilizesAt F κ Θ) (α : Ordinal.{w}) :
    (clampedTransordinalStructure F κ Θ).obj (Order.succ α) ≅
      F.obj ((clampedTransordinalStructure F κ Θ).obj α) := by
  by_cases hlt : α < Θ.1
  · have hsucc : Order.succ α ≤ Θ.1 := Order.succ_le_of_lt hlt
    exact clampedTransordinalStructure_objIso F κ Θ hsucc ≪≫
      adamekChainSuccIso F κ α (hlt.trans_le Θ.2) ≪≫
      F.mapIso (clampedTransordinalStructure_objIso F κ Θ hlt.le).symm
  · have hge : Θ.1 ≤ α := not_lt.1 hlt
    have hsucc_ge : Θ.1 ≤ Order.succ α := hge.trans (Order.le_succ α)
    have hΘiso : (adamekChain F κ).obj Θ ≅ F.obj ((adamekChain F κ).obj Θ) :=
      @asIso _ _ _ _ (adamekChainStr F κ Θ) hstab
    have e₁ : (clampedTransordinalStructure F κ Θ).obj (Order.succ α) ≅
        (adamekChain F κ).obj Θ :=
      eqToIso (congrArg (adamekChain F κ).obj (Subtype.ext (min_eq_right hsucc_ge)))
    have e₂ : (clampedTransordinalStructure F κ Θ).obj α ≅
        (adamekChain F κ).obj Θ :=
      eqToIso (congrArg (adamekChain F κ).obj (Subtype.ext (min_eq_right hge)))
    exact e₁ ≪≫ hΘiso ≪≫ F.mapIso e₂.symm

end AdamekChain

end Papers.arxiv_2507_16620
