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
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import Papers.arxiv_2507_16620.Transordinal

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.Order.Interval.Set.Final
import Mathlib.Order.Interval.Set.SuccOrder
import Mathlib.Order.SuccPred.Limit
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transordinal Fixed-Point Existence, Uniqueness, and Dual Terminal Coalgebra

This module formalizes Theorem 4.1 (`\label{thm:transordinalfp}`, `main.tex:171-179`) of
`arXiv:2507.16620` under its sharp Adámek hypotheses:

1. **Existence and ordinal bound**: for any nonzero limit ordinal `κ` (in particular, `κ = c.ord`
   for any regular cardinal `c`), if `C` has an initial object and colimits of chains of limit
   length `≤ κ` and `F : C ⥤ C` preserves colimits of shape `Set.Iio κ`, then the Adámek chain
   stabilizes at `κ`, its minimal stabilization rank satisfies `Θ ≤ κ`, and extending the prefix
   yields a `TransordinalStructure C` with `X_0 ≅ ⊥_ C`, `X_{α+1} ≅ F(X_α)`, and `X_Θ ≅ F(X_Θ)`.
2. **Uniqueness (initial `F`-algebra)**: `(X_Θ, inv (adamekChainStr F κ Θ))` is initial in
   `Endofunctor.Algebra F`, so every `F`-algebra `(Y, ψ)` (in particular every fixed point
   `(Z, F Z ≅ Z)`) admits a unique `F`-algebra homomorphism from `(X_Θ, ξ)`.
3. **Dual terminal coalgebra**: under the dual hypotheses (`HasTerminal C`, limits of cochains
   of limit length `≤ κ`, and preservation of limits of shape `(Set.Iio κ)ᵒᵖ`), `F` admits a
   terminal coalgebra `(Z^Θ, ζ)` with `Z^Θ ≅ F(Z^Θ)`.
4. **Non-vacuity**: on the small preorder category `Set.Iic Ordinal.omega0`, the successor
   endofunctor attains a genuinely transfinite initial fixed point at `Θ = ω`.

## Main results

* `Papers.arxiv_2507_16620.adamekChain_stabilizes_at_limit`
* `Papers.arxiv_2507_16620.adamekAlgebra_isInitial`
* `Papers.arxiv_2507_16620.thm_transordinalfp`
* `Papers.arxiv_2507_16620.thm_transordinalfp_of_isRegular`
* `Papers.arxiv_2507_16620.thm_transordinalfp_dual_coalgebra`
* `Papers.arxiv_2507_16620.thm_transordinalfp_nonvacuous`
-/

public section

namespace Papers.arxiv_2507_16620

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

universe w v u

/-! ### Part 1: Stabilization at a Continuous Limit Ordinal -/

section Stabilization

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) [HasInitial C]
variable {κ : Ordinal.{w}} [HasOrdinalColimitsUpTo C κ]

/-- If `κ` is a limit ordinal and `F` preserves colimits of shape `Set.Iio κ`, then the Adámek
chain stabilizes at stage `κ` (`adamekChainStr F κ ⟨κ, le_refl κ⟩` is an isomorphism). -/
theorem adamekChain_stabilizes_at_limit (hκ : Order.IsSuccLimit κ)
    [PreservesColimitsOfShape (Set.Iio κ) F] :
    StabilizesAt F κ ⟨κ, le_refl κ⟩ := by
  let topκ : Set.Iic κ := ⟨κ, le_refl κ⟩
  let succFn : Set.Iio topκ → Set.Iio topκ :=
    fun x => ⟨⟨Order.succ x.1.1, (hκ.succ_lt x.2).le⟩, hκ.succ_lt x.2⟩
  have hmono : Monotone succFn := fun x₁ x₂ h =>
    show Order.succ x₁.1.1 ≤ Order.succ x₂.1.1 from Order.succ_le_succ h
  let S : Set.Iio topκ ⥤ Set.Iio topκ := hmono.functor
  have hSFinal : S.Final := by
    rw [Monotone.final_functor_iff]
    intro x
    exact ⟨x, Order.le_succ x.1.1⟩
  let D : Set.Iio topκ ⥤ C := (Set.principalSegIio topκ).monotone.functor ⋙ adamekChain F κ
  let c : Cocone D := (Set.principalSegIio topκ).cocone (adamekChain F κ)
  have hc : IsColimit c := adamekChainIsColimit F κ κ (le_refl κ) hκ
  have : PreservesColimitsOfShape (Set.Iio topκ) F :=
    preservesColimitsOfShape_of_equiv (iioIicOrderIso κ (le_refl κ)).equivalence.symm F
  have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  have hcS : IsColimit (c.whisker S) := (Functor.Final.isColimitWhiskerEquiv S c).2 hc
  let e : S ⋙ D ≅ D ⋙ F :=
    NatIso.ofComponents (fun x => adamekChainSuccIso F κ x.1.1 x.2) fun {x₁ x₂} u =>
      adamekChain_map_succ_succ F κ (leOfHom u) x₂.2
  let c₁ : Cocone (D ⋙ F) :=
    { pt := c.pt
      ι :=
        { app x := (adamekChainSuccIso F κ x.1.1 x.2).inv ≫ c.ι.app (S.obj x)
          naturality x₁ x₂ u := by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            rw [Category.comp_id]
            have hnat := e.inv.naturality u
            dsimp only [e, NatIso.ofComponents_inv_app, Functor.comp_map] at hnat
            rw [← Category.assoc, hnat, Category.assoc]
            exact congrArg (fun m => (adamekChainSuccIso F κ x₁.1.1 x₁.2).inv ≫ m)
              (c.w (S.map u)) } }
  have hc₁ : IsColimit c₁ := by
    refine (IsColimit.precomposeHomEquiv e c₁).1 ?_
    refine IsColimit.ofIsoColimit hcS (Cocone.ext (Iso.refl _) fun x => ?_)
    dsimp [c₁, e]
    rw [Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  let ξ : F.obj ((adamekChain F κ).obj topκ) ≅ (adamekChain F κ).obj topκ :=
    IsColimit.coconePointUniqueUpToIso hcF hc₁
  have hξ_fac (x : Set.Iio topκ) :
      F.map (c.ι.app x) ≫ ξ.hom =
        (adamekChainSuccIso F κ x.1.1 x.2).inv ≫ c.ι.app (S.obj x) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hcF hc₁ x
  have hcomp : adamekChainStr F κ topκ ≫ ξ.hom = 𝟙 ((adamekChain F κ).obj topκ) := by
    refine hc.hom_ext fun x => ?_
    rw [← Category.assoc]
    have hnat : c.ι.app x ≫ adamekChainStr F κ topκ =
        adamekChainStr F κ x.1 ≫ F.map (c.ι.app x) :=
      (adamekChainStr_naturality F κ x.2.le).symm
    rw [hnat, Category.assoc, hξ_fac x, ← Category.assoc,
      ← adamekChain_map_succ F κ x.1.1 x.2]
    dsimp [c]
    rw [Category.comp_id]
    exact (adamekChain F κ).map_comp
      (homOfLE (Order.le_succ x.1.1) : x.1 ⟶ (S.obj x).1)
      (homOfLE (hκ.succ_lt x.2).le : (S.obj x).1 ⟶ topκ) |>.symm
  have hstr_eq : adamekChainStr F κ topκ = ξ.inv := by
    calc adamekChainStr F κ topκ
        = adamekChainStr F κ topκ ≫ (ξ.hom ≫ ξ.inv) := by rw [Iso.hom_inv_id, Category.comp_id]
      _ = (adamekChainStr F κ topκ ≫ ξ.hom) ≫ ξ.inv := by rw [Category.assoc]
      _ = ξ.inv := by rw [hcomp, Category.id_comp]
  exact (stabilizesAt_iff F κ topκ).2 (by rw [hstr_eq]; infer_instance)

end Stabilization

/-! ### Part 2: Initiality of the Stabilized `F`-Algebra -/

section Initiality

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) [HasInitial C]
variable (κ : Ordinal.{w}) [HasOrdinalColimitsUpTo C κ]

/-- The `F`-algebra `(X_Θ, (w_{Θ,Θ+1})⁻¹)` induced by stabilization at `Θ ≤ κ`. -/
@[expose] noncomputable def adamekAlgebra (Θ : Set.Iic κ) (hstab : StabilizesAt F κ Θ) :
    Algebra F where
  a := (adamekChain F κ).obj Θ
  str := (@asIso _ _ _ _ (adamekChainStr F κ Θ) hstab).inv

/-- Left inverse relation between `adamekChainStr` and the structure map of `adamekAlgebra`. -/
theorem adamekChainStr_comp_adamekAlgebra_str (Θ : Set.Iic κ) (hstab : StabilizesAt F κ Θ) :
    adamekChainStr F κ Θ ≫ (adamekAlgebra F κ Θ hstab).str = 𝟙 ((adamekChain F κ).obj Θ) := by
  have : IsIso (adamekChainStr F κ Θ) := hstab
  exact (@asIso _ _ _ _ (adamekChainStr F κ Θ) hstab).hom_inv_id

/-- Right inverse relation between the structure map of `adamekAlgebra` and `adamekChainStr`. -/
theorem adamekAlgebra_str_comp_adamekChainStr (Θ : Set.Iic κ) (hstab : StabilizesAt F κ Θ) :
    (adamekAlgebra F κ Θ hstab).str ≫ adamekChainStr F κ Θ =
      𝟙 (F.obj ((adamekChain F κ).obj Θ)) := by
  have : IsIso (adamekChainStr F κ Θ) := hstab
  exact (@asIso _ _ _ _ (adamekChainStr F κ Θ) hstab).inv_hom_id

/-- The structure morphism of `adamekAlgebra` is an isomorphism. -/
theorem isIso_adamekAlgebra_str (Θ : Set.Iic κ) (hstab : StabilizesAt F κ Θ) :
    IsIso (adamekAlgebra F κ Θ hstab).str :=
  ⟨⟨adamekChainStr F κ Θ, adamekAlgebra_str_comp_adamekChainStr F κ Θ hstab,
    adamekChainStr_comp_adamekAlgebra_str F κ Θ hstab⟩⟩

/-- Compatible cocone from the prefix `Set.Iic j` of the Adámek chain into an `F`-algebra `Y`,
satisfying the recursive `F`-algebra equation at successor stages. -/
private structure AlgPrefixCocone (j : Set.Iic κ) (Y : Algebra F) where
  app (i : Set.Iic j) : (adamekChain F κ).obj i.1 ⟶ Y.a
  compat ⦃i₁ i₂ : Set.Iic j⦄ (h : i₁ ≤ i₂) :
    (adamekChain F κ).map (homOfLE h) ≫ app i₂ = app i₁
  succ_eq (i : Ordinal.{w}) (hi : i < j.1) :
    app ⟨⟨Order.succ i, (Order.succ_le_of_lt hi).trans j.2⟩, Order.succ_le_of_lt hi⟩ =
      (adamekChainSuccIso F κ i (hi.trans_le j.2)).hom ≫
        F.map (app ⟨⟨i, hi.le.trans j.2⟩, hi.le⟩) ≫ Y.str

private lemma algPrefixCocone_ext {j : Set.Iic κ} {Y : Algebra F}
    {c₁ c₂ : AlgPrefixCocone F κ j Y} (h : ∀ i, c₁.app i = c₂.app i) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  funext i
  exact h i

private def botIic (j : Set.Iic κ) : Set.Iic j :=
  ⟨⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩, Set.mem_Iic.2 bot_le⟩

private lemma algPrefixCocone_bot_eq {j : Set.Iic κ} {Y : Algebra F}
    (c : AlgPrefixCocone F κ j Y) :
    c.app (botIic κ j) = (adamekChainBotIso F κ).hom ≫ initial.to Y.a := by
  let hIso := adamekChainBotIso F κ
  let f : (adamekChain F κ).obj ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ ⟶ Y.a :=
    c.app (botIic κ j)
  have hEq : hIso.inv ≫ f = initial.to Y.a := initial.hom_ext _ _
  change f = hIso.hom ≫ initial.to Y.a
  rw [← Category.id_comp f, ← hIso.hom_inv_id, Category.assoc, hEq]

private theorem algPrefixCocone_subsingleton (j : Set.Iic κ) (Y : Algebra F) :
    Subsingleton (AlgPrefixCocone F κ j Y) := by
  refine ⟨fun c₁ c₂ => algPrefixCocone_ext F κ fun i => ?_⟩
  induction i using SuccOrder.limitRecOn with
  | isMin x hx =>
    have hxEq : x = botIic κ j := hx.eq_bot
    subst hxEq
    rw [algPrefixCocone_bot_eq, algPrefixCocone_bot_eq]
  | succ x hx ih =>
    have hxlt : x.1.1 < j.1 := by
      by_contra hge
      have hxEq : x = ⟨j, le_refl j⟩ :=
        Subtype.ext (Subtype.ext (le_antisymm x.2 (not_lt.1 hge)))
      exact hx (hxEq ▸ isMax_top)
    have hsuccEq : Order.succ x =
        ⟨⟨Order.succ x.1.1, (Order.succ_le_of_lt hxlt).trans j.2⟩, Order.succ_le_of_lt hxlt⟩ := by
      apply Subtype.ext
      have h1 : (Order.succ x).1 = Order.succ x.1 := Set.Iic.coe_succ_of_not_isMax hx
      have hnotmax1 : ¬ IsMax x.1 := fun hm =>
        (not_le_of_gt (hxlt.trans_le j.2)) (hm (b := ⟨κ, le_refl κ⟩) (hxlt.trans_le j.2).le)
      apply Subtype.ext
      rw [h1, Set.Iic.coe_succ_of_not_isMax hnotmax1]
    rw [hsuccEq, c₁.succ_eq x.1.1 hxlt, c₂.succ_eq x.1.1 hxlt]
    have hEqApp : c₁.app ⟨⟨x.1.1, hxlt.le.trans j.2⟩, hxlt.le⟩ =
        c₂.app ⟨⟨x.1.1, hxlt.le.trans j.2⟩, hxlt.le⟩ := ih
    rw [hEqApp]
  | isSuccLimit x hx ih =>
    have hlim1 : Order.IsSuccLimit x.1 := isSuccLimit_val_of_iic hx
    have hlimVal : Order.IsSuccLimit x.1.1 := isSuccLimit_val_of_iic hlim1
    have hc := adamekChainIsColimit F κ x.1.1 x.1.2 hlimVal
    refine hc.hom_ext fun y => ?_
    have hyx : y.1 < x.1 := y.2
    have hyj : y.1 ≤ j := hyx.le.trans x.2
    have hy : (⟨y.1, hyj⟩ : Set.Iic j) < x := hyx
    have h1 := c₁.compat (i₁ := ⟨y.1, hyj⟩) (i₂ := x) hy.le
    have h2 := c₂.compat (i₁ := ⟨y.1, hyj⟩) (i₂ := x) hy.le
    change (adamekChain F κ).map (homOfLE hyx.le) ≫ c₁.app x =
      (adamekChain F κ).map (homOfLE hyx.le) ≫ c₂.app x
    rw [h1, h2, ih ⟨y.1, hyj⟩ hy]

private theorem algPrefixCocone_str_eq {j : Set.Iic κ} {Y : Algebra F}
    (c : AlgPrefixCocone F κ j Y) (i : Set.Iic j) :
    adamekChainStr F κ i.1 ≫ F.map (c.app i) ≫ Y.str = c.app i := by
  induction i using SuccOrder.limitRecOn with
  | isMin x hx =>
    have hxEq : x = botIic κ j := hx.eq_bot
    subst hxEq
    have hIso := adamekChainBotIso F κ
    have hEq : hIso.inv ≫
        (adamekChainStr F κ ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ ≫
          F.map (c.app (botIic κ j)) ≫ Y.str) =
        hIso.inv ≫ c.app (botIic κ j) :=
      initial.hom_ext _ _
    exact (cancel_epi hIso.inv).1 hEq
  | succ x hx ih =>
    have hxlt : x.1.1 < j.1 := by
      by_contra hge
      have hxEq : x = ⟨j, le_refl j⟩ :=
        Subtype.ext (Subtype.ext (le_antisymm x.2 (not_lt.1 hge)))
      exact hx (hxEq ▸ isMax_top)
    have hxκ : x.1.1 < κ := hxlt.trans_le j.2
    have hsuccEq : Order.succ x =
        ⟨⟨Order.succ x.1.1, Order.succ_le_of_lt hxκ⟩, Order.succ_le_of_lt hxlt⟩ := by
      apply Subtype.ext
      have h1 : (Order.succ x).1 = Order.succ x.1 := Set.Iic.coe_succ_of_not_isMax hx
      have hnotmax1 : ¬ IsMax x.1 := fun hm =>
        (not_le_of_gt hxκ) (hm (b := ⟨κ, le_refl κ⟩) hxκ.le)
      apply Subtype.ext
      rw [h1, Set.Iic.coe_succ_of_not_isMax hnotmax1]
    rw [hsuccEq, c.succ_eq x.1.1 hxlt]
    let ax : (adamekChain F κ).obj x.1 ⟶ Y.a := c.app x
    have hih : adamekChainStr F κ x.1 ≫ F.map ax ≫ Y.str = ax := ih
    calc adamekChainStr F κ ⟨Order.succ x.1.1, Order.succ_le_of_lt hxκ⟩ ≫
          F.map ((adamekChainSuccIso F κ x.1.1 hxκ).hom ≫ F.map ax ≫ Y.str) ≫ Y.str
        = (adamekChainStr F κ ⟨Order.succ x.1.1, Order.succ_le_of_lt hxκ⟩ ≫
            F.map (adamekChainSuccIso F κ x.1.1 hxκ).hom) ≫
            F.map (F.map ax ≫ Y.str) ≫ Y.str := by
          rw [F.map_comp, Category.assoc, Category.assoc]
      _ = ((adamekChainSuccIso F κ x.1.1 hxκ).hom ≫
            F.map (adamekChainStr F κ x.1)) ≫
            F.map (F.map ax ≫ Y.str) ≫ Y.str := by
          rw [adamekChainStr_succ F κ x.1.1 hxκ]
      _ = (adamekChainSuccIso F κ x.1.1 hxκ).hom ≫
            F.map (adamekChainStr F κ x.1 ≫ F.map ax ≫ Y.str) ≫ Y.str := by
          rw [Category.assoc, ← Category.assoc (F.map (adamekChainStr F κ x.1)), ← F.map_comp]
      _ = (adamekChainSuccIso F κ x.1.1 hxκ).hom ≫ F.map ax ≫ Y.str := by rw [hih]
  | isSuccLimit x hx ih =>
    have hlim1 : Order.IsSuccLimit x.1 := isSuccLimit_val_of_iic hx
    have hlimVal : Order.IsSuccLimit x.1.1 := isSuccLimit_val_of_iic hlim1
    have hc := adamekChainIsColimit F κ x.1.1 x.1.2 hlimVal
    refine hc.hom_ext fun y => ?_
    have hyx : y.1 < x.1 := y.2
    have hyj : y.1 ≤ j := hyx.le.trans x.2
    have hy : (⟨y.1, hyj⟩ : Set.Iic j) < x := hyx
    change (adamekChain F κ).map (homOfLE hyx.le) ≫
        (adamekChainStr F κ x.1 ≫ F.map (c.app x) ≫ Y.str) =
      (adamekChain F κ).map (homOfLE hyx.le) ≫ c.app x
    rw [← Category.assoc, ← adamekChainStr_naturality F κ hyx.le, Category.assoc,
      ← Category.assoc (F.map _), ← F.map_comp, c.compat (i₁ := ⟨y.1, hyj⟩) (i₂ := x) hy.le,
      ih ⟨y.1, hyj⟩ hy]

private def algPrefixCoconeTrunc {j₁ j₂ : Set.Iic κ} (h : j₁ ≤ j₂) {Y : Algebra F}
    (c : AlgPrefixCocone F κ j₂ Y) : AlgPrefixCocone F κ j₁ Y where
  app i := c.app ⟨i.1, i.2.trans h⟩
  compat i₁ i₂ h₁₂ := c.compat (i₁ := ⟨i₁.1, i₁.2.trans h⟩) (i₂ := ⟨i₂.1, i₂.2.trans h⟩) h₁₂
  succ_eq i hi := c.succ_eq i (hi.trans_le h)

private theorem algPrefixCocone_nonempty (j : Set.Iic κ) (Y : Algebra F) :
    Nonempty (AlgPrefixCocone F κ j Y) := by
  induction j using SuccOrder.limitRecOn with
  | isMin x hx =>
    have hxEq : x = ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ := hx.eq_bot
    subst hxEq
    refine ⟨{
      app := fun i =>
        have hiEq : i.1 = ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ := le_antisymm i.2 bot_le
        eqToHom (congrArg (adamekChain F κ).obj hiEq) ≫
          (adamekChainBotIso F κ).hom ≫ initial.to Y.a
      compat := fun i₁ i₂ h => by
        have h₁ : i₁.1 = ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ := le_antisymm i₁.2 bot_le
        have h₂ : i₂.1 = ⟨(⊥ : Ordinal.{w}), Set.mem_Iic.2 bot_le⟩ := le_antisymm i₂.2 bot_le
        have hEq : i₁ = i₂ := Subtype.ext (h₁.trans h₂.symm)
        subst hEq
        simp [homOfLE_refl]
      succ_eq := fun i hi => (not_lt_of_ge (bot_le : (⊥ : Ordinal.{w}) ≤ i) hi).elim }⟩
  | succ x hx ih =>
    obtain ⟨c⟩ := ih
    have hxlt : x.1 < κ := by
      by_contra hge
      have hxEq : x = ⟨κ, le_refl κ⟩ := Subtype.ext (le_antisymm x.2 (not_lt.1 hge))
      exact hx (hxEq ▸ isMax_top)
    have hsuccVal : Order.succ x = ⟨Order.succ x.1, Order.succ_le_of_lt hxlt⟩ := by
      apply Subtype.ext
      exact Set.Iic.coe_succ_of_not_isMax hx
    let appTop : (adamekChain F κ).obj (Order.succ x) ⟶ Y.a :=
      eqToHom (congrArg (adamekChain F κ).obj hsuccVal) ≫
        (adamekChainSuccIso F κ x.1 hxlt).hom ≫
        F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str
    have hstep : (adamekChain F κ).map (homOfLE (Order.le_succ x)) ≫ appTop =
        c.app ⟨x, le_refl x⟩ := by
      dsimp only [appTop]
      rw [← Category.assoc, ← Category.assoc]
      have hmap : (adamekChain F κ).map (homOfLE (Order.le_succ x)) ≫
          eqToHom (congrArg (adamekChain F κ).obj hsuccVal) =
          (adamekChain F κ).map
            (homOfLE (Order.le_succ x.1) :
              x ⟶ ⟨Order.succ x.1, Order.succ_le_of_lt hxlt⟩) := by
        rw [← eqToHom_map (adamekChain F κ) hsuccVal, ← Functor.map_comp]
        rfl
      rw [hmap, adamekChain_map_succ F κ x.1 hxlt]
      have hcancel :
          (adamekChainStr F κ ⟨x.1, hxlt.le⟩ ≫ (adamekChainSuccIso F κ x.1 hxlt).inv) ≫
              (adamekChainSuccIso F κ x.1 hxlt).hom ≫ F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str =
            adamekChainStr F κ x ≫ F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str := by
        calc (adamekChainStr F κ ⟨x.1, hxlt.le⟩ ≫ (adamekChainSuccIso F κ x.1 hxlt).inv) ≫
              (adamekChainSuccIso F κ x.1 hxlt).hom ≫ F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str
            = adamekChainStr F κ x ≫
                ((adamekChainSuccIso F κ x.1 hxlt).inv ≫ (adamekChainSuccIso F κ x.1 hxlt).hom) ≫
                F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str := by simp only [Category.assoc]
          _ = adamekChainStr F κ x ≫ F.map (c.app ⟨x, le_refl x⟩) ≫ Y.str := by
              rw [Iso.inv_hom_id, Category.id_comp]
      rw [Category.assoc, hcancel, algPrefixCocone_str_eq F κ c ⟨x, le_refl x⟩]
    refine ⟨{
      app := fun i =>
        if hi : i.1 ≤ x then c.app ⟨i.1, hi⟩
        else eqToHom (congrArg (adamekChain F κ).obj
          (le_antisymm i.2 (Order.succ_le_of_lt (lt_of_not_ge hi)))) ≫ appTop
      compat := fun i₁ i₂ h₁₂ => by
        split_ifs with h₂ h₁ h₁
        · exact c.compat (i₁ := ⟨i₁.1, h₁⟩) (i₂ := ⟨i₂.1, h₂⟩) h₁₂
        · exact (h₁ (show i₁.1 ≤ x from le_trans h₁₂ h₂)).elim
        · have h₂Eq : i₂.1 = Order.succ x :=
            le_antisymm i₂.2 (Order.succ_le_of_lt (lt_of_not_ge h₂))
          have hfactor : (adamekChain F κ).map (homOfLE h₁₂) ≫
              eqToHom (congrArg (adamekChain F κ).obj h₂Eq) =
              (adamekChain F κ).map (homOfLE h₁) ≫
                (adamekChain F κ).map (homOfLE (Order.le_succ x)) := by
            rw [← eqToHom_map (adamekChain F κ) h₂Eq, ← Functor.map_comp, ← Functor.map_comp]
            rfl
          rw [← Category.assoc, hfactor, Category.assoc, hstep,
            c.compat (i₁ := ⟨i₁.1, h₁⟩) (i₂ := ⟨x, le_refl x⟩) h₁]
        · have h₁Eq : i₁.1 = Order.succ x :=
            le_antisymm i₁.2 (Order.succ_le_of_lt (lt_of_not_ge h₁))
          have h₂Eq : i₂.1 = Order.succ x :=
            le_antisymm i₂.2 (Order.succ_le_of_lt (lt_of_not_ge h₂))
          have hEq : i₁ = i₂ := Subtype.ext (h₁Eq.trans h₂Eq.symm)
          subst hEq
          simp [homOfLE_refl]
      succ_eq := fun i hi => by
        have hi' : i ≤ x.1 := by
          have : i < Order.succ x.1 := by simpa [hsuccVal] using hi
          exact Order.le_of_lt_succ this
        rcases hi'.eq_or_lt with rfl | hlt
        · have hnotle : ¬ (⟨Order.succ x.1, Order.succ_le_of_lt hxlt⟩ : Set.Iic κ) ≤ x := by
            intro hle
            exact (Order.lt_succ x.1).not_ge hle
          have hleSelf : (⟨x.1, hxlt.le⟩ : Set.Iic κ) ≤ x := le_refl x
          simp only [hnotle, hleSelf, ↓reduceDIte]
          dsimp only [appTop]
          rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]
        · have hsucc_le : (⟨Order.succ i, (Order.succ_le_of_lt hi).trans (Order.succ x).2⟩ :
              Set.Iic κ) ≤ x := Order.succ_le_of_lt hlt
          have hi_le : (⟨i, hi.le.trans (Order.succ x).2⟩ : Set.Iic κ) ≤ x := hlt.le
          simp only [hsucc_le, hi_le, ↓reduceDIte]
          exact c.succ_eq i hlt }⟩
  | isSuccLimit x hx ih =>
    have hlimVal : Order.IsSuccLimit x.1 := isSuccLimit_val_of_iic hx
    have hc := adamekChainIsColimit F κ x.1 x.2 hlimVal
    let pick (i : Set.Iic κ) (hi : i < x) : AlgPrefixCocone F κ i Y :=
      (ih i hi).some
    have hpick_agree {i₁ i₂ : Set.Iic κ} (h₁₂ : i₁ ≤ i₂) (h₂ : i₂ < x) :
        (adamekChain F κ).map (homOfLE h₁₂) ≫ (pick i₂ h₂).app ⟨i₂, le_refl i₂⟩ =
          (pick i₁ (h₁₂.trans_lt h₂)).app ⟨i₁, le_refl i₁⟩ := by
      have hsub : algPrefixCoconeTrunc F κ h₁₂ (pick i₂ h₂) = pick i₁ (h₁₂.trans_lt h₂) :=
        (algPrefixCocone_subsingleton F κ i₁ Y).elim _ _
      rw [← hsub]
      exact (pick i₂ h₂).compat (i₁ := ⟨i₁, h₁₂⟩) (i₂ := ⟨i₂, le_refl i₂⟩) h₁₂
    let limitCocone : Cocone ((Set.principalSegIio x).monotone.functor ⋙ adamekChain F κ) :=
      { pt := Y.a
        ι :=
          { app i := (pick i.1 i.2).app ⟨i.1, le_refl i.1⟩
            naturality i₁ i₂ u := by
              dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                Functor.const_obj_map]
              rw [Category.comp_id]
              exact hpick_agree (leOfHom u) i₂.2 } }
    let appLim : (adamekChain F κ).obj x ⟶ Y.a := hc.desc limitCocone
    refine ⟨{
      app := fun i =>
        if hi : i.1 < x then (pick i.1 hi).app ⟨i.1, le_refl i.1⟩
        else eqToHom (congrArg (adamekChain F κ).obj
          (le_antisymm i.2 (le_of_not_gt hi))) ≫ appLim
      compat := fun i₁ i₂ h₁₂ => by
        split_ifs with h₂ h₁ h₁
        · exact hpick_agree h₁₂ h₂
        · exact (h₁ (lt_of_le_of_lt h₁₂ h₂)).elim
        · have h₂Eq : i₂.1 = x := le_antisymm i₂.2 (le_of_not_gt h₂)
          have hfactor : (adamekChain F κ).map (homOfLE h₁₂) ≫
              eqToHom (congrArg (adamekChain F κ).obj h₂Eq) =
              ((Set.principalSegIio x).cocone (adamekChain F κ)).ι.app ⟨i₁.1, h₁⟩ := by
            rw [← eqToHom_map (adamekChain F κ) h₂Eq, ← Functor.map_comp]
            rfl
          rw [← Category.assoc, hfactor]
          exact hc.fac limitCocone ⟨i₁.1, h₁⟩
        · have h₁Eq : i₁.1 = x := le_antisymm i₁.2 (le_of_not_gt h₁)
          have h₂Eq : i₂.1 = x := le_antisymm i₂.2 (le_of_not_gt h₂)
          have hEq : i₁ = i₂ := Subtype.ext (h₁Eq.trans h₂Eq.symm)
          subst hEq
          simp [homOfLE_refl]
      succ_eq := fun i hi => by
        have hsucc_lt : Order.succ i < x.1 := hlimVal.succ_lt hi
        have hi_lt : (⟨i, hi.le.trans x.2⟩ : Set.Iic κ) < x := hi
        have hs_lt : (⟨Order.succ i, (Order.succ_le_of_lt hi).trans x.2⟩ : Set.Iic κ) < x :=
          hsucc_lt
        simp only [hs_lt, hi_lt, ↓reduceDIte]
        have hsub : algPrefixCoconeTrunc F κ (Order.le_succ i)
            (pick ⟨Order.succ i, (Order.succ_le_of_lt hi).trans x.2⟩ hs_lt) =
            pick ⟨i, hi.le.trans x.2⟩ hi_lt :=
          (algPrefixCocone_subsingleton F κ ⟨i, hi.le.trans x.2⟩ Y).elim _ _
        rw [← hsub]
        exact (pick ⟨Order.succ i, (Order.succ_le_of_lt hi).trans x.2⟩ hs_lt).succ_eq
          i (Order.lt_succ i) }⟩

/-- If the Adámek chain stabilizes at `Θ ≤ κ`, then `adamekAlgebra F κ Θ hstab` is an initial
object in the category `Endofunctor.Algebra F` (Theorem 4.1(2)). -/
noncomputable def adamekAlgebra_isInitial (Θ : Set.Iic κ) (hstab : StabilizesAt F κ Θ) :
    IsInitial (adamekAlgebra F κ Θ hstab) := by
  let ξΘ : F.obj ((adamekChain F κ).obj Θ) ⟶ (adamekChain F κ).obj Θ :=
    (adamekAlgebra F κ Θ hstab).str
  have hstr_xi : adamekChainStr F κ Θ ≫ ξΘ = 𝟙 ((adamekChain F κ).obj Θ) :=
    adamekChainStr_comp_adamekAlgebra_str F κ Θ hstab
  have hxi_str : ξΘ ≫ adamekChainStr F κ Θ = 𝟙 (F.obj ((adamekChain F κ).obj Θ)) :=
    adamekAlgebra_str_comp_adamekChainStr F κ Θ hstab
  exact IsInitial.ofUniqueHom
    (fun Y =>
      let c : AlgPrefixCocone F κ Θ Y := (algPrefixCocone_nonempty F κ Θ Y).some
      { f := c.app ⟨Θ, le_refl Θ⟩
        h := by
          change F.map (c.app ⟨Θ, le_refl Θ⟩) ≫ Y.str = ξΘ ≫ c.app ⟨Θ, le_refl Θ⟩
          have hstr := algPrefixCocone_str_eq F κ c ⟨Θ, le_refl Θ⟩
          calc F.map (c.app ⟨Θ, le_refl Θ⟩) ≫ Y.str
              = 𝟙 _ ≫ F.map (c.app ⟨Θ, le_refl Θ⟩) ≫ Y.str := (Category.id_comp _).symm
            _ = (ξΘ ≫ adamekChainStr F κ Θ) ≫ F.map (c.app ⟨Θ, le_refl Θ⟩) ≫ Y.str := by
                rw [hxi_str]
            _ = ξΘ ≫ (adamekChainStr F κ Θ ≫ F.map (c.app ⟨Θ, le_refl Θ⟩) ≫ Y.str) := by
                rw [Category.assoc]
            _ = ξΘ ≫ c.app ⟨Θ, le_refl Θ⟩ := by rw [hstr] })
    (fun Y n => by
      let c : AlgPrefixCocone F κ Θ Y := (algPrefixCocone_nonempty F κ Θ Y).some
      let nf : (adamekChain F κ).obj Θ ⟶ Y.a := n.f
      have hnh : F.map nf ≫ Y.str = ξΘ ≫ nf := n.h
      have hn_str : adamekChainStr F κ Θ ≫ F.map nf ≫ Y.str = nf := by
        calc adamekChainStr F κ Θ ≫ F.map nf ≫ Y.str
            = adamekChainStr F κ Θ ≫ ξΘ ≫ nf := by rw [hnh]
          _ = (adamekChainStr F κ Θ ≫ ξΘ) ≫ nf := by rw [Category.assoc]
          _ = nf := by rw [hstr_xi, Category.id_comp]
      let cn : AlgPrefixCocone F κ Θ Y :=
        { app := fun i => (adamekChain F κ).map (homOfLE i.2) ≫ nf
          compat := fun i₁ i₂ h₁₂ => by
            rw [← Category.assoc, ← Functor.map_comp]
            rfl
          succ_eq := fun i hi => by
            have hiκ : i < κ := hi.trans_le Θ.2
            have hsucc_le : (⟨Order.succ i, Order.succ_le_of_lt hiκ⟩ : Set.Iic κ) ≤ Θ :=
              Order.succ_le_of_lt hi
            have hle : (⟨i, hiκ.le⟩ : Set.Iic κ) ≤ Θ := hi.le
            have hstr := adamekChainStr_succ F κ i hiκ
            have hstr' : adamekChainStr F κ ⟨Order.succ i, Order.succ_le_of_lt hiκ⟩ =
                (adamekChainSuccIso F κ i hiκ).hom ≫
                  F.map (adamekChainStr F κ ⟨i, hiκ.le⟩) ≫
                  F.map (adamekChainSuccIso F κ i hiκ).inv := by
              have h := congrArg
                (fun g => g ≫ F.map (adamekChainSuccIso F κ i hiκ).inv) hstr
              rw [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
                Category.comp_id, Category.assoc] at h
              exact h
            have hcomp :
                (adamekChain F κ).map
                    (homOfLE (Order.le_succ i) :
                      (⟨i, hiκ.le⟩ : Set.Iic κ) ⟶
                        ⟨Order.succ i, Order.succ_le_of_lt hiκ⟩) ≫
                  (adamekChain F κ).map (homOfLE hsucc_le) =
                (adamekChain F κ).map (homOfLE hle) := by
              rw [← Functor.map_comp]
              rfl
            calc (adamekChain F κ).map (homOfLE hsucc_le) ≫ nf
                = (adamekChain F κ).map (homOfLE hsucc_le) ≫
                    adamekChainStr F κ Θ ≫ F.map nf ≫ Y.str := by rw [hn_str]
              _ = ((adamekChain F κ).map (homOfLE hsucc_le) ≫ adamekChainStr F κ Θ) ≫
                    F.map nf ≫ Y.str := by rw [Category.assoc]
              _ = (adamekChainStr F κ ⟨Order.succ i, Order.succ_le_of_lt hiκ⟩ ≫
                    F.map ((adamekChain F κ).map (homOfLE hsucc_le))) ≫
                    F.map nf ≫ Y.str := by rw [← adamekChainStr_naturality F κ hsucc_le]
              _ = (adamekChainSuccIso F κ i hiκ).hom ≫
                    (F.map (adamekChainStr F κ ⟨i, hiκ.le⟩) ≫
                      F.map (adamekChainSuccIso F κ i hiκ).inv ≫
                      F.map ((adamekChain F κ).map (homOfLE hsucc_le)) ≫
                      F.map nf) ≫ Y.str := by
                  rw [hstr']
                  simp only [Category.assoc]
              _ = (adamekChainSuccIso F κ i hiκ).hom ≫
                    F.map ((adamekChain F κ).map (homOfLE hle) ≫ nf) ≫ Y.str := by
                  have hmapEq :
                      F.map (adamekChainStr F κ ⟨i, hiκ.le⟩) ≫
                        F.map (adamekChainSuccIso F κ i hiκ).inv ≫
                        F.map ((adamekChain F κ).map (homOfLE hsucc_le)) ≫
                        F.map nf =
                      F.map ((adamekChain F κ).map (homOfLE hle) ≫ nf) := by
                    rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← Category.assoc,
                      ← Category.assoc, ← adamekChain_map_succ F κ i hiκ, hcomp]
                  rw [hmapEq] }
      have hEq : cn = c := (algPrefixCocone_subsingleton F κ Θ Y).elim cn c
      apply Algebra.Hom.ext
      have happ : (adamekChain F κ).map (homOfLE (le_refl Θ)) ≫ nf = c.app ⟨Θ, le_refl Θ⟩ :=
        congrArg (fun x => x.app ⟨Θ, le_refl Θ⟩) hEq
      have hId : (adamekChain F κ).map (homOfLE (le_refl Θ)) = 𝟙 ((adamekChain F κ).obj Θ) :=
        (adamekChain F κ).map_id Θ
      rw [hId, Category.id_comp] at happ
      exact happ)

end Initiality

/-! ### Theorem 4.1: Transordinal Fixed-Point Existence and Uniqueness -/

section MainTheorem

variable {C : Type u} [Category.{v} C] (F : C ⥤ C) [HasInitial C]

/-- **Theorem 4.1 (Transordinal Fixed-Point Existence and Uniqueness)**
(`\label{thm:transordinalfp}`, `main.tex:171-179`):
Let `C` be a category with an initial object and colimits of chains of limit length `≤ κ`, where
`κ` is a nonzero limit ordinal (e.g., any regular cardinal `c.ord`), and let `F : C ⥤ C` preserve
colimits of shape `Set.Iio κ`. Then:
1. *(Existence & Ordinal bound)* The Adámek chain stabilizes at a minimal ordinal `Θ ≤ κ`,
   yielding a `TransordinalStructure C` of rank `Θ` with `X_0 ≅ ⊥_ C`, `X_{α+1} ≅ F(X_α)` for
   all `α`, and `X_Θ ≅ F(X_Θ)`.
2. *(Uniqueness & Universality)* Equipped with `ξ = (w_{Θ,Θ+1})⁻¹ : F(X_Θ) ⟶ X_Θ`, `(X_Θ, ξ)`
   is an initial `F`-algebra: every `F`-algebra `(Y, ψ)` (and in particular every fixed point
   `(Z, F Z ≅ Z)`) admits a unique `F`-algebra homomorphism from `(X_Θ, ξ)`. -/
theorem thm_transordinalfp {κ : Ordinal.{w}} [HasOrdinalColimitsUpTo C κ]
    (hκ : Order.IsSuccLimit κ) [PreservesColimitsOfShape (Set.Iio κ) F] :
    ∃ (A : TransordinalStructure.{w} C) (ξ : F.obj A.stabilizedObj ⟶ A.stabilizedObj),
      A.stabilizationRank ≤ κ ∧
      Nonempty (A.obj (⊥ : Ordinal.{w}) ≅ ⊥_ C) ∧
      (∀ α : Ordinal.{w}, Nonempty (A.obj (Order.succ α) ≅ F.obj (A.obj α))) ∧
      IsIso ξ ∧
      Nonempty (IsInitial (⟨A.stabilizedObj, ξ⟩ : Algebra F)) ∧
      (∀ (Y : Algebra F), Nonempty (Unique ((⟨A.stabilizedObj, ξ⟩ : Algebra F) ⟶ Y))) := by
  have hstabκ : StabilizesAt F κ ⟨κ, le_refl κ⟩ := adamekChain_stabilizes_at_limit F hκ
  have hex : ∃ α : Set.Iic κ, StabilizesAt F κ α := ⟨⟨κ, le_refl κ⟩, hstabκ⟩
  let Θ : Set.Iic κ := stabilizationRank F κ hex
  have hstabΘ : StabilizesAt F κ Θ := stabilizesAt_stabilizationRank F κ hex
  let A : TransordinalStructure.{w} C := clampedTransordinalStructure F κ Θ
  let initAlg : Algebra F := adamekAlgebra F κ Θ hstabΘ
  let eStab : A.stabilizedObj ≅ initAlg.a :=
    eqToIso (clampedTransordinalStructure_stabilizedObj F κ Θ)
  have hInit : IsInitial initAlg := adamekAlgebra_isInitial F κ Θ hstabΘ
  let ξ : F.obj A.stabilizedObj ⟶ A.stabilizedObj :=
    F.map eStab.hom ≫ initAlg.str ≫ eStab.inv
  have hAlgIso : (⟨A.stabilizedObj, ξ⟩ : Algebra F) ≅ initAlg :=
    Algebra.isoMk eStab (by
      dsimp only [ξ]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  have hInitA : IsInitial (⟨A.stabilizedObj, ξ⟩ : Algebra F) :=
    hInit.ofIso hAlgIso.symm
  refine ⟨A, ξ, ?_, ?_, ?_, ?_, ⟨hInitA⟩, ?_⟩
  · rw [clampedTransordinalStructure_stabilizationRank]
    exact Θ.2
  · exact ⟨clampedTransordinalStructure_objIso F κ Θ bot_le ≪≫ adamekChainBotIso F κ⟩
  · intro α
    exact ⟨clampedTransordinalStructure_succIso F κ hstabΘ α⟩
  · have : IsIso initAlg.str := isIso_adamekAlgebra_str F κ Θ hstabΘ
    dsimp only [ξ]
    infer_instance
  · intro Y
    exact ⟨{ default := hInitA.to Y, uniq := fun m => hInitA.hom_ext m (hInitA.to Y) }⟩

/-- Regular-cardinal specialization of Theorem 4.1 (`main.tex:172`): for any regular cardinal
`c : Cardinal.{w}`, `c.ord` is a limit ordinal, so `F` preserving colimits of shape
`Set.Iio c.ord` yields an initial transordinal fixed point attained by rank `Θ ≤ c.ord`. -/
theorem thm_transordinalfp_of_isRegular {c : Cardinal.{w}} (hc : c.IsRegular)
    [HasOrdinalColimitsUpTo C c.ord] [PreservesColimitsOfShape (Set.Iio c.ord) F] :
    ∃ (A : TransordinalStructure.{w} C) (ξ : F.obj A.stabilizedObj ⟶ A.stabilizedObj),
      A.stabilizationRank ≤ c.ord ∧
      Nonempty (A.obj (⊥ : Ordinal.{w}) ≅ ⊥_ C) ∧
      (∀ α : Ordinal.{w}, Nonempty (A.obj (Order.succ α) ≅ F.obj (A.obj α))) ∧
      IsIso ξ ∧
      Nonempty (IsInitial (⟨A.stabilizedObj, ξ⟩ : Algebra F)) := by
  obtain ⟨A, ξ, hle, hbot, hsucc, hiso, hinit, _⟩ :=
    thm_transordinalfp F (Cardinal.isSuccLimit_ord hc.aleph0_le)
  exact ⟨A, ξ, hle, hbot, hsucc, hiso, hinit⟩

end MainTheorem

/-! ### Dual Statement in Theorem 4.1(2): Terminal `F`-Coalgebra -/

section DualCoalgebra

variable {C : Type u} [Category.{v} C] (F : C ⥤ C)

/-- A category `C` has limits of all ordinal-indexed cochains `(Set.Iio λ)ᵒᵖ` of limit length
`≤ κ`. -/
class HasOrdinalLimitsUpTo (C : Type u) [Category.{v} C] (κ : Ordinal.{w}) : Prop where
  /-- Every limit ordinal `λ ≤ κ` admits limits of shape `(Set.Iio λ)ᵒᵖ` in `C`. -/
  hasLimitsOfShape_Iio_op :
    ∀ ⦃α : Ordinal.{w}⦄, α ≤ κ → Order.IsSuccLimit α → HasLimitsOfShape (Set.Iio α)ᵒᵖ C

/-- Equivalence `(Endofunctor.Algebra F.op)ᵒᵖ ≌ Endofunctor.Coalgebra F`. -/
def algebraOpEquivCoalgebra : (Algebra F.op)ᵒᵖ ≌ Coalgebra F where
  functor :=
    { obj A := ⟨A.unop.a.unop, A.unop.str.unop⟩
      map f :=
        { f := f.unop.f.unop
          h := congrArg Quiver.Hom.unop f.unop.h } }
  inverse :=
    { obj V := Opposite.op ⟨Opposite.op V.V, V.str.op⟩
      map f := Opposite.op
        { f := f.f.op
          h := congrArg Quiver.Hom.op f.h } }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    apply Quiver.Hom.unop_inj
    apply Algebra.Hom.ext
    simp
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    apply Coalgebra.Hom.ext
    simp

/-- **Dual of Theorem 4.1(2)** (`main.tex:175`): if `C` has a terminal object and limits of
ordinal-indexed cochains of limit length `≤ κ` for a limit ordinal `κ`, and `F : C ⥤ C`
preserves limits of shape `(Set.Iio κ)ᵒᵖ`, then `F` admits a terminal coalgebra
`(Z, ζ : Z ⟶ F Z)` whose structure morphism `ζ` is an isomorphism (`Z ≅ F Z`). -/
theorem thm_transordinalfp_dual_coalgebra [HasTerminal C] {κ : Ordinal.{w}}
    [HasOrdinalLimitsUpTo C κ] (hκ : Order.IsSuccLimit κ)
    [PreservesLimitsOfShape (Set.Iio κ)ᵒᵖ F] :
    ∃ (Z : Coalgebra F), IsIso Z.str ∧ Nonempty (IsTerminal Z) := by
  have : HasInitial Cᵒᵖ := hasInitial_op_of_hasTerminal
  have : HasOrdinalColimitsUpTo Cᵒᵖ κ :=
    { hasColimitsOfShape_Iio := fun α hα hlim => by
        have := HasOrdinalLimitsUpTo.hasLimitsOfShape_Iio_op (C := C) hα hlim
        exact hasColimitsOfShape_op_of_hasLimitsOfShape }
  have : PreservesColimitsOfShape (Set.Iio κ) F.op :=
    preservesColimitsOfShape_op (Set.Iio κ) F
  obtain ⟨A, ξ, _, _, _, hiso, ⟨hInit⟩, _⟩ := thm_transordinalfp F.op hκ
  let Z : Coalgebra F := (algebraOpEquivCoalgebra F).functor.obj (Opposite.op ⟨A.stabilizedObj, ξ⟩)
  have hTerm : IsTerminal Z :=
    IsTerminal.ofUniqueHom
      (fun W =>
        { f := (hInit.to ⟨Opposite.op W.V, W.str.op⟩).f.unop
          h := congrArg Quiver.Hom.unop (hInit.to ⟨Opposite.op W.V, W.str.op⟩).h })
      (fun W g => by
        let gOp : (⟨A.stabilizedObj, ξ⟩ : Algebra F.op) ⟶ ⟨Opposite.op W.V, W.str.op⟩ :=
          { f := g.f.op
            h := congrArg Quiver.Hom.op g.h }
        have huniq : gOp = hInit.to ⟨Opposite.op W.V, W.str.op⟩ := hInit.hom_ext _ _
        apply Coalgebra.Hom.ext
        exact congrArg (fun m : (⟨A.stabilizedObj, ξ⟩ : Algebra F.op) ⟶ _ => m.f.unop) huniq)
  refine ⟨Z, ?_, ⟨hTerm⟩⟩
  have : IsIso ξ := hiso
  have hZ : Z.str = ξ.unop := rfl
  rw [hZ]
  exact ⟨⟨(inv ξ).unop,
    by
      change (inv ξ ≫ ξ).unop = 𝟙 Z.V
      rw [IsIso.inv_hom_id]
      rfl,
    by
      change (ξ ≫ inv ξ).unop = 𝟙 (F.obj Z.V)
      rw [IsIso.hom_inv_id]
      rfl⟩⟩

end DualCoalgebra

/-! ### Non-Vacuity Witness for Theorem 4.1 (Genuine Transfinite Rank `Θ = ω`) -/

section NonVacuity

/-- The small preorder category `Set.Iic Ordinal.omega0`, a complete lattice of cardinality `ℵ₀`. -/
abbrev OmegaChainCat : Type 1 := Set.Iic (Ordinal.omega0 : Ordinal.{0})

/-- The successor endofunctor on `OmegaChainCat`: sends `n ↦ n + 1` for `n < ω` and fixes `ω`. -/
noncomputable def omegaSuccFunctor : OmegaChainCat ⥤ OmegaChainCat where
  obj x := ⟨min (Order.succ x.1) Ordinal.omega0, Set.mem_Iic.2 (min_le_right _ _)⟩
  map {x y} f := homOfLE (min_le_min_right Ordinal.omega0 (Order.succ_le_succ (leOfHom f)))

/-- The underlying ordinal value of `omegaSuccFunctor.obj x` is `min (Order.succ x.1) ω`. -/
theorem omegaSuccFunctor_obj_val (x : OmegaChainCat) :
    (omegaSuccFunctor.obj x).1 = min (Order.succ x.1) (Ordinal.omega0 : Ordinal.{0}) := by
  rfl

/-- Joint non-vacuity of Theorem 4.1 on a genuine small category with transfinite stabilization
rank `Θ = ω`: `OmegaChainCat` has an initial object, all ordinal-indexed chain colimits, and
`omegaSuccFunctor` is `ω`-continuous (`PreservesColimitsOfShape (Set.Iio Ordinal.omega0)`),
yielding a transordinal fixed point at stage `ω` (with `X_n ≠ X_{n+1}` for all finite `n`). -/
theorem thm_transordinalfp_nonvacuous :
    ∃ (_ : HasInitial OmegaChainCat)
      (_ : HasOrdinalColimitsUpTo.{0} OmegaChainCat (Ordinal.omega0 : Ordinal.{0}))
      (_ : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0})) omegaSuccFunctor),
      Order.IsSuccLimit (Ordinal.omega0 : Ordinal.{0}) ∧
      ∀ n : ℕ, omegaSuccFunctor.obj
          ⟨(n : Ordinal.{0}), Set.mem_Iic.2 (Ordinal.natCast_lt_omega0 n).le⟩ ≠
        ⟨(n : Ordinal.{0}), Set.mem_Iic.2 (Ordinal.natCast_lt_omega0 n).le⟩ := by
  have hInit : HasInitial OmegaChainCat :=
    (Preorder.isInitialBot (C := OmegaChainCat)).hasInitial
  have hColimAll : ∀ J : Type 1, [SmallCategory J] → HasColimitsOfShape J OmegaChainCat := by
    intro J _
    refine ⟨fun D => ⟨⟨⟨
      { pt := ⟨⨆ j : J, (D.obj j).1, Set.mem_Iic.2 (ciSup_le' fun j => (D.obj j).2)⟩
        ι :=
          { app j := homOfLE (le_ciSup
              ⟨Ordinal.omega0, by rintro _ ⟨k, rfl⟩; exact (D.obj k).2⟩ j)
            naturality _ _ _ := by subsingleton } },
      { desc s := homOfLE (show (⨆ j : J, (D.obj j).1) ≤ s.pt.1 from
          ciSup_le' fun j => leOfHom (s.ι.app j))
        fac _ _ := by subsingleton
        uniq _ _ _ := by subsingleton }⟩⟩⟩⟩
  have hOrd : HasOrdinalColimitsUpTo.{0} OmegaChainCat (Ordinal.omega0 : Ordinal.{0}) :=
    { hasColimitsOfShape_Iio := fun α _ _ => hColimAll (Set.Iio α) }
  have hPres : PreservesColimitsOfShape (Set.Iio (Ordinal.omega0 : Ordinal.{0}))
      omegaSuccFunctor := by
    refine ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
    refine
      { desc := fun s => homOfLE ?_
        fac := fun _ _ => by subsingleton
        uniq := fun _ _ _ => by subsingleton }
    have hc_le : ∀ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), (D.obj j).1 ≤ c.pt.1 :=
      fun j => leOfHom (c.ι.app j)
    have hsup_le : c.pt.1 ≤ ⨆ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), (D.obj j).1 := by
      let supPt : OmegaChainCat :=
        ⟨⨆ j, (D.obj j).1, Set.mem_Iic.2 (ciSup_le' fun j => (D.obj j).2)⟩
      let sc : Cocone D :=
        { pt := supPt
          ι :=
            { app j := homOfLE (le_ciSup
                ⟨Ordinal.omega0, by rintro _ ⟨k, rfl⟩; exact (D.obj k).2⟩ j)
              naturality _ _ _ := by subsingleton } }
      exact leOfHom (hc.desc sc)
    have hs_le : ∀ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}),
        min (Order.succ (D.obj j).1) Ordinal.omega0 ≤ s.pt.1 := fun j =>
      leOfHom (s.ι.app j)
    change min (Order.succ c.pt.1) Ordinal.omega0 ≤ s.pt.1
    by_cases hω : c.pt.1 = Ordinal.omega0
    · rw [hω, min_eq_right (Order.le_succ Ordinal.omega0)]
      have hsup_eq : Ordinal.omega0 ≤
          ⨆ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), (D.obj j).1 :=
        le_trans (le_of_eq hω.symm) hsup_le
      refine hsup_eq.trans (ciSup_le' fun j => ?_)
      have hle1 : (D.obj j).1 ≤ min (Order.succ (D.obj j).1) Ordinal.omega0 :=
        le_min (Order.le_succ _) (D.obj j).2
      exact hle1.trans (hs_le j)
    · have hlt : c.pt.1 < Ordinal.omega0 := lt_of_le_of_ne c.pt.2 hω
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
      have hex : ∃ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), c.pt.1 ≤ (D.obj j).1 := by
        by_contra hall
        push Not at hall
        have hlt_all : ∀ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), (D.obj j).1 < c.pt.1 := hall
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [hn] at hlt_all
          exact (not_lt_of_ge (bot_le : (0 : Ordinal.{0}) ≤ (D.obj ⟨0, Ordinal.omega0_pos⟩).1))
            (hlt_all ⟨0, Ordinal.omega0_pos⟩)
        · have hle_pred : ∀ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}),
              (D.obj j).1 ≤ ((n - 1 : ℕ) : Ordinal.{0}) := by
            intro j
            have hj := hlt_all j
            rw [hn] at hj
            obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (hj.trans (Ordinal.natCast_lt_omega0 n))
            rw [hm] at hj ⊢
            have hmn : m < n := Nat.cast_lt.1 hj
            exact Nat.cast_le.2 (Nat.le_sub_one_of_lt hmn)
          have hsup_pred : (⨆ j : Set.Iio (Ordinal.omega0 : Ordinal.{0}), (D.obj j).1) ≤
              ((n - 1 : ℕ) : Ordinal.{0}) := ciSup_le' hle_pred
          have hle_c : c.pt.1 ≤ ((n - 1 : ℕ) : Ordinal.{0}) := hsup_le.trans hsup_pred
          rw [hn] at hle_c
          have : n ≤ n - 1 := Nat.cast_le.1 hle_c
          omega
      obtain ⟨j, hj⟩ := hex
      have hEq : (D.obj j).1 = c.pt.1 := le_antisymm (hc_le j) hj
      rw [← hEq]
      exact hs_le j
  refine ⟨hInit, hOrd, hPres, Ordinal.isSuccLimit_omega0, fun n hEq => ?_⟩
  have hval := congrArg Subtype.val hEq
  dsimp only [omegaSuccFunctor] at hval
  have hsucc_lt : Order.succ (n : Ordinal.{0}) < Ordinal.omega0 := by
    rw [Order.succ_eq_add_one]
    exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1)
  rw [min_eq_left hsucc_lt.le] at hval
  exact (Order.lt_succ (n : Ordinal.{0})).ne' hval

end NonVacuity

end Papers.arxiv_2507_16620
