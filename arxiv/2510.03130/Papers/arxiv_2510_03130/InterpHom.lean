module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03130.SelfInterp
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The Canonical Interpretation Homomorphism (`main.tex:559-567`)

This module constructs the canonical strict model homomorphism
`interpStrictHom M : StrictModelHom (syntaxModel chip) M` from the syntactic model
`syntaxModel chip` to any chip model `M : ChipModel.{u, w₁, w₂} chip`, realizing the existence half
of Theorem 13 (`main.tex:559-567`).

## Main definitions

- `interpSingle`: semantic interpretation of a single-variable judgement `0 :^0 A ⊢ t : B` as a
  morphism `interpTy M A ⟶ interpTy M B`.
- `interpFunctor`: the underlying functor `(syntaxModel chip).Obj ⥤ M.Obj`.
- `interpStrictHom`: the canonical strict homomorphism `StrictModelHom (syntaxModel chip) M`.

## Main results

- `interpSingle_var`, `interpSingle_subst`: functoriality of `interpSingle`.
- `interp_unpackTuple`: semantic evaluation of the tuple-unpacking combinator `unpackTuple`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

attribute [local instance] syntaxCat syntaxMon syntaxSym syntaxActMon syntaxActBraided

/-! ### Single-variable interpretation and functoriality -/

/-- Semantic interpretation of a single-variable typing judgement `0 :^0 A ⊢ t : B` in a model `M`
as a morphism `interpTy M A ⟶ interpTy M B`. -/
@[expose] noncomputable def interpSingle (M : ChipModel.{u, w₁, w₂} chip) {A B : Ty chip}
    {t : Term chip} (ht : HasType chip [(0, 0, A)] t B) : interpTy M A ⟶ interpTy M B :=
  M.actUnit.hom.app (interpTy M A) ≫
    (ρ_ ((M.act 0).obj (interpTy M A))).inv ≫
    interp M ht

lemma interpSingle_eq (M : ChipModel.{u, w₁, w₂} chip) {A B : Ty chip}
    {t : Term chip} (ht : HasType chip [(0, 0, A)] t B) :
    interpSingle M ht =
      M.actUnit.hom.app (interpTy M A) ≫
        (ρ_ ((M.act 0).obj (interpTy M A))).inv ≫
        interp M ht := rfl

lemma interpSingle_eq_of_defEq (M : ChipModel.{u, w₁, w₂} chip) {A B : Ty chip}
    {s t : Term chip} (h : DefEq chip [(0, 0, A)] s t B)
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, A)] t B) :
    interpSingle M hs = interpSingle M ht := by
  simp only [interpSingle, interp_eq_of_defEq M h hs ht]

lemma interpSingle_var (M : ChipModel.{u, w₁, w₂} chip) (A : Ty chip) :
    interpSingle M (HasType.var 0 A) = 𝟙 (interpTy M A) := by
  simp only [interpSingle, interp_var, ← Category.assoc]
  rw [Category.assoc (M.actUnit.hom.app _), Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_app]
  rfl

private lemma interp_cast_full (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Γ' : Ctx chip} {t t' : Term chip} {A A' : Ty chip}
    (hΓ : Γ = Γ') (ht : t = t') (hA : A = A')
    (h : HasType chip Γ t A) (h' : HasType chip Γ' t' A') :
    interp M h' =
      eqToHom (congrArg (interpCtx M) hΓ.symm) ≫ interp M h ≫
        eqToHom (congrArg (interpTy M) hA) := by
  subst hΓ; subst ht; subst hA; simp

lemma interpTy_tensorObjFn (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} (As : Fin n → Ty chip),
      interpTy M (tensorObjFn As) = tensorObjFn (fun i ↦ interpTy M (As i))
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, As => by
    change interpTy M (As 0) ⊗ interpTy M (tensorObjFn fun i ↦ As i.succ) =
      interpTy M (As 0) ⊗ tensorObjFn fun i ↦ interpTy M (As i.succ)
    rw [interpTy_tensorObjFn M (fun i ↦ As i.succ)]

private lemma interpCtxAppendIso_singleton_hom (M : ChipModel.{u, w₁, w₂} chip)
    (x : Var) (d : ℤ) (A : Ty chip) (Δ : Ctx chip) :
    (interpCtxAppendIso M [(x, d, A)] Δ).hom =
      (ρ_ ((M.act d).obj (interpTy M A))).inv ▷ interpCtx M Δ := by
  apply (cancel_mono (interpCtxAppendIso M [(x, d, A)] Δ).inv).mp
  rw [Iso.hom_inv_id, interpCtxAppendIso_singleton_inv, ← MonoidalCategory.comp_whiskerRight,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  rfl

private lemma interpCtxAppendIso_nil_right_hom (M : ChipModel.{u, w₁, w₂} chip) (Γ : Ctx chip) :
    (interpCtxAppendIso M Γ []).hom =
      eqToHom (congrArg (interpCtx M) (List.append_nil Γ)) ≫ (ρ_ (interpCtx M Γ)).inv := by
  apply (cancel_mono (ρ_ (interpCtx M Γ)).hom).mp
  rw [interpCtxAppendIso_nil_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma interpCtxAppendIso_nil_right_inv (M : ChipModel.{u, w₁, w₂} chip) (Γ : Ctx chip) :
    (interpCtxAppendIso M Γ []).inv =
      (ρ_ (interpCtx M Γ)).hom ≫ eqToHom (congrArg (interpCtx M) (List.append_nil Γ).symm) := by
  apply (cancel_epi (interpCtxAppendIso M Γ []).hom).mp
  rw [Iso.hom_inv_id, interpCtxAppendIso_nil_right_hom, Category.assoc,
    ← Category.assoc (ρ_ _).inv, Iso.inv_hom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma rightUnitor_inv_nat_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {X Y : C} (f : X ⟶ Y) :
    (ρ_ X).inv ≫ (f ▷ 𝟙_ C) = f ≫ (ρ_ Y).inv :=
  (MonoidalCategory.rightUnitor_inv_naturality f).symm

private lemma swapHeadIso_nat_whisker {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] {X Y Z W : C} (f : X ⟶ Y) :
    (swapHeadIso Z X W).hom ≫ (f ▷ (Z ⊗ W)) ≫ (swapHeadIso Y Z W).hom = Z ◁ (f ▷ W) := by
  have hnat := swapHeadIso_natural (𝟙 Z) f (𝟙 W)
  simp only [id_tensorHom, tensorHom_id, MonoidalCategory.id_whiskerRight] at hnat
  rw [← Category.assoc, ← hnat, Category.assoc, swapHeadIso_self, Category.comp_id]

private lemma swapHeadIso_nat_whisker_assoc {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] {X Y Z W U : C} (f : X ⟶ Y) (g : Z ⊗ (Y ⊗ W) ⟶ U) :
    (swapHeadIso Z X W).hom ≫ (f ▷ (Z ⊗ W)) ≫ (swapHeadIso Y Z W).hom ≫ g =
      (Z ◁ (f ▷ W)) ≫ g := by
  simpa only [Category.assoc] using congrArg (· ≫ g) (swapHeadIso_nat_whisker f)

private lemma interp_rename_single (M : ChipModel.{u, w₁, w₂} chip) {x y : Var} {A B : Ty chip}
    {t : Term chip} (ht : HasType chip [(x, 0, A)] t B)
    (ht' : HasType chip [(y, 0, A)] (Term.subst t x (.fvar y)) B) :
    interp M ht' = interp M ht := by
  let σ : Equiv.Perm Var := Equiv.swap x y
  have hσ_ctx : renameCtx σ [(x, 0, A)] = [(y, 0, A)] := by simp [renameCtx_cons, σ]
  have hσ_t : Term.rename σ t = Term.subst t x (.fvar y) := by
    have haux : ∀ (u : Term chip), (∀ w ∈ Term.fvSet u, w = x) →
        Term.rename σ u = Term.subst u x (.fvar y) := by
      intro u
      induction u with
      | bvar _ | unit => intro _; rfl
      | fvar w =>
        intro hw; have hwx := hw w (by simp); subst hwx
        simp [σ]
      | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
        intro hw; simp [Finset.mem_union] at hw
        simp [ih₁ fun w h ↦ hw w (Or.inl h),
          ih₂ fun w h ↦ hw w (Or.inr h)]
      | gate g _ ih =>
        intro hw; simp only [Term.rename_gate, Term.subst_gate]
        refine congrArg (Term.gate g) (funext fun i ↦ ih i fun w h ↦ ?_)
        exact hw w
          (by
            simp only [Term.fvSet_gate, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, h⟩)
      | box _ _ ih => intro hw; simp [ih hw]
    exact haux t fun w hw ↦ by
      rw [ht.fvSet_eq_ctxVarSet] at hw; simpa using hw
  have h' : HasType chip (renameCtx σ [(x, 0, A)]) (Term.rename σ t) B := by
    rw [hσ_ctx, hσ_t]; exact ht'
  have h0 := interp_rename M σ ht h'
  have hcast := interp_cast M hσ_ctx hσ_t h' ht'
  rw [hcast, h0, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

lemma interpSingle_subst (M : ChipModel.{u, w₁, w₂} chip) {A B C : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A)] s B) (ht : HasType chip [(0, 0, B)] t C) :
    interpSingle M (hs.subst_single ht) = interpSingle M hs ≫ interpSingle M ht := by
  have hsh : shiftCtx 0 [(0, 0, A)] = [(0, 0, A)] := shiftCtx_zero [(0, 0, A)]
  have hsh_app : shiftCtx 0 [(0, 0, A)] ++ [] = [(0, 0, A)] := by rw [hsh, List.append_nil]
  have hsub := interp_subst M (Γ := [(0, 0, A)]) (Δ := []) (d := 0) hs ht
    (by rw [hsh_app]; exact (hs.subst_single ht).ctxValid)
    (by rw [hsh_app]; exact hs.subst_single ht)
  have hcast := interp_cast M hsh_app rfl (by rw [hsh_app]; exact hs.subst_single ht)
    (hs.subst_single ht)
  simp only [interpSingle]
  rw [hcast, hsub, interpCtxAppendIso_nil_right_hom, ← ctxShiftIso_zero M [(0, 0, A)]]
  have hnat : M.actUnit.hom.app (interpCtx M [(0, 0, A)]) ≫ (M.act 0).map (interp M hs) =
      interp M hs ≫ M.actUnit.hom.app (interpTy M B) :=
    (M.actUnit.hom.naturality (interp M hs)).symm
  have hmain : eqToHom (congrArg (interpCtx M) hsh_app.symm) ≫
      eqToHom (congrArg (interpCtx M) (List.append_nil (shiftCtx 0 [(0, 0, A)]))) ≫
      (ρ_ (interpCtx M (shiftCtx 0 [(0, 0, A)]))).inv ≫
      (((eqToHom (congrArg (interpCtx M) (shiftCtx_zero [(0, 0, A)])) ≫
          M.actUnit.hom.app (interpCtx M [(0, 0, A)])) ≫
        (M.act 0).map (interp M hs)) ▷ 𝟙_ M.Obj) =
      interp M hs ≫ M.actUnit.hom.app (interpTy M B) ≫
        (ρ_ ((M.act 0).obj (interpTy M B))).inv := by
    have hgen : ∀ (Γ₁ Γ₂ : Ctx chip) (h : Γ₁ = Γ₂)
        (f : interpCtx M Γ₂ ⟶ (M.act 0).obj (interpTy M B)),
        eqToHom (congrArg (interpCtx M) h.symm) ≫
          (ρ_ (interpCtx M Γ₁)).inv ≫
          ((eqToHom (congrArg (interpCtx M) h) ≫ f) ▷ 𝟙_ M.Obj) =
        f ≫ (ρ_ ((M.act 0).obj (interpTy M B))).inv := by
      rintro _ _ rfl f
      simp only [eqToHom_refl, Category.id_comp, rightUnitor_inv_nat_whiskerRight]
    rw [← Category.assoc (eqToHom _), eqToHom_trans]
    simpa only [Category.assoc, hnat] using
      hgen (shiftCtx 0 [(0, 0, A)]) [(0, 0, A)] (shiftCtx_zero [(0, 0, A)])
        (M.actUnit.hom.app (interpCtx M [(0, 0, A)]) ≫ (M.act 0).map (interp M hs))
  change M.actUnit.hom.app (interpTy M A) ≫ (ρ_ ((M.act 0).obj (interpTy M A))).inv ≫
      eqToHom (congrArg (interpCtx M) hsh_app.symm) ≫
      (eqToHom (congrArg (interpCtx M) (List.append_nil (shiftCtx 0 [(0, 0, A)]))) ≫
        (ρ_ (interpCtx M (shiftCtx 0 [(0, 0, A)]))).inv) ≫
      (((eqToHom (congrArg (interpCtx M) (shiftCtx_zero [(0, 0, A)])) ≫
          M.actUnit.hom.app (interpCtx M [(0, 0, A)])) ≫
        (M.act 0).map (interp M hs)) ▷ 𝟙_ M.Obj) ≫ interp M ht = _
  have hmain' : (eqToHom (congrArg (interpCtx M) hsh_app.symm) ≫
      eqToHom (congrArg (interpCtx M) (List.append_nil (shiftCtx 0 [(0, 0, A)]))) ≫
      (ρ_ (interpCtx M (shiftCtx 0 [(0, 0, A)]))).inv ≫
      (((eqToHom (congrArg (interpCtx M) (shiftCtx_zero [(0, 0, A)])) ≫
          M.actUnit.hom.app (interpCtx M [(0, 0, A)])) ≫
        (M.act 0).map (interp M hs)) ▷ 𝟙_ M.Obj)) ≫ interp M ht =
      (interp M hs ≫ M.actUnit.hom.app (interpTy M B) ≫
        (ρ_ ((M.act 0).obj (interpTy M B))).inv) ≫ interp M ht :=
    congrArg (· ≫ interp M ht) hmain
  simpa only [Category.assoc] using
    congrArg (M.actUnit.hom.app (interpTy M A) ≫ (ρ_ ((M.act 0).obj (interpTy M A))).inv ≫ ·) hmain'

/-- The underlying interpretation functor `(syntaxModel chip).Obj ⥤ M.Obj` (`main.tex:560`). -/
@[expose] noncomputable def interpFunctor (M : ChipModel.{u, w₁, w₂} chip) :
    (syntaxModel chip).Obj ⥤ M.Obj where
  obj A := interpTy M A
  map f := Quotient.liftOn f (fun a ↦ interpSingle M a.2)
    (fun _ _ h ↦ interpSingle_eq_of_defEq M h _ _)
  map_id A := interpSingle_var M A
  map_comp f g := Quotient.inductionOn₂ f g fun a b ↦ interpSingle_subst M a.2 b.2

lemma interpFunctor_map_mk (M : ChipModel.{u, w₁, w₂} chip) {A B : Ty chip} {t : Term chip}
    (ht : HasType chip [(0, 0, A)] t B) :
    (interpFunctor M).map (SyntaxHom.mk t ht) = interpSingle M ht := rfl

/-! ### Evaluation helpers for `letUnit`, `letPair`, `letBox`, and `unpackTuple` -/

private lemma rightUnitor_inv_tensor_assoc {C : Type*} [Category C] [MonoidalCategory C]
    (X Y : C) :
    (ρ_ (X ⊗ Y)).inv ≫ (α_ X Y (𝟙_ C)).hom = X ◁ (ρ_ Y).inv := by
  rw [MonoidalCategory.rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma actMul_inv_zero_right_eq (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (X : M.Obj) :
    eqToHom (congrArg (fun k ↦ (M.act k).obj X) (add_zero d).symm) ≫ (M.actMul d 0).inv.app X =
      (M.act d).map (M.actUnit.hom.app X) := by
  rw [← M.actMulEq_inv_app (add_zero d) X, M.actMulEq_inv_zero_right]

private lemma ctxShiftIso_singleton_hom_eq (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (x : Var)
    (A : Ty chip) :
    (ρ_ ((M.act d).obj (interpTy M A))).inv ≫
      eqToHom (by simp [shiftCtx] :
        interpCtx M [(x, d, A)] = interpCtx M (shiftCtx d [(x, 0, A)])) ≫
      (ctxShiftIso M d [(x, 0, A)]).hom =
      (M.act d).map (M.actUnit.hom.app (interpTy M A) ≫
        (ρ_ ((M.act 0).obj (interpTy M A))).inv) := by
  have hru := Functor.LaxMonoidal.right_unitality (M.act d) ((M.act 0).obj (interpTy M A))
  have hru' : (ρ_ ((M.act d).obj ((M.act 0).obj (interpTy M A)))).inv ≫
      ((M.act d).obj ((M.act 0).obj (interpTy M A)) ◁ Functor.LaxMonoidal.ε (M.act d)) ≫
      Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) =
      (M.act d).map (ρ_ ((M.act 0).obj (interpTy M A))).inv := by
    apply (cancel_mono ((M.act d).map (ρ_ ((M.act 0).obj (interpTy M A))).hom)).mp
    rw [← (M.act d).map_comp, Iso.inv_hom_id, (M.act d).map_id, Category.assoc, Category.assoc,
      ← hru, Iso.inv_hom_id]
  have heq : eqToHom (by simp :
        interpCtx M [(x, d, A)] = interpCtx M (shiftCtx d [(x, 0, A)])) =
      eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_zero d).symm) ▷ 𝟙_ M.Obj := by
    have h := eqToHom_interpCtx_cons₂ M (e₁ := (x, d, A)) (e₂ := (x, d + 0, A))
      (Γ₁ := []) (Γ₂ := []) (by simp) rfl
      (by simp : interpCtx M [(x, d, A)] = interpCtx M (shiftCtx d [(x, 0, A)]))
    simpa [eqToHom_refl, tensorHom_id] using h
  rw [ctxShiftIso_cons_hom, ctxShiftIso_nil_hom, heq]
  change (ρ_ ((M.act d).obj (interpTy M A))).inv ≫
      (eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_zero d).symm) ▷ 𝟙_ M.Obj) ≫
      ((M.actMul d 0).inv.app (interpTy M A) ⊗ₘ Functor.LaxMonoidal.ε (M.act d)) ≫
      Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) = _
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight, Category.assoc,
    ← Category.assoc (ρ_ _).inv, MonoidalCategory.tensorHom_def, ← Category.assoc (ρ_ _).inv,
    rightUnitor_inv_nat_whiskerRight, Category.assoc, Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [hru', ← Category.assoc (eqToHom _), actMul_inv_zero_right_eq, ← (M.act d).map_comp]

private lemma ctxShiftIso_singleton_var (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (x : Var)
    (A : Ty chip) :
    (ρ_ ((M.act d).obj (interpTy M A))).inv ≫
      eqToHom (by simp [shiftCtx] :
        interpCtx M [(x, d, A)] = interpCtx M (shiftCtx d [(x, 0, A)])) ≫
      (ctxShiftIso M d [(x, 0, A)]).hom ≫
      (M.act d).map (interp M (HasType.var x A)) =
    𝟙 ((M.act d).obj (interpTy M A)) := by
  rw [← Category.assoc (eqToHom _), ← Category.assoc (ρ_ _).inv, ctxShiftIso_singleton_hom_eq,
    ← (M.act d).map_comp, Category.assoc, interp_var, ← Category.assoc (ρ_ _).inv, Iso.inv_hom_id,
    Category.id_comp]
  have hid : M.actUnit.hom.app (interpTy M A) ≫ M.actUnit.inv.app (interpTy M A) =
      𝟙 (interpTy M A) := M.actUnit.hom_inv_id_app (interpTy M A)
  rw [hid]
  exact (M.act d).map_id (interpTy M A)

private lemma eqToHom_append_interpCtxAppendIso (M : ChipModel.{u, w₁, w₂} chip)
    {Γ₁ Γ₂ Δ : Ctx chip} (heq : Γ₁ = Γ₂) :
    eqToHom (congrArg (fun L ↦ interpCtx M (L ++ Δ)) heq) ≫
      (interpCtxAppendIso M Γ₂ Δ).hom =
    (interpCtxAppendIso M Γ₁ Δ).hom ≫
      (eqToHom (congrArg (interpCtx M) heq) ▷ interpCtx M Δ) := by
  subst heq; simp

private lemma interp_letUnit_single (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (x : Var)
    {Δ : Ctx chip} {t : Term chip} {A : Ty chip}
    (ht : HasType chip Δ t A)
    (h : HasType chip ((x, d, .unit) :: Δ) (.letUnit (.fvar x) t) A) :
    interp M h =
      (Functor.OplaxMonoidal.η (M.act d) ▷ interpCtx M Δ) ≫
        (λ_ (interpCtx M Δ)).hom ≫ interp M ht := by
  have hsh : shiftCtx d [(x, 0, (.unit : Ty chip))] = [(x, d, .unit)] := by simp
  have hsh_app : shiftCtx d [(x, 0, (.unit : Ty chip))] ++ Δ = (x, d, .unit) :: Δ := by
    rw [hsh, List.singleton_append]
  have hlu := interp_letUnit M (Γ := [(x, 0, .unit)]) (Δ := Δ) d
    (HasType.var x .unit) ht (by rw [hsh_app]; exact h.ctxValid) (by rw [hsh_app]; exact h)
  have hcast := interp_cast M hsh_app rfl (by rw [hsh_app]; exact h) h
  rw [hcast, hlu]
  have hshift_app := eqToHom_append_interpCtxAppendIso M (Δ := Δ) hsh.symm
  rw [← Category.assoc (eqToHom _), hshift_app, interpCtxAppendIso_singleton_hom]
  rw [Category.assoc, ← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight,
    ← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight]
  have hvar := ctxShiftIso_singleton_var M d x .unit
  have hstep : ((ρ_ ((M.act d).obj (interpTy M .unit))).inv ≫
        eqToHom (congrArg (interpCtx M) hsh.symm)) ≫
      ((ctxShiftIso M d [(x, 0, .unit)]).hom ≫ (M.act d).map (interp M (HasType.var x .unit)) ≫
        Functor.OplaxMonoidal.η (M.act d)) =
      Functor.OplaxMonoidal.η (M.act d) := by
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (· ≫ Functor.OplaxMonoidal.η (M.act d)) hvar
  rw [hstep]

private lemma interp_letPair_single (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (v x y : Var)
    (hxy : x ≠ y) {A B C : Ty chip} {Δ : Ctx chip} {body : Term chip}
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (hbody : HasType chip ((x, d, A) :: (y, d, B) :: Δ) body C)
    (h : HasType chip ((v, d, .tensor A B) :: Δ) (Term.mkLetPair x y (.fvar v) body) C) :
    interp M h =
      (Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ▷ interpCtx M Δ) ≫
        (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom ≫
        interp M hbody := by
  have hsh : shiftCtx d [(v, 0, .tensor A B)] = [(v, d, .tensor A B)] := by simp
  have hsh_app : shiftCtx d [(v, 0, .tensor A B)] ++ Δ = (v, d, .tensor A B) :: Δ := by
    rw [hsh, List.singleton_append]
  have hx_not : x ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x body)) := fun hm ↦
    Term.notMem_fvSet_closeRec 0 x body (Term.fvSet_closeRec_subset 1 y _ hm)
  have hy_not : y ∉ Term.fvSet (Term.closeRec 1 y (Term.closeRec 0 x body)) :=
    Term.notMem_fvSet_closeRec 1 y _
  have hopen : Term.open2 (Term.closeRec 1 y (Term.closeRec 0 x body)) (.fvar x) (.fvar y) = body :=
    Term.open2_close2_self hbody.lc
  have h' : HasType chip (shiftCtx d [(v, 0, .tensor A B)] ++ Δ)
      (.letPair (.fvar v) (Term.closeRec 1 y (Term.closeRec 0 x body))) C := by
    rw [hsh_app]; exact h
  have hlp := interp_letPair M (Γ := [(v, 0, .tensor A B)]) (Δ := Δ) d x y hxy hx_not hy_not
    hxΔ hyΔ (HasType.var v (.tensor A B)) (by rw [hopen]; exact hbody)
    (by rw [hsh_app]; exact h.ctxValid) h'
  have hcast : interp M h = eqToHom (congrArg (interpCtx M) hsh_app.symm) ≫ interp M h' :=
    interp_cast M hsh_app rfl h' h
  rw [hcast, hlp]
  have hshift_app := eqToHom_append_interpCtxAppendIso M (Δ := Δ) hsh.symm
  rw [← Category.assoc (eqToHom _), hshift_app, interpCtxAppendIso_singleton_hom]
  rw [Category.assoc, ← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight,
    ← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight]
  have hvar := ctxShiftIso_singleton_var M d v (.tensor A B)
  have hstep : ((ρ_ ((M.act d).obj (interpTy M (.tensor A B)))).inv ≫
        eqToHom (congrArg (interpCtx M) hsh.symm)) ≫
      ((ctxShiftIso M d [(v, 0, .tensor A B)]).hom ≫
        (M.act d).map (interp M (HasType.var v (.tensor A B))) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) =
      Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) := by
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (· ≫ Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B)) hvar
  rw [hstep]
  have hcast_body : interp M (show HasType chip ((x, d, A) :: (y, d, B) :: Δ)
        (Term.open2 (Term.closeRec 1 y (Term.closeRec 0 x body)) (.fvar x) (.fvar y)) C from
          by rw [hopen]; exact hbody) = interp M hbody := by
    have h0 := interp_cast M rfl hopen
      (show HasType chip ((x, d, A) :: (y, d, B) :: Δ)
        (Term.open2 (Term.closeRec 1 y (Term.closeRec 0 x body)) (.fvar x) (.fvar y)) C from
          by rw [hopen]; exact hbody) hbody
    simpa using h0.symm
  rw [hcast_body]

private lemma interp_letBox_same_head (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) (v x : Var)
    {A B : Ty chip} {Δ : Ctx chip} {body : Term chip}
    (hxΔ : x ∉ ctxVars Δ)
    (hbody : HasType chip ((x, d, A) :: Δ) body B)
    (h : HasType chip ((v, 0, .box d A) :: Δ) (Term.mkLetBox d x (.fvar v) body) B) :
    interp M h =
      (M.actUnit.inv.app ((M.act d).obj (interpTy M A)) ▷ interpCtx M Δ) ≫ interp M hbody := by
  have hsh : shiftCtx (d - d) [(v, 0, .box d A)] = [(v, 0, .box d A)] := by
    simp [sub_self]
  have hsh_app : shiftCtx (d - d) [(v, 0, .box d A)] ++ Δ = (v, 0, .box d A) :: Δ := by
    rw [hsh, List.singleton_append]
  have hx_not : x ∉ Term.fvSet (Term.closeRec 0 x body) := Term.notMem_fvSet_closeRec 0 x body
  have hopen : Term.open1 (Term.closeRec 0 x body) (.fvar x) = body :=
    Term.openRec_closeRec_self hbody.lc
  have h' : HasType chip (shiftCtx (d - d) [(v, 0, .box d A)] ++ Δ)
      (.letBox d (.fvar v) (Term.closeRec 0 x body)) B := by
    rw [hsh_app]; exact h
  have hlb := interp_letBox M (Γ := [(v, 0, .box d A)]) (Δ := Δ) d d x hx_not hxΔ
    (HasType.var v (.box d A)) (by rw [hopen]; exact hbody)
    (by rw [hsh_app]; exact h.ctxValid) h'
  have hcast : interp M h = eqToHom (congrArg (interpCtx M) hsh_app.symm) ≫ interp M h' :=
    interp_cast M hsh_app rfl h' h
  rw [hcast, hlb]
  have hgen : ∀ (k : ℤ) (hk : k = 0) (he : k + d = d),
      eqToHom (by rw [hk, shiftCtx_zero, List.singleton_append] :
        interpCtx M ((v, 0, .box d A) :: Δ) = interpCtx M (shiftCtx k [(v, 0, .box d A)] ++ Δ)) ≫
        (interpCtxAppendIso M (shiftCtx k [(v, 0, .box d A)]) Δ).hom ≫
        (((ctxShiftIso M k [(v, 0, .box d A)]).hom ≫
          (M.act k).map (interp M (HasType.var v (.box d A))) ≫
          (M.actMulEq he).hom.app (interpTy M A)) ▷ interpCtx M Δ) =
        M.actUnit.inv.app ((M.act d).obj (interpTy M A)) ▷ interpCtx M Δ := by
    rintro _ rfl _
    have hshift_app := eqToHom_append_interpCtxAppendIso M (Δ := Δ)
      (shiftCtx_zero [(v, 0, .box d A)]).symm
    rw [← Category.assoc (eqToHom _), hshift_app, interpCtxAppendIso_singleton_hom,
      Category.assoc, ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
    congr 1
    have hvar := ctxShiftIso_singleton_var M 0 v (.box d A)
    have hstep : ((ρ_ ((M.act 0).obj (interpTy M (.box d A)))).inv ≫
          eqToHom (by simp :
            interpCtx M [(v, 0, .box d A)] = interpCtx M (shiftCtx 0 [(v, 0, .box d A)]))) ≫
        ((ctxShiftIso M 0 [(v, 0, .box d A)]).hom ≫
          (M.act 0).map (interp M (HasType.var v (.box d A))) ≫
          (M.actMulEq (zero_add d)).hom.app (interpTy M A)) =
        M.actUnit.inv.app ((M.act d).obj (interpTy M A)) := by
      simpa only [Category.assoc, Category.id_comp, M.actMulEq_zero_left] using
        congrArg (· ≫ (M.actMulEq (zero_add d)).hom.app (interpTy M A)) hvar
    simpa only [Category.assoc] using hstep
  have hstep' := hgen (d - d) (sub_self d) (sub_add_cancel d d)
  have hcast_body : interp M (show HasType chip ((x, d, A) :: Δ)
        (Term.open1 (Term.closeRec 0 x body) (.fvar x)) B from by rw [hopen]; exact hbody) =
      interp M hbody := by
    have h0 := interp_cast M rfl hopen
      (show HasType chip ((x, d, A) :: Δ) (Term.open1 (Term.closeRec 0 x body) (.fvar x)) B from
        by rw [hopen]; exact hbody) hbody
    simpa using h0.symm
  rw [hcast_body]
  simpa only [Category.assoc] using congrArg (· ≫ interp M hbody) hstep'

private lemma interpSingle_mkLetPair0 (M : ChipModel.{u, w₁, w₂} chip) {x y : Var} (hxy : x ≠ y)
    {A B C : Ty chip} {body : Term chip}
    (hbody : HasType chip [(x, 0, A), (y, 0, B)] body C) :
    interpSingle M (hasType_mkLetPair0 hxy (HasType.var 0 (.tensor A B)) hbody
        (by simp [CtxValid])) =
      (M.actUnit.hom.app (interpTy M A) ⊗ₘ
        (M.actUnit.hom.app (interpTy M B) ≫ (ρ_ ((M.act 0).obj (interpTy M B))).inv)) ≫
      interp M hbody := by
  simp only [interpSingle]
  rw [interp_letPair_single M 0 0 x y hxy (by simp) (by simp) hbody]
  have hδ : M.actUnit.hom.app (interpTy M A ⊗ interpTy M B) ≫
      Functor.OplaxMonoidal.δ (M.act 0) (interpTy M A) (interpTy M B) =
      M.actUnit.hom.app (interpTy M A) ⊗ₘ M.actUnit.hom.app (interpTy M B) := by
    rw [M.actUnit_hom_tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight,
    ← Category.assoc (M.actUnit.hom.app _), ← Category.assoc (M.actUnit.hom.app _), hδ]
  have htri : (M.actUnit.hom.app (interpTy M A) ⊗ₘ M.actUnit.hom.app (interpTy M B)) ≫
      (ρ_ ((M.act 0).obj (interpTy M A) ⊗ (M.act 0).obj (interpTy M B))).inv ≫
      (α_ ((M.act 0).obj (interpTy M A)) ((M.act 0).obj (interpTy M B)) (𝟙_ M.Obj)).hom =
      M.actUnit.hom.app (interpTy M A) ⊗ₘ
        (M.actUnit.hom.app (interpTy M B) ≫ (ρ_ ((M.act 0).obj (interpTy M B))).inv) := by
    rw [rightUnitor_inv_tensor_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  simpa only [Category.assoc] using congrArg (· ≫ interp M hbody) htri

private lemma interpSingle_mkLetBox_same (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) {x : Var}
    {A B : Ty chip} {body : Term chip}
    (hbody : HasType chip [(x, d, A)] body B) :
    interpSingle M
      (hasType_mkLetBox_same d (HasType.var 0 (.box d A)) hbody (ctxValid_singleton 0 0 _)) =
      (ρ_ ((M.act d).obj (interpTy M A))).inv ≫ interp M hbody := by
  simp only [interpSingle]
  rw [interp_letBox_same_head M d 0 x (by simp) hbody,
    ← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight,
    ← Category.assoc (M.actUnit.hom.app _)]
  have hid : M.actUnit.hom.app ((M.act d).obj (interpTy M A)) ≫
      M.actUnit.inv.app ((M.act d).obj (interpTy M A)) =
      𝟙 ((M.act d).obj (interpTy M A)) := M.actUnit.hom_inv_id_app _
  dsimp only [interpTy_unit, interpTy_qubit, interpTy_tensor, interpTy_box, Functor.id_obj]
  rw [← Category.assoc (M.actUnit.hom.app _), hid]
  exact congrArg (· ≫ interp M hbody) (Category.id_comp _)

private lemma interp_unpackTuple (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} (v : Var) (d : ℤ) (As : Fin n → Ty chip) {Δ : Ctx chip}
      {body : Term chip} {B : Ty chip}
      (hbody : HasType chip (tupleLeafCtx v d As ++ Δ) body B)
      (_ : ∀ w ∈ ctxVars Δ, w < v)
      (hunp : HasType chip ((v, d, tensorObjFn As) :: Δ) (unpackTuple n v body) B),
      interp M hunp =
        ((eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M As)) ≫
          (tensorObjFnIso (M.act d)
            (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom ≫
          tensorHomFn (fun i ↦ (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
          (ctxConcatIso M fun i ↦ [(tupleLeafVar n v i, d, As i)]).inv ≫
          eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx v d As).symm)) ▷
          interpCtx M Δ) ≫
        (interpCtxAppendIso M (tupleLeafCtx v d As) Δ).inv ≫
        interp M hbody
  | 0, v, d, As, Δ, body, B, hbody, _, hunp => by
    have hnil : tupleLeafCtx v d As = [] := by rw [tupleLeafCtx_eq_concatCtx]; rfl
    have hbody' : HasType chip Δ body B := by rw [hnil, List.nil_append] at hbody; exact hbody
    have hunp' : HasType chip ((v, d, .unit) :: Δ) (.letUnit (.fvar v) body) B := hunp
    change interp M hunp' = _
    rw [interp_letUnit_single M d v hbody' hunp']
    have hctx_cast := interp_cast M (by rw [hnil, List.nil_append] : tupleLeafCtx v d As ++ Δ = Δ)
      rfl hbody hbody'
    rw [hctx_cast]
    have hgen : ∀ (L : Ctx chip) (hL : L = []),
        (λ_ (interpCtx M Δ)).hom ≫
          eqToHom (congrArg (interpCtx M) (by rw [hL, List.nil_append] : L ++ Δ = Δ)).symm =
        (eqToHom (congrArg (interpCtx M) hL.symm) ▷ interpCtx M Δ) ≫
          (interpCtxAppendIso M L Δ).inv := by
      rintro _ rfl; simp [interpCtxAppendIso_nil_inv]
    have hstep := hgen (tupleLeafCtx v d As) hnil
    have hiso0 : (tensorObjFnIso (M.act d)
        (fun i : Fin 0 ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom =
        Functor.OplaxMonoidal.η (M.act d) := by
      apply (cancel_mono (tensorObjFnIso (M.act d) _).inv).mp
      rw [Iso.hom_inv_id, tensorObjFnIso_zero_inv, Functor.Monoidal.η_ε]
    have hci0 : (ctxConcatIso M fun i : Fin 0 ↦ [(tupleLeafVar 0 v i, d, As i)]).inv =
        𝟙 (𝟙_ M.Obj) := by
      apply (cancel_mono (ctxConcatIso M _).hom).mp
      rw [Iso.inv_hom_id, ctxConcatIso_zero_hom]
      change 𝟙 (𝟙_ M.Obj) = 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj)
      rw [Category.comp_id]
    have h0_eq : (tensorHomFn fun i : Fin 0 ↦ (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
        (ctxConcatIso M fun i : Fin 0 ↦ [(tupleLeafVar 0 v i, d, As i)]).inv ≫
        eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx v d As).symm) =
        eqToHom (congrArg (interpCtx M) hnil.symm) := by
      rw [tensorHomFn_zero, hci0]
      change 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj) ≫ eqToHom (congrArg (interpCtx M) hnil.symm) = _
      simp
    simp only [hiso0, h0_eq, eqToHom_refl, Category.id_comp,
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (λ_ _).hom, hstep, Category.assoc]
  | 1, v, d, As, Δ, body, B, hbody, _, hunp => by
    have h1 : tupleLeafCtx v d As = [(v, d, As 0)] := by
      rw [tupleLeafCtx_eq_concatCtx]; simp
    have h1' : concatCtx (fun i : Fin 1 ↦ [(tupleLeafVar 1 v i, d, As i)]) = [(v, d, As 0)] := by
      simp
    have hunp' : HasType chip ((v, d, As 0) :: Δ) body B := hunp
    change interp M hunp' = _
    have hcast_in := interp_cast M (by rw [h1, List.singleton_append] :
        tupleLeafCtx v d As ++ Δ = (v, d, As 0) :: Δ) rfl hbody hunp'
    rw [hcast_in]
    have hgen : ∀ (L : Ctx chip) (hL : L = [(v, d, As 0)]),
        eqToHom (congrArg (interpCtx M) (by rw [hL, List.singleton_append] :
            L ++ Δ = (v, d, As 0) :: Δ)).symm =
          (((ρ_ ((M.act d).obj (interpTy M (As 0)))).inv ≫
            (ctxConcatIso M fun i : Fin 1 ↦ [(tupleLeafVar 1 v i, d, As i)]).inv ≫
            eqToHom (congrArg (interpCtx M) (h1'.trans hL.symm))) ▷
            interpCtx M Δ) ≫
          (interpCtxAppendIso M L Δ).inv := by
      rintro _ rfl
      rw [interpCtxAppendIso_singleton_inv, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc]
      have hci : (ctxConcatIso M fun i : Fin 1 ↦ [(tupleLeafVar 1 v i, d, As i)]).inv =
          eqToHom (congrArg (interpCtx M) h1'.symm) := by
        apply (cancel_mono (ctxConcatIso M _).hom).mp
        rw [Iso.inv_hom_id, ctxConcatIso_one_hom, eqToHom_trans, eqToHom_refl]
      rw [hci, ← Category.assoc (eqToHom _ ▷ _), ← MonoidalCategory.comp_whiskerRight,
        eqToHom_trans]
      have hid_eq : eqToHom (rfl : interpCtx M [(v, d, As 0)] = interpCtx M [(v, d, As 0)]) =
          𝟙 ((M.act d).obj (interpTy M (As 0)) ⊗ 𝟙_ M.Obj) := eqToHom_refl _ _
      change 𝟙 (interpCtx M ((v, d, As 0) :: Δ)) =
        ((ρ_ ((M.act d).obj (interpTy M (As 0)))).inv ▷ interpCtx M Δ) ≫
        (eqToHom (rfl : interpCtx M [(v, d, As 0)] = interpCtx M [(v, d, As 0)]) ▷ interpCtx M Δ) ≫
        ((ρ_ ((M.act d).obj (interpTy M (As 0)))).hom ▷ interpCtx M Δ)
      rw [hid_eq, MonoidalCategory.id_whiskerRight, Category.id_comp,
        ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
    have hiso1 : (tensorObjFnIso (M.act d)
        (fun i : Fin 1 ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom =
        𝟙 ((M.act d).obj (interpTy M (As 0))) := by
      apply (cancel_mono (tensorObjFnIso (M.act d) _).inv).mp
      rw [Iso.hom_inv_id, tensorObjFnIso_one_inv, Category.id_comp]
      rfl
    simp only [hiso1, tensorHomFn_one, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← hgen (tupleLeafCtx v d As) h1]
  | m + 2, v, d, As, Δ, body, B, hbody, hlt, hunp => by
    have hsucc : tupleLeafCtx v d As =
        (v + 1, d, As 0) :: tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) := by
      rw [tupleLeafCtx_eq_concatCtx, concatCtx_succ, tupleLeafCtx_eq_concatCtx]; rfl
    have hv12 : (v + 1 : Var) ≠ v + 2 := Nat.ne_of_lt (Nat.lt_succ_self (v + 1))
    have hv1Δ : v + 1 ∉ ctxVars Δ := fun h ↦ Nat.not_le_of_lt (hlt (v + 1) h) (Nat.le_succ v)
    have hv2Δ : v + 2 ∉ ctxVars Δ := fun h ↦ Nat.not_le_of_lt (hlt (v + 2) h) (Nat.le_add_right v 2)
    have hbody_sw : HasType chip
        ((v + 1, d, As 0) :: (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ Δ)) body B := by
      rw [hsucc, List.cons_append] at hbody; exact hbody
    have hbody_tail : HasType chip
        (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ (v + 1, d, As 0) :: Δ) body B :=
      hbody_sw.perm List.perm_middle.symm
    have hlt' : ∀ w ∈ ctxVars ((v + 1, d, As 0) :: Δ), w < v + 2 := by
      intro w hw; simp only [ctxVars_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Nat.lt_succ_self (v + 1)
      · exact Nat.lt_trans (hlt w hw') (Nat.lt_add_of_pos_right (by decide))
    have hunp_tail := hasType_unpackTuple (v + 2) d (fun i ↦ As i.succ) hbody_tail hlt'
    have hunp_sw := hunp_tail.perm (List.Perm.swap _ _ _)
    have hunp' : HasType chip ((v, d, .tensor (As 0) (tensorObjFn fun i ↦ As i.succ)) :: Δ)
        (Term.mkLetPair (v + 1) (v + 2) (.fvar v) (unpackTuple (m + 1) (v + 2) body)) B := hunp
    change interp M hunp' = _
    rw [interp_letPair_single M d v (v + 1) (v + 2) hv12 hv1Δ hv2Δ hunp_sw hunp']
    have hne : (v + 1, d, As 0) ≠ (v + 2, d, tensorObjFn fun i ↦ As i.succ) := fun h ↦
      hv12 (congrArg Prod.fst h)
    rw [interp_perm M (List.Perm.swap (v + 2, d, tensorObjFn fun i ↦ As i.succ)
      (v + 1, d, As 0) Δ) hunp_sw hunp_tail, ctxPermIso_swap_head M hne Δ]
    rw [interp_unpackTuple M (v + 2) d (fun i ↦ As i.succ) hbody_tail hlt' hunp_tail]
    rw [interp_perm M List.perm_middle hbody_tail hbody_sw,
      interp_cast M (by rw [hsucc, List.cons_append]) rfl hbody hbody_sw]
    have hnd_sw : ((v + 1, d, As 0) :: (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ Δ)).Nodup :=
      ctxValid_nodup hbody_sw.ctxValid
    have hmid_eq := ctxPermIso_perm_middle_symm M (v + 1, d, As 0)
      (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) Δ hnd_sw
    have hpush_mid : (interpCtxAppendIso M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ))
          ((v + 1, d, As 0) :: Δ)).inv ≫
        (ctxPermIso M (List.perm_middle (a := (v + 1, d, As 0))
          (l₁ := tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) (l₂ := Δ))).hom =
        (swapHeadIso (interpCtx M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)))
          ((M.act d).obj (interpTy M (As 0))) (interpCtx M Δ)).hom ≫
        ((M.act d).obj (interpTy M (As 0)) ◁
          (interpCtxAppendIso M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) Δ).inv) := by
      apply (cancel_epi ((ctxPermIso M (List.perm_middle (a := (v + 1, d, As 0))
        (l₁ := tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) (l₂ := Δ)).symm).hom ≫
        (interpCtxAppendIso M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ))
          ((v + 1, d, As 0) :: Δ)).hom)).mp
      rw [Category.assoc, Iso.hom_inv_id_assoc,
        ctxPermIso_trans M List.perm_middle.symm List.perm_middle hnd_sw, ctxPermIso_refl,
        hmid_eq, Category.assoc, ← Category.assoc (swapHeadIso _ _ _).hom, swapHeadIso_self,
        Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
    dsimp only [interpEntry_mk, interpCtx_nil, interpCtx_cons]
    rw [← Category.assoc (interpCtxAppendIso M _ _).inv, hpush_mid]
    simp only [Category.assoc]
    rw [swapHeadIso_nat_whisker_assoc]
    have hδ_eq : eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M As)) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0))
          (tensorObjFn fun i ↦ interpTy M (As i.succ)) =
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0))
          (interpTy M (tensorObjFn fun i ↦ As i.succ)) ≫
        ((M.act d).obj (interpTy M (As 0)) ◁
          eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M (fun i ↦ As i.succ)))) := by
      have hgen : ∀ (X Y : M.Obj) (hXY : X = Y),
          eqToHom (congrArg (M.act d).obj (congrArg (interpTy M (As 0) ⊗ ·) hXY)) ≫
            Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0)) Y =
          Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0)) X ≫
            ((M.act d).obj (interpTy M (As 0)) ◁ eqToHom (congrArg (M.act d).obj hXY)) := by
        rintro _ _ rfl; simp
      exact hgen _ _ (interpTy_tensorObjFn M (fun i ↦ As i.succ))
    have hiso_succ : (tensorObjFnIso (M.act d)
        (fun i : Fin (m + 2) ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom =
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0))
          (tensorObjFn fun i ↦ interpTy M (As i.succ)) ≫
        ((M.act d).obj (interpTy M (As 0)) ◁
          (tensorObjFnIso (M.act d)
            (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i.succ))))).hom) := by
      apply (cancel_mono (tensorObjFnIso (M.act d) _).inv).mp
      rw [Iso.hom_inv_id, tensorObjFnIso_succ₂_inv]
      simp only [Category.assoc]
      rw [← Category.assoc (_ ◁ _), ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Iso.hom_inv_id, Iso.refl_inv, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ]
    have hcc_eq : concatCtx (fun i : Fin (m + 2) ↦ [(tupleLeafVar (m + 2) v i, d, As i)]) =
        [(v + 1, d, As 0)] ++
          concatCtx (fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]) :=
      concatCtx_succ (fun i : Fin (m + 2) ↦ [(tupleLeafVar (m + 2) v i, d, As i)])
    have hconcat_inv : (ctxConcatIso M fun i : Fin (m + 2) ↦
          [(tupleLeafVar (m + 2) v i, d, As i)]).inv =
        (((M.act d).obj (interpTy M (As 0)) ⊗ 𝟙_ M.Obj) ◁
          (ctxConcatIso M fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]).inv) ≫
        (interpCtxAppendIso M [(v + 1, d, As 0)]
          (concatCtx fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)])).inv ≫
        eqToHom (congrArg (interpCtx M) hcc_eq.symm) := by
      apply (cancel_mono (ctxConcatIso M _).hom).mp
      rw [Iso.inv_hom_id, ctxConcatIso_succ₂_hom]
      change 𝟙 (tensorObjFn fun i ↦ interpCtx M [(tupleLeafVar (m + 2) v i, d, As i)]) =
        (((M.act d).obj (interpTy M (As 0)) ⊗ 𝟙_ M.Obj) ◁
          (ctxConcatIso M fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]).inv ≫
          (interpCtxAppendIso M [(v + 1, d, As 0)]
            (concatCtx fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)])).inv ≫
          eqToHom (congrArg (interpCtx M) hcc_eq.symm)) ≫
        eqToHom (congrArg (interpCtx M) hcc_eq) ≫
        (interpCtxAppendIso M [(v + 1, d, As 0)]
          (concatCtx fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)])).hom ≫
        (((M.act d).obj (interpTy M (As 0)) ⊗ 𝟙_ M.Obj) ◁
          (ctxConcatIso M fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]).hom)
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    have hmid_cancel : tensorHomFn (fun i : Fin (m + 2) ↦
          (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
        (ctxConcatIso M fun i : Fin (m + 2) ↦ [(tupleLeafVar (m + 2) v i, d, As i)]).inv ≫
        eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx v d As).symm) =
        ((M.act d).obj (interpTy M (As 0)) ◁
          (tensorHomFn (fun i ↦ (ρ_ ((M.act d).obj (interpTy M (As i.succ)))).inv) ≫
            (ctxConcatIso M fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]).inv ≫
            eqToHom (congrArg (interpCtx M)
              (tupleLeafCtx_eq_concatCtx (v + 2) d (fun i ↦ As i.succ)).symm))) ≫
        eqToHom (congrArg (interpCtx M) hsucc.symm) := by
      rw [tensorHomFn_succ₂, hconcat_inv, interpCtxAppendIso_singleton_inv]
      simp only [Category.assoc]
      rw [← Category.assoc (_ ⊗ₘ _), ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        ← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
        Iso.inv_hom_id, id_tensorHom, eqToHom_trans]
      have hfactor : eqToHom (congrArg (interpCtx M)
            (show (v + 1, d, As 0) ::
                concatCtx (fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]) =
              tupleLeafCtx v d As from by rw [hsucc, ← tupleLeafCtx_eq_concatCtx])) =
          ((M.act d).obj (interpTy M (As 0)) ◁
            eqToHom (congrArg (interpCtx M)
              (tupleLeafCtx_eq_concatCtx (v + 2) d (fun i ↦ As i.succ)).symm)) ≫
          eqToHom (congrArg (interpCtx M) hsucc.symm) := by
        rw [← eqToHom_interpCtx_cons M (v + 1, d, As 0)
          (tupleLeafCtx_eq_concatCtx (v + 2) d (fun i ↦ As i.succ)).symm
          (by rw [← tupleLeafCtx_eq_concatCtx]), eqToHom_trans]
      rw [hfactor, ← Category.assoc (_ ◁ _), ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have happ_succ : (eqToHom (congrArg (interpCtx M) hsucc.symm) ▷ interpCtx M Δ) ≫
        (interpCtxAppendIso M (tupleLeafCtx v d As) Δ).inv =
        (α_ ((M.act d).obj (interpTy M (As 0)))
          (interpCtx M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ))) (interpCtx M Δ)).hom ≫
        ((M.act d).obj (interpTy M (As 0)) ◁
          (interpCtxAppendIso M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) Δ).inv) ≫
        eqToHom (congrArg (interpCtx M) (show (v + 1, d, As 0) ::
            (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ Δ) = tupleLeafCtx v d As ++ Δ by
              rw [hsucc, List.cons_append])) := by
      have hgen : ∀ (L : Ctx chip) (hL : L = (v + 1, d, As 0) ::
            tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)),
          (eqToHom (congrArg (interpCtx M) hL.symm) ▷ interpCtx M Δ) ≫
            (interpCtxAppendIso M L Δ).inv =
          (α_ ((M.act d).obj (interpTy M (As 0)))
            (interpCtx M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ))) (interpCtx M Δ)).hom ≫
          ((M.act d).obj (interpTy M (As 0)) ◁
            (interpCtxAppendIso M (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ)) Δ).inv) ≫
          eqToHom (congrArg (interpCtx M) (show (v + 1, d, As 0) ::
              (tupleLeafCtx (v + 2) d (fun i ↦ As i.succ) ++ Δ) = L ++ Δ by
                rw [hL, List.cons_append])) := by
        rintro _ rfl
        simp only [eqToHom_refl, MonoidalCategory.id_whiskerRight, Category.id_comp,
          Category.comp_id, interpCtxAppendIso_cons_inv]
      exact hgen (tupleLeafCtx v d As) hsucc
    symm
    have hpack_lhs : eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M As)) ≫
        (tensorObjFnIso (M.act d)
          (fun i : Fin (m + 2) ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom ≫
        tensorHomFn (fun i : Fin (m + 2) ↦ (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
        (ctxConcatIso M fun i : Fin (m + 2) ↦ [(tupleLeafVar (m + 2) v i, d, As i)]).inv ≫
        eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx v d As).symm) =
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M (As 0))
          (interpTy M (tensorObjFn fun i ↦ As i.succ)) ≫
        ((M.act d).obj (interpTy M (As 0)) ◁
          (eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M (fun i ↦ As i.succ))) ≫
            (tensorObjFnIso (M.act d)
              (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i.succ))))).hom ≫
            tensorHomFn (fun i ↦ (ρ_ ((M.act d).obj (interpTy M (As i.succ)))).inv) ≫
            (ctxConcatIso M fun i ↦ [(tupleLeafVar (m + 1) (v + 2) i, d, As i.succ)]).inv ≫
            eqToHom (congrArg (interpCtx M)
              (tupleLeafCtx_eq_concatCtx (v + 2) d (fun i ↦ As i.succ)).symm))) ≫
        eqToHom (congrArg (interpCtx M) hsucc.symm) := by
      rw [hiso_succ, hmid_cancel]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hδ_eq]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hpack_lhs]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (eqToHom _ ▷ _), happ_succ]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc ((_ ◁ _) ▷ _), MonoidalCategory.associator_naturality_middle]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]

/-! ### Preservation lemmas for `StrictModelHom` -/

private lemma interpStrictHom_map_tensorHom (M : ChipModel.{u, w₁, w₂} chip)
    {A₁ B₁ A₂ B₂ : Ty chip} {s t : Term chip}
    (hs : HasType chip [(0, 0, A₁)] s B₁) (ht : HasType chip [(0, 0, A₂)] t B₂) :
    interpSingle M (hasType_syntaxTensorTerm hs ht) = interpSingle M hs ⊗ₘ interpSingle M ht := by
  have hbody := HasType.pair (hs.rename_single (y := 1)) (ht.rename_single (y := 2))
    (by simp [ctxValid_cons_iff])
  have hcast : interpSingle M (hasType_syntaxTensorTerm hs ht) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor A₁ A₂))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody,
    interp_pair M (hs.rename_single (y := 1)) (ht.rename_single (y := 2))
      (by simp [ctxValid_cons_iff]) hbody,
    interpCtxAppendIso_singleton_hom,
    interp_rename_single M hs (hs.rename_single (y := 1)),
    interp_rename_single M ht (ht.rename_single (y := 2))]
  rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    tensorHom_comp_tensorHom]
  simp only [interpSingle, Category.assoc]

private lemma interpStrictHom_map_associator (M : ChipModel.{u, w₁, w₂} chip)
    (A B C : Ty chip) :
    interpSingle M (hasType_syntaxAssocHomTerm A B C) =
      (α_ (interpTy M A) (interpTy M B) (interpTy M C)).hom := by
  have hpair2 : HasType chip [(4, 0, B), (2, 0, C)] (.pair (.fvar 4) (.fvar 2)) (.tensor B C) :=
    HasType.pair (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff])
  have hpair1 : HasType chip [(3, 0, A), (4, 0, B), (2, 0, C)]
      (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))) (.tensor A (.tensor B C)) :=
    HasType.pair (HasType.var 3 A) hpair2 (by simp [ctxValid_cons_iff])
  have hbody : HasType chip [(1, 0, .tensor A B), (2, 0, C)]
      (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2))))
      (.tensor A (.tensor B C)) :=
    hasType_mkLetPair0 (by decide) (HasType.var 1 (.tensor A B)) hpair1
      (by simp [ctxValid_cons_iff])
  have heq_t : syntaxAssocHomTerm chip =
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetPair 3 4 (.fvar 1) (.pair (.fvar 3) (.pair (.fvar 4) (.fvar 2)))) := by
    simp [syntaxAssocHomTerm_eq, Term.mkLetPair_eq]
  have hcast : interpSingle M (hasType_syntaxAssocHomTerm A B C) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor (.tensor A B) C))
        hbody (by simp [ctxValid_cons_iff])) := by
    apply interpSingle_eq_of_defEq M
    rw [heq_t]
    exact DefEq.refl (hasType_mkLetPair0 (by decide) (HasType.var 0 _) hbody
      (by simp [ctxValid_cons_iff]))
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody,
    interp_letPair_single M 0 1 3 4 (by decide) (by simp) (by simp)
      hpair1 hbody,
    interp_pair M (HasType.var 3 A) hpair2 (by simp [ctxValid_cons_iff]) hpair1,
    interp_pair M (HasType.var 4 B) (HasType.var 2 C) (by simp [ctxValid_cons_iff]) hpair2,
    interpCtxAppendIso_singleton_hom, interpCtxAppendIso_singleton_hom,
    interp_var, interp_var, interp_var]
  have hδ : M.actUnit.hom.app (interpTy M A ⊗ interpTy M B) ≫
      Functor.OplaxMonoidal.δ (M.act 0) (interpTy M A) (interpTy M B) =
      M.actUnit.hom.app (interpTy M A) ⊗ₘ M.actUnit.hom.app (interpTy M B) := by
    rw [M.actUnit_hom_tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hδ]
  rw [← Category.assoc (_ ⊗ₘ _), MonoidalCategory.associator_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    tensorHom_comp_tensorHom]
  have hL : (M.actUnit.hom.app (interpTy M A) ≫ (ρ_ ((M.act 0).obj (interpTy M A))).inv) ≫
      (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A) =
      𝟙 (interpTy M A) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj]
  have hR : (M.actUnit.hom.app (interpTy M B) ⊗ₘ
        (M.actUnit.hom.app (interpTy M C) ≫ (ρ_ ((M.act 0).obj (interpTy M C))).inv)) ≫
      ((ρ_ ((M.act 0).obj (interpTy M B))).inv ▷ interpCtx M [(2, 0, C)]) ≫
      (((ρ_ ((M.act 0).obj (interpTy M B))).hom ≫ M.actUnit.inv.app (interpTy M B)) ⊗ₘ
        ((ρ_ ((M.act 0).obj (interpTy M C))).hom ≫ M.actUnit.inv.app (interpTy M C))) =
      𝟙 (interpTy M B ⊗ interpTy M C) := by
    rw [← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj,
      id_tensorHom_id]
  dsimp only [Functor.id_obj]
  rw [hL, hR, id_tensorHom_id, Category.comp_id]

private lemma interpStrictHom_map_leftUnitor (M : ChipModel.{u, w₁, w₂} chip) (A : Ty chip) :
    interpSingle M (hasType_syntaxLeftUnitorHomTerm A) = (λ_ (interpTy M A)).hom := by
  have hbody : HasType chip [(1, 0, .unit), (2, 0, A)] (.letUnit (.fvar 1) (.fvar 2)) A :=
    hasType_letUnit0 (HasType.var 1 .unit) (HasType.var 2 A) (by simp [ctxValid_cons_iff])
  have hcast : interpSingle M (hasType_syntaxLeftUnitorHomTerm A) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor .unit A))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody,
    interp_letUnit_single M 0 1 (HasType.var 2 A) hbody, interp_var]
  rw [← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    ← M.actUnit_inv_unit, Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj,
    interpTy_unit, interpTy_qubit, interpTy_tensor, interpTy_box, interpCtx_nil, interpCtx_cons,
      interpEntry_mk]
  rw [← Category.assoc (𝟙 _ ⊗ₘ _), id_tensorHom, MonoidalCategory.leftUnitor_naturality]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj,
    Category.comp_id]

private lemma interpStrictHom_map_rightUnitor (M : ChipModel.{u, w₁, w₂} chip) (A : Ty chip) :
    interpSingle M (hasType_syntaxRightUnitorHomTerm A) = (ρ_ (interpTy M A)).hom := by
  have hbody0 : HasType chip [(2, 0, .unit), (1, 0, A)] (.letUnit (.fvar 2) (.fvar 1)) A :=
    hasType_letUnit0 (HasType.var 2 .unit) (HasType.var 1 A) (by simp [ctxValid_cons_iff])
  have hbody : HasType chip [(1, 0, A), (2, 0, .unit)] (.letUnit (.fvar 2) (.fvar 1)) A :=
    hbody0.perm (perm_swap2 _ _)
  have hcast : interpSingle M (hasType_syntaxRightUnitorHomTerm A) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor A .unit))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody,
    interp_perm M (perm_swap2 _ _) hbody hbody0,
    ctxPermIso_swap_head M (fun h ↦ by cases h) [],
    interp_letUnit_single M 0 2 (HasType.var 1 A) hbody0, interp_var, swapHeadIso_hom_def]
  dsimp only [interpEntry_mk, interpCtx_nil, interpCtx_cons,
    interpTy_unit, interpTy_qubit, interpTy_tensor, interpTy_box]
  have hη : M.actUnit.hom.app (𝟙_ M.Obj) ≫ Functor.OplaxMonoidal.η (M.act 0) = 𝟙 (𝟙_ M.Obj) := by
    rw [← M.actUnit_inv_unit, Iso.hom_inv_id_app]; rfl
  have hsplit : M.actUnit.hom.app (interpTy M A) ⊗ₘ
        (M.actUnit.hom.app (𝟙_ M.Obj) ≫ (ρ_ ((M.act 0).obj (𝟙_ M.Obj))).inv) =
      (M.actUnit.hom.app (interpTy M A) ⊗ₘ M.actUnit.hom.app (𝟙_ M.Obj)) ≫
        ((M.act 0).obj (interpTy M A) ◁ (ρ_ ((M.act 0).obj (𝟙_ M.Obj))).inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hsplit, Category.assoc, Category.assoc, ← Category.assoc (_ ◁ _),
    ← rightUnitor_inv_tensor_assoc, Category.assoc (ρ_ _).inv, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc (ρ_ _).inv, ← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc (M.actUnit.hom.app _ ⊗ₘ _), BraidedCategory.braiding_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_tensor_assoc,
    ← Category.assoc (M.actUnit.hom.app (𝟙_ M.Obj) ⊗ₘ _), ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Category.assoc (M.actUnit.hom.app (𝟙_ M.Obj) ⊗ₘ _), ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id, hη]
  dsimp only [Functor.id_obj]
  rw [id_tensorHom, ← Category.assoc (_ ◁ _), MonoidalCategory.leftUnitor_naturality]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj,
    Category.comp_id]
  exact braiding_leftUnitor (interpTy M A)

private lemma interpStrictHom_map_braiding (M : ChipModel.{u, w₁, w₂} chip) (A B : Ty chip) :
    interpSingle M (hasType_syntaxBraidingTerm A B) = (β_ (interpTy M A) (interpTy M B)).hom := by
  have hbody0 : HasType chip [(2, 0, B), (1, 0, A)] (.pair (.fvar 2) (.fvar 1)) (.tensor B A) :=
    HasType.pair (HasType.var 2 B) (HasType.var 1 A) (by simp [ctxValid_cons_iff])
  have hbody : HasType chip [(1, 0, A), (2, 0, B)] (.pair (.fvar 2) (.fvar 1)) (.tensor B A) :=
    hbody0.perm (perm_swap2 _ _)
  have hcast : interpSingle M (hasType_syntaxBraidingTerm A B) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor A B))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody,
    interp_perm M (perm_swap2 _ _) hbody hbody0,
    ctxPermIso_swap_head M (fun h ↦ by cases h) [],
    interp_pair M (HasType.var 2 B) (HasType.var 1 A) (by simp [ctxValid_cons_iff]) hbody0,
    interpCtxAppendIso_singleton_hom, interp_var, interp_var, swapHeadIso_hom_def]
  dsimp only [interpEntry_mk, interpCtx_nil, interpCtx_cons,
    interpTy_unit, interpTy_qubit, interpTy_tensor, interpTy_box]
  have hsplit : M.actUnit.hom.app (interpTy M A) ⊗ₘ
        (M.actUnit.hom.app (interpTy M B) ≫ (ρ_ ((M.act 0).obj (interpTy M B))).inv) =
      (M.actUnit.hom.app (interpTy M A) ⊗ₘ M.actUnit.hom.app (interpTy M B)) ≫
        ((M.act 0).obj (interpTy M A) ◁ (ρ_ ((M.act 0).obj (interpTy M B))).inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [hsplit, Category.assoc, Category.assoc, ← Category.assoc (_ ◁ _),
    ← rightUnitor_inv_tensor_assoc, Category.assoc (ρ_ _).inv, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc (ρ_ _).inv, ← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc (M.actUnit.hom.app _ ⊗ₘ _), BraidedCategory.braiding_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_tensor_assoc,
    ← Category.assoc (M.actUnit.hom.app (interpTy M B) ⊗ₘ _), ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id]
  rw [← Category.assoc (M.actUnit.hom.app (interpTy M B) ⊗ₘ _), ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom]
  dsimp only [Functor.id_obj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj,
    id_tensorHom_id, Category.comp_id]

private lemma interpStrictHom_map_act_map (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    {A B : Ty chip} {t : Term chip} (ht : HasType chip [(0, 0, A)] t B) :
    interpSingle M (hasType_syntaxActMapTerm d ht) = (M.act d).map (interpSingle M ht) := by
  have hbody : HasType chip [(1, d, A)] (.box d (Term.subst t 0 (.fvar 1))) (.box d B) :=
    hasType_box_single d (ht.rename_single (y := 1))
  have hcast0 : interpSingle M (hasType_syntaxActMapTerm d ht) =
      interpSingle M (hasType_mkLetBox_same d (HasType.var 0 (.box d A))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast0, interpSingle_mkLetBox_same M d hbody]
  have hsh : shiftCtx d [(1, 0, A)] = [(1, d, A)] := by simp
  have hbox := interp_box M d (ht.rename_single (y := 1)) (by rw [hsh]; exact hbody)
  have hcast := interp_cast M hsh rfl (by rw [hsh]; exact hbody) hbody
  rw [hcast, hbox, interp_rename_single M ht (ht.rename_single (y := 1))]
  rw [← Category.assoc (eqToHom _), ← Category.assoc (ρ_ _).inv,
    ctxShiftIso_singleton_hom_eq, ← (M.act d).map_comp]
  simp only [interpSingle, Category.assoc]

private lemma interpStrictHom_map_act_ε (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    interpSingle M (hasType_syntaxActEpsHomTerm d) = Functor.LaxMonoidal.ε (M.act d) := by
  simp only [interpSingle]
  have hbox_u : HasType chip [] (.box d .unit) (.box d .unit) := HasType.box d HasType.unit
  have hbox_eq : interp M hbox_u =
      (ctxShiftIso M d []).hom ≫ (M.act d).map (interp M HasType.unit) :=
    interp_box M d HasType.unit hbox_u
  have hlu : HasType chip [(0, 0, .unit)] (.letUnit (.fvar 0) (.box d .unit)) (.box d .unit) :=
    hasType_syntaxActEpsHomTerm d
  have hstep := interp_letUnit_single M 0 0 hbox_u hlu
  change M.actUnit.hom.app (𝟙_ M.Obj) ≫ (ρ_ ((M.act 0).obj (𝟙_ M.Obj))).inv ≫ interp M hlu = _
  rw [hstep, hbox_eq, ctxShiftIso_nil_hom, interp_unit]
  have hmap_id : Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (𝟙 (𝟙_ M.Obj)) =
      Functor.LaxMonoidal.ε (M.act d) := by rw [(M.act d).map_id, Category.comp_id]
  change M.actUnit.hom.app (𝟙_ M.Obj) ≫ (ρ_ ((M.act 0).obj (𝟙_ M.Obj))).inv ≫
      (Functor.OplaxMonoidal.η (M.act 0) ▷ 𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom ≫
      Functor.LaxMonoidal.ε (M.act d) ≫ (M.act d).map (𝟙 (𝟙_ M.Obj)) = _
  rw [hmap_id]
  have hη : M.actUnit.hom.app (𝟙_ M.Obj) ≫ Functor.OplaxMonoidal.η (M.act 0) = 𝟙 (𝟙_ M.Obj) := by
    rw [← M.actUnit_inv_unit, Iso.hom_inv_id_app]; rfl
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight,
    ← Category.assoc (M.actUnit.hom.app _), ← Category.assoc (M.actUnit.hom.app _), hη]
  change (𝟙 (𝟙_ M.Obj) ≫ (ρ_ (𝟙_ M.Obj)).inv) ≫ (λ_ (𝟙_ M.Obj)).hom ≫
      Functor.LaxMonoidal.ε (M.act d) = _
  rw [Category.id_comp, ← Category.assoc (ρ_ _).inv,
    MonoidalCategory.unitors_equal, Iso.inv_hom_id, Category.id_comp]

private lemma interpStrictHom_map_act_μ (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ)
    (A B : Ty chip) :
    interpSingle M (hasType_syntaxActMuHomTerm d A B) =
      Functor.LaxMonoidal.μ (M.act d) (interpTy M A) (interpTy M B) := by
  have hbody := hasType_box_pair_mkLetBox d 1 2 3 4 (by decide) (by decide) (by decide) A B
  have heq_t : syntaxActMuHomTerm chip d =
      Term.mkLetPair 1 2 (.fvar 0)
        (Term.mkLetBox d 3 (.fvar 1) (Term.mkLetBox d 4 (.fvar 2)
          (.box d (.pair (.fvar 3) (.fvar 4))))) := by
    simp [syntaxActMuHomTerm_eq, Term.mkLetPair_eq, Term.mkLetBox_eq]
  have hcast : interpSingle M (hasType_syntaxActMuHomTerm d A B) =
      interpSingle M (hasType_mkLetPair0 (by decide) (HasType.var 0 (.tensor (.box d A) (.box d B)))
        hbody (by simp [ctxValid_cons_iff])) := by
    apply interpSingle_eq_of_defEq M
    rw [heq_t]
    exact DefEq.refl (hasType_mkLetPair0 (by decide) (HasType.var 0 _) hbody
      (by simp [ctxValid_cons_iff]))
  rw [hcast, interpSingle_mkLetPair0 M (by decide) hbody]
  have hbox_ty : HasType chip [(3, d, A), (4, d, B)] (.box d (.pair (.fvar 3) (.fvar 4)))
      (.box d (.tensor A B)) := hasType_box_pair d 3 4 (by decide) A B
  have hbox_sw : HasType chip [(4, d, B), (3, d, A)] (.box d (.pair (.fvar 3) (.fvar 4)))
      (.box d (.tensor A B)) := hbox_ty.perm (perm_swap2 _ _)
  have hinner_sw : HasType chip [(2, 0, .box d B), (3, d, A)]
      (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))
      (.box d (.tensor A B)) :=
    hasType_mkLetBox_same d (HasType.var 2 (.box d B)) hbox_sw (by simp [ctxValid_cons_iff])
  have hinner_ty : HasType chip [(3, d, A), (2, 0, .box d B)]
      (Term.mkLetBox d 4 (.fvar 2) (.box d (.pair (.fvar 3) (.fvar 4))))
      (.box d (.tensor A B)) := hinner_sw.perm (perm_swap2 _ _)
  rw [interp_letBox_same_head M d 1 3 (by simp) hinner_ty hbody,
    interp_perm M (perm_swap2 _ _) hinner_ty hinner_sw,
    ctxPermIso_swap_head M (fun h ↦ by cases h) [],
    interp_letBox_same_head M d 2 4 (by simp) hbox_sw hinner_sw,
    interp_perm M (perm_swap2 _ _) hbox_sw hbox_ty,
    ctxPermIso_swap_head M (fun h ↦ by cases h) []]
  dsimp only [interpEntry_mk, interpCtx_nil, interpCtx_cons,
    interpTy_unit, interpTy_qubit, interpTy_tensor, interpTy_box]
  have hswB := swapHeadIso_nat_whisker_assoc
    (f := (M.actUnit.inv.app ((M.act d).obj (interpTy M B)) :
      (M.act 0).obj ((M.act d).obj (interpTy M B)) ⟶ (M.act d).obj (interpTy M B)))
    (Z := (M.act d).obj (interpTy M A)) (W := 𝟙_ M.Obj) (g := interp M hbox_ty)
  dsimp only [Functor.id_obj] at hswB
  rw [hswB]
  rw [← Category.assoc (_ ⊗ₘ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  rw [← Category.assoc (𝟙 _ ⊗ₘ _), id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc, rightUnitor_inv_nat_whiskerRight,
    ← Category.assoc (M.actUnit.hom.app _), Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  rw [Category.id_comp]
  have hsh : shiftCtx d [(3, 0, A), (4, 0, B)] = [(3, d, A), (4, d, B)] := by simp
  have hpair0 : HasType chip [(3, 0, A), (4, 0, B)] (.pair (.fvar 3) (.fvar 4)) (.tensor A B) :=
    HasType.pair (HasType.var 3 A) (HasType.var 4 B) (by simp [ctxValid_cons_iff])
  have hbox_eq := interp_box M d hpair0 (by rw [hsh]; exact hbox_ty)
  have hcast_box := interp_cast M hsh rfl (by rw [hsh]; exact hbox_ty) hbox_ty
  rw [hcast_box, hbox_eq, interp_pair M (HasType.var 3 A) (HasType.var 4 B)
    (by simp [ctxValid_cons_iff]) hpair0, interpCtxAppendIso_singleton_hom, ctxShiftIso_cons_hom]
  have hsh4 : [(4, d, B)] = shiftCtx d [(4, 0, B)] := by simp
  have heq_cons : eqToHom (congrArg (interpCtx M) hsh.symm) =
      eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_zero d).symm) ⊗ₘ
        eqToHom (congrArg (interpCtx M) hsh4) :=
    eqToHom_interpCtx_cons₂ M (e₁ := (3, d, A)) (e₂ := (3, d + 0, A))
      (Γ₁ := [(4, d, B)]) (Γ₂ := shiftCtx d [(4, 0, B)]) (by simp) hsh4
      (congrArg (interpCtx M) hsh.symm)
  rw [heq_cons]
  change ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv) ≫
      (eqToHom (congrArg (fun k ↦ (M.act k).obj (interpTy M A)) (add_zero d).symm) ⊗ₘ
        eqToHom (congrArg (interpCtx M) hsh4)) ≫
      (((M.actMul d 0).inv.app (interpTy M A) ⊗ₘ (ctxShiftIso M d [(4, 0, B)]).hom) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (interpCtx M [(4, 0, B)])) ≫
      (M.act d).map (((ρ_ ((M.act 0).obj (interpTy M A))).inv ▷ interpCtx M [(4, 0, B)]) ≫
        (interp M (HasType.var 3 A) ⊗ₘ interp M (HasType.var 4 B))) = _
  simp only [Category.assoc]
  rw [← id_tensorHom, ← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp,
    ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom, actMul_inv_zero_right_eq,
    Category.assoc (ρ_ _).inv, ctxShiftIso_singleton_hom_eq,
    ← Category.assoc (_ ⊗ₘ _), Functor.LaxMonoidal.μ_natural, Category.assoc,
    ← (M.act d).map_comp]
  have hinner_id : (M.actUnit.hom.app (interpTy M A) ⊗ₘ
        (M.actUnit.hom.app (interpTy M B) ≫ (ρ_ ((M.act 0).obj (interpTy M B))).inv)) ≫
      ((ρ_ ((M.act 0).obj (interpTy M A))).inv ▷ interpCtx M [(4, 0, B)]) ≫
      (interp M (HasType.var 3 A) ⊗ₘ interp M (HasType.var 4 B)) =
      𝟙 (interpTy M A ⊗ interpTy M B) := by
    rw [interp_var, interp_var, ← Category.assoc (_ ⊗ₘ _), ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_app, Functor.id_obj,
      id_tensorHom_id]
  rw [hinner_id]
  change Functor.LaxMonoidal.μ (M.act d) (interpTy M A) (interpTy M B) ≫
      (M.act d).map (𝟙 (interpTy M A ⊗ interpTy M B)) = _
  rw [(M.act d).map_id, Category.comp_id]

private lemma interpStrictHom_map_actUnit (M : ChipModel.{u, w₁, w₂} chip) (A : Ty chip) :
    interpSingle M (hasType_syntaxActUnitHomTerm A) = M.actUnit.hom.app (interpTy M A) := by
  simp only [interpSingle]
  have hsh : shiftCtx 0 [(0, 0, A)] = [(0, 0, A)] := by simp
  have hbox0 : HasType chip (shiftCtx 0 [(0, 0, A)]) (.box 0 (.fvar 0)) (.box 0 A) := by
    rw [hsh]; exact hasType_syntaxActUnitHomTerm A
  have hbox := interp_box M 0 (HasType.var 0 A) hbox0
  have hcast : interp M (hasType_syntaxActUnitHomTerm A) =
      eqToHom (congrArg (interpCtx M) hsh.symm) ≫ interp M hbox0 :=
    interp_cast M hsh rfl hbox0 (hasType_syntaxActUnitHomTerm A)
  rw [hcast, hbox, ctxShiftIso_singleton_var, Category.comp_id]

private lemma interpStrictHom_map_actMul (M : ChipModel.{u, w₁, w₂} chip) (c d : ℤ)
    (A : Ty chip) :
    interpSingle M (hasType_syntaxActMulHomTerm c d A) = (M.actMul c d).hom.app (interpTy M A) := by
  have hbody := hasType_mkLetBox_add c d 1 2 A
  have hcast0 : interpSingle M (hasType_syntaxActMulHomTerm c d A) =
      interpSingle M (hasType_mkLetBox_same c (HasType.var 0 (.box c (.box d A)))
        hbody (by simp [ctxValid_cons_iff])) := rfl
  rw [hcast0, interpSingle_mkLetBox_same M c hbody]
  have hopen : Term.open1 (Term.closeRec 0 2 (.box (c + d) (.fvar 2))) (.fvar 2) =
      .box (c + d) (.fvar 2) :=
    Term.openRec_closeRec_self (hasType_box_var (c + d) 2 A).lc
  have hsh1 : shiftCtx (c + d - d) [(1, 0, .box d A)] ++ [] = [(1, c, .box d A)] := by
    simp [add_sub_cancel_right]
  have hbody' : HasType chip (shiftCtx (c + d - d) [(1, 0, .box d A)] ++ [])
      (.letBox d (.fvar 1) (Term.closeRec 0 2 (.box (c + d) (.fvar 2)))) (.box (c + d) A) := by
    rw [hsh1]; exact hbody
  have hlb := interp_letBox M (Γ := [(1, 0, .box d A)]) (Δ := []) d (c + d) 2
    (Term.notMem_fvSet_closeRec 0 2 _) (by simp)
    (HasType.var 1 (.box d A)) (by rw [hopen]; exact hasType_box_var (c + d) 2 A)
    (by rw [hsh1]; exact hbody.ctxValid) hbody'
  have hcast : interp M hbody = eqToHom (congrArg (interpCtx M) hsh1.symm) ≫ interp M hbody' :=
    interp_cast M hsh1 rfl hbody' hbody
  rw [hcast, hlb, interpCtxAppendIso_nil_right_hom]
  have hgen : ∀ (k : ℤ) (hk : c = k) (he : k + d = c + d),
      (ρ_ ((M.act c).obj ((M.act d).obj (interpTy M A)))).inv ≫
        eqToHom (by rw [← hk]; simp :
          interpCtx M [(1, c, .box d A)] = interpCtx M (shiftCtx k [(1, 0, .box d A)] ++ [])) ≫
        eqToHom (congrArg (interpCtx M) (List.append_nil (shiftCtx k [(1, 0, .box d A)]))) ≫
        (ρ_ (interpCtx M (shiftCtx k [(1, 0, .box d A)]))).inv ≫
        (((ctxShiftIso M k [(1, 0, .box d A)]).hom ≫
          (M.act k).map (interp M (HasType.var 1 (.box d A))) ≫
          (M.actMulEq he).hom.app (interpTy M A)) ▷ 𝟙_ M.Obj) =
        (M.actMul c d).hom.app (interpTy M A) ≫
          (ρ_ ((M.act (c + d)).obj (interpTy M A))).inv := by
    rintro _ rfl _
    rw [← Category.assoc (eqToHom _), eqToHom_trans, rightUnitor_inv_nat_whiskerRight]
    simp only [Model.actMulEq_rfl, Category.assoc]
    have hvar := ctxShiftIso_singleton_var M c 1 (.box d A)
    have hpush : ((ρ_ ((M.act c).obj ((M.act d).obj (interpTy M A)))).inv ≫
          eqToHom (by simp :
            interpCtx M [(1, c, .box d A)] = interpCtx M (shiftCtx c [(1, 0, .box d A)])) ≫
          (ctxShiftIso M c [(1, 0, .box d A)]).hom ≫
          (M.act c).map (interp M (HasType.var 1 (.box d A)))) ≫
        (M.actMul c d).hom.app (interpTy M A) ≫
        (ρ_ ((M.act (c + d)).obj (interpTy M A))).inv =
        (M.actMul c d).hom.app (interpTy M A) ≫
        (ρ_ ((M.act (c + d)).obj (interpTy M A))).inv := by
      rw [hvar, Category.id_comp]
    simpa only [Category.assoc] using hpush
  have hstep := hgen (c + d - d) (add_sub_cancel_right c d).symm (sub_add_cancel _ _)
  have hsh2 : shiftCtx (c + d) [(2, 0, A)] = [(2, c + d, A)] := by simp
  have hbox_var : interp M (show HasType chip [(2, c + d, A)]
        (Term.open1 (Term.closeRec 0 2 (.box (c + d) (.fvar 2))) (.fvar 2)) (.box (c + d) A) from
          by rw [hopen]; exact hasType_box_var (c + d) 2 A) =
      eqToHom (congrArg (interpCtx M) hsh2.symm) ≫
      (ctxShiftIso M (c + d) [(2, 0, A)]).hom ≫
      (M.act (c + d)).map (interp M (HasType.var 2 A)) := by
    have hc1 : interp M (show HasType chip [(2, c + d, A)]
          (Term.open1 (Term.closeRec 0 2 (.box (c + d) (.fvar 2))) (.fvar 2)) (.box (c + d) A) from
            by rw [hopen]; exact hasType_box_var (c + d) 2 A) =
        interp M (hasType_box_var (c + d) 2 A) := by
      simpa using (interp_cast M rfl hopen
        (show HasType chip [(2, c + d, A)] _ (.box (c + d) A) from
          by rw [hopen]; exact hasType_box_var (c + d) 2 A)
        (hasType_box_var (c + d) 2 A)).symm
    have hbox2 : HasType chip (shiftCtx (c + d) [(2, 0, A)]) (.box (c + d) (.fvar 2))
        (.box (c + d) A) := by rw [hsh2]; exact hasType_box_var (c + d) 2 A
    have hc2 : interp M (hasType_box_var (c + d) 2 A) =
        eqToHom (congrArg (interpCtx M) hsh2.symm) ≫ interp M hbox2 :=
      interp_cast M hsh2 rfl hbox2 (hasType_box_var (c + d) 2 A)
    rw [hc1, hc2, interp_box M (c + d) (HasType.var 2 A) hbox2]
  rw [hbox_var]
  have hcombined : ((ρ_ ((M.act c).obj ((M.act d).obj (interpTy M A)))).inv ≫
        eqToHom (congrArg (interpCtx M) hsh1.symm) ≫
        eqToHom (congrArg (interpCtx M)
          (List.append_nil (shiftCtx (c + d - d) [(1, 0, .box d A)]))) ≫
        (ρ_ (interpCtx M (shiftCtx (c + d - d) [(1, 0, .box d A)]))).inv ≫
        (((ctxShiftIso M (c + d - d) [(1, 0, .box d A)]).hom ≫
          (M.act (c + d - d)).map (interp M (HasType.var 1 (.box d A))) ≫
          (M.actMulEq (sub_add_cancel (c + d) d)).hom.app (interpTy M A)) ▷ 𝟙_ M.Obj)) ≫
      (eqToHom (congrArg (interpCtx M) hsh2.symm) ≫
        (ctxShiftIso M (c + d) [(2, 0, A)]).hom ≫
        (M.act (c + d)).map (interp M (HasType.var 2 A))) =
      (M.actMul c d).hom.app (interpTy M A) := by
    rw [hstep, Category.assoc, ctxShiftIso_singleton_var, Category.comp_id]
  simpa only [Category.assoc] using hcombined

private lemma interpStrictHom_map_gate (M : ChipModel.{u, w₁, w₂} chip) (g : chip.G) :
    interpSingle M (hasType_syntaxGateTerm g) =
      eqToHom (congrArg (M.act (-(chip.duration g : ℤ))).obj
        (interpTy_tensorObjFn M fun i ↦ .qubit (chip.qubits g i))) ≫
      M.interpGate g ≫
      eqToHom (interpTy_tensorObjFn M fun i ↦ .qubit (chip.qubits g i)).symm := by
  let d : ℤ := -(chip.duration g : ℤ)
  let As : Fin (chip.arity g) → Ty chip := fun i ↦ .qubit (chip.qubits g i)
  let Γs : Fin (chip.arity g) → Ctx chip := fun i ↦ [(tupleLeafVar (chip.arity g) 1 i, 0, As i)]
  let Γs_d : Fin (chip.arity g) → Ctx chip := fun i ↦ [(tupleLeafVar (chip.arity g) 1 i, d, As i)]
  have hsh_i : ∀ i, shiftCtx d (Γs i) = Γs_d i := fun i ↦ by simp [Γs, Γs_d]
  have hsh_fn : (fun i ↦ shiftCtx d (Γs i)) = Γs_d := funext hsh_i
  have hctx_eq : concatCtx (fun i ↦ shiftCtx d (Γs i)) = tupleLeafCtx 1 d As := by
    rw [hsh_fn, tupleLeafCtx_eq_concatCtx]
  have hgate_raw : HasType chip (concatCtx fun i ↦ shiftCtx d (Γs i))
      (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i)) (gateOutTy g) :=
    HasType.gate g Γs (fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i))
      (fun i ↦ HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i))
      (by rw [hctx_eq]; exact ctxValid_tupleLeafCtx 1 d As)
  have hgate : HasType chip (tupleLeafCtx 1 d As ++ [])
      (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i)) (tensorObjFn As) := by
    rw [List.append_nil, ← hctx_eq, tensorObjFn_eq_gateOutTy]
    exact hgate_raw
  have hunpack : HasType chip [(1, d, tensorObjFn As)]
      (unpackTuple (chip.arity g) 1
        (.gate g fun i ↦ .fvar (tupleLeafVar (chip.arity g) 1 i))) (tensorObjFn As) :=
    hasType_unpackTuple 1 d As hgate (by simp)
  have hsame : interpSingle M (hasType_syntaxGateTerm g) =
      interpSingle M (hasType_mkLetBox_same d (HasType.var 0 (.box d (tensorObjFn As)))
        hunpack (by simp [ctxValid_cons_iff])) := rfl
  rw [hsame, interpSingle_mkLetBox_same M d hunpack,
    interp_unpackTuple M 1 d As (Δ := []) hgate (by simp) hunpack,
    interpCtxAppendIso_nil_right_inv]
  rw [← Category.assoc (ρ_ _).inv, rightUnitor_inv_nat_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hctx_app : concatCtx (fun i ↦ shiftCtx d (Γs i)) = tupleLeafCtx 1 d As ++ [] := by
    rw [List.append_nil, hctx_eq]
  have hgate_cast := interp_cast_full M hctx_app rfl (tensorObjFn_eq_gateOutTy g).symm
    hgate_raw hgate
  rw [hgate_cast, interp_gate M g Γs _ (fun i ↦ HasType.var _ (As i))
    (by rw [hctx_eq]; exact ctxValid_tupleLeafCtx 1 d As) hgate_raw]
  simp only [Category.assoc]
  have hcc : (ctxConcatIso M Γs_d).inv ≫
      eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx 1 d As).symm) ≫
      eqToHom (congrArg (interpCtx M) (List.append_nil (tupleLeafCtx 1 d As)).symm) ≫
      eqToHom (congrArg (interpCtx M) hctx_app.symm) ≫
      (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom =
      tensorHomFn (fun i ↦ eqToHom (congrArg (interpCtx M) (hsh_i i).symm)) := by
    rw [← Category.assoc (eqToHom _), eqToHom_trans, ← Category.assoc (eqToHom _), eqToHom_trans]
    have hgen : ∀ (F₁ F₂ : Fin (chip.arity g) → Ctx chip) (hF : F₁ = F₂),
        (ctxConcatIso M F₁).inv ≫
          eqToHom (congrArg (fun F ↦ interpCtx M (concatCtx F)) hF) ≫
          (ctxConcatIso M F₂).hom =
        tensorHomFn (fun i ↦ eqToHom (congrArg (interpCtx M) (congrFun hF i))) := by
      rintro F _ rfl
      simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id, tensorHomFn_id]
    exact hgen Γs_d (fun i ↦ shiftCtx d (Γs i)) hsh_fn.symm
  have hmid_gate : (tensorHomFn fun i : Fin (chip.arity g) ↦
          (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
        (ctxConcatIso M Γs_d).inv ≫
        eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx 1 d As).symm) ≫
        eqToHom (congrArg (interpCtx M) (List.append_nil (tupleLeafCtx 1 d As)).symm) ≫
        eqToHom (congrArg (interpCtx M) hctx_app.symm) ≫
        (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
        tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
          (M.act d).map (interp M (HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i)))) =
        𝟙 (tensorObjFn fun i ↦ (M.act d).obj (interpTy M (As i))) := by
    have hcc_a := congrArg (· ≫ tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
      (M.act d).map (interp M (HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i))))) hcc
    simp only [Category.assoc] at hcc_a
    rw [hcc_a, ← Category.assoc (tensorHomFn (fun i ↦ (ρ_ _).inv)),
      ← tensorHomFn_comp, ← tensorHomFn_comp]
    have hfn_id : (fun i : Fin (chip.arity g) ↦
          ((ρ_ ((M.act d).obj (interpTy M (As i)))).inv ≫
            eqToHom (congrArg (interpCtx M) (hsh_i i).symm)) ≫
          (ctxShiftIso M d (Γs i)).hom ≫
          (M.act d).map (interp M (HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i)))) =
        (fun i : Fin (chip.arity g) ↦ 𝟙 ((M.act d).obj (interpTy M (As i)))) := by
      funext i
      simpa only [Category.assoc] using
        ctxShiftIso_singleton_var M d (tupleLeafVar (chip.arity g) 1 i) (As i)
    rw [hfn_id, tensorHomFn_id]
  change eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M As)) ≫
      (tensorObjFnIso (M.act d)
        (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom ≫
      (tensorHomFn fun i ↦ (ρ_ ((M.act d).obj (interpTy M (As i)))).inv) ≫
      (ctxConcatIso M Γs_d).inv ≫
      eqToHom (congrArg (interpCtx M) (tupleLeafCtx_eq_concatCtx 1 d As).symm) ≫
      eqToHom (congrArg (interpCtx M) (List.append_nil (tupleLeafCtx 1 d As)).symm) ≫
      eqToHom (congrArg (interpCtx M) hctx_app.symm) ≫
      (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
      tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom ≫
        (M.act d).map (interp M (HasType.var (tupleLeafVar (chip.arity g) 1 i) (As i)))) ≫
      (tensorObjFnIso (M.act d)
        (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).inv ≫
      M.interpGate g ≫
      eqToHom (interpTy_gateOutTy M g).symm ≫
      eqToHom (congrArg (interpTy M) (tensorObjFn_eq_gateOutTy g).symm) = _
  have hmid_gate' := congrArg (fun f ↦
    eqToHom (congrArg (M.act d).obj (interpTy_tensorObjFn M As)) ≫
    (tensorObjFnIso (M.act d)
      (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).hom ≫
    f ≫
    (tensorObjFnIso (M.act d)
      (fun i ↦ Iso.refl ((M.act d).obj (interpTy M (As i))))).inv ≫
    M.interpGate g ≫
    eqToHom (interpTy_gateOutTy M g).symm ≫
    eqToHom (congrArg (interpTy M) (tensorObjFn_eq_gateOutTy g).symm)) hmid_gate
  simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans] at hmid_gate'
  rw [eqToHom_trans]
  exact hmid_gate'

/-- **Theorem 13 (existence, `main.tex:559-567`)**: the interpretation functor `interpFunctor M`
extends to a strict homomorphism `StrictModelHom (syntaxModel chip) M`. -/
noncomputable def interpStrictHom (M : ChipModel.{u, w₁, w₂} chip) :
    StrictModelHom (syntaxModel chip) M where
  F := interpFunctor M
  map_unit := rfl
  map_tensor _ _ := rfl
  map_tensorHom f g := by
    refine Quotient.inductionOn₂ f g fun ⟨_, hs⟩ ⟨_, ht⟩ ↦ ?_
    change interpSingle M (hasType_syntaxTensorTerm hs ht) =
      eqToHom rfl ≫ (interpSingle M hs ⊗ₘ interpSingle M ht) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact interpStrictHom_map_tensorHom M hs ht
  map_associator A B C := by
    change interpSingle M (hasType_syntaxAssocHomTerm A B C) =
      eqToHom rfl ≫ (α_ (interpTy M A) (interpTy M B) (interpTy M C)).hom ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact interpStrictHom_map_associator M A B C
  map_leftUnitor A := by
    change interpSingle M (hasType_syntaxLeftUnitorHomTerm A) =
      eqToHom rfl ≫ (λ_ (interpTy M A)).hom
    simp only [eqToHom_refl, Category.id_comp]
    exact interpStrictHom_map_leftUnitor M A
  map_rightUnitor A := by
    change interpSingle M (hasType_syntaxRightUnitorHomTerm A) =
      eqToHom rfl ≫ (ρ_ (interpTy M A)).hom
    simp only [eqToHom_refl, Category.id_comp]
    exact interpStrictHom_map_rightUnitor M A
  map_braiding A B := by
    change interpSingle M (hasType_syntaxBraidingTerm A B) =
      eqToHom rfl ≫ (β_ (interpTy M A) (interpTy M B)).hom ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact interpStrictHom_map_braiding M A B
  map_act_obj _ _ := rfl
  map_act_map d {_ _} f := by
    refine Quotient.inductionOn f fun ⟨_, ht⟩ ↦ ?_
    change interpSingle M (hasType_syntaxActMapTerm d ht) =
      eqToHom rfl ≫ (M.act d).map (interpSingle M ht) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact interpStrictHom_map_act_map M d ht
  map_act_ε d := by
    change interpSingle M (hasType_syntaxActEpsHomTerm d) =
      eqToHom rfl ≫ Functor.LaxMonoidal.ε (M.act d) ≫
        (M.act d).map (eqToHom rfl) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, (M.act d).map_id]
    exact interpStrictHom_map_act_ε M d
  map_act_μ d A B := by
    change interpSingle M (hasType_syntaxActMuHomTerm d A B) =
      eqToHom rfl ≫ (eqToHom rfl ⊗ₘ eqToHom rfl) ≫
        Functor.LaxMonoidal.μ (M.act d) (interpTy M A) (interpTy M B) ≫
        (M.act d).map (eqToHom rfl) ≫ eqToHom rfl
    simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id, (M.act d).map_id]
    exact interpStrictHom_map_act_μ M d A B
  map_actUnit A := by
    change interpSingle M (hasType_syntaxActUnitHomTerm A) =
      M.actUnit.hom.app (interpTy M A) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.comp_id]
    exact interpStrictHom_map_actUnit M A
  map_actMul c d A := by
    change interpSingle M (hasType_syntaxActMulHomTerm c d A) =
      eqToHom rfl ≫ (M.act c).map (eqToHom rfl) ≫
        (M.actMul c d).hom.app (interpTy M A) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, (M.act c).map_id]
    exact interpStrictHom_map_actMul M c d A
  map_qubit _ := rfl
  map_gate g := interpStrictHom_map_gate M g

lemma interpStrictHom_F (M : ChipModel.{u, w₁, w₂} chip) :
    (interpStrictHom M).F = interpFunctor M := by rfl

end Papers.arxiv_2510_03130
