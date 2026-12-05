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

public import Papers.arxiv_2510_03130.Semantics
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Generic Eliminator Actions and Commuting Conversion Lemmas

This module packages the three elimination rules (`letUnit`, `letPair`, `letBox`) into a single
prefix-morphism action `elimAction`, proves shift compatibility (`ElimShiftCompat`) for all three
eliminators, and establishes six generic monoidal commuting lemmas that unify all 30 commuting
conversions in the soundness proof (`Soundness.lean`).

## Main definitions

- `elimAction`: action of a prefix morphism `φ : [[S]] ⟶ [[P]]` on a continuation `[[P ++ Δ]] ⟶ Y`.
- `elimUnitHom`, `elimPairHom`, `elimBoxHom`: prefix morphisms for `letUnit`, `letPair`, `letBox`.
- `ElimShiftCompat`: shift-compatibility witness for commuting an eliminator through a shift.

## Main results

- `interp_letUnit_eq_elimAction`, `interp_letPair_eq_elimAction`, `interp_letBox_eq_elimAction`,
  `interp_mkLetPair_eq_elimAction`, `interp_mkLetBox_eq_elimAction`.
- `elimShiftCompat_unit`, `elimShiftCompat_pair`, `elimShiftCompat_box`.
- `elimAction_pair_l`, `elimAction_pair_r`, `elimAction_box`, `elimAction_gate`,
  `elimAction_elim_l`, `elimAction_elim_r`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Unified eliminator action -/

/-- Apply a prefix morphism `φ : [[S]] ⟶ [[P]]` to a continuation `k : [[P ++ Δ]] ⟶ Y`. -/
@[expose] def elimAction (M : ChipModel.{u, w₁, w₂} chip) {S P Δ : Ctx chip} {Y : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P) (k : interpCtx M (P ++ Δ) ⟶ Y) :
    interpCtx M (S ++ Δ) ⟶ Y :=
  (interpCtxAppendIso M S Δ).hom ≫ (φ ▷ interpCtx M Δ) ≫ (interpCtxAppendIso M P Δ).inv ≫ k

lemma elimAction_eq (M : ChipModel.{u, w₁, w₂} chip) {S P Δ : Ctx chip} {Y : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P) (k : interpCtx M (P ++ Δ) ⟶ Y) :
    elimAction M φ k =
      (interpCtxAppendIso M S Δ).hom ≫ (φ ▷ interpCtx M Δ) ≫
        (interpCtxAppendIso M P Δ).inv ≫ k := rfl

lemma elimAction_comp (M : ChipModel.{u, w₁, w₂} chip) {S P Δ : Ctx chip} {Y Z : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P) (k : interpCtx M (P ++ Δ) ⟶ Y) (g : Y ⟶ Z) :
    elimAction M φ (k ≫ g) = elimAction M φ k ≫ g := by
  simp only [elimAction, Category.assoc]

/-- Prefix morphism `[[d + Γ]] ⟶ [[]]` for `letUnit`. -/
@[expose] noncomputable def elimUnitHom (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} (d : ℤ) (hs : HasType chip Γ s .unit) :
    interpCtx M (shiftCtx d Γ) ⟶ interpCtx M [] :=
  (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫ Functor.OplaxMonoidal.η (M.act d)

lemma elimUnitHom_eq (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} (d : ℤ) (hs : HasType chip Γ s .unit) :
    elimUnitHom M d hs =
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫
        Functor.OplaxMonoidal.η (M.act d) := rfl

/-- Prefix morphism `[[d + Γ]] ⟶ [[(x, d, A), (y, d, B)]]` for `letPair`. -/
@[expose] noncomputable def elimPairHom (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} {A B : Ty chip} (d : ℤ) (x y : Var) (hs : HasType chip Γ s (.tensor A B)) :
    interpCtx M (shiftCtx d Γ) ⟶ interpCtx M [(x, d, A), (y, d, B)] :=
  (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫
    Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ≫
    ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv)

lemma elimPairHom_eq (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} {A B : Ty chip} (d : ℤ) (x y : Var) (hs : HasType chip Γ s (.tensor A B)) :
    elimPairHom M d x y hs =
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs) ≫
        Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ≫
        ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv) := rfl

/-- Prefix morphism `[[(e - d) + Γ]] ⟶ [[(z, e, A)]]` for `letBox`. -/
@[expose] noncomputable def elimBoxHom (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} {A : Ty chip} (d e : ℤ) (z : Var) (hs : HasType chip Γ s (.box d A)) :
    interpCtx M (shiftCtx (e - d) Γ) ⟶ interpCtx M [(z, e, A)] :=
  (ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interp M hs) ≫
    (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) ≫
    (ρ_ ((M.act e).obj (interpTy M A))).inv

lemma elimBoxHom_eq (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} {A : Ty chip} (d e : ℤ) (z : Var) (hs : HasType chip Γ s (.box d A)) :
    elimBoxHom M d e z hs =
      (ctxShiftIso M (e - d) Γ).hom ≫ (M.act (e - d)).map (interp M hs) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) ≫
        (ρ_ ((M.act e).obj (interpTy M A))).inv := rfl

lemma interpCtxAppendIso_pair_inv (M : ChipModel.{u, w₁, w₂} chip)
    (x y : Var) (d : ℤ) (A B : Ty chip) (Δ : Ctx chip) :
    (((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv) ▷ interpCtx M Δ) ≫
      (interpCtxAppendIso M [(x, d, A), (y, d, B)] Δ).inv =
    (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Δ)).hom := by
  have hinv : (interpCtxAppendIso M [(x, d, A), (y, d, B)] Δ).inv =
      (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B) ⊗ 𝟙_ M.Obj)
        (interpCtx M Δ)).hom ≫
      ((M.act d).obj (interpTy M A) ◁ (interpCtxAppendIso M [(y, d, B)] Δ).inv) := by
    apply (cancel_epi (interpCtxAppendIso M [(x, d, A), (y, d, B)] Δ).hom).mp
    rw [Iso.hom_inv_id, interpCtxAppendIso_cons_hom]
    dsimp only [interpEntry_mk, interpCtx_nil, interpCtx_cons]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
    rfl
  rw [hinv, ← Category.assoc, MonoidalCategory.associator_naturality_middle,
    interpCtxAppendIso_singleton_inv, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

lemma interp_letUnit_eq_elimAction (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A : Ty chip} (d : ℤ)
    (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (h : HasType chip (shiftCtx d Γ ++ Δ) (.letUnit s t) A) :
    interp M h = elimAction M (elimUnitHom M d hs) (interp M ht) := by
  rw [interp_letUnit M d hs ht hv h, elimAction, elimUnitHom]
  have hinv : (interpCtxAppendIso M [] Δ).inv = (λ_ (interpCtx M Δ)).hom := by
    apply (cancel_epi (interpCtxAppendIso M [] Δ).hom).mp
    rw [Iso.hom_inv_id, interpCtxAppendIso_nil_hom, Iso.inv_hom_id]
  rw [hinv]

lemma interp_letPair_eq_elimAction (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y) (hx : x ∉ Term.fvSet t) (hy : y ∉ Term.fvSet t)
    (hxΔ : x ∉ ctxVars Δ) (hyΔ : y ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) (Term.open2 t (.fvar x) (.fvar y)) C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (h : HasType chip (shiftCtx d Γ ++ Δ) (.letPair s t) C) :
    interp M h = elimAction M (elimPairHom M d x y hs) (interp M ht) := by
  rw [interp_letPair M d x y hxy hx hy hxΔ hyΔ hs ht hv h, elimAction, elimPairHom]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (_ ▷ interpCtx M Δ) (interpCtxAppendIso M [(x, d, A), (y, d, B)] Δ).inv,
    interpCtxAppendIso_pair_inv]

lemma interp_letBox_eq_elimAction (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var) (hx : x ∉ Term.fvSet t) (hxΔ : x ∉ ctxVars Δ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) (Term.open1 t (.fvar x)) B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ))
    (h : HasType chip (shiftCtx (e - d) Γ ++ Δ) (.letBox d s t) B) :
    interp M h = elimAction M (elimBoxHom M d e x hs) (interp M ht) := by
  rw [interp_letBox M d e x hx hxΔ hs ht hv h, elimAction, elimBoxHom]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (_ ▷ interpCtx M Δ) (interpCtxAppendIso M [(x, e, A)] Δ).inv,
    interpCtxAppendIso_singleton_inv, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

lemma interp_mkLetPair_eq_elimAction (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (h : HasType chip (shiftCtx d Γ ++ Δ) (Term.mkLetPair x y s t) C) :
    interp M h = elimAction M (elimPairHom M d x y hs) (interp M ht) := by
  let body := Term.closeRec 1 y (Term.closeRec 0 x t)
  have hx : x ∉ Term.fvSet body := fun hmem ↦
    Term.notMem_fvSet_closeRec 0 x t (Term.fvSet_closeRec_subset 1 y _ hmem)
  have hy : y ∉ Term.fvSet body := Term.notMem_fvSet_closeRec 1 y _
  have hv_t := ht.ctxValid
  have hxΔ : x ∉ ctxVars Δ := by
    have h1 := (ctxValid_cons_iff.mp hv_t).1
    exact fun hmem ↦ h1 (by simp [ctxVars_cons, hmem])
  have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_t).2).1
  have hopen : Term.open2 body (.fvar x) (.fvar y) = t :=
    Term.open2_close2_self (ht.elim fun D ↦ D.lc)
  have ht' : HasType chip ((x, d, A) :: (y, d, B) :: Δ)
      (Term.open2 body (.fvar x) (.fvar y)) C := hopen.symm ▸ ht
  have h1 := interp_letPair_eq_elimAction M d x y hxy hx hy hxΔ hyΔ hs ht' hv h
  rw [interp_cast M rfl hopen.symm ht ht', eqToHom_refl, Category.id_comp] at h1
  exact h1

lemma interp_mkLetBox_eq_elimAction (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx (e - d) Γ ++ Δ))
    (h : HasType chip (shiftCtx (e - d) Γ ++ Δ) (Term.mkLetBox d x s t) B) :
    interp M h = elimAction M (elimBoxHom M d e x hs) (interp M ht) := by
  let body := Term.closeRec 0 x t
  have hx : x ∉ Term.fvSet body := Term.notMem_fvSet_closeRec 0 x t
  have hxΔ : x ∉ ctxVars Δ := (ctxValid_cons_iff.mp ht.ctxValid).1
  have hopen : Term.open1 body (.fvar x) = t :=
    Term.openRec_closeRec_self (ht.elim fun D ↦ D.lc)
  have ht' : HasType chip ((x, e, A) :: Δ) (Term.open1 body (.fvar x)) B :=
    hopen.symm ▸ ht
  have h1 := interp_letBox_eq_elimAction M d e x hx hxΔ hs ht' hv h
  rw [interp_cast M rfl hopen.symm ht ht', eqToHom_refl, Category.id_comp] at h1
  exact h1

/-! ### Shift compatibility for all three eliminators -/

/-- Compatibility of a prefix morphism `φ : [[S]] ⟶ [[P]]` with shifting by `f : ℤ`. -/
def ElimShiftCompat (M : ChipModel.{u, w₁, w₂} chip) (f : ℤ)
    {S S' P P' : Ctx chip} (hS : S' = shiftCtx f S) (hP : P' = shiftCtx f P)
    (φ : interpCtx M S ⟶ interpCtx M P)
    (φ' : interpCtx M S' ⟶ interpCtx M P') : Prop :=
  eqToHom (congrArg (interpCtx M) hS) ≫ (ctxShiftIso M f S).hom ≫ (M.act f).map φ =
    φ' ≫ eqToHom (congrArg (interpCtx M) hP) ≫ (ctxShiftIso M f P).hom

private lemma ctxShiftIso_singleton_hom (M : ChipModel.{u, w₁, w₂} chip)
    (f c : ℤ) (z : Var) (A : Ty chip) :
    eqToHom (show interpCtx M [(z, f + c, A)] = interpCtx M (shiftCtx f [(z, c, A)]) from by
        simp [shiftCtx]) ≫
      (ctxShiftIso M f [(z, c, A)]).hom =
    ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ Functor.LaxMonoidal.ε (M.act f)) ≫
      Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A)) (𝟙_ M.Obj) := by
  change 𝟙 _ ≫ (ctxShiftIso M f [(z, c, A)]).hom = _
  rw [Category.id_comp, ctxShiftIso_cons_hom, ctxShiftIso_nil_hom]
  rfl

private lemma ctxShiftIso_pair_hom (M : ChipModel.{u, w₁, w₂} chip)
    (f c : ℤ) (x y : Var) (A B : Ty chip) :
    eqToHom (show interpCtx M [(x, f + c, A), (y, f + c, B)] =
        interpCtx M (shiftCtx f [(x, c, A), (y, c, B)]) from by simp [shiftCtx]) ≫
      (ctxShiftIso M f [(x, c, A), (y, c, B)]).hom =
    ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ
        (eqToHom (show interpCtx M [(y, f + c, B)] = interpCtx M (shiftCtx f [(y, c, B)])
          from by simp [shiftCtx]) ≫ (ctxShiftIso M f [(y, c, B)]).hom)) ≫
      Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A))
        (interpCtx M [(y, c, B)]) := by
  change 𝟙 _ ≫ (ctxShiftIso M f [(x, c, A), (y, c, B)]).hom =
    ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ (𝟙 _ ≫ (ctxShiftIso M f [(y, c, B)]).hom)) ≫ _
  rw [Category.id_comp, Category.id_comp, ctxShiftIso_cons_hom]

private lemma ctxShiftIso_singleton_rightUnitor (M : ChipModel.{u, w₁, w₂} chip)
    (f c : ℤ) (z : Var) (A : Ty chip) :
    (ρ_ ((M.act (f + c)).obj (interpTy M A))).inv ≫
      eqToHom (show interpCtx M [(z, f + c, A)] = interpCtx M (shiftCtx f [(z, c, A)]) from by
        simp [shiftCtx]) ≫
      (ctxShiftIso M f [(z, c, A)]).hom =
    (M.actMul f c).inv.app (interpTy M A) ≫
      (M.act f).map (ρ_ ((M.act c).obj (interpTy M A))).inv := by
  have hru := Functor.LaxMonoidal.right_unitality (M.act f) ((M.act c).obj (interpTy M A))
  have hru' : (ρ_ ((M.act f).obj ((M.act c).obj (interpTy M A)))).inv ≫
      ((M.act f).obj ((M.act c).obj (interpTy M A)) ◁ Functor.LaxMonoidal.ε (M.act f)) ≫
      Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A)) (𝟙_ M.Obj) =
      (M.act f).map (ρ_ ((M.act c).obj (interpTy M A))).inv := by
    have h := congrArg (fun g ↦
      (ρ_ ((M.act f).obj ((M.act c).obj (interpTy M A)))).inv ≫ g ≫
        (M.act f).map (ρ_ ((M.act c).obj (interpTy M A))).inv) hru
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← (M.act f).map_comp, Iso.hom_inv_id,
      (M.act f).map_id, Category.comp_id] at h
    exact h.symm
  rw [ctxShiftIso_singleton_hom M f c z A, ← Category.assoc]
  have hsplit : ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ Functor.LaxMonoidal.ε (M.act f)) =
      ((M.actMul f c).inv.app (interpTy M A) ▷ 𝟙_ M.Obj) ≫
      ((M.act f).obj ((M.act c).obj (interpTy M A)) ◁ Functor.LaxMonoidal.ε (M.act f)) := by
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom]
    simp only [Functor.comp_obj, Category.comp_id, Category.id_comp]
  rw [hsplit, ← Category.assoc (ρ_ _).inv, ← MonoidalCategory.rightUnitor_inv_naturality,
    Category.assoc, Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [hru']

lemma elimShiftCompat_unit (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip} {s : Term chip}
    (f c : ℤ) (hs : HasType chip Γ s .unit) :
    ElimShiftCompat M f (shiftCtx_add f c Γ).symm (shiftCtx_nil f).symm
      (elimUnitHom M c hs) (elimUnitHom M (f + c) hs) := by
  unfold ElimShiftCompat elimUnitHom
  have hnat : (M.act f).map ((M.act c).map (interp M hs)) =
      (M.actMul f c).hom.app (interpCtx M Γ) ≫ (M.act (f + c)).map (interp M hs) ≫
        (M.actMul f c).inv.app (𝟙_ M.Obj) := by
    apply (cancel_mono ((M.actMul f c).hom.app (𝟙_ M.Obj))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (M.actMul f c).hom.naturality (interp M hs)
  have hη : (M.actMul f c).inv.app (𝟙_ M.Obj) ≫
      (M.act f).map (Functor.OplaxMonoidal.η (M.act c)) =
      Functor.OplaxMonoidal.η (M.act (f + c)) ≫ Functor.LaxMonoidal.ε (M.act f) := by
    apply (cancel_mono (Functor.OplaxMonoidal.η (M.act f))).mp
    rw [Category.assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]
    exact M.actMul_inv_unit f c
  have hNil : eqToHom (congrArg (interpCtx M) (shiftCtx_nil f).symm) ≫
      (ctxShiftIso M f []).hom = Functor.LaxMonoidal.ε (M.act f) := by
    change 𝟙 _ ≫ (ctxShiftIso M f []).hom = _
    rw [Category.id_comp, ctxShiftIso_nil_hom]
  rw [(M.act f).map_comp, (M.act f).map_comp, hnat, hNil]
  calc eqToHom (congrArg (interpCtx M) (shiftCtx_add f c Γ).symm) ≫
        (ctxShiftIso M f (shiftCtx c Γ)).hom ≫
        (M.act f).map (ctxShiftIso M c Γ).hom ≫
        ((M.actMul f c).hom.app (interpCtx M Γ) ≫ (M.act (f + c)).map (interp M hs) ≫
          (M.actMul f c).inv.app (𝟙_ M.Obj)) ≫
        (M.act f).map (Functor.OplaxMonoidal.η (M.act c))
      = (eqToHom (congrArg (interpCtx M) (shiftCtx_add f c Γ).symm) ≫
          (ctxShiftIso M f (shiftCtx c Γ)).hom ≫
          (M.act f).map (ctxShiftIso M c Γ).hom ≫
          (M.actMul f c).hom.app (interpCtx M Γ)) ≫
        (M.act (f + c)).map (interp M hs) ≫
        ((M.actMul f c).inv.app (𝟙_ M.Obj) ≫
          (M.act f).map (Functor.OplaxMonoidal.η (M.act c))) := by
        simp only [Category.assoc]
    _ = ((ctxShiftIso M (f + c) Γ).hom ≫ (M.act (f + c)).map (interp M hs) ≫
          Functor.OplaxMonoidal.η (M.act (f + c))) ≫ Functor.LaxMonoidal.ε (M.act f) := by
        rw [ctxShiftIso_add, hη]; simp only [Category.assoc]

lemma elimShiftCompat_pair (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip} {s : Term chip}
    {A B : Ty chip} (f c : ℤ) (x y : Var) (hs : HasType chip Γ s (.tensor A B)) :
    ElimShiftCompat M f (shiftCtx_add f c Γ).symm
      (show [(x, f + c, A), (y, f + c, B)] = shiftCtx f [(x, c, A), (y, c, B)] by
        simp [shiftCtx])
      (elimPairHom M c x y hs) (elimPairHom M (f + c) x y hs) := by
  unfold ElimShiftCompat elimPairHom
  have hnat : (M.act f).map ((M.act c).map (interp M hs)) =
      (M.actMul f c).hom.app (interpCtx M Γ) ≫ (M.act (f + c)).map (interp M hs) ≫
        (M.actMul f c).inv.app (interpTy M A ⊗ interpTy M B) := by
    apply (cancel_mono ((M.actMul f c).hom.app (interpTy M A ⊗ interpTy M B))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (M.actMul f c).hom.naturality (interp M hs)
  have hPairShift : ((M.act (f + c)).obj (interpTy M A) ◁
        (ρ_ ((M.act (f + c)).obj (interpTy M B))).inv) ≫
      eqToHom (show interpCtx M [(x, f + c, A), (y, f + c, B)] =
        interpCtx M (shiftCtx f [(x, c, A), (y, c, B)]) from by simp) ≫
      (ctxShiftIso M f [(x, c, A), (y, c, B)]).hom =
      ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ (M.actMul f c).inv.app (interpTy M B)) ≫
      Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A))
        ((M.act c).obj (interpTy M B)) ≫
      (M.act f).map ((M.act c).obj (interpTy M A) ◁
        (ρ_ ((M.act c).obj (interpTy M B))).inv) := by
    have h1 := ctxShiftIso_singleton_rightUnitor M f c y B
    rw [ctxShiftIso_pair_hom M f c x y A B, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp, h1]
    have hsep : ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ
          ((M.actMul f c).inv.app (interpTy M B) ≫
            (M.act f).map (ρ_ ((M.act c).obj (interpTy M B))).inv)) =
        ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ (M.actMul f c).inv.app (interpTy M B)) ≫
        ((M.act f).obj ((M.act c).obj (interpTy M A)) ◁
          (M.act f).map (ρ_ ((M.act c).obj (interpTy M B))).inv) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom]
      simp only [Functor.comp_obj, Category.comp_id]
    rw [hsep, Category.assoc, Functor.LaxMonoidal.μ_natural_right]
  have hδ : (M.actMul f c).inv.app (interpTy M A ⊗ interpTy M B) ≫
      (M.act f).map (Functor.OplaxMonoidal.δ (M.act c) (interpTy M A) (interpTy M B)) =
      Functor.OplaxMonoidal.δ (M.act (f + c)) (interpTy M A) (interpTy M B) ≫
      ((M.actMul f c).inv.app (interpTy M A) ⊗ₘ (M.actMul f c).inv.app (interpTy M B)) ≫
      Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A))
        ((M.act c).obj (interpTy M B)) := by
    have h := M.actMul_inv_tensor f c (interpTy M A) (interpTy M B)
    have h' := congrArg (· ≫ Functor.LaxMonoidal.μ (M.act f) ((M.act c).obj (interpTy M A))
      ((M.act c).obj (interpTy M B))) h
    simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] at h'
    exact h'
  rw [(M.act f).map_comp, (M.act f).map_comp, (M.act f).map_comp, hnat]
  calc eqToHom (congrArg (interpCtx M) (shiftCtx_add f c Γ).symm) ≫
        (ctxShiftIso M f (shiftCtx c Γ)).hom ≫
        (M.act f).map (ctxShiftIso M c Γ).hom ≫
        ((M.actMul f c).hom.app (interpCtx M Γ) ≫ (M.act (f + c)).map (interp M hs) ≫
          (M.actMul f c).inv.app (interpTy M A ⊗ interpTy M B)) ≫
        (M.act f).map (Functor.OplaxMonoidal.δ (M.act c) (interpTy M A) (interpTy M B)) ≫
        (M.act f).map ((M.act c).obj (interpTy M A) ◁
          (ρ_ ((M.act c).obj (interpTy M B))).inv)
      = (eqToHom (congrArg (interpCtx M) (shiftCtx_add f c Γ).symm) ≫
          (ctxShiftIso M f (shiftCtx c Γ)).hom ≫
          (M.act f).map (ctxShiftIso M c Γ).hom ≫
          (M.actMul f c).hom.app (interpCtx M Γ)) ≫
        (M.act (f + c)).map (interp M hs) ≫
        ((M.actMul f c).inv.app (interpTy M A ⊗ interpTy M B) ≫
          (M.act f).map (Functor.OplaxMonoidal.δ (M.act c) (interpTy M A) (interpTy M B))) ≫
        (M.act f).map ((M.act c).obj (interpTy M A) ◁
          (ρ_ ((M.act c).obj (interpTy M B))).inv) := by
        simp only [Category.assoc]
    _ = ((ctxShiftIso M (f + c) Γ).hom ≫ (M.act (f + c)).map (interp M hs) ≫
          Functor.OplaxMonoidal.δ (M.act (f + c)) (interpTy M A) (interpTy M B) ≫
          ((M.act (f + c)).obj (interpTy M A) ◁
            (ρ_ ((M.act (f + c)).obj (interpTy M B))).inv)) ≫
        eqToHom (show interpCtx M [(x, f + c, A), (y, f + c, B)] =
          interpCtx M (shiftCtx f [(x, c, A), (y, c, B)]) from by simp) ≫
        (ctxShiftIso M f [(x, c, A), (y, c, B)]).hom := by
        rw [ctxShiftIso_add, hδ]
        simp only [Category.assoc]
        congr 1; congr 1; congr 1
        rw [← hPairShift]

lemma elimShiftCompat_box (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip} {s : Term chip}
    {A : Ty chip} (f d c : ℤ) (z : Var) (hs : HasType chip Γ s (.box d A)) :
    ElimShiftCompat M f
      (by rw [shiftCtx_add, add_sub_assoc] :
        shiftCtx (f + c - d) Γ = shiftCtx f (shiftCtx (c - d) Γ))
      (show [(z, f + c, A)] = shiftCtx f [(z, c, A)] by simp [shiftCtx])
      (elimBoxHom M d c z hs) (elimBoxHom M d (f + c) z hs) := by
  unfold ElimShiftCompat elimBoxHom
  have hsub : f + (c - d) = f + c - d := (add_sub_assoc f c d).symm
  have hShift : eqToHom (show interpCtx M (shiftCtx (f + c - d) Γ) =
        interpCtx M (shiftCtx f (shiftCtx (c - d) Γ)) from by rw [shiftCtx_add, add_sub_assoc]) ≫
      (ctxShiftIso M f (shiftCtx (c - d) Γ)).hom ≫
      (M.act f).map (ctxShiftIso M (c - d) Γ).hom ≫
      (M.actMulEq hsub).hom.app (interpCtx M Γ) =
      (ctxShiftIso M (f + c - d) Γ).hom := by
    have h1 := ctxShiftIso_add M f (c - d) Γ
    have hGen : ∀ (k : ℤ) (hk : f + (c - d) = k),
        eqToHom (show interpCtx M (shiftCtx k Γ) =
            interpCtx M (shiftCtx f (shiftCtx (c - d) Γ)) from by rw [← hk, shiftCtx_add]) ≫
          (ctxShiftIso M f (shiftCtx (c - d) Γ)).hom ≫
          (M.act f).map (ctxShiftIso M (c - d) Γ).hom ≫
          (M.actMulEq hk).hom.app (interpCtx M Γ) =
        (ctxShiftIso M k Γ).hom := by
      rintro _ rfl
      rw [M.actMulEq_rfl]; exact h1
    exact hGen (f + c - d) hsub
  have hnat : (M.act f).map ((M.act (c - d)).map (interp M hs)) =
      (M.actMulEq hsub).hom.app (interpCtx M Γ) ≫
      (M.act (f + c - d)).map (interp M hs) ≫
      (M.actMulEq hsub).inv.app ((M.act d).obj (interpTy M A)) := by
    apply (cancel_mono ((M.actMulEq hsub).hom.app ((M.act d).obj (interpTy M A)))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact (M.actMulEq hsub).hom.naturality (interp M hs)
  have hassoc : (M.actMulEq hsub).inv.app ((M.act d).obj (interpTy M A)) ≫
      (M.act f).map ((M.actMulEq (sub_add_cancel c d)).hom.app (interpTy M A)) =
      (M.actMulEq (sub_add_cancel (f + c) d)).hom.app (interpTy M A) ≫
      (M.actMul f c).inv.app (interpTy M A) := by
    apply (cancel_mono ((M.actMul f c).hom.app (interpTy M A))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have h := M.actMulEq_assoc hsub (sub_add_cancel c d) rfl (sub_add_cancel (f + c) d)
      (interpTy M A)
    rw [M.actMulEq_rfl] at h
    have h' := congrArg (fun g ↦ (M.actMulEq hsub).inv.app ((M.act d).obj (interpTy M A)) ≫ g) h
    rw [← Category.assoc ((M.actMulEq hsub).inv.app _),
      ← Category.assoc ((M.actMulEq hsub).inv.app _),
      Iso.inv_hom_id_app, Category.id_comp, Category.assoc] at h'
    exact h'
  have hSing := ctxShiftIso_singleton_rightUnitor M f c z A
  rw [(M.act f).map_comp, (M.act f).map_comp, (M.act f).map_comp, hnat]
  calc eqToHom _ ≫ (ctxShiftIso M f (shiftCtx (c - d) Γ)).hom ≫
        (M.act f).map (ctxShiftIso M (c - d) Γ).hom ≫
        ((M.actMulEq hsub).hom.app (interpCtx M Γ) ≫
          (M.act (f + c - d)).map (interp M hs) ≫
          (M.actMulEq hsub).inv.app ((M.act d).obj (interpTy M A))) ≫
        (M.act f).map ((M.actMulEq (sub_add_cancel c d)).hom.app (interpTy M A)) ≫
        (M.act f).map (ρ_ ((M.act c).obj (interpTy M A))).inv
      = (eqToHom _ ≫ (ctxShiftIso M f (shiftCtx (c - d) Γ)).hom ≫
          (M.act f).map (ctxShiftIso M (c - d) Γ).hom ≫
          (M.actMulEq hsub).hom.app (interpCtx M Γ)) ≫
        (M.act (f + c - d)).map (interp M hs) ≫
        ((M.actMulEq hsub).inv.app ((M.act d).obj (interpTy M A)) ≫
          (M.act f).map ((M.actMulEq (sub_add_cancel c d)).hom.app (interpTy M A))) ≫
        (M.act f).map (ρ_ ((M.act c).obj (interpTy M A))).inv := by
        simp only [Category.assoc]
    _ = ((ctxShiftIso M (f + c - d) Γ).hom ≫ (M.act (f + c - d)).map (interp M hs) ≫
          (M.actMulEq (sub_add_cancel (f + c) d)).hom.app (interpTy M A) ≫
          (ρ_ ((M.act (f + c)).obj (interpTy M A))).inv) ≫
        eqToHom (show interpCtx M [(z, f + c, A)] = interpCtx M (shiftCtx f [(z, c, A)]) from by
          simp) ≫
        (ctxShiftIso M f [(z, c, A)]).hom := by
        rw [hShift, hassoc]
        simp only [Category.assoc]
        congr 1; congr 1; congr 1
        rw [← hSing]

/-! ### Six generic commuting conversion lemmas -/

/-- Generic Commuting Lemma 1: commuting an eliminator into the left factor of `pair`. -/
lemma elimAction_pair_l (M : ChipModel.{u, w₁, w₂} chip)
    {S P Δ Θ : Ctx chip} {A B : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P)
    (k₁ : interpCtx M (P ++ Δ) ⟶ A) (k₂ : interpCtx M Θ ⟶ B) :
    eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
      elimAction M φ (eqToHom (congrArg (interpCtx M) (List.append_assoc P Δ Θ).symm) ≫
        (interpCtxAppendIso M (P ++ Δ) Θ).hom ≫ (k₁ ⊗ₘ k₂)) =
    (interpCtxAppendIso M (S ++ Δ) Θ).hom ≫ (elimAction M φ k₁ ⊗ₘ k₂) := by
  have hassS : (interpCtxAppendIso M (S ++ Δ) Θ).hom ≫
      ((interpCtxAppendIso M S Δ).hom ▷ interpCtx M Θ) =
      eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
      (interpCtxAppendIso M S (Δ ++ Θ)).hom ≫
      (interpCtx M S ◁ (interpCtxAppendIso M Δ Θ).hom) ≫
      (α_ (interpCtx M S) (interpCtx M Δ) (interpCtx M Θ)).inv := by
    have h := congrArg (· ≫ (α_ (interpCtx M S) (interpCtx M Δ) (interpCtx M Θ)).inv)
      (interpCtxAppendIso_assoc M S Δ Θ)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
    exact h.symm
  have hassP : (interpCtxAppendIso M P (Δ ++ Θ)).inv ≫
      eqToHom (congrArg (interpCtx M) (List.append_assoc P Δ Θ).symm) ≫
      (interpCtxAppendIso M (P ++ Δ) Θ).hom =
      (interpCtx M P ◁ (interpCtxAppendIso M Δ Θ).hom) ≫
      (α_ (interpCtx M P) (interpCtx M Δ) (interpCtx M Θ)).inv ≫
      ((interpCtxAppendIso M P Δ).inv ▷ interpCtx M Θ) := by
    have h := congrArg (fun f ↦
      (interpCtxAppendIso M P (Δ ++ Θ)).inv ≫
      eqToHom (congrArg (interpCtx M) (List.append_assoc P Δ Θ).symm) ≫ f ≫
      (α_ (interpCtx M P) (interpCtx M Δ) (interpCtx M Θ)).inv ≫
      ((interpCtxAppendIso M P Δ).inv ▷ interpCtx M Θ))
      (interpCtxAppendIso_assoc M P Δ Θ)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id] at h
    exact h.symm
  have hSwap : (φ ▷ interpCtx M (Δ ++ Θ)) ≫ (interpCtx M P ◁ (interpCtxAppendIso M Δ Θ).hom) =
      (interpCtx M S ◁ (interpCtxAppendIso M Δ Θ).hom) ≫ (φ ▷ (interpCtx M Δ ⊗ interpCtx M Θ)) := by
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  simp only [elimAction]
  have hRHS : (interpCtxAppendIso M (S ++ Δ) Θ).hom ≫
      (((interpCtxAppendIso M S Δ).hom ≫ (φ ▷ interpCtx M Δ) ≫
        (interpCtxAppendIso M P Δ).inv ≫ k₁) ⊗ₘ k₂) =
      ((interpCtxAppendIso M (S ++ Δ) Θ).hom ≫ ((interpCtxAppendIso M S Δ).hom ▷ interpCtx M Θ)) ≫
      ((φ ▷ interpCtx M Δ) ▷ interpCtx M Θ) ≫
      ((interpCtxAppendIso M P Δ).inv ▷ interpCtx M Θ) ≫ (k₁ ⊗ₘ k₂) := by
    simp only [Category.assoc]
    congr 1
    rw [← tensorHom_id ((interpCtxAppendIso M P Δ).inv), tensorHom_comp_tensorHom,
      ← tensorHom_id (φ ▷ interpCtx M Δ), tensorHom_comp_tensorHom,
      ← tensorHom_id (interpCtxAppendIso M S Δ).hom, tensorHom_comp_tensorHom]
    simp only [Category.id_comp]
  rw [hRHS, hassS]
  simp only [Category.assoc]
  congr 1; congr 1
  rw [← Category.assoc (interpCtxAppendIso M P (Δ ++ Θ)).inv,
    ← Category.assoc ((interpCtxAppendIso M P (Δ ++ Θ)).inv ≫ _),
    Category.assoc (interpCtxAppendIso M P (Δ ++ Θ)).inv, hassP]
  simp only [Category.assoc]
  rw [← Category.assoc (φ ▷ _), hSwap, Category.assoc,
    ← Category.assoc (φ ▷ _), MonoidalCategory.associator_inv_naturality_left,
    Category.assoc]

/-- Generic Commuting Lemma 2: commuting an eliminator into the right factor of `pair`. -/
lemma elimAction_pair_r (M : ChipModel.{u, w₁, w₂} chip)
    {S P Δ Θ : Ctx chip} {A B : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P)
    (k₁ : interpCtx M Δ ⟶ A) (k₂ : interpCtx M (P ++ Θ) ⟶ B)
    (hndS : (S ++ Δ ++ Θ).Nodup) (hndP : (P ++ Δ ++ Θ).Nodup)
    (hpS : (S ++ Δ ++ Θ).Perm (Δ ++ (S ++ Θ)))
    (hpP : (P ++ (Δ ++ Θ)).Perm (Δ ++ (P ++ Θ))) :
    eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
      elimAction M φ ((ctxPermIso M hpP).hom ≫
        (interpCtxAppendIso M Δ (P ++ Θ)).hom ≫ (k₁ ⊗ₘ k₂)) =
    (ctxPermIso M hpS).hom ≫ (interpCtxAppendIso M Δ (S ++ Θ)).hom ≫ (k₁ ⊗ₘ elimAction M φ k₂) := by
  have hswS := ctxPermIso_swap_prefix M S Δ Θ hndS
  have hswP := ctxPermIso_swap_prefix M P Δ Θ hndP
  have hS_eq : (ctxPermIso M hpS).hom ≫ (interpCtxAppendIso M Δ (S ++ Θ)).hom ≫
      (interpCtx M Δ ◁ (interpCtxAppendIso M S Θ).hom) =
      eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
      (interpCtxAppendIso M S (Δ ++ Θ)).hom ≫
      (interpCtx M S ◁ (interpCtxAppendIso M Δ Θ).hom) ≫
      (swapHeadIso (interpCtx M S) (interpCtx M Δ) (interpCtx M Θ)).hom := by
    rw [ctxPermIso_congr M (List.append_assoc S Δ Θ) rfl (hp := hpS), Category.assoc,
      eqToHom_refl, Category.comp_id, hswS]
  have hP_eq : (interpCtxAppendIso M P (Δ ++ Θ)).inv ≫ (ctxPermIso M hpP).hom ≫
      (interpCtxAppendIso M Δ (P ++ Θ)).hom =
      (interpCtx M P ◁ (interpCtxAppendIso M Δ Θ).hom) ≫
      (swapHeadIso (interpCtx M P) (interpCtx M Δ) (interpCtx M Θ)).hom ≫
      (interpCtx M Δ ◁ (interpCtxAppendIso M P Θ).inv) := by
    apply (cancel_mono (interpCtx M Δ ◁ (interpCtxAppendIso M P Θ).hom)).mp
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    have h := congrArg ((interpCtxAppendIso M P (Δ ++ Θ)).inv ≫ ·) hswP
    simp only [Iso.inv_hom_id_assoc] at h
    exact h
  have hSwap : (φ ▷ interpCtx M (Δ ++ Θ)) ≫ (interpCtx M P ◁ (interpCtxAppendIso M Δ Θ).hom) =
      (interpCtx M S ◁ (interpCtxAppendIso M Δ Θ).hom) ≫ (φ ▷ (interpCtx M Δ ⊗ interpCtx M Θ)) := by
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have hNat : (swapHeadIso (interpCtx M S) (interpCtx M Δ) (interpCtx M Θ)).hom ≫
      (interpCtx M Δ ◁ (φ ▷ interpCtx M Θ)) =
      (φ ▷ (interpCtx M Δ ⊗ interpCtx M Θ)) ≫
      (swapHeadIso (interpCtx M P) (interpCtx M Δ) (interpCtx M Θ)).hom := by
    have h := swapHeadIso_natural (Z := interpCtx M Θ) φ (𝟙 (interpCtx M Δ)) (𝟙 (interpCtx M Θ))
    rw [id_tensorHom_id, tensorHom_id, tensorHom_id, id_tensorHom] at h
    exact h.symm
  simp only [elimAction]
  have hRHS : (ctxPermIso M hpS).hom ≫ (interpCtxAppendIso M Δ (S ++ Θ)).hom ≫
      (k₁ ⊗ₘ ((interpCtxAppendIso M S Θ).hom ≫ (φ ▷ interpCtx M Θ) ≫
        (interpCtxAppendIso M P Θ).inv ≫ k₂)) =
      ((ctxPermIso M hpS).hom ≫ (interpCtxAppendIso M Δ (S ++ Θ)).hom ≫
        (interpCtx M Δ ◁ (interpCtxAppendIso M S Θ).hom)) ≫
      (interpCtx M Δ ◁ (φ ▷ interpCtx M Θ)) ≫
      (interpCtx M Δ ◁ (interpCtxAppendIso M P Θ).inv) ≫ (k₁ ⊗ₘ k₂) := by
    simp only [Category.assoc]
    congr 1; congr 1
    rw [← id_tensorHom (interpCtx M Δ) (interpCtxAppendIso M P Θ).inv, tensorHom_comp_tensorHom,
      ← id_tensorHom (interpCtx M Δ) (φ ▷ interpCtx M Θ), tensorHom_comp_tensorHom,
      ← id_tensorHom (interpCtx M Δ) (interpCtxAppendIso M S Θ).hom, tensorHom_comp_tensorHom]
    simp only [Category.id_comp]
  rw [hRHS, hS_eq]
  simp only [Category.assoc]
  congr 1; congr 1
  rw [← Category.assoc (interpCtxAppendIso M P (Δ ++ Θ)).inv,
    ← Category.assoc ((interpCtxAppendIso M P (Δ ++ Θ)).inv ≫ _),
    Category.assoc (interpCtxAppendIso M P (Δ ++ Θ)).inv, hP_eq]
  simp only [Category.assoc]
  rw [← Category.assoc (φ ▷ _), hSwap, Category.assoc,
    ← Category.assoc (φ ▷ _), ← hNat, Category.assoc]

/-- Generic Commuting Lemma 3: commuting a shift-compatible eliminator through `box f`. -/
lemma elimAction_box (M : ChipModel.{u, w₁, w₂} chip) (f : ℤ)
    {S S' P P' Δ : Ctx chip} {Y : M.Obj}
    (hS : S' = shiftCtx f S) (hP : P' = shiftCtx f P)
    (φ : interpCtx M S ⟶ interpCtx M P)
    (φ' : interpCtx M S' ⟶ interpCtx M P')
    (hcompat : ElimShiftCompat M f hS hP φ φ')
    (k : interpCtx M (P ++ Δ) ⟶ Y) :
    elimAction M φ' (eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
      (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map k) =
    eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) = interpCtx M (shiftCtx f (S ++ Δ)) from by
        rw [hS, shiftCtx_append]) ≫
      (ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (elimAction M φ k) := by
  have hAppS : eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f S ++ shiftCtx f Δ) from by rw [hS]) ≫
      (interpCtxAppendIso M (shiftCtx f S) (shiftCtx f Δ)).hom =
      (interpCtxAppendIso M S' (shiftCtx f Δ)).hom ≫
      (eqToHom (congrArg (interpCtx M) hS) ▷ interpCtx M (shiftCtx f Δ)) := by
    subst hS; simp
  have hAppP : (interpCtxAppendIso M P' (shiftCtx f Δ)).inv ≫
      eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f P ++ shiftCtx f Δ) from by rw [hP]) =
      (eqToHom (congrArg (interpCtx M) hP) ▷ interpCtx M (shiftCtx f Δ)) ≫
      (interpCtxAppendIso M (shiftCtx f P) (shiftCtx f Δ)).inv := by
    subst hP; simp
  have hInvP : (interpCtxAppendIso M (shiftCtx f P) (shiftCtx f Δ)).inv ≫
      eqToHom (congrArg (interpCtx M) (shiftCtx_append f P Δ).symm) ≫
      (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map (interpCtxAppendIso M P Δ).hom =
      ((ctxShiftIso M f P).hom ⊗ₘ (ctxShiftIso M f Δ).hom) ≫
      Functor.LaxMonoidal.μ (M.act f) (interpCtx M P) (interpCtx M Δ) := by
    have h := ctxShiftIso_append M f P Δ
    have h' := congrArg (fun g ↦ (interpCtxAppendIso M (shiftCtx f P) (shiftCtx f Δ)).inv ≫
      eqToHom (congrArg (interpCtx M) (shiftCtx_append f P Δ).symm) ≫ g) h
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc] at h'
    exact h'.symm
  have hInvP' : (interpCtxAppendIso M P' (shiftCtx f Δ)).inv ≫
      eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
      (ctxShiftIso M f (P ++ Δ)).hom =
      ((eqToHom (congrArg (interpCtx M) hP) ≫ (ctxShiftIso M f P).hom) ⊗ₘ
        (ctxShiftIso M f Δ).hom) ≫
      Functor.LaxMonoidal.μ (M.act f) (interpCtx M P) (interpCtx M Δ) ≫
      (M.act f).map (interpCtxAppendIso M P Δ).inv := by
    have hsplit : eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
          interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) =
        eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
          interpCtx M (shiftCtx f P ++ shiftCtx f Δ) from by rw [hP]) ≫
        eqToHom (congrArg (interpCtx M) (shiftCtx_append f P Δ).symm) := by simp
    rw [hsplit, ← Category.assoc (interpCtxAppendIso M P' _).inv,
      ← Category.assoc (interpCtxAppendIso M P' _).inv, hAppP, Category.assoc]
    apply (cancel_mono ((M.act f).map (interpCtxAppendIso M P Δ).hom)).mp
    simp only [Category.assoc, ← (M.act f).map_comp, Iso.inv_hom_id, (M.act f).map_id,
      Category.comp_id]
    rw [hInvP, ← Category.assoc (eqToHom _ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp]
  simp only [elimAction, (M.act f).map_comp]
  have hsplitS : eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f (S ++ Δ)) from by rw [hS, shiftCtx_append]) ≫
      (ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (interpCtxAppendIso M S Δ).hom =
      (interpCtxAppendIso M S' (shiftCtx f Δ)).hom ≫
      ((eqToHom (congrArg (interpCtx M) hS) ≫ (ctxShiftIso M f S).hom) ⊗ₘ
        (ctxShiftIso M f Δ).hom) ≫
      Functor.LaxMonoidal.μ (M.act f) (interpCtx M S) (interpCtx M Δ) := by
    rw [← ctxShiftIso_append M f S Δ]
    have hsplit : eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) =
          interpCtx M (shiftCtx f (S ++ Δ)) from by rw [hS, shiftCtx_append]) ≫
        eqToHom (congrArg (interpCtx M) (shiftCtx_append f S Δ)) =
        eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) =
          interpCtx M (shiftCtx f S ++ shiftCtx f Δ) from by rw [hS]) := by simp
    simp only [← Category.assoc]
    rw [hsplit, hAppS]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc (eqToHom _ ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp]
  have hRHS := congrArg (· ≫ (M.act f).map (φ ▷ interpCtx M Δ) ≫
    (M.act f).map (interpCtxAppendIso M P Δ).inv ≫ (M.act f).map k) hsplitS
  simp only [Category.assoc] at hRHS
  rw [hRHS]
  congr 1
  rw [← Category.assoc (interpCtxAppendIso M P' _).inv,
    ← Category.assoc ((interpCtxAppendIso M P' _).inv ≫ _),
    Category.assoc (interpCtxAppendIso M P' _).inv, hInvP']
  simp only [Category.assoc]
  rw [← Category.assoc (φ' ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
    ← hcompat]
  have hsep : ((eqToHom (congrArg (interpCtx M) hS) ≫ (ctxShiftIso M f S).hom ≫
        (M.act f).map φ) ⊗ₘ (ctxShiftIso M f Δ).hom) =
      ((eqToHom (congrArg (interpCtx M) hS) ≫ (ctxShiftIso M f S).hom) ⊗ₘ
        (ctxShiftIso M f Δ).hom) ≫ ((M.act f).map φ ▷ (M.act f).obj (interpCtx M Δ)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.assoc]
  rw [hsep, Category.assoc, ← Category.assoc ((M.act f).map φ ▷ _),
    Functor.LaxMonoidal.μ_natural_left, Category.assoc]

/-- Generic Commuting Lemma 4: commuting a shift-compatible eliminator into slot `i₀` of `gate`. -/
lemma elimAction_gate (M : ChipModel.{u, w₁, w₂} chip)
    (g : chip.G) (i₀ : Fin (chip.arity g))
    {S S' P P' : Ctx chip} (Δs : Fin (chip.arity g) → Ctx chip)
    (hS : S' = shiftCtx (-(chip.duration g : ℤ)) S)
    (hP : P' = shiftCtx (-(chip.duration g : ℤ)) P)
    (φ : interpCtx M S ⟶ interpCtx M P)
    (φ' : interpCtx M S' ⟶ interpCtx M P')
    (hcompat : ElimShiftCompat M (-(chip.duration g : ℤ)) hS hP φ φ')
    (f_i₀ : interpCtx M (P ++ Δs i₀) ⟶ M.interpQubit (chip.qubits g i₀))
    (f_rest : ∀ i, i ≠ i₀ → (interpCtx M (Δs i) ⟶ M.interpQubit (chip.qubits g i)))
    (hndS : (S' ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i)).Nodup)
    (hndP : (P' ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i)).Nodup) :
    let dg : ℤ := -(chip.duration g : ℤ)
    let Δs_sh : Fin (chip.arity g) → Ctx chip := fun i ↦ shiftCtx dg (Δs i)
    let Γs_P : Fin (chip.arity g) → Ctx chip := Function.update Δs i₀ (P ++ Δs i₀)
    let Γs_S : Fin (chip.arity g) → Ctx chip := Function.update Δs i₀ (S ++ Δs i₀)
    let hp_P : (P' ++ concatCtx Δs_sh).Perm
        (concatCtx fun i ↦ shiftCtx dg (Γs_P i)) :=
      (concatCtx_update_perm Δs_sh i₀ P').trans (by
        have hEq : Function.update Δs_sh i₀ (P' ++ Δs_sh i₀) =
            fun i ↦ shiftCtx dg (Γs_P i) := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [Δs_sh, Γs_P, hP, dg, shiftCtx_append]
          · simp [Δs_sh, Γs_P, Function.update_of_ne hi]
        rw [hEq])
    let hp_S : (S' ++ concatCtx Δs_sh).Perm
        (concatCtx fun i ↦ shiftCtx dg (Γs_S i)) :=
      (concatCtx_update_perm Δs_sh i₀ S').trans (by
        have hEq : Function.update Δs_sh i₀ (S' ++ Δs_sh i₀) =
            fun i ↦ shiftCtx dg (Γs_S i) := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp [Δs_sh, Γs_S, hS, dg, shiftCtx_append]
          · simp [Δs_sh, Γs_S, Function.update_of_ne hi]
        rw [hEq])
    elimAction M φ' ((ctxPermIso M hp_P).hom ≫
      (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs_P i))).hom ≫
      tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs_P i)).hom ≫
        (M.act dg).map (if h : i = i₀ then
          eqToHom (by subst h; simp [Γs_P]) ≫ f_i₀ ≫ eqToHom (by subst h; rfl)
        else
          eqToHom (by simp [Γs_P, Function.update_of_ne h]) ≫ f_rest i h))) =
    (ctxPermIso M hp_S).hom ≫
      (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs_S i))).hom ≫
      tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs_S i)).hom ≫
        (M.act dg).map (if h : i = i₀ then
          eqToHom (by subst h; simp [Γs_S]) ≫ elimAction M φ f_i₀ ≫ eqToHom (by subst h; rfl)
        else
          eqToHom (by simp [Γs_S, Function.update_of_ne h]) ≫ f_rest i h)) := by
  intro dg Δs_sh Γs_P Γs_S hp_P hp_S
  have hEqP : Function.update Δs_sh i₀ (P' ++ Δs_sh i₀) =
      fun i ↦ shiftCtx dg (Γs_P i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [Δs_sh, Γs_P, hP, dg, shiftCtx_append]
    · simp [Δs_sh, Γs_P, Function.update_of_ne hi]
  have hEqS : Function.update Δs_sh i₀ (S' ++ Δs_sh i₀) =
      fun i ↦ shiftCtx dg (Γs_S i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [Δs_sh, Γs_S, hS, dg, shiftCtx_append]
    · simp [Δs_sh, Γs_S, Function.update_of_ne hi]
  have hnat := ctxConcatIso_prefix_natural M Δs_sh i₀ S' P' φ' hndS hndP
  have hCast : ∀ (Fs Gs : Fin (chip.arity g) → Ctx chip) (hFG : Fs = Gs)
      {X : Ctx chip} (hp1 : X.Perm (concatCtx Fs)) (hp2 : X.Perm (concatCtx Gs)),
      (ctxPermIso M hp2).hom ≫ (ctxConcatIso M Gs).hom =
      (ctxPermIso M hp1).hom ≫ (ctxConcatIso M Fs).hom ≫
      eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hFG) := by
    rintro _ _ rfl _ _ _; simp
  have hLeft := hCast _ _ hEqP (concatCtx_update_perm Δs_sh i₀ P') hp_P
  have hRight := hCast _ _ hEqS (concatCtx_update_perm Δs_sh i₀ S') hp_S
  simp only [elimAction]
  rw [← Category.assoc (ctxPermIso M hp_P).hom, hLeft, ← Category.assoc (ctxPermIso M hp_S).hom,
    hRight]
  simp only [Category.assoc]
  have hnat' := congrArg (· ≫
    eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hEqP) ≫
    tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs_P i)).hom ≫
      (M.act dg).map (if h : i = i₀ then
        eqToHom (by subst h; simp [Γs_P]) ≫ f_i₀ ≫ eqToHom (by subst h; rfl)
      else
        eqToHom (by simp [Γs_P, Function.update_of_ne h]) ≫ f_rest i h))) hnat
  simp only [Category.assoc] at hnat'
  rw [hnat']
  congr 1; congr 1
  have hGen : ∀ (Fs : Fin (chip.arity g) → Ctx chip)
      (hFs : Fs = fun i ↦ shiftCtx dg (Γs_P i))
      (gs : ∀ i, interpCtx M (shiftCtx dg (Γs_P i)) ⟶
        (M.act dg).obj (M.interpQubit (chip.qubits g i))),
      eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hFs) ≫ tensorHomFn gs =
      tensorHomFn (fun i ↦ eqToHom (by rw [hFs]) ≫ gs i) := by
    rintro _ rfl gs; simp
  have hGenS : ∀ (Fs : Fin (chip.arity g) → Ctx chip)
      (hFs : Fs = fun i ↦ shiftCtx dg (Γs_S i))
      (gs : ∀ i, interpCtx M (shiftCtx dg (Γs_S i)) ⟶
        (M.act dg).obj (M.interpQubit (chip.qubits g i))),
      eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hFs) ≫ tensorHomFn gs =
      tensorHomFn (fun i ↦ eqToHom (by rw [hFs]) ≫ gs i) := by
    rintro _ rfl gs; simp
  rw [hGen _ hEqP, ← tensorHomFn_comp, hGenS _ hEqS]
  congr 1; funext i
  by_cases hi : i = i₀
  · subst hi
    simp only [dite_true, eqToHom_refl, Category.comp_id]
    have hBox := elimAction_box M dg hS hP φ φ' hcompat f_i₀
    have hGenCtx : ∀ (X Y : Ctx chip) (hX : X = P ++ Δs i) (hY : Y = S ++ Δs i),
        eqToHom (show interpCtx M (Function.update Δs_sh i (S' ++ Δs_sh i) i) =
            interpCtx M (S' ++ shiftCtx dg (Δs i)) from by simp [Δs_sh]) ≫
          (interpCtxAppendIso M S' (shiftCtx dg (Δs i))).hom ≫
          (φ' ▷ interpCtx M (shiftCtx dg (Δs i))) ≫
          (interpCtxAppendIso M P' (shiftCtx dg (Δs i))).inv ≫
          eqToHom (show interpCtx M (P' ++ shiftCtx dg (Δs i)) =
            interpCtx M (shiftCtx dg X) from by rw [hX, hP, shiftCtx_append]) ≫
          (ctxShiftIso M dg X).hom ≫ (M.act dg).map (eqToHom (congrArg (interpCtx M) hX) ≫ f_i₀) =
        eqToHom (show interpCtx M (Function.update Δs_sh i (S' ++ Δs_sh i) i) =
            interpCtx M (shiftCtx dg Y) from by
              rw [hY, hS, shiftCtx_append]; simp [Δs_sh, dg]) ≫
          (ctxShiftIso M dg Y).hom ≫
          (M.act dg).map (eqToHom (congrArg (interpCtx M) hY) ≫ elimAction M φ f_i₀) := by
      rintro _ _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp]
      calc eqToHom (show interpCtx M (Function.update Δs_sh i (S' ++ Δs_sh i) i) =
              interpCtx M (S' ++ shiftCtx dg (Δs i)) from by simp [Δs_sh]) ≫
            elimAction M φ' (eqToHom (show interpCtx M (P' ++ shiftCtx dg (Δs i)) =
                interpCtx M (shiftCtx dg (P ++ Δs i)) from by rw [hP, shiftCtx_append]) ≫
              (ctxShiftIso M dg (P ++ Δs i)).hom ≫ (M.act dg).map f_i₀)
          = eqToHom _ ≫ eqToHom _ ≫ (ctxShiftIso M dg (S ++ Δs i)).hom ≫
              (M.act dg).map (elimAction M φ f_i₀) := by rw [hBox]
        _ = eqToHom _ ≫ (ctxShiftIso M dg (S ++ Δs i)).hom ≫
              (M.act dg).map (elimAction M φ f_i₀) := by rw [eqToHom_trans_assoc]
    have hC := hGenCtx (Γs_P i) (Γs_S i) (by simp [Γs_P]) (by simp [Γs_S])
    simpa only [elimAction, Category.assoc, eqToHom_trans_assoc] using hC
  · simp only [hi, dite_false]
    have hGenCtx : ∀ (X Y : Ctx chip) (hX : X = Δs i) (hY : Y = Δs i),
        eqToHom (show interpCtx M (Function.update Δs_sh i₀ (S' ++ Δs_sh i₀) i) =
            interpCtx M (shiftCtx dg X) from by rw [hX]; simp [Δs_sh, Function.update_of_ne hi]) ≫
          (ctxShiftIso M dg X).hom ≫
          (M.act dg).map (eqToHom (congrArg (interpCtx M) hX) ≫ f_rest i hi) =
        eqToHom (show interpCtx M (Function.update Δs_sh i₀ (S' ++ Δs_sh i₀) i) =
            interpCtx M (shiftCtx dg Y) from by rw [hY]; simp [Δs_sh, Function.update_of_ne hi]) ≫
          (ctxShiftIso M dg Y).hom ≫
          (M.act dg).map (eqToHom (congrArg (interpCtx M) hY) ≫ f_rest i hi) := by
      rintro _ _ rfl rfl; rfl
    have hC := hGenCtx (Γs_P i) (Γs_S i) (by simp [Γs_P, Function.update_of_ne hi])
      (by simp [Γs_S, Function.update_of_ne hi])
    simpa only [Category.assoc, eqToHom_trans_assoc] using hC

/-- Generic Commuting Lemma 5: commuting a shift-compatible eliminator into the scrutinee of a
second eliminator. -/
lemma elimAction_elim_l (M : ChipModel.{u, w₁, w₂} chip) (f : ℤ)
    {S S' P P' Q Δ Θ : Ctx chip} {A : M.Obj} {Y : M.Obj}
    (hS : S' = shiftCtx f S) (hP : P' = shiftCtx f P)
    (φ : interpCtx M S ⟶ interpCtx M P)
    (φ' : interpCtx M S' ⟶ interpCtx M P')
    (hcompat : ElimShiftCompat M f hS hP φ φ')
    (g : interpCtx M (P ++ Δ) ⟶ A)
    (m : (M.act f).obj A ⟶ interpCtx M Q)
    (k : interpCtx M (Q ++ Θ) ⟶ Y) :
    eqToHom (congrArg (interpCtx M) (List.append_assoc S' (shiftCtx f Δ) Θ)) ≫
      elimAction M φ'
        (eqToHom (congrArg (interpCtx M) (List.append_assoc P' (shiftCtx f Δ) Θ).symm) ≫
          eqToHom (show interpCtx M ((P' ++ shiftCtx f Δ) ++ Θ) =
            interpCtx M (shiftCtx f (P ++ Δ) ++ Θ) from by rw [hP, shiftCtx_append]) ≫
          elimAction M ((ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) k) =
    eqToHom (show interpCtx M ((S' ++ shiftCtx f Δ) ++ Θ) =
        interpCtx M (shiftCtx f (S ++ Δ) ++ Θ) from by rw [hS, shiftCtx_append]) ≫
      elimAction M ((ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (elimAction M φ g) ≫ m) k := by
  have hPairL := elimAction_pair_l M (Δ := shiftCtx f Δ) (Θ := Θ) φ'
    (eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
        interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
      (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m)
    (𝟙 (interpCtx M Θ))
  have hBox := elimAction_box M f hS hP φ φ' hcompat g
  have hGen : ∀ (X : Ctx chip) (hX : X = shiftCtx f (P ++ Δ)),
      eqToHom (congrArg (fun Z ↦ interpCtx M (Z ++ Θ)) hX) ≫
        (interpCtxAppendIso M (shiftCtx f (P ++ Δ)) Θ).hom =
      (interpCtxAppendIso M X Θ).hom ≫
        (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M Θ) := by
    rintro _ rfl; simp
  have hGenS : ∀ (X : Ctx chip) (hX : X = shiftCtx f (S ++ Δ)),
      eqToHom (congrArg (fun Z ↦ interpCtx M (Z ++ Θ)) hX) ≫
        (interpCtxAppendIso M (shiftCtx f (S ++ Δ)) Θ).hom =
      (interpCtxAppendIso M X Θ).hom ≫
        (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M Θ) := by
    rintro _ rfl; simp
  have h1 : eqToHom (show interpCtx M ((P' ++ shiftCtx f Δ) ++ Θ) =
        interpCtx M (shiftCtx f (P ++ Δ) ++ Θ) from by rw [hP, shiftCtx_append]) ≫
      elimAction M ((ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) k =
      (interpCtxAppendIso M (P' ++ shiftCtx f Δ) Θ).hom ≫
      ((eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
            interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
          (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) ⊗ₘ 𝟙 (interpCtx M Θ)) ≫
      (interpCtxAppendIso M Q Θ).inv ≫ k := by
    simp only [elimAction, ← Category.assoc]
    rw [hGen (P' ++ shiftCtx f Δ) (by rw [hP, shiftCtx_append])]
    simp only [Category.assoc, tensorHom_id, ← MonoidalCategory.comp_whiskerRight]
  have h2 : eqToHom (show interpCtx M ((S' ++ shiftCtx f Δ) ++ Θ) =
        interpCtx M (shiftCtx f (S ++ Δ) ++ Θ) from by rw [hS, shiftCtx_append]) ≫
      elimAction M ((ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (elimAction M φ g) ≫ m) k =
      (interpCtxAppendIso M (S' ++ shiftCtx f Δ) Θ).hom ≫
      ((eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) = interpCtx M (shiftCtx f (S ++ Δ)) from by
            rw [hS, shiftCtx_append]) ≫
          (ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (elimAction M φ g) ≫ m) ⊗ₘ
        𝟙 (interpCtx M Θ)) ≫
      (interpCtxAppendIso M Q Θ).inv ≫ k := by
    simp only [elimAction, ← Category.assoc]
    rw [hGenS (S' ++ shiftCtx f Δ) (by rw [hS, shiftCtx_append])]
    simp only [Category.assoc, tensorHom_id, ← MonoidalCategory.comp_whiskerRight]
  rw [h1, h2]
  calc eqToHom (congrArg (interpCtx M) (List.append_assoc S' (shiftCtx f Δ) Θ)) ≫
        elimAction M φ' (eqToHom _ ≫ (interpCtxAppendIso M (P' ++ shiftCtx f Δ) Θ).hom ≫
          ((eqToHom _ ≫ (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) ⊗ₘ
            𝟙 (interpCtx M Θ)) ≫ (interpCtxAppendIso M Q Θ).inv ≫ k)
      = (eqToHom (congrArg (interpCtx M) (List.append_assoc S' (shiftCtx f Δ) Θ)) ≫
          elimAction M φ' (eqToHom _ ≫ (interpCtxAppendIso M (P' ++ shiftCtx f Δ) Θ).hom ≫
            ((eqToHom _ ≫ (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) ⊗ₘ
              𝟙 (interpCtx M Θ)))) ≫
        (interpCtxAppendIso M Q Θ).inv ≫ k := by
        simp only [elimAction, Category.assoc]
    _ = (interpCtxAppendIso M (S' ++ shiftCtx f Δ) Θ).hom ≫
        (elimAction M φ' (eqToHom _ ≫ (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m) ⊗ₘ
          𝟙 (interpCtx M Θ)) ≫
        (interpCtxAppendIso M Q Θ).inv ≫ k := by
        rw [hPairL, Category.assoc]
    _ = (interpCtxAppendIso M (S' ++ shiftCtx f Δ) Θ).hom ≫
        ((eqToHom _ ≫ (ctxShiftIso M f (S ++ Δ)).hom ≫
            (M.act f).map (elimAction M φ g) ≫ m) ⊗ₘ 𝟙 (interpCtx M Θ)) ≫
        (interpCtxAppendIso M Q Θ).inv ≫ k := by
        congr 1; congr 1; congr 1
        have hAssoc : eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
              interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
            (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g ≫ m =
            (eqToHom (show interpCtx M (P' ++ shiftCtx f Δ) =
              interpCtx M (shiftCtx f (P ++ Δ)) from by rw [hP, shiftCtx_append]) ≫
            (ctxShiftIso M f (P ++ Δ)).hom ≫ (M.act f).map g) ≫ m := by
          simp only [Category.assoc]
        rw [hAssoc, elimAction_comp, hBox]
        simp only [Category.assoc]

/-- Generic Commuting Lemma 6: commuting two independent eliminators in the body (`_r` rules). -/
lemma elimAction_elim_r (M : ChipModel.{u, w₁, w₂} chip)
    {S P T Q Θ : Ctx chip} {Y : M.Obj}
    (φ : interpCtx M S ⟶ interpCtx M P)
    (ψ : interpCtx M T ⟶ interpCtx M Q)
    (k : interpCtx M (P ++ Q ++ Θ) ⟶ Y)
    (hndS : (S ++ T ++ Θ).Nodup)
    (hndP : (P ++ T ++ Θ).Nodup)
    (hndQ : (Q ++ S ++ Θ).Nodup)
    (hndQP : (Q ++ P ++ Θ).Nodup)
    (hp_ST : (S ++ T ++ Θ).Perm (T ++ (S ++ Θ)))
    (hp_PT : (P ++ (T ++ Θ)).Perm (T ++ (P ++ Θ)))
    (hp_QS : (Q ++ (S ++ Θ)).Perm (S ++ (Q ++ Θ)))
    (hp_QP : (Q ++ (P ++ Θ)).Perm (P ++ Q ++ Θ)) :
    eqToHom (congrArg (interpCtx M) (List.append_assoc S T Θ)) ≫
      elimAction M φ ((ctxPermIso M hp_PT).hom ≫
        elimAction M ψ ((ctxPermIso M hp_QP).hom ≫ k)) =
    (ctxPermIso M hp_ST).hom ≫
      elimAction M ψ ((ctxPermIso M hp_QS).hom ≫
        elimAction M φ (eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ).symm) ≫ k)) := by
  have hPairR := elimAction_pair_r M (S := S) (P := P) (Δ := T) (Θ := Θ) φ ψ
    (𝟙 (interpCtx M (P ++ Θ))) hndS hndP hp_ST hp_PT
  have hswQS := ctxPermIso_swap_prefix M Q S Θ hndQ
  have hswQP := ctxPermIso_swap_prefix M Q P Θ hndQP
  have hMid : (interpCtxAppendIso M T (S ++ Θ)).hom ≫
      (ψ ⊗ₘ elimAction M φ (𝟙 (interpCtx M (P ++ Θ)))) ≫
      (interpCtxAppendIso M Q (P ++ Θ)).inv ≫ (ctxPermIso M hp_QP).hom =
      (interpCtxAppendIso M T (S ++ Θ)).hom ≫ (ψ ▷ interpCtx M (S ++ Θ)) ≫
      (interpCtxAppendIso M Q (S ++ Θ)).inv ≫ (ctxPermIso M hp_QS).hom ≫
      elimAction M φ (eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ).symm)) := by
    have hQS : (interpCtxAppendIso M Q (S ++ Θ)).inv ≫ (ctxPermIso M hp_QS).hom ≫
        (interpCtxAppendIso M S (Q ++ Θ)).hom =
        (interpCtx M Q ◁ (interpCtxAppendIso M S Θ).hom) ≫
        (swapHeadIso (interpCtx M Q) (interpCtx M S) (interpCtx M Θ)).hom ≫
        (interpCtx M S ◁ (interpCtxAppendIso M Q Θ).inv) := by
      apply (cancel_mono (interpCtx M S ◁ (interpCtxAppendIso M Q Θ).hom)).mp
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
      have h := congrArg ((interpCtxAppendIso M Q (S ++ Θ)).inv ≫ ·) hswQS
      simp only [Iso.inv_hom_id_assoc] at h
      exact h
    have hQP : (interpCtxAppendIso M Q (P ++ Θ)).inv ≫ (ctxPermIso M hp_QP).hom ≫
        eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ)) ≫
        (interpCtxAppendIso M P (Q ++ Θ)).hom =
        (interpCtx M Q ◁ (interpCtxAppendIso M P Θ).hom) ≫
        (swapHeadIso (interpCtx M Q) (interpCtx M P) (interpCtx M Θ)).hom ≫
        (interpCtx M P ◁ (interpCtxAppendIso M Q Θ).inv) := by
      have hp_QP' : (Q ++ (P ++ Θ)).Perm (P ++ (Q ++ Θ)) := by
        simpa [List.append_assoc] using hp_QP
      have h1 : (ctxPermIso M hp_QP).hom ≫
          eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ)) =
          (ctxPermIso M hp_QP').hom := by
        rw [ctxPermIso_congr M rfl (List.append_assoc P Q Θ) (hp := hp_QP)]
        simp only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]
      rw [← Category.assoc (ctxPermIso M hp_QP).hom, h1]
      apply (cancel_mono (interpCtx M P ◁ (interpCtxAppendIso M Q Θ).hom)).mp
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
      have h := congrArg ((interpCtxAppendIso M Q (P ++ Θ)).inv ≫ ·) hswQP
      simp only [Iso.inv_hom_id_assoc] at h
      exact h
    have hQP' : (interpCtxAppendIso M Q (P ++ Θ)).inv ≫ (ctxPermIso M hp_QP).hom =
        (interpCtx M Q ◁ (interpCtxAppendIso M P Θ).hom) ≫
        (swapHeadIso (interpCtx M Q) (interpCtx M P) (interpCtx M Θ)).hom ≫
        (interpCtx M P ◁ (interpCtxAppendIso M Q Θ).inv) ≫
        (interpCtxAppendIso M P (Q ++ Θ)).inv ≫
        eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ).symm) := by
      apply (cancel_mono (eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ)) ≫
        (interpCtxAppendIso M P (Q ++ Θ)).hom)).mp
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id]
      exact hQP
    have hNat : (swapHeadIso (interpCtx M Q) (interpCtx M S) (interpCtx M Θ)).hom ≫
        (interpCtx M S ◁ (interpCtxAppendIso M Q Θ).inv) ≫ (φ ▷ interpCtx M (Q ++ Θ)) =
        (interpCtx M Q ◁ (φ ▷ interpCtx M Θ)) ≫
        (swapHeadIso (interpCtx M Q) (interpCtx M P) (interpCtx M Θ)).hom ≫
        (interpCtx M P ◁ (interpCtxAppendIso M Q Θ).inv) := by
      have h1 : (interpCtx M S ◁ (interpCtxAppendIso M Q Θ).inv) ≫ (φ ▷ interpCtx M (Q ++ Θ)) =
          (φ ▷ (interpCtx M Q ⊗ interpCtx M Θ)) ≫
          (interpCtx M P ◁ (interpCtxAppendIso M Q Θ).inv) := by
        rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, ← id_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
      have h2 := swapHeadIso_natural (Z := interpCtx M Θ)
        (𝟙 (interpCtx M Q)) φ (𝟙 (interpCtx M Θ))
      rw [id_tensorHom_id, tensorHom_id, tensorHom_id, id_tensorHom] at h2
      rw [h1, ← Category.assoc, ← h2, Category.assoc]
    simp only [elimAction, Category.comp_id]
    congr 1
    rw [hQP', ← Category.assoc (interpCtxAppendIso M Q (S ++ Θ)).inv,
      ← Category.assoc ((interpCtxAppendIso M Q (S ++ Θ)).inv ≫ _),
      Category.assoc (interpCtxAppendIso M Q (S ++ Θ)).inv, hQS]
    have hL : (ψ ⊗ₘ ((interpCtxAppendIso M S Θ).hom ≫ (φ ▷ interpCtx M Θ) ≫
          (interpCtxAppendIso M P Θ).inv)) =
        (ψ ▷ interpCtx M (S ++ Θ)) ≫
        (interpCtx M Q ◁ (interpCtxAppendIso M S Θ).hom) ≫
        (interpCtx M Q ◁ (φ ▷ interpCtx M Θ)) ≫
        (interpCtx M Q ◁ (interpCtxAppendIso M P Θ).inv) := by
      rw [← id_tensorHom (interpCtx M Q) (interpCtxAppendIso M P Θ).inv,
        ← id_tensorHom (interpCtx M Q) (φ ▷ interpCtx M Θ),
        ← id_tensorHom (interpCtx M Q) (interpCtxAppendIso M S Θ).hom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        ← tensorHom_id ψ, tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp]
    rw [hL]
    simp only [Category.assoc]
    rw [← Category.assoc (interpCtx M Q ◁ (interpCtxAppendIso M P Θ).inv),
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    congr 1; congr 1
    have hNat' := congrArg (· ≫ (interpCtxAppendIso M P (Q ++ Θ)).inv ≫
      eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ).symm)) hNat
    simp only [Category.assoc] at hNat'
    exact hNat'.symm
  calc eqToHom (congrArg (interpCtx M) (List.append_assoc S T Θ)) ≫
        elimAction M φ ((ctxPermIso M hp_PT).hom ≫
          elimAction M ψ ((ctxPermIso M hp_QP).hom ≫ k))
      = (eqToHom (congrArg (interpCtx M) (List.append_assoc S T Θ)) ≫
          elimAction M φ ((ctxPermIso M hp_PT).hom ≫
            (interpCtxAppendIso M T (P ++ Θ)).hom ≫ (ψ ⊗ₘ 𝟙 (interpCtx M (P ++ Θ))))) ≫
        (interpCtxAppendIso M Q (P ++ Θ)).inv ≫ (ctxPermIso M hp_QP).hom ≫ k := by
        simp only [elimAction, tensorHom_id, Category.assoc]
    _ = (ctxPermIso M hp_ST).hom ≫
        ((interpCtxAppendIso M T (S ++ Θ)).hom ≫
          (ψ ⊗ₘ elimAction M φ (𝟙 (interpCtx M (P ++ Θ)))) ≫
          (interpCtxAppendIso M Q (P ++ Θ)).inv ≫ (ctxPermIso M hp_QP).hom) ≫ k := by
        rw [hPairR]; simp only [Category.assoc]
    _ = (ctxPermIso M hp_ST).hom ≫
        elimAction M ψ ((ctxPermIso M hp_QS).hom ≫
          elimAction M φ
            (eqToHom (congrArg (interpCtx M) (List.append_assoc P Q Θ).symm) ≫ k)) := by
        rw [hMid]; simp only [elimAction, Category.assoc]

end Papers.arxiv_2510_03130
