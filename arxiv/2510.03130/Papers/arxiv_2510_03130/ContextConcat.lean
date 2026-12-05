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

public import Papers.arxiv_2510_03130.ContextIso
import Mathlib.Data.List.OfFn

/-!
# Multi-Context Concatenation Isomorphisms for Gate Applications

This module develops the multi-context flattening isomorphism `ctxConcatIso` used by the `gate`
rule of PSTT (`main.tex:405`), together with its permutation, shift, and slot-update naturality
lemmas (`ctxConcatIso_perm`, `ctxConcatIso_shift`, `ctxConcatUpdateHom`, and
`ctxConcatIso_prefix_natural`).
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

lemma concatCtx_perm {n : ℕ} {Γs Δs : Fin n → Ctx chip} (hps : ∀ i, (Γs i).Perm (Δs i)) :
    (concatCtx Γs).Perm (concatCtx Δs) := by
  induction n with
  | zero => exact List.Perm.refl []
  | succ m ih =>
    rw [concatCtx_succ, concatCtx_succ]
    exact (hps 0).append (ih fun i ↦ hps i.succ)

/-- Canonical isomorphism `interpCtx M (concatCtx Γs) ≅ tensorObjFn (fun i ↦ interpCtx M (Γs i))`
for the `gate` rule (`main.tex:405`). -/
def ctxConcatIso (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} (Γs : Fin n → Ctx chip),
      interpCtx M (concatCtx Γs) ≅ tensorObjFn (fun i ↦ interpCtx M (Γs i))
  | 0, _ => Iso.refl (𝟙_ M.Obj)
  | 1, Γs => eqToIso (by simp)
  | _ + 2, Γs =>
    eqToIso (congrArg (interpCtx M) (concatCtx_succ Γs)) ≪≫
      interpCtxAppendIso M (Γs 0) (concatCtx (fun i ↦ Γs i.succ)) ≪≫
      (Iso.refl (interpCtx M (Γs 0)) ⊗ᵢ ctxConcatIso M (fun i ↦ Γs i.succ))

lemma ctxConcatIso_zero_hom (M : ChipModel.{u, w₁, w₂} chip) (Γs : Fin 0 → Ctx chip) :
    (ctxConcatIso M Γs).hom = 𝟙 (𝟙_ M.Obj) := by rfl

lemma ctxConcatIso_one_hom (M : ChipModel.{u, w₁, w₂} chip) (Γs : Fin 1 → Ctx chip) :
    (ctxConcatIso M Γs).hom = eqToHom (by simp) := by rfl

lemma ctxConcatIso_succ₂_hom (M : ChipModel.{u, w₁, w₂} chip) {n : ℕ}
    (Γs : Fin (n + 2) → Ctx chip) :
    (ctxConcatIso M Γs).hom =
      eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
        (interpCtxAppendIso M (Γs 0) (concatCtx (fun i ↦ Γs i.succ))).hom ≫
        (interpCtx M (Γs 0) ◁ (ctxConcatIso M (fun i ↦ Γs i.succ)).hom) := by
  rw [← id_tensorHom]; rfl

lemma ctxConcatIso_perm (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} {Γs Δs : Fin n → Ctx chip} (hps : ∀ i, (Γs i).Perm (Δs i)),
      (concatCtx Γs).Nodup →
      (ctxPermIso M (concatCtx_perm hps)).hom ≫ (ctxConcatIso M Δs).hom =
        (ctxConcatIso M Γs).hom ≫ tensorHomFn (fun i ↦ (ctxPermIso M (hps i)).hom)
  | 0, _, _, _, _ => by
    rw [ctxConcatIso_zero_hom, ctxConcatIso_zero_hom, tensorHomFn_zero]
    change (ctxPermIso M (List.Perm.refl [])).hom ≫ 𝟙 (𝟙_ M.Obj) = 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj)
    rw [ctxPermIso_refl]
  | 1, Γs, Δs, hps, _ => by
    have hΓ : concatCtx Γs = Γs 0 := concatCtx_one Γs
    have hΔ : concatCtx Δs = Δs 0 := concatCtx_one Δs
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorHomFn_one]
    rw [ctxPermIso_congr M hΓ hΔ]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  | m + 2, Γs, Δs, hps, hnd => by
    have hnd' : (Γs 0 ++ concatCtx fun i ↦ Γs i.succ).Nodup := by
      rwa [← concatCtx_succ]
    have hndTail : (concatCtx fun i ↦ Γs i.succ).Nodup :=
      (List.nodup_append.mp hnd').2.1
    have ih := ctxConcatIso_perm M (fun i ↦ hps i.succ) hndTail
    rw [ctxConcatIso_succ₂_hom, ctxConcatIso_succ₂_hom, tensorHomFn_succ₂]
    have hEqPerm : (ctxPermIso M (concatCtx_perm hps)).hom ≫
        eqToHom (congrArg (interpCtx M) (concatCtx_succ Δs)) =
        eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
        (ctxPermIso M ((hps 0).append (concatCtx_perm fun i ↦ hps i.succ))).hom := by
      rw [ctxPermIso_congr M (concatCtx_succ Γs) (concatCtx_succ Δs)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    calc (ctxPermIso M (concatCtx_perm hps)).hom ≫
          eqToHom (congrArg (interpCtx M) (concatCtx_succ Δs)) ≫
          (interpCtxAppendIso M (Δs 0) (concatCtx fun i ↦ Δs i.succ)).hom ≫
          (interpCtx M (Δs 0) ◁ (ctxConcatIso M fun i ↦ Δs i.succ).hom)
        = eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
          ((ctxPermIso M ((hps 0).append (concatCtx_perm fun i ↦ hps i.succ))).hom ≫
            (interpCtxAppendIso M (Δs 0) (concatCtx fun i ↦ Δs i.succ)).hom) ≫
          (interpCtx M (Δs 0) ◁ (ctxConcatIso M fun i ↦ Δs i.succ).hom) := by
          rw [← Category.assoc, hEqPerm]; simp only [Category.assoc]
      _ = eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
          (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
          ((ctxPermIso M (hps 0)).hom ⊗ₘ
            ((ctxPermIso M (concatCtx_perm fun i ↦ hps i.succ)).hom ≫
              (ctxConcatIso M fun i ↦ Δs i.succ).hom)) := by
          rw [ctxPermIso_append M (hps 0) (concatCtx_perm fun i ↦ hps i.succ) hnd',
            Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      _ = (eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
            (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M (Γs 0) ◁ (ctxConcatIso M fun i ↦ Γs i.succ).hom)) ≫
          ((ctxPermIso M (hps 0)).hom ⊗ₘ
            tensorHomFn fun i ↦ (ctxPermIso M (hps i.succ)).hom) := by
          rw [ih, ← Category.id_comp (ctxPermIso M (hps 0)).hom, ← tensorHom_comp_tensorHom,
            id_tensorHom]
          simp only [Category.assoc, Category.id_comp]

lemma ctxConcatIso_shift (M : ChipModel.{u, w₁, w₂} chip) (d : ℤ) :
    ∀ {n : ℕ} (Γs : Fin n → Ctx chip),
      eqToHom (congrArg (interpCtx M) (shiftCtx_concatCtx d Γs)) ≫
        (ctxConcatIso M (fun i ↦ shiftCtx d (Γs i))).hom ≫
        tensorHomFn (fun i ↦ (ctxShiftIso M d (Γs i)).hom) ≫
        (tensorObjFnIso (M.act d) (fun i ↦ Iso.refl ((M.act d).obj (interpCtx M (Γs i))))).inv =
      (ctxShiftIso M d (concatCtx Γs)).hom ≫ (M.act d).map (ctxConcatIso M Γs).hom
  | 0, Γs => by
    rw [ctxConcatIso_zero_hom, ctxConcatIso_zero_hom, tensorHomFn_zero, tensorObjFnIso_zero_inv]
    change eqToHom (rfl : interpCtx M [] = interpCtx M []) ≫ 𝟙 (𝟙_ M.Obj) ≫ 𝟙 (𝟙_ M.Obj) ≫
        Functor.LaxMonoidal.ε (M.act d) =
      (ctxShiftIso M d []).hom ≫ (M.act d).map (𝟙 (𝟙_ M.Obj))
    rw [ctxShiftIso_nil_hom]
    simp
  | 1, Γs => by
    have hΓ : concatCtx Γs = Γs 0 := concatCtx_one Γs
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorHomFn_one, tensorObjFnIso_one_inv]
    simp only [Iso.refl_inv]
    have hGen : ∀ (A B : Ctx chip) (hAB : A = B),
        eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) hAB)) ≫
          (ctxShiftIso M d B).hom ≫ 𝟙 ((M.act d).obj (interpCtx M B)) =
        (ctxShiftIso M d A).hom ≫ (M.act d).map (eqToHom (congrArg (interpCtx M) hAB)) := by
      rintro _ _ rfl; simp
    simpa only [← Category.assoc, eqToHom_trans] using hGen (concatCtx Γs) (Γs 0) hΓ
  | m + 2, Γs => by
    have ih := ctxConcatIso_shift M d (fun i ↦ Γs i.succ)
    rw [ctxConcatIso_succ₂_hom, ctxConcatIso_succ₂_hom, tensorHomFn_succ₂,
      tensorObjFnIso_succ₂_inv]
    simp only [Iso.refl_inv, id_tensorHom]
    have hEqS : eqToHom (congrArg (interpCtx M) (shiftCtx_concatCtx d Γs)) ≫
        eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ shiftCtx d (Γs i))) ≫
        eqToHom (congrArg (fun X ↦ interpCtx M (shiftCtx d (Γs 0) ++ X))
          (shiftCtx_concatCtx d fun i ↦ Γs i.succ).symm) =
        eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) (concatCtx_succ Γs))) ≫
        eqToHom (congrArg (interpCtx M) (shiftCtx_append d (Γs 0) (concatCtx fun i ↦ Γs i.succ))) :=
      by simp only [eqToHom_trans]
    have hShEq : eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) (concatCtx_succ Γs))) ≫
        (ctxShiftIso M d (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom =
        (ctxShiftIso M d (concatCtx Γs)).hom ≫
        (M.act d).map (eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) := by
      have hGen : ∀ (A B : Ctx chip) (hAB : A = B),
          eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) hAB)) ≫
            (ctxShiftIso M d B).hom =
          (ctxShiftIso M d A).hom ≫ (M.act d).map (eqToHom (congrArg (interpCtx M) hAB)) := by
        rintro _ _ rfl; simp
      exact hGen _ _ (concatCtx_succ Γs)
    calc eqToHom (congrArg (interpCtx M) (shiftCtx_concatCtx d Γs)) ≫
          (eqToHom (congrArg (interpCtx M) (concatCtx_succ fun i ↦ shiftCtx d (Γs i))) ≫
            (interpCtxAppendIso M (shiftCtx d (Γs 0))
              (concatCtx fun i ↦ shiftCtx d (Γs i.succ))).hom ≫
            (interpCtx M (shiftCtx d (Γs 0)) ◁
              (ctxConcatIso M fun i ↦ shiftCtx d (Γs i.succ)).hom)) ≫
          ((ctxShiftIso M d (Γs 0)).hom ⊗ₘ
            tensorHomFn fun i ↦ (ctxShiftIso M d (Γs i.succ)).hom) ≫
          ((M.act d).obj (interpCtx M (Γs 0)) ◁
            (tensorObjFnIso (M.act d)
              (fun i ↦ Iso.refl ((M.act d).obj (interpCtx M (Γs i.succ))))).inv) ≫
          Functor.LaxMonoidal.μ (M.act d) (interpCtx M (Γs 0))
            (tensorObjFn fun i ↦ interpCtx M (Γs i.succ))
        = eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) (concatCtx_succ Γs))) ≫
          eqToHom (congrArg (interpCtx M) (shiftCtx_append d (Γs 0)
            (concatCtx fun i ↦ Γs i.succ))) ≫
          (interpCtxAppendIso M (shiftCtx d (Γs 0))
            (shiftCtx d (concatCtx fun i ↦ Γs i.succ))).hom ≫
          ((ctxShiftIso M d (Γs 0)).hom ⊗ₘ
            (eqToHom (congrArg (interpCtx M) (shiftCtx_concatCtx d fun i ↦ Γs i.succ)) ≫
              (ctxConcatIso M fun i ↦ shiftCtx d (Γs i.succ)).hom ≫
              (tensorHomFn fun i ↦ (ctxShiftIso M d (Γs i.succ)).hom) ≫
              (tensorObjFnIso (M.act d)
                (fun i ↦ Iso.refl ((M.act d).obj (interpCtx M (Γs i.succ))))).inv)) ≫
          Functor.LaxMonoidal.μ (M.act d) (interpCtx M (Γs 0))
            (tensorObjFn fun i ↦ interpCtx M (Γs i.succ)) := by
          have hAppEq : (interpCtxAppendIso M (shiftCtx d (Γs 0))
              (concatCtx fun i ↦ shiftCtx d (Γs i.succ))).hom =
              eqToHom (congrArg (fun X ↦ interpCtx M (shiftCtx d (Γs 0) ++ X))
                (shiftCtx_concatCtx d fun i ↦ Γs i.succ).symm) ≫
              (interpCtxAppendIso M (shiftCtx d (Γs 0))
                (shiftCtx d (concatCtx fun i ↦ Γs i.succ))).hom ≫
              (interpCtx M (shiftCtx d (Γs 0)) ◁
                eqToHom (congrArg (interpCtx M)
                  (shiftCtx_concatCtx d fun i ↦ Γs i.succ))) := by
            have hGen : ∀ (X Y : Ctx chip) (hXY : X = Y),
                (interpCtxAppendIso M (shiftCtx d (Γs 0)) Y).hom =
                eqToHom (congrArg (fun Z ↦ interpCtx M (shiftCtx d (Γs 0) ++ Z)) hXY.symm) ≫
                (interpCtxAppendIso M (shiftCtx d (Γs 0)) X).hom ≫
                (interpCtx M (shiftCtx d (Γs 0)) ◁ eqToHom (congrArg (interpCtx M) hXY)) := by
              rintro _ _ rfl; simp
            exact hGen _ _ (shiftCtx_concatCtx d fun i ↦ Γs i.succ)
          rw [hAppEq]
          simp only [Category.assoc, eqToHom_trans_assoc]
          congr 1; congr 1
          rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← Category.assoc, ← Category.assoc,
            tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc,
            tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp, Category.comp_id]
          simp only [Category.assoc]
      _ = eqToHom (congrArg (interpCtx M) (congrArg (shiftCtx d) (concatCtx_succ Γs))) ≫
          (eqToHom (congrArg (interpCtx M) (shiftCtx_append d (Γs 0)
              (concatCtx fun i ↦ Γs i.succ))) ≫
            (interpCtxAppendIso M (shiftCtx d (Γs 0))
              (shiftCtx d (concatCtx fun i ↦ Γs i.succ))).hom ≫
            ((ctxShiftIso M d (Γs 0)).hom ⊗ₘ
              (ctxShiftIso M d (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            Functor.LaxMonoidal.μ (M.act d) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))) ≫
          (M.act d).map (interpCtx M (Γs 0) ◁ (ctxConcatIso M fun i ↦ Γs i.succ).hom) := by
          rw [ih, ← Category.comp_id (ctxShiftIso M d (Γs 0)).hom, ← tensorHom_comp_tensorHom,
            id_tensorHom, Category.assoc, Category.assoc,
            Functor.LaxMonoidal.μ_natural_right]
          simp only [Category.assoc, Category.comp_id]
      _ = (ctxShiftIso M d (concatCtx Γs)).hom ≫
          (M.act d).map (eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs)) ≫
            (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M (Γs 0) ◁ (ctxConcatIso M fun i ↦ Γs i.succ).hom)) := by
          rw [ctxShiftIso_append, ← Category.assoc, ← Category.assoc, hShEq]
          simp only [(M.act d).map_comp, Category.assoc]

/-- Lift a morphism `φ : interpCtx M Δ ⟶ interpCtx M (Γs i₀)` on slot `i₀` to a morphism on
`interpCtx M (concatCtx (Function.update Γs i₀ Δ)) ⟶ interpCtx M (concatCtx Γs)`. -/
def ctxConcatUpdateHom (M : ChipModel.{u, w₁, w₂} chip) {n : ℕ}
    (Γs : Fin n → Ctx chip) (i₀ : Fin n) (Δ : Ctx chip)
    (φ : interpCtx M Δ ⟶ interpCtx M (Γs i₀)) :
    interpCtx M (concatCtx (Function.update Γs i₀ Δ)) ⟶ interpCtx M (concatCtx Γs) :=
  (ctxConcatIso M (Function.update Γs i₀ Δ)).hom ≫
    tensorHomFn (fun i ↦
      if h : i = i₀ then
        eqToHom (by subst h; simp) ≫ φ ≫ eqToHom (by subst h; rfl)
      else
        eqToHom (by simp [Function.update_of_ne h])) ≫
    (ctxConcatIso M Γs).inv

lemma ctxConcatUpdateHom_comp_tensorHomFn (M : ChipModel.{u, w₁, w₂} chip) {n : ℕ}
    (Γs : Fin n → Ctx chip) (i₀ : Fin n) (Δ : Ctx chip)
    (φ : interpCtx M Δ ⟶ interpCtx M (Γs i₀)) {Ys : Fin n → M.Obj}
    (fs : ∀ i, interpCtx M (Γs i) ⟶ Ys i) :
    ctxConcatUpdateHom M Γs i₀ Δ φ ≫ (ctxConcatIso M Γs).hom ≫ tensorHomFn fs =
      (ctxConcatIso M (Function.update Γs i₀ Δ)).hom ≫
        tensorHomFn (fun i ↦
          if h : i = i₀ then
            eqToHom (by subst h; simp) ≫ φ ≫ eqToHom (by subst h; rfl) ≫ fs i
          else
            eqToHom (by simp [Function.update_of_ne h]) ≫ fs i) := by
  simp only [ctxConcatUpdateHom, Category.assoc, Iso.inv_hom_id_assoc, ← tensorHomFn_comp]
  congr 1; congr 1; funext i
  split_ifs <;> simp [Category.assoc]

lemma ctxPermIso_swap_prefix (M : ChipModel.{u, w₁, w₂} chip)
    (Δ Γ₁ Γ₂ : Ctx chip) (hnd : (Δ ++ Γ₁ ++ Γ₂).Nodup) :
    (ctxPermIso M (show (Δ ++ (Γ₁ ++ Γ₂)).Perm (Γ₁ ++ (Δ ++ Γ₂)) from by
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)).append_right Γ₂)).hom ≫
      (interpCtxAppendIso M Γ₁ (Δ ++ Γ₂)).hom ≫
      (interpCtx M Γ₁ ◁ (interpCtxAppendIso M Δ Γ₂).hom) =
    (interpCtxAppendIso M Δ (Γ₁ ++ Γ₂)).hom ≫
      (interpCtx M Δ ◁ (interpCtxAppendIso M Γ₁ Γ₂).hom) ≫
      (swapHeadIso (interpCtx M Δ) (interpCtx M Γ₁) (interpCtx M Γ₂)).hom := by
  have hnd1 : (Δ ++ Γ₁).Nodup := (List.nodup_append.mp hnd).1
  have h1 := interpCtxAppendIso_assoc M Δ Γ₁ Γ₂
  have h2 := interpCtxAppendIso_assoc M Γ₁ Δ Γ₂
  have hperm := ctxPermIso_append_left M (List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)) Γ₂ hnd
  have hcomm := ctxPermIso_comm_append M Δ Γ₁ hnd1
  have hEq : eqToHom (congrArg (interpCtx M) (List.append_assoc Δ Γ₁ Γ₂)) ≫
      (ctxPermIso M (show (Δ ++ (Γ₁ ++ Γ₂)).Perm (Γ₁ ++ (Δ ++ Γ₂)) from by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)).append_right Γ₂)).hom =
      (ctxPermIso M ((List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)).append_right Γ₂)).hom ≫
      eqToHom (congrArg (interpCtx M) (List.append_assoc Γ₁ Δ Γ₂)) := by
    rw [ctxPermIso_congr M (List.append_assoc Δ Γ₁ Γ₂) (List.append_assoc Γ₁ Δ Γ₂)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply (cancel_epi (eqToHom (congrArg (interpCtx M) (List.append_assoc Δ Γ₁ Γ₂)))).mp
  calc eqToHom (congrArg (interpCtx M) (List.append_assoc Δ Γ₁ Γ₂)) ≫
        (ctxPermIso M (show (Δ ++ (Γ₁ ++ Γ₂)).Perm (Γ₁ ++ (Δ ++ Γ₂)) from by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)).append_right Γ₂)).hom ≫
        (interpCtxAppendIso M Γ₁ (Δ ++ Γ₂)).hom ≫
        (interpCtx M Γ₁ ◁ (interpCtxAppendIso M Δ Γ₂).hom)
      = ((ctxPermIso M ((List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁)).append_right Γ₂)).hom ≫
          (interpCtxAppendIso M (Γ₁ ++ Δ) Γ₂).hom) ≫
        ((interpCtxAppendIso M Γ₁ Δ).hom ▷ interpCtx M Γ₂) ≫
        (α_ (interpCtx M Γ₁) (interpCtx M Δ) (interpCtx M Γ₂)).hom := by
        rw [← Category.assoc, hEq, Category.assoc, Category.assoc, h2]
    _ = (interpCtxAppendIso M (Δ ++ Γ₁) Γ₂).hom ≫
        (((ctxPermIso M (List.perm_append_comm (l₁ := Δ) (l₂ := Γ₁))).hom ≫
            (interpCtxAppendIso M Γ₁ Δ).hom) ▷ interpCtx M Γ₂) ≫
        (α_ (interpCtx M Γ₁) (interpCtx M Δ) (interpCtx M Γ₂)).hom := by
        rw [hperm, Category.assoc, ← Category.assoc (_ ▷ _), ← MonoidalCategory.comp_whiskerRight]
    _ = ((interpCtxAppendIso M (Δ ++ Γ₁) Γ₂).hom ≫
          ((interpCtxAppendIso M Δ Γ₁).hom ▷ interpCtx M Γ₂) ≫
          (α_ (interpCtx M Δ) (interpCtx M Γ₁) (interpCtx M Γ₂)).hom) ≫
        (swapHeadIso (interpCtx M Δ) (interpCtx M Γ₁) (interpCtx M Γ₂)).hom := by
        rw [hcomm, MonoidalCategory.comp_whiskerRight, swapHeadIso_hom_def]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = eqToHom (congrArg (interpCtx M) (List.append_assoc Δ Γ₁ Γ₂)) ≫
        (interpCtxAppendIso M Δ (Γ₁ ++ Γ₂)).hom ≫
        (interpCtx M Δ ◁ (interpCtxAppendIso M Γ₁ Γ₂).hom) ≫
        (swapHeadIso (interpCtx M Δ) (interpCtx M Γ₁) (interpCtx M Γ₂)).hom := by
        rw [← h1]; simp only [Category.assoc]

/-- Naturality of prefixing and routing a morphism `ψ : interpCtx M Δ₀ ⟶ interpCtx M Δ₁` into
slot `i₀` of `concatCtx Γs`. Unifies `interp_subst` and commuting conversions for `gate`. -/
lemma ctxConcatIso_prefix_natural (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ {n : ℕ} (Γs : Fin n → Ctx chip) (i₀ : Fin n) (Δ₀ Δ₁ : Ctx chip)
      (ψ : interpCtx M Δ₀ ⟶ interpCtx M Δ₁),
      (Δ₀ ++ concatCtx Γs).Nodup → (Δ₁ ++ concatCtx Γs).Nodup →
      (interpCtxAppendIso M Δ₀ (concatCtx Γs)).hom ≫ (ψ ▷ interpCtx M (concatCtx Γs)) ≫
          (interpCtxAppendIso M Δ₁ (concatCtx Γs)).inv ≫
          (ctxPermIso M (concatCtx_update_perm Γs i₀ Δ₁)).hom ≫
          (ctxConcatIso M (Function.update Γs i₀ (Δ₁ ++ Γs i₀))).hom =
        (ctxPermIso M (concatCtx_update_perm Γs i₀ Δ₀)).hom ≫
          (ctxConcatIso M (Function.update Γs i₀ (Δ₀ ++ Γs i₀))).hom ≫
          tensorHomFn (fun i ↦
            if h : i = i₀ then
              eqToHom (by subst h; simp) ≫
                (interpCtxAppendIso M Δ₀ (Γs i₀)).hom ≫
                (ψ ▷ interpCtx M (Γs i₀)) ≫
                (interpCtxAppendIso M Δ₁ (Γs i₀)).inv ≫
                eqToHom (by subst h; simp)
            else
              eqToHom (by simp [Function.update_of_ne h]))
  | 0, _, i₀, _, _, _, _, _ => Fin.elim0 i₀
  | 1, Γs, i₀, Δ₀, Δ₁, ψ, _, _ => by
    have hi0 : i₀ = 0 := Fin.eq_zero i₀
    subst hi0
    have hΓ : concatCtx Γs = Γs 0 := concatCtx_one Γs
    have hU0 : concatCtx (Function.update Γs 0 (Δ₀ ++ Γs 0)) = Δ₀ ++ Γs 0 := by simp
    have hU1 : concatCtx (Function.update Γs 0 (Δ₁ ++ Γs 0)) = Δ₁ ++ Γs 0 := by simp
    rw [ctxConcatIso_one_hom, ctxConcatIso_one_hom, tensorHomFn_one]
    simp only [dite_true]
    have hP0 : (ctxPermIso M (concatCtx_update_perm Γs 0 Δ₀)).hom =
        eqToHom (congrArg (interpCtx M) (by rw [hΓ, hU0])) := by
      rw [ctxPermIso_congr M (show Δ₀ ++ concatCtx Γs = Δ₀ ++ Γs 0 by rw [hΓ]) hU0,
        ctxPermIso_refl M (Δ₀ ++ Γs 0)]
      simp only [Category.id_comp, eqToHom_trans]
    have hP1 : (ctxPermIso M (concatCtx_update_perm Γs 0 Δ₁)).hom =
        eqToHom (congrArg (interpCtx M) (by rw [hΓ, hU1])) := by
      rw [ctxPermIso_congr M (show Δ₁ ++ concatCtx Γs = Δ₁ ++ Γs 0 by rw [hΓ]) hU1,
        ctxPermIso_refl M (Δ₁ ++ Γs 0)]
      simp only [Category.id_comp, eqToHom_trans]
    rw [hP0, hP1]
    have hGen : ∀ (A : Ctx chip) (hA : A = Γs 0),
        (interpCtxAppendIso M Δ₀ A).hom ≫ (ψ ▷ interpCtx M A) ≫
          (interpCtxAppendIso M Δ₁ A).inv ≫
          eqToHom (congrArg (fun X ↦ interpCtx M (Δ₁ ++ X)) hA) =
        eqToHom (congrArg (fun X ↦ interpCtx M (Δ₀ ++ X)) hA) ≫
          (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫ (ψ ▷ interpCtx M (Γs 0)) ≫
          (interpCtxAppendIso M Δ₁ (Γs 0)).inv := by
      rintro _ rfl; simp
    have h1 := hGen (concatCtx Γs) hΓ
    simp only [eqToHom_trans_assoc, eqToHom_trans]
    calc (interpCtxAppendIso M Δ₀ (concatCtx Γs)).hom ≫
          (ψ ▷ interpCtx M (concatCtx Γs)) ≫
          (interpCtxAppendIso M Δ₁ (concatCtx Γs)).inv ≫
          eqToHom (show interpCtx M (Δ₁ ++ concatCtx Γs) =
              interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) 0) from by simp)
        = ((interpCtxAppendIso M Δ₀ (concatCtx Γs)).hom ≫
            (ψ ▷ interpCtx M (concatCtx Γs)) ≫
            (interpCtxAppendIso M Δ₁ (concatCtx Γs)).inv ≫
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ₁ ++ X)) hΓ)) ≫
          eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm) := by
          simp only [Category.assoc, eqToHom_trans]
      _ = eqToHom (congrArg (fun X ↦ interpCtx M (Δ₀ ++ X)) hΓ) ≫
          (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫
          (ψ ▷ interpCtx M (Γs 0)) ≫
          (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
          eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm) := by
          rw [h1]; simp only [Category.assoc]
      _ = eqToHom (show interpCtx M (Δ₀ ++ concatCtx Γs) = interpCtx M (Δ₀ ++ Γs 0) from
            by simp) ≫
          (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫
          (ψ ▷ interpCtx M (Γs 0)) ≫
          (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
          eqToHom (show interpCtx M (Δ₁ ++ Γs 0) =
            interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) 0) from by simp) := by rfl
  | m + 2, Γs, i₀, Δ₀, Δ₁, ψ, hnd₀, hnd₁ => by
    refine Fin.cases ?_ ?_ i₀
    · have htail : ∀ (Δ : Ctx chip),
          (fun i : Fin (m + 1) ↦ Function.update Γs 0 (Δ ++ Γs 0) i.succ) =
            fun i : Fin (m + 1) ↦ Γs i.succ := by
        intro Δ; funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      have hPerm0 : ∀ (Δ : Ctx chip),
          (ctxPermIso M (concatCtx_update_perm Γs 0 Δ)).hom ≫
            (ctxConcatIso M (Function.update Γs 0 (Δ ++ Γs 0))).hom =
          eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs)) ≫
            eqToHom (congrArg (interpCtx M)
              (List.append_assoc Δ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
            (interpCtxAppendIso M (Δ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
            (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ ++ Γs 0) Γs).symm) ⊗ₘ
              ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (htail Δ).symm))) := by
        intro Δ
        have hU : concatCtx (Function.update Γs 0 (Δ ++ Γs 0)) =
            (Δ ++ Γs 0) ++ concatCtx (fun i ↦ Γs i.succ) := by
          rw [concatCtx_succ, Function.update_self, htail Δ]
        have hP : (ctxPermIso M (concatCtx_update_perm Γs 0 Δ)).hom =
            eqToHom (congrArg (interpCtx M) (by rw [concatCtx_succ Γs, hU, List.append_assoc])) :=
          by
            rw [ctxPermIso_congr M
              (show Δ ++ concatCtx Γs = concatCtx (Function.update Γs 0 (Δ ++ Γs 0)) from by
                rw [concatCtx_succ Γs, hU, List.append_assoc]) rfl,
              ctxPermIso_refl]
            simp only [eqToHom_refl, Category.comp_id]
        rw [hP, ctxConcatIso_succ₂_hom]
        have hApp : (interpCtxAppendIso M (Function.update Γs 0 (Δ ++ Γs 0) 0)
              (concatCtx fun i ↦ Function.update Γs 0 (Δ ++ Γs 0) i.succ)).hom ≫
            (interpCtx M (Function.update Γs 0 (Δ ++ Γs 0) 0) ◁
              (ctxConcatIso M fun i ↦ Function.update Γs 0 (Δ ++ Γs 0) i.succ).hom) =
            eqToHom (by rw [Function.update_self, htail Δ]) ≫
              (interpCtxAppendIso M (Δ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
              (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ ++ Γs 0) Γs).symm) ⊗ₘ
                ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                  eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                    (htail Δ).symm))) := by
          have hGen : ∀ (A B : Ctx chip) (Fs Gs : Fin (m + 1) → Ctx chip)
              (hAB : A = B) (hFG : Fs = Gs),
              (interpCtxAppendIso M A (concatCtx Fs)).hom ≫
                (interpCtx M A ◁ (ctxConcatIso M Fs).hom) =
              eqToHom (by subst hAB; subst hFG; rfl) ≫
                (interpCtxAppendIso M B (concatCtx Gs)).hom ≫
                (eqToHom (congrArg (interpCtx M) hAB.symm) ⊗ₘ
                  ((ctxConcatIso M Gs).hom ≫
                    eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                      hFG.symm))) := by
            rintro _ _ _ _ rfl rfl; simp [id_tensorHom]
          exact hGen _ _ _ _ (Function.update_self 0 (Δ ++ Γs 0) Γs) (htail Δ)
        rw [hApp]
        simp only [eqToHom_trans_assoc]
      rw [hPerm0 Δ₁, ← Category.assoc (ctxPermIso M _).hom, hPerm0 Δ₀]
      have hT : tensorHomFn
            (Xs := fun i : Fin (m + 2) ↦ interpCtx M (Function.update Γs 0 (Δ₀ ++ Γs 0) i))
            (Ys := fun i : Fin (m + 2) ↦ interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) i))
          (fun i : Fin (m + 2) ↦
          if h : i = 0 then
            eqToHom (by subst h; simp) ≫
              (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫
              (ψ ▷ interpCtx M (Γs 0)) ≫
              (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
              eqToHom (by subst h; simp)
          else
            eqToHom (by simp [Function.update_of_ne h])) =
          (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₀ ++ Γs 0) Γs)) ≫
              (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫
              (ψ ▷ interpCtx M (Γs 0)) ≫ (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
              eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm)) ⊗ₘ
          tensorHomFn
            (Xs := fun i : Fin (m + 1) ↦ interpCtx M (Function.update Γs 0 (Δ₀ ++ Γs 0) i.succ))
            (Ys := fun i : Fin (m + 1) ↦ interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) i.succ))
          (fun i : Fin (m + 1) ↦
            eqToHom (by simp)) := by
        rw [tensorHomFn_succ₂]
        simp only [dite_true]
        congr 1
      have hTailId : tensorHomFn (fun i : Fin (m + 1) ↦
          eqToHom (by simp :
            interpCtx M (Function.update Γs 0 (Δ₀ ++ Γs 0) i.succ) =
              interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) i.succ))) =
          eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
            ((htail Δ₀).trans (htail Δ₁).symm)) := by
        have hEq0 := htail Δ₀
        have hEq1 := htail Δ₁
        have : ∀ (As Bs : Fin (m + 1) → Ctx chip) (hAB : As = Bs),
            tensorHomFn (fun i ↦ eqToHom (by rw [hAB] : interpCtx M (As i) = interpCtx M (Bs i))) =
              eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hAB) := by
          rintro As _ rfl; exact tensorHomFn_id _
        simpa [hEq0, hEq1] using this
          (fun i ↦ Function.update Γs 0 (Δ₀ ++ Γs 0) i.succ)
          (fun i ↦ Function.update Γs 0 (Δ₁ ++ Γs 0) i.succ) ((htail Δ₀).trans (htail Δ₁).symm)
      rw [hT]
      have hRest : ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
            eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) (htail Δ₀).symm)) ≫
          tensorHomFn (fun i : Fin (m + 1) ↦
            eqToHom (by simp :
              interpCtx M (Function.update Γs 0 (Δ₀ ++ Γs 0) i.succ) =
                interpCtx M (Function.update Γs 0 (Δ₁ ++ Γs 0) i.succ))) =
          (ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
            eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) (htail Δ₁).symm) := by
        rw [hTailId, Category.assoc, eqToHom_trans]
      have hSplit : ∀ (Δ : Ctx chip),
          (interpCtxAppendIso M Δ (concatCtx Γs)).hom =
          eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs)) ≫
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs).symm)) := by
        intro Δ
        have hc := concatCtx_succ Γs
        generalize_proofs e1 e2
        revert e1 e2
        rw [hc]
        intro _ _; simp
      have hSplitInv : ∀ (Δ : Ctx chip),
          (interpCtxAppendIso M Δ (concatCtx Γs)).inv =
          (interpCtx M Δ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) ≫
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs).symm) := by
        intro Δ
        have hc := concatCtx_succ Γs
        generalize_proofs e1 e2
        revert e1 e2
        rw [hc]
        intro _ _; simp
      rw [hSplit Δ₀, hSplitInv Δ₁]
      simp only [Category.assoc]
      congr 1
      have hAssoc0 : eqToHom (congrArg (interpCtx M)
            (List.append_assoc Δ₀ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
          (interpCtxAppendIso M (Δ₀ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
          ((interpCtxAppendIso M Δ₀ (Γs 0)).hom ▷ interpCtx M (concatCtx fun i ↦ Γs i.succ)) =
          (interpCtxAppendIso M Δ₀ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
          (interpCtx M Δ₀ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
          (α_ (interpCtx M Δ₀) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).inv := by
        have h := interpCtxAppendIso_assoc M Δ₀ (Γs 0) (concatCtx fun i ↦ Γs i.succ)
        have h' := congrArg (fun f ↦
          eqToHom (congrArg (interpCtx M)
            (List.append_assoc Δ₀ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
          f ≫ (α_ (interpCtx M Δ₀) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).inv) h
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.hom_inv_id, Category.comp_id] at h'
        exact h'.symm
      have hAssoc1 : (interpCtxAppendIso M Δ₁ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
          eqToHom (congrArg (interpCtx M)
            (List.append_assoc Δ₁ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
          (interpCtxAppendIso M (Δ₁ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom =
          (interpCtx M Δ₁ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
          (α_ (interpCtx M Δ₁) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).inv ≫
          ((interpCtxAppendIso M Δ₁ (Γs 0)).inv ▷ interpCtx M (concatCtx fun i ↦ Γs i.succ)) := by
        have h := interpCtxAppendIso_assoc M Δ₁ (Γs 0) (concatCtx fun i ↦ Γs i.succ)
        have h' := congrArg (fun f ↦
          (interpCtxAppendIso M Δ₁ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
          eqToHom (congrArg (interpCtx M)
            (List.append_assoc Δ₁ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫ f ≫
          (α_ (interpCtx M Δ₁) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).inv ≫
          ((interpCtxAppendIso M Δ₁ (Γs 0)).inv ▷ interpCtx M (concatCtx fun i ↦ Γs i.succ))) h
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
          Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id] at h'
        exact h'.symm
      calc (interpCtxAppendIso M Δ₀ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ₀ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs).symm)) ≫
            (ψ ▷ interpCtx M (concatCtx Γs)) ≫
            (interpCtx M Δ₁ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) ≫
            (interpCtxAppendIso M Δ₁ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ₁ ++ X)) (concatCtx_succ Γs).symm) ≫
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ₁ ++ X)) (concatCtx_succ Γs)) ≫
            eqToHom (congrArg (interpCtx M)
              (List.append_assoc Δ₁ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
            (interpCtxAppendIso M (Δ₁ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
            (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm) ⊗ₘ
              ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (htail Δ₁).symm)))
          = (interpCtxAppendIso M Δ₀ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)) ≫
            ((interpCtxAppendIso M Δ₁ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
              eqToHom (congrArg (interpCtx M)
                (List.append_assoc Δ₁ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
              (interpCtxAppendIso M (Δ₁ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm) ⊗ₘ
              ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (htail Δ₁).symm))) := by
            have hmid : (interpCtx M Δ₀ ◁
                  eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs).symm)) ≫
                (ψ ▷ interpCtx M (concatCtx Γs)) ≫
                (interpCtx M Δ₁ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) =
                ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) := by
              rw [← Category.assoc, ← id_tensorHom, ← tensorHom_id, ← id_tensorHom,
                tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
              simp only [Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_refl,
                tensorHom_id]
            congr 1
            rw [Category.assoc, Category.assoc,
              ← Category.assoc (interpCtx M Δ₀ ◁ _) (ψ ▷ _),
              ← Category.assoc ((interpCtx M Δ₀ ◁ _) ≫ (ψ ▷ _)) (interpCtx M Δ₁ ◁ _),
              Category.assoc (interpCtx M Δ₀ ◁ _), hmid]
            simp only [eqToHom_trans_assoc]
        _ = (interpCtxAppendIso M Δ₀ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ₀ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (α_ (interpCtx M Δ₀) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).inv ≫
            (((ψ ▷ interpCtx M (Γs 0)) ≫ (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
                eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm)) ⊗ₘ
              ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (htail Δ₁).symm))) := by
            rw [hAssoc1]
            have hnat1 : (ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)) ≫
                (interpCtx M Δ₁ ◁
                  (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) =
                (interpCtx M Δ₀ ◁
                  (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
                (ψ ▷ (interpCtx M (Γs 0) ⊗ interpCtx M (concatCtx fun i ↦ Γs i.succ))) := by
              rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, ← tensorHom_id,
                tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
                Category.id_comp, Category.id_comp, Category.comp_id]
            simp only [Category.assoc]
            congr 1
            rw [← Category.assoc (ψ ▷ _), hnat1, Category.assoc,
              ← Category.assoc (ψ ▷ _), MonoidalCategory.associator_inv_naturality_left,
              Category.assoc, ← tensorHom_id, ← tensorHom_id, ← tensorHom_id,
              ← Category.assoc (_ ⊗ₘ _), ← Category.assoc (_ ⊗ₘ _),
              tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
              Category.id_comp, Category.id_comp]
        _ = eqToHom (congrArg (interpCtx M)
              (List.append_assoc Δ₀ (Γs 0) (concatCtx fun i ↦ Γs i.succ)).symm) ≫
            (interpCtxAppendIso M (Δ₀ ++ Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom ≫
            (eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₀ ++ Γs 0) Γs).symm) ⊗ₘ
              ((ctxConcatIso M fun i ↦ Γs i.succ).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (htail Δ₀).symm))) ≫
            ((eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₀ ++ Γs 0) Γs)) ≫
                (interpCtxAppendIso M Δ₀ (Γs 0)).hom ≫
                (ψ ▷ interpCtx M (Γs 0)) ≫ (interpCtxAppendIso M Δ₁ (Γs 0)).inv ≫
                eqToHom (congrArg (interpCtx M) (Function.update_self 0 (Δ₁ ++ Γs 0) Γs).symm)) ⊗ₘ
              tensorHomFn (fun i : Fin (m + 1) ↦
                eqToHom (by simp))) := by
            rw [← Category.assoc, ← Category.assoc,
              Category.assoc (interpCtxAppendIso M Δ₀ _).hom, ← hAssoc0,
              Category.assoc, Category.assoc,
              ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
              tensorHom_comp_tensorHom, hRest]
            simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · intro j
      have hnd₀' : (Δ₀ ++ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).Nodup := by
        rwa [← concatCtx_succ]
      have hnd₁' : (Δ₁ ++ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).Nodup := by
        rwa [← concatCtx_succ]
      have hnd₀_tail : (Δ₀ ++ concatCtx fun i ↦ Γs i.succ).Nodup := by
        have h1 := List.nodup_append.mp hnd₀'
        have h2 := List.nodup_append.mp h1.2.1
        exact List.nodup_append.mpr ⟨h1.1, h2.2.1,
          fun a ha b hb ↦ h1.2.2 a ha b (List.mem_append_right _ hb)⟩
      have hnd₁_tail : (Δ₁ ++ concatCtx fun i ↦ Γs i.succ).Nodup := by
        have h1 := List.nodup_append.mp hnd₁'
        have h2 := List.nodup_append.mp h1.2.1
        exact List.nodup_append.mpr ⟨h1.1, h2.2.1,
          fun a ha b hb ↦ h1.2.2 a ha b (List.mem_append_right _ hb)⟩
      have ih := ctxConcatIso_prefix_natural M (fun i ↦ Γs i.succ) j Δ₀ Δ₁ ψ hnd₀_tail hnd₁_tail
      have hU_succ : ∀ (Δ : Ctx chip),
          (fun i : Fin (m + 1) ↦ Function.update Γs j.succ (Δ ++ Γs j.succ) i.succ) =
            Function.update (fun i : Fin (m + 1) ↦ Γs i.succ) j (Δ ++ Γs j.succ) := by
        intro Δ; funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
          simp [Function.update_of_ne hij, Function.update_of_ne hne]
      have hU_zero : ∀ (Δ : Ctx chip),
          Function.update Γs j.succ (Δ ++ Γs j.succ) 0 = Γs 0 := fun Δ ↦
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have hPermS : ∀ (Δ : Ctx chip) (hnd : (Δ ++ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).Nodup),
          (ctxPermIso M (concatCtx_update_perm Γs j.succ Δ)).hom ≫
            (ctxConcatIso M (Function.update Γs j.succ (Δ ++ Γs j.succ))).hom =
          eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs)) ≫
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (swapHeadIso (interpCtx M Δ) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
            (eqToHom (congrArg (interpCtx M) (hU_zero Δ).symm) ⊗ₘ
              ((interpCtxAppendIso M Δ (concatCtx fun i ↦ Γs i.succ)).inv ≫
                (ctxPermIso M (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ)).hom ≫
                (ctxConcatIso M (Function.update (fun i ↦ Γs i.succ) j (Δ ++ Γs j.succ))).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ).symm))) := by
        intro Δ hnd
        have hp1 : (Δ ++ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).Perm
            (Γs 0 ++ (Δ ++ concatCtx fun i ↦ Γs i.succ)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Δ) (l₂ := Γs 0)).append_right
              (concatCtx fun i ↦ Γs i.succ)
        have hp2 : (Γs 0 ++ (Δ ++ concatCtx fun i ↦ Γs i.succ)).Perm
            (Γs 0 ++ concatCtx (Function.update (fun i ↦ Γs i.succ) j (Δ ++ Γs j.succ))) :=
          (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ).append_left (Γs 0)
        have hTrans : (ctxPermIso M (concatCtx_update_perm Γs j.succ Δ)).hom ≫
            eqToHom (congrArg (interpCtx M) (concatCtx_succ _)) =
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs)) ≫
            (ctxPermIso M hp1).hom ≫ (ctxPermIso M hp2).hom ≫
            eqToHom (by rw [hU_zero Δ, hU_succ Δ]) := by
          rw [← Category.assoc (ctxPermIso M hp1).hom, ctxPermIso_trans M hp1 hp2 hnd,
            ctxPermIso_congr M (congrArg (Δ ++ ·) (concatCtx_succ Γs))
              ((concatCtx_succ _).trans (by rw [hU_zero Δ, hU_succ Δ]))]
          simp only [Category.assoc, eqToHom_trans]
        rw [ctxConcatIso_succ₂_hom, ← Category.assoc, hTrans]
        have hAppU : eqToHom (by rw [hU_zero Δ, hU_succ Δ]) ≫
            (interpCtxAppendIso M (Function.update Γs j.succ (Δ ++ Γs j.succ) 0)
              (concatCtx fun i ↦ Function.update Γs j.succ (Δ ++ Γs j.succ) i.succ)).hom ≫
            (interpCtx M (Function.update Γs j.succ (Δ ++ Γs j.succ) 0) ◁
              (ctxConcatIso M fun i ↦ Function.update Γs j.succ (Δ ++ Γs j.succ) i.succ).hom) =
            (interpCtxAppendIso M (Γs 0)
              (concatCtx (Function.update (fun i ↦ Γs i.succ) j (Δ ++ Γs j.succ)))).hom ≫
            (eqToHom (congrArg (interpCtx M) (hU_zero Δ).symm) ⊗ₘ
              ((ctxConcatIso M (Function.update (fun i ↦ Γs i.succ) j (Δ ++ Γs j.succ))).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ).symm))) := by
          have hGen : ∀ (A B : Ctx chip) (Fs Gs : Fin (m + 1) → Ctx chip)
              (hAB : A = B) (hFG : Fs = Gs),
              eqToHom (by subst hAB; subst hFG; rfl) ≫
                (interpCtxAppendIso M A (concatCtx Fs)).hom ≫
                (interpCtx M A ◁ (ctxConcatIso M Fs).hom) =
              (interpCtxAppendIso M B (concatCtx Gs)).hom ≫
                (eqToHom (congrArg (interpCtx M) hAB.symm) ⊗ₘ
                  ((ctxConcatIso M Gs).hom ≫
                    eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                      hFG.symm))) := by
            rintro _ _ _ _ rfl rfl; simp [id_tensorHom]
          exact hGen _ _ _ _ (hU_zero Δ) (hU_succ Δ)
        rw [Category.assoc, Category.assoc, Category.assoc, hAppU]
        have hndA : (Δ ++ Γs 0 ++ concatCtx fun i ↦ Γs i.succ).Nodup := by
          simpa [List.append_assoc] using hnd
        have hsw := ctxPermIso_swap_prefix M Δ (Γs 0) (concatCtx fun i ↦ Γs i.succ) hndA
        have hsw' : (ctxPermIso M hp1).hom ≫
            (interpCtxAppendIso M (Γs 0) (Δ ++ concatCtx fun i ↦ Γs i.succ)).hom =
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (swapHeadIso (interpCtx M Δ) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
            (interpCtx M (Γs 0) ◁
              (interpCtxAppendIso M Δ (concatCtx fun i ↦ Γs i.succ)).inv) := by
          apply (cancel_mono (interpCtx M (Γs 0) ◁
            (interpCtxAppendIso M Δ (concatCtx fun i ↦ Γs i.succ)).hom)).mp
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
            MonoidalCategory.whiskerLeft_id, Category.comp_id]
          exact hsw
        congr 1
        rw [← Category.assoc (ctxPermIso M hp2).hom,
          ctxPermIso_append_right M (Γs 0) (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ),
          Category.assoc, ← Category.assoc (ctxPermIso M hp1).hom (interpCtxAppendIso _ _ _).hom,
          hsw']
        simp only [Category.assoc]
        congr 1; congr 1; congr 1
        rw [← id_tensorHom, ← id_tensorHom, ← Category.assoc, ← Category.assoc,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp]
      rw [hPermS Δ₁ hnd₁']
      conv_rhs => rw [← Category.assoc, hPermS Δ₀ hnd₀']
      have hSplit : ∀ (Δ : Ctx chip),
          (interpCtxAppendIso M Δ (concatCtx Γs)).hom =
          eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs)) ≫
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).hom ≫
            (interpCtx M Δ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs).symm)) := by
        intro Δ
        have hc := concatCtx_succ Γs
        generalize_proofs e1 e2
        revert e1 e2
        rw [hc]
        intro _ _; simp
      have hSplitInv : ∀ (Δ : Ctx chip),
          (interpCtxAppendIso M Δ (concatCtx Γs)).inv =
          (interpCtx M Δ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) ≫
            (interpCtxAppendIso M Δ (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)).inv ≫
            eqToHom (congrArg (fun X ↦ interpCtx M (Δ ++ X)) (concatCtx_succ Γs).symm) := by
        intro Δ
        have hc := concatCtx_succ Γs
        generalize_proofs e1 e2
        revert e1 e2
        rw [hc]
        intro _ _; simp
      rw [hSplit Δ₀, hSplitInv Δ₁]
      simp only [Category.assoc]
      congr 1
      have hmid : (interpCtx M Δ₀ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs).symm)) ≫
          (ψ ▷ interpCtx M (concatCtx Γs)) ≫
          (interpCtx M Δ₁ ◁ eqToHom (congrArg (interpCtx M) (concatCtx_succ Γs))) =
          ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ) := by
        rw [← Category.assoc, ← id_tensorHom, ← tensorHom_id, ← id_tensorHom,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        simp only [Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_refl, tensorHom_id]
      congr 1
      rw [← Category.assoc (interpCtx M Δ₀ ◁ _) (ψ ▷ _),
        ← Category.assoc ((interpCtx M Δ₀ ◁ _) ≫ (ψ ▷ _)) (interpCtx M Δ₁ ◁ _),
        Category.assoc (interpCtx M Δ₀ ◁ _), hmid,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_assoc]
      have hT : tensorHomFn
            (Xs := fun i : Fin (m + 2) ↦
              interpCtx M (Function.update Γs j.succ (Δ₀ ++ Γs j.succ) i))
            (Ys := fun i : Fin (m + 2) ↦
              interpCtx M (Function.update Γs j.succ (Δ₁ ++ Γs j.succ) i))
          (fun i : Fin (m + 2) ↦
          if h : i = j.succ then
            eqToHom (by subst h; simp) ≫
              (interpCtxAppendIso M Δ₀ (Γs j.succ)).hom ≫
              (ψ ▷ interpCtx M (Γs j.succ)) ≫
              (interpCtxAppendIso M Δ₁ (Γs j.succ)).inv ≫
              eqToHom (by subst h; simp)
          else
            eqToHom (by simp [Function.update_of_ne h])) =
          eqToHom (show interpCtx M (Function.update Γs j.succ (Δ₀ ++ Γs j.succ) 0) =
              interpCtx M (Function.update Γs j.succ (Δ₁ ++ Γs j.succ) 0) from
              by rw [hU_zero Δ₀, hU_zero Δ₁]) ⊗ₘ
            (eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) (hU_succ Δ₀)) ≫
              tensorHomFn
                (Xs := fun i : Fin (m + 1) ↦
                  interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₀ ++ Γs j.succ) i))
                (Ys := fun i : Fin (m + 1) ↦
                  interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₁ ++ Γs j.succ) i))
              (fun i : Fin (m + 1) ↦
                if h : i = j then
                  eqToHom (by subst h; simp) ≫
                    (interpCtxAppendIso M Δ₀ (Γs j.succ)).hom ≫
                    (ψ ▷ interpCtx M (Γs j.succ)) ≫
                    (interpCtxAppendIso M Δ₁ (Γs j.succ)).inv ≫
                    eqToHom (by subst h; simp)
                else
                  eqToHom (by simp [Function.update_of_ne h])) ≫
              eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                (hU_succ Δ₁).symm)) := by
        rw [tensorHomFn_succ₂]
        rw [dite_eq_right_of_eq_false (eq_false (Fin.succ_ne_zero j).symm)]
        congr 1
        have h0 := hU_succ Δ₀
        have h1 := hU_succ Δ₁
        have hFun : ∀ (As Bs : Fin (m + 1) → Ctx chip)
            (hA : As = Function.update (fun i ↦ Γs i.succ) j (Δ₀ ++ Γs j.succ))
            (hB : Bs = Function.update (fun i ↦ Γs i.succ) j (Δ₁ ++ Γs j.succ)),
            tensorHomFn
              (Xs := fun i : Fin (m + 1) ↦ interpCtx M (As i))
              (Ys := fun i : Fin (m + 1) ↦ interpCtx M (Bs i))
            (fun i : Fin (m + 1) ↦
              if h : i.succ = j.succ then
                eqToHom (by
                  have hij : i = j := Fin.succ_injective _ h
                  subst hij; rw [hA]; simp) ≫
                  (interpCtxAppendIso M Δ₀ (Γs j.succ)).hom ≫
                  (ψ ▷ interpCtx M (Γs j.succ)) ≫
                  (interpCtxAppendIso M Δ₁ (Γs j.succ)).inv ≫
                  eqToHom (by
                    have hij : i = j := Fin.succ_injective _ h
                    subst hij; rw [hB]; simp)
              else
                eqToHom (by
                  have hne : i ≠ j := fun heq ↦ h (congrArg Fin.succ heq)
                  rw [hA, hB, Function.update_of_ne hne, Function.update_of_ne hne])) =
            eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hA) ≫
              tensorHomFn
                (Xs := fun i : Fin (m + 1) ↦
                  interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₀ ++ Γs j.succ) i))
                (Ys := fun i : Fin (m + 1) ↦
                  interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₁ ++ Γs j.succ) i))
              (fun i : Fin (m + 1) ↦
                if h : i = j then
                  eqToHom (by subst h; simp) ≫
                    (interpCtxAppendIso M Δ₀ (Γs j.succ)).hom ≫
                    (ψ ▷ interpCtx M (Γs j.succ)) ≫
                    (interpCtxAppendIso M Δ₁ (Γs j.succ)).inv ≫
                    eqToHom (by subst h; simp)
                else
                  eqToHom (by simp [Function.update_of_ne h])) ≫
              eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hB.symm) := by
          rintro _ _ rfl rfl
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          congr 1; funext i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
            simp [hij, hne]
        exact hFun _ _ h0 h1
      rw [hT]
      have hnat1 : (ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)) ≫
          (interpCtx M Δ₁ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) =
          (interpCtx M Δ₀ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
          (ψ ▷ (interpCtx M (Γs 0) ⊗ interpCtx M (concatCtx fun i ↦ Γs i.succ))) := by
        rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, ← tensorHom_id,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
      have hnat2 : (ψ ▷ (interpCtx M (Γs 0) ⊗ interpCtx M (concatCtx fun i ↦ Γs i.succ))) ≫
          (swapHeadIso (interpCtx M Δ₁) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom =
          (swapHeadIso (interpCtx M Δ₀) (interpCtx M (Γs 0))
            (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
          (interpCtx M (Γs 0) ◁ (ψ ▷ interpCtx M (concatCtx fun i ↦ Γs i.succ))) := by
        have h := swapHeadIso_natural (Z := interpCtx M (concatCtx fun i ↦ Γs i.succ))
          ψ (𝟙 (interpCtx M (Γs 0))) (𝟙 (interpCtx M (concatCtx fun i ↦ Γs i.succ)))
        rw [id_tensorHom_id, tensorHom_id, tensorHom_id, id_tensorHom] at h
        exact h
      calc (ψ ▷ interpCtx M (Γs 0 ++ concatCtx fun i ↦ Γs i.succ)) ≫
            (interpCtx M Δ₁ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (swapHeadIso (interpCtx M Δ₁) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
            (eqToHom (congrArg (interpCtx M) (hU_zero Δ₁).symm) ⊗ₘ
              ((interpCtxAppendIso M Δ₁ (concatCtx fun i ↦ Γs i.succ)).inv ≫
                (ctxPermIso M (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ₁)).hom ≫
                (ctxConcatIso M
                  (Function.update (fun i ↦ Γs i.succ) j (Δ₁ ++ Γs j.succ))).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ₁).symm)))
          = (interpCtx M Δ₀ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (swapHeadIso (interpCtx M Δ₀) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
            (eqToHom (congrArg (interpCtx M) (hU_zero Δ₁).symm) ⊗ₘ
              ((ψ ▷ interpCtx M (concatCtx fun i ↦ Γs i.succ)) ≫
                (interpCtxAppendIso M Δ₁ (concatCtx fun i ↦ Γs i.succ)).inv ≫
                (ctxPermIso M (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ₁)).hom ≫
                (ctxConcatIso M
                  (Function.update (fun i ↦ Γs i.succ) j (Δ₁ ++ Γs j.succ))).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ₁).symm))) := by
            rw [← Category.assoc (ψ ▷ _), hnat1, Category.assoc, ← Category.assoc (ψ ▷ _),
              hnat2, Category.assoc]
            congr 1; congr 1
            rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        _ = (interpCtx M Δ₀ ◁ (interpCtxAppendIso M (Γs 0) (concatCtx fun i ↦ Γs i.succ)).hom) ≫
            (swapHeadIso (interpCtx M Δ₀) (interpCtx M (Γs 0))
              (interpCtx M (concatCtx fun i ↦ Γs i.succ))).hom ≫
            (eqToHom (congrArg (interpCtx M) (hU_zero Δ₀).symm) ⊗ₘ
              ((interpCtxAppendIso M Δ₀ (concatCtx fun i ↦ Γs i.succ)).inv ≫
                (ctxPermIso M (concatCtx_update_perm (fun i ↦ Γs i.succ) j Δ₀)).hom ≫
                (ctxConcatIso M
                  (Function.update (fun i ↦ Γs i.succ) j (Δ₀ ++ Γs j.succ))).hom ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ₀).symm))) ≫
            (eqToHom (show interpCtx M (Function.update Γs j.succ (Δ₀ ++ Γs j.succ) 0) =
                interpCtx M (Function.update Γs j.succ (Δ₁ ++ Γs j.succ) 0) from
                by rw [hU_zero Δ₀, hU_zero Δ₁]) ⊗ₘ
              (eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) (hU_succ Δ₀)) ≫
                tensorHomFn
                  (Xs := fun i : Fin (m + 1) ↦
                    interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₀ ++ Γs j.succ) i))
                  (Ys := fun i : Fin (m + 1) ↦
                    interpCtx M (Function.update (fun k ↦ Γs k.succ) j (Δ₁ ++ Γs j.succ) i))
                (fun i : Fin (m + 1) ↦
                  if h : i = j then
                    eqToHom (by subst h; simp) ≫
                      (interpCtxAppendIso M Δ₀ (Γs j.succ)).hom ≫
                      (ψ ▷ interpCtx M (Γs j.succ)) ≫
                      (interpCtxAppendIso M Δ₁ (Γs j.succ)).inv ≫
                      eqToHom (by subst h; simp)
                  else
                    eqToHom (by simp [Function.update_of_ne h])) ≫
                eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                  (hU_succ Δ₁).symm))) := by
            congr 1; congr 1
            rw [tensorHom_comp_tensorHom, eqToHom_trans]
            congr 1
            have ih' := congrArg (fun f ↦
              (interpCtxAppendIso M Δ₀ (concatCtx fun i ↦ Γs i.succ)).inv ≫ f ≫
              eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i))
                (hU_succ Δ₁).symm)) ih
            simp only [Category.assoc, Iso.inv_hom_id_assoc] at ih'
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
              using ih'

end Papers.arxiv_2510_03130
