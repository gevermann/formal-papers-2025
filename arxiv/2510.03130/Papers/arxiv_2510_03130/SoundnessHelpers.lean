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

public import Papers.arxiv_2510_03130.SubstSoundness
public import Papers.arxiv_2510_03130.SoundnessComm
public import Papers.arxiv_2510_03130.DefEq
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.Linarith

/-!
# Beta/Eta Soundness, Commuting Wrappers, and Weak-Model Counterexample

This module provides the beta- and eta-rule soundness proofs, commuting-conversion wrapper lemmas
used by `Soundness.lean` (Proposition 10), and the compiling 1-object `ℤ/2` counterexample
(`WeakModel`, `z2WeakModel`, `soundness_fails_without_monoidal_actUnit`) demonstrating that the
monoidality of `λ` and `μ` (implicit in `main.tex:328-354` and made explicit in `Model`) is
necessary for soundness of `η_1`.

## Main definitions

- `WeakModel`, `Z2Obj`, `z2WeakModel`: a 1-object `ℤ/2` counterexample model satisfying all
  explicitly stated axioms of `main.tex:328-346` without monoidality of `actUnit`/`actMul`.

## Main results

- `sound_beta_unit`, `sound_beta_pair`, `sound_beta_box`: semantic soundness of beta rules.
- `sound_eta_unit`, `sound_eta_pair`, `sound_eta_box`: semantic soundness of eta rules.
- `sound_comm_pair_l`, `sound_comm_pair_r`, `sound_comm_box`, `sound_comm_gate`: generic
  commuting-conversion wrappers for `Soundness.lean`.
- `soundness_fails_without_monoidal_actUnit`: witness that `η_1` soundness fails on `z2WeakModel`.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

/-! ### Auxiliary shift-compatibility and context-validity helpers -/

lemma elimShiftCompat_unit_eq (M : ChipModel.{u, w₁, w₂} chip) {Γ : Ctx chip}
    {s : Term chip} {f c₁ c₂ : ℤ} (hc : f + c₁ = c₂) (hs : HasType chip Γ s .unit) :
    ElimShiftCompat M f (by rw [← hc, shiftCtx_add]) (shiftCtx_nil f).symm
      (elimUnitHom M c₁ hs) (elimUnitHom M c₂ hs) := by
  subst hc; exact elimShiftCompat_unit M f c₁ hs

lemma ctxValid_drop_left3 {Γ Δ Θ : Ctx chip} (h : CtxValid (Γ ++ Δ ++ Θ)) :
    CtxValid (Δ ++ Θ) :=
  ctxValid_append_right (by simpa [List.append_assoc] using h)

lemma ctxValid_drop_mid3 {Γ Δ Θ : Ctx chip} (h : CtxValid (Γ ++ Δ ++ Θ)) :
    CtxValid (Γ ++ Θ) := by
  have hp : (Γ ++ Δ ++ Θ).Perm (Δ ++ (Γ ++ Θ)) := by
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := Γ) (l₂ := Δ)).append_right Θ
  exact ctxValid_append_right (ctxValid_of_perm hp h)

lemma ctxValid_shift_sub3 {Γ Δ Θ : Ctx chip} {c d : ℤ}
    (h : CtxValid (shiftCtx c Γ ++ shiftCtx d Δ ++ Θ)) :
    CtxValid (shiftCtx (c - d) Γ ++ Δ) := by
  have h1 : CtxValid (shiftCtx c Γ ++ shiftCtx d Δ) := ctxValid_append_left h
  have heq : shiftCtx d (shiftCtx (c - d) Γ ++ Δ) = shiftCtx c Γ ++ shiftCtx d Δ := by
    simp only [shiftCtx_append, shiftCtx_add]; congr 2; omega
  exact (ctxValid_shiftCtx_iff d _).mp (heq ▸ h1)

lemma ctxValid_of_concat_elem' {n : ℕ} {Γs : Fin n → Ctx chip}
    (h : CtxValid (concatCtx Γs)) (i : Fin n) : CtxValid (Γs i) := by
  have hsub : List.Sublist (Γs i) (concatCtx Γs) := by
    have hmem : Γs i ∈ List.ofFn Γs := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact List.sublist_flatten_of_mem hmem
  exact List.Nodup.sublist (hsub.map Prod.fst) h

/-! ### Beta rules (`beta_unit`, `beta_pair`, `beta_box`) -/

lemma sound_beta_unit (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip}
    (ht : HasType chip Γ t A)
    (hl : HasType chip Γ (.letUnit .unit t) A) :
    interp M hl = interp M ht := by
  have hΓ : shiftCtx 0 ([] : Ctx chip) ++ Γ = Γ := by simp
  have hv : CtxValid (shiftCtx 0 ([] : Ctx chip) ++ Γ) := hΓ.symm ▸ ht.ctxValid
  have hl' : HasType chip (shiftCtx 0 ([] : Ctx chip) ++ Γ) (.letUnit .unit t) A := hΓ.symm ▸ hl
  rw [interp_cast M hΓ rfl hl' hl,
    interp_letUnit M 0 (HasType.unit (chip := chip)) ht hv hl',
    interp_unit M (HasType.unit (chip := chip)), ctxShiftIso_nil_hom, (M.act 0).map_id,
    Category.id_comp]
  change 𝟙 _ ≫ (interpCtxAppendIso M [] Γ).hom ≫
    ((Functor.LaxMonoidal.ε (M.act 0) ≫ Functor.OplaxMonoidal.η (M.act 0)) ▷ interpCtx M Γ) ≫
    (λ_ (interpCtx M Γ)).hom ≫ interp M ht = _
  rw [Category.id_comp, Functor.Monoidal.ε_η, MonoidalCategory.id_whiskerRight, Category.id_comp,
    interpCtxAppendIso_nil_hom, Iso.inv_hom_id_assoc]

lemma sound_beta_pair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    (d : ℤ) (x y : Var) (hxy : x ≠ y) (hyΓ : y ∉ ctxVars Γ)
    (hs : HasType chip Γ s A) (ht : HasType chip Δ t B)
    (hu : HasType chip ((x, d, A) :: (y, d, B) :: Θ) u C)
    (hv : CtxValid (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ))
    (hl : HasType chip (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ) (Term.mkLetPair x y (.pair s t) u) C)
    (hr : HasType chip (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ)
      (Term.subst (Term.subst u x s) y t) C) :
    interp M hl = interp M hr := by
  have hv_st : CtxValid (Γ ++ Δ) := by
    have h1 : CtxValid (shiftCtx d Γ ++ shiftCtx d Δ) := ctxValid_append_left hv
    rw [← shiftCtx_append] at h1
    exact (ctxValid_shiftCtx_iff d _).mp h1
  have hst : HasType chip (Γ ++ Δ) (.pair s t) (.tensor A B) := HasType.pair hs ht hv_st
  have hsh : shiftCtx d Γ ++ shiftCtx d Δ ++ Θ = shiftCtx d (Γ ++ Δ) ++ Θ := by
    rw [shiftCtx_append]
  have hv_lhs : CtxValid (shiftCtx d (Γ ++ Δ) ++ Θ) := hsh ▸ hv
  have hl' : HasType chip (shiftCtx d (Γ ++ Δ) ++ Θ) (Term.mkLetPair x y (.pair s t) u) C :=
    hsh ▸ hl
  have hL : interp M hl = eqToHom (congrArg (interpCtx M) hsh) ≫
      elimAction M (elimPairHom M d x y hst) (interp M hu) := by
    rw [interp_cast M hsh.symm rfl hl' hl, interp_mkLetPair_eq_elimAction M d x y hxy hst hu hv_lhs]
  have hyΘ : y ∉ ctxVars Θ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hu.ctxValid).2).1
  have hv_ux : CtxValid (shiftCtx d Γ ++ (y, d, B) :: Θ) := by
    have hnd := ctxValid_drop_mid3 hv
    have h1 : CtxValid ((y, d, B) :: (shiftCtx d Γ ++ Θ)) := by
      rw [ctxValid_cons_iff]
      refine ⟨?_, hnd⟩
      simp [ctxVars_append, ctxVars_shiftCtx, hyΓ, hyΘ]
    exact ctxValid_of_perm List.perm_middle.symm h1
  have hu_x : HasType chip (shiftCtx d Γ ++ (y, d, B) :: Θ) (Term.subst u x s) C :=
    HasType.subst hs hu hv_ux
  have hR_sub : interp M hr =
      (ctxPermIso M (show (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ).Perm
          (shiftCtx d Δ ++ (shiftCtx d Γ ++ Θ)) by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := shiftCtx d Δ)).append_right Θ)).hom ≫
      (interpCtxAppendIso M (shiftCtx d Δ) (shiftCtx d Γ ++ Θ)).hom ≫
      (((ctxShiftIso M d Δ).hom ≫ (M.act d).map (interp M ht)) ▷ interpCtx M (shiftCtx d Γ ++ Θ)) ≫
      (ctxPermIso M (List.perm_middle (a := (y, d, B)) (l₁ := shiftCtx d Γ) (l₂ := Θ)).symm).hom ≫
      (interpCtxAppendIso M (shiftCtx d Γ) ((y, d, B) :: Θ)).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M ((y, d, B) :: Θ)) ≫
      interp M hu := by
    rw [interp_subst_mid M ht hu_x hv hr, interp_subst M hs hu hv_ux hu_x]
  let ψs : interpCtx M (shiftCtx d Γ) ⟶ (M.act d).obj (interpTy M A) :=
    (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)
  let ψt : interpCtx M (shiftCtx d Δ) ⟶ (M.act d).obj (interpTy M B) :=
    (ctxShiftIso M d Δ).hom ≫ (M.act d).map (interp M ht)
  have hnd : (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ).Nodup := ctxValid_nodup hv
  have hnd' : (shiftCtx d Γ ++ (y, d, B) :: Θ).Nodup := ctxValid_nodup hv_ux
  have hp_comm : (shiftCtx d Γ ++ shiftCtx d Δ ++ Θ).Perm
      (shiftCtx d Δ ++ (shiftCtx d Γ ++ Θ)) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := shiftCtx d Δ)).append_right Θ
  have hMid : (ctxPermIso M hp_comm).hom ≫
      (interpCtxAppendIso M (shiftCtx d Δ) (shiftCtx d Γ ++ Θ)).hom ≫
      (ψt ▷ interpCtx M (shiftCtx d Γ ++ Θ)) ≫
      (ctxPermIso M (List.perm_middle (a := (y, d, B)) (l₁ := shiftCtx d Γ) (l₂ := Θ)).symm).hom ≫
      (interpCtxAppendIso M (shiftCtx d Γ) ((y, d, B) :: Θ)).hom ≫
      (ψs ▷ interpCtx M ((y, d, B) :: Θ)) =
      (interpCtxAppendIso M (shiftCtx d Γ ++ shiftCtx d Δ) Θ).hom ≫
      ((interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom ▷ interpCtx M Θ) ≫
      ((ψs ⊗ₘ ψt) ▷ interpCtx M Θ) ≫
      (α_ ((M.act d).obj (interpTy M A)) ((M.act d).obj (interpTy M B)) (interpCtx M Θ)).hom := by
    have hsw := ctxPermIso_swap_prefix M (shiftCtx d Γ) (shiftCtx d Δ) Θ hnd
    have hsw' : (ctxPermIso M hp_comm).hom ≫
        (interpCtxAppendIso M (shiftCtx d Δ) (shiftCtx d Γ ++ Θ)).hom =
        eqToHom (congrArg (interpCtx M) (List.append_assoc (shiftCtx d Γ) (shiftCtx d Δ) Θ)) ≫
        (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ ++ Θ)).hom ≫
        (interpCtx M (shiftCtx d Γ) ◁ (interpCtxAppendIso M (shiftCtx d Δ) Θ).hom) ≫
        (swapHeadIso (interpCtx M (shiftCtx d Γ)) (interpCtx M (shiftCtx d Δ))
          (interpCtx M Θ)).hom ≫
        (interpCtx M (shiftCtx d Δ) ◁ (interpCtxAppendIso M (shiftCtx d Γ) Θ).inv) := by
      apply (cancel_mono (interpCtx M (shiftCtx d Δ) ◁
        (interpCtxAppendIso M (shiftCtx d Γ) Θ).hom)).mp
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rw [ctxPermIso_congr M (List.append_assoc (shiftCtx d Γ) (shiftCtx d Δ) Θ) rfl
        (hp := hp_comm), Category.assoc, eqToHom_refl, Category.comp_id, hsw]
    have hpm2 := ctxPermIso_perm_middle_symm M (y, d, B) (shiftCtx d Γ) Θ
      ((List.perm_middle.nodup_iff).mp hnd')
    have hpm3 : (ctxPermIso M (List.perm_middle (a := (y, d, B)) (l₁ := shiftCtx d Γ)
          (l₂ := Θ)).symm).hom ≫
        (interpCtxAppendIso M (shiftCtx d Γ) ((y, d, B) :: Θ)).hom =
        ((M.act d).obj (interpTy M B) ◁ (interpCtxAppendIso M (shiftCtx d Γ) Θ).hom) ≫
        (swapHeadIso ((M.act d).obj (interpTy M B)) (interpCtx M (shiftCtx d Γ))
          (interpCtx M Θ)).hom := by
      simpa using hpm2
    have hNat1 : (interpCtx M (shiftCtx d Δ) ◁ (interpCtxAppendIso M (shiftCtx d Γ) Θ).inv) ≫
        (ψt ▷ interpCtx M (shiftCtx d Γ ++ Θ)) ≫
        ((M.act d).obj (interpTy M B) ◁ (interpCtxAppendIso M (shiftCtx d Γ) Θ).hom) =
        (ψt ▷ (interpCtx M (shiftCtx d Γ) ⊗ interpCtx M Θ)) := by
      rw [← id_tensorHom, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.id_comp,
        Iso.inv_hom_id, tensorHom_id]
    have hNat2 : (swapHeadIso (interpCtx M (shiftCtx d Γ)) (interpCtx M (shiftCtx d Δ))
          (interpCtx M Θ)).hom ≫
        (ψt ▷ (interpCtx M (shiftCtx d Γ) ⊗ interpCtx M Θ)) ≫
        (swapHeadIso ((M.act d).obj (interpTy M B)) (interpCtx M (shiftCtx d Γ))
          (interpCtx M Θ)).hom =
        (interpCtx M (shiftCtx d Γ) ◁ (ψt ▷ interpCtx M Θ)) := by
      have h := swapHeadIso_natural (Z := interpCtx M Θ)
        (𝟙 (interpCtx M (shiftCtx d Γ))) ψt (𝟙 (interpCtx M Θ))
      rw [id_tensorHom_id, id_tensorHom, tensorHom_id, tensorHom_id] at h
      have h' := congrArg (· ≫ (swapHeadIso ((M.act d).obj (interpTy M B))
        (interpCtx M (shiftCtx d Γ)) (interpCtx M Θ)).hom) h
      simp only [Category.assoc, swapHeadIso_self, Category.comp_id] at h'
      exact h'.symm
    have hA : (interpCtxAppendIso M (shiftCtx d Γ ++ shiftCtx d Δ) Θ).hom ≫
        ((interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom ▷ interpCtx M Θ) =
        eqToHom (congrArg (interpCtx M) (List.append_assoc (shiftCtx d Γ) (shiftCtx d Δ) Θ)) ≫
        (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ ++ Θ)).hom ≫
        (interpCtx M (shiftCtx d Γ) ◁ (interpCtxAppendIso M (shiftCtx d Δ) Θ).hom) ≫
        (α_ (interpCtx M (shiftCtx d Γ)) (interpCtx M (shiftCtx d Δ)) (interpCtx M Θ)).inv := by
      have h := congrArg (· ≫ (α_ (interpCtx M (shiftCtx d Γ)) (interpCtx M (shiftCtx d Δ))
        (interpCtx M Θ)).inv) (interpCtxAppendIso_assoc M (shiftCtx d Γ) (shiftCtx d Δ) Θ)
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
      exact h.symm
    rw [← Category.assoc (interpCtxAppendIso M (shiftCtx d Γ ++ shiftCtx d Δ) Θ).hom, hA,
      Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (α_ _ _ _).inv, ← tensorHom_id (ψs ⊗ₘ ψt),
      ← MonoidalCategory.associator_inv_naturality,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hSplit : (interpCtx M (shiftCtx d Γ) ◁ (ψt ▷ interpCtx M Θ)) ≫
        (ψs ▷ ((M.act d).obj (interpTy M B) ⊗ interpCtx M Θ)) =
        (ψs ⊗ₘ (ψt ⊗ₘ 𝟙 (interpCtx M Θ))) := by
      rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [← Category.assoc (ctxPermIso M hp_comm).hom, hsw']
    simp only [Category.assoc]
    congr 1; congr 1; congr 1
    rw [← Category.assoc (ctxPermIso M _).hom, hpm3]
    simp only [Category.assoc]
    have hNat1' := congrArg (· ≫ (swapHeadIso ((M.act d).obj (interpTy M B))
      (interpCtx M (shiftCtx d Γ)) (interpCtx M Θ)).hom ≫ ψs ▷ interpCtx M ((y, d, B) :: Θ)) hNat1
    have hNat2' := congrArg (· ≫ ψs ▷ interpCtx M ((y, d, B) :: Θ)) hNat2
    simp only [Category.assoc] at hNat1' hNat2'
    rw [hNat1', hNat2']
    exact hSplit
  have hPair : eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ).symm) ≫
      elimPairHom M d x y hst =
      (interpCtxAppendIso M (shiftCtx d Γ) (shiftCtx d Δ)).hom ≫
      (ψs ⊗ₘ ψt) ≫
      ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv) := by
    rw [elimPairHom_eq]
    have hshA := congrArg (eqToHom (congrArg (interpCtx M) (shiftCtx_append d Γ Δ).symm) ≫ ·)
      (ctxShiftIso_append M d Γ Δ)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hshA
    rw [interp_pair M hs ht hv_st hst, (M.act d).map_comp]
    have hshA' := congrArg (· ≫ (M.act d).map (interp M hs ⊗ₘ interp M ht) ≫
      Functor.OplaxMonoidal.δ (M.act d) (interpTy M A) (interpTy M B) ≫
      ((M.act d).obj (interpTy M A) ◁ (ρ_ ((M.act d).obj (interpTy M B))).inv)) hshA
    simp only [Category.assoc] at hshA' ⊢
    rw [← hshA']
    congr 1
    rw [← Category.assoc (Functor.LaxMonoidal.μ (M.act d) _ _),
      ← Functor.LaxMonoidal.μ_natural, Category.assoc,
      ← Category.assoc (Functor.LaxMonoidal.μ (M.act d) _ _),
      Functor.Monoidal.μ_δ, Category.id_comp,
      ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
  rw [hL, hR_sub]
  simp only [elimAction_eq]
  have hGen : ∀ (X : Ctx chip) (hX : X = shiftCtx d (Γ ++ Δ)),
      eqToHom (congrArg (fun Z ↦ interpCtx M (Z ++ Θ)) hX) ≫
        (interpCtxAppendIso M (shiftCtx d (Γ ++ Δ)) Θ).hom =
      (interpCtxAppendIso M X Θ).hom ≫
        (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M Θ) := by
    rintro _ rfl; simp
  rw [← Category.assoc (eqToHom _),
    hGen (shiftCtx d Γ ++ shiftCtx d Δ) (shiftCtx_append d Γ Δ).symm,
    Category.assoc, ← Category.assoc (eqToHom _ ▷ _), ← MonoidalCategory.comp_whiskerRight,
    hPair, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc (_ ▷ interpCtx M Θ) (interpCtxAppendIso M [(x, d, A), (y, d, B)] Θ).inv,
    interpCtxAppendIso_pair_inv]
  have hMid' := congrArg (· ≫ interp M hu) hMid
  simp only [Category.assoc] at hMid'
  rw [hMid']

lemma sound_beta_box (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {s t : Term chip} {A B : Ty chip}
    (d e : ℤ) (x : Var)
    (hs : HasType chip Γ s A) (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx e Γ ++ Δ))
    (hl : HasType chip (shiftCtx e Γ ++ Δ) (Term.mkLetBox d x (.box d s) t) B)
    (hr : HasType chip (shiftCtx e Γ ++ Δ) (Term.subst t x s) B) :
    interp M hl = interp M hr := by
  have hs_box : HasType chip (shiftCtx d Γ) (.box d s) (.box d A) := HasType.box d hs
  have hsh : shiftCtx e Γ = shiftCtx (e - d) (shiftCtx d Γ) := by
    rw [shiftCtx_add, sub_add_cancel]
  have hctx : shiftCtx e Γ ++ Δ = shiftCtx (e - d) (shiftCtx d Γ) ++ Δ := by rw [hsh]
  have hv_lhs : CtxValid (shiftCtx (e - d) (shiftCtx d Γ) ++ Δ) := hctx ▸ hv
  have hl' : HasType chip (shiftCtx (e - d) (shiftCtx d Γ) ++ Δ)
      (Term.mkLetBox d x (.box d s) t) B := hctx ▸ hl
  have hL : interp M hl = eqToHom (congrArg (interpCtx M) hctx) ≫
      elimAction M (elimBoxHom M d e x hs_box) (interp M ht) := by
    rw [interp_cast M hctx.symm rfl hl' hl, interp_mkLetBox_eq_elimAction M d e x hs_box ht hv_lhs]
  have hShift : eqToHom (congrArg (interpCtx M) hsh) ≫
      (ctxShiftIso M (e - d) (shiftCtx d Γ)).hom ≫
      (M.act (e - d)).map (ctxShiftIso M d Γ).hom ≫
      (M.actMulEq (sub_add_cancel e d)).hom.app (interpCtx M Γ) =
      (ctxShiftIso M e Γ).hom := by
    have hGen : ∀ (k : ℤ) (hk : (e - d) + d = k),
        eqToHom (show interpCtx M (shiftCtx k Γ) =
            interpCtx M (shiftCtx (e - d) (shiftCtx d Γ)) from by rw [← hk, shiftCtx_add]) ≫
          (ctxShiftIso M (e - d) (shiftCtx d Γ)).hom ≫
          (M.act (e - d)).map (ctxShiftIso M d Γ).hom ≫
          (M.actMulEq hk).hom.app (interpCtx M Γ) =
        (ctxShiftIso M k Γ).hom := by
      rintro _ rfl
      rw [M.actMulEq_rfl]
      exact ctxShiftIso_add M (e - d) d Γ
    exact hGen e (sub_add_cancel e d)
  have hBox : eqToHom (congrArg (interpCtx M) hsh) ≫ elimBoxHom M d e x hs_box =
      (ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs) ≫
      (ρ_ ((M.act e).obj (interpTy M A))).inv := by
    rw [elimBoxHom_eq]
    have hnat : (M.act (e - d)).map ((M.act d).map (interp M hs)) ≫
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpTy M A) =
        (M.actMulEq (sub_add_cancel e d)).hom.app (interpCtx M Γ) ≫
        (M.act e).map (interp M hs) :=
      (M.actMulEq (sub_add_cancel e d)).hom.naturality (interp M hs)
    have hnat' := congrArg (· ≫ (ρ_ ((M.act e).obj (interpTy M A))).inv) hnat
    simp only [Category.assoc] at hnat'
    rw [interp_box M d hs hs_box, (M.act (e - d)).map_comp, Category.assoc, hnat']
    have hShift' := congrArg (· ≫ (M.act e).map (interp M hs) ≫
      (ρ_ ((M.act e).obj (interpTy M A))).inv) hShift
    simpa only [Category.assoc] using hShift'
  rw [hL, interp_subst M hs ht hv hr]
  simp only [elimAction_eq]
  have hGen : ∀ (X : Ctx chip) (hX : X = shiftCtx (e - d) (shiftCtx d Γ)),
      eqToHom (congrArg (fun Z ↦ interpCtx M (Z ++ Δ)) hX) ≫
        (interpCtxAppendIso M (shiftCtx (e - d) (shiftCtx d Γ)) Δ).hom =
      (interpCtxAppendIso M X Δ).hom ≫
        (eqToHom (congrArg (interpCtx M) hX) ▷ interpCtx M Δ) := by
    rintro _ rfl; simp
  rw [← Category.assoc (eqToHom _), hGen (shiftCtx e Γ) hsh, Category.assoc,
    ← Category.assoc (eqToHom _ ▷ _), ← MonoidalCategory.comp_whiskerRight, hBox,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
    Category.assoc, Category.assoc,
    ← Category.assoc (_ ▷ interpCtx M Δ) (interpCtxAppendIso M [(x, e, A)] Δ).inv,
    interpCtxAppendIso_singleton_inv, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]

/-! ### Eta rules (`eta_unit`, `eta_pair`, `eta_box`) -/

lemma sound_eta_unit (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip}
    (ht : HasType chip Γ t .unit)
    (hl : HasType chip Γ (.letUnit t .unit) .unit) :
    interp M hl = interp M ht := by
  have hctx : Γ = shiftCtx 0 Γ ++ ([] : Ctx chip) := by rw [List.append_nil, shiftCtx_zero]
  have hv : CtxValid (shiftCtx 0 Γ ++ ([] : Ctx chip)) := hctx ▸ ht.ctxValid
  have hl' : HasType chip (shiftCtx 0 Γ ++ ([] : Ctx chip)) (.letUnit t .unit) .unit := hctx ▸ hl
  have hlu : (λ_ (𝟙_ M.Obj)).hom = (ρ_ (𝟙_ M.Obj)).hom := by monoidal_coherence
  rw [interp_cast M hctx.symm rfl hl' hl, interp_letUnit M 0 ht (HasType.unit (chip := chip)) hv,
    interp_unit M (HasType.unit (chip := chip)), Category.comp_id]
  change eqToHom _ ≫ (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom ≫
    (((ctxShiftIso M 0 Γ).hom ≫ (M.act 0).map (interp M ht) ≫ Functor.OplaxMonoidal.η (M.act 0)) ▷
      𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom = _
  rw [hlu, MonoidalCategory.rightUnitor_naturality,
    ← Category.assoc (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom,
    interpCtxAppendIso_nil_right M (shiftCtx 0 Γ), ← M.actUnit_inv_unit]
  have hnat : (M.act 0).map (interp M ht) ≫ M.actUnit.inv.app (𝟙_ M.Obj) =
      M.actUnit.inv.app (interpCtx M Γ) ≫ interp M ht := by
    simpa only [Functor.id_obj, Functor.id_map] using M.actUnit.inv.naturality (interp M ht)
  rw [hnat, ← Category.assoc (ctxShiftIso M 0 Γ).hom, ← ctxShiftIso_zero M Γ,
    Category.assoc (eqToHom _), Iso.hom_inv_id_app]
  simp only [Functor.id_obj, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma sound_eta_pair (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A B : Ty chip}
    (ht : HasType chip Γ t (.tensor A B))
    (hl : HasType chip Γ (.letPair t (.pair (.bvar 0) (.bvar 1))) (.tensor A B)) :
    interp M hl = interp M ht := by
  let x : Var := 0
  let y : Var := 1
  have hxy : x ≠ y := by decide
  have hpair_raw : HasType chip [(x, 0, A), (y, 0, B)] (.pair (.fvar x) (.fvar y)) (.tensor A B) :=
    HasType.pair (HasType.var x A) (HasType.var y B) (by simp [ctxValid_cons_iff, x, y])
  have hopen : Term.open2 (.pair (.bvar 0) (.bvar 1) : Term chip) (.fvar x) (.fvar y) =
      .pair (.fvar x) (.fvar y) := by simp [Term.open2_eq]
  have hpair : HasType chip [(x, 0, A), (y, 0, B)]
      (Term.open2 (.pair (.bvar 0) (.bvar 1) : Term chip) (.fvar x) (.fvar y)) (.tensor A B) :=
    hopen.symm ▸ hpair_raw
  have hctx : Γ = shiftCtx 0 Γ ++ ([] : Ctx chip) := by rw [List.append_nil, shiftCtx_zero]
  have hv : CtxValid (shiftCtx 0 Γ ++ ([] : Ctx chip)) := hctx ▸ ht.ctxValid
  have hl' : HasType chip (shiftCtx 0 Γ ++ ([] : Ctx chip))
      (.letPair t (.pair (.bvar 0) (.bvar 1))) (.tensor A B) := hctx ▸ hl
  have hBody : (α_ ((M.act 0).obj (interpTy M A)) ((M.act 0).obj (interpTy M B)) (𝟙_ M.Obj)).hom ≫
      interp M hpair =
      (ρ_ ((M.act 0).obj (interpTy M A) ⊗ (M.act 0).obj (interpTy M B))).hom ≫
      (M.actUnit.inv.app (interpTy M A) ⊗ₘ M.actUnit.inv.app (interpTy M B)) := by
    rw [interp_cast M rfl hopen.symm hpair_raw hpair, eqToHom_refl, Category.id_comp,
      interp_pair M (HasType.var x A) (HasType.var y B)
        (by simp [ctxValid_cons_iff, x, y]) hpair_raw,
      interp_var M x A (HasType.var x A), interp_var M y B (HasType.var y B)]
    have hApp : (interpCtxAppendIso M [(x, 0, A)] [(y, 0, B)]).hom =
        ((M.act 0).obj (interpTy M A) ◁ (λ_ (interpCtx M [(y, 0, B)])).inv) ≫
        (α_ ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) (interpCtx M [(y, 0, B)])).inv := by
      rw [interpCtxAppendIso_cons_hom, interpCtxAppendIso_nil_hom]
    rw [hApp]
    have h1 : (α_ ((M.act 0).obj (interpTy M A)) ((M.act 0).obj (interpTy M B)) (𝟙_ M.Obj)).hom ≫
        ((M.act 0).obj (interpTy M A) ◁ (λ_ ((M.act 0).obj (interpTy M B) ⊗ 𝟙_ M.Obj)).inv) ≫
        (α_ ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj)
          ((M.act 0).obj (interpTy M B) ⊗ 𝟙_ M.Obj)).inv ≫
        ((ρ_ ((M.act 0).obj (interpTy M A))).hom ⊗ₘ (ρ_ ((M.act 0).obj (interpTy M B))).hom) =
        (ρ_ ((M.act 0).obj (interpTy M A) ⊗ (M.act 0).obj (interpTy M B))).hom := by
      monoidal_coherence
    have h1' := congrArg (· ≫ (M.actUnit.inv.app (interpTy M A) ⊗ₘ
      M.actUnit.inv.app (interpTy M B))) h1
    simp only [Category.assoc] at h1'
    rw [← tensorHom_comp_tensorHom]
    simpa only [Category.assoc] using h1'
  rw [interp_cast M hctx.symm rfl hl' hl,
    interp_letPair M 0 x y hxy (by simp) (by simp) (by simp) (by simp)
      ht hpair hv hl']
  rw [hBody, ← Category.assoc (_ ▷ 𝟙_ M.Obj), MonoidalCategory.rightUnitor_naturality,
    Category.assoc, Category.assoc, Category.assoc, M.actUnit_inv_tensor,
    ← Category.assoc (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom,
    interpCtxAppendIso_nil_right M (shiftCtx 0 Γ)]
  have hnat : (M.act 0).map (interp M ht) ≫ M.actUnit.inv.app (interpTy M A ⊗ interpTy M B) =
      M.actUnit.inv.app (interpCtx M Γ) ≫ interp M ht := by
    simpa only [Functor.id_obj, Functor.id_map] using M.actUnit.inv.naturality (interp M ht)
  rw [hnat, ← Category.assoc (ctxShiftIso M 0 Γ).hom, ← ctxShiftIso_zero M Γ,
    Category.assoc (eqToHom _), Iso.hom_inv_id_app]
  simp only [Functor.id_obj, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma sound_eta_box (M : ChipModel.{u, w₁, w₂} chip)
    {Γ : Ctx chip} {t : Term chip} {A : Ty chip} (d : ℤ)
    (ht : HasType chip Γ t (.box d A))
    (hl : HasType chip Γ (.letBox d t (.box d (.bvar 0))) (.box d A)) :
    interp M hl = interp M ht := by
  let x : Var := 0
  have hbox_raw : HasType chip (shiftCtx d [(x, 0, A)]) (.box d (.fvar x)) (.box d A) :=
    HasType.box d (HasType.var x A)
  have hsh_x : shiftCtx d [(x, 0, A)] = [(x, d, A)] := by simp
  have hopen : Term.open1 (.box d (.bvar 0) : Term chip) (.fvar x) = .box d (.fvar x) := by
    simp [Term.open1_eq]
  have hbox : HasType chip [(x, d, A)]
      (Term.open1 (.box d (.bvar 0) : Term chip) (.fvar x)) (.box d A) := by
    rw [hopen, ← hsh_x]; exact hbox_raw
  have hctx : Γ = shiftCtx (d - d) Γ ++ ([] : Ctx chip) := by
    rw [List.append_nil, sub_self, shiftCtx_zero]
  have hv : CtxValid (shiftCtx (d - d) Γ ++ ([] : Ctx chip)) := hctx ▸ ht.ctxValid
  have hl' : HasType chip (shiftCtx (d - d) Γ ++ ([] : Ctx chip))
      (.letBox d t (.box d (.bvar 0))) (.box d A) := hctx ▸ hl
  have hBody : interp M hbox = (ρ_ ((M.act d).obj (interpTy M A))).hom := by
    rw [interp_cast M hsh_x hopen.symm hbox_raw hbox, interp_box M d (HasType.var x A) hbox_raw,
      interp_var M x A (HasType.var x A), (M.act d).map_comp]
    have hCons : eqToHom (congrArg (interpCtx M) hsh_x.symm) ≫
        (ctxShiftIso M d [(x, 0, A)]).hom =
        ((M.actMulEq (add_zero d)).inv.app (interpTy M A) ⊗ₘ Functor.LaxMonoidal.ε (M.act d)) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) := by
      have hGen : ∀ (k : ℤ) (hk : d + 0 = k),
          eqToHom (show interpCtx M [(x, k, A)] = interpCtx M (shiftCtx d [(x, 0, A)]) from by
              rw [← hk]; simp) ≫
            (ctxShiftIso M d [(x, 0, A)]).hom =
          ((M.actMulEq hk).inv.app (interpTy M A) ⊗ₘ Functor.LaxMonoidal.ε (M.act d)) ≫
            Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) := by
        rintro _ rfl
        rw [M.actMulEq_rfl]
        change 𝟙 _ ≫ (ctxShiftIso M d [(x, 0, A)]).hom = _
        rw [Category.id_comp, ctxShiftIso_cons_hom, ctxShiftIso_nil_hom]; rfl
      exact hGen d (add_zero d)
    have hsplit : ((M.actMulEq (add_zero d)).inv.app (interpTy M A) ⊗ₘ
          Functor.LaxMonoidal.ε (M.act d)) =
        ((M.actMulEq (add_zero d)).inv.app (interpTy M A) ▷ 𝟙_ M.Obj) ≫
        ((M.act d).obj ((M.act 0).obj (interpTy M A)) ◁ Functor.LaxMonoidal.ε (M.act d)) := by
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom]
      simp only [Functor.comp_obj, Category.comp_id, Category.id_comp]
    have hru' : ((M.act d).obj ((M.act 0).obj (interpTy M A)) ◁ Functor.LaxMonoidal.ε (M.act d)) ≫
        Functor.LaxMonoidal.μ (M.act d) ((M.act 0).obj (interpTy M A)) (𝟙_ M.Obj) ≫
        (M.act d).map (ρ_ ((M.act 0).obj (interpTy M A))).hom =
        (ρ_ ((M.act d).obj ((M.act 0).obj (interpTy M A)))).hom :=
      (Functor.LaxMonoidal.right_unitality (M.act d) ((M.act 0).obj (interpTy M A))).symm
    rw [← Category.assoc (eqToHom _), hCons, hsplit]
    simp only [Category.assoc]
    rw [← Category.assoc ((M.act d).obj _ ◁ _), ← Category.assoc _ ((M.act d).map _),
      Category.assoc ((M.act d).obj _ ◁ _), hru', ← Category.assoc,
      MonoidalCategory.rightUnitor_naturality, Category.assoc,
      M.actMulEq_inv_zero_right d (interpTy M A), ← (M.act d).map_comp, Iso.hom_inv_id_app,
      (M.act d).map_id]
    simp only [Functor.id_obj, Category.comp_id]
  have hStep : ∀ (z : ℤ) (hz : z = 0),
      eqToHom (show interpCtx M Γ = interpCtx M (shiftCtx z Γ ++ []) from by
          rw [hz, List.append_nil, shiftCtx_zero]) ≫
        (interpCtxAppendIso M (shiftCtx z Γ) []).hom ≫
        (((ctxShiftIso M z Γ).hom ≫ (M.act z).map (interp M ht) ≫
          (M.actMulEq (show z + d = d by rw [hz, zero_add])).hom.app (interpTy M A)) ▷
            𝟙_ M.Obj) ≫
        (ρ_ ((M.act d).obj (interpTy M A))).hom =
      interp M ht := by
    rintro _ rfl
    rw [M.actMulEq_zero_left d (interpTy M A), MonoidalCategory.rightUnitor_naturality,
      ← Category.assoc (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom,
      interpCtxAppendIso_nil_right M (shiftCtx 0 Γ)]
    have hnat : (M.act 0).map (interp M ht) ≫ M.actUnit.inv.app ((M.act d).obj (interpTy M A)) =
        M.actUnit.inv.app (interpCtx M Γ) ≫ interp M ht := by
      simpa only [Functor.id_obj, Functor.id_map] using M.actUnit.inv.naturality (interp M ht)
    rw [hnat, ← Category.assoc (ctxShiftIso M 0 Γ).hom, ← ctxShiftIso_zero M Γ,
      Category.assoc (eqToHom _), Iso.hom_inv_id_app]
    simp only [Functor.id_obj, Category.comp_id, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  rw [interp_cast M hctx.symm rfl hl' hl,
    interp_letBox M d d x (by simp) (by simp) ht hbox hv hl', hBody]
  exact hStep (d - d) (sub_self d)

/-! ### Generic wrappers for commuting conversions -/

lemma sound_comm_pair_l (M : ChipModel.{u, w₁, w₂} chip)
    {S P Δ Θ : Ctx chip} {s s' t u : Term chip} {A B : Ty chip}
    (φ : interpCtx M S ⟶ interpCtx M P)
    (ht : HasType chip (P ++ Δ) t A) (hu : HasType chip Θ u B)
    (h_tu : HasType chip (P ++ (Δ ++ Θ)) (.pair t u) (.tensor A B))
    (h_lhs : HasType chip (S ++ Δ ++ Θ) s (.tensor A B))
    (h_rhs : HasType chip (S ++ Δ ++ Θ) s' (.tensor A B))
    (hL : interp M h_lhs =
      eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
        elimAction M φ (interp M h_tu))
    (hR : interp M h_rhs =
      (interpCtxAppendIso M (S ++ Δ) Θ).hom ≫ (elimAction M φ (interp M ht) ⊗ₘ interp M hu)) :
    interp M h_lhs = interp M h_rhs := by
  have hv_tu : CtxValid ((P ++ Δ) ++ Θ) := by
    simpa [List.append_assoc] using h_tu.ctxValid
  have h_tu' : HasType chip ((P ++ Δ) ++ Θ) (.pair t u) (.tensor A B) :=
    HasType.pair ht hu hv_tu
  rw [hL, interp_cast M (List.append_assoc P Δ Θ) rfl h_tu' h_tu,
    interp_pair M ht hu hv_tu h_tu', hR]
  exact elimAction_pair_l M φ (interp M ht) (interp M hu)

lemma sound_comm_pair_r (M : ChipModel.{u, w₁, w₂} chip)
    {S P Δ Θ : Ctx chip} {s s' t u : Term chip} {A B : Ty chip}
    (φ : interpCtx M S ⟶ interpCtx M P)
    (ht : HasType chip Δ t A) (hu : HasType chip (P ++ Θ) u B)
    (h_tu : HasType chip (P ++ (Δ ++ Θ)) (.pair t u) (.tensor A B))
    (h_lhs : HasType chip (S ++ Δ ++ Θ) s (.tensor A B))
    (h_rhs : HasType chip (S ++ Δ ++ Θ) s' (.tensor A B))
    (hpS : (S ++ Δ ++ Θ).Perm (Δ ++ (S ++ Θ)))
    (hpP : (P ++ (Δ ++ Θ)).Perm (Δ ++ (P ++ Θ)))
    (hL : interp M h_lhs =
      eqToHom (congrArg (interpCtx M) (List.append_assoc S Δ Θ)) ≫
        elimAction M φ (interp M h_tu))
    (hR : interp M h_rhs =
      (ctxPermIso M hpS).hom ≫ (interpCtxAppendIso M Δ (S ++ Θ)).hom ≫
        (interp M ht ⊗ₘ elimAction M φ (interp M hu))) :
    interp M h_lhs = interp M h_rhs := by
  have hv_tu : CtxValid (Δ ++ (P ++ Θ)) := ctxValid_of_perm hpP h_tu.ctxValid
  have h_tu' : HasType chip (Δ ++ (P ++ Θ)) (.pair t u) (.tensor A B) := HasType.pair ht hu hv_tu
  rw [hL, interp_perm M hpP h_tu h_tu', interp_pair M ht hu hv_tu h_tu', hR]
  exact elimAction_pair_r M φ (interp M ht) (interp M hu)
    (ctxValid_nodup h_lhs.ctxValid)
    (ctxValid_nodup (by simpa [List.append_assoc] using h_tu.ctxValid)) hpS hpP

lemma sound_comm_box (M : ChipModel.{u, w₁, w₂} chip) (f : ℤ)
    {S S' P P' Δ : Ctx chip} {s s' t : Term chip} {A : Ty chip}
    (hS : S' = shiftCtx f S) (hP : P' = shiftCtx f P)
    (φ : interpCtx M S ⟶ interpCtx M P) (φ' : interpCtx M S' ⟶ interpCtx M P')
    (hcompat : ElimShiftCompat M f hS hP φ φ')
    (ht : HasType chip (P ++ Δ) t A)
    (h_bt : HasType chip (P' ++ shiftCtx f Δ) (.box f t) (.box f A))
    (h_lhs : HasType chip (S' ++ shiftCtx f Δ) s (.box f A))
    (h_rhs : HasType chip (S' ++ shiftCtx f Δ) s' (.box f A))
    (hL : interp M h_lhs = elimAction M φ' (interp M h_bt))
    (hR : interp M h_rhs =
      eqToHom (show interpCtx M (S' ++ shiftCtx f Δ) = interpCtx M (shiftCtx f (S ++ Δ)) from by
          rw [hS, shiftCtx_append]) ≫
        (ctxShiftIso M f (S ++ Δ)).hom ≫ (M.act f).map (elimAction M φ (interp M ht))) :
    interp M h_lhs = interp M h_rhs := by
  have h_bt' : HasType chip (shiftCtx f (P ++ Δ)) (.box f t) (.box f A) := HasType.box f ht
  have hEqP : P' ++ shiftCtx f Δ = shiftCtx f (P ++ Δ) := by rw [hP, shiftCtx_append]
  rw [hL, interp_cast M hEqP.symm rfl h_bt' h_bt, interp_box M f ht h_bt', hR]
  exact elimAction_box M f hS hP φ φ' hcompat (interp M ht)

lemma sound_comm_gate (M : ChipModel.{u, w₁, w₂} chip)
    (g : chip.G) (i₀ : Fin (chip.arity g))
    {S S' P P' : Ctx chip} (Δs : Fin (chip.arity g) → Ctx chip)
    (ts : Fin (chip.arity g) → Term chip) (e_i₀ : Term chip) {s : Term chip}
    (hS : S' = shiftCtx (-(chip.duration g : ℤ)) S)
    (hP : P' = shiftCtx (-(chip.duration g : ℤ)) P)
    (φ : interpCtx M S ⟶ interpCtx M P) (φ' : interpCtx M S' ⟶ interpCtx M P')
    (hcompat : ElimShiftCompat M (-(chip.duration g : ℤ)) hS hP φ φ')
    (ht_i₀ : HasType chip (P ++ Δs i₀) (ts i₀) (.qubit (chip.qubits g i₀)))
    (ht_rest : ∀ i, i ≠ i₀ → HasType chip (Δs i) (ts i) (.qubit (chip.qubits g i)))
    (he_i₀ : HasType chip (S ++ Δs i₀) e_i₀ (.qubit (chip.qubits g i₀)))
    (he_eq : interp M he_i₀ = elimAction M φ (interp M ht_i₀))
    (h_gP : HasType chip (P' ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
      (.gate g ts) (gateOutTy g))
    (h_lhs : HasType chip (S' ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
      s (gateOutTy g))
    (h_rhs : HasType chip (S' ++ concatCtx fun i ↦ shiftCtx (-(chip.duration g : ℤ)) (Δs i))
      (.gate g (Function.update ts i₀ e_i₀)) (gateOutTy g))
    (hL : interp M h_lhs = elimAction M φ' (interp M h_gP)) :
    interp M h_lhs = interp M h_rhs := by
  let dg : ℤ := -(chip.duration g : ℤ)
  let Δs_sh : Fin (chip.arity g) → Ctx chip := fun i ↦ shiftCtx dg (Δs i)
  let Γs_P : Fin (chip.arity g) → Ctx chip := Function.update Δs i₀ (P ++ Δs i₀)
  let Γs_S : Fin (chip.arity g) → Ctx chip := Function.update Δs i₀ (S ++ Δs i₀)
  have hEqP : Function.update Δs_sh i₀ (P' ++ Δs_sh i₀) = fun i ↦ shiftCtx dg (Γs_P i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [Δs_sh, Γs_P, hP, dg, shiftCtx_append]
    · simp [Δs_sh, Γs_P, Function.update_of_ne hi]
  have hEqS : Function.update Δs_sh i₀ (S' ++ Δs_sh i₀) = fun i ↦ shiftCtx dg (Γs_S i) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp [Δs_sh, Γs_S, hS, dg, shiftCtx_append]
    · simp [Δs_sh, Γs_S, Function.update_of_ne hi]
  have hp_P : (P' ++ concatCtx Δs_sh).Perm (concatCtx fun i ↦ shiftCtx dg (Γs_P i)) :=
    (concatCtx_update_perm Δs_sh i₀ P').trans (by rw [hEqP])
  have hp_S : (S' ++ concatCtx Δs_sh).Perm (concatCtx fun i ↦ shiftCtx dg (Γs_S i)) :=
    (concatCtx_update_perm Δs_sh i₀ S').trans (by rw [hEqS])
  have hv_P : CtxValid (concatCtx fun i ↦ shiftCtx dg (Γs_P i)) :=
    ctxValid_of_perm hp_P h_gP.ctxValid
  have hv_S : CtxValid (concatCtx fun i ↦ shiftCtx dg (Γs_S i)) :=
    ctxValid_of_perm hp_S h_rhs.ctxValid
  have hts_P : ∀ i, HasType chip (Γs_P i) (ts i) (.qubit (chip.qubits g i)) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [Γs_P] using ht_i₀
    · simp only [Γs_P, Function.update_of_ne hi]; exact ht_rest i hi
  have hts_S : ∀ i, HasType chip (Γs_S i) (Function.update ts i₀ e_i₀ i)
      (.qubit (chip.qubits g i)) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simpa [Γs_S] using he_i₀
    · simp only [Γs_S, Function.update_of_ne hi]; exact ht_rest i hi
  have hg_P' : HasType chip (concatCtx fun i ↦ shiftCtx dg (Γs_P i)) (.gate g ts) (gateOutTy g) :=
    HasType.gate g Γs_P ts hts_P hv_P
  have hg_S' : HasType chip (concatCtx fun i ↦ shiftCtx dg (Γs_S i))
      (.gate g (Function.update ts i₀ e_i₀)) (gateOutTy g) :=
    HasType.gate g Γs_S (Function.update ts i₀ e_i₀) hts_S hv_S
  rw [hL, interp_perm M hp_P h_gP hg_P', interp_gate M g Γs_P ts hts_P hv_P hg_P',
    interp_perm M hp_S h_rhs hg_S',
    interp_gate M g Γs_S (Function.update ts i₀ e_i₀) hts_S hv_S hg_S']
  dsimp only
  have hCastP : (fun i ↦ (ctxShiftIso M dg (Γs_P i)).hom ≫ (M.act dg).map (interp M (hts_P i))) =
      (fun i ↦ (ctxShiftIso M dg (Γs_P i)).hom ≫
        (M.act dg).map (if h : i = i₀ then
          eqToHom (by subst h; simp [Γs_P]) ≫ interp M ht_i₀ ≫ eqToHom (by subst h; rfl)
        else
          eqToHom (by simp [Γs_P, Function.update_of_ne h]) ≫ interp M (ht_rest i h))) := by
    funext i; congr 2
    by_cases hi : i = i₀
    · subst hi
      simp only [dite_true, eqToHom_refl, Category.comp_id]
      exact interp_cast M (by simp [Γs_P]) rfl ht_i₀ (hts_P i)
    · simp only [hi, dite_false]
      exact interp_cast M (by simp [Γs_P, Function.update_of_ne hi]) rfl (ht_rest i hi) (hts_P i)
  have hCastS : (fun i ↦ (ctxShiftIso M dg (Γs_S i)).hom ≫ (M.act dg).map (interp M (hts_S i))) =
      (fun i ↦ (ctxShiftIso M dg (Γs_S i)).hom ≫
        (M.act dg).map (if h : i = i₀ then
          eqToHom (by subst h; simp [Γs_S]) ≫ elimAction M φ (interp M ht_i₀) ≫
            eqToHom (by subst h; rfl)
        else
          eqToHom (by simp [Γs_S, Function.update_of_ne h]) ≫ interp M (ht_rest i h))) := by
    funext i; congr 2
    by_cases hi : i = i₀
    · subst hi
      simp only [dite_true, eqToHom_refl, Category.comp_id, ← he_eq]
      exact interp_cast M (by simp [Γs_S]) (by simp) he_i₀ (hts_S i)
    · simp only [hi, dite_false]
      exact interp_cast M (by simp [Γs_S, Function.update_of_ne hi])
        (by simp [Function.update_of_ne hi]) (ht_rest i hi) (hts_S i)
  rw [hCastP, hCastS]
  have hGate := elimAction_gate M g i₀ Δs hS hP φ φ' hcompat (interp M ht_i₀)
    (fun i hi ↦ interp M (ht_rest i hi))
    (ctxValid_nodup h_lhs.ctxValid) (ctxValid_nodup h_gP.ctxValid)
  have hGate' := congrArg (· ≫
    (tensorObjFnIso (M.act dg)
      (fun i ↦ Iso.refl ((M.act dg).obj (M.interpQubit (chip.qubits g i))))).inv ≫
    M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm) hGate
  simp only [← Category.assoc] at hGate' ⊢
  rw [← elimAction_comp, ← elimAction_comp, ← elimAction_comp] at hGate'
  simpa only [Category.assoc] using hGate'

/-! ### Counterexample: necessity of monoidality of `actUnit` and `actMul` (`main.tex:328-354`) -/

/-- A weaker model structure satisfying all explicitly stated axioms of `main.tex:328-346`
(symmetric monoidal category, strong monoidal `ℤ`-action functors, natural isomorphisms `λ` and
`μ`, and the unitor/associativity coherence equations) **without** requiring `λ` and `μ` to be
monoidal natural transformations. -/
structure WeakModel where
  /-- Carrier type of objects. -/
  Obj : Type w₁
  /-- Underlying category structure. -/
  [instCat : Category.{w₂} Obj]
  /-- Monoidal structure. -/
  [instMon : MonoidalCategory Obj]
  /-- Symmetric monoidal structure. -/
  [instSym : SymmetricCategory Obj]
  /-- Action functors `d ⊙ -`. -/
  act : ℤ → (Obj ⥤ Obj)
  /-- Each `d ⊙ -` is braided strong monoidal. -/
  [instBraided : ∀ d : ℤ, (act d).Braided]
  /-- Unitor natural isomorphism `λ_A : A ≅ 0 ⊙ A` (not required monoidal). -/
  actUnit : 𝟭 Obj ≅ act 0
  /-- Multiplicator natural isomorphism `μ_{c,d,A} : c ⊙ (d ⊙ A) ≅ (c + d) ⊙ A`. -/
  actMul : ∀ c d : ℤ, act d ⋙ act c ≅ act (c + d)
  /-- Left unitor law `μ_{0,d,A} = λ_{d ⊙ A}⁻¹` (`main.tex:337`). -/
  actMul_zero_left : ∀ (d : ℤ) (A : Obj),
    (actMul 0 d).hom.app A =
      actUnit.inv.app ((act d).obj A) ≫ eqToHom (by simp [zero_add])
  /-- Right unitor law `μ_{c,0,A} = c ⊙ λ_A⁻¹` (`main.tex:337`). -/
  actMul_zero_right : ∀ (c : ℤ) (A : Obj),
    (actMul c 0).hom.app A =
      (act c).map (actUnit.inv.app A) ≫ eqToHom (by simp [add_zero])
  /-- Associativity diagram for `μ` (`main.tex:341-344`). -/
  actMul_assoc : ∀ (m n p : ℤ) (A : Obj),
    (act m).map ((actMul n p).hom.app A) ≫ (actMul m (n + p)).hom.app A ≫
        eqToHom (by rw [add_assoc]) =
      (actMul m n).hom.app ((act p).obj A) ≫ (actMul (m + n) p).hom.app A

/-- Category instance on the object type of a `WeakModel`. -/
instance instWeakModelCat (W : WeakModel.{w₁, w₂}) : Category.{w₂} W.Obj := W.instCat

/-- Monoidal category instance on the object type of a `WeakModel`. -/
instance instWeakModelMon (W : WeakModel.{w₁, w₂}) : MonoidalCategory W.Obj := W.instMon

/-- Symmetric monoidal category instance on the object type of a `WeakModel`. -/
instance instWeakModelSym (W : WeakModel.{w₁, w₂}) : SymmetricCategory W.Obj := W.instSym

/-- Braided monoidal functor instance on each action functor of a `WeakModel`. -/
instance instWeakModelBraided (W : WeakModel.{w₁, w₂}) (d : ℤ) : (W.act d).Braided :=
  W.instBraided d

/-- Carrier object for the 1-object `ℤ/2` counterexample category. -/
inductive Z2Obj : Type
  | star

/-- One-object `ℤ/2` category structure on `Z2Obj` (`false` = identity, `xor` = composition). -/
local instance instZ2Cat : Category.{0} Z2Obj where
  Hom _ _ := Bool
  id _ := false
  comp f g := xor f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Strict monoidal category structure on `Z2Obj` with `xor` as tensor on morphisms. -/
local instance instZ2Mon : MonoidalCategory Z2Obj where
  tensorObj _ _ := .star
  tensorUnit := .star
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := xor f g
  associator _ _ _ := { hom := false, inv := false, hom_inv_id := rfl, inv_hom_id := rfl }
  leftUnitor _ := { hom := false, inv := false, hom_inv_id := rfl, inv_hom_id := rfl }
  rightUnitor _ := { hom := false, inv := false, hom_inv_id := rfl, inv_hom_id := rfl }
  tensorHom_def f g := by cases f <;> cases g <;> rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by cases f₁ <;> cases f₂ <;> cases f₃ <;> rfl
  leftUnitor_naturality f := by cases f <;> rfl
  rightUnitor_naturality f := by cases f <;> rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Trivial symmetric braiding on `Z2Obj`. -/
local instance instZ2Sym : SymmetricCategory Z2Obj where
  braiding _ _ := { hom := false, inv := false, hom_inv_id := rfl, inv_hom_id := rfl }
  braiding_naturality_left f _ := by cases f <;> rfl
  braiding_naturality_right _ _ _ g := by cases g <;> rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- Concrete 1-object `ℤ/2` weak model where `act d = 𝟭 Z2Obj` and `λ_* = μ_{c,d,*} = true`. -/
@[expose] noncomputable def z2WeakModel : WeakModel.{0, 0} where
  Obj := Z2Obj
  instCat := instZ2Cat
  instMon := instZ2Mon
  instSym := instZ2Sym
  act _ := 𝟭 Z2Obj
  instBraided _ := inferInstanceAs ((𝟭 Z2Obj).Braided)
  actUnit :=
    { hom := { app := fun _ ↦ true, naturality := fun _ _ f ↦ by cases f <;> rfl }
      inv := { app := fun _ ↦ true, naturality := fun _ _ f ↦ by cases f <;> rfl }
      hom_inv_id := by ext x; cases x; rfl
      inv_hom_id := by ext x; cases x; rfl }
  actMul _ _ :=
    { hom := { app := fun _ ↦ true, naturality := fun _ _ f ↦ by cases f <;> rfl }
      inv := { app := fun _ ↦ true, naturality := fun _ _ f ↦ by cases f <;> rfl }
      hom_inv_id := by ext x; cases x; rfl
      inv_hom_id := by ext x; cases x; rfl }
  actMul_zero_left _ _ := rfl
  actMul_zero_right _ _ := rfl
  actMul_assoc _ _ _ _ := rfl

/-- Witness (`main.tex:328-354`): on `z2WeakModel` (which satisfies all axioms explicitly written in
`main.tex:328-346`), `actUnit` is NOT a monoidal natural transformation, and evaluating the paper's
interpretation rules (`main.tex:397-440`) on the `η_1`-equal judgements
`x :^0 1 ⊢ let * = x in * = x : 1` yields distinct morphisms (`false ≠ true`). -/
theorem soundness_fails_without_monoidal_actUnit :
    let M := z2WeakModel
    let interpVar : (M.act 0).obj (𝟙_ M.Obj) ⊗ 𝟙_ M.Obj ⟶ 𝟙_ M.Obj :=
      (ρ_ ((M.act 0).obj (𝟙_ M.Obj))).hom ≫ M.actUnit.inv.app (𝟙_ M.Obj)
    let ctxShiftSingle : (M.act 0).obj (𝟙_ M.Obj) ⊗ 𝟙_ M.Obj ⟶
        (M.act 0).obj ((M.act 0).obj (𝟙_ M.Obj) ⊗ 𝟙_ M.Obj) :=
      ((M.actMul 0 0).inv.app (𝟙_ M.Obj) ⊗ₘ Functor.LaxMonoidal.ε (M.act 0)) ≫
        Functor.LaxMonoidal.μ (M.act 0) ((M.act 0).obj (𝟙_ M.Obj)) (𝟙_ M.Obj)
    let interpLetUnit : (M.act 0).obj (𝟙_ M.Obj) ⊗ 𝟙_ M.Obj ⟶ 𝟙_ M.Obj :=
      (ρ_ ((M.act 0).obj (𝟙_ M.Obj) ⊗ 𝟙_ M.Obj)).inv ≫
        ((ctxShiftSingle ≫ (M.act 0).map interpVar ≫ Functor.OplaxMonoidal.η (M.act 0)) ▷
          𝟙_ M.Obj) ≫ (λ_ (𝟙_ M.Obj)).hom ≫ 𝟙 (𝟙_ M.Obj)
    (¬ NatTrans.IsMonoidal M.actUnit.hom) ∧
    (∀ chip : QuantumChip.{0},
      DefEq chip [(0, 0, .unit)] (.letUnit (.fvar 0) .unit) (.fvar 0) .unit) ∧
    interpLetUnit ≠ interpVar := by
  refine ⟨?_, fun chip ↦ DefEq.eta_unit (HasType.var 0 .unit), ?_⟩
  · intro hmon
    have hu := hmon.unit
    simp only [Functor.LaxMonoidal.id_ε, Category.id_comp] at hu
    change (true : Bool) = false at hu
    exact Bool.noConfusion hu
  · intro heq
    change (false : Bool) = true at heq
    exact Bool.noConfusion heq

end Papers.arxiv_2510_03130
