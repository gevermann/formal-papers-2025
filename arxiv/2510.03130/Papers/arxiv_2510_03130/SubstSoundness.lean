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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Denotational Soundness of Substitution (Proposition 9)

This module proves Proposition 9 (`main.tex:442-445`): substituting a well-typed term
`Γ ⊢ s : A` for a variable `x :^d A` in `x :^d A, Δ ⊢ t : B` denotes the shifted composition
`(d ⊙ [[Γ]]) ⊗ [[Δ]] ──(d ⊙ [[s]]) ▷ [[Δ]]──▶ (d ⊙ [[A]]) ⊗ [[Δ]] ──[[t]]──▶ [[B]]`
in every quantum-chip model `M : ChipModel chip`.

## Main results

- `interp_subst`: Proposition 9 (`main.tex:442-445`).
- `interp_subst_mid`: generalized substitution soundness in the middle of a context.
-/

public section

namespace Papers.arxiv_2510_03130

open CategoryTheory MonoidalCategory BraidedCategory

universe u w₁ w₂

variable {chip : QuantumChip.{u}}

private lemma interp_subst_letBox_case (M : ChipModel.{u, w₁, w₂} chip) (n : ℕ)
    (ih : ∀ m < n, ∀ {Γ Δ Θ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
      (hs : HasType chip Γ s A) (Dt : Deriv chip Θ t B), Dt.size ≤ m →
      ∀ (hp : Θ.Perm ((x, d, A) :: Δ)) (_hv : CtxValid (shiftCtx d Γ ++ Δ))
        (hsub : HasType chip (shiftCtx d Γ ++ Δ) (Term.subst t x s) B),
        interp M hsub =
          (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
          (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M Δ) ≫
          (ctxPermIso M hp.symm).hom ≫ interpDeriv M Dt)
    {Γ Δ Γs Δt : Ctx chip} {x : Var} {d : ℤ} {A B A' : Ty chip} {s s' t' : Term chip}
    {d' e' : ℤ} {y : Var} (hy : y ∉ Term.fvSet t') (hyΔ : y ∉ ctxVars Δt)
    (hs : HasType chip Γ s A)
    (Ds' : Deriv chip Γs s' (.box d' A'))
    (Dt' : Deriv chip ((y, e', A') :: Δt) (Term.open1 t' (.fvar y)) B)
    (hv_lb : CtxValid (shiftCtx (e' - d') Γs ++ Δt))
    (hsz_s : Ds'.size < n) (hsz_t : Dt'.size < n)
    (hp : (shiftCtx (e' - d') Γs ++ Δt).Perm ((x, d, A) :: Δ))
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (hsub : HasType chip (shiftCtx d Γ ++ Δ) (Term.subst (.letBox d' s' t') x s) B) :
    interp M hsub =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M Δ) ≫
      (ctxPermIso M hp.symm).hom ≫
      interpDeriv M (Deriv.letBox d' e' y hy hyΔ Ds' Dt' hv_lb) := by
  have hnd_sub : (shiftCtx d Γ ++ Δ).Nodup := ctxValid_nodup hv
  have hnd_xΔ : ((x, d, A) :: Δ).Nodup := ctxValid_nodup (ctxValid_of_perm hp hv_lb)
  let ψ : interpCtx M (shiftCtx d Γ) ⟶ (M.act d).obj (interpTy M A) :=
    (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)
  have hmem : (x, d, A) ∈ shiftCtx (e' - d') Γs ++ Δt := hp.symm.mem_iff.mp List.mem_cons_self
  rcases List.mem_append.mp hmem with hL | hR
  · rcases List.mem_map.mp hL with ⟨⟨x', e, A₀⟩, hmem_s, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx_eq, hd_eq, hA_eq⟩
    subst hx_eq; subst hA_eq; subst hd_eq
    let Γs' : Ctx chip := Γs.erase (x', e, A₀)
    have hp_s : Γs.Perm ((x', e, A₀) :: Γs') := List.perm_cons_erase hmem_s
    have hp_sh :
        (shiftCtx (e' - d') Γs).Perm ((x', (e' - d') + e, A₀) :: shiftCtx (e' - d') Γs') :=
      shiftCtx_perm (e' - d') hp_s
    have hp_Δ : Δ.Perm (shiftCtx (e' - d') Γs' ++ Δt) :=
      (List.perm_cons (x', (e' - d') + e, A₀)).mp (hp.symm.trans (hp_sh.append_right Δt))
    have hx_not_t : x' ∉ Term.fvSet t' := by
      rw [fvSet_eq_ctxVarSet_letBox hy hyΔ Dt', mem_ctxVarSet_iff]
      exact (ctxValid_append_iff.mp hv_lb).2.2 x' (List.mem_map.mpr ⟨_, hL, rfl⟩)
    have hEqShift : shiftCtx (e' - d') (shiftCtx e Γ ++ Γs') ++ Δt =
        shiftCtx ((e' - d') + e) Γ ++ (shiftCtx (e' - d') Γs' ++ Δt) := by
      rw [shiftCtx_append, shiftCtx_add, List.append_assoc]
    have hp_top : (shiftCtx ((e' - d') + e) Γ ++ Δ).Perm
        (shiftCtx (e' - d') (shiftCtx e Γ ++ Γs') ++ Δt) := by
      rw [hEqShift]; exact hp_Δ.append_left (shiftCtx ((e' - d') + e) Γ)
    have hv_lb' : CtxValid (shiftCtx (e' - d') (shiftCtx e Γ ++ Γs') ++ Δt) :=
      ctxValid_of_perm hp_top hv
    have hv_sub_s : CtxValid (shiftCtx e Γ ++ Γs') :=
      (ctxValid_shiftCtx_iff (e' - d') _).mp (ctxValid_append_left hv_lb')
    have hsub_s : HasType chip (shiftCtx e Γ ++ Γs') (Term.subst s' x' s) (.box d' A') :=
      hs.subst (HasType.perm hp_s ⟨Ds'⟩) hv_sub_s
    have hterm : Term.subst (.letBox d' s' t') x' s = .letBox d' (Term.subst s' x' s) t' := by
      rw [Term.subst_letBox, Term.subst_eq_of_notMem hx_not_t]
    have hlb' : HasType chip (shiftCtx (e' - d') (shiftCtx e Γ ++ Γs') ++ Δt)
        (.letBox d' (Term.subst s' x' s) t') B :=
      HasType.letBox d' e' y hy hyΔ hsub_s ⟨Dt'⟩ hv_lb'
    have hcast : HasType chip (shiftCtx ((e' - d') + e) Γ ++ Δ)
        (.letBox d' (Term.subst s' x' s) t') B := hterm ▸ hsub
    rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
      interp_perm M hp_top hcast hlb',
      interp_letBox M d' e' y hy hyΔ hsub_s ⟨Dt'⟩ hv_lb' hlb',
      interp_eq_of_deriv M Dt' ⟨Dt'⟩, interpDeriv_letBox,
      ih Ds'.size hsz_s hs Ds' le_rfl hp_s hv_sub_s hsub_s]
    have hnd_xΓs' : ((x', e, A₀) :: Γs').Nodup :=
      hp_s.nodup_iff.mp (ctxValid_nodup Ds'.ctxValid)
    have hstep := subst_shift_left_step M (interp M hs) (interpDeriv M Ds')
      ((M.actMulEq (sub_add_cancel e' d')).hom.app (interpTy M A'))
      hp_s hp_Δ hp hp_top hnd_xΓs' hnd_xΔ
    simp only [← Category.assoc] at hstep ⊢
    rw [hstep]
  · let Δt' : Ctx chip := Δt.erase (x, d, A)
    have hp_t : Δt.Perm ((x, d, A) :: Δt') := List.perm_cons_erase hR
    have hp_Δ : Δ.Perm (shiftCtx (e' - d') Γs ++ Δt') :=
      (List.perm_cons (x, d, A)).mp
        (hp.symm.trans ((hp_t.append_left (shiftCtx (e' - d') Γs)).trans
          (List.perm_middle (a := (x, d, A)) (l₁ := shiftCtx (e' - d') Γs) (l₂ := Δt'))))
    have hx_not_s : x ∉ Term.fvSet s' := by
      rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
      intro hxs
      exact (ctxValid_append_iff.mp hv_lb).2.2 x (by simpa using hxs)
        (List.mem_map.mpr ⟨_, hR, rfl⟩)
    have hp_top : (shiftCtx d Γ ++ Δ).Perm
        (shiftCtx (e' - d') Γs ++ (shiftCtx d Γ ++ Δt')) :=
      (hp_Δ.append_left (shiftCtx d Γ)).trans (by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := shiftCtx d Γ)
            (l₂ := shiftCtx (e' - d') Γs)).append_right Δt')
    have hv_lb' : CtxValid (shiftCtx (e' - d') Γs ++ (shiftCtx d Γ ++ Δt')) :=
      ctxValid_of_perm hp_top hv
    have hv_sub_t : CtxValid (shiftCtx d Γ ++ Δt') := ctxValid_append_right hv_lb'
    let avoid : Finset Var :=
      Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y} ∪
        ctxVarSet (shiftCtx d Γ ++ Δt')
    let y' : Var := freshVar avoid
    have hy'_not : y' ∉ avoid := freshVar_notMem avoid
    have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
    let σ : Equiv.Perm Var := Equiv.swap y y'
    have hσ_y : σ y = y' := Equiv.swap_apply_left y y'
    have hσ_t' : Term.rename σ t' = t' := by
      apply Term.rename_eq_self
      intro w hw
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy (h ▸ hw))
        (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
    have hσ_Δt : renameCtx σ Δt = Δt := by
      apply renameCtx_eq_self
      intro w hw
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyΔ (h ▸ hw))
        (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
    have hCtxRen : renameCtx σ ((y, e', A') :: Δt) = (y', e', A') :: Δt := by
      rw [renameCtx_cons, hσ_y, hσ_Δt]
    have hTermRen : Term.rename σ (Term.open1 t' (.fvar y)) = Term.open1 t' (.fvar y') := by
      rw [Term.rename_open1, Term.rename_fvar, hσ_y, hσ_t']
    let Dt_ren : Deriv chip ((y', e', A') :: Δt) (Term.open1 t' (.fvar y')) B :=
      castDeriv hCtxRen hTermRen (renameDeriv σ Dt')
    have hsz_ren : Dt_ren.size < n := by
      simpa only [Dt_ren, size_castDeriv, size_renameDeriv] using hsz_t
    have hInterpRen : interpDeriv M Dt_ren = interpDeriv M Dt' := by
      rw [interpDeriv_castDeriv, interpDeriv_renameDeriv, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    have hy'_not_sub : y' ∉ ctxVars (shiftCtx d Γ ++ Δt') := fun h ↦
      hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
    have hy'_not_sub_t : y' ∉ Term.fvSet (Term.subst t' x s) :=
      Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
        (by rw [hs.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
    have hp_dt_ren : ((y', e', A') :: Δt).Perm ((x, d, A) :: (y', e', A') :: Δt') :=
      (hp_t.cons (y', e', A')).trans (List.Perm.swap (x, d, A) (y', e', A') Δt')
    have hp_dt_sub : ((y', e', A') :: (shiftCtx d Γ ++ Δt')).Perm
        (shiftCtx d Γ ++ (y', e', A') :: Δt') :=
      (List.perm_middle (a := (y', e', A')) (l₁ := shiftCtx d Γ) (l₂ := Δt')).symm
    have hv_dt_sub : CtxValid (shiftCtx d Γ ++ (y', e', A') :: Δt') :=
      ctxValid_of_perm hp_dt_sub (ctxValid_cons_iff.mpr ⟨hy'_not_sub, hv_sub_t⟩)
    have hsub_open : Term.subst (Term.open1 t' (.fvar y')) x s =
        Term.open1 (Term.subst t' x s) (.fvar y') :=
      Term.subst_open1_var hy'_ne_x.symm (hs.elim fun Ds ↦ Ds.lc)
    have hsub_dt_mid : HasType chip (shiftCtx d Γ ++ (y', e', A') :: Δt')
        (Term.subst (Term.open1 t' (.fvar y')) x s) B :=
      hs.subst (HasType.perm hp_dt_ren ⟨Dt_ren⟩) hv_dt_sub
    have hsub_dt : HasType chip ((y', e', A') :: (shiftCtx d Γ ++ Δt'))
        (Term.open1 (Term.subst t' x s) (.fvar y')) B :=
      hsub_open ▸ HasType.perm hp_dt_sub.symm hsub_dt_mid
    have hterm : Term.subst (.letBox d' s' t') x s = .letBox d' s' (Term.subst t' x s) := by
      rw [Term.subst_letBox, Term.subst_eq_of_notMem hx_not_s]
    have hlb' : HasType chip (shiftCtx (e' - d') Γs ++ (shiftCtx d Γ ++ Δt'))
        (.letBox d' s' (Term.subst t' x s)) B :=
      HasType.letBox d' e' y' hy'_not_sub_t hy'_not_sub ⟨Ds'⟩ hsub_dt hv_lb'
    have hcast : HasType chip (shiftCtx d Γ ++ Δ) (.letBox d' s' (Term.subst t' x s)) B :=
      hterm ▸ hsub
    rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
      interp_perm M hp_top hcast hlb',
      interp_letBox M d' e' y' hy'_not_sub_t hy'_not_sub ⟨Ds'⟩ hsub_dt hv_lb' hlb',
      interp_eq_of_deriv M Ds' ⟨Ds'⟩, interpDeriv_letBox]
    have hsub_dt_eq : interp M hsub_dt =
        (ctxPermIso M hp_dt_sub).hom ≫
        (interpCtxAppendIso M (shiftCtx d Γ) ((y', e', A') :: Δt')).hom ≫
        (ψ ▷ interpCtx M ((y', e', A') :: Δt')) ≫
        (ctxPermIso M hp_dt_ren.symm).hom ≫ interpDeriv M Dt_ren := by
      have hc : HasType chip ((y', e', A') :: (shiftCtx d Γ ++ Δt'))
          (Term.subst (Term.open1 t' (.fvar y')) x s) B :=
        hsub_open.symm ▸ hsub_dt
      rw [interp_cast M rfl hsub_open hc hsub_dt, eqToHom_refl, Category.id_comp,
        interp_perm M hp_dt_sub hc hsub_dt_mid,
        ih Dt_ren.size hsz_ren hs Dt_ren le_rfl hp_dt_ren hv_dt_sub hsub_dt_mid]
    rw [hsub_dt_eq]
    have hnd_y_sub : ((y', e', A') :: (shiftCtx d Γ ++ Δt')).Nodup :=
      ctxValid_nodup (ctxValid_of_perm hp_dt_sub.symm hv_dt_sub)
    have hne_xy : (x, d, A) ≠ (y', e', A') := fun h ↦ hy'_ne_x (Prod.mk.inj h).1.symm
    have hConsY := subst_cons_hom M (y', e', A') (shiftCtx d Γ) Δt' x d A ψ hnd_y_sub hne_xy
      hp_dt_sub (List.Perm.swap (y', e', A') (x, d, A) Δt')
    have hnd_x_y : ((x, d, A) :: (y', e', A') :: Δt').Nodup :=
      hp_dt_ren.nodup_iff.mp (ctxValid_nodup Dt_ren.ctxValid)
    have hP_ren : (ctxPermIso M hp_dt_ren.symm).hom =
        (ctxPermIso M (List.Perm.swap (y', e', A') (x, d, A) Δt')).hom ≫
        ((M.act e').obj (interpTy M A') ◁ (ctxPermIso M hp_t.symm).hom) := by
      have hp_r1 : ((x, d, A) :: (y', e', A') :: Δt').Perm ((y', e', A') :: (x, d, A) :: Δt') :=
        List.Perm.swap (y', e', A') (x, d, A) Δt'
      have hp_r2 : ((y', e', A') :: (x, d, A) :: Δt').Perm ((y', e', A') :: Δt) :=
        hp_t.symm.cons (y', e', A')
      rw [← ctxPermIso_trans M hp_r1 hp_r2 hnd_x_y, ctxPermIso_cons M (y', e', A') hp_r2]
    let f_s : interpCtx M (shiftCtx (e' - d') Γs) ⟶ (M.act e').obj (interpTy M A') :=
      (ctxShiftIso M (e' - d') Γs).hom ≫ (M.act (e' - d')).map (interpDeriv M Ds') ≫
        (M.actMulEq (sub_add_cancel e' d')).hom.app (interpTy M A')
    have hstep := subst_append_right_step M ψ f_s hp_t hp_Δ hp hp_top hnd_sub hnd_xΔ
    have hY_eq : (ctxPermIso M hp_dt_sub).hom ≫
        (interpCtxAppendIso M (shiftCtx d Γ) ((y', e', A') :: Δt')).hom ≫
        (ψ ▷ interpCtx M ((y', e', A') :: Δt')) ≫
        (ctxPermIso M hp_dt_ren.symm).hom =
        (M.act e').obj (interpTy M A') ◁ ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫
          (ψ ▷ interpCtx M Δt') ≫ (ctxPermIso M hp_t.symm).hom) := by
      rw [hP_ren, ← Category.assoc (interpCtxAppendIso M (shiftCtx d Γ) Δt').hom,
        MonoidalCategory.whiskerLeft_comp]
      change _ = (interpEntry M (y', e', A') ◁
          ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt'))) ≫
        ((M.act e').obj (interpTy M A') ◁ (ctxPermIso M hp_t.symm).hom)
      rw [hConsY]; simp only [Category.assoc]
    rw [← hInterpRen]
    calc (ctxPermIso M hp_top).hom ≫
          (interpCtxAppendIso M (shiftCtx (e' - d') Γs) (shiftCtx d Γ ++ Δt')).hom ≫
          (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
          (ctxPermIso M hp_dt_sub).hom ≫
          (interpCtxAppendIso M (shiftCtx d Γ) ((y', e', A') :: Δt')).hom ≫
          (ψ ▷ interpCtx M ((y', e', A') :: Δt')) ≫
          (ctxPermIso M hp_dt_ren.symm).hom ≫ interpDeriv M Dt_ren
        = ((ctxPermIso M hp_top).hom ≫
            (interpCtxAppendIso M (shiftCtx (e' - d') Γs) (shiftCtx d Γ ++ Δt')).hom ≫
            (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
            ((M.act e').obj (interpTy M A') ◁
              ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
                (ctxPermIso M hp_t.symm).hom))) ≫
          interpDeriv M Dt_ren := by
          simp only [Category.assoc]
          congr 1; congr 1; congr 1
          simpa only [Category.assoc] using congrArg (· ≫ interpDeriv M Dt_ren) hY_eq
      _ = (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
          (ψ ▷ interpCtx M Δ) ≫
          (ctxPermIso M hp.symm).hom ≫
          (interpCtxAppendIso M (shiftCtx (e' - d') Γs) Δt).hom ≫
          (f_s ▷ interpCtx M Δt) ≫ interpDeriv M Dt_ren := by
          rw [hstep]; simp only [Category.assoc]

private lemma interp_subst_perm_aux (M : ChipModel.{u, w₁, w₂} chip) :
    ∀ (n : ℕ) {Γ Δ Θ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
      (hs : HasType chip Γ s A) (Dt : Deriv chip Θ t B),
      Dt.size ≤ n →
      ∀ (hp : Θ.Perm ((x, d, A) :: Δ)) (_hv : CtxValid (shiftCtx d Γ ++ Δ))
        (hsub : HasType chip (shiftCtx d Γ ++ Δ) (Term.subst t x s) B),
        interp M hsub =
          (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
          (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M Δ) ≫
          (ctxPermIso M hp.symm).hom ≫
          interpDeriv M Dt := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ Δ Θ x d A B s t hs Dt hsz hp hv hsub
    have hnd_sub : (shiftCtx d Γ ++ Δ).Nodup := ctxValid_nodup hv
    have hnd_xΔ : ((x, d, A) :: Δ).Nodup := ctxValid_nodup (ctxValid_of_perm hp Dt.ctxValid)
    let ψ : interpCtx M (shiftCtx d Γ) ⟶ (M.act d).obj (interpTy M A) :=
      (ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)
    cases Dt with
    | @exchange Γ₁ Γ₂ y z dy dz Ay Az _ _ D' =>
      have hsz' : D'.size < n := by simp only [Deriv.size_exchange] at hsz; omega
      have hp_ex : (Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂).Perm
          (Γ₁ ++ (z, dz, Az) :: (y, dy, Ay) :: Γ₂) :=
        (List.Perm.swap (z, dz, Az) (y, dy, Ay) Γ₂).append_left Γ₁
      have hp' : (Γ₁ ++ (y, dy, Ay) :: (z, dz, Az) :: Γ₂).Perm ((x, d, A) :: Δ) :=
        hp_ex.trans hp
      rw [ih D'.size hsz' hs D' le_rfl hp' hv hsub, interpDeriv_exchange]
      congr 1; congr 1
      rw [← Category.assoc,
        ctxPermIso_trans M hp.symm ((List.Perm.swap (y, dy, Ay) (z, dz, Az) Γ₂).append_left Γ₁)
          hnd_xΔ]
    | var y =>
      have hmem : (x, d, A) ∈ ([(y, 0, B)] : Ctx chip) := hp.symm.mem_iff.mp List.mem_cons_self
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hx_eq, hd_eq, hA_eq⟩
      subst hx_eq; subst hd_eq; subst hA_eq
      have hΔ_nil : Δ = [] := by
        have hlen := hp.length_eq
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hΔ_nil
      have hsub_eq : Term.subst (.fvar x) x s = s := by simp
      have hctx_eq : shiftCtx 0 Γ ++ [] = Γ := by rw [List.append_nil, shiftCtx_zero]
      rw [interp_cast M hctx_eq.symm hsub_eq.symm hs hsub, interpDeriv_var,
        ctxPermIso_refl M [(x, 0, A)] hp.symm, Category.id_comp]
      change eqToHom (congrArg (interpCtx M) hctx_eq) ≫ interp M hs =
        (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom ≫
        (((ctxShiftIso M 0 Γ).hom ≫ (M.act 0).map (interp M hs)) ▷ 𝟙_ M.Obj) ≫
        (ρ_ ((M.act 0).obj (interpTy M A))).hom ≫ M.actUnit.inv.app (interpTy M A)
      rw [← Category.assoc (_ ▷ 𝟙_ M.Obj), MonoidalCategory.rightUnitor_naturality]
      simp only [Category.assoc]
      have hnat : (M.act 0).map (interp M hs) ≫ M.actUnit.inv.app (interpTy M A) =
          M.actUnit.inv.app (interpCtx M Γ) ≫ interp M hs := by
        have h := M.actUnit.inv.naturality (interp M hs)
        simpa only [Functor.id_obj, Functor.id_map] using h
      rw [← Category.assoc (interpCtxAppendIso M (shiftCtx 0 Γ) []).hom,
        interpCtxAppendIso_nil_right M (shiftCtx 0 Γ),
        hnat, ← Category.assoc (ctxShiftIso M 0 Γ).hom, ← ctxShiftIso_zero M Γ,
        Category.assoc (eqToHom _), Iso.hom_inv_id_app]
      simp only [Functor.id_obj, Category.comp_id, eqToHom_trans_assoc]
    | unit =>
      exact absurd (hp.symm.mem_iff.mp List.mem_cons_self) List.not_mem_nil
    | @letUnit Γs Δt s' t' _ d' Ds' Dt' hv_lu =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size_letUnit] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size_letUnit] at hsz; omega
      have hmem : (x, d, A) ∈ shiftCtx d' Γs ++ Δt := hp.symm.mem_iff.mp List.mem_cons_self
      rcases List.mem_append.mp hmem with hL | hR
      · rcases List.mem_map.mp hL with ⟨⟨x', e, A'⟩, hmem_s, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hx_eq, hd_eq, hA_eq⟩
        subst hx_eq; subst hA_eq; subst hd_eq
        let Γs' : Ctx chip := Γs.erase (x', e, A')
        have hp_s : Γs.Perm ((x', e, A') :: Γs') := List.perm_cons_erase hmem_s
        have hp_sh : (shiftCtx d' Γs).Perm ((x', d' + e, A') :: shiftCtx d' Γs') :=
          shiftCtx_perm d' hp_s
        have hp_Δ : Δ.Perm (shiftCtx d' Γs' ++ Δt) :=
          (List.perm_cons (x', d' + e, A')).mp (hp.symm.trans (hp_sh.append_right Δt))
        have hx_not_t : x' ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_lu).2.2 x' (List.mem_map.mpr ⟨_, hL, rfl⟩)
        have hEqShift : shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt =
            shiftCtx (d' + e) Γ ++ (shiftCtx d' Γs' ++ Δt) := by
          rw [shiftCtx_append, shiftCtx_add, List.append_assoc]
        have hp_top : (shiftCtx (d' + e) Γ ++ Δ).Perm
            (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt) := by
          rw [hEqShift]; exact hp_Δ.append_left (shiftCtx (d' + e) Γ)
        have hv_lu' : CtxValid (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt) :=
          ctxValid_of_perm hp_top hv
        have hv_sub_s : CtxValid (shiftCtx e Γ ++ Γs') :=
          (ctxValid_shiftCtx_iff d' _).mp (ctxValid_append_left hv_lu')
        have hsub_s : HasType chip (shiftCtx e Γ ++ Γs') (Term.subst s' x' s) .unit :=
          hs.subst (HasType.perm hp_s ⟨Ds'⟩) hv_sub_s
        have hterm : Term.subst (.letUnit s' t') x' s = .letUnit (Term.subst s' x' s) t' := by
          rw [Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_t]
        have hlu' : HasType chip (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt)
            (.letUnit (Term.subst s' x' s) t') B :=
          HasType.letUnit d' hsub_s ⟨Dt'⟩ hv_lu'
        have hcast : HasType chip (shiftCtx (d' + e) Γ ++ Δ) (.letUnit (Term.subst s' x' s) t') B :=
          hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hlu', interp_letUnit M d' hsub_s ⟨Dt'⟩ hv_lu' hlu',
          interp_eq_of_deriv M Dt' ⟨Dt'⟩, interpDeriv_letUnit,
          ih Ds'.size hsz_s hs Ds' le_rfl hp_s hv_sub_s hsub_s]
        have hnd_xΓs' : ((x', e, A') :: Γs').Nodup :=
          hp_s.nodup_iff.mp (ctxValid_nodup Ds'.ctxValid)
        have hstep := subst_shift_left_step M (interp M hs) (interpDeriv M Ds')
          (Functor.OplaxMonoidal.η (M.act d')) hp_s hp_Δ hp hp_top hnd_xΓs' hnd_xΔ
        simp only [← Category.assoc] at hstep ⊢
        rw [hstep]
      · let Δt' : Ctx chip := Δt.erase (x, d, A)
        have hp_t : Δt.Perm ((x, d, A) :: Δt') := List.perm_cons_erase hR
        have hp_Δ : Δ.Perm (shiftCtx d' Γs ++ Δt') :=
          (List.perm_cons (x, d, A)).mp (hp.symm.trans ((hp_t.append_left (shiftCtx d' Γs)).trans
            (List.perm_middle (a := (x, d, A)) (l₁ := shiftCtx d' Γs) (l₂ := Δt'))))
        have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hxs
          exact (ctxValid_append_iff.mp hv_lu).2.2 x (by simpa using hxs)
            (List.mem_map.mpr ⟨_, hR, rfl⟩)
        have hp_top : (shiftCtx d Γ ++ Δ).Perm (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt')) :=
          (hp_Δ.append_left (shiftCtx d Γ)).trans (by
            simpa [List.append_assoc] using
              (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := shiftCtx d' Γs)).append_right Δt')
        have hv_lu' : CtxValid (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt')) :=
          ctxValid_of_perm hp_top hv
        have hv_sub_t : CtxValid (shiftCtx d Γ ++ Δt') := ctxValid_append_right hv_lu'
        have hsub_t : HasType chip (shiftCtx d Γ ++ Δt') (Term.subst t' x s) B :=
          hs.subst (HasType.perm hp_t ⟨Dt'⟩) hv_sub_t
        have hterm : Term.subst (.letUnit s' t') x s = .letUnit s' (Term.subst t' x s) := by
          rw [Term.subst_letUnit, Term.subst_eq_of_notMem hx_not_s]
        have hlu' : HasType chip (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt'))
            (.letUnit s' (Term.subst t' x s)) B :=
          HasType.letUnit d' ⟨Ds'⟩ hsub_t hv_lu'
        have hcast : HasType chip (shiftCtx d Γ ++ Δ) (.letUnit s' (Term.subst t' x s)) B :=
          hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hlu', interp_letUnit M d' ⟨Ds'⟩ hsub_t hv_lu' hlu',
          interp_eq_of_deriv M Ds' ⟨Ds'⟩, interpDeriv_letUnit,
          ih Dt'.size hsz_t hs Dt' le_rfl hp_t hv_sub_t hsub_t]
        let f_s : interpCtx M (shiftCtx d' Γs) ⟶ 𝟙_ M.Obj :=
          (ctxShiftIso M d' Γs).hom ≫ (M.act d').map (interpDeriv M Ds') ≫
            Functor.OplaxMonoidal.η (M.act d')
        have hstep := subst_append_right_step M ψ f_s hp_t hp_Δ hp hp_top hnd_sub hnd_xΔ
        have hlu_nat : (λ_ (interpCtx M (shiftCtx d Γ ++ Δt'))).hom ≫
            ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
              (ctxPermIso M hp_t.symm).hom) =
            (𝟙_ M.Obj ◁ ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫
              (ψ ▷ interpCtx M Δt') ≫ (ctxPermIso M hp_t.symm).hom)) ≫
            (λ_ (interpCtx M Δt)).hom :=
          (MonoidalCategory.leftUnitor_naturality _).symm
        calc (ctxPermIso M hp_top).hom ≫
              (interpCtxAppendIso M (shiftCtx d' Γs) (shiftCtx d Γ ++ Δt')).hom ≫
              (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
              (λ_ (interpCtx M (shiftCtx d Γ ++ Δt'))).hom ≫
              ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
                (ctxPermIso M hp_t.symm).hom ≫ interpDeriv M Dt')
            = ((ctxPermIso M hp_top).hom ≫
                (interpCtxAppendIso M (shiftCtx d' Γs) (shiftCtx d Γ ++ Δt')).hom ≫
                (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
                (𝟙_ M.Obj ◁ ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫
                  (ψ ▷ interpCtx M Δt') ≫ (ctxPermIso M hp_t.symm).hom))) ≫
              (λ_ (interpCtx M Δt)).hom ≫ interpDeriv M Dt' := by
              simp only [Category.assoc]
              congr 1; congr 1; congr 1
              rw [← Category.assoc (interpCtxAppendIso M (shiftCtx d Γ) Δt').hom,
                ← Category.assoc _ (ctxPermIso M hp_t.symm).hom, Category.assoc _ (ψ ▷ _),
                ← Category.assoc (λ_ _).hom, hlu_nat, Category.assoc]
          _ = (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
              (ψ ▷ interpCtx M Δ) ≫
              (ctxPermIso M hp.symm).hom ≫
              (interpCtxAppendIso M (shiftCtx d' Γs) Δt).hom ≫
              (f_s ▷ interpCtx M Δt) ≫ (λ_ (interpCtx M Δt)).hom ≫ interpDeriv M Dt' := by
              rw [hstep]; simp only [Category.assoc]
    | @gate g Γs ts Ds hv_gate =>
      let dg : ℤ := -(chip.duration g : ℤ)
      have hmem : (x, d, A) ∈ concatCtx (fun i ↦ shiftCtx dg (Γs i)) :=
        hp.symm.mem_iff.mp List.mem_cons_self
      rw [concatCtx_eq_flatten, List.mem_flatten] at hmem
      rcases hmem with ⟨L, hL_ofFn, hmem_L⟩
      rcases List.mem_ofFn.mp hL_ofFn with ⟨i₀, rfl⟩
      rcases List.mem_map.mp hmem_L with ⟨⟨x', e, A'⟩, hmem_i₀, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hx_eq, hd_eq, hA_eq⟩
      subst hx_eq; subst hA_eq; subst hd_eq
      have hsz_i₀ : (Ds i₀).size < n := by
        have hle : (Ds i₀).size ≤ ∑ i, (Ds i).size :=
          Finset.single_le_sum (f := fun i ↦ (Ds i).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
        simp only [Deriv.size_gate] at hsz; omega
      let Γ₀' : Ctx chip := (Γs i₀).erase (x', e, A')
      have hp_i₀ : (Γs i₀).Perm ((x', e, A') :: Γ₀') := List.perm_cons_erase hmem_i₀
      have hp_sh_i₀ : (shiftCtx dg (Γs i₀)).Perm ((x', dg + e, A') :: shiftCtx dg Γ₀') :=
        shiftCtx_perm dg hp_i₀
      let Γs_rest : Fin (chip.arity g) → Ctx chip :=
        Function.update (fun i ↦ shiftCtx dg (Γs i)) i₀ (shiftCtx dg Γ₀')
      have hp_upd_x : (concatCtx (fun i ↦ shiftCtx dg (Γs i))).Perm
          (concatCtx (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀))) := by
        apply concatCtx_perm; intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Γs_rest] using hp_sh_i₀
        · simp [Γs_rest, Function.update_of_ne hi]
      have hp_Δ : Δ.Perm (concatCtx Γs_rest) :=
        (List.perm_cons (x', dg + e, A')).mp
          (hp.symm.trans (hp_upd_x.trans
            (concatCtx_update_perm Γs_rest i₀ [(x', dg + e, A')]).symm))
      let Γs' : Fin (chip.arity g) → Ctx chip := Function.update Γs i₀ (shiftCtx e Γ ++ Γ₀')
      have hShEq : (fun i ↦ shiftCtx dg (Γs' i)) =
          Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [Γs', Γs_rest, shiftCtx_append, shiftCtx_add]
        · simp [Γs', Γs_rest, Function.update_of_ne hi]
      have hp_top : (shiftCtx (dg + e) Γ ++ Δ).Perm
          (concatCtx (fun i ↦ shiftCtx dg (Γs' i))) := by
        rw [hShEq]
        exact (hp_Δ.append_left (shiftCtx (dg + e) Γ)).trans
          (concatCtx_update_perm Γs_rest i₀ (shiftCtx (dg + e) Γ))
      have hv_gate' : CtxValid (concatCtx (fun i ↦ shiftCtx dg (Γs' i))) :=
        ctxValid_of_perm hp_top hv
      have hv_sub_i₀ : CtxValid (shiftCtx e Γ ++ Γ₀') := by
        have hv_sh : CtxValid (shiftCtx dg (Γs' i₀)) := by
          have hnd := hv_gate'
          rw [ctxValid_iff_nodup, ctxVars_concatCtx, List.nodup_flatten] at hnd
          exact hnd.1 _ (List.mem_ofFn.mpr ⟨i₀, rfl⟩)
        rw [show Γs' i₀ = shiftCtx e Γ ++ Γ₀' by simp [Γs']] at hv_sh
        exact (ctxValid_shiftCtx_iff dg _).mp hv_sh
      have hsub_i₀ : HasType chip (shiftCtx e Γ ++ Γ₀') (Term.subst (ts i₀) x' s)
          (.qubit (chip.qubits g i₀)) :=
        hs.subst (HasType.perm hp_i₀ ⟨Ds i₀⟩) hv_sub_i₀
      let ts' : Fin (chip.arity g) → Term chip :=
        Function.update ts i₀ (Term.subst (ts i₀) x' s)
      have hts_eq : (fun i ↦ Term.subst (ts i) x' s) = ts' := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [ts']
        · simp only [ts', Function.update_of_ne hi]
          apply Term.subst_eq_of_notMem
          rw [(Ds i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hxi
          have hnd := hv_gate
          rw [ctxValid_iff_nodup, ctxVars_concatCtx, List.nodup_flatten] at hnd
          have hpw := List.pairwise_iff_get.mp hnd.2
          have hdisj : List.Disjoint (ctxVars (shiftCtx dg (Γs i)))
              (ctxVars (shiftCtx dg (Γs i₀))) := by
            by_cases hlt : i.val < i₀.val
            · have hget := hpw ⟨i.val, by simp⟩ ⟨i₀.val, by simp⟩ (by simpa using hlt)
              simpa [List.get_ofFn] using hget
            · have hgt : i₀.val < i.val := by omega
              have hget := hpw ⟨i₀.val, by simp⟩ ⟨i.val, by simp⟩ (by simpa using hgt)
              exact (by simpa [List.get_ofFn] using hget : List.Disjoint _ _).symm
          exact hdisj (by simpa using hxi) (List.mem_map.mpr ⟨_, hmem_L, rfl⟩)
      have hs' : ∀ i, HasType chip (Γs' i) (ts' i) (.qubit (chip.qubits g i)) := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simpa [Γs', ts'] using hsub_i₀
        · simp only [Γs', ts', Function.update_of_ne hi]; exact ⟨Ds i⟩
      have hgate' : HasType chip (concatCtx (fun i ↦ shiftCtx dg (Γs' i)))
          (.gate g ts') (gateOutTy g) :=
        HasType.gate g Γs' ts' hs' hv_gate'
      have hterm : Term.subst (.gate g ts) x' s = .gate g ts' := by
        rw [Term.subst_gate, hts_eq]
      have hcast : HasType chip (shiftCtx (dg + e) Γ ++ Δ) (.gate g ts') (gateOutTy g) :=
        hterm ▸ hsub
      rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
        interp_perm M hp_top hcast hgate', interp_gate M g Γs' ts' hs' hv_gate' hgate',
        interpDeriv_gate]
      let ψ_e : interpCtx M (shiftCtx (dg + e) Γ) ⟶ interpCtx M [(x', dg + e, A')] :=
        ψ ≫ (ρ_ ((M.act (dg + e)).obj (interpTy M A'))).inv
      have hnd₀ : (shiftCtx (dg + e) Γ ++ concatCtx Γs_rest).Nodup :=
        (hp_Δ.append_left (shiftCtx (dg + e) Γ)).nodup_iff.mp hnd_sub
      have hnd₁ : ([(x', dg + e, A')] ++ concatCtx Γs_rest).Nodup :=
        (hp_Δ.cons (x', dg + e, A')).nodup_iff.mp hnd_xΔ
      have hnat := ctxConcatIso_prefix_natural M Γs_rest i₀ (shiftCtx (dg + e) Γ)
        [(x', dg + e, A')] ψ_e hnd₀ hnd₁
      have hP_top : (ctxPermIso M hp_top).hom ≫
          (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs' i))).hom =
          (interpCtxAppendIso M (shiftCtx (dg + e) Γ) Δ).hom ≫
          (interpCtx M (shiftCtx (dg + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
          (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (concatCtx Γs_rest)).inv ≫
          (ctxPermIso M (concatCtx_update_perm Γs_rest i₀ (shiftCtx (dg + e) Γ))).hom ≫
          (ctxConcatIso M (Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀))).hom ≫
          eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hShEq.symm) := by
        have hTrans := ctxPermIso_trans M (hp_Δ.append_left (shiftCtx (dg + e) Γ))
          (concatCtx_update_perm Γs_rest i₀ (shiftCtx (dg + e) Γ)) hnd_sub
        have hGen : ∀ (Fs : Fin (chip.arity g) → Ctx chip)
            (hFs : Fs = Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀))
            (hp' : (shiftCtx (dg + e) Γ ++ Δ).Perm (concatCtx Fs)),
            (ctxPermIso M hp').hom ≫ (ctxConcatIso M Fs).hom =
            (ctxPermIso M (hp_Δ.append_left (shiftCtx (dg + e) Γ))).hom ≫
            (ctxPermIso M (concatCtx_update_perm Γs_rest i₀ (shiftCtx (dg + e) Γ))).hom ≫
            (ctxConcatIso M (Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀))).hom ≫
            eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hFs.symm) := by
          rintro _ rfl hp'; rw [eqToHom_refl, Category.comp_id, ← Category.assoc, hTrans]
        rw [hGen _ hShEq hp_top]
        have hApp : (ctxPermIso M (hp_Δ.append_left (shiftCtx (dg + e) Γ))).hom =
            (interpCtxAppendIso M (shiftCtx (dg + e) Γ) Δ).hom ≫
            (interpCtx M (shiftCtx (dg + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
            (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (concatCtx Γs_rest)).inv := by
          apply (cancel_mono
            (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (concatCtx Γs_rest)).hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            ctxPermIso_append_right M (shiftCtx (dg + e) Γ) hp_Δ]
        rw [hApp]; simp only [Category.assoc]
      let perm_each : ∀ i : Fin (chip.arity g),
          interpCtx M (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀) i) ⟶
            interpCtx M (shiftCtx dg (Γs i)) := fun i ↦
        if h : i = i₀ then
          eqToHom (by subst h; simp [Γs_rest]) ≫ (ctxPermIso M hp_sh_i₀.symm).hom ≫
            eqToHom (by subst h; rfl)
        else
          eqToHom (by simp [Γs_rest, Function.update_of_ne h])
      have hP_symm : (ctxPermIso M hp.symm).hom ≫
          (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs i))).hom =
          ((M.act (dg + e)).obj (interpTy M A') ◁ (ctxPermIso M hp_Δ).hom) ≫
          (ctxPermIso M (concatCtx_update_perm Γs_rest i₀ [(x', dg + e, A')])).hom ≫
          (ctxConcatIso M (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀))).hom ≫
          tensorHomFn perm_each := by
        have hp1 : ((x', dg + e, A') :: Δ).Perm ([(x', dg + e, A')] ++ concatCtx Γs_rest) :=
          hp_Δ.cons (x', dg + e, A')
        have hp2 : ([(x', dg + e, A')] ++ concatCtx Γs_rest).Perm
            (concatCtx (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀))) :=
          concatCtx_update_perm Γs_rest i₀ [(x', dg + e, A')]
        have hnd2 :
            (concatCtx (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀))).Nodup :=
          hp2.nodup_iff.mp hnd₁
        have hp_each : ∀ i,
            (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀) i).Perm
              (shiftCtx dg (Γs i)) := by
          intro i
          by_cases hi : i = i₀
          · subst hi; simpa [Γs_rest] using hp_sh_i₀.symm
          · simp [Γs_rest, Function.update_of_ne hi]
        have hCC := ctxConcatIso_perm M hp_each hnd2
        rw [← ctxPermIso_trans M hp1 (hp2.trans hp_upd_x.symm) hnd_xΔ,
          ctxPermIso_cons M (x', dg + e, A') hp1,
          ← ctxPermIso_trans M hp2 hp_upd_x.symm hnd₁, Category.assoc, Category.assoc, hCC]
        congr 1; congr 1; congr 1; congr 1
        funext i
        dsimp only [perm_each]
        by_cases hi : i = i₀
        · subst hi
          have hEq : Function.update Γs_rest i ([(x', dg + e, A')] ++ Γs_rest i) i =
              (x', dg + e, A') :: shiftCtx dg Γ₀' := by simp [Γs_rest]
          rw [dite_eq_left_of_eq_true (eq_true rfl), ctxPermIso_congr M hEq rfl]
        · rw [dite_eq_right_of_eq_false (eq_false hi)]
          have hEq : Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀) i =
              shiftCtx dg (Γs i) := by simp [Γs_rest, Function.update_of_ne hi]
          rw [ctxPermIso_congr M hEq rfl, ctxPermIso_refl M (shiftCtx dg (Γs i))]
          simp only [Category.comp_id, eqToHom_refl]
      have hMid : eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hShEq.symm) ≫
          tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs' i)).hom ≫
            (M.act dg).map (interp M (hs' i))) =
          tensorHomFn (fun i ↦
            if h : i = i₀ then
              eqToHom (by subst h; simp) ≫
                (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (Γs_rest i₀)).hom ≫
                (ψ_e ▷ interpCtx M (Γs_rest i₀)) ≫
                (interpCtxAppendIso M [(x', dg + e, A')] (Γs_rest i₀)).inv ≫
                eqToHom (by subst h; simp)
            else
              eqToHom (by simp [Function.update_of_ne h])) ≫
          tensorHomFn perm_each ≫
          tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs i)).hom ≫
            (M.act dg).map (interpDeriv M (Ds i))) := by
        have hGen : ∀ (Fs : Fin (chip.arity g) → Ctx chip)
            (hFs : Fs = Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀))
            (gs : ∀ i, interpCtx M (Fs i) ⟶ (M.act dg).obj (M.interpQubit (chip.qubits g i))),
            eqToHom (congrArg (fun f ↦ tensorObjFn fun i ↦ interpCtx M (f i)) hFs.symm) ≫
              tensorHomFn gs =
            tensorHomFn (fun i ↦ eqToHom (by rw [hFs]) ≫ gs i) := by
          rintro _ rfl gs; simp
        rw [hGen _ hShEq, ← tensorHomFn_comp, ← tensorHomFn_comp]
        congr 1; funext i
        dsimp only [perm_each]
        by_cases hi : i = i₀
        · subst hi
          simp only [dite_true, eqToHom_refl, Category.comp_id]
          have hSub_i := ih (Ds i).size hsz_i₀ hs (Ds i) le_rfl hp_i₀ hv_sub_i₀ hsub_i₀
          have h_hs' : interp M (hs' i) =
              eqToHom (show interpCtx M (Γs' i) = interpCtx M (shiftCtx e Γ ++ Γ₀') from by
                simp [Γs']) ≫ interp M hsub_i₀ :=
            interp_cast M (by simp [Γs']) (by simp [ts']) hsub_i₀ (hs' i)
          have hSh_i : eqToHom (show interpCtx M (Function.update Γs_rest i
                (shiftCtx (dg + e) Γ ++ Γs_rest i) i) =
                interpCtx M (shiftCtx dg (Γs' i)) from by rw [← hShEq]) ≫
              (ctxShiftIso M dg (Γs' i)).hom ≫ (M.act dg).map (interp M (hs' i)) =
              eqToHom (show interpCtx M (Function.update Γs_rest i
                (shiftCtx (dg + e) Γ ++ Γs_rest i) i) =
                interpCtx M (shiftCtx (dg + e) Γ ++ Γs_rest i) from by simp) ≫
              eqToHom (show interpCtx M (shiftCtx (dg + e) Γ ++ Γs_rest i) =
                interpCtx M (shiftCtx dg (shiftCtx e Γ ++ Γ₀')) from by
                  simp [Γs_rest, shiftCtx_append, shiftCtx_add]) ≫
              (ctxShiftIso M dg (shiftCtx e Γ ++ Γ₀')).hom ≫
              (M.act dg).map (interp M hsub_i₀) := by
            rw [h_hs', (M.act dg).map_comp]
            have hGen2 : ∀ (X : Ctx chip) (hX : X = shiftCtx e Γ ++ Γ₀'),
                eqToHom (show interpCtx M (Function.update Γs_rest i
                    (shiftCtx (dg + e) Γ ++ Γs_rest i) i) =
                    interpCtx M (shiftCtx dg X) from by
                      rw [hX]; simp [Γs_rest, shiftCtx_append, shiftCtx_add]) ≫
                  (ctxShiftIso M dg X).hom ≫
                  (M.act dg).map (eqToHom (congrArg (interpCtx M) hX)) =
                eqToHom (show interpCtx M (Function.update Γs_rest i
                    (shiftCtx (dg + e) Γ ++ Γs_rest i) i) =
                    interpCtx M (shiftCtx (dg + e) Γ ++ Γs_rest i) from by simp) ≫
                  eqToHom (show interpCtx M (shiftCtx (dg + e) Γ ++ Γs_rest i) =
                    interpCtx M (shiftCtx dg (shiftCtx e Γ ++ Γ₀')) from by
                      simp [Γs_rest, shiftCtx_append, shiftCtx_add]) ≫
                  (ctxShiftIso M dg (shiftCtx e Γ ++ Γ₀')).hom := by
              rintro _ rfl; simp
            rw [← Category.assoc (ctxShiftIso M dg _).hom, ← Category.assoc (eqToHom _),
              hGen2 (Γs' i) (by simp [Γs'])]
            simp only [Category.assoc]
          rw [hSh_i, hSub_i]
          have hShift := subst_shift_prefix_hom M dg e x' A' Γ Γ₀' (interp M hs)
          have hnd_xΓ₀' : ((x', e, A') :: Γ₀').Nodup :=
            hp_i₀.nodup_iff.mp (ctxValid_nodup (Ds i).ctxValid)
          have hshPerm := ctxPermIso_shift M dg hp_i₀.symm hnd_xΓ₀'
          have hSing : (ψ_e ▷ interpCtx M (Γs_rest i)) ≫
              (interpCtxAppendIso M [(x', dg + e, A')] (Γs_rest i)).inv =
              ψ ▷ interpCtx M (Γs_rest i) := by
            rw [interpCtxAppendIso_singleton_inv, ← MonoidalCategory.comp_whiskerRight]
            simp only [ψ_e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [← Category.assoc (ψ_e ▷ _), hSing]
          have hGen3 : ∀ (R : Ctx chip) (hR : R = shiftCtx dg Γ₀'),
              eqToHom (show interpCtx M (shiftCtx (dg + e) Γ ++ R) =
                  interpCtx M (shiftCtx dg (shiftCtx e Γ ++ Γ₀')) from by
                    rw [hR, shiftCtx_append, shiftCtx_add]) ≫
                (ctxShiftIso M dg (shiftCtx e Γ ++ Γ₀')).hom ≫
                (M.act dg).map ((interpCtxAppendIso M (shiftCtx e Γ) Γ₀').hom ≫
                  (((ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs)) ▷ interpCtx M Γ₀') ≫
                  (ctxPermIso M hp_i₀.symm).hom ≫ interpDeriv M (Ds i)) =
              (interpCtxAppendIso M (shiftCtx (dg + e) Γ) R).hom ≫
                (ψ ▷ interpCtx M R) ≫
                eqToHom (show interpCtx M ((x', dg + e, A') :: R) =
                  interpCtx M ((x', dg + e, A') :: shiftCtx dg Γ₀') from by rw [hR]) ≫
                (ctxPermIso M hp_sh_i₀.symm).hom ≫
                (ctxShiftIso M dg (Γs i)).hom ≫ (M.act dg).map (interpDeriv M (Ds i)) := by
            rintro _ rfl
            have hGrp : (interpCtxAppendIso M (shiftCtx e Γ) Γ₀').hom ≫
                (((ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs)) ▷ interpCtx M Γ₀') ≫
                (ctxPermIso M hp_i₀.symm).hom ≫ interpDeriv M (Ds i) =
                ((interpCtxAppendIso M (shiftCtx e Γ) Γ₀').hom ≫
                  (((ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs)) ▷ interpCtx M Γ₀')) ≫
                (ctxPermIso M hp_i₀.symm).hom ≫ interpDeriv M (Ds i) := by
              simp only [Category.assoc]
            have hPermEq : eqToHom (congrArg (interpCtx M) (shiftCtx_cons dg x' e A' Γ₀').symm) ≫
                (ctxPermIso M (shiftCtx_perm dg hp_i₀.symm)).hom =
                (ctxPermIso M hp_sh_i₀.symm).hom := by
              rw [ctxPermIso_congr M (shiftCtx_cons dg x' e A' Γ₀') rfl
                (hp := shiftCtx_perm dg hp_i₀.symm)]
              simp only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
            rw [hGrp, (M.act dg).map_comp,
              ← Category.assoc (ctxShiftIso M dg _).hom, ← Category.assoc (eqToHom _), hShift]
            simp only [Category.assoc, (M.act dg).map_comp, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc (ctxShiftIso M dg ((x', e, A') :: Γ₀')).hom, ← hshPerm,
              ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _), hPermEq]
            simp only [Category.assoc]; rfl
          have h3 := hGen3 (Γs_rest i) (by simp [Γs_rest])
          rw [h3]
          simp only [Category.assoc, eqToHom_trans_assoc]
        · rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hi)]
          have hΓi : Γs' i = Γs i := Function.update_of_ne hi _ _
          have hti : ts' i = ts i := Function.update_of_ne hi _ _
          have h_hs' : interp M (hs' i) =
              eqToHom (congrArg (interpCtx M) hΓi) ≫ interpDeriv M (Ds i) := by
            rw [interp_cast M hΓi.symm hti.symm ⟨Ds i⟩ (hs' i),
              interp_eq_of_deriv M (Ds i) ⟨Ds i⟩]
          rw [h_hs', (M.act dg).map_comp]
          have hGen2 : ∀ (X : Ctx chip) (hX : X = Γs i),
              eqToHom (show interpCtx M (Function.update Γs_rest i₀
                  (shiftCtx (dg + e) Γ ++ Γs_rest i₀) i) =
                  interpCtx M (shiftCtx dg X) from by
                    rw [hX]; simp [Γs_rest, Function.update_of_ne hi]) ≫
                (ctxShiftIso M dg X).hom ≫
                (M.act dg).map (eqToHom (congrArg (interpCtx M) hX)) =
              eqToHom (show interpCtx M (Function.update Γs_rest i₀
                  (shiftCtx (dg + e) Γ ++ Γs_rest i₀) i) =
                  interpCtx M (shiftCtx dg (Γs i)) from by
                    simp [Γs_rest, Function.update_of_ne hi]) ≫
                (ctxShiftIso M dg (Γs i)).hom := by
            rintro _ rfl; simp
          rw [← Category.assoc (ctxShiftIso M dg _).hom, ← Category.assoc (eqToHom _),
            hGen2 (Γs' i) hΓi]
          simp only [Category.assoc, eqToHom_trans_assoc]
      have hSingMain : (ψ_e ▷ interpCtx M (concatCtx Γs_rest)) ≫
          (interpCtxAppendIso M [(x', dg + e, A')] (concatCtx Γs_rest)).inv =
          ψ ▷ interpCtx M (concatCtx Γs_rest) := by
        rw [interpCtxAppendIso_singleton_inv, ← MonoidalCategory.comp_whiskerRight]
        simp only [ψ_e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      dsimp only
      calc (ctxPermIso M hp_top).hom ≫
            (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs' i))).hom ≫
            tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs' i)).hom ≫
              (M.act dg).map (interp M (hs' i))) ≫
            (tensorObjFnIso (M.act dg)
              (fun i ↦ Iso.refl ((M.act dg).obj (M.interpQubit (chip.qubits g i))))).inv ≫
            M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm
          = (interpCtxAppendIso M (shiftCtx (dg + e) Γ) Δ).hom ≫
            (interpCtx M (shiftCtx (dg + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
            (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (concatCtx Γs_rest)).inv ≫
            ((ctxPermIso M (concatCtx_update_perm Γs_rest i₀ (shiftCtx (dg + e) Γ))).hom ≫
              (ctxConcatIso M
                (Function.update Γs_rest i₀ (shiftCtx (dg + e) Γ ++ Γs_rest i₀))).hom ≫
              tensorHomFn (fun i ↦
                if h : i = i₀ then
                  eqToHom (by subst h; simp) ≫
                    (interpCtxAppendIso M (shiftCtx (dg + e) Γ) (Γs_rest i₀)).hom ≫
                    (ψ_e ▷ interpCtx M (Γs_rest i₀)) ≫
                    (interpCtxAppendIso M [(x', dg + e, A')] (Γs_rest i₀)).inv ≫
                    eqToHom (by subst h; simp)
                else
                  eqToHom (by simp [Function.update_of_ne h]))) ≫
            tensorHomFn perm_each ≫
            tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs i)).hom ≫
              (M.act dg).map (interpDeriv M (Ds i))) ≫
            (tensorObjFnIso (M.act dg)
              (fun i ↦ Iso.refl ((M.act dg).obj (M.interpQubit (chip.qubits g i))))).inv ≫
            M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm := by
            rw [← Category.assoc (ctxPermIso M hp_top).hom, hP_top]
            simp only [Category.assoc]
            congr 1; congr 1; congr 1; congr 1; congr 1
            rw [← Category.assoc (eqToHom _), hMid]; simp only [Category.assoc]
        _ = (interpCtxAppendIso M (shiftCtx (dg + e) Γ) Δ).hom ≫
            (ψ ▷ interpCtx M Δ) ≫
            (((M.act (dg + e)).obj (interpTy M A') ◁ (ctxPermIso M hp_Δ).hom) ≫
              (ctxPermIso M (concatCtx_update_perm Γs_rest i₀ [(x', dg + e, A')])).hom ≫
              (ctxConcatIso M
                (Function.update Γs_rest i₀ ([(x', dg + e, A')] ++ Γs_rest i₀))).hom ≫
              tensorHomFn perm_each) ≫
            tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs i)).hom ≫
              (M.act dg).map (interpDeriv M (Ds i))) ≫
            (tensorObjFnIso (M.act dg)
              (fun i ↦ Iso.refl ((M.act dg).obj (M.interpQubit (chip.qubits g i))))).inv ≫
            M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm := by
            rw [← hnat]
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            congr 1
            rw [← Category.assoc (ψ_e ▷ _), hSingMain,
              ← Category.assoc (interpCtx M _ ◁ _), ← id_tensorHom, ← tensorHom_id,
              tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
              ← Category.comp_id ψ, ← Category.id_comp (ctxPermIso M hp_Δ).hom,
              ← tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
            simp only [Category.assoc, Category.comp_id, Category.id_comp]
        _ = (interpCtxAppendIso M (shiftCtx (dg + e) Γ) Δ).hom ≫
            (ψ ▷ interpCtx M Δ) ≫
            (ctxPermIso M hp.symm).hom ≫
            (ctxConcatIso M (fun i ↦ shiftCtx dg (Γs i))).hom ≫
            tensorHomFn (fun i ↦ (ctxShiftIso M dg (Γs i)).hom ≫
              (M.act dg).map (interpDeriv M (Ds i))) ≫
            (tensorObjFnIso (M.act dg)
              (fun i ↦ Iso.refl ((M.act dg).obj (M.interpQubit (chip.qubits g i))))).inv ≫
            M.interpGate g ≫ eqToHom (interpTy_gateOutTy M g).symm := by
            rw [← hP_symm]; simp only [Category.assoc]
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size_pair] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size_pair] at hsz; omega
      have hmem : (x, d, A) ∈ Γs ++ Δt := hp.symm.mem_iff.mp List.mem_cons_self
      rcases List.mem_append.mp hmem with hL | hR
      · let Γs' : Ctx chip := Γs.erase (x, d, A)
        have hp_s : Γs.Perm ((x, d, A) :: Γs') := List.perm_cons_erase hL
        have hp_Δ : Δ.Perm (Γs' ++ Δt) :=
          (List.perm_cons (x, d, A)).mp (hp.symm.trans (hp_s.append_right Δt))
        have hx_not_t : x ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 x (List.mem_map.mpr ⟨_, hL, rfl⟩)
        have hp_top : (shiftCtx d Γ ++ Δ).Perm ((shiftCtx d Γ ++ Γs') ++ Δt) := by
          rw [List.append_assoc]; exact hp_Δ.append_left (shiftCtx d Γ)
        have hv_pair' : CtxValid ((shiftCtx d Γ ++ Γs') ++ Δt) := ctxValid_of_perm hp_top hv
        have hv_sub_s : CtxValid (shiftCtx d Γ ++ Γs') := ctxValid_append_left hv_pair'
        have hsub_s : HasType chip (shiftCtx d Γ ++ Γs') (Term.subst s' x s) As :=
          hs.subst (HasType.perm hp_s ⟨Ds'⟩) hv_sub_s
        have hterm : Term.subst (.pair s' t') x s = .pair (Term.subst s' x s) t' := by
          rw [Term.subst_pair, Term.subst_eq_of_notMem hx_not_t]
        have hpair' : HasType chip ((shiftCtx d Γ ++ Γs') ++ Δt)
            (.pair (Term.subst s' x s) t') (.tensor As Bt) :=
          HasType.pair hsub_s ⟨Dt'⟩ hv_pair'
        have hcast : HasType chip (shiftCtx d Γ ++ Δ) (.pair (Term.subst s' x s) t')
            (.tensor As Bt) := hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hpair', interp_pair M hsub_s ⟨Dt'⟩ hv_pair' hpair',
          interp_eq_of_deriv M Dt' ⟨Dt'⟩, interpDeriv_pair,
          ih Ds'.size hsz_s hs Ds' le_rfl hp_s hv_sub_s hsub_s]
        have hP_top : (ctxPermIso M hp_top).hom =
            (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
            (interpCtx M (shiftCtx d Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
            (interpCtxAppendIso M (shiftCtx d Γ) (Γs' ++ Δt)).inv ≫
            eqToHom (congrArg (interpCtx M) (List.append_assoc (shiftCtx d Γ) Γs' Δt).symm) := by
          rw [ctxPermIso_congr M rfl (List.append_assoc (shiftCtx d Γ) Γs' Δt) (hp := hp_top)]
          have hApp : (ctxPermIso M (hp_Δ.append_left (shiftCtx d Γ))).hom =
              (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
              (interpCtx M (shiftCtx d Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
              (interpCtxAppendIso M (shiftCtx d Γ) (Γs' ++ Δt)).inv := by
            apply (cancel_mono (interpCtxAppendIso M (shiftCtx d Γ) (Γs' ++ Δt)).hom).mp
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
              ctxPermIso_append_right M (shiftCtx d Γ) hp_Δ]
          rw [hApp]; simp only [Category.assoc, eqToHom_refl, Category.id_comp]
        have hP_symm : (ctxPermIso M hp.symm).hom ≫ (interpCtxAppendIso M Γs Δt).hom =
            ((M.act d).obj (interpTy M A) ◁ (ctxPermIso M hp_Δ).hom) ≫
            (interpCtxAppendIso M ((x, d, A) :: Γs') Δt).hom ≫
            ((ctxPermIso M hp_s.symm).hom ▷ interpCtx M Δt) := by
          have hp1 : ((x, d, A) :: Δ).Perm ((x, d, A) :: (Γs' ++ Δt)) := hp_Δ.cons (x, d, A)
          have hp2 : ((x, d, A) :: (Γs' ++ Δt)).Perm (Γs ++ Δt) := hp_s.symm.append_right Δt
          rw [← ctxPermIso_trans M hp1 hp2 hnd_xΔ, ctxPermIso_cons M (x, d, A) hp1,
            Category.assoc, ctxPermIso_append_left M hp_s.symm Δt (hp1.nodup_iff.mp hnd_xΔ)]
        have hLeft := subst_append_left_hom M (shiftCtx d Γ) Γs' Δt x d A ψ
        have hSplit : (((interpCtxAppendIso M (shiftCtx d Γ) Γs').hom ≫
              (ψ ▷ interpCtx M Γs') ≫ (ctxPermIso M hp_s.symm).hom ≫ interpDeriv M Ds') ⊗ₘ
              interpDeriv M Dt') =
            (((interpCtxAppendIso M (shiftCtx d Γ) Γs').hom ≫ (ψ ▷ interpCtx M Γs')) ▷
              interpCtx M Δt) ≫
            ((ctxPermIso M hp_s.symm).hom ▷ interpCtx M Δt) ≫
            (interpDeriv M Ds' ⊗ₘ interpDeriv M Dt') := by
          rw [← tensorHom_id ((ctxPermIso M hp_s.symm).hom), tensorHom_comp_tensorHom,
            ← tensorHom_id ((interpCtxAppendIso M (shiftCtx d Γ) Γs').hom ≫ _),
            tensorHom_comp_tensorHom]
          simp only [Category.id_comp, Category.assoc]
        rw [hP_top, hSplit]
        simp only [Category.assoc]
        rw [← Category.assoc (interpCtxAppendIso M _ Δt).hom,
          ← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _ ≫ _), hLeft]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        rw [← Category.assoc (interpCtx M _ ◁ _), ← id_tensorHom, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          ← Category.comp_id ψ, ← Category.id_comp (ctxPermIso M hp_Δ).hom,
          ← tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
        simp only [Category.assoc]
        congr 1
        rw [← Category.assoc (ctxPermIso M hp.symm).hom, hP_symm]
        simp only [Category.assoc]
      · let Δt' : Ctx chip := Δt.erase (x, d, A)
        have hp_t : Δt.Perm ((x, d, A) :: Δt') := List.perm_cons_erase hR
        have hp_Δ : Δ.Perm (Γs ++ Δt') :=
          (List.perm_cons (x, d, A)).mp (hp.symm.trans ((hp_t.append_left Γs).trans
            (List.perm_middle (a := (x, d, A)) (l₁ := Γs) (l₂ := Δt'))))
        have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hxs
          exact (ctxValid_append_iff.mp hv_pair).2.2 x hxs (List.mem_map.mpr ⟨_, hR, rfl⟩)
        have hp_top : (shiftCtx d Γ ++ Δ).Perm (Γs ++ (shiftCtx d Γ ++ Δt')) :=
          (hp_Δ.append_left (shiftCtx d Γ)).trans (by
            simpa [List.append_assoc] using
              (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := Γs)).append_right Δt')
        have hv_pair' : CtxValid (Γs ++ (shiftCtx d Γ ++ Δt')) := ctxValid_of_perm hp_top hv
        have hv_sub_t : CtxValid (shiftCtx d Γ ++ Δt') := ctxValid_append_right hv_pair'
        have hsub_t : HasType chip (shiftCtx d Γ ++ Δt') (Term.subst t' x s) Bt :=
          hs.subst (HasType.perm hp_t ⟨Dt'⟩) hv_sub_t
        have hterm : Term.subst (.pair s' t') x s = .pair s' (Term.subst t' x s) := by
          rw [Term.subst_pair, Term.subst_eq_of_notMem hx_not_s]
        have hpair' : HasType chip (Γs ++ (shiftCtx d Γ ++ Δt'))
            (.pair s' (Term.subst t' x s)) (.tensor As Bt) :=
          HasType.pair ⟨Ds'⟩ hsub_t hv_pair'
        have hcast : HasType chip (shiftCtx d Γ ++ Δ) (.pair s' (Term.subst t' x s))
            (.tensor As Bt) := hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hpair', interp_pair M ⟨Ds'⟩ hsub_t hv_pair' hpair',
          interp_eq_of_deriv M Ds' ⟨Ds'⟩, interpDeriv_pair,
          ih Dt'.size hsz_t hs Dt' le_rfl hp_t hv_sub_t hsub_t]
        have hstep := subst_append_right_step M ψ (interpDeriv M Ds') hp_t hp_Δ hp hp_top
          hnd_sub hnd_xΔ
        have hSplit : (interpDeriv M Ds' ⊗ₘ
              ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
                (ctxPermIso M hp_t.symm).hom ≫ interpDeriv M Dt')) =
            (interpDeriv M Ds' ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
            (interpTy M As ◁ ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫
              (ψ ▷ interpCtx M Δt') ≫ (ctxPermIso M hp_t.symm).hom)) ≫
            (interpTy M As ◁ interpDeriv M Dt') := by
          rw [← id_tensorHom (interpTy M As) (interpDeriv M Dt'),
            ← id_tensorHom (interpTy M As) ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ _),
            tensorHom_comp_tensorHom, ← tensorHom_id (interpDeriv M Ds'),
            tensorHom_comp_tensorHom]
          simp only [Category.comp_id, Category.id_comp, Category.assoc]
        have hSplitR : (interpDeriv M Ds' ⊗ₘ interpDeriv M Dt') =
            (interpDeriv M Ds' ▷ interpCtx M Δt) ≫ (interpTy M As ◁ interpDeriv M Dt') := by
          rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp]
        rw [hSplit, hSplitR]
        simp only [← Category.assoc] at hstep ⊢
        rw [hstep]
    | @letPair Γs Δt s' t' A' B' _ d' y z hyz hy hz hyΔ hzΔ Ds' Dt' hv_lp =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size_letPair] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size_letPair] at hsz; omega
      have hmem : (x, d, A) ∈ shiftCtx d' Γs ++ Δt := hp.symm.mem_iff.mp List.mem_cons_self
      rcases List.mem_append.mp hmem with hL | hR
      · rcases List.mem_map.mp hL with ⟨⟨x', e, A₀⟩, hmem_s, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hx_eq, hd_eq, hA_eq⟩
        subst hx_eq; subst hA_eq; subst hd_eq
        let Γs' : Ctx chip := Γs.erase (x', e, A₀)
        have hp_s : Γs.Perm ((x', e, A₀) :: Γs') := List.perm_cons_erase hmem_s
        have hp_sh : (shiftCtx d' Γs).Perm ((x', d' + e, A₀) :: shiftCtx d' Γs') :=
          shiftCtx_perm d' hp_s
        have hp_Δ : Δ.Perm (shiftCtx d' Γs' ++ Δt) :=
          (List.perm_cons (x', d' + e, A₀)).mp (hp.symm.trans (hp_sh.append_right Δt))
        have hx_not_t : x' ∉ Term.fvSet t' := by
          rw [fvSet_eq_ctxVarSet_letPair hy hz hyΔ hzΔ Dt', mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_lp).2.2 x' (List.mem_map.mpr ⟨_, hL, rfl⟩)
        have hEqShift : shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt =
            shiftCtx (d' + e) Γ ++ (shiftCtx d' Γs' ++ Δt) := by
          rw [shiftCtx_append, shiftCtx_add, List.append_assoc]
        have hp_top : (shiftCtx (d' + e) Γ ++ Δ).Perm
            (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt) := by
          rw [hEqShift]; exact hp_Δ.append_left (shiftCtx (d' + e) Γ)
        have hv_lp' : CtxValid (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt) :=
          ctxValid_of_perm hp_top hv
        have hv_sub_s : CtxValid (shiftCtx e Γ ++ Γs') :=
          (ctxValid_shiftCtx_iff d' _).mp (ctxValid_append_left hv_lp')
        have hsub_s : HasType chip (shiftCtx e Γ ++ Γs') (Term.subst s' x' s) (.tensor A' B') :=
          hs.subst (HasType.perm hp_s ⟨Ds'⟩) hv_sub_s
        have hterm : Term.subst (.letPair s' t') x' s = .letPair (Term.subst s' x' s) t' := by
          rw [Term.subst_letPair, Term.subst_eq_of_notMem hx_not_t]
        have hlp' : HasType chip (shiftCtx d' (shiftCtx e Γ ++ Γs') ++ Δt)
            (.letPair (Term.subst s' x' s) t') B :=
          HasType.letPair d' y z hyz hy hz hyΔ hzΔ hsub_s ⟨Dt'⟩ hv_lp'
        have hcast : HasType chip (shiftCtx (d' + e) Γ ++ Δ) (.letPair (Term.subst s' x' s) t') B :=
          hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hlp',
          interp_letPair M d' y z hyz hy hz hyΔ hzΔ hsub_s ⟨Dt'⟩ hv_lp' hlp',
          interp_eq_of_deriv M Dt' ⟨Dt'⟩, interpDeriv_letPair,
          ih Ds'.size hsz_s hs Ds' le_rfl hp_s hv_sub_s hsub_s]
        have hnd_xΓs' : ((x', e, A₀) :: Γs').Nodup :=
          hp_s.nodup_iff.mp (ctxValid_nodup Ds'.ctxValid)
        have hstep := subst_shift_left_step M (interp M hs) (interpDeriv M Ds')
          (Functor.OplaxMonoidal.δ (M.act d') (interpTy M A') (interpTy M B'))
          hp_s hp_Δ hp hp_top hnd_xΓs' hnd_xΔ
        simp only [← Category.assoc] at hstep ⊢
        rw [hstep]
      · let Δt' : Ctx chip := Δt.erase (x, d, A)
        have hp_t : Δt.Perm ((x, d, A) :: Δt') := List.perm_cons_erase hR
        have hp_Δ : Δ.Perm (shiftCtx d' Γs ++ Δt') :=
          (List.perm_cons (x, d, A)).mp (hp.symm.trans ((hp_t.append_left (shiftCtx d' Γs)).trans
            (List.perm_middle (a := (x, d, A)) (l₁ := shiftCtx d' Γs) (l₂ := Δt'))))
        have hx_not_s : x ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hxs
          exact (ctxValid_append_iff.mp hv_lp).2.2 x (by simpa using hxs)
            (List.mem_map.mpr ⟨_, hR, rfl⟩)
        have hp_top : (shiftCtx d Γ ++ Δ).Perm (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt')) :=
          (hp_Δ.append_left (shiftCtx d Γ)).trans (by
            simpa [List.append_assoc] using
              (List.perm_append_comm (l₁ := shiftCtx d Γ) (l₂ := shiftCtx d' Γs)).append_right Δt')
        have hv_lp' : CtxValid (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt')) :=
          ctxValid_of_perm hp_top hv
        have hv_sub_t : CtxValid (shiftCtx d Γ ++ Δt') := ctxValid_append_right hv_lp'
        let avoid : Finset Var :=
          Term.fvSet t' ∪ ctxVarSet Δt ∪ ctxVarSet Γ ∪ {x, y, z} ∪
            ctxVarSet (shiftCtx d Γ ++ Δt')
        let y' : Var := freshVar avoid
        have hy'_not : y' ∉ avoid := freshVar_notMem avoid
        let z' : Var := freshVar (insert y' avoid)
        have hz'_not : z' ∉ insert y' avoid := freshVar_notMem (insert y' avoid)
        have hy'z' : y' ≠ z' := fun heq ↦ hz'_not (by simp [heq])
        have hy'_ne_y : y' ≠ y := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hy'_ne_z : y' ≠ z := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hz'_ne_y : z' ≠ y := fun heq ↦ hz'_not (by simp [avoid, heq])
        have hz'_ne_z : z' ≠ z := fun heq ↦ hz'_not (by simp [avoid, heq])
        have hy'_ne_x : y' ≠ x := fun heq ↦ hy'_not (by simp [avoid, heq])
        have hz'_ne_x : z' ≠ x := fun heq ↦ hz'_not (by simp [avoid, heq])
        let σ : Equiv.Perm Var := (Equiv.swap y y').trans (Equiv.swap z z')
        have hσ_y : σ y = y' := by
          simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy'_ne_z hy'z']
        have hσ_z : σ z = z' := by
          simp [σ, Equiv.swap_apply_of_ne_of_ne hyz.symm hy'_ne_z.symm, Equiv.swap_apply_left]
        have hσ_fix : ∀ w, w ≠ y → w ≠ z → w ≠ y' → w ≠ z' → σ w = w := by
          intro w hwy hwz hwy' hwz'
          simp [σ, Equiv.swap_apply_of_ne_of_ne hwy hwy', Equiv.swap_apply_of_ne_of_ne hwz hwz']
        have hσ_t' : Term.rename σ t' = t' := by
          apply Term.rename_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hy (h ▸ hw)) (fun h ↦ hz (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        have hσ_Δt : renameCtx σ Δt = Δt := by
          apply renameCtx_eq_self
          intro w hw
          exact hσ_fix w (fun h ↦ hyΔ (h ▸ hw)) (fun h ↦ hzΔ (h ▸ hw))
            (fun h ↦ hy'_not (by simp [avoid, h ▸ hw]))
            (fun h ↦ hz'_not (by simp [avoid, h ▸ hw]))
        have hCtxRen : renameCtx σ ((y, d', A') :: (z, d', B') :: Δt) =
            (y', d', A') :: (z', d', B') :: Δt := by
          rw [renameCtx_cons, renameCtx_cons, hσ_y, hσ_z, hσ_Δt]
        have hTermRen : Term.rename σ (Term.open2 t' (.fvar y) (.fvar z)) =
            Term.open2 t' (.fvar y') (.fvar z') := by
          rw [Term.rename_open2, Term.rename_fvar, Term.rename_fvar, hσ_y, hσ_z, hσ_t']
        let Dt_ren : Deriv chip ((y', d', A') :: (z', d', B') :: Δt)
            (Term.open2 t' (.fvar y') (.fvar z')) B :=
          castDeriv hCtxRen hTermRen (renameDeriv σ Dt')
        have hsz_ren : Dt_ren.size < n := by
          simpa only [Dt_ren, size_castDeriv, size_renameDeriv] using hsz_t
        have hInterpRen : interpDeriv M Dt_ren = interpDeriv M Dt' := by
          rw [interpDeriv_castDeriv, interpDeriv_renameDeriv, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        have hy'_not_sub : y' ∉ ctxVars (shiftCtx d Γ ++ Δt') := fun h ↦
          hy'_not (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))
        have hz'_not_sub : z' ∉ ctxVars (shiftCtx d Γ ++ Δt') := fun h ↦
          hz'_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h)))
        have hy'_not_sub_t : y' ∉ Term.fvSet (Term.subst t' x s) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hy'_not (by simp [avoid, h]))
            (by rw [hs.fvSet_eq_ctxVarSet]; exact fun h ↦ hy'_not (by simp [avoid, h]))
        have hz'_not_sub_t : z' ∉ Term.fvSet (Term.subst t' x s) :=
          Term.notMem_fvSet_subst (fun _ ↦ fun h ↦ hz'_not (by simp [avoid, h]))
            (by rw [hs.fvSet_eq_ctxVarSet]; exact fun h ↦ hz'_not (by simp [avoid, h]))
        have hp_dt_ren : ((y', d', A') :: (z', d', B') :: Δt).Perm
            ((x, d, A) :: (y', d', A') :: (z', d', B') :: Δt') :=
          ((hp_t.cons (z', d', B')).cons (y', d', A')).trans
            (((List.Perm.swap (x, d, A) (z', d', B') Δt').cons (y', d', A')).trans
              (List.Perm.swap (x, d, A) (y', d', A') ((z', d', B') :: Δt')))
        have hp_dt_sub : ((y', d', A') :: (z', d', B') :: (shiftCtx d Γ ++ Δt')).Perm
            (shiftCtx d Γ ++ (y', d', A') :: (z', d', B') :: Δt') :=
          ((List.perm_middle (a := (z', d', B')) (l₁ := shiftCtx d Γ) (l₂ := Δt')).symm.cons
            (y', d', A')).trans
            (List.perm_middle (a := (y', d', A')) (l₁ := shiftCtx d Γ)
              (l₂ := (z', d', B') :: Δt')).symm
        have hv_dt_sub : CtxValid (shiftCtx d Γ ++ (y', d', A') :: (z', d', B') :: Δt') := by
          apply ctxValid_of_perm hp_dt_sub
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hy'z'] using hy'_not_sub, hz'_not_sub, hv_sub_t⟩
        have hsub_open : Term.subst (Term.open2 t' (.fvar y') (.fvar z')) x s =
            Term.open2 (Term.subst t' x s) (.fvar y') (.fvar z') :=
          Term.subst_open2_var hy'_ne_x.symm hz'_ne_x.symm (hs.elim fun Ds ↦ Ds.lc)
        have hsub_dt_mid : HasType chip (shiftCtx d Γ ++ (y', d', A') :: (z', d', B') :: Δt')
            (Term.subst (Term.open2 t' (.fvar y') (.fvar z')) x s) B :=
          hs.subst (HasType.perm hp_dt_ren ⟨Dt_ren⟩) hv_dt_sub
        have hsub_dt : HasType chip ((y', d', A') :: (z', d', B') :: (shiftCtx d Γ ++ Δt'))
            (Term.open2 (Term.subst t' x s) (.fvar y') (.fvar z')) B :=
          hsub_open ▸ HasType.perm hp_dt_sub.symm hsub_dt_mid
        have hterm : Term.subst (.letPair s' t') x s = .letPair s' (Term.subst t' x s) := by
          rw [Term.subst_letPair, Term.subst_eq_of_notMem hx_not_s]
        have hlp' : HasType chip (shiftCtx d' Γs ++ (shiftCtx d Γ ++ Δt'))
            (.letPair s' (Term.subst t' x s)) B :=
          HasType.letPair d' y' z' hy'z' hy'_not_sub_t hz'_not_sub_t
            hy'_not_sub hz'_not_sub ⟨Ds'⟩ hsub_dt hv_lp'
        have hcast : HasType chip (shiftCtx d Γ ++ Δ) (.letPair s' (Term.subst t' x s)) B :=
          hterm ▸ hsub
        rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
          interp_perm M hp_top hcast hlp',
          interp_letPair M d' y' z' hy'z' hy'_not_sub_t hz'_not_sub_t
            hy'_not_sub hz'_not_sub ⟨Ds'⟩ hsub_dt hv_lp' hlp',
          interp_eq_of_deriv M Ds' ⟨Ds'⟩, interpDeriv_letPair]
        have hsub_dt_eq : interp M hsub_dt =
            (ctxPermIso M hp_dt_sub).hom ≫
            (interpCtxAppendIso M (shiftCtx d Γ) ((y', d', A') :: (z', d', B') :: Δt')).hom ≫
            (ψ ▷ interpCtx M ((y', d', A') :: (z', d', B') :: Δt')) ≫
            (ctxPermIso M hp_dt_ren.symm).hom ≫ interpDeriv M Dt_ren := by
          have hc : HasType chip ((y', d', A') :: (z', d', B') :: (shiftCtx d Γ ++ Δt'))
              (Term.subst (Term.open2 t' (.fvar y') (.fvar z')) x s) B :=
            hsub_open.symm ▸ hsub_dt
          rw [interp_cast M rfl hsub_open hc hsub_dt, eqToHom_refl, Category.id_comp,
            interp_perm M hp_dt_sub hc hsub_dt_mid,
            ih Dt_ren.size hsz_ren hs Dt_ren le_rfl hp_dt_ren hv_dt_sub hsub_dt_mid]
        rw [hsub_dt_eq]
        have hnd_yz_sub : ((y', d', A') :: (z', d', B') :: (shiftCtx d Γ ++ Δt')).Nodup :=
          ctxValid_nodup (ctxValid_of_perm hp_dt_sub.symm hv_dt_sub)
        have hnd_z_sub : ((z', d', B') :: (shiftCtx d Γ ++ Δt')).Nodup :=
          (List.nodup_cons.mp hnd_yz_sub).2
        have hnd_y_mid : ((y', d', A') :: (shiftCtx d Γ ++ (z', d', B') :: Δt')).Nodup :=
          ((List.perm_middle (a := (z', d', B')) (l₁ := shiftCtx d Γ) (l₂ := Δt')).symm.cons
            (y', d', A')).nodup_iff.mp hnd_yz_sub
        have hne_xz : (x, d, A) ≠ (z', d', B') := fun h ↦ hz'_ne_x (Prod.mk.inj h).1.symm
        have hne_xy : (x, d, A) ≠ (y', d', A') := fun h ↦ hy'_ne_x (Prod.mk.inj h).1.symm
        have hConsZ := subst_cons_hom M (z', d', B') (shiftCtx d Γ) Δt' x d A ψ hnd_z_sub hne_xz
          (List.perm_middle (a := (z', d', B')) (l₁ := shiftCtx d Γ) (l₂ := Δt')).symm
          (List.Perm.swap (z', d', B') (x, d, A) Δt')
        have hConsY := subst_cons_hom M (y', d', A') (shiftCtx d Γ) ((z', d', B') :: Δt') x d A ψ
          hnd_y_mid hne_xy
          (List.perm_middle (a := (y', d', A')) (l₁ := shiftCtx d Γ)
            (l₂ := (z', d', B') :: Δt')).symm
          (List.Perm.swap (y', d', A') (x, d, A) ((z', d', B') :: Δt'))
        have hYZ : (((M.act d').obj (interpTy M A') ⊗ (M.act d').obj (interpTy M B')) ◁
              ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
                (ctxPermIso M hp_t.symm).hom)) ≫
            (α_ ((M.act d').obj (interpTy M A')) ((M.act d').obj (interpTy M B'))
              (interpCtx M Δt)).hom =
            (α_ ((M.act d').obj (interpTy M A')) ((M.act d').obj (interpTy M B'))
              (interpCtx M (shiftCtx d Γ ++ Δt'))).hom ≫
            (ctxPermIso M hp_dt_sub).hom ≫
            (interpCtxAppendIso M (shiftCtx d Γ) ((y', d', A') :: (z', d', B') :: Δt')).hom ≫
            (ψ ▷ interpCtx M ((y', d', A') :: (z', d', B') :: Δt')) ≫
            (ctxPermIso M hp_dt_ren.symm).hom := by
          have hp_sub_1 : ((y', d', A') :: (z', d', B') :: (shiftCtx d Γ ++ Δt')).Perm
              ((y', d', A') :: (shiftCtx d Γ ++ (z', d', B') :: Δt')) :=
            (List.perm_middle (a := (z', d', B')) (l₁ := shiftCtx d Γ) (l₂ := Δt')).symm.cons _
          have hp_sub_2 : ((y', d', A') :: (shiftCtx d Γ ++ (z', d', B') :: Δt')).Perm
              (shiftCtx d Γ ++ (y', d', A') :: (z', d', B') :: Δt') :=
            (List.perm_middle (a := (y', d', A')) (l₁ := shiftCtx d Γ)
              (l₂ := (z', d', B') :: Δt')).symm
          have hP_sub : (ctxPermIso M hp_dt_sub).hom =
              ((M.act d').obj (interpTy M A') ◁
                (ctxPermIso M (List.perm_middle (a := (z', d', B')) (l₁ := shiftCtx d Γ)
                  (l₂ := Δt')).symm).hom) ≫
              (ctxPermIso M hp_sub_2).hom := by
            rw [← ctxPermIso_trans M hp_sub_1 hp_sub_2 hnd_yz_sub,
              ctxPermIso_cons M (y', d', A') hp_sub_1]
          have hnd_x_yz : ((x, d, A) :: (y', d', A') :: (z', d', B') :: Δt').Nodup :=
            hp_dt_ren.nodup_iff.mp (ctxValid_nodup Dt_ren.ctxValid)
          have hp_r1 : ((x, d, A) :: (y', d', A') :: (z', d', B') :: Δt').Perm
              ((y', d', A') :: (x, d, A) :: (z', d', B') :: Δt') :=
            List.Perm.swap (y', d', A') (x, d, A) ((z', d', B') :: Δt')
          have hp_r2 : ((y', d', A') :: (x, d, A) :: (z', d', B') :: Δt').Perm
              ((y', d', A') :: (z', d', B') :: (x, d, A) :: Δt') :=
            (List.Perm.swap (z', d', B') (x, d, A) Δt').cons (y', d', A')
          have hp_r3 : ((y', d', A') :: (z', d', B') :: (x, d, A) :: Δt').Perm
              ((y', d', A') :: (z', d', B') :: Δt) :=
            (hp_t.symm.cons (z', d', B')).cons (y', d', A')
          have hP_ren : (ctxPermIso M hp_dt_ren.symm).hom =
              (ctxPermIso M hp_r1).hom ≫
              ((M.act d').obj (interpTy M A') ◁
                (ctxPermIso M (List.Perm.swap (z', d', B') (x, d, A) Δt')).hom) ≫
              ((M.act d').obj (interpTy M A') ◁
                ((M.act d').obj (interpTy M B') ◁ (ctxPermIso M hp_t.symm).hom)) := by
            rw [← ctxPermIso_trans M hp_r1 (hp_r2.trans hp_r3) hnd_x_yz,
              ← ctxPermIso_trans M hp_r2 hp_r3 (hp_r1.nodup_iff.mp hnd_x_yz),
              ctxPermIso_cons M (y', d', A') hp_r2, ctxPermIso_cons M (y', d', A') hp_r3,
              ctxPermIso_cons M (z', d', B')]
          rw [MonoidalCategory.associator_naturality_right]
          congr 1
          rw [hP_sub, hP_ren, ← Category.assoc (interpCtxAppendIso M (shiftCtx d Γ) Δt').hom,
            MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, hConsZ]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          congr 1
          rw [← Category.assoc ((M.act d').obj (interpTy M A') ◁
              (interpCtxAppendIso M (shiftCtx d Γ) ((z', d', B') :: Δt')).hom),
            ← MonoidalCategory.whiskerLeft_comp]
          change (interpEntry M (y', d', A') ◁
              ((interpCtxAppendIso M (shiftCtx d Γ) ((z', d', B') :: Δt')).hom ≫
                (ψ ▷ interpCtx M ((z', d', B') :: Δt')))) ≫ _ = _
          rw [hConsY]
          simp only [Category.assoc]
        let f_s : interpCtx M (shiftCtx d' Γs) ⟶
            (M.act d').obj (interpTy M A') ⊗ (M.act d').obj (interpTy M B') :=
          (ctxShiftIso M d' Γs).hom ≫ (M.act d').map (interpDeriv M Ds') ≫
            Functor.OplaxMonoidal.δ (M.act d') (interpTy M A') (interpTy M B')
        have hstep := subst_append_right_step M ψ f_s hp_t hp_Δ hp hp_top hnd_sub hnd_xΔ
        rw [← hInterpRen]
        calc (ctxPermIso M hp_top).hom ≫
              (interpCtxAppendIso M (shiftCtx d' Γs) (shiftCtx d Γ ++ Δt')).hom ≫
              (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
              (α_ ((M.act d').obj (interpTy M A')) ((M.act d').obj (interpTy M B'))
                (interpCtx M (shiftCtx d Γ ++ Δt'))).hom ≫
              (ctxPermIso M hp_dt_sub).hom ≫
              (interpCtxAppendIso M (shiftCtx d Γ) ((y', d', A') :: (z', d', B') :: Δt')).hom ≫
              (ψ ▷ interpCtx M ((y', d', A') :: (z', d', B') :: Δt')) ≫
              (ctxPermIso M hp_dt_ren.symm).hom ≫ interpDeriv M Dt_ren
            = ((ctxPermIso M hp_top).hom ≫
                (interpCtxAppendIso M (shiftCtx d' Γs) (shiftCtx d Γ ++ Δt')).hom ≫
                (f_s ▷ interpCtx M (shiftCtx d Γ ++ Δt')) ≫
                (((M.act d').obj (interpTy M A') ⊗ (M.act d').obj (interpTy M B')) ◁
                  ((interpCtxAppendIso M (shiftCtx d Γ) Δt').hom ≫ (ψ ▷ interpCtx M Δt') ≫
                    (ctxPermIso M hp_t.symm).hom))) ≫
              (α_ ((M.act d').obj (interpTy M A')) ((M.act d').obj (interpTy M B'))
                (interpCtx M Δt)).hom ≫ interpDeriv M Dt_ren := by
              simp only [Category.assoc]
              congr 1; congr 1; congr 1
              simpa only [Category.assoc] using congrArg (· ≫ interpDeriv M Dt_ren) hYZ.symm
          _ = (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
              (ψ ▷ interpCtx M Δ) ≫
              (ctxPermIso M hp.symm).hom ≫
              (interpCtxAppendIso M (shiftCtx d' Γs) Δt).hom ≫
              (f_s ▷ interpCtx M Δt) ≫
              (α_ ((M.act d').obj (interpTy M A')) ((M.act d').obj (interpTy M B'))
                (interpCtx M Δt)).hom ≫ interpDeriv M Dt_ren := by
              rw [hstep]; simp only [Category.assoc]
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp only [Deriv.size_box] at hsz; omega
      have hmem : (x, d, A) ∈ shiftCtx d' Γ' := hp.symm.mem_iff.mp List.mem_cons_self
      rcases List.mem_map.mp hmem with ⟨⟨x', e, A₀⟩, hmem', heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hx_eq, hd_eq, hA_eq⟩
      subst hx_eq; subst hA_eq; subst hd_eq
      let Δ' : Ctx chip := Γ'.erase (x', e, A₀)
      have hp_t : Γ'.Perm ((x', e, A₀) :: Δ') := List.perm_cons_erase hmem'
      have hp_Δ : Δ.Perm (shiftCtx d' Δ') :=
        (List.perm_cons (x', d' + e, A₀)).mp (hp.symm.trans (shiftCtx_perm d' hp_t))
      have hEqShift : shiftCtx d' (shiftCtx e Γ ++ Δ') =
          shiftCtx (d' + e) Γ ++ shiftCtx d' Δ' := by
        rw [shiftCtx_append, shiftCtx_add]
      have hp_top : (shiftCtx (d' + e) Γ ++ Δ).Perm (shiftCtx d' (shiftCtx e Γ ++ Δ')) := by
        rw [hEqShift]; exact hp_Δ.append_left (shiftCtx (d' + e) Γ)
      have hv_sub_t : CtxValid (shiftCtx e Γ ++ Δ') :=
        (ctxValid_shiftCtx_iff d' _).mp (ctxValid_of_perm hp_top hv)
      have hsub_t : HasType chip (shiftCtx e Γ ++ Δ') (Term.subst t' x' s) A' :=
        hs.subst (HasType.perm hp_t ⟨Dt'⟩) hv_sub_t
      have hbox' : HasType chip (shiftCtx d' (shiftCtx e Γ ++ Δ'))
          (.box d' (Term.subst t' x' s)) (.box d' A') :=
        HasType.box d' hsub_t
      have hterm : Term.subst (.box d' t') x' s = .box d' (Term.subst t' x' s) := rfl
      have hcast : HasType chip (shiftCtx (d' + e) Γ ++ Δ) (.box d' (Term.subst t' x' s))
          (.box d' A') := hterm ▸ hsub
      rw [interp_cast M rfl hterm.symm hcast hsub, eqToHom_refl, Category.id_comp,
        interp_perm M hp_top hcast hbox', interp_box M d' hsub_t hbox', interpDeriv_box,
        ih Dt'.size hsz' hs Dt' le_rfl hp_t hv_sub_t hsub_t]
      have hP_top : (ctxPermIso M hp_top).hom =
          (interpCtxAppendIso M (shiftCtx (d' + e) Γ) Δ).hom ≫
          (interpCtx M (shiftCtx (d' + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
          (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Δ')).inv ≫
          eqToHom (congrArg (interpCtx M) hEqShift.symm) := by
        rw [ctxPermIso_congr M rfl hEqShift (hp := hp_top)]
        have hApp : (ctxPermIso M (hp_Δ.append_left (shiftCtx (d' + e) Γ))).hom =
            (interpCtxAppendIso M (shiftCtx (d' + e) Γ) Δ).hom ≫
            (interpCtx M (shiftCtx (d' + e) Γ) ◁ (ctxPermIso M hp_Δ).hom) ≫
            (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Δ')).inv := by
          apply (cancel_mono (interpCtxAppendIso M (shiftCtx (d' + e) Γ) (shiftCtx d' Δ')).hom).mp
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            ctxPermIso_append_right M (shiftCtx (d' + e) Γ) hp_Δ]
        rw [hApp]; simp only [Category.assoc, eqToHom_refl, Category.id_comp]
      have hShift := subst_shift_prefix_hom M d' e x' A₀ Γ Δ' (interp M hs)
      have hnd_xΔ' : ((x', e, A₀) :: Δ').Nodup := hp_t.nodup_iff.mp (ctxValid_nodup Dt'.ctxValid)
      have hshPerm := ctxPermIso_shift M d' hp_t.symm hnd_xΔ'
      have hP_symm : (ctxPermIso M hp.symm).hom =
          ((M.act (d' + e)).obj (interpTy M A₀) ◁ (ctxPermIso M hp_Δ).hom) ≫
          eqToHom (congrArg (interpCtx M) (shiftCtx_cons d' x' e A₀ Δ').symm) ≫
          (ctxPermIso M (shiftCtx_perm d' hp_t.symm)).hom := by
        have hp1 : ((x', d' + e, A₀) :: Δ).Perm ((x', d' + e, A₀) :: shiftCtx d' Δ') :=
          hp_Δ.cons (x', d' + e, A₀)
        have hp2 : ((x', d' + e, A₀) :: shiftCtx d' Δ').Perm (shiftCtx d' Γ') :=
          shiftCtx_perm d' hp_t.symm
        rw [← ctxPermIso_trans M hp1 hp2 hnd_xΔ, ctxPermIso_cons M (x', d' + e, A₀) hp1,
          ctxPermIso_congr M (shiftCtx_cons d' x' e A₀ Δ').symm rfl (hp := hp2)]
        simp only [eqToHom_refl, Category.comp_id]
      have hGrp : (interpCtxAppendIso M (shiftCtx e Γ) Δ').hom ≫
          (((ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs)) ▷ interpCtx M Δ') ≫
          (ctxPermIso M hp_t.symm).hom ≫ interpDeriv M Dt' =
          ((interpCtxAppendIso M (shiftCtx e Γ) Δ').hom ≫
            (((ctxShiftIso M e Γ).hom ≫ (M.act e).map (interp M hs)) ▷ interpCtx M Δ')) ≫
          (ctxPermIso M hp_t.symm).hom ≫ interpDeriv M Dt' := by
        simp only [Category.assoc]
      rw [hP_top, hGrp, (M.act d').map_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (ctxShiftIso M d' _).hom, ← Category.assoc (eqToHom _), hShift]
      simp only [Category.assoc, (M.act d').map_comp, Iso.inv_hom_id_assoc]
      congr 1
      rw [← Category.assoc (interpCtx M _ ◁ _), ← id_tensorHom, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
        ← Category.comp_id ((ctxShiftIso M (d' + e) Γ).hom ≫ (M.act (d' + e)).map (interp M hs)),
        ← Category.id_comp (ctxPermIso M hp_Δ).hom,
        ← tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom]
      simp only [Category.assoc, Category.comp_id]
      congr 1
      rw [hP_symm, Category.assoc, Category.assoc]
      congr 1; congr 1
      rw [← Category.assoc (ctxShiftIso M d' _).hom, ← hshPerm, Category.assoc]
    | @letBox Γs Δt s' t' A' _ d' e' y hy hyΔ Ds' Dt' hv_lb =>
      have hsz_s : Ds'.size < n := by simp only [Deriv.size_letBox] at hsz; omega
      have hsz_t : Dt'.size < n := by simp only [Deriv.size_letBox] at hsz; omega
      exact interp_subst_letBox_case M n ih hy hyΔ hs Ds' Dt' hv_lb hsz_s hsz_t hp hv hsub

/-- Proposition 9 (`main.tex:442-445`): if `Γ ⊢ s : A` and `x :^d A, Δ ⊢ t : B`, then
`[[t[x := s]]] : [[d + Γ, Δ]] ⟶ [[B]]` equals the shifted composition
`(d ⊙ [[Γ]]) ⊗ [[Δ]] ──(d ⊙ [[s]]) ▷ [[Δ]]──▶ (d ⊙ [[A]]) ⊗ [[Δ]] ──[[t]]──▶ [[B]]`. -/
theorem interp_subst (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip ((x, d, A) :: Δ) t B)
    (hv : CtxValid (shiftCtx d Γ ++ Δ))
    (hsub : HasType chip (shiftCtx d Γ ++ Δ) (Term.subst t x s) B) :
    interp M hsub =
      (interpCtxAppendIso M (shiftCtx d Γ) Δ).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M Δ) ≫
      interp M ht := by
  rcases ht with ⟨Dt⟩
  rw [interp_subst_perm_aux M Dt.size hs Dt le_rfl (List.Perm.refl _) hv hsub,
    ctxPermIso_refl M ((x, d, A) :: Δ), Category.id_comp, interp_eq_of_deriv M Dt ⟨Dt⟩]

/-- Generalized Proposition 9 for substitution into the middle of a context `Δ₁, x :^d A, Δ₂`. -/
theorem interp_subst_mid (M : ChipModel.{u, w₁, w₂} chip)
    {Γ Δ₁ Δ₂ : Ctx chip} {x : Var} {d : ℤ} {A B : Ty chip} {s t : Term chip}
    (hs : HasType chip Γ s A) (ht : HasType chip (Δ₁ ++ (x, d, A) :: Δ₂) t B)
    (hv : CtxValid (Δ₁ ++ shiftCtx d Γ ++ Δ₂))
    (hsub : HasType chip (Δ₁ ++ shiftCtx d Γ ++ Δ₂) (Term.subst t x s) B) :
    interp M hsub =
      (ctxPermIso M (show (Δ₁ ++ shiftCtx d Γ ++ Δ₂).Perm (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) by
        simpa [List.append_assoc] using
          (List.perm_append_comm (l₁ := Δ₁) (l₂ := shiftCtx d Γ)).append_right Δ₂)).hom ≫
      (interpCtxAppendIso M (shiftCtx d Γ) (Δ₁ ++ Δ₂)).hom ≫
      (((ctxShiftIso M d Γ).hom ≫ (M.act d).map (interp M hs)) ▷ interpCtx M (Δ₁ ++ Δ₂)) ≫
      (ctxPermIso M (List.perm_middle (a := (x, d, A)) (l₁ := Δ₁) (l₂ := Δ₂)).symm).hom ≫
      interp M ht := by
  have hp1 : (Δ₁ ++ shiftCtx d Γ ++ Δ₂).Perm (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) := by
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := Δ₁) (l₂ := shiftCtx d Γ)).append_right Δ₂
  have hp2 : (Δ₁ ++ (x, d, A) :: Δ₂).Perm ((x, d, A) :: (Δ₁ ++ Δ₂)) :=
    List.perm_middle (a := (x, d, A)) (l₁ := Δ₁) (l₂ := Δ₂)
  have hsub' : HasType chip (shiftCtx d Γ ++ (Δ₁ ++ Δ₂)) (Term.subst t x s) B :=
    HasType.perm hp1 hsub
  have ht' : HasType chip ((x, d, A) :: (Δ₁ ++ Δ₂)) t B := HasType.perm hp2 ht
  rw [interp_perm M hp1 hsub hsub',
    interp_subst M hs ht' (ctxValid_of_perm hp1 hv) hsub',
    interp_perm M hp2.symm ht' ht]

end Papers.arxiv_2510_03130
