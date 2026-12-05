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

public import Papers.arxiv_2510_03130.CommutingSubst
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Generalized Commuting Substitution for PSTT: Box Rule (Proposition 5, Rule 3)

This module proves Proposition 5, rule 3 (`main.tex:318-323`, with the corrected substituted
variable `y` instead of `z`): substituting `let box d x = s in t` into a well-typed term
commutes past the term context.

## Main results

- `DefEq.subst_letBox` and `DefEq.subst_letBox_mid`: Proposition 5, rule 3.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

namespace DefEq

private lemma hasType_subst_box_body {Δ Θ₁ Θ₂ : Ctx chip} {t u : Term chip}
    {A B C : Ty chip} {x y : Var} {e f : ℤ}
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hu : HasType chip (Θ₁ ++ (y, f, B) :: Θ₂) u C)
    (hxΘ : x ∉ ctxVars (Θ₁ ++ Θ₂))
    (hv_base : CtxValid (Θ₁ ++ shiftCtx f Δ ++ Θ₂)) :
    HasType chip ((x, f + e, A) :: (Θ₁ ++ shiftCtx f Δ ++ Θ₂)) (Term.subst u y t) C := by
  have hxΔ : x ∉ ctxVars Δ := (ctxValid_cons_iff.mp ht.ctxValid).1
  have hx_not : x ∉ ctxVars (Θ₁ ++ shiftCtx f Δ ++ Θ₂) := by
    simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
    exact ⟨⟨hxΘ.1, hxΔ⟩, hxΘ.2⟩
  have hperm : (Θ₁ ++ shiftCtx f ((x, e, A) :: Δ) ++ Θ₂).Perm
      ((x, f + e, A) :: (Θ₁ ++ shiftCtx f Δ ++ Θ₂)) := by
    simp only [shiftCtx_cons]
    simp [List.append_assoc]
  have hv_cons : CtxValid ((x, f + e, A) :: (Θ₁ ++ shiftCtx f Δ ++ Θ₂)) :=
    ctxValid_cons_iff.mpr ⟨hx_not, hv_base⟩
  exact (HasType.subst_mid ht hu (ctxValid_of_perm hperm.symm hv_cons)).perm hperm

private lemma subst_letBox_mid_aux :
    ∀ (n : ℕ) {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
      {x y : Var} (d e f : ℤ),
      HasType chip Γ s (.box d A) →
      HasType chip ((x, e, A) :: Δ) t B →
      ∀ (Du : Deriv chip (Θ₁ ++ (y, f, B) :: Θ₂) u C),
      Du.size ≤ n →
      x ∉ ctxVars (Θ₁ ++ Θ₂) →
      CtxValid (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Θ₂)) →
      DefEq chip (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Θ₂))
        (Term.subst u y (Term.mkLetBox d x s t))
        (Term.mkLetBox d x s (Term.subst u y t)) C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ Θ₁ Θ₂ s t u A B C x y d e f hs ht Du hsz hxΘ hv
    have hlc_lb : Term.LC (Term.mkLetBox d x s t) := ⟨hs.lc, Term.lcAt_closeRec ht.lc⟩
    have hfv_lb_sub : Term.fvSet (Term.mkLetBox d x s t) ⊆ ctxVarSet Γ ∪ ctxVarSet Δ := by
      intro v hv_m
      simp only [Term.mkLetBox_eq, Term.fvSet_letBox, Finset.mem_union] at hv_m ⊢
      rcases hv_m with hvs | hvt
      · rw [hs.fvSet_eq_ctxVarSet] at hvs; exact Or.inl hvs
      · have hv_ne_x : v ≠ x := fun h ↦ Term.notMem_fvSet_closeRec 0 x t (h ▸ hvt)
        have hmem : v ∈ Term.fvSet t := Term.fvSet_closeRec_subset 0 x t hvt
        rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
        simp only [ctxVars_cons, List.mem_cons, hv_ne_x, false_or] at hmem
        exact Or.inr (mem_ctxVarSet_iff.mpr hmem)
    generalize hctx : Θ₁ ++ (y, f, B) :: Θ₂ = Ξ at Du
    cases Du with
    | @exchange Γ₁ Γ₂ w₁ w₂ dw₁ dw₂ Aw₁ Aw₂ _ _ D' =>
      have hsz' : D'.size < n := by simp at hsz; omega
      have hperm_Ξ : (Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂).Perm
          (Θ₁ ++ (y, f, B) :: Θ₂) := by
        rw [hctx]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      have hmem : (y, f, B) ∈ Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂ :=
        hperm_Ξ.symm.mem_iff.mp (by simp)
      rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
      have hperm_rest : (L₁ ++ L₂).Perm (Θ₁ ++ Θ₂) := by
        have h1 : ((y, f, B) :: (L₁ ++ L₂)).Perm ((y, f, B) :: (Θ₁ ++ Θ₂)) :=
          List.perm_middle.symm.trans (hL ▸ hperm_Ξ.trans List.perm_middle)
        exact h1.cons_inv
      have hxL : x ∉ ctxVars (L₁ ++ L₂) := fun h ↦ hxΘ ((hperm_rest.map Prod.fst).mem_iff.mp h)
      have hperm_sub : (L₁ ++ shiftCtx f Δ ++ L₂).Perm (Θ₁ ++ shiftCtx f Δ ++ Θ₂) := by
        have ha : (L₁ ++ shiftCtx f Δ ++ L₂).Perm (shiftCtx f Δ ++ (L₁ ++ L₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := L₁) (l₂ := shiftCtx f Δ)).append_right L₂
        have hb : (Θ₁ ++ shiftCtx f Δ ++ Θ₂).Perm (shiftCtx f Δ ++ (Θ₁ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Θ₁) (l₂ := shiftCtx f Δ)).append_right Θ₂
        exact ha.trans ((hperm_rest.append_left _).trans hb.symm)
      have hperm_all := hperm_sub.append_left (shiftCtx (e - d + f) Γ)
      have hv' := ctxValid_of_perm hperm_all.symm hv
      let D'' := D'.castCtx hL
      have hsz'' : D''.size < n := by simpa only [D'', Deriv.size_castCtx] using hsz'
      exact (ih D''.size hsz'' d e f hs ht D'' le_rfl hxL hv').perm hperm_all
    | var v A' =>
      cases Θ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hctx
        rcases hctx with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        simp only [add_zero, shiftCtx_zero, List.nil_append, List.append_nil, Term.subst_fvar,
          ↓reduceIte] at hv ⊢
        exact DefEq.refl (HasType.mkLetBox d e hs ht hv)
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at hctx
        have hlen := congrArg List.length hctx.2; simp at hlen
    | unit => cases Θ₁ <;> simp at hctx
    | @letUnit Γs Δt s' t' _ d' Ds' Dt' hv_let =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hy_not_t : y ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_let).2.2 y (by simp [hΓs])
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hsh_sub : shiftCtx d' (shiftCtx (e - d + (f - d')) Γ ++
            (L₁ ++ shiftCtx (f - d') Δ ++ L₂)) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (e - d + (f - d')) = e - d + f := by omega
          have h2 : d' + (f - d') = f := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d e (f - d') hs ht Ds' le_rfl hx_split.1 hv_sub
        have hcong := DefEq.letUnit_cong d' ih_s (DefEq.refl ⟨Dt'⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_box_body ht ⟨Ds'⟩ hx_split.1 (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d' + (f - d' + e) - d) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (f - d') Δ ++ L₂) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (f - d' + e) - d = e - d + f := by omega
          have h2 : d' + (f - d') = f := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_box_letUnit_l d (f - d' + e) d' x hs h_s'_sub ⟨Dt'⟩
          hx_split.2 (hsh' ▸ hv)).symm
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_let).2.2 y (by simpa using hy) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hperm_goal : (shiftCtx d' Γs ++ (shiftCtx (e - d + f) Γ ++
            (Θ₁' ++ shiftCtx f Δ ++ Θ₂))).Perm
            (shiftCtx (e - d + f) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx d' Γs) (shiftCtx (e - d + f) Γ) Θ₁' (shiftCtx f Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_t := ctxValid_drop_front hv_cong
        let Dt'' := Dt'.castCtx hΔt
        have hsz_t' : Dt''.size < n := by simpa [Dt''] using hsz_t
        have ih_t := ih Dt''.size hsz_t' d e f hs ht Dt'' le_rfl hx_split.2 hv_t
        have hcong := (DefEq.letUnit_cong d' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_box_body ht ⟨Dt''⟩ hx_split.2 (ctxValid_drop_front hv_t)
        have hgr : f + e - d = e - d + f := by omega
        have hcomm := (DefEq.comm_box_letUnit_r d (f + e) d' x hs ⟨Ds'⟩ h_t'_sub hx_split.1
          (by rw [hgr]; simpa [List.append_assoc] using hv)).symm
        rw [hgr] at hcomm
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @gate g Γs ts Ds' hv_gate =>
      rcases split_concatCtx hctx.symm with ⟨i₀, L₁, L₂, hi₀, hupd⟩
      rcases split_shiftCtx hi₀ with ⟨M₁, M₂, hΓi₀, hM₁, hM₂⟩
      have hsz_i₀ : (Ds' i₀).size < n := by
        simp at hsz
        have hle : (Ds' i₀).size ≤ ∑ i, (Ds' i).size :=
          Finset.single_le_sum (f := fun i ↦ (Ds' i).size) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i₀)
        omega
      let dg : ℤ := -(chip.duration g : ℤ)
      have hx_slot_other : ∀ i, i ≠ i₀ → x ∉ ctxVars (Γs i) := by
        intro i hi hv_i
        have h1 : x ∈ ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j)) :=
          mem_ctxVars_concat_of_slot (Γs := fun j ↦ shiftCtx dg (Γs j)) (by simpa using hv_i)
        rw [hctx.symm, ctxVars_append, ctxVars_cons] at h1
        simp only [List.mem_append, List.mem_cons] at h1
        rcases h1 with hL | rfl | hR
        · exact hxΘ (by rw [ctxVars_append]; exact List.mem_append_left _ hL)
        · exact gate_other_disj hv_gate hi₀ hi hv_i
        · exact hxΘ (by rw [ctxVars_append]; exact List.mem_append_right _ hR)
      have hx_M : x ∉ ctxVars (M₁ ++ M₂) := by
        intro hv_m
        have hv_L : x ∈ ctxVars (L₁ ++ L₂) := by
          rw [← hM₁, ← hM₂]; simpa [ctxVars_append] using hv_m
        have h1 : x ∈ ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j)) := by
          apply mem_ctxVars_concat_of_slot (Γs := fun j ↦ shiftCtx dg (Γs j)) (i := i₀)
          rw [hi₀]
          simp only [ctxVars_append, ctxVars_cons, List.mem_append, List.mem_cons] at hv_L ⊢
          rcases hv_L with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        rw [hctx.symm, ctxVars_append, ctxVars_cons] at h1
        simp only [List.mem_append, List.mem_cons] at h1
        rcases h1 with hL | rfl | hR
        · exact hxΘ (by rw [ctxVars_append]; exact List.mem_append_left _ hL)
        · have hv_nd : CtxValid (L₁ ++ (x, f, B) :: L₂) := by
            rw [← hi₀]
            exact ctxValid_of_concat_slot (fun j ↦ shiftCtx dg (Γs j)) hv_gate i₀
          exact (ctxValid_cons_iff.mp (ctxValid_of_perm List.perm_middle hv_nd)).1 hv_L
        · exact hxΘ (by rw [ctxVars_append]; exact List.mem_append_right _ hR)
      let Δs_sub : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (M₁ ++ shiftCtx (f - dg) Δ ++ M₂)
      let Δs_full : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (shiftCtx (e - d + (f - dg)) Γ ++ (M₁ ++ shiftCtx (f - dg) Δ ++ M₂))
      have hconcat_sub : (concatCtx fun i ↦ shiftCtx dg (Δs_sub i)) =
          Θ₁ ++ shiftCtx f Δ ++ Θ₂ := by
        have hfun : (fun i ↦ shiftCtx dg (Δs_sub i)) =
            Function.update (fun i ↦ shiftCtx dg (Γs i)) i₀ (L₁ ++ shiftCtx f Δ ++ L₂) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Δs_sub, Function.update_self, shiftCtx_append, shiftCtx_add]
            rw [hM₁, hM₂]; congr 2; congr 1; omega
          · simp [Δs_sub, Function.update_of_ne hi]
        rw [hfun]; exact hupd (shiftCtx f Δ)
      have hconcat_full_perm : (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Θ₂)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs_full i)) := by
        rw [← hconcat_sub]
        have hfun : (fun i ↦ shiftCtx dg (Δs_full i)) =
            Function.update (fun i ↦ shiftCtx dg (Δs_sub i)) i₀
              (shiftCtx (e - d + f) Γ ++ shiftCtx dg (Δs_sub i₀)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Δs_full, Δs_sub, Function.update_self, shiftCtx_append, shiftCtx_add]
            congr 2; omega
          · simp [Δs_full, Δs_sub, Function.update_of_ne hi]
        rw [hfun]
        exact concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs_sub i)) i₀ (shiftCtx (e - d + f) Γ)
      have hv_full := ctxValid_of_perm hconcat_full_perm hv
      have hv_i₀ :
          CtxValid (shiftCtx (e - d + (f - dg)) Γ ++ (M₁ ++ shiftCtx (f - dg) Δ ++ M₂)) := by
        have h1 := ctxValid_of_concat_slot (fun i ↦ shiftCtx dg (Δs_full i)) hv_full i₀
        rw [ctxValid_shiftCtx_iff] at h1; simpa [Δs_full] using h1
      let Ds_i₀ := (Ds' i₀).castCtx hΓi₀
      have hsz_i₀' : Ds_i₀.size < n := by simpa only [Ds_i₀, Deriv.size_castCtx] using hsz_i₀
      have ih_i₀ := ih Ds_i₀.size hsz_i₀' d e (f - dg) hs ht Ds_i₀ le_rfl hx_M hv_i₀
      have hy_not_other : ∀ i, i ≠ i₀ → y ∉ Term.fvSet (ts i) := fun i hi ↦ by
        rw [(Ds' i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
        exact gate_other_disj hv_gate hi₀ hi
      have hts_eq : ∀ r, (fun i ↦ Term.subst (ts i) y r) =
          Function.update ts i₀ (Term.subst (ts i₀) y r) := by
        intro r; funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi, Term.subst_eq_of_notMem (hy_not_other i hi)]
      have hcong := (DefEq.gate_cong g Δs_full
        (Function.update ts i₀ (Term.subst (ts i₀) y (Term.mkLetBox d x s t)))
        (Function.update ts i₀ (Term.mkLetBox d x s (Term.subst (ts i₀) y t)))
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simpa [Δs_full] using ih_i₀
          · simp only [Δs_full, Function.update_of_ne hi]; exact DefEq.refl ⟨Ds' i⟩)
        hv_full).perm hconcat_full_perm.symm
      let ts_sub := Function.update ts i₀ (Term.subst (ts i₀) y t)
      have hts_i₀ : HasType chip ((x, f - dg + e, A) :: Δs_sub i₀)
          (ts_sub i₀) (.qubit (chip.qubits g i₀)) := by
        simp only [Δs_sub, ts_sub, Function.update_self]
        exact hasType_subst_box_body ht ⟨Ds_i₀⟩ hx_M (ctxValid_drop_front hv_i₀)
      have hgr : -(chip.duration g : ℤ) + (f - dg + e) - d = e - d + f := by simp only [dg]; omega
      have hcomm := (DefEq.comm_box_gate g i₀ Γ Δs_sub s ts_sub d (f - dg + e) x hs hts_i₀
        (fun i hi ↦ by simp only [Δs_sub, ts_sub, Function.update_of_ne hi]; exact ⟨Ds' i⟩)
        (fun i hi ↦ by simp only [Δs_sub, Function.update_of_ne hi]; exact hx_slot_other i hi)
        (by rw [hgr, hconcat_sub]; exact hv)).symm
      rw [hgr, hconcat_sub] at hcomm
      have hupd_eq : Function.update ts_sub i₀ (Term.mkLetBox d x s (ts_sub i₀)) =
          Function.update ts i₀ (Term.mkLetBox d x s (Term.subst (ts i₀) y t)) := by
        simp [ts_sub]
      rw [hupd_eq] at hcomm
      rw [Term.subst_gate, Term.subst_gate, hts_eq (Term.mkLetBox d x s t), hts_eq t]
      exact hcong.trans hcomm
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, rfl, rfl⟩ | ⟨Θ₁', rfl, rfl⟩
      · have hy_not_t : y ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 y (by simp)
        have hx_split : x ∉ ctxVars (Θ₁ ++ Γ₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hv_s : CtxValid (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Γ₂)) :=
          ctxValid_drop_back (by simpa only [← List.append_assoc] using hv)
        have ih_s := ih Ds'.size hsz_s d e f hs ht Ds' le_rfl hx_split.1 hv_s
        have hcong : DefEq chip (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ (Γ₂ ++ Δt)))
            (.pair (Term.subst s' y (Term.mkLetBox d x s t)) t')
            (.pair (Term.mkLetBox d x s (Term.subst s' y t)) t') (.tensor As Bt) := by
          simpa [List.append_assoc] using
            DefEq.pair_cong ih_s (DefEq.refl ⟨Dt'⟩) (by simpa [List.append_assoc] using hv)
        have h_s'_sub := hasType_subst_box_body ht ⟨Ds'⟩ hx_split.1 (ctxValid_drop_front hv_s)
        have hgr : f + e - d = e - d + f := by omega
        have hcomm := (DefEq.comm_box_pair_l d (f + e) x hs h_s'_sub ⟨Dt'⟩ hx_split.2
          (by rw [hgr]; simpa [List.append_assoc] using hv)).symm
        rw [hgr] at hcomm
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_pair).2.2 y hy (by simp)
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hperm_goal : (Γs ++ (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂))).Perm
            (shiftCtx (e - d + f) Γ ++ (Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front Γs (shiftCtx (e - d + f) Γ) Θ₁' (shiftCtx f Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_t := ctxValid_drop_front hv_cong
        have ih_t := ih Dt'.size hsz_t d e f hs ht Dt' le_rfl hx_split.2 hv_t
        have hcong := (DefEq.pair_cong (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_box_body ht ⟨Dt'⟩ hx_split.2 (ctxValid_drop_front hv_t)
        have hgr : f + e - d = e - d + f := by omega
        have hcomm := (DefEq.comm_box_pair_r d (f + e) x hs ⟨Ds'⟩ h_t'_sub hx_split.1
          (by rw [hgr]; simpa [List.append_assoc] using hv)).symm
        rw [hgr] at hcomm
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @letPair Γs Δt s' t' A' B' C' d' x' y' hx'y' hx' hy' hx'Δ hy'Δ Ds' Dt' hv_lp =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hy_not_t : y ∉ Term.fvSet t' := by
          intro hyt
          have hmem : y ∈ Term.fvSet (Term.open2 t' (.fvar x') (.fvar y')) := by
            rw [← Term.mem_fvMultiset_iff] at hyt ⊢
            rw [Term.open2_eq]
            rw [Term.fvMultiset_openRec_fvar, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hyt)))
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          have hy_not_Δt := (ctxValid_append_iff.mp hv_lp).2.2 y (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | rfl | hyΔt
          · exact hx' hyt
          · exact hy' hyt
          · exact hy_not_Δt hyΔt
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        rcases rename_letPair_body hx'y' hx' hy' hx'Δ hy'Δ Dt' {x} with
          ⟨x'', y'', hx''y'', hx''_av, hy''_av, hx''_t, hy''_t, _, _, Dt_ren, _⟩
        have hsh_sub : shiftCtx d' (shiftCtx (e - d + (f - d')) Γ ++
            (L₁ ++ shiftCtx (f - d') Δ ++ L₂)) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (e - d + (f - d')) = e - d + f := by omega
          have h2 : d' + (f - d') = f := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d e (f - d') hs ht Ds' le_rfl hx_split.1 hv_sub
        have hcong := DefEq.mkLetPair_cong d' hx''y'' ih_s (DefEq.refl ⟨Dt_ren⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_box_body ht ⟨Ds'⟩ hx_split.1 (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d' + (f - d' + e) - d) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (f - d') Δ ++ L₂) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (f - d' + e) - d = e - d + f := by omega
          have h2 : d' + (f - d') = f := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_box_letPair_l d (f - d' + e) d' x x'' y'' hx''y''
          hs h_s'_sub ⟨Dt_ren⟩ hx_split.2
          (fun h ↦ hx''_av (by simp [h])) (fun h ↦ hy''_av (by simp [h]))
          (hsh' ▸ hv)).symm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        rw [← Term.mkLetPair_open2 hx''y'' hx''_t hy''_t,
          ← Term.mkLetPair_open2 hx''y'' hx''_t hy''_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_lp).2.2 y (by simpa using hy) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {x, y} ∪
            ctxVarSet (shiftCtx (e - d + f) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂))
        rcases rename_letPair_body hx'y' hx' hy' hx'Δ hy'Δ Dt' avoid with
          ⟨x'', y'', hx''y'', hx''_av, hy''_av, hx''_t, hy''_t, _, _, Dt_ren, hsz_ren⟩
        have hx''_ne_y : x'' ≠ y := fun h ↦ hx''_av (by simp [avoid, h])
        have hy''_ne_y : y'' ≠ y := fun h ↦ hy''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        have hy''_Γ : y'' ∉ ctxVars Γ := fun h ↦ hy''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ (y, f, B) :: Θ₂)
            (Term.open2 t' (.fvar x'') (.fvar y'')) C :=
          Dt_ren.castCtx (by rw [hΔt]; rfl)
        have hsz_mid : Dt_mid.size < n := by
          simpa only [Dt_mid, Deriv.size_castCtx, hsz_ren] using hsz_t
        have hperm_goal : (shiftCtx d' Γs ++ (shiftCtx (e - d + f) Γ ++
            (Θ₁' ++ shiftCtx f Δ ++ Θ₂))).Perm
            (shiftCtx (e - d + f) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx d' Γs) (shiftCtx (e - d + f) Γ) Θ₁' (shiftCtx f Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_sub := ctxValid_drop_front hv_cong
        have hx''_sub : x'' ∉ ctxVars (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          intro h; apply hx''_av
          have hmem : x'' ∈ ctxVars (shiftCtx (e - d + f) Γ ++
              (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hy''_sub : y'' ∉ ctxVars (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          intro h; apply hy''_av
          have hmem : y'' ∈ ctxVars (shiftCtx (e - d + f) Γ ++
              (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hperm_body : (shiftCtx (e - d + f) Γ ++ (((x'', d', A') :: (y'', d', B') :: Θ₁') ++
            shiftCtx f Δ ++ Θ₂)).Perm
            ((x'', d', A') :: (y'', d', B') ::
              (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂))) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := shiftCtx (e - d + f) Γ)
              (l₂ := [(x'', d', A'), (y'', d', B')])).append_right (Θ₁' ++ shiftCtx f Δ ++ Θ₂)
        have hv_body_cons : CtxValid ((x'', d', A') :: (y'', d', B') ::
            (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂))) := by
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hx''y''] using hx''_sub, hy''_sub, hv_sub⟩
        have hv_body := ctxValid_of_perm hperm_body.symm hv_body_cons
        have hx_mid : x ∉ ctxVars (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), fun h ↦ hy''_av (by simp [avoid, h]),
            hx_split.2⟩
        have ih_t := (ih Dt_mid.size hsz_mid d e f hs ht Dt_mid le_rfl hx_mid hv_body).perm
          hperm_body
        have hcong := (DefEq.mkLetPair_cong d' hx''y'' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm
          hperm_goal
        have h_t'_sub := hasType_subst_box_body ht ⟨Dt_mid⟩ hx_mid (by
          simp only [List.cons_append]
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hx''y''] using (notMem_ctxVars_of_sub hx''_sub).2,
            (notMem_ctxVars_of_sub hy''_sub).2, ctxValid_drop_front hv_sub⟩)
        have hgr : f + e - d = e - d + f := by omega
        have hcomm := (DefEq.comm_box_letPair_r d (f + e) d' x x'' y'' hx''y'' hs ⟨Ds'⟩
          (by simpa [List.cons_append] using h_t'_sub) hx_split.1 hx''_Γ hy''_Γ
          (by rw [hgr]; simpa [List.append_assoc] using hv)).symm
        rw [hgr] at hcomm
        have hopen1 := Term.subst_open2_var (t := t') hx''_ne_y.symm hy''_ne_y.symm hlc_lb
        have hopen2 := Term.subst_open2_var (t := t') hx''_ne_y.symm hy''_ne_y.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' y (Term.mkLetBox d x s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) fun h ↦ hx''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lb_sub h)))
        have hy''_sub1 : y'' ∉ Term.fvSet (Term.subst t' y (Term.mkLetBox d x s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t) fun h ↦ hy''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lb_sub h)))
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            exact ⟨fun h ↦ hx''_av (by simp [avoid, h]),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩)
        have hy''_sub2 : y'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            exact ⟨fun h ↦ hy''_av (by simp [avoid, h]),
              fun h ↦ hy''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩)
        rw [hopen1, hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub1 hy''_sub1] at hcong
        rw [hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub2 hy''_sub2] at hcomm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp at hsz; omega
      rcases split_shiftCtx hctx.symm with ⟨L₁, L₂, rfl, rfl, rfl⟩
      have hxL : x ∉ ctxVars (L₁ ++ L₂) := by simpa [ctxVars_append] using hxΘ
      have hsh : shiftCtx d' (shiftCtx (e - d + (f - d')) Γ ++
          (L₁ ++ shiftCtx (f - d') Δ ++ L₂)) =
          shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (e - d + (f - d')) = e - d + f := by omega
        have h2 : d' + (f - d') = f := by omega
        rw [h1, h2]
      have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (hsh ▸ hv)
      have ih_t := ih Dt'.size hsz' d e (f - d') hs ht Dt' le_rfl hxL hv_sub
      have hcong := DefEq.box_cong d' ih_t
      have h_t'_sub := hasType_subst_box_body ht ⟨Dt'⟩ hxL (ctxValid_drop_front hv_sub)
      have hsh' : shiftCtx (d' + (f - d' + e) - d) Γ ++
          shiftCtx d' (L₁ ++ shiftCtx (f - d') Δ ++ L₂) =
          shiftCtx (e - d + f) Γ ++ (shiftCtx d' L₁ ++ shiftCtx f Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (f - d' + e) - d = e - d + f := by omega
        have h2 : d' + (f - d') = f := by omega
        rw [h1, h2]
      have hcomm := (DefEq.comm_box_box d d' (f - d' + e) x hs h_t'_sub (hsh' ▸ hv)).symm
      exact (hsh ▸ hcong).trans (hsh' ▸ hcomm)
    | @letBox Γs Δt s' t' A' B' d' e' x' hx' hx'Δ Ds' Dt' hv_lb =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hy_not_t : y ∉ Term.fvSet t' := by
          intro hyt
          have hmem : y ∈ Term.fvSet (Term.open1 t' (.fvar x')) := by
            rw [← Term.mem_fvMultiset_iff] at hyt ⊢
            rw [Term.open1_eq, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl hyt)
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          have hy_not_Δt := (ctxValid_append_iff.mp hv_lb).2.2 y (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hyΔt
          · exact hx' hyt
          · exact hy_not_Δt hyΔt
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        rcases rename_letBox_body hx' hx'Δ Dt' {x} with
          ⟨x'', hx''_av, hx''_t, _, Dt_ren, _⟩
        have hsh_sub : shiftCtx (e' - d') (shiftCtx (e - d + (f - (e' - d'))) Γ ++
            (L₁ ++ shiftCtx (f - (e' - d')) Δ ++ L₂)) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx f Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : e' - d' + (e - d + (f - (e' - d'))) = e - d + f := by omega
          have h2 : e' - d' + (f - (e' - d')) = f := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff (e' - d') _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d e (f - (e' - d')) hs ht Ds' le_rfl hx_split.1 hv_sub
        have hcong := DefEq.mkLetBox_cong d' e' ih_s (DefEq.refl ⟨Dt_ren⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_box_body ht ⟨Ds'⟩ hx_split.1 (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (e' - d' + (f - (e' - d') + e) - d) Γ ++
            shiftCtx (e' - d') (L₁ ++ shiftCtx (f - (e' - d')) Δ ++ L₂) ++ Δt =
            shiftCtx (e - d + f) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx f Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : e' - d' + (f - (e' - d') + e) - d = e - d + f := by omega
          have h2 : e' - d' + (f - (e' - d')) = f := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_box_letBox_l d d' (f - (e' - d') + e) e' x x''
          hs h_s'_sub ⟨Dt_ren⟩ hx_split.2 (fun h ↦ hx''_av (by simp [h]))
          (hsh' ▸ hv)).symm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        rw [← Term.mkLetBox_open1 hx''_t, ← Term.mkLetBox_open1 hx''_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_lb).2.2 y (by simpa using hy) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {x, y} ∪
            ctxVarSet (shiftCtx (e - d + f) Γ ++
              (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂))
        rcases rename_letBox_body hx' hx'Δ Dt' avoid with
          ⟨x'', hx''_av, hx''_t, _, Dt_ren, hsz_ren⟩
        have hx''_ne_y : x'' ≠ y := fun h ↦ hx''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', e', A') :: Θ₁') ++ (y, f, B) :: Θ₂)
            (Term.open1 t' (.fvar x'')) C :=
          Dt_ren.castCtx (by rw [hΔt]; rfl)
        have hsz_mid : Dt_mid.size < n := by
          simpa only [Dt_mid, Deriv.size_castCtx, hsz_ren] using hsz_t
        have hperm_goal : (shiftCtx (e' - d') Γs ++ (shiftCtx (e - d + f) Γ ++
            (Θ₁' ++ shiftCtx f Δ ++ Θ₂))).Perm
            (shiftCtx (e - d + f) Γ ++ (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx (e' - d') Γs) (shiftCtx (e - d + f) Γ) Θ₁'
              (shiftCtx f Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_sub := ctxValid_drop_front hv_cong
        have hx''_sub : x'' ∉ ctxVars (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
          intro h; apply hx''_av
          have hmem : x'' ∈ ctxVars (shiftCtx (e - d + f) Γ ++
              (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx f Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hperm_body : (shiftCtx (e - d + f) Γ ++ (((x'', e', A') :: Θ₁') ++
            shiftCtx f Δ ++ Θ₂)).Perm
            ((x'', e', A') :: (shiftCtx (e - d + f) Γ ++ (Θ₁' ++ shiftCtx f Δ ++ Θ₂))) := by
          simp [List.append_assoc]
        have hv_body := ctxValid_of_perm hperm_body.symm (ctxValid_cons_iff.mpr ⟨hx''_sub, hv_sub⟩)
        have hx_mid : x ∉ ctxVars (((x'', e', A') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), hx_split.2⟩
        have ih_t := (ih Dt_mid.size hsz_mid d e f hs ht Dt_mid le_rfl hx_mid hv_body).perm
          hperm_body
        have hcong := (DefEq.mkLetBox_cong d' e' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_box_body ht ⟨Dt_mid⟩ hx_mid (by
          simp only [List.cons_append]
          exact ctxValid_cons_iff.mpr
            ⟨(notMem_ctxVars_of_sub hx''_sub).2, ctxValid_drop_front hv_sub⟩)
        have hgr : f + e - d = e - d + f := by omega
        have hcomm := (DefEq.comm_box_letBox_r d d' (f + e) e' x x'' hs ⟨Ds'⟩
          (by simpa [List.cons_append] using h_t'_sub) hx_split.1 hx''_Γ
          (by rw [hgr]; simpa [List.append_assoc] using hv)).symm
        rw [hgr] at hcomm
        have hopen1 := Term.subst_open1_var (t := t') hx''_ne_y.symm hlc_lb
        have hopen2 := Term.subst_open1_var (t := t') hx''_ne_y.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' y (Term.mkLetBox d x s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) fun h ↦ hx''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lb_sub h)))
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            exact ⟨fun h ↦ hx''_av (by simp [avoid, h]),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩)
        rw [hopen1, hopen2, Term.mkLetBox_open1 hx''_sub1] at hcong
        rw [hopen2, Term.mkLetBox_open1 hx''_sub2] at hcomm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)

/-- Generalized Proposition 5 (rule 3, middle-context form): commuting substitution for
`let box d x = s in t`. -/
theorem subst_letBox_mid {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    {x y : Var} (d e f : ℤ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hu : HasType chip (Θ₁ ++ (y, f, B) :: Θ₂) u C)
    (hxΘ : x ∉ ctxVars (Θ₁ ++ Θ₂))
    (hv : CtxValid (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Θ₂))) :
    DefEq chip (shiftCtx (e - d + f) Γ ++ (Θ₁ ++ shiftCtx f Δ ++ Θ₂))
      (Term.subst u y (Term.mkLetBox d x s t))
      (Term.mkLetBox d x s (Term.subst u y t)) C :=
  hu.elim fun Du ↦ subst_letBox_mid_aux Du.size d e f hs ht Du le_rfl hxΘ hv

/-- Proposition 5, rule 3 (`main.tex:318-323`, with the corrected substituted variable `y`
instead of `z`). -/
theorem subst_letBox {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C : Ty chip}
    {x y : Var} (d e f : ℤ)
    (hs : HasType chip Γ s (.box d A))
    (ht : HasType chip ((x, e, A) :: Δ) t B)
    (hu : HasType chip ((y, f, B) :: Θ) u C)
    (hxΘ : x ∉ ctxVars Θ)
    (hv : CtxValid (shiftCtx (e - d + f) Γ ++ shiftCtx f Δ ++ Θ)) :
    DefEq chip (shiftCtx (e - d + f) Γ ++ shiftCtx f Δ ++ Θ)
      (Term.subst u y (Term.mkLetBox d x s t))
      (Term.mkLetBox d x s (Term.subst u y t)) C := by
  simpa [List.append_assoc] using
    subst_letBox_mid (Θ₁ := []) d e f hs ht hu hxΘ (by simpa [List.append_assoc] using hv)

end DefEq

end Papers.arxiv_2510_03130
