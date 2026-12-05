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
# Generalized Commuting Substitution for PSTT: Pair Rule (Proposition 5, Rule 2)

This module proves Proposition 5, rule 2 (`main.tex:310-316`): substituting `let (x, y) = s in t`
into a well-typed term commutes past the term context.

## Main results

- `DefEq.subst_letPair` and `DefEq.subst_letPair_mid`: Proposition 5, rule 2.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

namespace DefEq

private lemma hasType_subst_pair_body {Δ Θ₁ Θ₂ : Ctx chip} {t u : Term chip}
    {A B C D : Ty chip} {x y z : Var} {d e : ℤ} (hxy : x ≠ y)
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hu : HasType chip (Θ₁ ++ (z, e, C) :: Θ₂) u D)
    (hxΘ : x ∉ ctxVars (Θ₁ ++ Θ₂)) (hyΘ : y ∉ ctxVars (Θ₁ ++ Θ₂))
    (hv_base : CtxValid (Θ₁ ++ shiftCtx e Δ ++ Θ₂)) :
    HasType chip ((x, d + e, A) :: (y, d + e, B) :: (Θ₁ ++ shiftCtx e Δ ++ Θ₂))
      (Term.subst u z t) D := by
  have hv_ht := ht.ctxValid
  have hxΔ : x ∉ ctxVars Δ := fun h ↦ (ctxValid_cons_iff.mp hv_ht).1 (List.mem_cons_of_mem _ h)
  have hyΔ : y ∉ ctxVars Δ := (ctxValid_cons_iff.mp (ctxValid_cons_iff.mp hv_ht).2).1
  have hx_not : x ∉ ctxVars (Θ₁ ++ shiftCtx e Δ ++ Θ₂) := by
    simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
    exact ⟨⟨hxΘ.1, hxΔ⟩, hxΘ.2⟩
  have hy_not : y ∉ ctxVars (Θ₁ ++ shiftCtx e Δ ++ Θ₂) := by
    simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
    exact ⟨⟨hyΘ.1, hyΔ⟩, hyΘ.2⟩
  have hperm : (Θ₁ ++ shiftCtx e ((x, d, A) :: (y, d, B) :: Δ) ++ Θ₂).Perm
      ((x, d + e, A) :: (y, d + e, B) :: (Θ₁ ++ shiftCtx e Δ ++ Θ₂)) := by
    have hed : e + d = d + e := add_comm e d
    simp only [shiftCtx_cons, hed]
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := Θ₁) (l₂ := [(x, d + e, A), (y, d + e, B)])).append_right
        (shiftCtx e Δ ++ Θ₂)
  have hv_cons : CtxValid ((x, d + e, A) :: (y, d + e, B) :: (Θ₁ ++ shiftCtx e Δ ++ Θ₂)) := by
    rw [ctxValid_cons_iff, ctxValid_cons_iff]
    exact ⟨by simpa [ctxVars_cons, hxy] using hx_not, hy_not, hv_base⟩
  exact (HasType.subst_mid ht hu (ctxValid_of_perm hperm.symm hv_cons)).perm hperm

private lemma subst_letPair_mid_aux :
    ∀ (n : ℕ) {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip}
      {x y z : Var} (d e : ℤ), x ≠ y →
      HasType chip Γ s (.tensor A B) →
      HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C →
      ∀ (Du : Deriv chip (Θ₁ ++ (z, e, C) :: Θ₂) u D),
      Du.size ≤ n →
      x ∉ ctxVars (Θ₁ ++ Θ₂) → y ∉ ctxVars (Θ₁ ++ Θ₂) →
      CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂)) →
      DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))
        (Term.subst u z (Term.mkLetPair x y s t))
        (Term.mkLetPair x y s (Term.subst u z t)) D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ Θ₁ Θ₂ s t u A B C D x y z d e hxy hs ht Du hsz hxΘ hyΘ hv
    have hlc_lp : Term.LC (Term.mkLetPair x y s t) :=
      ⟨hs.lc, Term.lcAt_closeRec (Term.lcAt_closeRec ht.lc)⟩
    have hfv_lp_sub : Term.fvSet (Term.mkLetPair x y s t) ⊆ ctxVarSet Γ ∪ ctxVarSet Δ := by
      intro v hv_m
      simp only [Term.mkLetPair_eq, Term.fvSet_letPair, Finset.mem_union] at hv_m ⊢
      rcases hv_m with hvs | hvt
      · rw [hs.fvSet_eq_ctxVarSet] at hvs; exact Or.inl hvs
      · have hv_ne_x : v ≠ x := fun h ↦
          Term.notMem_fvSet_closeRec 0 x t (Term.fvSet_closeRec_subset 1 y _ (h ▸ hvt))
        have hv_ne_y : v ≠ y := fun h ↦ Term.notMem_fvSet_closeRec 1 y _ (h ▸ hvt)
        have hmem : v ∈ Term.fvSet t :=
          Term.fvSet_closeRec_subset 0 x t (Term.fvSet_closeRec_subset 1 y _ hvt)
        rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
        simp only [ctxVars_cons, List.mem_cons, hv_ne_x, hv_ne_y, false_or] at hmem
        exact Or.inr (mem_ctxVarSet_iff.mpr hmem)
    generalize hctx : Θ₁ ++ (z, e, C) :: Θ₂ = Ξ at Du
    cases Du with
    | @exchange Γ₁ Γ₂ w₁ w₂ dw₁ dw₂ Aw₁ Aw₂ _ _ D' =>
      have hsz' : D'.size < n := by simp at hsz; omega
      have hperm_Ξ : (Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂).Perm
          (Θ₁ ++ (z, e, C) :: Θ₂) := by
        rw [hctx]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      have hmem : (z, e, C) ∈ Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂ :=
        hperm_Ξ.symm.mem_iff.mp (by simp)
      rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
      have hperm_rest : (L₁ ++ L₂).Perm (Θ₁ ++ Θ₂) := by
        have h1 : ((z, e, C) :: (L₁ ++ L₂)).Perm ((z, e, C) :: (Θ₁ ++ Θ₂)) :=
          List.perm_middle.symm.trans (hL ▸ hperm_Ξ.trans List.perm_middle)
        exact h1.cons_inv
      have hxL : x ∉ ctxVars (L₁ ++ L₂) := fun h ↦ hxΘ ((hperm_rest.map Prod.fst).mem_iff.mp h)
      have hyL : y ∉ ctxVars (L₁ ++ L₂) := fun h ↦ hyΘ ((hperm_rest.map Prod.fst).mem_iff.mp h)
      have hperm_sub : (L₁ ++ shiftCtx e Δ ++ L₂).Perm (Θ₁ ++ shiftCtx e Δ ++ Θ₂) := by
        have ha : (L₁ ++ shiftCtx e Δ ++ L₂).Perm (shiftCtx e Δ ++ (L₁ ++ L₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := L₁) (l₂ := shiftCtx e Δ)).append_right L₂
        have hb : (Θ₁ ++ shiftCtx e Δ ++ Θ₂).Perm (shiftCtx e Δ ++ (Θ₁ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := Θ₁) (l₂ := shiftCtx e Δ)).append_right Θ₂
        exact ha.trans ((hperm_rest.append_left _).trans hb.symm)
      have hperm_all := hperm_sub.append_left (shiftCtx (d + e) Γ)
      have hv' := ctxValid_of_perm hperm_all.symm hv
      let D'' := D'.castCtx hL
      have hsz'' : D''.size < n := by simpa only [D'', Deriv.size_castCtx] using hsz'
      exact (ih D''.size hsz'' d e hxy hs ht D'' le_rfl hxL hyL hv').perm hperm_all
    | var v A' =>
      cases Θ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hctx
        rcases hctx with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        simp only [add_zero, shiftCtx_zero, List.nil_append, List.append_nil, Term.subst_fvar,
          ↓reduceIte] at hv ⊢
        exact DefEq.refl (HasType.mkLetPair d hxy hs ht hv)
      | cons a l =>
        simp only [List.cons_append, List.cons.injEq] at hctx
        have hlen := congrArg List.length hctx.2; simp at hlen
    | unit => cases Θ₁ <;> simp at hctx
    | @letUnit Γs Δt s' t' _ d' Ds' Dt' hv_let =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hz_not_t : z ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_let).2.2 z (by simp [hΓs])
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hy_split : y ∉ ctxVars (L₁ ++ L₂) ∧ y ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨⟨hyΘ.1, hyΘ.2.1⟩, hyΘ.2.2⟩
        have hsh_sub : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂))
            ++ Δt = shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - d') hxy hs ht Ds' le_rfl hx_split.1 hy_split.1 hv_sub
        have hcong := DefEq.letUnit_cong d' ih_s (DefEq.refl ⟨Dt'⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_pair_body hxy ht ⟨Ds'⟩ hx_split.1 hy_split.1
          (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d' + (d + (e - d'))) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_pair_letUnit_l (d + (e - d')) d' x y hxy hs h_s'_sub ⟨Dt'⟩
          hx_split.2 hy_split.2 (hsh' ▸ hv)).symm
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hz_not_t,
          Term.subst_eq_of_notMem hz_not_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hz_not_s : z ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hz; exact (ctxValid_append_iff.mp hv_let).2.2 z (by simpa using hz) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hy_split : y ∉ ctxVars Γs ∧ y ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨hyΘ.1.1, hyΘ.1.2, hyΘ.2⟩
        have hperm_goal : (shiftCtx d' Γs ++ (shiftCtx (d + e) Γ ++
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx d' Γs) (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_t := ctxValid_drop_front hv_cong
        let Dt'' := Dt'.castCtx hΔt
        have hsz_t' : Dt''.size < n := by simpa [Dt''] using hsz_t
        have ih_t := ih Dt''.size hsz_t' d e hxy hs ht Dt'' le_rfl hx_split.2 hy_split.2 hv_t
        have hcong := (DefEq.letUnit_cong d' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_pair_body hxy ht ⟨Dt''⟩ hx_split.2 hy_split.2
          (ctxValid_drop_front hv_t)
        have hcomm := (DefEq.comm_pair_letUnit_r (d + e) d' x y hxy hs ⟨Ds'⟩ h_t'_sub
          hx_split.1 hy_split.1 (by simpa [List.append_assoc] using hv)).symm
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hz_not_s,
          Term.subst_eq_of_notMem hz_not_s]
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
      have hxy_slot_other : ∀ i, i ≠ i₀ → x ∉ ctxVars (Γs i) ∧ y ∉ ctxVars (Γs i) := by
        intro i hi
        have hmem_of : ∀ v, v ∈ ctxVars (Γs i) → v ∈ ctxVars (Θ₁ ++ Θ₂) := by
          intro v hv_i
          have h1 : v ∈ ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j)) :=
            mem_ctxVars_concat_of_slot (Γs := fun j ↦ shiftCtx dg (Γs j)) (by simpa using hv_i)
          rw [hctx.symm, ctxVars_append, ctxVars_cons] at h1
          simp only [List.mem_append, List.mem_cons] at h1
          rw [ctxVars_append]
          rcases h1 with hL | rfl | hR
          · exact List.mem_append_left _ hL
          · exact False.elim (gate_other_disj hv_gate hi₀ hi hv_i)
          · exact List.mem_append_right _ hR
        exact ⟨fun h ↦ hxΘ (hmem_of x h), fun h ↦ hyΘ (hmem_of y h)⟩
      have hxy_M : x ∉ ctxVars (M₁ ++ M₂) ∧ y ∉ ctxVars (M₁ ++ M₂) := by
        have hmem_of : ∀ v, v ∈ ctxVars (M₁ ++ M₂) → v ∈ ctxVars (Θ₁ ++ Θ₂) := by
          intro v hv_m
          have hv_L : v ∈ ctxVars (L₁ ++ L₂) := by
            rw [← hM₁, ← hM₂]; simpa [ctxVars_append] using hv_m
          have h1 : v ∈ ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j)) := by
            apply mem_ctxVars_concat_of_slot (Γs := fun j ↦ shiftCtx dg (Γs j)) (i := i₀)
            rw [hi₀]
            simp only [ctxVars_append, ctxVars_cons, List.mem_append, List.mem_cons] at hv_L ⊢
            rcases hv_L with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
          rw [hctx.symm, ctxVars_append, ctxVars_cons] at h1
          simp only [List.mem_append, List.mem_cons] at h1
          rw [ctxVars_append]
          rcases h1 with hL | rfl | hR
          · exact List.mem_append_left _ hL
          · have hv_nd : CtxValid (L₁ ++ (v, e, C) :: L₂) := by
              rw [← hi₀]
              exact ctxValid_of_concat_slot (fun j ↦ shiftCtx dg (Γs j)) hv_gate i₀
            have hnot := (ctxValid_cons_iff.mp (ctxValid_of_perm List.perm_middle hv_nd)).1
            exact False.elim (hnot hv_L)
          · exact List.mem_append_right _ hR
        exact ⟨fun h ↦ hxΘ (hmem_of x h), fun h ↦ hyΘ (hmem_of y h)⟩
      let Δs_sub : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (M₁ ++ shiftCtx (e - dg) Δ ++ M₂)
      let Δs_full : Fin (chip.arity g) → Ctx chip :=
        Function.update Γs i₀ (shiftCtx (d + (e - dg)) Γ ++ (M₁ ++ shiftCtx (e - dg) Δ ++ M₂))
      have hconcat_sub : (concatCtx fun i ↦ shiftCtx dg (Δs_sub i)) =
          Θ₁ ++ shiftCtx e Δ ++ Θ₂ := by
        have hfun : (fun i ↦ shiftCtx dg (Δs_sub i)) =
            Function.update (fun i ↦ shiftCtx dg (Γs i)) i₀ (L₁ ++ shiftCtx e Δ ++ L₂) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Δs_sub, Function.update_self, shiftCtx_append, shiftCtx_add]
            rw [hM₁, hM₂]; congr 2; congr 1; omega
          · simp [Δs_sub, Function.update_of_ne hi]
        rw [hfun]; exact hupd (shiftCtx e Δ)
      have hconcat_full_perm : (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂)).Perm
          (concatCtx fun i ↦ shiftCtx dg (Δs_full i)) := by
        rw [← hconcat_sub]
        have hfun : (fun i ↦ shiftCtx dg (Δs_full i)) =
            Function.update (fun i ↦ shiftCtx dg (Δs_sub i)) i₀
              (shiftCtx (d + e) Γ ++ shiftCtx dg (Δs_sub i₀)) := by
          funext i
          by_cases hi : i = i₀
          · subst hi
            simp only [Δs_full, Δs_sub, Function.update_self, shiftCtx_append, shiftCtx_add]
            congr 2; omega
          · simp [Δs_full, Δs_sub, Function.update_of_ne hi]
        rw [hfun]
        exact concatCtx_update_perm (fun i ↦ shiftCtx dg (Δs_sub i)) i₀ (shiftCtx (d + e) Γ)
      have hv_full := ctxValid_of_perm hconcat_full_perm hv
      have hv_i₀ : CtxValid (shiftCtx (d + (e - dg)) Γ ++ (M₁ ++ shiftCtx (e - dg) Δ ++ M₂)) := by
        have h1 := ctxValid_of_concat_slot (fun i ↦ shiftCtx dg (Δs_full i)) hv_full i₀
        rw [ctxValid_shiftCtx_iff] at h1; simpa [Δs_full] using h1
      let Ds_i₀ := (Ds' i₀).castCtx hΓi₀
      have hsz_i₀' : Ds_i₀.size < n := by simpa only [Ds_i₀, Deriv.size_castCtx] using hsz_i₀
      have ih_i₀ := ih Ds_i₀.size hsz_i₀' d (e - dg) hxy hs ht Ds_i₀ le_rfl
        hxy_M.1 hxy_M.2 hv_i₀
      have hz_not_other : ∀ i, i ≠ i₀ → z ∉ Term.fvSet (ts i) := fun i hi ↦ by
        rw [(Ds' i).fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
        exact gate_other_disj hv_gate hi₀ hi
      have hts_eq : ∀ r, (fun i ↦ Term.subst (ts i) z r) =
          Function.update ts i₀ (Term.subst (ts i₀) z r) := by
        intro r; funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Function.update_of_ne hi, Term.subst_eq_of_notMem (hz_not_other i hi)]
      have hcong := (DefEq.gate_cong g Δs_full
        (Function.update ts i₀ (Term.subst (ts i₀) z (Term.mkLetPair x y s t)))
        (Function.update ts i₀ (Term.mkLetPair x y s (Term.subst (ts i₀) z t)))
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simpa [Δs_full] using ih_i₀
          · simp only [Δs_full, Function.update_of_ne hi]; exact DefEq.refl ⟨Ds' i⟩)
        hv_full).perm hconcat_full_perm.symm
      let ts_sub := Function.update ts i₀ (Term.subst (ts i₀) z t)
      have hts_i₀ : HasType chip ((x, d + (e - dg), A) :: (y, d + (e - dg), B) :: Δs_sub i₀)
          (ts_sub i₀) (.qubit (chip.qubits g i₀)) := by
        simp only [Δs_sub, ts_sub, Function.update_self]
        exact hasType_subst_pair_body hxy ht ⟨Ds_i₀⟩ hxy_M.1 hxy_M.2 (ctxValid_drop_front hv_i₀)
      have hgr : -(chip.duration g : ℤ) + (d + (e - dg)) = d + e := by simp only [dg]; omega
      have hcomm := (DefEq.comm_pair_gate g i₀ Γ Δs_sub s ts_sub (d + (e - dg)) x y hxy hs hts_i₀
        (fun i hi ↦ by simp only [Δs_sub, ts_sub, Function.update_of_ne hi]; exact ⟨Ds' i⟩)
        (fun i hi ↦ by simp only [Δs_sub, Function.update_of_ne hi]; exact hxy_slot_other i hi)
        (by rw [hgr, hconcat_sub]; exact hv)).symm
      rw [hgr, hconcat_sub] at hcomm
      have hupd_eq : Function.update ts_sub i₀ (Term.mkLetPair x y s (ts_sub i₀)) =
          Function.update ts i₀ (Term.mkLetPair x y s (Term.subst (ts i₀) z t)) := by
        simp [ts_sub]
      rw [hupd_eq] at hcomm
      rw [Term.subst_gate, Term.subst_gate, hts_eq (Term.mkLetPair x y s t), hts_eq t]
      exact hcong.trans hcomm
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, rfl, rfl⟩ | ⟨Θ₁', rfl, rfl⟩
      · have hz_not_t : z ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 z (by simp)
        have hx_split : x ∉ ctxVars (Θ₁ ++ Γ₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hy_split : y ∉ ctxVars (Θ₁ ++ Γ₂) ∧ y ∉ ctxVars Δt := by
          simp only [ctxVars_append, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨⟨hyΘ.1, hyΘ.2.1⟩, hyΘ.2.2⟩
        have hv_s : CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Γ₂)) :=
          ctxValid_drop_back (by simpa only [← List.append_assoc] using hv)
        have ih_s := ih Ds'.size hsz_s d e hxy hs ht Ds' le_rfl hx_split.1 hy_split.1 hv_s
        have hcong : DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ (Γ₂ ++ Δt)))
            (.pair (Term.subst s' z (Term.mkLetPair x y s t)) t')
            (.pair (Term.mkLetPair x y s (Term.subst s' z t)) t') (.tensor As Bt) := by
          simpa [List.append_assoc] using
            DefEq.pair_cong ih_s (DefEq.refl ⟨Dt'⟩) (by simpa [List.append_assoc] using hv)
        have h_s'_sub := hasType_subst_pair_body hxy ht ⟨Ds'⟩ hx_split.1 hy_split.1
          (ctxValid_drop_front hv_s)
        have hcomm := (DefEq.comm_pair_pair_l (d + e) x y hxy hs h_s'_sub ⟨Dt'⟩
          hx_split.2 hy_split.2 (by simpa [List.append_assoc] using hv)).symm
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hz_not_t,
          Term.subst_eq_of_notMem hz_not_t]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
      · have hz_not_s : z ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hz; exact (ctxValid_append_iff.mp hv_pair).2.2 z hz (by simp)
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hy_split : y ∉ ctxVars Γs ∧ y ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨hyΘ.1.1, hyΘ.1.2, hyΘ.2⟩
        have hperm_goal : (Γs ++ (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front Γs (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_t := ctxValid_drop_front hv_cong
        have ih_t := ih Dt'.size hsz_t d e hxy hs ht Dt' le_rfl hx_split.2 hy_split.2 hv_t
        have hcong := (DefEq.pair_cong (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_pair_body hxy ht ⟨Dt'⟩ hx_split.2 hy_split.2
          (ctxValid_drop_front hv_t)
        have hcomm := (DefEq.comm_pair_pair_r (d + e) x y hxy hs ⟨Ds'⟩ h_t'_sub
          hx_split.1 hy_split.1 (by simpa [List.append_assoc] using hv)).symm
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hz_not_s,
          Term.subst_eq_of_notMem hz_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @letPair Γs Δt s' t' A' B' C' d' x' y' hx'y' hx' hy' hx'Δ hy'Δ Ds' Dt' hv_lp =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hz_not_t : z ∉ Term.fvSet t' := by
          intro hzt
          have hmem : z ∈ Term.fvSet (Term.open2 t' (.fvar x') (.fvar y')) := by
            rw [← Term.mem_fvMultiset_iff] at hzt ⊢
            rw [Term.open2_eq]
            rw [Term.fvMultiset_openRec_fvar, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hzt)))
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          have hz_not_Δt := (ctxValid_append_iff.mp hv_lp).2.2 z (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | rfl | hzΔt
          · exact hx' hzt
          · exact hy' hzt
          · exact hz_not_Δt hzΔt
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hy_split : y ∉ ctxVars (L₁ ++ L₂) ∧ y ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨⟨hyΘ.1, hyΘ.2.1⟩, hyΘ.2.2⟩
        rcases rename_letPair_body hx'y' hx' hy' hx'Δ hy'Δ Dt' {x, y} with
          ⟨x'', y'', hx''y'', hx''_av, hy''_av, hx''_t, hy''_t, _, _, Dt_ren, _⟩
        have hsh_sub : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂))
            ++ Δt = shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - d') hxy hs ht Ds' le_rfl hx_split.1 hy_split.1 hv_sub
        have hcong := DefEq.mkLetPair_cong d' hx''y'' ih_s (DefEq.refl ⟨Dt_ren⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_pair_body hxy ht ⟨Ds'⟩ hx_split.1 hy_split.1
          (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d' + (d + (e - d'))) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_pair_letPair_l (d + (e - d')) d' x y x'' y'' hxy hx''y''
          hs h_s'_sub ⟨Dt_ren⟩ hx_split.2 hy_split.2
          (fun h ↦ hx''_av (by simp [h])) (fun h ↦ hy''_av (by simp [h]))
          (fun h ↦ hx''_av (by simp [h])) (fun h ↦ hy''_av (by simp [h]))
          (hsh' ▸ hv)).symm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hz_not_t,
          Term.subst_eq_of_notMem hz_not_t]
        rw [← Term.mkLetPair_open2 hx''y'' hx''_t hy''_t,
          ← Term.mkLetPair_open2 hx''y'' hx''_t hy''_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hz_not_s : z ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hz; exact (ctxValid_append_iff.mp hv_lp).2.2 z (by simpa using hz) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hy_split : y ∉ ctxVars Γs ∧ y ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨hyΘ.1.1, hyΘ.1.2, hyΘ.2⟩
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {x, y, z} ∪
            ctxVarSet (shiftCtx (d + e) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂))
        rcases rename_letPair_body hx'y' hx' hy' hx'Δ hy'Δ Dt' avoid with
          ⟨x'', y'', hx''y'', hx''_av, hy''_av, hx''_t, hy''_t, _, _, Dt_ren, hsz_ren⟩
        have hx''_ne_z : x'' ≠ z := fun h ↦ hx''_av (by simp [avoid, h])
        have hy''_ne_z : y'' ≠ z := fun h ↦ hy''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        have hy''_Γ : y'' ∉ ctxVars Γ := fun h ↦ hy''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ (z, e, C) :: Θ₂)
            (Term.open2 t' (.fvar x'') (.fvar y'')) D :=
          Dt_ren.castCtx (by rw [hΔt]; rfl)
        have hsz_mid : Dt_mid.size < n := by
          simpa only [Dt_mid, Deriv.size_castCtx, hsz_ren] using hsz_t
        have hperm_goal : (shiftCtx d' Γs ++ (shiftCtx (d + e) Γ ++
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx d' Γs) (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_sub := ctxValid_drop_front hv_cong
        have hx''_sub : x'' ∉ ctxVars (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          intro h; apply hx''_av
          have hmem : x'' ∈ ctxVars (shiftCtx (d + e) Γ ++
              (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _
                (by simp only [ctxVars_append, List.mem_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hy''_sub : y'' ∉ ctxVars (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          intro h; apply hy''_av
          have hmem : y'' ∈ ctxVars (shiftCtx (d + e) Γ ++
              (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _
                (by simp only [ctxVars_append, List.mem_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hperm_body : (shiftCtx (d + e) Γ ++ (((x'', d', A') :: (y'', d', B') :: Θ₁') ++
            shiftCtx e Δ ++ Θ₂)).Perm
            ((x'', d', A') :: (y'', d', B') ::
              (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))) := by
          simpa [List.append_assoc] using
            (List.perm_append_comm (l₁ := shiftCtx (d + e) Γ)
              (l₂ := [(x'', d', A'), (y'', d', B')])).append_right (Θ₁' ++ shiftCtx e Δ ++ Θ₂)
        have hv_body_cons : CtxValid ((x'', d', A') :: (y'', d', B') ::
            (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))) := by
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hx''y''] using hx''_sub, hy''_sub, hv_sub⟩
        have hv_body := ctxValid_of_perm hperm_body.symm hv_body_cons
        have hx_mid : x ∉ ctxVars (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), fun h ↦ hy''_av (by simp [avoid, h]),
            hx_split.2⟩
        have hy_mid : y ∉ ctxVars (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), fun h ↦ hy''_av (by simp [avoid, h]),
            hy_split.2⟩
        have ih_t := (ih Dt_mid.size hsz_mid d e hxy hs ht Dt_mid le_rfl hx_mid hy_mid
          hv_body).perm hperm_body
        have hcong := (DefEq.mkLetPair_cong d' hx''y'' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm
          hperm_goal
        have h_t'_sub := hasType_subst_pair_body hxy ht ⟨Dt_mid⟩ hx_mid hy_mid (by
          simp only [List.cons_append]
          rw [ctxValid_cons_iff, ctxValid_cons_iff]
          exact ⟨by simpa [ctxVars_cons, hx''y''] using (notMem_ctxVars_of_sub hx''_sub).2,
            (notMem_ctxVars_of_sub hy''_sub).2, ctxValid_drop_front hv_sub⟩)
        have hcomm := (DefEq.comm_pair_letPair_r (d + e) d' x y x'' y'' hxy hx''y'' hs ⟨Ds'⟩
          (by simpa [List.cons_append] using h_t'_sub) hx_split.1 hy_split.1 hx''_Γ hy''_Γ
          (by simpa [List.append_assoc] using hv)).symm
        have hopen1 := Term.subst_open2_var (t := t') hx''_ne_z.symm hy''_ne_z.symm hlc_lp
        have hopen2 := Term.subst_open2_var (t := t') hx''_ne_z.symm hy''_ne_z.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' z (Term.mkLetPair x y s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) fun h ↦ hx''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lp_sub h)))
        have hy''_sub1 : y'' ∉ Term.fvSet (Term.subst t' z (Term.mkLetPair x y s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t) fun h ↦ hy''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lp_sub h)))
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' z t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            refine ⟨fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩
            · simp [h]
            · simp [h])
        have hy''_sub2 : y'' ∉ Term.fvSet (Term.subst t' z t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            exact ⟨fun h ↦ hy''_av (by simp [avoid, h]), fun h ↦ hy''_av (by simp [avoid, h]),
              fun h ↦ hy''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩)
        rw [hopen1, hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub1 hy''_sub1] at hcong
        rw [hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub2 hy''_sub2] at hcomm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hz_not_s,
          Term.subst_eq_of_notMem hz_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp at hsz; omega
      rcases split_shiftCtx hctx.symm with ⟨L₁, L₂, rfl, rfl, rfl⟩
      have hxL : x ∉ ctxVars (L₁ ++ L₂) := by simpa [ctxVars_append] using hxΘ
      have hyL : y ∉ ctxVars (L₁ ++ L₂) := by simpa [ctxVars_append] using hyΘ
      have hsh : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂)) =
          shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (d + (e - d')) = d + e := by omega
        have h2 : d' + (e - d') = e := by omega
        rw [h1, h2]
      have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (hsh ▸ hv)
      have ih_t := ih Dt'.size hsz' d (e - d') hxy hs ht Dt' le_rfl hxL hyL hv_sub
      have hcong := DefEq.box_cong d' ih_t
      have h_t'_sub := hasType_subst_pair_body hxy ht ⟨Dt'⟩ hxL hyL (ctxValid_drop_front hv_sub)
      have hsh' : shiftCtx (d' + (d + (e - d'))) Γ ++
          shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) =
          shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (d + (e - d')) = d + e := by omega
        have h2 : d' + (e - d') = e := by omega
        rw [h1, h2]
      have hcomm := (DefEq.comm_pair_box (d + (e - d')) d' x y hxy hs h_t'_sub (hsh' ▸ hv)).symm
      exact (hsh ▸ hcong).trans (hsh' ▸ hcomm)
    | @letBox Γs Δt s' t' A' B' d' e' x' hx' hx'Δ Ds' Dt' hv_lb =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, hΓs, rfl⟩ | ⟨Θ₁', rfl, hΔt⟩
      · rcases split_shiftCtx hΓs with ⟨L₁, L₂, rfl, rfl, rfl⟩
        have hz_not_t : z ∉ Term.fvSet t' := by
          intro hzt
          have hmem : z ∈ Term.fvSet (Term.open1 t' (.fvar x')) := by
            rw [← Term.mem_fvMultiset_iff] at hzt ⊢
            rw [Term.open1_eq, Term.fvMultiset_openRec_fvar]
            exact Multiset.mem_add.mpr (Or.inl hzt)
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff] at hmem
          have hz_not_Δt := (ctxValid_append_iff.mp hv_lb).2.2 z (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hzΔt
          · exact hx' hzt
          · exact hz_not_Δt hzΔt
        have hx_split : x ∉ ctxVars (L₁ ++ L₂) ∧ x ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨⟨hxΘ.1, hxΘ.2.1⟩, hxΘ.2.2⟩
        have hy_split : y ∉ ctxVars (L₁ ++ L₂) ∧ y ∉ ctxVars Δt := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨⟨hyΘ.1, hyΘ.2.1⟩, hyΘ.2.2⟩
        rcases rename_letBox_body hx' hx'Δ Dt' {x, y} with
          ⟨x'', hx''_av, hx''_t, _, Dt_ren, _⟩
        have hsh_sub : shiftCtx (e' - d') (shiftCtx (d + (e - (e' - d'))) Γ ++
            (L₁ ++ shiftCtx (e - (e' - d')) Δ ++ L₂)) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx e Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : e' - d' + (d + (e - (e' - d'))) = d + e := by omega
          have h2 : e' - d' + (e - (e' - d')) = e := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff (e' - d') _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - (e' - d')) hxy hs ht Ds' le_rfl
          hx_split.1 hy_split.1 hv_sub
        have hcong := DefEq.mkLetBox_cong d' e' ih_s (DefEq.refl ⟨Dt_ren⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := hasType_subst_pair_body hxy ht ⟨Ds'⟩ hx_split.1 hy_split.1
          (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (e' - d' + (d + (e - (e' - d')))) Γ ++
            shiftCtx (e' - d') (L₁ ++ shiftCtx (e - (e' - d')) Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx e Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : e' - d' + (d + (e - (e' - d'))) = d + e := by omega
          have h2 : e' - d' + (e - (e' - d')) = e := by omega
          rw [h1, h2]
        have hcomm := (DefEq.comm_pair_letBox_l (d + (e - (e' - d'))) d' e' x y x'' hxy
          hs h_s'_sub ⟨Dt_ren⟩ hx_split.2 hy_split.2
          (fun h ↦ hx''_av (by simp [h])) (fun h ↦ hx''_av (by simp [h]))
          (hsh' ▸ hv)).symm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hz_not_t,
          Term.subst_eq_of_notMem hz_not_t]
        rw [← Term.mkLetBox_open1 hx''_t, ← Term.mkLetBox_open1 hx''_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hz_not_s : z ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hz; exact (ctxValid_append_iff.mp hv_lb).2.2 z (by simpa using hz) (by simp [hΔt])
        have hx_split : x ∉ ctxVars Γs ∧ x ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hxΘ ⊢
          exact ⟨hxΘ.1.1, hxΘ.1.2, hxΘ.2⟩
        have hy_split : y ∉ ctxVars Γs ∧ y ∉ ctxVars (Θ₁' ++ Θ₂) := by
          simp only [ctxVars_append, ctxVars_shiftCtx, List.mem_append, not_or] at hyΘ ⊢
          exact ⟨hyΘ.1.1, hyΘ.1.2, hyΘ.2⟩
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {x, y, z} ∪
            ctxVarSet (shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂))
        rcases rename_letBox_body hx' hx'Δ Dt' avoid with
          ⟨x'', hx''_av, hx''_t, _, Dt_ren, hsz_ren⟩
        have hx''_ne_z : x'' ≠ z := fun h ↦ hx''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', e', A') :: Θ₁') ++ (z, e, C) :: Θ₂)
            (Term.open1 t' (.fvar x'')) D :=
          Dt_ren.castCtx (by rw [hΔt]; rfl)
        have hsz_mid : Dt_mid.size < n := by
          simpa only [Dt_mid, Deriv.size_castCtx, hsz_ren] using hsz_t
        have hperm_goal : (shiftCtx (e' - d') Γs ++ (shiftCtx (d + e) Γ ++
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx (e' - d') Γs) (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_sub := ctxValid_drop_front hv_cong
        have hx''_sub : x'' ∉ ctxVars (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          intro h; apply hx''_av
          have hmem : x'' ∈ ctxVars (shiftCtx (d + e) Γ ++
              (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _
                (by simp only [ctxVars_append, List.mem_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hperm_body : (shiftCtx (d + e) Γ ++ (((x'', e', A') :: Θ₁') ++
            shiftCtx e Δ ++ Θ₂)).Perm
            ((x'', e', A') :: (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))) := by
          simp [List.append_assoc]
        have hv_body := ctxValid_of_perm hperm_body.symm (ctxValid_cons_iff.mpr ⟨hx''_sub, hv_sub⟩)
        have hx_mid : x ∉ ctxVars (((x'', e', A') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), hx_split.2⟩
        have hy_mid : y ∉ ctxVars (((x'', e', A') :: Θ₁') ++ Θ₂) := by
          simp only [List.cons_append, ctxVars_cons, List.mem_cons, not_or]
          exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), hy_split.2⟩
        have ih_t := (ih Dt_mid.size hsz_mid d e hxy hs ht Dt_mid le_rfl hx_mid hy_mid
          hv_body).perm hperm_body
        have hcong := (DefEq.mkLetBox_cong d' e' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := hasType_subst_pair_body hxy ht ⟨Dt_mid⟩ hx_mid hy_mid (by
          simp only [List.cons_append]
          exact ctxValid_cons_iff.mpr
            ⟨(notMem_ctxVars_of_sub hx''_sub).2, ctxValid_drop_front hv_sub⟩)
        have hcomm := (DefEq.comm_pair_letBox_r (d + e) d' e' x y x'' hxy hs ⟨Ds'⟩
          (by simpa [List.cons_append] using h_t'_sub) hx_split.1 hy_split.1 hx''_Γ
          (by simpa [List.append_assoc] using hv)).symm
        have hopen1 := Term.subst_open1_var (t := t') hx''_ne_z.symm hlc_lp
        have hopen2 := Term.subst_open1_var (t := t') hx''_ne_z.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' z (Term.mkLetPair x y s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) fun h ↦ hx''_av
            (Finset.mem_union_left _ (Finset.mem_union_left _ (hfv_lp_sub h)))
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' z t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            rw [ht.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
            simp only [ctxVars_cons, List.mem_cons, not_or]
            refine ⟨fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)),
              fun h ↦ hx''_av (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr h))))⟩
            · simp [h]
            · simp [h])
        rw [hopen1, hopen2, Term.mkLetBox_open1 hx''_sub1] at hcong
        rw [hopen2, Term.mkLetBox_open1 hx''_sub2] at hcomm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hz_not_s,
          Term.subst_eq_of_notMem hz_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)

/-- Generalized Proposition 5 (rule 2, middle-context form): commuting substitution for
`let (x, y) = s in t`. -/
theorem subst_letPair_mid {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip}
    {x y z : Var} (d e : ℤ) (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hu : HasType chip (Θ₁ ++ (z, e, C) :: Θ₂) u D)
    (hxΘ : x ∉ ctxVars (Θ₁ ++ Θ₂)) (hyΘ : y ∉ ctxVars (Θ₁ ++ Θ₂))
    (hv : CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))) :
    DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))
      (Term.subst u z (Term.mkLetPair x y s t))
      (Term.mkLetPair x y s (Term.subst u z t)) D :=
  hu.elim fun Du ↦ subst_letPair_mid_aux Du.size d e hxy hs ht Du le_rfl hxΘ hyΘ hv

/-- Proposition 5, rule 2 (`main.tex:310-316`): commuting substitution for `let (x, y) = s in t`. -/
theorem subst_letPair {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B C D : Ty chip}
    {x y z : Var} (d e : ℤ) (hxy : x ≠ y)
    (hs : HasType chip Γ s (.tensor A B))
    (ht : HasType chip ((x, d, A) :: (y, d, B) :: Δ) t C)
    (hu : HasType chip ((z, e, C) :: Θ) u D)
    (hxΘ : x ∉ ctxVars Θ) (hyΘ : y ∉ ctxVars Θ)
    (hv : CtxValid (shiftCtx (d + e) Γ ++ shiftCtx e Δ ++ Θ)) :
    DefEq chip (shiftCtx (d + e) Γ ++ shiftCtx e Δ ++ Θ)
      (Term.subst u z (Term.mkLetPair x y s t))
      (Term.mkLetPair x y s (Term.subst u z t)) D := by
  simpa [List.append_assoc] using
    subst_letPair_mid (Θ₁ := []) d e hxy hs ht hu hxΘ hyΘ (by simpa [List.append_assoc] using hv)

end DefEq

end Papers.arxiv_2510_03130
