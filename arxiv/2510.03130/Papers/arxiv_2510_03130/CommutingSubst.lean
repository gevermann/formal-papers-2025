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

public import Papers.arxiv_2510_03130.Metatheory
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Generalized Commuting Substitution for PSTT: Unit Rule (Proposition 5, Rule 1)

This module provides shared binder-renaming and context-permutation helpers for Proposition 5
(`main.tex:300-324`) and proves Rule 1 (`subst_letUnit`, `subst_letUnit_mid`) for `let * = s in t`
with the corrected second premise `Δ ⊢ t : A` (`main.tex:304`).

## Main results

- `DefEq.subst_letUnit` and `DefEq.subst_letUnit_mid`: Proposition 5, rule 1.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

variable {chip : QuantumChip.{u}}

namespace DefEq

/-! ### Shared context-permutation and binder-renaming helpers -/

lemma perm_pull_front (A B C D : Ctx chip) :
    (A ++ (B ++ (C ++ D))).Perm (B ++ (A ++ (C ++ D))) := by
  simpa [List.append_assoc] using (List.perm_append_comm (l₁ := A) (l₂ := B)).append_right (C ++ D)

lemma ctxValid_drop_front {Γ Δ : Ctx chip} (hv : CtxValid (Γ ++ Δ)) : CtxValid Δ :=
  (ctxValid_append_iff.mp hv).2.1

lemma ctxValid_drop_back {Γ Δ : Ctx chip} (hv : CtxValid (Γ ++ Δ)) : CtxValid Γ :=
  (ctxValid_append_iff.mp hv).1

lemma notMem_ctxVars_of_sub {x : Var} {A B : Ctx chip}
    (h : x ∉ ctxVars (A ++ B)) : x ∉ ctxVars A ∧ x ∉ ctxVars B := by
  simpa [ctxVars_append] using h

lemma rename_letPair_body {Δt : Ctx chip} {t' : Term chip} {A' B' C' : Ty chip}
    {d' : ℤ} {x' y' : Var} (hx'y' : x' ≠ y') (hx' : x' ∉ Term.fvSet t')
    (hy' : y' ∉ Term.fvSet t') (hx'Δ : x' ∉ ctxVars Δt) (hy'Δ : y' ∉ ctxVars Δt)
    (Dt' : Deriv chip ((x', d', A') :: (y', d', B') :: Δt)
      (Term.open2 t' (.fvar x') (.fvar y')) C')
    (avoid : Finset Var) :
    ∃ (x'' y'' : Var),
      x'' ≠ y'' ∧ x'' ∉ avoid ∧ y'' ∉ avoid ∧
      x'' ∉ Term.fvSet t' ∧ y'' ∉ Term.fvSet t' ∧
      x'' ∉ ctxVars Δt ∧ y'' ∉ ctxVars Δt ∧
      ∃ (Dt_ren : Deriv chip ((x'', d', A') :: (y'', d', B') :: Δt)
        (Term.open2 t' (.fvar x'') (.fvar y'')) C'), Dt_ren.size = Dt'.size := by
  let S : Finset Var := avoid ∪ Term.fvSet t' ∪ ctxVarSet Δt ∪ {x', y'}
  let x'' : Var := freshVar S
  have hx'' : x'' ∉ S := freshVar_notMem S
  let y'' : Var := freshVar (insert x'' S)
  have hy'' : y'' ∉ insert x'' S := freshVar_notMem (insert x'' S)
  have hx''y'' : x'' ≠ y'' := fun h ↦ hy'' (by simp [h])
  have hx''_ne_y' : x'' ≠ y' := fun h ↦ hx'' (by simp [S, h])
  let σ : Equiv.Perm Var := (Equiv.swap x' x'').trans (Equiv.swap y' y'')
  have hσ_x : σ x' = x'' := by
    simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx''_ne_y' hx''y'']
  have hσ_y : σ y' = y'' := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hx'y'.symm hx''_ne_y'.symm, Equiv.swap_apply_left]
  have hσ_fix : ∀ w, w ≠ x' → w ≠ y' → w ≠ x'' → w ≠ y'' → σ w = w := by
    intro w h1 h2 h3 h4
    simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h2 h4]
  have hσ_t : Term.rename σ t' = t' := by
    apply Term.rename_eq_self; intro w hw
    exact hσ_fix w (fun h ↦ hx' (h ▸ hw)) (fun h ↦ hy' (h ▸ hw))
      (fun h ↦ hx'' (by simp [S, h ▸ hw])) (fun h ↦ hy'' (by simp [S, h ▸ hw]))
  have hσ_Δ : renameCtx σ Δt = Δt := by
    apply renameCtx_eq_self; intro w hw
    exact hσ_fix w (fun h ↦ hx'Δ (h ▸ hw)) (fun h ↦ hy'Δ (h ▸ hw))
      (fun h ↦ hx'' (by simp [S, h ▸ hw])) (fun h ↦ hy'' (by simp [S, h ▸ hw]))
  let Dt_ren : Deriv chip ((x'', d', A') :: (y'', d', B') :: Δt)
      (Term.open2 t' (.fvar x'') (.fvar y'')) C' :=
    ((Dt'.rename σ).castCtx (by rw [renameCtx_cons, renameCtx_cons, hσ_x, hσ_y, hσ_Δ])).castTerm
      (by rw [Term.rename_open2, Term.rename_fvar, Term.rename_fvar, hσ_x, hσ_y, hσ_t])
  refine ⟨x'', y'', hx''y'', fun h ↦ hx'' (by simp [S, h]), fun h ↦ hy'' (by simp [S, h]),
    fun h ↦ hx'' (by simp [S, h]), fun h ↦ hy'' (by simp [S, h]),
    fun h ↦ hx'' (by simp [S, mem_ctxVarSet_iff.mpr h]),
    fun h ↦ hy'' (by simp [S, mem_ctxVarSet_iff.mpr h]), Dt_ren, ?_⟩
  simp only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx, Deriv.size_rename]

lemma rename_letBox_body {Δt : Ctx chip} {t' : Term chip} {A' B' : Ty chip}
    {e' : ℤ} {x' : Var} (hx' : x' ∉ Term.fvSet t') (hx'Δ : x' ∉ ctxVars Δt)
    (Dt' : Deriv chip ((x', e', A') :: Δt) (Term.open1 t' (.fvar x')) B')
    (avoid : Finset Var) :
    ∃ (x'' : Var),
      x'' ∉ avoid ∧ x'' ∉ Term.fvSet t' ∧ x'' ∉ ctxVars Δt ∧
      ∃ (Dt_ren : Deriv chip ((x'', e', A') :: Δt)
        (Term.open1 t' (.fvar x'')) B'), Dt_ren.size = Dt'.size := by
  let S : Finset Var := avoid ∪ Term.fvSet t' ∪ ctxVarSet Δt ∪ {x'}
  let x'' : Var := freshVar S
  have hx'' : x'' ∉ S := freshVar_notMem S
  let σ : Equiv.Perm Var := Equiv.swap x' x''
  have hσ_x : σ x' = x'' := Equiv.swap_apply_left x' x''
  have hσ_t : Term.rename σ t' = t' := by
    apply Term.rename_eq_self; intro w hw
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx' (h ▸ hw)) (fun h ↦ hx'' (by simp [S, h ▸ hw]))
  have hσ_Δ : renameCtx σ Δt = Δt := by
    apply renameCtx_eq_self; intro w hw
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx'Δ (h ▸ hw)) (fun h ↦ hx'' (by simp [S, h ▸ hw]))
  let Dt_ren : Deriv chip ((x'', e', A') :: Δt) (Term.open1 t' (.fvar x'')) B' :=
    ((Dt'.rename σ).castCtx (by rw [renameCtx_cons, hσ_x, hσ_Δ])).castTerm
      (by rw [Term.rename_open1, Term.rename_fvar, hσ_x, hσ_t])
  refine ⟨x'', fun h ↦ hx'' (by simp [S, h]), fun h ↦ hx'' (by simp [S, h]),
    fun h ↦ hx'' (by simp [S, mem_ctxVarSet_iff.mpr h]), Dt_ren, ?_⟩
  simp only [Dt_ren, Deriv.size_castTerm, Deriv.size_castCtx, Deriv.size_rename]

lemma gate_other_disj {g : chip.G} {Γs : Fin (chip.arity g) → Ctx chip}
    {i₀ : Fin (chip.arity g)} {L₁ L₂ : Ctx chip} {x : Var} {e : ℤ} {A : Ty chip}
    (hv : CtxValid (concatCtx fun j ↦ shiftCtx (-(chip.duration g : ℤ)) (Γs j)))
    (hi₀ : shiftCtx (-(chip.duration g : ℤ)) (Γs i₀) = L₁ ++ (x, e, A) :: L₂)
    {i : Fin (chip.arity g)} (hi : i ≠ i₀) : x ∉ ctxVars (Γs i) := by
  intro hxi
  let dg : ℤ := -(chip.duration g : ℤ)
  have hnodup : (ctxVars (concatCtx fun j ↦ shiftCtx dg (Γs j))).Nodup := hv
  rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
  have hpw := hnodup.2
  have hdisj : List.Disjoint (ctxVars (shiftCtx dg (Γs i))) (ctxVars (shiftCtx dg (Γs i₀))) := by
    rw [List.pairwise_iff_get] at hpw
    by_cases hlt : i.val < i₀.val
    · have hget := hpw ⟨i.val, by simp⟩ ⟨i₀.val, by simp⟩ (by simpa using hlt)
      simpa [List.get_ofFn] using hget
    · have hgt : i₀.val < i.val := by omega
      have hget := hpw ⟨i₀.val, by simp⟩ ⟨i.val, by simp⟩ (by simpa using hgt)
      exact (by simpa [List.get_ofFn] using hget : List.Disjoint _ _).symm
  exact hdisj (by simpa using hxi) (by rw [hi₀]; simp)

lemma ctxValid_of_concat_slot {n : ℕ} (Γs : Fin n → Ctx chip)
    (hv : CtxValid (concatCtx Γs)) (i : Fin n) : CtxValid (Γs i) := by
  have hnodup : (ctxVars (concatCtx Γs)).Nodup := hv
  rw [ctxVars_concatCtx, List.nodup_flatten] at hnodup
  exact hnodup.1 (ctxVars (Γs i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)

lemma mem_ctxVars_concat_of_slot {n : ℕ} {Γs : Fin n → Ctx chip} {i : Fin n} {v : Var}
    (h : v ∈ ctxVars (Γs i)) : v ∈ ctxVars (concatCtx Γs) := by
  rw [ctxVars_concatCtx, List.mem_flatten]
  exact ⟨ctxVars (Γs i), List.mem_ofFn.mpr ⟨i, rfl⟩, h⟩

/-! ### Proposition 5, Rule 1: Commuting substitution for `let * = s in t` -/

private lemma subst_letUnit_mid_aux :
    ∀ (n : ℕ) {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B : Ty chip}
      {y : Var} (d e : ℤ),
      HasType chip Γ s .unit → HasType chip Δ t A →
      ∀ (Du : Deriv chip (Θ₁ ++ (y, e, A) :: Θ₂) u B),
      Du.size ≤ n →
      CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂)) →
      DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))
        (Term.subst u y (.letUnit s t)) (.letUnit s (Term.subst u y t)) B := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ Θ₁ Θ₂ s t u A B y d e hs ht Du hsz hv
    have hlc_lt : Term.LC (.letUnit s t) := ⟨hs.lc, ht.lc⟩
    generalize hctx : Θ₁ ++ (y, e, A) :: Θ₂ = Ξ at Du
    cases Du with
    | @exchange Γ₁ Γ₂ w₁ w₂ dw₁ dw₂ Aw₁ Aw₂ _ _ D' =>
      have hsz' : D'.size < n := by simp at hsz; omega
      have hperm_Ξ : (Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂).Perm
          (Θ₁ ++ (y, e, A) :: Θ₂) := by
        rw [hctx]; exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      have hmem : (y, e, A) ∈ Γ₁ ++ (w₁, dw₁, Aw₁) :: (w₂, dw₂, Aw₂) :: Γ₂ :=
        hperm_Ξ.symm.mem_iff.mp (by simp)
      rcases List.append_of_mem hmem with ⟨L₁, L₂, hL⟩
      have hperm_rest : (L₁ ++ L₂).Perm (Θ₁ ++ Θ₂) := by
        have h1 : ((y, e, A) :: (L₁ ++ L₂)).Perm ((y, e, A) :: (Θ₁ ++ Θ₂)) :=
          List.perm_middle.symm.trans (hL ▸ hperm_Ξ.trans List.perm_middle)
        exact h1.cons_inv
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
      exact (ih D''.size hsz'' d e hs ht D'' le_rfl hv').perm hperm_all
    | var x A' =>
      cases Θ₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hctx
        rcases hctx with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        simp only [add_zero, shiftCtx_zero, List.nil_append, List.append_nil, Term.subst_fvar,
          ↓reduceIte] at hv ⊢
        exact DefEq.refl (HasType.letUnit d hs ht hv)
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
        have hsh_sub : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂))
            ++ Δt = shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hv_sub : CtxValid (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂)) :=
          (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - d') hs ht Ds' le_rfl hv_sub
        have hcong := DefEq.letUnit_cong d' ih_s (DefEq.refl ⟨Dt'⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub : HasType chip (L₁ ++ shiftCtx (e - d') Δ ++ L₂) (Term.subst s' y t) .unit :=
          HasType.subst_mid ht ⟨Ds'⟩ (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d + e) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h2 : d' + (e - d') = e := by omega
          rw [h2]
        have hcomm := (DefEq.comm_unit_letUnit_l (d + e) d' hs h_s'_sub ⟨Dt'⟩ (hsh' ▸ hv)).symm
        rw [Term.subst_letUnit, Term.subst_letUnit, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_let).2.2 y (by simpa using hy) (by simp [hΔt])
        have hperm_goal : (shiftCtx d' Γs ++ (shiftCtx (d + e) Γ ++
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front (shiftCtx d' Γs) (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong : CtxValid (shiftCtx d' Γs ++ (shiftCtx (d + e) Γ ++
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))) := ctxValid_of_perm hperm_goal.symm hv
        have hv_t : CtxValid (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂)) :=
          ctxValid_drop_front hv_cong
        let Dt'' := Dt'.castCtx hΔt
        have hsz_t' : Dt''.size < n := by simpa [Dt''] using hsz_t
        have ih_t := ih Dt''.size hsz_t' d e hs ht Dt'' le_rfl hv_t
        have hcong := (DefEq.letUnit_cong d' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub : HasType chip (Θ₁' ++ shiftCtx e Δ ++ Θ₂) (Term.subst t' y t) B :=
          HasType.subst_mid ht ⟨Dt''⟩ (ctxValid_drop_front hv_t)
        have hcomm := (DefEq.comm_unit_letUnit_r (d + e) d' hs ⟨Ds'⟩ h_t'_sub
          (by simpa [List.append_assoc] using hv)).symm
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
      have hv_full : CtxValid (concatCtx fun i ↦ shiftCtx dg (Δs_full i)) :=
        ctxValid_of_perm hconcat_full_perm hv
      have hv_i₀ : CtxValid (shiftCtx (d + (e - dg)) Γ ++ (M₁ ++ shiftCtx (e - dg) Δ ++ M₂)) := by
        have h1 := ctxValid_of_concat_slot (fun i ↦ shiftCtx dg (Δs_full i)) hv_full i₀
        rw [ctxValid_shiftCtx_iff] at h1
        simpa [Δs_full] using h1
      let Ds_i₀ := (Ds' i₀).castCtx hΓi₀
      have hsz_i₀' : Ds_i₀.size < n := by simpa only [Ds_i₀, Deriv.size_castCtx] using hsz_i₀
      have ih_i₀ := ih Ds_i₀.size hsz_i₀' d (e - dg) hs ht Ds_i₀ le_rfl hv_i₀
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
        (Function.update ts i₀ (Term.subst (ts i₀) y (.letUnit s t)))
        (Function.update ts i₀ (.letUnit s (Term.subst (ts i₀) y t)))
        (fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simpa [Δs_full] using ih_i₀
          · simp only [Δs_full, Function.update_of_ne hi]; exact DefEq.refl ⟨Ds' i⟩)
        hv_full).perm hconcat_full_perm.symm
      let ts_sub := Function.update ts i₀ (Term.subst (ts i₀) y t)
      have hts_sub : ∀ i, HasType chip (Δs_sub i) (ts_sub i) (.qubit (chip.qubits g i)) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [Δs_sub, ts_sub, Function.update_self]
          exact HasType.subst_mid ht ⟨Ds_i₀⟩ (ctxValid_drop_front hv_i₀)
        · simp only [Δs_sub, ts_sub, Function.update_of_ne hi]; exact ⟨Ds' i⟩
      have hcomm := (DefEq.comm_unit_gate g i₀ Γ Δs_sub s ts_sub (d + e) hs hts_sub
        (by rw [hconcat_sub]; exact hv)).symm
      rw [hconcat_sub] at hcomm
      have hupd_eq : Function.update ts_sub i₀ (.letUnit s (ts_sub i₀)) =
          Function.update ts i₀ (.letUnit s (Term.subst (ts i₀) y t)) := by
        simp [ts_sub]
      rw [hupd_eq] at hcomm
      rw [Term.subst_gate, Term.subst_gate, hts_eq (.letUnit s t), hts_eq t]
      exact hcong.trans hcomm
    | @pair Γs Δt s' t' As Bt Ds' Dt' hv_pair =>
      have hsz_s : Ds'.size < n := by simp at hsz; omega
      have hsz_t : Dt'.size < n := by simp at hsz; omega
      rcases split_append_entry hctx.symm with ⟨Γ₂, rfl, rfl⟩ | ⟨Θ₁', rfl, rfl⟩
      · have hy_not_t : y ∉ Term.fvSet t' := by
          rw [Dt'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          exact (ctxValid_append_iff.mp hv_pair).2.2 y (by simp)
        have hv_s : CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Γ₂)) :=
          ctxValid_drop_back (by simpa only [← List.append_assoc] using hv)
        have ih_s := ih Ds'.size hsz_s d e hs ht Ds' le_rfl hv_s
        have hcong : DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ (Γ₂ ++ Δt)))
            (.pair (Term.subst s' y (.letUnit s t)) t')
            (.pair (.letUnit s (Term.subst s' y t)) t') (.tensor As Bt) := by
          simpa [List.append_assoc] using
            DefEq.pair_cong ih_s (DefEq.refl ⟨Dt'⟩) (by simpa [List.append_assoc] using hv)
        have h_s'_sub := HasType.subst_mid ht ⟨Ds'⟩ (ctxValid_drop_front hv_s)
        have hcomm := (DefEq.comm_unit_pair_l (d + e) hs h_s'_sub ⟨Dt'⟩
          (by simpa [List.append_assoc] using hv)).symm
        rw [Term.subst_pair, Term.subst_pair, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_pair).2.2 y hy (by simp)
        have hperm_goal : (Γs ++ (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))).Perm
            (shiftCtx (d + e) Γ ++ (Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          simpa [List.append_assoc] using
            perm_pull_front Γs (shiftCtx (d + e) Γ) Θ₁' (shiftCtx e Δ ++ Θ₂)
        have hv_cong := ctxValid_of_perm hperm_goal.symm hv
        have hv_t := ctxValid_drop_front hv_cong
        have ih_t := ih Dt'.size hsz_t d e hs ht Dt' le_rfl hv_t
        have hcong := (DefEq.pair_cong (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := HasType.subst_mid ht ⟨Dt'⟩ (ctxValid_drop_front hv_t)
        have hcomm := (DefEq.comm_unit_pair_r (d + e) hs ⟨Ds'⟩ h_t'_sub
          (by simpa [List.append_assoc] using hv)).symm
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
          have hy_not_Δt : y ∉ ctxVars Δt :=
            (ctxValid_append_iff.mp hv_lp).2.2 y (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | rfl | hyΔt
          · exact hx' hyt
          · exact hy' hyt
          · exact hy_not_Δt hyΔt
        have hsh_sub : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂))
            ++ Δt = shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++
              (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : d' + (d + (e - d')) = d + e := by omega
          have h2 : d' + (e - d') = e := by omega
          rw [h1, h2]
        have hv_sub : CtxValid (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂)) :=
          (ctxValid_shiftCtx_iff d' _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - d') hs ht Ds' le_rfl hv_sub
        have hcong := DefEq.mkLetPair_cong d' hx'y' ih_s (DefEq.refl ⟨Dt'⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := HasType.subst_mid ht ⟨Ds'⟩ (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d + e) Γ ++
            shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ (shiftCtx d' L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h2 : d' + (e - d') = e := by omega
          rw [h2]
        have hcomm := (DefEq.comm_unit_letPair_l (d + e) d' x' y' hx'y' hs h_s'_sub ⟨Dt'⟩
          (hsh' ▸ hv)).symm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        rw [← Term.mkLetPair_open2 hx'y' hx' hy', ← Term.mkLetPair_open2 hx'y' hx' hy']
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_lp).2.2 y (by simpa using hy) (by simp [hΔt])
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {y} ∪
            ctxVarSet (shiftCtx (d + e) Γ ++ (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂))
        rcases rename_letPair_body hx'y' hx' hy' hx'Δ hy'Δ Dt' avoid with
          ⟨x'', y'', hx''y'', hx''_av, hy''_av, hx''_t, hy''_t, _, _, Dt_ren, hsz_ren⟩
        have hx''_ne_y : x'' ≠ y := fun h ↦ hx''_av (by simp [avoid, h])
        have hy''_ne_y : y'' ≠ y := fun h ↦ hy''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        have hy''_Γ : y'' ∉ ctxVars Γ := fun h ↦ hy''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', d', A') :: (y'', d', B') :: Θ₁') ++ (y, e, A) :: Θ₂)
            (Term.open2 t' (.fvar x'') (.fvar y'')) B :=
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
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hy''_sub : y'' ∉ ctxVars (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
          intro h; apply hy''_av
          have hmem : y'' ∈ ctxVars (shiftCtx (d + e) Γ ++
              (shiftCtx d' Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂)) := by
            rw [ctxVars_append] at h ⊢
            rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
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
        have ih_t := (ih Dt_mid.size hsz_mid d e hs ht Dt_mid le_rfl hv_body).perm hperm_body
        have hcong := (DefEq.mkLetPair_cong d' hx''y'' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm
          hperm_goal
        have h_t'_sub : HasType chip ((x'', d', A') :: (y'', d', B') ::
            (Θ₁' ++ shiftCtx e Δ ++ Θ₂))
            (Term.subst (Term.open2 t' (.fvar x'') (.fvar y'')) y t) B :=
          HasType.subst_mid ht ⟨Dt_mid⟩ (by
            have hv1 := ctxValid_drop_front hv_sub
            have hx1 := (notMem_ctxVars_of_sub hx''_sub).2
            have hy1 := (notMem_ctxVars_of_sub hy''_sub).2
            simp only [List.cons_append]
            rw [ctxValid_cons_iff, ctxValid_cons_iff]
            exact ⟨by simpa [ctxVars_cons, hx''y''] using hx1, hy1, hv1⟩)
        have hcomm := (DefEq.comm_unit_letPair_r (d + e) d' x'' y'' hx''y'' hs ⟨Ds'⟩ h_t'_sub
          hx''_Γ hy''_Γ (by simpa [List.append_assoc] using hv)).symm
        have hopen1 : Term.subst (Term.open2 t' (.fvar x'') (.fvar y'')) y (.letUnit s t) =
            Term.open2 (Term.subst t' y (.letUnit s t)) (.fvar x'') (.fvar y'') :=
          Term.subst_open2_var hx''_ne_y.symm hy''_ne_y.symm hlc_lt
        have hopen2 : Term.subst (Term.open2 t' (.fvar x'') (.fvar y'')) y t =
            Term.open2 (Term.subst t' y t) (.fvar x'') (.fvar y'') :=
          Term.subst_open2_var hx''_ne_y.symm hy''_ne_y.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' y (.letUnit s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            simp only [Term.fvSet_letUnit, Finset.mem_union, not_or, hs.fvSet_eq_ctxVarSet,
              ht.fvSet_eq_ctxVarSet]
            exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), fun h ↦ hx''_av (by simp [avoid, h])⟩)
        have hy''_sub1 : y'' ∉ Term.fvSet (Term.subst t' y (.letUnit s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t) (by
            simp only [Term.fvSet_letUnit, Finset.mem_union, not_or, hs.fvSet_eq_ctxVarSet,
              ht.fvSet_eq_ctxVarSet]
            exact ⟨fun h ↦ hy''_av (by simp [avoid, h]), fun h ↦ hy''_av (by simp [avoid, h])⟩)
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t)
            (by rw [ht.fvSet_eq_ctxVarSet]; exact fun h ↦ hx''_av (by simp [avoid, h]))
        have hy''_sub2 : y'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hy''_t)
            (by rw [ht.fvSet_eq_ctxVarSet]; exact fun h ↦ hy''_av (by simp [avoid, h]))
        rw [hopen1, hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub1 hy''_sub1] at hcong
        rw [hopen2, Term.mkLetPair_open2 hx''y'' hx''_sub2 hy''_sub2] at hcomm
        rw [Term.subst_letPair, Term.subst_letPair, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)
    | @box Γ' t' A' d' Dt' =>
      have hsz' : Dt'.size < n := by simp at hsz; omega
      rcases split_shiftCtx hctx.symm with ⟨L₁, L₂, rfl, rfl, rfl⟩
      have hsh : shiftCtx d' (shiftCtx (d + (e - d')) Γ ++ (L₁ ++ shiftCtx (e - d') Δ ++ L₂)) =
          shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (d + (e - d')) = d + e := by omega
        have h2 : d' + (e - d') = e := by omega
        rw [h1, h2]
      have hv_sub := (ctxValid_shiftCtx_iff d' _).mp (hsh ▸ hv)
      have ih_t := ih Dt'.size hsz' d (e - d') hs ht Dt' le_rfl hv_sub
      have hcong := DefEq.box_cong d' ih_t
      have h_t'_sub := HasType.subst_mid ht ⟨Dt'⟩ (ctxValid_drop_front hv_sub)
      have hsh' : shiftCtx (d' + (d + (e - d'))) Γ ++
          shiftCtx d' (L₁ ++ shiftCtx (e - d') Δ ++ L₂) =
          shiftCtx (d + e) Γ ++ (shiftCtx d' L₁ ++ shiftCtx e Δ ++ shiftCtx d' L₂) := by
        simp only [shiftCtx_append, shiftCtx_add]
        have h1 : d' + (d + (e - d')) = d + e := by omega
        have h2 : d' + (e - d') = e := by omega
        rw [h1, h2]
      have hcomm := (DefEq.comm_unit_box (d + (e - d')) d' hs h_t'_sub (hsh' ▸ hv)).symm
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
          have hy_not_Δt : y ∉ ctxVars Δt :=
            (ctxValid_append_iff.mp hv_lb).2.2 y (by rw [hΓs]; simp)
          simp only [ctxVars_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hyΔt
          · exact hx' hyt
          · exact hy_not_Δt hyΔt
        have hsh_sub : shiftCtx (e' - d') (shiftCtx (d + (e - (e' - d'))) Γ ++
            (L₁ ++ shiftCtx (e - (e' - d')) Δ ++ L₂)) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx e Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h1 : e' - d' + (d + (e - (e' - d'))) = d + e := by omega
          have h2 : e' - d' + (e - (e' - d')) = e := by omega
          rw [h1, h2]
        have hv_sub := (ctxValid_shiftCtx_iff (e' - d') _).mp (ctxValid_drop_back (hsh_sub ▸ hv))
        have ih_s := ih Ds'.size hsz_s d (e - (e' - d')) hs ht Ds' le_rfl hv_sub
        have hcong := DefEq.mkLetBox_cong d' e' ih_s (DefEq.refl ⟨Dt'⟩) (hsh_sub.symm ▸ hv)
        have h_s'_sub := HasType.subst_mid ht ⟨Ds'⟩ (ctxValid_drop_front hv_sub)
        have hsh' : shiftCtx (d + e) Γ ++
            shiftCtx (e' - d') (L₁ ++ shiftCtx (e - (e' - d')) Δ ++ L₂) ++ Δt =
            shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') L₁ ++ shiftCtx e Δ ++
              (shiftCtx (e' - d') L₂ ++ Δt)) := by
          simp only [shiftCtx_append, shiftCtx_add, List.append_assoc]
          have h2 : e' - d' + (e - (e' - d')) = e := by omega
          rw [h2]
        have hcomm := (DefEq.comm_unit_letBox_l (d + e) d' e' x' hs h_s'_sub ⟨Dt'⟩
          (hsh' ▸ hv)).symm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hy_not_t,
          Term.subst_eq_of_notMem hy_not_t]
        rw [← Term.mkLetBox_open1 hx', ← Term.mkLetBox_open1 hx']
        exact (hsh_sub ▸ hcong).trans (hsh' ▸ hcomm)
      · have hy_not_s : y ∉ Term.fvSet s' := by
          rw [Ds'.fvSet_eq_ctxVarSet, mem_ctxVarSet_iff]
          intro hy; exact (ctxValid_append_iff.mp hv_lb).2.2 y (by simpa using hy) (by simp [hΔt])
        let avoid : Finset Var :=
          ctxVarSet Γ ∪ ctxVarSet Δ ∪ {y} ∪
            ctxVarSet (shiftCtx (d + e) Γ ++ (shiftCtx (e' - d') Γs ++ Θ₁' ++ shiftCtx e Δ ++ Θ₂))
        rcases rename_letBox_body hx' hx'Δ Dt' avoid with
          ⟨x'', hx''_av, hx''_t, _, Dt_ren, hsz_ren⟩
        have hx''_ne_y : x'' ≠ y := fun h ↦ hx''_av (by simp [avoid, h])
        have hx''_Γ : x'' ∉ ctxVars Γ := fun h ↦ hx''_av (by simp [avoid, mem_ctxVarSet_iff.mpr h])
        let Dt_mid : Deriv chip (((x'', e', A') :: Θ₁') ++ (y, e, A) :: Θ₂)
            (Term.open1 t' (.fvar x'')) B :=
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
            · exact List.mem_append_right _ (by simp [ctxVars_append] at h2 ⊢; tauto)
          exact Finset.mem_union_right _ (mem_ctxVarSet_iff.mpr hmem)
        have hperm_body : (shiftCtx (d + e) Γ ++ (((x'', e', A') :: Θ₁') ++
            shiftCtx e Δ ++ Θ₂)).Perm
            ((x'', e', A') :: (shiftCtx (d + e) Γ ++ (Θ₁' ++ shiftCtx e Δ ++ Θ₂))) := by
          simp [List.append_assoc]
        have hv_body := ctxValid_of_perm hperm_body.symm (ctxValid_cons_iff.mpr ⟨hx''_sub, hv_sub⟩)
        have ih_t := (ih Dt_mid.size hsz_mid d e hs ht Dt_mid le_rfl hv_body).perm hperm_body
        have hcong := (DefEq.mkLetBox_cong d' e' (DefEq.refl ⟨Ds'⟩) ih_t hv_cong).perm hperm_goal
        have h_t'_sub := HasType.subst_mid ht ⟨Dt_mid⟩ (by
          simp only [List.cons_append]
          exact ctxValid_cons_iff.mpr
            ⟨(notMem_ctxVars_of_sub hx''_sub).2, ctxValid_drop_front hv_sub⟩)
        have hcomm := (DefEq.comm_unit_letBox_r (d + e) d' e' x'' hs ⟨Ds'⟩ h_t'_sub hx''_Γ
          (by simpa [List.append_assoc] using hv)).symm
        have hopen1 : Term.subst (Term.open1 t' (.fvar x'')) y (.letUnit s t) =
            Term.open1 (Term.subst t' y (.letUnit s t)) (.fvar x'') :=
          Term.subst_open1_var hx''_ne_y.symm hlc_lt
        have hopen2 : Term.subst (Term.open1 t' (.fvar x'')) y t =
            Term.open1 (Term.subst t' y t) (.fvar x'') :=
          Term.subst_open1_var hx''_ne_y.symm ht.lc
        have hx''_sub1 : x'' ∉ Term.fvSet (Term.subst t' y (.letUnit s t)) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t) (by
            simp only [Term.fvSet_letUnit, Finset.mem_union, not_or, hs.fvSet_eq_ctxVarSet,
              ht.fvSet_eq_ctxVarSet]
            exact ⟨fun h ↦ hx''_av (by simp [avoid, h]), fun h ↦ hx''_av (by simp [avoid, h])⟩)
        have hx''_sub2 : x'' ∉ Term.fvSet (Term.subst t' y t) :=
          Term.notMem_fvSet_subst (fun _ ↦ hx''_t)
            (by rw [ht.fvSet_eq_ctxVarSet]; exact fun h ↦ hx''_av (by simp [avoid, h]))
        rw [hopen1, hopen2, Term.mkLetBox_open1 hx''_sub1] at hcong
        rw [hopen2, Term.mkLetBox_open1 hx''_sub2] at hcomm
        rw [Term.subst_letBox, Term.subst_letBox, Term.subst_eq_of_notMem hy_not_s,
          Term.subst_eq_of_notMem hy_not_s]
        exact hcong.trans (by simpa [List.append_assoc] using hcomm)

/-- Generalized Proposition 5 (rule 1, middle-context form): commuting substitution for `let *`. -/
theorem subst_letUnit_mid {Γ Δ Θ₁ Θ₂ : Ctx chip} {s t u : Term chip} {A B : Ty chip}
    {y : Var} (d e : ℤ) (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hu : HasType chip (Θ₁ ++ (y, e, A) :: Θ₂) u B)
    (hv : CtxValid (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))) :
    DefEq chip (shiftCtx (d + e) Γ ++ (Θ₁ ++ shiftCtx e Δ ++ Θ₂))
      (Term.subst u y (.letUnit s t)) (.letUnit s (Term.subst u y t)) B :=
  hu.elim fun Du ↦ subst_letUnit_mid_aux Du.size d e hs ht Du le_rfl hv

/-- Proposition 5, rule 1 (`main.tex:300-308`, with the corrected second premise `Δ ⊢ t : A`
instead of `x :^d 1, Δ ⊢ t : A`). -/
theorem subst_letUnit {Γ Δ Θ : Ctx chip} {s t u : Term chip} {A B : Ty chip}
    {y : Var} (d e : ℤ) (hs : HasType chip Γ s .unit) (ht : HasType chip Δ t A)
    (hu : HasType chip ((y, e, A) :: Θ) u B)
    (hv : CtxValid (shiftCtx (d + e) Γ ++ shiftCtx e Δ ++ Θ)) :
    DefEq chip (shiftCtx (d + e) Γ ++ shiftCtx e Δ ++ Θ)
      (Term.subst u y (.letUnit s t)) (.letUnit s (Term.subst u y t)) B := by
  simpa [List.append_assoc] using
    subst_letUnit_mid (Θ₁ := []) d e hs ht hu (by simpa [List.append_assoc] using hv)

end DefEq

end Papers.arxiv_2510_03130
