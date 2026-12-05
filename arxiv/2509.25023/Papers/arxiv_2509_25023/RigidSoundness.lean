module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.RigidRules

/-!
# Rigid Variadic Nominal Anti-Unification (`VNAU_R`): General Soundness

This module formalizes single-step invariant preservation (`vnaur_step_invariant_and_theta`) and
general soundness (`vnaur_soundness`) for the `VNAU_R` calculus of Section 5 of Baumgartner and
Kutsia (`arXiv:2509.25023`). Rigid alignment soundness (`vnaur_rigid_soundness`, Definition 3)
lives in `Papers.arxiv_2509_25023.RigidAlignedSoundness`.

## Main results

- `vnaur_step_invariant_and_theta`: single-step preservation of `StateInv` and reconstruction.
- `vnaur_soundness`: every `VNAU_R` derivation produces an `A`-based generalization.
-/

public section

namespace Papers.arxiv_2509_25023

section VNAURSoundness

variable {Atom Func IVar HVar : Type*}

private theorem varsHedge_apply_subset' [DecidableEq IVar] [DecidableEq HVar]
    {θ : Subst Atom Func IVar HVar} {V V' : Finset (Var IVar HVar)}
    (hmap : ∀ v, v ∈ V → varsHedge (θ.applyVar v) ⊆ V') :
    ∀ u : Hedge Atom Func IVar HVar,
      varsHedge u ⊆ V → varsHedge (θ.applyHedge u) ⊆ V' := by
  have hall :
      (∀ t : Term Atom Func IVar HVar, varsTerm t ⊆ V → varsTerm (θ.applyTerm t) ⊆ V') ∧
      (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
        varsElem r ⊆ V → varsHedge (θ.applyElem r) ⊆ V') ∧
      (∀ s : Hedge Atom Func IVar HVar,
        varsHedge s ⊆ V → varsHedge (θ.applyHedge s) ⊆ V') := by
    refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro π x hx; simpa using hmap (.ivar x) (hx (by simp))
    · intro a t ih h; rw [varsTerm_abs] at h; rw [Subst.applyTerm_abs, varsTerm_abs]; exact ih h
    · intro f s ih h; rw [varsTerm_app] at h; rw [Subst.applyTerm_app, varsTerm_app]; exact ih h
    · intro π X hX; simpa using hmap (.hvar X) (hX (by simp))
    · intro t ih ht; rw [varsElem_term] at ht; simpa using ih ht
    · intro _; simp
    · intro r s ihr ihs hrs
      simp only [varsHedge_cons, Finset.union_subset_iff] at hrs
      simp only [Subst.applyHedge_cons, varsHedge_append, Finset.union_subset_iff]
      exact ⟨ihr hrs.1, ihs hrs.2⟩
  exact hall.2.2

private theorem notMem_comp_dom' {σ θ : Subst Atom Func IVar HVar} {v : Var IVar HVar}
    (hσ : v ∉ σ.dom) (hθ : v ∉ θ.dom) : v ∉ (σ.comp θ).dom := by
  have h1 := Subst.applyVar_eq_of_notMem_dom hσ
  have h2 := Subst.applyVar_eq_of_notMem_dom hθ
  cases v with
  | ivar x =>
    rw [Subst.mem_dom_ivar]; push Not
    simp only [Subst.applyVar_ivar, Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq,
      and_true] at h1 h2
    simp [h1, h2]
  | hvar X =>
    rw [Subst.mem_dom_hvar]; push Not
    simp only [Subst.applyVar_hvar, Hedge.ofVar_hvar] at h1 h2
    simp [h1, h2]

/-- Single-step invariant preservation and incremental reconstruction for `VNAU_R`. -/
public theorem vnaur_step_invariant_and_theta [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ : FreshCtx Atom IVar HVar} {st st' : State Atom Func IVar HVar}
    (hinv : StateInv A Δ st) (hstep : VNAURStep A R Δ st st') :
    StateInv A Δ st' ∧
      ∃ θ : Subst Atom Func IVar HVar,
        st'.subst = st.subst.comp θ ∧
        (∀ v ∈ st.allAUPs.image AUP.var,
          varsHedge (θ.applyVar v) ⊆ st'.allAUPs.image AUP.var) ∧
        (∀ v ∈ st.allAUPs.image AUP.var,
          AlphaEqHedge Δ ((sigmaL st'.allAUPs).applyHedge (θ.applyVar v))
            ((sigmaL st.allAUPs).applyVar v) ∧
          AlphaEqHedge Δ ((sigmaR st'.allAUPs).applyHedge (θ.applyVar v))
            ((sigmaR st.allAUPs).applyVar v)) := by
  classical
  cases hstep with
  | triT hmem => exact vnau_step_invariant_and_theta hinv (VNAUStep.triT hmem)
  | triH hmem => exact vnau_step_invariant_and_theta hinv (VNAUStep.triH hmem)
  | decT hmem hfresh hY => exact vnau_step_invariant_and_theta hinv (VNAUStep.decT hmem hfresh hY)
  | absT hmem hcA hfc₁ hfc₂ hfresh hy =>
    exact vnau_step_invariant_and_theta hinv (VNAUStep.absT hmem hcA hfc₁ hfc₂ hfresh hy)
  | solT hmem hcond hS' => exact vnau_step_invariant_and_theta hinv (VNAUStep.solT hmem hcond hS')
  | mer h₁ h₂ hsort hπA hl hr =>
    exact vnau_step_invariant_and_theta hinv (VNAUStep.mer h₁ h₂ hsort hπA hl hr)
  | narT hmem hfresh hx =>
    exact vnau_step_invariant_and_theta hinv (VNAUStep.narT hmem hfresh hx)
  | @solR P₀ S S' Γ σ X s q hmem _ hS' =>
    exact solStep_invariant_and_theta (e₀ := ⟨.hvar X, s, q⟩) hmem hS' hinv
  | @decR P₀ S Γ σ X s q al Ys P' hmem _ hal _ hlen hnodup hfresh hP' =>
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, s, q⟩
    let st0 : State Atom Func IVar HVar := ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
    let news := decRAUPs Ys al s q
    let θ : Subst Atom Func IVar HVar := Subst.singleHVar X (Ys.map (HedgeElem.hvar 1))
    let st1 : State Atom Func IVar HVar := ⟨P', S, Γ, σ.comp θ⟩
    have hval := isAlignment_iff.mp (R.valid (hseq s) (hseq q) al hal)
    have hbnd : ∀ p ∈ al, p.1 < s.length ∧ p.2 < q.length := fun p hp ↦ by
      rcases hval.2.2 p hp with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    have hflat_s : (alignPieces al s q).flatMap Prod.fst = s :=
      alignPieces_flatMap_fst al s q hval.1 (fun p hp ↦ (hbnd p hp).1)
    have hflat_q : (alignPieces al s q).flatMap Prod.snd = q :=
      alignPieces_flatMap_snd al s q hval.2.1 (fun p hp ↦ (hbnd p hp).2)
    have he₀P : e₀ ∈ st0.P := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.allAUPs := State.mem_allAUPs_iff.mpr (Or.inl he₀P)
    have hY_not_old : ∀ Y ∈ Ys, ∀ e ∈ st0.allAUPs, Var.hvar Y ∉ e.vars := fun Y hY e he hm ↦
      hfresh Y hY (mem_usedVars_of_mem_union he hm)
    have hY_ne_old : ∀ Y ∈ Ys, ∀ e ∈ st0.allAUPs, e.var ≠ .hvar Y := fun Y hY e he heq ↦
      hY_not_old Y hY e he (heq ▸ AUP.var_mem_vars e)
    have hnews_len : news.length = 2 * al.length + 1 := decRAUPs_length hlen
    have hnews_var : ∀ a ∈ news, ∃ Y ∈ Ys, a.var = .hvar Y := fun a ha ↦ by
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      have hk' : k < 2 * al.length + 1 := by omega
      have hget := decRAUPs_getElem (s := s) (q := q) hlen k hk'
      exact ⟨Ys[k]'(by omega), List.getElem_mem (by omega), by simp [news, hget]⟩
    have hnews_sub : ∀ a ∈ news,
        atomsHedge a.lhs ⊆ atomsHedge s ∧ atomsHedge a.rhs ⊆ atomsHedge q ∧
        varsHedge a.lhs ⊆ varsHedge s ∧ varsHedge a.rhs ⊆ varsHedge q := by
      intro a ha
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      have hk' : k < 2 * al.length + 1 := by omega
      have hkp : k < (alignPieces al s q).length := by rw [alignPieces_length]; exact hk'
      have hmemL : ∀ r ∈ (alignPieces al s q)[k].1, r ∈ s := fun r hr ↦ by
        rw [← hflat_s]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hkp, hr⟩
      have hmemR : ∀ r ∈ (alignPieces al s q)[k].2, r ∈ q := fun r hr ↦ by
        rw [← hflat_q]; exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hkp, hr⟩
      have hat_sub : ∀ (h₁ h₂ : Hedge Atom Func IVar HVar), (∀ r ∈ h₁, r ∈ h₂) →
          atomsHedge h₁ ⊆ atomsHedge h₂ ∧ varsHedge h₁ ⊆ varsHedge h₂ := by
        intro h₁ h₂ hsub
        induction h₁ with
        | nil => simp
        | cons r rest ih =>
          have h1 := ih (fun r' hr' ↦ hsub r' (List.mem_cons_of_mem _ hr'))
          have hr2 : r ∈ h₂ := hsub r (List.mem_cons_self ..)
          have hmem_av : atomsElem r ⊆ atomsHedge h₂ ∧ varsElem r ⊆ varsHedge h₂ := by
            clear h1 ih hsub
            induction h₂ with
            | nil => cases hr2
            | cons u us ihu =>
              rcases List.mem_cons.mp hr2 with rfl | hu
              · exact ⟨fun x hx ↦ by simp [hx], fun x hx ↦ by simp [hx]⟩
              · exact ⟨fun x hx ↦ by simp [(ihu hu).1 hx], fun x hx ↦ by simp [(ihu hu).2 hx]⟩
          rw [atomsHedge_cons, varsHedge_cons]
          exact ⟨Finset.union_subset hmem_av.1 h1.1, Finset.union_subset hmem_av.2 h1.2⟩
      have hL := hat_sub _ s hmemL
      have hR := hat_sub _ q hmemR
      have hget := decRAUPs_getElem (s := s) (q := q) hlen k hk'
      simpa [news, hget] using ⟨hL.1, hR.1, hL.2, hR.2⟩
    have hcase : ∀ a ∈ st1.allAUPs, a ∈ news ∨ (a ∈ st0.allAUPs ∧ a ≠ e₀) := by
      intro a ha
      rcases State.mem_allAUPs_iff.mp ha with hP | hS
      · rcases (hP' a).mp hP with hP₀ | hN
        · refine Or.inr ⟨State.mem_allAUPs_iff.mpr
              (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP₀)),
            fun heq ↦ hmem (show e₀ ∈ P₀ from heq ▸ hP₀)⟩
        · exact Or.inl hN
      · refine Or.inr ⟨State.mem_allAUPs_iff.mpr (Or.inr hS), fun heq ↦
          hinv.disjointPS e₀ he₀P a hS (congrArg AUP.var heq.symm)⟩
    have huniq_news : ∀ a₁ ∈ news, ∀ a₂ ∈ news, a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases List.getElem_of_mem ha₁ with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem ha₂ with ⟨j, hj, rfl⟩
      have hi' : i < 2 * al.length + 1 := by omega
      have hj' : j < 2 * al.length + 1 := by omega
      have hgi := decRAUPs_getElem (s := s) (q := q) hlen i hi'
      have hgj := decRAUPs_getElem (s := s) (q := q) hlen j hj'
      have hYeq : Ys[i]'(by omega) = Ys[j]'(by omega) := by simpa [news, hgi, hgj] using hv
      have hij : i = j := (List.Nodup.getElem_inj_iff hnodup).mp hYeq
      subst hij; rfl
    have huniq1 : ∀ a₁ ∈ st1.allAUPs, ∀ a₂ ∈ st1.allAUPs, a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with h1 | ⟨h1, _⟩ <;> rcases hcase a₂ ha₂ with h2 | ⟨h2, _⟩
      · exact huniq_news a₁ h1 a₂ h2 hv
      · rcases hnews_var a₁ h1 with ⟨Y, hY, hv1⟩
        exact (hY_ne_old Y hY a₂ h2 (hv.symm.trans hv1)).elim
      · rcases hnews_var a₂ h2 with ⟨Y, hY, hv2⟩
        exact (hY_ne_old Y hY a₁ h1 (hv.trans hv2)).elim
      · exact hinv.uniqueVars a₁ h1 a₂ h2 hv
    have hws1 : ∀ a ∈ st1.allAUPs, a.IsWellSorted := by
      intro a ha
      rcases hcase a ha with hN | ⟨hOld, _⟩
      · rcases hnews_var a hN with ⟨Y, _, hv⟩
        rw [AUP.isWellSorted_iff]; intro x hx; rw [hv] at hx; cases hx
      · exact (State.mem_allAUPs_iff.mp hOld).elim (hinv.wellSortedP a) (hinv.wellSortedS a)
    have hws0 : ∀ a ∈ st0.allAUPs, a.IsWellSorted := fun a ha ↦
      (State.mem_allAUPs_iff.mp ha).elim (hinv.wellSortedP a) (hinv.wellSortedS a)
    have hkeep : ∀ e ∈ st0.allAUPs, e ≠ e₀ → e ∈ st1.allAUPs := by
      intro e he hne
      rcases State.mem_allAUPs_iff.mp he with hP | hS
      · simp only [st0, Finset.mem_cons] at hP
        rcases hP with rfl | hP₀
        · exact (hne rfl).elim
        · exact State.mem_allAUPs_iff.mpr (Or.inl ((hP' e).mpr (Or.inl hP₀)))
      · exact State.mem_allAUPs_iff.mpr (Or.inr hS)
    have hS_sub : ∀ e ∈ S, e ∈ st1.allAUPs := fun e he ↦ State.mem_allAUPs_iff.mpr (Or.inr he)
    have hinv1 : StateInv A Δ st1 :=
      { basedOnP := fun e he ↦ by
          rcases (hP' e).mp he with hP₀ | hN
          · exact hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) hP₀)
          · have hb0 := AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)
            have hs := hnews_sub e hN
            exact AUP.isBasedOn_iff.mpr ⟨hs.1.trans hb0.1, hs.2.1.trans hb0.2⟩
        basedOnS := hinv.basedOnS
        basedOnCtx := hinv.basedOnCtx
        basedOnSubst := Subst.isBasedOn_comp hinv.basedOnSubst (Subst.isBasedOn_singleHVar (by
          have hat : ∀ ys : List HVar, atomsHedge
              (ys.map (HedgeElem.hvar (Atom := Atom) (α := Term Atom Func IVar HVar) 1)) = ∅ := by
            intro ys
            induction ys with | nil => simp | cons _ _ ih => simp [ih]
          simp [hat Ys]))
        wellSortedP := fun e he ↦ hws1 e (State.mem_allAUPs_iff.mpr (Or.inl he))
        wellSortedS := hinv.wellSortedS
        uniqueVars := huniq1
        disjointPS := fun a₁ h₁ a₂ h₂ ↦ by
          rcases (hP' a₁).mp h₁ with hP₀ | hN
          · exact hinv.disjointPS a₁ (Finset.mem_cons_of_mem (hb := hmem) hP₀) a₂ h₂
          · rcases hnews_var a₁ hN with ⟨Y, hY, hv⟩
            rw [hv]; exact (hY_ne_old Y hY a₂ (State.mem_allAUPs_iff.mpr (Or.inr h₂))).symm
        disjointDom := fun e he ↦ notMem_comp_dom'
          (by rcases hcase e he with hN | ⟨hOld, _⟩
              · rcases hnews_var e hN with ⟨Y, hY, hv⟩
                rw [hv]
                exact fun hd ↦ hfresh Y hY (State.mem_usedVars_of_mem_dom (st := st0) hd)
              · exact hinv.disjointDom e hOld)
          (fun hd ↦ by
            have hEq : e.var = .hvar X := by
              cases hv : e.var with
              | ivar z => rw [hv, Subst.mem_dom_ivar] at hd; simp [θ] at hd
              | hvar Z =>
                rw [hv, Subst.mem_dom_hvar] at hd
                by_contra hneX
                have hZX : Z ≠ X := fun h ↦ hneX (congrArg Var.hvar h)
                simp [θ, hZX] at hd
            rcases hcase e he with hN | ⟨hOld, hne0⟩
            · rcases hnews_var e hN with ⟨Y, hY, hv⟩
              exact hY_ne_old Y hY e₀ he₀U (hEq.symm.trans hv)
            · exact hne0 (hinv.uniqueVars e hOld e₀ he₀U hEq))
        disjointTermVars := fun a₁ ha₁ a₂ ha₂ ↦ by
          rcases hcase a₁ ha₁ with h1 | ⟨h1, _⟩ <;> rcases hcase a₂ ha₂ with h2 | ⟨h2, _⟩
          · rcases hnews_var a₁ h1 with ⟨Y, hY, hv1⟩
            have hs2 := hnews_sub a₂ h2
            rw [hv1]
            exact ⟨fun h ↦ hY_not_old Y hY e₀ he₀U (AUP.mem_vars_of_lhs (hs2.2.2.1 h)),
              fun h ↦ hY_not_old Y hY e₀ he₀U (AUP.mem_vars_of_rhs (hs2.2.2.2 h))⟩
          · rcases hnews_var a₁ h1 with ⟨Y, hY, hv1⟩
            rw [hv1]
            exact ⟨fun h ↦ hY_not_old Y hY a₂ h2 (AUP.mem_vars_of_lhs h),
              fun h ↦ hY_not_old Y hY a₂ h2 (AUP.mem_vars_of_rhs h)⟩
          · have hs2 := hnews_sub a₂ h2
            have htv := hinv.disjointTermVars a₁ h1 e₀ he₀U
            exact ⟨fun h ↦ htv.1 (hs2.2.2.1 h), fun h ↦ htv.2 (hs2.2.2.2 h)⟩
          · exact hinv.disjointTermVars a₁ h1 a₂ h2
        ctxVarsInS := hinv.ctxVarsInS
        freshL := fun p hp ↦ by
          rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
          have h1 := sigmaL_applyVar_of_mem huniq1 hws1 (hS_sub e heS)
          have h0 := sigmaL_applyVar_of_mem hinv.uniqueVars hws0
            (State.mem_allAUPs_iff.mpr (Or.inr heS))
          have hf := hinv.freshL p hp
          rwa [← hv, h1, ← h0, hv]
        freshR := fun p hp ↦ by
          rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
          have h1 := sigmaR_applyVar_of_mem huniq1 hws1 (hS_sub e heS)
          have h0 := sigmaR_applyVar_of_mem hinv.uniqueVars hws0
            (State.mem_allAUPs_iff.mpr (Or.inr heS))
          have hf := hinv.freshR p hp
          rwa [← hv, h1, ← h0, hv] }
    have hvars_θ : ∀ v ∈ st0.allAUPs.image AUP.var,
        varsHedge (θ.applyVar v) ⊆ st1.allAUPs.image AUP.var := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he0, rfl⟩
      by_cases heq : e = e₀
      · subst heq
        intro w hw
        simp only [e₀, θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte] at hw
        have hmemY : ∃ Y ∈ Ys, w = .hvar Y := by
          have haux : ∀ (ys : List HVar),
              w ∈ varsHedge
                (ys.map (HedgeElem.hvar (Atom := Atom) (α := Term Atom Func IVar HVar) 1)) →
              ∃ Y ∈ ys, w = .hvar Y := by
            intro ys
            induction ys with
            | nil => intro h; simp at h
            | cons Y rest ih =>
              intro h
              simp only [List.map_cons, varsHedge_cons, varsElem_hvar, Finset.mem_union,
                Finset.mem_singleton] at h
              rcases h with rfl | htl
              · exact ⟨Y, List.mem_cons_self .., rfl⟩
              · rcases ih htl with ⟨Y', hY', rfl⟩
                exact ⟨Y', List.mem_cons_of_mem _ hY', rfl⟩
          exact haux Ys hw
        rcases hmemY with ⟨Y, hY, rfl⟩
        rcases List.getElem_of_mem hY with ⟨k, hk, rfl⟩
        have hk' : k < 2 * al.length + 1 := by omega
        have hkn : k < news.length := by omega
        have hmem_n : news[k] ∈ st1.allAUPs :=
          State.mem_allAUPs_iff.mpr (Or.inl ((hP' _).mpr (Or.inr (List.getElem_mem hkn))))
        have hget := decRAUPs_getElem (s := s) (q := q) hlen k hk'
        exact Finset.mem_image.mpr ⟨news[k], hmem_n, by simp [news, hget]⟩
      · have hvne : e.var ≠ .hvar X := fun h ↦ heq (hinv.uniqueVars e he0 e₀ he₀U h)
        have hθv : θ.applyVar e.var = Hedge.ofVar 1 e.var := by
          cases hv : e.var with
          | ivar x => simp [θ]
          | hvar Z =>
            have hZX : Z ≠ X := fun h ↦ hvne (hv.trans (congrArg Var.hvar h))
            simp [θ, hZX]
        rw [hθv]
        intro w hw
        have hwe : w = e.var := by cases hv : e.var <;> simpa [hv] using hw
        subst hwe
        exact Finset.mem_image.mpr ⟨e, hkeep e he0 heq, rfl⟩
    have hpt : ∀ v ∈ st0.allAUPs.image AUP.var,
        AlphaEqHedge Δ ((sigmaL st1.allAUPs).applyHedge (θ.applyVar v))
          ((sigmaL st0.allAUPs).applyVar v) ∧
        AlphaEqHedge Δ ((sigmaR st1.allAUPs).applyHedge (θ.applyVar v))
          ((sigmaR st0.allAUPs).applyVar v) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, he0, rfl⟩
      by_cases heq : e = e₀
      · subst heq
        have hL0 := sigmaL_applyVar_of_mem hinv.uniqueVars hws0 he₀U
        have hR0 := sigmaR_applyVar_of_mem hinv.uniqueVars hws0 he₀U
        rw [hL0, hR0]
        simp only [e₀, θ, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte]
        have happL : (sigmaL st1.allAUPs).applyHedge (Ys.map (HedgeElem.hvar 1)) = s := by
          rw [← hflat_s]
          have haux : ∀ (ys : List HVar)
              (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
              (hlp : ys.length = ps.length),
              (∀ k (hk : k < ys.length),
                ⟨.hvar ys[k], (ps[k]'(by omega)).1, (ps[k]'(by omega)).2⟩ ∈ st1.allAUPs) →
              (sigmaL st1.allAUPs).applyHedge (ys.map (HedgeElem.hvar 1)) =
                ps.flatMap Prod.fst := by
            intro ys
            induction ys with
            | nil =>
              intro ps hlp _
              have hnil := List.eq_nil_of_length_eq_zero hlp.symm; subst hnil; simp
            | cons Y rest ih =>
              intro ps hlp hm
              rcases ps with _ | ⟨p, prest⟩; · simp at hlp
              have h0 := sigmaL_applyVar_of_mem huniq1 hws1 (hm 0 (by simp))
              simp only [List.getElem_cons_zero, Subst.applyVar_hvar] at h0
              simp only [List.map_cons, Subst.applyHedge_cons, Subst.applyElem_hvar,
                permActHedge_one, h0, List.flatMap_cons]
              congr 1
              exact ih prest (by simpa using hlp)
                (fun k hk ↦ hm (k + 1) (Nat.add_lt_add_right hk 1))
          refine haux Ys (alignPieces al s q) (by simp [hlen]) (fun k hk ↦ ?_)
          have hk' : k < 2 * al.length + 1 := by omega
          have hkn : k < news.length := by omega
          have hmem_n := List.getElem_mem hkn
          have heq_n := decRAUPs_getElem (s := s) (q := q) hlen k hk'
          rw [← heq_n]
          exact State.mem_allAUPs_iff.mpr (Or.inl ((hP' _).mpr (Or.inr hmem_n)))
        have happR : (sigmaR st1.allAUPs).applyHedge (Ys.map (HedgeElem.hvar 1)) = q := by
          rw [← hflat_q]
          have haux : ∀ (ys : List HVar)
              (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
              (hlp : ys.length = ps.length),
              (∀ k (hk : k < ys.length),
                ⟨.hvar ys[k], (ps[k]'(by omega)).1, (ps[k]'(by omega)).2⟩ ∈ st1.allAUPs) →
              (sigmaR st1.allAUPs).applyHedge (ys.map (HedgeElem.hvar 1)) =
                ps.flatMap Prod.snd := by
            intro ys
            induction ys with
            | nil =>
              intro ps hlp _
              have hnil := List.eq_nil_of_length_eq_zero hlp.symm; subst hnil; simp
            | cons Y rest ih =>
              intro ps hlp hm
              rcases ps with _ | ⟨p, prest⟩; · simp at hlp
              have h0 := sigmaR_applyVar_of_mem huniq1 hws1 (hm 0 (by simp))
              simp only [List.getElem_cons_zero, Subst.applyVar_hvar] at h0
              simp only [List.map_cons, Subst.applyHedge_cons, Subst.applyElem_hvar,
                permActHedge_one, h0, List.flatMap_cons]
              congr 1
              exact ih prest (by simpa using hlp)
                (fun k hk ↦ hm (k + 1) (Nat.add_lt_add_right hk 1))
          refine haux Ys (alignPieces al s q) (by simp [hlen]) (fun k hk ↦ ?_)
          have hk' : k < 2 * al.length + 1 := by omega
          have hkn : k < news.length := by omega
          have hmem_n := List.getElem_mem hkn
          have heq_n := decRAUPs_getElem (s := s) (q := q) hlen k hk'
          rw [← heq_n]
          exact State.mem_allAUPs_iff.mpr (Or.inl ((hP' _).mpr (Or.inr hmem_n)))
        rw [happL, happR]
        exact ⟨alphaEqHedge_refl Δ s, alphaEqHedge_refl Δ q⟩
      · have hvne : e.var ≠ .hvar X := fun h ↦ heq (hinv.uniqueVars e he0 e₀ he₀U h)
        have hθv : θ.applyVar e.var = Hedge.ofVar 1 e.var := by
          cases hv : e.var with
          | ivar x => simp [θ]
          | hvar Z =>
            have hZX : Z ≠ X := fun h ↦ hvne (hv.trans (congrArg Var.hvar h))
            simp [θ, hZX]
        have happ1 : ∀ σ' : Subst Atom Func IVar HVar,
            σ'.applyHedge (Hedge.ofVar 1 e.var) = σ'.applyVar e.var := fun σ' ↦ by
          cases e.var <;> simp
        rw [hθv, happ1, happ1,
          sigmaL_applyVar_of_mem huniq1 hws1 (hkeep e he0 heq),
          sigmaL_applyVar_of_mem hinv.uniqueVars hws0 he0,
          sigmaR_applyVar_of_mem huniq1 hws1 (hkeep e he0 heq),
          sigmaR_applyVar_of_mem hinv.uniqueVars hws0 he0]
        exact ⟨alphaEqHedge_refl Δ _, alphaEqHedge_refl Δ _⟩
    exact ⟨hinv1, θ, rfl, hvars_θ, hpt⟩

/-- **General Soundness of `VNAU_R`** (Section 5): every `VNAU_R` derivation
`{X : l ≜ r}; ∅; ∅; id ⟹⁺ ∅; S; Γ; σ` computes an `A`-based generalization `⟨Γ, Xσ⟩` of
`⟨Δ, l⟩` and `⟨Δ, r⟩`. -/
public theorem vnaur_soundness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {X : HVar} {l r : Hedge Atom Func IVar HVar}
    {S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hderiv : VNAURDerivPlus A R Δ (State.init X l r) ⟨∅, S, Γ, σ⟩) :
    IsABasedGeneralization A ⟨Δ, l⟩ ⟨Δ, r⟩ ⟨Γ, σ.hvarMap X⟩ := by
  classical
  have hmain : ∀ st, VNAURDerivStar A R Δ (State.init X l r) st →
      StateInv A Δ st ∧
        varsHedge (st.subst.hvarMap X) ⊆ st.allAUPs.image AUP.var ∧
        AlphaEqHedge Δ ((sigmaL st.allAUPs).applyHedge (st.subst.hvarMap X)) l ∧
        AlphaEqHedge Δ ((sigmaR st.allAUPs).applyHedge (st.subst.hvarMap X)) r := by
    intro st hst
    induction hst with
    | refl =>
      have hinv0 := stateInv_init (Δ := Δ) hl hr hXl hXr
      have hws0 : ∀ e ∈ (State.init X l r).allAUPs, e.IsWellSorted :=
        fun e he ↦ (State.mem_allAUPs_iff.mp he).elim (hinv0.wellSortedP e) (hinv0.wellSortedS e)
      have hmem0 : ⟨.hvar X, l, r⟩ ∈ (State.init X l r).allAUPs :=
        State.mem_allAUPs_iff.mpr (Or.inl (by simp))
      refine ⟨hinv0, ?_, ?_, ?_⟩
      · simp only [State.init_subst, Subst.id_hvarMap, varsHedge_cons, varsElem_hvar,
          varsHedge_nil, Finset.union_empty, Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr ⟨⟨.hvar X, l, r⟩, hmem0, rfl⟩
      · have hL := sigmaL_applyVar_of_mem hinv0.uniqueVars hws0 hmem0
        simp only [Subst.applyVar_hvar] at hL
        rw [State.init_subst, Subst.id_hvarMap]
        simpa [hL] using alphaEqHedge_refl Δ l
      · have hR := sigmaR_applyVar_of_mem hinv0.uniqueVars hws0 hmem0
        simp only [Subst.applyVar_hvar] at hR
        rw [State.init_subst, Subst.id_hvarMap]
        simpa [hR] using alphaEqHedge_refl Δ r
    | @tail st₁ st₂ _ hstep ih =>
      rcases ih with ⟨hinv₁, hvars₁, heqL₁, heqR₁⟩
      rcases vnaur_step_invariant_and_theta hinv₁ hstep with ⟨hinv₂, θ, hθ, hvarsθ, hpt⟩
      refine ⟨hinv₂, ?_, ?_, ?_⟩
      · rw [hθ, Subst.comp_hvarMap]
        exact varsHedge_apply_subset' hvarsθ (st₁.subst.hvarMap X) hvars₁
      · rw [hθ, Subst.comp_hvarMap]
        exact alphaEqHedge_trans
          (alphaEqHedge_recon_of_active hvars₁ (fun v hv ↦ (hpt v hv).1)) heqL₁
      · rw [hθ, Subst.comp_hvarMap]
        exact alphaEqHedge_trans
          (alphaEqHedge_recon_of_active hvars₁ (fun v hv ↦ (hpt v hv).2)) heqR₁
  rcases hmain ⟨∅, S, Γ, σ⟩ hderiv.to_reflTransGen with ⟨hinvF, _, heqLF, heqRF⟩
  rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
  refine ⟨⟨hinvF.basedOnCtx,
    Hedge.isBasedOn_iff.mpr (by simpa using Subst.isBasedOn_applyVar hinvF.basedOnSubst (.hvar X))⟩,
    moreGeneral_iff.mpr ⟨sigmaL (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshL, heqLF⟩,
    moreGeneral_iff.mpr ⟨sigmaR (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshR, heqRF⟩⟩

end VNAURSoundness

end Papers.arxiv_2509_25023
