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

public import Papers.arxiv_2509_25023.CompletenessPlan

/-!
# Execution Phases for `VNAU` Completeness

This module provides the three execution phases used by `Completeness.lean` (Theorem 3) and
reused by `Rigid.lean` (Section 5):

- Nominal symmetry (`freshHedge_of_alphaEq_permAct`) and leaf-wise plan α-congruence
  (`Plan.buildHedge_alphaEq`).
- Phase 3 (`vnau_step_moreGeneral_of_empty_P`, `vnau_reach_final_from_empty_P`): exhaustive
  `Mer`/`Nar-T` from `P = ∅` reaches a final state preserving `⪯`.
- Phase 1 (`vnau_executePlan_all`): executing a valid `Plan` or `List Plan` on a pending AUP.
- Phase 2 (`vnau_narrow_all_terms`, `vnau_merge_tagged`): exhaustive `Nar-T` narrowing and
  key-guided `Mer` merging on `P = ∅` states.
-/

public section

namespace Papers.arxiv_2509_25023

section CompletenessPhases

variable {Atom Func IVar HVar : Type*}

/-! ### Nominal symmetry lemma and plan α-congruence -/

/-- If `ρ · s ≈_Δ s`, then every atom moved by `ρ` is fresh for `s` under `Δ`. -/
public theorem fresh_of_alphaEq_permAct_all [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} :
    (∀ (t : Term Atom Func IVar HVar) (ρ : AtomPerm Atom),
      AlphaEqTerm Δ (permActTerm ρ t) t → ∀ d ∈ AtomPerm.supp ρ, FreshTerm Δ d t) ∧
    (∀ (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (ρ : AtomPerm Atom),
      AlphaEqElem Δ (permActElem ρ r) r → ∀ d ∈ AtomPerm.supp ρ, FreshElem Δ d r) ∧
    (∀ (s : Hedge Atom Func IVar HVar) (ρ : AtomPerm Atom),
      AlphaEqHedge Δ (permActHedge ρ s) s → ∀ d ∈ AtomPerm.supp ρ, FreshHedge Δ d s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ρ heq d hd
    rw [permActTerm_atom, alphaEqTerm_atom_atom] at heq
    rw [freshTerm_atom]
    intro hda; subst hda
    exact (AtomPerm.mem_supp.mp hd) heq
  · intro π x ρ heq d hd
    rw [permActTerm_ivar, alphaEqTerm_ivar_ivar] at heq
    rw [freshTerm_ivar]
    apply heq.2
    rw [AtomPerm.mem_ds, AtomPerm.apply_mul, AtomPerm.apply_apply_inv]
    exact AtomPerm.mem_supp.mp hd
  · intro a u ih ρ heq d hd
    rw [permActTerm_abs, alphaEqTerm_abs_abs] at heq
    rcases heq with ⟨hbody, hfr⟩
    have hbody' : AlphaEqTerm Δ (permActTerm (AtomPerm.swap (AtomPerm.apply ρ a) a * ρ) u) u := by
      rw [permActTerm_mul]
      have h1 := (alphaEqTerm_permAct Δ (AtomPerm.swap (AtomPerm.apply ρ a) a) _ _).mpr hbody
      simpa [← permActTerm_mul] using h1
    by_cases hda : d = a
    · subst hda; exact freshTerm_abs_self Δ d u
    · by_cases hdρa : d = AtomPerm.apply ρ a
      · subst hdρa; exact hfr
      · apply (freshTerm_abs Δ d a u).mpr
        refine Or.inr (ih _ hbody' d ?_)
        rw [AtomPerm.mem_supp, AtomPerm.apply_mul]
        by_cases hρda : AtomPerm.apply ρ d = a
        · rw [hρda, AtomPerm.apply_swap_right]; exact fun h ↦ hdρa h.symm
        · have hρdρa : AtomPerm.apply ρ d ≠ AtomPerm.apply ρ a :=
            fun h ↦ hda (AtomPerm.apply_injective ρ h)
          rw [AtomPerm.apply_swap_of_ne hρdρa hρda]
          exact AtomPerm.mem_supp.mp hd
  · intro f args ih ρ heq d hd
    rw [permActTerm_app, alphaEqTerm_app_app] at heq
    rw [freshTerm_app]
    exact ih ρ heq.2 d hd
  · intro π X ρ heq d hd
    rw [permActElem_hvar, alphaEqElem_hvar_hvar] at heq
    rw [freshElem_hvar]
    apply heq.2
    rw [AtomPerm.mem_ds, AtomPerm.apply_mul, AtomPerm.apply_apply_inv]
    exact AtomPerm.mem_supp.mp hd
  · intro t ih ρ heq d hd
    rw [permActElem_term, alphaEqElem_term_term] at heq
    rw [freshElem_term]
    exact ih ρ heq d hd
  · intro _ _ _ _; simp
  · intro r s ihr ihs ρ heq d hd
    rw [permActHedge_cons, alphaEqHedge_cons_cons] at heq
    rw [freshHedge_cons]
    exact ⟨ihr ρ heq.1 d hd, ihs ρ heq.2 d hd⟩

public theorem freshHedge_of_alphaEq_permAct [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s : Hedge Atom Func IVar HVar} {ρ : AtomPerm Atom}
    (heq : AlphaEqHedge Δ (permActHedge ρ s) s) {d : Atom} (hd : d ∈ AtomPerm.supp ρ) :
    FreshHedge Δ d s :=
  fresh_of_alphaEq_permAct_all.2.2 s ρ heq d hd

/-- Plan instantiation respects leaf-by-leaf `α`-equivalence. -/
public theorem Plan.buildHedge_alphaEq [DecidableEq Atom] {Γ : FreshCtx Atom IVar HVar} :
    (∀ (p : Plan Atom Func) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
      (h1 : vs₁.length = p.leafCount) (h2 : vs₂.length = p.leafCount),
      Plan.WellTyped p vs₁ → Plan.WellTyped p vs₂ →
      (∀ k (hk : k < p.leafCount),
        AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by rw [h1]; exact hk)).1
            (vs₁[k]'(by rw [h1]; exact hk)).2)
          (Hedge.ofVar (Func := Func) (vs₂[k]'(by rw [h2]; exact hk)).1
            (vs₂[k]'(by rw [h2]; exact hk)).2)) →
      AlphaEqHedge Γ (Plan.buildHedge p vs₁) (Plan.buildHedge p vs₂)) ∧
    (∀ (ps : List (Plan Atom Func)) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
      (h1 : vs₁.length = (ps.map Plan.leafCount).sum)
      (h2 : vs₂.length = (ps.map Plan.leafCount).sum),
      Plan.WellTypedList ps vs₁ → Plan.WellTypedList ps vs₂ →
      (∀ k (hk : k < (ps.map Plan.leafCount).sum),
        AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by rw [h1]; exact hk)).1
            (vs₁[k]'(by rw [h1]; exact hk)).2)
          (Hedge.ofVar (Func := Func) (vs₂[k]'(by rw [h2]; exact hk)).1
            (vs₂[k]'(by rw [h2]; exact hk)).2)) →
      AlphaEqHedge Γ (Plan.buildHedgeList ps vs₁) (Plan.buildHedgeList ps vs₂)) := by
  have hall : ∀ n,
      (∀ (p : Plan Atom Func) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar)), sizeOf p ≤ n →
        ∀ (h1 : vs₁.length = p.leafCount) (h2 : vs₂.length = p.leafCount),
        Plan.WellTyped p vs₁ → Plan.WellTyped p vs₂ →
        (∀ k (hk : k < p.leafCount),
          AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by rw [h1]; exact hk)).1
              (vs₁[k]'(by rw [h1]; exact hk)).2)
            (Hedge.ofVar (Func := Func) (vs₂[k]'(by rw [h2]; exact hk)).1
              (vs₂[k]'(by rw [h2]; exact hk)).2)) →
        AlphaEqHedge Γ (Plan.buildHedge p vs₁) (Plan.buildHedge p vs₂)) ∧
      (∀ (ps : List (Plan Atom Func)) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar)),
        sizeOf ps ≤ n →
        ∀ (h1 : vs₁.length = (ps.map Plan.leafCount).sum)
          (h2 : vs₂.length = (ps.map Plan.leafCount).sum),
        Plan.WellTypedList ps vs₁ → Plan.WellTypedList ps vs₂ →
        (∀ k (hk : k < (ps.map Plan.leafCount).sum),
          AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by rw [h1]; exact hk)).1
              (vs₁[k]'(by rw [h1]; exact hk)).2)
            (Hedge.ofVar (Func := Func) (vs₂[k]'(by rw [h2]; exact hk)).1
              (vs₂[k]'(by rw [h2]; exact hk)).2)) →
        AlphaEqHedge Γ (Plan.buildHedgeList ps vs₁) (Plan.buildHedgeList ps vs₂)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ _ h _ _ _ _ _ ↦ ?_, fun ps _ _ h _ _ _ _ _ ↦ ?_⟩
      · cases p <;> simp at h
      · cases ps <;> simp at h
    | succ m ih =>
      refine ⟨fun p vs₁ vs₂ hp h1 h2 hw1 hw2 hpt ↦ ?_,
        fun ps vs₁ vs₂ hps h1 h2 hw1 hw2 hpt ↦ ?_⟩
      · cases p with
        | triT a => simp [alphaEqHedge_refl]
        | decT f subs =>
          simp only [Plan.buildHedge_decT, alphaEqHedge_cons_cons, alphaEqElem_term_term,
            alphaEqTerm_app_app, alphaEqHedge_nil_nil, and_true, true_and]
          exact ih.2 subs vs₁ vs₂ (by simp at hp; omega) (by simpa using h1) (by simpa using h2)
            ((Plan.wellTyped_decT_iff f subs vs₁).mp hw1)
            ((Plan.wellTyped_decT_iff f subs vs₂).mp hw2) (fun k hk ↦ hpt k (by simpa using hk))
        | absT c sub =>
          rcases (Plan.wellTyped_absT_iff c sub vs₁).mp hw1 with ⟨hw1', t₁, ht₁⟩
          rcases (Plan.wellTyped_absT_iff c sub vs₂).mp hw2 with ⟨hw2', t₂, ht₂⟩
          rw [Plan.buildHedge_absT c sub vs₁ ht₁, Plan.buildHedge_absT c sub vs₂ ht₂]
          have hsub := ih.1 sub vs₁ vs₂ (by simp at hp; omega)
            (by simpa using h1) (by simpa using h2) hw1' hw2' (fun k hk ↦ hpt k (by simpa using hk))
          rw [ht₁, ht₂, alphaEqHedge_cons_cons, alphaEqElem_term_term] at hsub
          simpa [alphaEqTerm_abs_same] using hsub.1
        | solT =>
          rcases vs₁ with _ | ⟨⟨π₁, v₁⟩, _⟩; · simp at h1
          rcases vs₂ with _ | ⟨⟨π₂, v₂⟩, _⟩; · simp at h2
          simpa using hpt 0 (by simp)
        | solH =>
          rcases vs₁ with _ | ⟨⟨π₁, v₁⟩, _⟩; · simp at h1
          rcases vs₂ with _ | ⟨⟨π₂, v₂⟩, _⟩; · simp at h2
          simpa using hpt 0 (by simp)
      · cases ps with
        | nil => simp
        | cons p ps' =>
          have h1' : vs₁.length = p.leafCount + (ps'.map Plan.leafCount).sum := by
            simpa [List.map_cons, List.sum_cons] using h1
          have h2' : vs₂.length = p.leafCount + (ps'.map Plan.leafCount).sum := by
            simpa [List.map_cons, List.sum_cons] using h2
          rcases (Plan.wellTypedList_cons_iff p ps' vs₁).mp hw1 with ⟨hw1a, hw1b⟩
          rcases (Plan.wellTypedList_cons_iff p ps' vs₂).mp hw2 with ⟨hw2a, hw2b⟩
          simp only [Plan.buildHedgeList_cons]
          apply alphaEqHedge_append
          · exact ih.1 p _ _ (by simp at hps; omega) (by rw [List.length_take]; omega)
              (by rw [List.length_take]; omega) hw1a hw2a (fun k hk ↦ by
                have hk' : k < ((p :: ps').map Plan.leafCount).sum := by
                  simp only [List.map_cons, List.sum_cons]; omega
                simpa [List.getElem_take] using hpt k hk')
          · exact ih.2 ps' _ _ (by simp at hps; omega) (by rw [List.length_drop]; omega)
              (by rw [List.length_drop]; omega) hw1b hw2b (fun k hk ↦ by
                have hk' : p.leafCount + k < ((p :: ps').map Plan.leafCount).sum := by
                  simp only [List.map_cons, List.sum_cons]; omega
                simpa [List.getElem_drop] using hpt (p.leafCount + k) hk')
  exact ⟨fun p vs₁ vs₂ ↦ (hall _).1 p vs₁ vs₂ le_rfl,
    fun ps vs₁ vs₂ ↦ (hall _).2 ps vs₁ vs₂ le_rfl⟩

/-! ### Phase 3: Monotonicity under `Mer`/`Nar-T` and completion to a final state -/

/-- Any `VNAU` step from a `P = ∅` state (necessarily `Mer` or `Nar-T`) produces a state whose
generalization `⟨Γ', Xσ'⟩` is at least as specific as `⟨Γ, Xσ⟩`, i.e., `⟨Γ, Xσ⟩ ⪯ ⟨Γ', Xσ'⟩`. -/
public theorem vnau_step_moreGeneral_of_empty_P [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {X : HVar}
    {st st' : State Atom Func IVar HVar} (hP : st.P = ∅) (hstep : VNAUStep A Δ st st') :
    st'.P = ∅ ∧ MoreGeneral ⟨st.ctx, st.subst.hvarMap X⟩ ⟨st'.ctx, st'.subst.hvarMap X⟩ := by
  have hgen : ∀ (Γ : FreshCtx Atom IVar HVar) (σ θ : Subst Atom Func IVar HVar),
      (∀ p ∈ Γ, ∃ Γ₀, minFreshHedge p.1 (θ.applyVar p.2) = some Γ₀) →
      MoreGeneral ⟨Γ, σ.hvarMap X⟩ ⟨instCtx Γ θ, (σ.comp θ).hvarMap X⟩ := by
    intro Γ σ θ hmin
    rw [moreGeneral_iff]
    refine ⟨θ, ?_, ?_⟩
    · intro p hp
      rcases hmin p hp with ⟨Γ₀, hΓ₀⟩
      rw [freshHedge_iff_minFresh]
      refine ⟨Γ₀, hΓ₀, fun q hq ↦ mem_instCtx_iff.mpr ⟨p, hp, Γ₀, hΓ₀, hq⟩⟩
    · rw [Subst.comp_hvarMap]
      exact alphaEqHedge_refl _ _
  cases hstep with
  | triT _ => simp at hP
  | triH _ => simp at hP
  | decT _ _ _ => simp at hP
  | decH _ _ _ _ _ _ _ _ => simp at hP
  | absT _ _ _ _ _ _ => simp at hP
  | solT _ _ _ => simp at hP
  | solH _ _ _ => simp at hP
  | @mer P S₀ Γ σ e₁ e₂ π _ _ hsort _ _ _ =>
    refine ⟨hP, hgen Γ σ (Subst.merSubst e₁.var e₂.var π) (fun p _ ↦ ?_)⟩
    by_cases hp : p.2 = e₂.var
    · rw [hp, Subst.merSubst_applyVar_self hsort π]
      exact minFreshHedge_ofVar_exists p.1 π e₁.var
    · rw [Subst.merSubst_applyVar_ne hp π]
      exact minFreshHedge_ofVar_exists p.1 1 p.2
  | @narT P S₀ Γ σ Z t₁ t₂ x _ _ _ =>
    refine ⟨hP, hgen Γ σ (Subst.singleHVar Z [.term (.ivar 1 x)]) (fun p _ ↦ ?_)⟩
    by_cases hp : p.2 = .hvar Z
    · rw [hp]
      simpa using minFreshHedge_ofVar_exists (Func := Func) p.1 1 (.ivar x)
    · have hne : (Subst.singleHVar (Atom := Atom) (Func := Func) Z
          [.term (.ivar 1 x)]).applyVar p.2 = Hedge.ofVar 1 p.2 := by
        cases hv : p.2 with
        | ivar z => simp
        | hvar W =>
          have hWZ : W ≠ Z := fun h ↦ hp (hv.trans (congrArg Var.hvar h))
          simp [hWZ]
      rw [hne]
      exact minFreshHedge_ofVar_exists p.1 1 p.2

/-- Exhaustively applying `Mer` and `Nar-T` from any `P = ∅` state reaches a final state
`⟨∅, S_fin, Γ_fin, σ_fin⟩` while preserving `⪯` on `Xσ`. -/
public theorem vnau_reach_final_from_empty_P [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {X : HVar}
    (st : State Atom Func IVar HVar) (hP : st.P = ∅) :
    ∃ st_fin : State Atom Func IVar HVar,
      VNAUDerivStar A Δ st st_fin ∧
      st_fin.P = ∅ ∧
      IsFinalState A Δ st_fin ∧
      MoreGeneral ⟨st.ctx, st.subst.hvarMap X⟩ ⟨st_fin.ctx, st_fin.subst.hvarMap X⟩ := by
  induction st using (vnau_wellFounded A Δ).induction with
  | h st ih =>
    by_cases hfin : IsFinalState A Δ st
    · exact ⟨st, Relation.ReflTransGen.refl, hP, hfin, moreGeneral_refl _⟩
    · rw [isFinalState_iff] at hfin
      push Not at hfin
      rcases hfin with ⟨st₁, hstep⟩
      rcases vnau_step_moreGeneral_of_empty_P (X := X) hP hstep with ⟨hP₁, hmg₁⟩
      rcases ih st₁ hstep hP₁ with ⟨st_fin, hstar, hPfin, hfin', hmg₂⟩
      exact ⟨st_fin, Relation.ReflTransGen.head hstep hstar, hPfin, hfin',
        moreGeneral_trans hmg₁ hmg₂⟩

/-! ### Phase 1: Executing valid decomposition plans in `VNAU` -/

private theorem notMem_of_var_notMem_usedVars [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {P₀ S : Finset (AUP Atom Func IVar HVar)}
    {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
    {e₀ e : AUP Atom Func IVar HVar} {hmem : e₀ ∉ P₀}
    (hfresh : e.var ∉ State.usedVars Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩) :
    e ∉ P₀ := by
  intro he
  apply hfresh
  exact State.mem_usedVars_iff.mpr (Or.inl ⟨e, by simp [he], e.var_mem_vars⟩)

private theorem ne_headVar_of_mem_rest [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar} {e₀ : AUP Atom Func IVar HVar} {hmem : e₀ ∉ P₀}
    (hinv : StateInv A Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩) {v : Var IVar HVar}
    (hv : (∃ e ∈ P₀, e.var = v) ∨ (∃ e ∈ S, e.var = v)) : v ≠ e₀.var := by
  intro hEq; subst hEq
  rcases hv with ⟨e, he, hev⟩ | ⟨e, he, hev⟩
  · have h1 := hinv.uniqueVars e
      (State.mem_allAUPs_iff.mpr (Or.inl (by simp [he]))) e₀
      (State.mem_allAUPs_iff.mpr (Or.inl (by simp))) hev
    exact hmem (h1 ▸ he)
  · exact hinv.disjointPS e₀ (by simp) e he hev.symm

/-- Phase-1 execution of a valid `Plan` (or `List Plan`) on a pending AUP in a `StateInv` state. -/
public theorem vnau_executePlan_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} :
    ∀ n,
    (∀ (p : Plan Atom Func) {s q : Hedge Atom Func IVar HVar}
      {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
      {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
      (hmem : ⟨χ, s, q⟩ ∉ P₀),
      sizeOf p ≤ n →
      Plan.Valid A Δ p s q ls →
      StateInv A Δ ⟨P₀.cons ⟨χ, s, q⟩ hmem, S, Γ, σ⟩ →
      ∃ (S' : Finset (AUP Atom Func IVar HVar)) (Γ' : FreshCtx Atom IVar HVar)
        (σ' θ : Subst Atom Func IVar HVar) (entries : List (AUP Atom Func IVar HVar))
        (hlen : entries.length = ls.length),
        VNAUDerivStar A Δ ⟨P₀.cons ⟨χ, s, q⟩ hmem, S, Γ, σ⟩ ⟨P₀, S', Γ', σ'⟩ ∧
        StateInv A Δ ⟨P₀, S', Γ', σ'⟩ ∧
        σ' = σ.comp θ ∧
        θ.applyVar χ = Plan.buildHedge p (entries.map fun e ↦ (1, e.var)) ∧
        Plan.WellTyped p (entries.map fun e ↦ (1, e.var)) ∧
        (∀ v, (∃ e ∈ P₀, e.var = v) ∨ (∃ e ∈ S, e.var = v) →
          θ.applyVar v = Hedge.ofVar 1 v) ∧
        (∀ e, e ∈ S' ↔ e ∈ entries ∨ e ∈ S) ∧
        (Γ ⊆ Γ') ∧
        (∀ e ∈ entries, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs → (a, e.var) ∈ Γ') ∧
        (∀ k (hk : k < ls.length),
          (entries[k]'(by rw [hlen]; exact hk)).lhs = ls[k].1 ∧
          (entries[k]'(by rw [hlen]; exact hk)).rhs = ls[k].2)) ∧
    (∀ (subs : List (Plan Atom Func))
      (ps : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
      (lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
      {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      (hmem : ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ ∉ P₀),
      sizeOf subs ≤ n →
      (hlen_ps : ps.length = subs.length) →
      (hlss : lss.length = subs.length) →
      (∀ i (hi : i < subs.length),
        IsAtomicPair (ps[i]'(by rw [hlen_ps]; exact hi)).1
          (ps[i]'(by rw [hlen_ps]; exact hi)).2) →
      (∀ i (hi : i < subs.length),
        Plan.Valid A Δ subs[i] (ps[i]'(by rw [hlen_ps]; exact hi)).1
          (ps[i]'(by rw [hlen_ps]; exact hi)).2 (lss[i]'(by rw [hlss]; exact hi))) →
      StateInv A Δ ⟨P₀.cons ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ hmem, S, Γ, σ⟩ →
      ∃ (S' : Finset (AUP Atom Func IVar HVar)) (Γ' : FreshCtx Atom IVar HVar)
        (σ' θ : Subst Atom Func IVar HVar) (entries : List (AUP Atom Func IVar HVar))
        (hlen : entries.length = (lss.flatMap id).length),
        VNAUDerivStar A Δ
          ⟨P₀.cons ⟨.hvar X, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ hmem, S, Γ, σ⟩
          ⟨P₀, S', Γ', σ'⟩ ∧
        StateInv A Δ ⟨P₀, S', Γ', σ'⟩ ∧
        σ' = σ.comp θ ∧
        θ.applyVar (.hvar X) = Plan.buildHedgeList subs (entries.map fun e ↦ (1, e.var)) ∧
        Plan.WellTypedList subs (entries.map fun e ↦ (1, e.var)) ∧
        (∀ v, (∃ e ∈ P₀, e.var = v) ∨ (∃ e ∈ S, e.var = v) →
          θ.applyVar v = Hedge.ofVar 1 v) ∧
        (∀ e, e ∈ S' ↔ e ∈ entries ∨ e ∈ S) ∧
        (Γ ⊆ Γ') ∧
        (∀ e ∈ entries, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs → (a, e.var) ∈ Γ') ∧
        (∀ k (hk : k < (lss.flatMap id).length),
          (entries[k]'(by rw [hlen]; exact hk)).lhs = (lss.flatMap id)[k].1 ∧
          (entries[k]'(by rw [hlen]; exact hk)).rhs = (lss.flatMap id)[k].2)) := by
  classical
  intro n
  induction n with
  | zero =>
    refine ⟨fun p _ _ _ _ _ _ _ _ _ hp _ _ ↦ ?_, fun subs _ _ _ _ _ _ _ _ hps _ _ _ _ _ ↦ ?_⟩
    · cases p <;> simp at hp
    · cases subs <;> simp at hps
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro p s q ls P₀ S Γ σ χ hmem hp hv hinv
      cases hv with
      | triT a =>
        have hstep : VNAUStep A Δ
            ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
            ⟨P₀, S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a))⟩ := VNAUStep.triT hmem
        have hinv' := (vnau_step_invariant_and_theta hinv hstep).1
        refine ⟨S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a)),
          Subst.singleVarTerm χ (.atom a), [], rfl,
          Relation.ReflTransGen.single hstep, hinv', rfl,
          by simp [Subst.singleVarTerm_applyVar_self], Plan.wellTyped_triT _ _,
          fun v hv_mem ↦ Subst.singleVarTerm_applyVar_ne (ne_headVar_of_mem_rest hinv hv_mem) _,
          (by simp), Finset.Subset.refl _, fun e he ↦ (by cases he),
          fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      | decT f subs ps lss hlen_ps hlss hatom hsub =>
        let st0 : State Atom Func IVar HVar :=
          ⟨P₀.cons ⟨χ, [.term (.app f (ps.flatMap Prod.fst))],
            [.term (.app f (ps.flatMap Prod.snd))]⟩ hmem, S, Γ, σ⟩
        let Y : HVar := freshHVar (State.usedVars Δ st0)
        have hfreshY : Var.hvar Y ∉ State.usedVars Δ st0 := freshHVar_notMem _
        have hY : ⟨.hvar Y, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ ∉ P₀ :=
          notMem_of_var_notMem_usedVars hfreshY
        have hstep : VNAUStep A Δ st0
            ⟨P₀.cons ⟨.hvar Y, ps.flatMap Prod.fst, ps.flatMap Prod.snd⟩ hY, S, Γ,
              σ.comp (Subst.singleVarTerm χ (.app f [.hvar 1 Y]))⟩ :=
          VNAUStep.decT hmem hfreshY hY
        have hinv1 := (vnau_step_invariant_and_theta hinv hstep).1
        rcases ih.2 subs ps lss hY (by simp at hp; omega) hlen_ps hlss hatom hsub hinv1 with
          ⟨S', Γ', σ', θ₁, entries, hlen, hstar, hinv', hσ', hθ₁Y, hwt', hfix₁, hS', hΓsub,
            hfr_ent, hpt⟩
        let θ := (Subst.singleVarTerm χ (.app f [.hvar 1 Y])).comp θ₁
        refine ⟨S', Γ', σ', θ, entries, hlen, Relation.ReflTransGen.head hstep hstar, hinv',
          by rw [hσ', Subst.comp_assoc], ?_, (Plan.wellTyped_decT_iff f subs _).mpr hwt', ?_,
          hS', hΓsub, hfr_ent, hpt⟩
        · rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self]
          simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_app,
            Subst.applyElem_hvar, permActHedge_one, Subst.applyHedge_nil, List.append_nil,
            Plan.buildHedge_decT]
          have hY' : θ₁.hvarMap Y =
              Plan.buildHedgeList subs (entries.map fun e ↦ (1, e.var)) := by
            simpa using hθ₁Y
          rw [hY']
        · intro v hv_mem
          have hneχ : v ≠ χ := ne_headVar_of_mem_rest hinv hv_mem
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hneχ]
          have hv1 := hfix₁ v hv_mem
          cases v <;> simpa using hv1
      | absT a b c t₁ t₂ sub ls hcA hfc₁ hfc₂ hsub =>
        let st0 : State Atom Func IVar HVar :=
          ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
        let y : IVar := freshIVar (State.usedVars Δ st0)
        have hfreshy : Var.ivar y ∉ State.usedVars Δ st0 := freshIVar_notMem _
        have hy : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
            [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀ :=
          notMem_of_var_notMem_usedVars hfreshy
        have hstep : VNAUStep A Δ st0
            ⟨P₀.cons ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
              [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy, S, Γ,
              σ.comp (Subst.singleVarTerm χ (.abs c (.ivar 1 y)))⟩ :=
          VNAUStep.absT hmem hcA hfc₁ hfc₂ hfreshy hy
        have hinv1 := (vnau_step_invariant_and_theta hinv hstep).1
        rcases ih.1 sub hy (by simp at hp; omega) hsub hinv1 with
          ⟨S', Γ', σ', θ₁, entries, hlen, hstar, hinv', hσ', hθ₁y, hwt_sub, hfix₁, hS', hΓsub,
            hfr_ent, hpt⟩
        have hsub_eq : Plan.buildHedge sub (entries.map fun e ↦ (1, e.var)) =
            [.term (θ₁.ivarMap y)] := by
          simpa [Subst.applyVar_ivar] using hθ₁y.symm
        let θ := (Subst.singleVarTerm χ (.abs c (.ivar 1 y))).comp θ₁
        refine ⟨S', Γ', σ', θ, entries, hlen, Relation.ReflTransGen.head hstep hstar, hinv',
          by rw [hσ', Subst.comp_assoc], ?_,
          (Plan.wellTyped_absT_iff c sub _).mpr ⟨hwt_sub, θ₁.ivarMap y, hsub_eq⟩, ?_,
          hS', hΓsub, hfr_ent, hpt⟩
        · rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self,
            Plan.buildHedge_absT c sub _ hsub_eq]
          simp
        · intro v hv_mem
          have hneχ : v ≠ χ := ne_headVar_of_mem_rest hinv hv_mem
          rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hneχ]
          have hv1 := hfix₁ v hv_mem
          cases v <;> simpa using hv1
      | solT r₁ r₂ hcond =>
        let e₀ : AUP Atom Func IVar HVar := ⟨χ, [r₁], [r₂]⟩
        have hstep : VNAUStep A Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
            ⟨P₀, insert e₀ S, solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩ :=
          VNAUStep.solT hmem hcond (fun _ ↦ Finset.mem_insert)
        have hinv' := (vnau_step_invariant_and_theta hinv hstep).1
        refine ⟨insert e₀ S, solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ, Subst.id, [e₀], rfl,
          Relation.ReflTransGen.single hstep, hinv', by simp,
          by cases χ <;> simp [e₀], Plan.wellTyped_solT _,
          fun v _ ↦ by cases v <;> simp,
          fun e ↦ by simp, Finset.subset_union_right, ?_, ?_⟩
        · intro e he a haA hfL hfR
          simp only [List.mem_singleton] at he; subst he
          exact Finset.mem_union_left _ (mem_solFreshCtx.mpr ⟨rfl, haA, hfL, hfR⟩)
        · intro k hk
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact ⟨rfl, rfl⟩
      | solH s q hlen1 =>
        cases χ with
        | ivar x =>
          rcases (AUP.isWellSorted_iff.mp (hinv.wellSortedP ⟨.ivar x, s, q⟩ (by simp))) x rfl
            with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
          simp only at ht₁ ht₂
          simp only [ht₁, ht₂, List.length_singleton] at hlen1
          omega
        | hvar X =>
          let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, s, q⟩
          have hstep : VNAUStep A Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
              ⟨P₀, insert e₀ S, solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩ :=
            VNAUStep.solH hmem hlen1 (fun _ ↦ Finset.mem_insert)
          have hinv' := (vnau_step_invariant_and_theta hinv hstep).1
          refine ⟨insert e₀ S, solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ, Subst.id, [e₀], rfl,
            Relation.ReflTransGen.single hstep, hinv', by simp,
            by simp [e₀], Plan.wellTyped_solH _,
            fun v _ ↦ by cases v <;> simp,
            fun e ↦ by simp, Finset.subset_union_right, ?_, ?_⟩
          · intro e he a haA hfL hfR
            simp only [List.mem_singleton] at he; subst he
            exact Finset.mem_union_left _ (mem_solFreshCtx.mpr ⟨rfl, haA, hfL, hfR⟩)
          · intro k hk
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; exact ⟨rfl, rfl⟩
    · intro subs ps lss P₀ S Γ σ X hmem hsubs hlen_ps hlss hatom hsub hinv
      cases subs with
      | nil =>
        have hps0 : ps = [] := List.eq_nil_of_length_eq_zero hlen_ps
        have hlss0 : lss = [] := List.eq_nil_of_length_eq_zero hlss
        subst hps0; subst hlss0
        have hstep : VNAUStep A Δ ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
            ⟨P₀, S, Γ, σ.comp (Subst.singleHVar X [])⟩ := VNAUStep.triH hmem
        have hinv' := (vnau_step_invariant_and_theta hinv hstep).1
        refine ⟨S, Γ, σ.comp (Subst.singleHVar X []), Subst.singleHVar X [], [], rfl,
          Relation.ReflTransGen.single hstep, hinv', rfl, by simp, Plan.wellTypedList_nil _, ?_,
          (by simp), Finset.Subset.refl _, fun e he ↦ (by cases he),
          fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
        intro v hv_mem
        have hne : v ≠ .hvar X := ne_headVar_of_mem_rest hinv hv_mem
        cases v with
        | ivar z => simp
        | hvar Z =>
          have hZX : Z ≠ X := fun h ↦ hne (congrArg Var.hvar h)
          simp [hZX]
      | cons p ps_tail =>
        rcases ps with _ | ⟨p0, pst⟩; · simp at hlen_ps
        rcases lss with _ | ⟨ls0, lst⟩; · simp at hlss
        cases ps_tail with
        | nil =>
          have hpst0 : pst = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_ps)
          have hlst0 : lst = [] := List.eq_nil_of_length_eq_zero (by simpa using hlss)
          subst hpst0; subst hlst0
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem hinv ⊢
          have hv0 : Plan.Valid A Δ p p0.1 p0.2 ls0 := hsub 0 (by simp)
          rcases ih.1 p hmem (by simp at hsubs; omega) hv0 hinv with
            ⟨S', Γ', σ', θ, entries, hlen, hstar, hinv', hσ', hθX, hwt, hfix, hS', hΓsub,
              hfr_ent, hpt⟩
          have htake : (entries.map fun e ↦ ((1 : AtomPerm Atom), e.var)).take p.leafCount =
              entries.map fun e ↦ (1, e.var) := by
            rw [List.take_of_length_le (by rw [List.length_map, hlen, hv0.length_eq])]
          refine ⟨S', Γ', σ', θ, entries, by simpa using hlen, hstar, hinv', hσ',
            by simp [Plan.buildHedgeList_cons, htake, hθX],
            (Plan.wellTypedList_cons_iff p [] _).mpr ⟨by simpa [htake] using hwt,
              Plan.wellTypedList_nil _⟩,
            hfix, hS', hΓsub, hfr_ent, fun k hk ↦ by simpa using hpt k (by simpa using hk)⟩
        | cons p' ps_rest =>
          rcases pst with _ | ⟨p1, pst'⟩; · simp at hlen_ps
          rcases lst with _ | ⟨ls1, lst'⟩; · simp at hlss
          simp only [List.flatMap_cons] at hmem hinv ⊢
          let st0 : State Atom Func IVar HVar :=
            ⟨P₀.cons ⟨.hvar X, p0.1 ++ (p1.1 ++ pst'.flatMap Prod.fst),
              p0.2 ++ (p1.2 ++ pst'.flatMap Prod.snd)⟩ hmem, S, Γ, σ⟩
          let Y₁ : HVar := freshHVar (State.usedVars Δ st0)
          let Y₂ : HVar := freshHVar₂ (State.usedVars Δ st0)
          have hfr1 : Var.hvar Y₁ ∉ State.usedVars Δ st0 := freshHVar_notMem _
          have hfr2 : Var.hvar Y₂ ∉ State.usedVars Δ st0 := freshHVar₂_notMem _
          have hne12 : Y₁ ≠ Y₂ := (freshHVar₂_ne _).symm
          have hhead : p0.1.length + p0.2.length = 1 ∨ (p0.1.length = 1 ∧ p0.2.length = 1) :=
            isAtomicPair_iff.mp (hatom 0 (by simp))
          have htail : 1 ≤ (p1.1 ++ pst'.flatMap Prod.fst).length +
              (p1.2 ++ pst'.flatMap Prod.snd).length := by
            have h1 := isAtomicPair_total_pos (hatom 1 (by simp))
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
            simp only [List.length_append]; omega
          have hY₂ : ⟨.hvar Y₂, p1.1 ++ pst'.flatMap Prod.fst,
              p1.2 ++ pst'.flatMap Prod.snd⟩ ∉ P₀ :=
            notMem_of_var_notMem_usedVars hfr2
          have hY₁ : ⟨.hvar Y₁, p0.1, p0.2⟩ ∉
              P₀.cons ⟨.hvar Y₂, p1.1 ++ pst'.flatMap Prod.fst,
                p1.2 ++ pst'.flatMap Prod.snd⟩ hY₂ := by
            intro h
            rcases Finset.mem_cons.mp h with hEq | hP₀
            · exact hne12 (by simpa using congrArg AUP.var hEq)
            · exact notMem_of_var_notMem_usedVars hfr1 hP₀
          have hstep : VNAUStep A Δ st0
              ⟨(P₀.cons ⟨.hvar Y₂, p1.1 ++ pst'.flatMap Prod.fst,
                p1.2 ++ pst'.flatMap Prod.snd⟩ hY₂).cons ⟨.hvar Y₁, p0.1, p0.2⟩ hY₁,
                S, Γ, σ.comp (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂])⟩ :=
            VNAUStep.decH hmem hhead htail hfr1 hfr2 hne12 hY₂ hY₁
          have hinv1 := (vnau_step_invariant_and_theta hinv hstep).1
          have hv0 : Plan.Valid A Δ p p0.1 p0.2 ls0 := hsub 0 (by simp)
          have hsz1 : sizeOf p ≤ m := by simp at hsubs; omega
          have hsz2 : sizeOf (p' :: ps_rest) ≤ m := by
            have hcons : sizeOf (p :: p' :: ps_rest) = 1 + sizeOf p + sizeOf (p' :: ps_rest) := rfl
            omega
          rcases ih.1 p hY₁ hsz1 hv0 hinv1 with
            ⟨S₁, Γ₁, σ₁, θ₁, ent₁, hlen₁, hstar₁, hinv2, hσ₁, hθ₁Y₁, hwt₁, hfix₁, hS₁, hΓsub₁,
              hfr₁, hpt₁⟩
          rcases ih.2 (p' :: ps_rest) (p1 :: pst') (ls1 :: lst') hY₂ hsz2
              (by simpa using hlen_ps) (by simpa using hlss)
              (fun i hi ↦ hatom (i + 1) (Nat.add_lt_add_right hi 1))
              (fun i hi ↦ hsub (i + 1) (Nat.add_lt_add_right hi 1)) hinv2 with
            ⟨S₂, Γ₂, σ₂, θ₂, ent₂, hlen₂, hstar₂, hinv3, hσ₂, hθ₂Y₂, hwt₂, hfix₂, hS₂, hΓsub₂,
              hfr₂, hpt₂⟩
          let θ := (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂]).comp (θ₁.comp θ₂)
          have hθ₁Y₂ : θ₁.applyVar (.hvar Y₂) = [.hvar 1 Y₂] :=
            hfix₁ (.hvar Y₂) (Or.inl ⟨⟨.hvar Y₂, _, _⟩, Finset.mem_cons_self _ _, rfl⟩)
          have hθ₂_ent₁ : ∀ x ∈ (ent₁.map fun e ↦ ((1 : AtomPerm Atom), e.var)),
              θ₂.applyVar x.2 = Hedge.ofVar 1 x.2 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
            exact hfix₂ e.var (Or.inr ⟨e, (hS₁ e).mpr (Or.inl he), rfl⟩)
          have hθ₂_build₁ : θ₂.applyHedge (Plan.buildHedge p (ent₁.map fun e ↦ (1, e.var))) =
              Plan.buildHedge p (ent₁.map fun e ↦ (1, e.var)) := by
            have h := (Plan.buildHedge_apply_susp θ₂ (fun _ ↦ 1) id).1 p _ hwt₁ hθ₂_ent₁
            have hmap1 : (ent₁.map fun e ↦ ((1 : AtomPerm Atom), e.var)).map
                (fun x ↦ (x.1 * 1, id x.2)) = ent₁.map fun e ↦ (1, e.var) := by
              simp [List.map_map]
            rw [hmap1] at h
            exact h.2
          have hlen_ent₁ : (ent₁.map fun e ↦ ((1 : AtomPerm Atom), e.var)).length =
              p.leafCount := by
            rw [List.length_map, hlen₁, hv0.length_eq]
          have htake_all : ((ent₁ ++ ent₂).map fun e ↦ ((1 : AtomPerm Atom), e.var)).take
              p.leafCount = ent₁.map fun e ↦ (1, e.var) := by
            rw [List.map_append, ← hlen_ent₁, List.take_left]
          have hdrop_all : ((ent₁ ++ ent₂).map fun e ↦ ((1 : AtomPerm Atom), e.var)).drop
              p.leafCount = ent₂.map fun e ↦ (1, e.var) := by
            rw [List.map_append, ← hlen_ent₁, List.drop_left]
          have hlen_tot : (ent₁ ++ ent₂).length = (ls0 ++ (ls1 :: lst').flatMap id).length := by
            simp only [List.length_append, hlen₁, hlen₂]
          refine ⟨S₂, Γ₂, σ₂, θ, ent₁ ++ ent₂, hlen_tot,
            Relation.ReflTransGen.head hstep (hstar₁.trans hstar₂), hinv3,
            by rw [hσ₂, hσ₁, Subst.comp_assoc, Subst.comp_assoc], ?_, ?_, ?_, ?_,
            hΓsub₁.trans hΓsub₂, ?_, ?_⟩
          · rw [Subst.applyVar_comp, Subst.applyVar_hvar, Subst.singleHVar_hvarMap]
            simp only [↓reduceIte]
            rw [Subst.applyHedge_comp]
            simp only [Subst.applyHedge_cons, Subst.applyElem_hvar, Subst.applyHedge_nil,
              permActHedge_one, List.append_nil]
            have hY1 : θ₁.hvarMap Y₁ = Plan.buildHedge p (ent₁.map fun e ↦ (1, e.var)) := by
              simpa using hθ₁Y₁
            have hY2 : θ₁.hvarMap Y₂ = [.hvar 1 Y₂] := by simpa using hθ₁Y₂
            rw [hY1, hY2, Subst.applyHedge_append, hθ₂_build₁]
            simp only [Subst.applyHedge_cons, Subst.applyElem_hvar, permActHedge_one,
              Subst.applyHedge_nil, List.append_nil]
            rw [Plan.buildHedgeList_cons, htake_all, hdrop_all]
            have hY2' : θ₂.hvarMap Y₂ =
                Plan.buildHedgeList (p' :: ps_rest) (ent₂.map fun e ↦ (1, e.var)) := by
              simpa using hθ₂Y₂
            rw [hY2']
          · rw [Plan.wellTypedList_cons_iff, htake_all, hdrop_all]
            exact ⟨hwt₁, hwt₂⟩
          · intro v hv_mem
            have hneX : v ≠ .hvar X := ne_headVar_of_mem_rest hinv hv_mem
            have h0 : (Subst.singleHVar (Atom := Atom) (Func := Func) X
                [.hvar 1 Y₁, .hvar 1 Y₂]).applyVar v = Hedge.ofVar 1 v := by
              cases v with
              | ivar z => simp
              | hvar Z =>
                have hZX : Z ≠ X := fun h ↦ hneX (congrArg Var.hvar h)
                simp [hZX]
            have hv1 : θ₁.applyVar v = Hedge.ofVar 1 v := hfix₁ v (hv_mem.imp
              (fun ⟨e, he, hev⟩ ↦ ⟨e, Finset.mem_cons_of_mem he, hev⟩) id)
            have hv2 : θ₂.applyVar v = Hedge.ofVar 1 v := hfix₂ v (hv_mem.imp id
              (fun ⟨e, he, hev⟩ ↦ ⟨e, (hS₁ e).mpr (Or.inr he), hev⟩))
            rw [Subst.applyVar_comp, h0, Subst.applyHedge_comp]
            cases v with
            | ivar z =>
              rw [Subst.applyVar_ivar] at hv1 hv2
              simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq,
                and_true] at hv1 hv2
              simp [hv1, hv2]
            | hvar Z =>
              rw [Subst.applyVar_hvar] at hv1 hv2
              simp [hv1, hv2]
          · intro e
            rw [hS₂, hS₁, List.mem_append]; tauto
          · intro e he a haA hfL hfR
            rcases List.mem_append.mp he with he₁ | he₂
            · exact hΓsub₂ (hfr₁ e he₁ a haA hfL hfR)
            · exact hfr₂ e he₂ a haA hfL hfR
          · intro k hk
            have hk_eq : ls0 ++ (ls1 ++ lst'.flatMap id) = ls0 ++ (ls1 :: lst').flatMap id := by
              simp
            have hk_tot : k < (ls0 ++ (ls1 :: lst').flatMap id).length := by
              simpa only [id_eq, hk_eq] using hk
            have hk' : k < ls0.length + ((ls1 :: lst').flatMap id).length := by
              simpa only [List.length_append] using hk_tot
            have heq_rhs : (id ls0 ++ (id ls1 ++ lst'.flatMap id))[k] =
                (ls0 ++ (ls1 :: lst').flatMap id)[k]'hk_tot := by
              simp [List.flatMap_cons]
            rw [heq_rhs]
            by_cases hk0 : k < ls0.length
            · have heq1 : (ent₁ ++ ent₂)[k]'(by rw [hlen_tot]; exact hk_tot) =
                  ent₁[k]'(by rw [hlen₁]; exact hk0) :=
                List.getElem_append_left (by rw [hlen₁]; exact hk0)
              have heq2 : (ls0 ++ (ls1 :: lst').flatMap id)[k]'hk_tot = ls0[k] :=
                List.getElem_append_left hk0
              rw [heq1, heq2]; exact hpt₁ k hk0
            · have hge1 : ls0.length ≤ k := Nat.le_of_not_lt hk0
              have hge2 : ent₁.length ≤ k := by rw [hlen₁]; exact hge1
              have hk1 : k - ls0.length < ((ls1 :: lst').flatMap id).length := by omega
              have heq1 : (ent₁ ++ ent₂)[k]'(by rw [hlen_tot]; exact hk_tot) =
                  ent₂[k - ls0.length]'(by rw [hlen₂]; exact hk1) := by
                have h := List.getElem_append_right (as := ent₁) (bs := ent₂) (i := k)
                  (h₂ := by rw [hlen_tot]; exact hk_tot) hge2
                simpa only [hlen₁] using h
              have heq2 : (ls0 ++ (ls1 :: lst').flatMap id)[k]'hk_tot =
                  ((ls1 :: lst').flatMap id)[k - ls0.length] :=
                List.getElem_append_right (as := ls0) (bs := (ls1 :: lst').flatMap id) hge1
              rw [heq1, heq2]; exact hpt₂ (k - ls0.length) hk1

/-! ### Phase 2: Term narrowing (`Nar-T`) and key-guided merging (`Mer`) -/

/-- Exhaustively narrows every singleton-term hedge variable in `st.S` via `Nar-T`. -/
public theorem vnau_narrow_all_terms [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    (st : State Atom Func IVar HVar) (hP : st.P = ∅) (hinv : StateInv A Δ st)
    (hsol : ∀ e ∈ st.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
      (a, e.var) ∈ st.ctx) :
    ∃ (st' : State Atom Func IVar HVar) (θ : Subst Atom Func IVar HVar)
      (f : Var IVar HVar → Var IVar HVar),
      VNAUDerivStar A Δ st st' ∧
      st'.P = ∅ ∧
      StateInv A Δ st' ∧
      st'.subst = st.subst.comp θ ∧
      (∀ v, θ.applyVar v = Hedge.ofVar 1 (f v)) ∧
      (∀ e ∈ st.S, ∃ e' ∈ st'.S, e'.var = f e.var ∧ e'.lhs = e.lhs ∧ e'.rhs = e.rhs) ∧
      (∀ e ∈ st'.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
        (a, e.var) ∈ st'.ctx) ∧
      (∀ e ∈ st'.S, (∃ t₁, e.lhs = [.term t₁]) → (∃ t₂, e.rhs = [.term t₂]) →
        ∃ x, e.var = .ivar x) := by
  classical
  induction st using (vnau_wellFounded A Δ).induction with
  | h st ih =>
    rcases st with ⟨P, S, Γ, σ⟩
    simp only at hP; subst hP
    by_cases hex : ∃ e ∈ S, ∃ Z t₁ t₂, e = ⟨.hvar Z, [.term t₁], [.term t₂]⟩
    · rcases hex with ⟨e, heS, Z, t₁, t₂, rfl⟩
      let S₀ := S.erase ⟨.hvar Z, [.term t₁], [.term t₂]⟩
      have hmem : ⟨.hvar Z, [.term t₁], [.term t₂]⟩ ∉ S₀ := Finset.notMem_erase _ _
      have hSeq : S₀.cons ⟨.hvar Z, [.term t₁], [.term t₂]⟩ hmem = S := by
        simp [S₀, Finset.cons_eq_insert, Finset.insert_erase heS]
      let x : IVar := freshIVar (State.usedVars Δ ⟨∅, S, Γ, σ⟩)
      have hfrx : Var.ivar x ∉ State.usedVars Δ ⟨∅, S, Γ, σ⟩ := freshIVar_notMem _
      have hx : ⟨.ivar x, [.term t₁], [.term t₂]⟩ ∉ S₀ := by
        intro h
        apply hfrx
        exact State.mem_usedVars_iff.mpr
          (Or.inr (Or.inl ⟨_, Finset.mem_of_mem_erase h, AUP.var_mem_vars _⟩))
      let θ₀ : Subst Atom Func IVar HVar := Subst.singleHVar Z [.term (.ivar 1 x)]
      let f₀ : Var IVar HVar → Var IVar HVar := fun v ↦ if v = .hvar Z then .ivar x else v
      let st₁ : State Atom Func IVar HVar :=
        ⟨∅, S₀.cons ⟨.ivar x, [.term t₁], [.term t₂]⟩ hx, instCtx Γ θ₀, σ.comp θ₀⟩
      have hstep : VNAUStep A Δ ⟨∅, S, Γ, σ⟩ st₁ := by
        have hs : VNAUStep A Δ ⟨∅, S₀.cons ⟨.hvar Z, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩ st₁ :=
          VNAUStep.narT hmem (by rwa [hSeq]) hx
        simpa only [hSeq] using hs
      have hinv₁ := (vnau_step_invariant_and_theta hinv hstep).1
      have hθ₀_apply : ∀ v, θ₀.applyVar v = Hedge.ofVar 1 (f₀ v) := by
        intro v
        by_cases hv : v = .hvar Z
        · subst hv; simp [θ₀, f₀]
        · cases v with
          | ivar z => simp [θ₀, f₀]
          | hvar W =>
            have hWZ : W ≠ Z := fun h ↦ hv (congrArg Var.hvar h)
            simp [θ₀, f₀, hWZ]
      have hsol₁ : ∀ e ∈ st₁.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
          (a, e.var) ∈ st₁.ctx := by
        intro e he a haA hfL hfR
        simp only [st₁, Finset.mem_cons] at he
        rcases he with rfl | he0
        · have hmem0 := hsol _ heS a haA hfL hfR
          have h1 := mem_instCtx_of_ofVar hmem0 (hθ₀_apply (.hvar Z))
          simpa [st₁, f₀] using h1
        · have he_old : e ∈ S := Finset.mem_of_mem_erase he0
          have hneZ : e.var ≠ .hvar Z := by
            intro hEq
            have h1 := hinv.uniqueVars e (State.mem_allAUPs_iff.mpr (Or.inr he_old))
              ⟨.hvar Z, [.term t₁], [.term t₂]⟩ (State.mem_allAUPs_iff.mpr (Or.inr heS)) hEq
            exact (Finset.mem_erase.mp he0).1 h1
          have hmem0 := hsol e he_old a haA hfL hfR
          have hfv : f₀ e.var = e.var := by simp [f₀, hneZ]
          have h1 := mem_instCtx_of_ofVar hmem0 (hθ₀_apply e.var)
          simpa [st₁, hfv] using h1
      rcases ih st₁ hstep rfl hinv₁ hsol₁ with
        ⟨st', θ₁, f₁, hstar, hP', hinv', hσ', hθ₁, hmap₁, hsol', hterm'⟩
      refine ⟨st', θ₀.comp θ₁, f₁ ∘ f₀, Relation.ReflTransGen.head hstep hstar, hP', hinv',
        by rw [hσ', Subst.comp_assoc], ?_, ?_, hsol', hterm'⟩
      · intro v
        rw [Subst.applyVar_comp, hθ₀_apply v]
        have h1 := hθ₁ (f₀ v)
        cases hw : f₀ v with
        | ivar z =>
          rw [hw] at h1
          simpa [Function.comp, hw] using h1
        | hvar W =>
          rw [hw] at h1
          simpa [Function.comp, hw] using h1
      · intro e he
        by_cases hEq : e = ⟨.hvar Z, [.term t₁], [.term t₂]⟩
        · subst hEq
          rcases hmap₁ ⟨.ivar x, [.term t₁], [.term t₂]⟩ (by simp [st₁]) with
            ⟨e', he', hv', hL', hR'⟩
          exact ⟨e', he', by simpa [f₀] using hv', hL', hR'⟩
        · have he1 : e ∈ st₁.S := by simp [st₁, S₀, hEq, he]
          have hneZ : e.var ≠ .hvar Z := by
            intro hvEq
            exact hEq (hinv.uniqueVars e (State.mem_allAUPs_iff.mpr (Or.inr he))
              ⟨.hvar Z, [.term t₁], [.term t₂]⟩ (State.mem_allAUPs_iff.mpr (Or.inr heS)) hvEq)
          rcases hmap₁ e he1 with ⟨e', he', hv', hL', hR'⟩
          exact ⟨e', he', by simpa [f₀, hneZ] using hv', hL', hR'⟩
    · refine ⟨⟨∅, S, Γ, σ⟩, Subst.id, id, Relation.ReflTransGen.refl, rfl, hinv, by simp,
        fun v ↦ by cases v <;> simp,
        fun e he ↦ ⟨e, he, rfl, rfl, rfl⟩, hsol, ?_⟩
      intro e he ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      cases hv : e.var with
      | ivar x => exact ⟨x, rfl⟩
      | hvar Z =>
        exfalso
        apply hex
        refine ⟨e, he, Z, t₁, t₂, ?_⟩
        cases e; simp only at hv ht₁ ht₂; subst hv; subst ht₁; subst ht₂; rfl

/-- Merges all entries in `st.S` tagged with the same key via `Mer`, tracking accumulated
suspensions `ρ_acc` and effective permutations `π_eff` for each tagged leaf. -/
public theorem vnau_merge_tagged [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Key : Type*} {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    (baseL baseR : Key → Hedge Atom Func IVar HVar)
    (st : State Atom Func IVar HVar) (hP : st.P = ∅) (hinv : StateInv A Δ st)
    (hsol : ∀ e ∈ st.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
      (a, e.var) ∈ st.ctx)
    (hnar : ∀ e ∈ st.S, (∃ t₁, e.lhs = [.term t₁]) → (∃ t₂, e.rhs = [.term t₂]) →
      ∃ x, e.var = .ivar x)
    (items : List (Key × AtomPerm Atom × Var IVar HVar))
    (hitems : ∀ it ∈ items,
      AtomPerm.IsBasedOn A it.2.1 ∧
      ∃ e ∈ st.S, e.var = it.2.2 ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseL it.1)) e.lhs ∧
        AlphaEqHedge Δ (permActHedge it.2.1 (baseR it.1)) e.rhs) :
    ∃ (st' : State Atom Func IVar HVar) (θ : Subst Atom Func IVar HVar)
      (ρ : Var IVar HVar → AtomPerm Atom) (w : Var IVar HVar → Var IVar HVar)
      (items' : List (Key × AtomPerm Atom × Var IVar HVar))
      (hlen : items'.length = items.length),
      VNAUDerivStar A Δ st st' ∧
      st'.P = ∅ ∧
      StateInv A Δ st' ∧
      st'.subst = st.subst.comp θ ∧
      (∀ v, θ.applyVar v = Hedge.ofVar (ρ v) (w v)) ∧
      (∀ e ∈ st'.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
        (a, e.var) ∈ st'.ctx) ∧
      (∀ e ∈ st'.S, (∃ t₁, e.lhs = [.term t₁]) → (∃ t₂, e.rhs = [.term t₂]) →
        ∃ x, e.var = .ivar x) ∧
      (∀ i (hi : i < items.length),
        let it := items[i]
        let it' := items'[i]'(by rw [hlen]; exact hi)
        it'.1 = it.1 ∧
        it'.2.2 = w it.2.2 ∧
        ρ it.2.2 * it'.2.1 = it.2.1 ∧
        AtomPerm.IsBasedOn A it'.2.1 ∧
        ∃ e ∈ st'.S, e.var = it'.2.2 ∧
          AlphaEqHedge Δ (permActHedge it'.2.1 (baseL it'.1)) e.lhs ∧
          AlphaEqHedge Δ (permActHedge it'.2.1 (baseR it'.1)) e.rhs) ∧
      (∀ i j (hi : i < items'.length) (hj : j < items'.length),
        items'[i].1 = items'[j].1 → items'[i].2.2 = items'[j].2.2) := by
  classical
  induction st using (vnau_wellFounded A Δ).induction generalizing items with
  | h st ih =>
    rcases st with ⟨P, S, Γ, σ⟩
    simp only at hP; subst hP
    by_cases hex : ∃ i j, ∃ (hi : i < items.length) (hj : j < items.length),
        items[i].1 = items[j].1 ∧ items[i].2.2 ≠ items[j].2.2
    · rcases hex with ⟨i, j, hi, hj, hkey, hne_v⟩
      rcases hitems items[i] (List.getElem_mem hi) with ⟨hπ₁A, e₁, he₁S, hv₁, hL₁, hR₁⟩
      rcases hitems items[j] (List.getElem_mem hj) with ⟨hπ₂A, e₂, he₂S, hv₂, hL₂, hR₂⟩
      have he₁₂ : e₁ ≠ e₂ := fun h ↦ hne_v (hv₁.symm.trans ((congrArg AUP.var h).trans hv₂))
      let τ : AtomPerm Atom := items[j].2.1 * items[i].2.1⁻¹
      have hτA : AtomPerm.IsBasedOn A τ :=
        AtomPerm.isBasedOn_mul hπ₂A (AtomPerm.isBasedOn_inv hπ₁A)
      have heqL : AlphaEqHedge Δ (permActHedge τ e₁.lhs) e₂.lhs := by
        have h1 : AlphaEqHedge Δ (permActHedge items[i].2.1⁻¹ e₁.lhs) (baseL items[i].1) := by
          have := (alphaEqHedge_permAct Δ items[i].2.1⁻¹ _ _).mpr (alphaEqHedge_symm hL₁)
          simpa [← permActHedge_mul] using this
        have h2 := (alphaEqHedge_permAct Δ items[j].2.1 _ _).mpr h1
        rw [← permActHedge_mul] at h2
        exact alphaEqHedge_trans h2 (by rw [hkey]; exact hL₂)
      have heqR : AlphaEqHedge Δ (permActHedge τ e₁.rhs) e₂.rhs := by
        have h1 : AlphaEqHedge Δ (permActHedge items[i].2.1⁻¹ e₁.rhs) (baseR items[i].1) := by
          have := (alphaEqHedge_permAct Δ items[i].2.1⁻¹ _ _).mpr (alphaEqHedge_symm hR₁)
          simpa [← permActHedge_mul] using this
        have h2 := (alphaEqHedge_permAct Δ items[j].2.1 _ _).mpr h1
        rw [← permActHedge_mul] at h2
        exact alphaEqHedge_trans h2 (by rw [hkey]; exact hR₂)
      have hsort : SortCompat e₁.var e₂.var := by
        rw [sortCompat_iff]
        intro x hx
        rcases (AUP.isWellSorted_iff.mp (hinv.wellSortedS e₂ he₂S)) x hx with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
        have h1L : ∃ s₁, e₁.lhs = [.term s₁] := by
          rcases he₁L : e₁.lhs with _ | ⟨r₁, rs₁⟩
          · rw [he₁L, permActHedge_nil, ht₁] at heqL; simp at heqL
          · rw [he₁L, permActHedge_cons, ht₁, alphaEqHedge_cons_cons] at heqL
            have hrs : rs₁ = [] := by
              have := alphaEqHedge_length heqL.2
              simpa using this
            subst hrs
            cases r₁ with
            | hvar _ _ => simp [permActElem_hvar] at heqL
            | term s₁ => exact ⟨s₁, rfl⟩
        have h1R : ∃ s₂, e₁.rhs = [.term s₂] := by
          rcases he₁R : e₁.rhs with _ | ⟨r₂, rs₂⟩
          · rw [he₁R, permActHedge_nil, ht₂] at heqR; simp at heqR
          · rw [he₁R, permActHedge_cons, ht₂, alphaEqHedge_cons_cons] at heqR
            have hrs : rs₂ = [] := by
              have := alphaEqHedge_length heqR.2
              simpa using this
            subst hrs
            cases r₂ with
            | hvar _ _ => simp [permActElem_hvar] at heqR
            | term s₂ => exact ⟨s₂, rfl⟩
        exact hnar e₁ he₁S h1L h1R
      let S₁ := S.erase e₂
      let S₀ := S₁.erase e₁
      have h₁ : e₁ ∉ S₀ := Finset.notMem_erase _ _
      have hS₁eq : S₀.cons e₁ h₁ = S₁ := by
        simp [S₀, S₁, Finset.cons_eq_insert,
          Finset.insert_erase (Finset.mem_erase.mpr ⟨he₁₂, he₁S⟩)]
      have h₂ : e₂ ∉ S₀.cons e₁ h₁ := by rw [hS₁eq]; exact Finset.notMem_erase _ _
      have hSeq : (S₀.cons e₁ h₁).cons e₂ h₂ = S := by
        rw [Finset.cons_eq_insert, hS₁eq, Finset.insert_erase he₂S]
      let θ₀ := Subst.merSubst (Func := Func) e₁.var e₂.var τ
      let st₁ : State Atom Func IVar HVar :=
        ⟨∅, S₁, instCtx Γ θ₀, σ.comp θ₀⟩
      have hstep : VNAUStep A Δ ⟨∅, S, Γ, σ⟩ st₁ := by
        have hs : VNAUStep A Δ ⟨∅, (S₀.cons e₁ h₁).cons e₂ h₂, Γ, σ⟩
            ⟨∅, S₀.cons e₁ h₁, instCtx Γ θ₀, σ.comp θ₀⟩ :=
          VNAUStep.mer h₁ h₂ hsort hτA heqL heqR
        rw [hSeq, hS₁eq] at hs
        exact hs
      have hinv₁ := (vnau_step_invariant_and_theta hinv hstep).1
      let ρ₀ : Var IVar HVar → AtomPerm Atom := fun v ↦ if v = e₂.var then τ else 1
      let w₀ : Var IVar HVar → Var IVar HVar := fun v ↦ if v = e₂.var then e₁.var else v
      have hθ₀ : ∀ v, θ₀.applyVar v = Hedge.ofVar (ρ₀ v) (w₀ v) := by
        intro v
        by_cases hv : v = e₂.var
        · subst hv; simpa [ρ₀, w₀] using Subst.merSubst_applyVar_self hsort τ
        · simpa [ρ₀, w₀, hv] using Subst.merSubst_applyVar_ne (χ₁ := e₁.var) hv τ
      have hsol₁ : ∀ e ∈ st₁.S, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
          (a, e.var) ∈ st₁.ctx := by
        intro e he a haA hfL hfR
        have he_old : e ∈ S := Finset.mem_of_mem_erase he
        have hne : e.var ≠ e₂.var := fun hEq ↦ (Finset.mem_erase.mp he).1
          (hinv.uniqueVars e (State.mem_allAUPs_iff.mpr (Or.inr he_old)) e₂
            (State.mem_allAUPs_iff.mpr (Or.inr he₂S)) hEq)
        have hmem0 := hsol e he_old a haA hfL hfR
        have h1 := mem_instCtx_of_ofVar hmem0 (hθ₀ e.var)
        simpa [st₁, ρ₀, w₀, hne] using h1
      have hnar₁ : ∀ e ∈ st₁.S, (∃ t₁, e.lhs = [.term t₁]) → (∃ t₂, e.rhs = [.term t₂]) →
          ∃ x, e.var = .ivar x := fun e he ↦ hnar e (Finset.mem_of_mem_erase he)
      let items₁ := items.map fun it ↦
        if it.2.2 = e₂.var then (it.1, τ⁻¹ * it.2.1, e₁.var) else it
      have hitems₁ : ∀ it ∈ items₁, AtomPerm.IsBasedOn A it.2.1 ∧
          ∃ e ∈ st₁.S, e.var = it.2.2 ∧
            AlphaEqHedge Δ (permActHedge it.2.1 (baseL it.1)) e.lhs ∧
            AlphaEqHedge Δ (permActHedge it.2.1 (baseR it.1)) e.rhs := by
        intro it hit
        rcases List.mem_map.mp hit with ⟨it0, hit0, rfl⟩
        rcases hitems it0 hit0 with ⟨hπ0A, e0, he0S, hv0, hL0, hR0⟩
        by_cases hEq : it0.2.2 = e₂.var
        · simp only [hEq, ↓reduceIte]
          have he0_eq : e0 = e₂ :=
            hinv.uniqueVars e0 (State.mem_allAUPs_iff.mpr (Or.inr he0S)) e₂
              (State.mem_allAUPs_iff.mpr (Or.inr he₂S)) (hv0.trans hEq)
          subst he0_eq
          refine ⟨AtomPerm.isBasedOn_mul (AtomPerm.isBasedOn_inv hτA) hπ0A,
            e₁, Finset.mem_erase.mpr ⟨he₁₂, he₁S⟩, rfl, ?_, ?_⟩
          · rw [permActHedge_mul]
            have h1 := (alphaEqHedge_permAct Δ τ⁻¹ _ _).mpr hL0
            have h2 := (alphaEqHedge_permAct Δ τ⁻¹ _ _).mpr (alphaEqHedge_symm heqL)
            exact alphaEqHedge_trans h1 (by simpa [← permActHedge_mul] using h2)
          · rw [permActHedge_mul]
            have h1 := (alphaEqHedge_permAct Δ τ⁻¹ _ _).mpr hR0
            have h2 := (alphaEqHedge_permAct Δ τ⁻¹ _ _).mpr (alphaEqHedge_symm heqR)
            exact alphaEqHedge_trans h1 (by simpa [← permActHedge_mul] using h2)
        · simp only [hEq, ↓reduceIte]
          have he0_ne : e0 ≠ e₂ := fun h ↦ hEq (hv0.symm.trans (congrArg AUP.var h))
          exact ⟨hπ0A, e0, Finset.mem_erase.mpr ⟨he0_ne, he0S⟩, hv0, hL0, hR0⟩
      rcases ih st₁ hstep rfl hinv₁ hsol₁ hnar₁ items₁ hitems₁ with
        ⟨st', θ₁, ρ₁, w₁, items', hlen', hstar, hP', hinv', hσ', hθ₁, hsol', hnar', hspec', huniq'⟩
      have hlen : items'.length = items.length := by simpa [items₁] using hlen'
      refine ⟨st', θ₀.comp θ₁, fun v ↦ ρ₀ v * ρ₁ (w₀ v), fun v ↦ w₁ (w₀ v), items', hlen,
        Relation.ReflTransGen.head hstep hstar, hP', hinv', by rw [hσ', Subst.comp_assoc],
        ?_, hsol', hnar', ?_, huniq'⟩
      · intro v
        rw [Subst.applyVar_comp, hθ₀ v]
        have h1 := hθ₁ (w₀ v)
        cases hw0 : w₀ v with
        | ivar z =>
          rw [hw0, Subst.applyVar_ivar] at h1
          cases hw1 : w₁ (.ivar z) with
          | ivar u =>
            rw [hw1] at h1
            simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq, and_true] at h1
            simp [h1, hw0, hw1]
          | hvar U => rw [hw1] at h1; simp at h1
        | hvar Z =>
          rw [hw0, Subst.applyVar_hvar] at h1
          cases hw1 : w₁ (.hvar Z) with
          | ivar u => rw [hw1] at h1; simp [h1, hw0, hw1]
          | hvar U => rw [hw1] at h1; simp [h1, hw0, hw1]
      · intro k hk
        have hk1 : k < items₁.length := by simpa [items₁] using hk
        rcases hspec' k hk1 with ⟨hk_eq, hw_eq, hmul_eq, hπ_ok, e, heS', hev, hL, hR⟩
        have hit1 : items₁[k] =
            if items[k].2.2 = e₂.var then (items[k].1, τ⁻¹ * items[k].2.1, e₁.var)
            else items[k] := by
          simp [items₁]
        by_cases hEq : items[k].2.2 = e₂.var
        · simp only [hit1, hEq, ↓reduceIte] at hk_eq hw_eq hmul_eq hπ_ok hev hL hR
          refine ⟨hk_eq, by simpa [w₀, hEq] using hw_eq, ?_, hπ_ok, e, heS', hev, hL, hR⟩
          simp only [ρ₀, w₀, hEq, ↓reduceIte]
          rw [mul_assoc, hmul_eq, mul_inv_cancel_left]
        · simp only [hit1, hEq, ↓reduceIte] at hk_eq hw_eq hmul_eq hπ_ok hev hL hR
          refine ⟨hk_eq, by simpa [w₀, hEq] using hw_eq, ?_, hπ_ok, e, heS', hev, hL, hR⟩
          simp only [ρ₀, w₀, hEq, ↓reduceIte, one_mul]
          exact hmul_eq
    · push Not at hex
      refine ⟨⟨∅, S, Γ, σ⟩, Subst.id, fun _ ↦ 1, id, items, rfl, Relation.ReflTransGen.refl,
        rfl, hinv, by simp, fun v ↦ by cases v <;> simp, hsol, hnar, ?_, hex⟩
      intro i hi
      rcases hitems items[i] (List.getElem_mem hi) with ⟨hπA, e, heS, hv, hL, hR⟩
      exact ⟨rfl, rfl, one_mul _, hπA, e, heS, hv, hL, hR⟩

end CompletenessPhases

end Papers.arxiv_2509_25023
