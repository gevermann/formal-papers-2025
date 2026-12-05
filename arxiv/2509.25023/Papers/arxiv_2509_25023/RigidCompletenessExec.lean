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

public import Papers.arxiv_2509_25023.RigidCompletenessPlan

/-!
# Plan Execution Phase for `VNAU_R` Completeness

This module formalizes Phase 1 (`vnaur_executePlan`) of the `VNAU_R` completeness proof
(Section 5 of Baumgartner and Kutsia, `arXiv:2509.25023`), translating any valid `PlanR` into an
explicit `VNAU_R` derivation.

## Main results

- `vnaur_executePlan`: executing a valid `PlanR` on a pending AUP in `VNAU_R`.
-/

public section

namespace Papers.arxiv_2509_25023

section RigidCompletenessExec

variable {Atom Func IVar HVar : Type*}

private theorem notMem_of_var_notMem_usedVarsR [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {P₀ S : Finset (AUP Atom Func IVar HVar)}
    {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
    {e₀ e : AUP Atom Func IVar HVar} {hmem : e₀ ∉ P₀}
    (hfr : e.var ∉ State.usedVars Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩) :
    e ∉ P₀ := by
  intro he
  apply hfr
  exact State.mem_usedVars_iff.mpr
    (Or.inl ⟨e, Finset.mem_cons_of_mem (hb := hmem) he, AUP.var_mem_vars e⟩)

private theorem applyHedge_buildHedge_of_fix
    {θ : Subst Atom Func IVar HVar}
    (p' : PlanR Atom Func) (vs' : List (AtomPerm Atom × Var IVar HVar))
    (hwt' : PlanR.WellTyped p' vs')
    (hfv : ∀ pr ∈ vs', θ.applyVar pr.2 = Hedge.ofVar 1 pr.2) :
    θ.applyHedge (PlanR.buildHedge p' vs') = PlanR.buildHedge p' vs' := by
  have hall : ∀ n : ℕ,
      (∀ (p : PlanR Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
        p.size ≤ n → PlanR.WellTyped p vs →
        (∀ pr ∈ vs, θ.applyVar pr.2 = Hedge.ofVar 1 pr.2) →
        θ.applyHedge (PlanR.buildHedge p vs) = PlanR.buildHedge p vs) ∧
      (∀ (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
        PlanR.sizeList ps ≤ n → PlanR.WellTypedList ps vs →
        (∀ pr ∈ vs, θ.applyVar pr.2 = Hedge.ofVar 1 pr.2) →
        θ.applyHedge (PlanR.buildHedgeList ps vs) = PlanR.buildHedgeList ps vs) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ h _ _ ↦ by cases p <;> simp at h,
        fun ps _ h _ _ ↦ by cases ps <;> simp at h⟩
    | succ k ihk =>
      refine ⟨fun p vs hp hwt hf ↦ ?_, fun ps vs hps hwt hf ↦ ?_⟩
      · cases p with
        | triT a => simp
        | triH => simp
        | decT f sub =>
          simp [ihk.1 sub vs (by simp at hp; omega) ((PlanR.wellTyped_decT_iff _ _ _).mp hwt) hf]
        | decR al subs =>
          simp [ihk.2 subs vs (by simp at hp; omega) ((PlanR.wellTyped_decR_iff _ _ _).mp hwt) hf]
        | absT c sub =>
          rcases (PlanR.wellTyped_absT_iff _ _ _).mp hwt with ⟨hwt_s, t, ht⟩
          have hsub := ihk.1 sub vs (by simp at hp; omega) hwt_s hf
          rw [ht] at hsub
          rw [PlanR.buildHedge_absT _ _ _ ht]
          simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_abs,
            Subst.applyHedge_nil, List.append_nil]
          simp only [Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyHedge_nil,
            List.append_nil, List.cons.injEq, HedgeElem.term.injEq, and_true] at hsub
          rw [hsub]
        | solT =>
          have hl := (PlanR.wellTyped_solT_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, _⟩; · simp at hl
          have hv1 := hf (π, v) (List.mem_cons_self ..)
          cases v with
          | ivar x =>
            simp only [Subst.applyVar_ivar, Hedge.ofVar_ivar, List.cons.injEq,
              HedgeElem.term.injEq, and_true] at hv1
            simp [hv1]
          | hvar X =>
            simp only [Subst.applyVar_hvar, Hedge.ofVar_hvar] at hv1
            simp [hv1]
        | solR =>
          have hl := (PlanR.wellTyped_solR_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, _⟩; · simp at hl
          have hv1 := hf (π, v) (List.mem_cons_self ..)
          cases v with
          | ivar x =>
            simp only [Subst.applyVar_ivar, Hedge.ofVar_ivar, List.cons.injEq,
              HedgeElem.term.injEq, and_true] at hv1
            simp [hv1]
          | hvar X =>
            simp only [Subst.applyVar_hvar, Hedge.ofVar_hvar] at hv1
            simp [hv1]
      · cases ps with
        | nil => simp
        | cons hd tl =>
          rcases (PlanR.wellTypedList_cons_iff _ _ _).mp hwt with ⟨h1, h2⟩
          rw [PlanR.buildHedgeList_cons, Subst.applyHedge_append,
            ihk.1 hd _ (by simp at hps; omega) h1
              (fun pr hpr ↦ hf pr (List.mem_of_mem_take hpr)),
            ihk.2 tl _ (by simp at hps; omega) h2
              (fun pr hpr ↦ hf pr (List.mem_of_mem_drop hpr))]
  exact (hall p'.size).1 p' vs' le_rfl hwt' hfv

/-- Execute a valid `PlanR` on a pending AUP `⟨χ, s, q⟩` in `VNAU_R`. -/
public theorem vnaur_executePlan [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {p : PlanR Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : PlanR.Valid A R Δ p s q ls) :
    ∀ {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
      (hmem : ⟨χ, s, q⟩ ∉ P₀),
      StateInv A Δ ⟨P₀.cons ⟨χ, s, q⟩ hmem, S, Γ, σ⟩ →
      ((s = [] ∧ q = []) ∨ ¬ (s.length = 1 ∧ q.length = 1) → ∃ X, χ = .hvar X) →
      ∃ (S_out : Finset (AUP Atom Func IVar HVar)) (Γ_out : FreshCtx Atom IVar HVar)
        (σ_out θ : Subst Atom Func IVar HVar) (entries : List (AUP Atom Func IVar HVar))
        (hlen_ent : entries.length = ls.length),
        VNAURDerivStar A R Δ ⟨P₀.cons ⟨χ, s, q⟩ hmem, S, Γ, σ⟩ ⟨P₀, S_out, Γ_out, σ_out⟩ ∧
        StateInv A Δ ⟨P₀, S_out, Γ_out, σ_out⟩ ∧
        σ_out = σ.comp θ ∧
        Γ ⊆ Γ_out ∧
        PlanR.WellTyped p (entries.map fun e ↦ (1, e.var)) ∧
        θ.applyVar χ = PlanR.buildHedge p (entries.map fun e ↦ (1, e.var)) ∧
        (∀ e, (e ∈ P₀ ∨ e ∈ S) → θ.applyVar e.var = Hedge.ofVar 1 e.var) ∧
        (∀ e, e ∈ S_out ↔ e ∈ S ∨ e ∈ entries) ∧
        (∀ e ∈ entries, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
          (a, e.var) ∈ Γ_out) ∧
        (∀ k (hk : k < ls.length),
          (entries[k]'(by omega)).lhs = ls[k].1 ∧ (entries[k]'(by omega)).rhs = ls[k].2) := by
  classical
  induction hv with
  | triT a =>
    intro P₀ S Γ σ χ hmem hinv _
    let θ := Subst.singleVarTerm (Func := Func) (HVar := HVar) χ (.atom a)
    have hstep : VNAURStep A R Δ ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp θ⟩ := VNAURStep.triT hmem
    refine ⟨S, Γ, σ.comp θ, θ, [], rfl, Relation.ReflTransGen.single hstep,
      (vnaur_step_invariant_and_theta hinv hstep).1, rfl, Finset.Subset.refl _,
      PlanR.wellTyped_triT a _, ?_, ?_, fun _ ↦ by simp, (fun _ h ↦ by cases h),
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    · simp [θ, Subst.singleVarTerm_applyVar_self]
    · intro e he
      have hne : e.var ≠ χ := fun hEq ↦ by
        rcases he with hP | hS
        · exact hmem (hinv.uniqueVars e
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP)))
            ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) hEq ▸ hP)
        · exact hinv.disjointPS ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩
            (Finset.mem_cons_self (h := hmem) _ _) e hS hEq.symm
      exact Subst.singleVarTerm_applyVar_ne hne (.atom a)
  | triH =>
    intro P₀ S Γ σ χ hmem hinv hsort
    rcases hsort (Or.inl ⟨rfl, rfl⟩) with ⟨X, rfl⟩
    let θ := Subst.singleHVar (Atom := Atom) (Func := Func) (IVar := IVar) X []
    have hstep : VNAURStep A R Δ ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp θ⟩ := VNAURStep.triH hmem
    refine ⟨S, Γ, σ.comp θ, θ, [], rfl, Relation.ReflTransGen.single hstep,
      (vnaur_step_invariant_and_theta hinv hstep).1, rfl, Finset.Subset.refl _,
      PlanR.wellTyped_triH _, ?_, ?_, fun _ ↦ by simp, (fun _ h ↦ by cases h),
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    · simp [θ]
    · intro e he
      have hne : e.var ≠ .hvar X := fun hEq ↦ by
        rcases he with hP | hS
        · exact hmem (hinv.uniqueVars e
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP)))
            ⟨.hvar X, [], []⟩
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) hEq ▸ hP)
        · exact hinv.disjointPS ⟨.hvar X, [], []⟩
            (Finset.mem_cons_self (h := hmem) _ _) e hS hEq.symm
      cases hv : e.var with
      | ivar z => simp [θ]
      | hvar Z =>
        have hZX : Z ≠ X := fun h ↦ hne (hv.trans (congrArg Var.hvar h))
        simp [θ, hZX]
  | decT f s q sub ls _ ih =>
    intro P₀ S Γ σ χ hmem hinv _
    let st0 : State Atom Func IVar HVar :=
      ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩
    let Y : HVar := freshHVar (State.usedVars Δ st0)
    have hfrY : Var.hvar Y ∉ State.usedVars Δ st0 := freshHVar_notMem _
    have hY : ⟨.hvar Y, s, q⟩ ∉ P₀ := notMem_of_var_notMem_usedVarsR hfrY
    let θ₀ : Subst Atom Func IVar HVar := Subst.singleVarTerm χ (.app f [.hvar 1 Y])
    have hstep : VNAURStep A R Δ st0 ⟨P₀.cons ⟨.hvar Y, s, q⟩ hY, S, Γ, σ.comp θ₀⟩ :=
      VNAURStep.decT hmem hfrY hY
    have hinv1 := (vnaur_step_invariant_and_theta hinv hstep).1
    rcases ih hY hinv1 (fun _ ↦ ⟨Y, rfl⟩) with
      ⟨S_out, Γ_out, σ_out, θ₁, entries, hlen, hstar, hinv_out, hσ_out, hΓsub, hwt, hθ₁Y,
       hfix₁, hSout, hfr_out, hpt⟩
    refine ⟨S_out, Γ_out, σ_out, θ₀.comp θ₁, entries, hlen,
      Relation.ReflTransGen.head hstep hstar, hinv_out, by rw [hσ_out, Subst.comp_assoc],
      hΓsub, (PlanR.wellTyped_decT_iff f sub _).mpr hwt, ?_, ?_, hSout, hfr_out, hpt⟩
    · rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self]
      simp [← Subst.applyVar_hvar θ₁, hθ₁Y]
    · intro e he
      have hne : e.var ≠ χ := fun hEq ↦ by
        rcases he with hP | hS
        · exact hmem (hinv.uniqueVars e
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP)))
            ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) hEq ▸ hP)
        · exact hinv.disjointPS ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩
            (Finset.mem_cons_self (h := hmem) _ _) e hS hEq.symm
      rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hne]
      have h1 := hfix₁ e he
      cases hv : e.var <;> rw [hv] at h1 <;> simpa using h1
  | absT a b c t₁ t₂ sub ls hcA hfc₁ hfc₂ _ ih =>
    intro P₀ S Γ σ χ hmem hinv _
    let st0 : State Atom Func IVar HVar :=
      ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
    let y : IVar := freshIVar (State.usedVars Δ st0)
    have hfry : Var.ivar y ∉ State.usedVars Δ st0 := freshIVar_notMem _
    have hy : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
        [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀ :=
      notMem_of_var_notMem_usedVarsR hfry
    let θ₀ : Subst Atom Func IVar HVar := Subst.singleVarTerm χ (.abs c (.ivar 1 y))
    have hstep : VNAURStep A R Δ st0
        ⟨P₀.cons ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
          [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy, S, Γ, σ.comp θ₀⟩ :=
      VNAURStep.absT hmem hcA hfc₁ hfc₂ hfry hy
    have hinv1 := (vnaur_step_invariant_and_theta hinv hstep).1
    rcases ih hy hinv1 (fun h ↦ by
        rcases h with ⟨h1, _⟩ | h2
        · cases h1
        · exact (h2 ⟨rfl, rfl⟩).elim) with
      ⟨S_out, Γ_out, σ_out, θ₁, entries, hlen, hstar, hinv_out, hσ_out, hΓsub, hwt, hθ₁y,
       hfix₁, hSout, hfr_out, hpt⟩
    have ht_eq : PlanR.buildHedge sub (entries.map fun e ↦ (1, e.var)) =
        [.term (θ₁.ivarMap y)] := by
      rw [← hθ₁y, Subst.applyVar_ivar]
    refine ⟨S_out, Γ_out, σ_out, θ₀.comp θ₁, entries, hlen,
      Relation.ReflTransGen.head hstep hstar, hinv_out, by rw [hσ_out, Subst.comp_assoc],
      hΓsub, (PlanR.wellTyped_absT_iff c sub _).mpr ⟨hwt, θ₁.ivarMap y, ht_eq⟩, ?_, ?_,
      hSout, hfr_out, hpt⟩
    · rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_self,
        PlanR.buildHedge_absT c sub _ ht_eq]
      simp
    · intro e he
      have hne : e.var ≠ χ := fun hEq ↦ by
        rcases he with hP | hS
        · exact hmem (hinv.uniqueVars e
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP)))
            ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) hEq ▸ hP)
        · exact hinv.disjointPS ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩
            (Finset.mem_cons_self (h := hmem) _ _) e hS hEq.symm
      rw [Subst.applyVar_comp, Subst.singleVarTerm_applyVar_ne hne]
      have h1 := hfix₁ e he
      cases hv : e.var <;> rw [hv] at h1 <;> simpa using h1
  | solT r₁ r₂ hcond =>
    intro P₀ S Γ σ χ hmem hinv _
    let e₀ : AUP Atom Func IVar HVar := ⟨χ, [r₁], [r₂]⟩
    have hS' : ∀ e, e ∈ insert e₀ S ↔ e = e₀ ∨ e ∈ S := fun _ ↦ Finset.mem_insert
    have hstep : VNAURStep A R Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
        ⟨P₀, insert e₀ S, solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩ :=
      VNAURStep.solT hmem hcond hS'
    refine ⟨insert e₀ S, solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ, Subst.id, [e₀], rfl,
      Relation.ReflTransGen.single hstep, (vnaur_step_invariant_and_theta hinv hstep).1,
      (Subst.comp_id σ).symm, Finset.subset_union_right,
      (PlanR.wellTyped_solT_iff _).mpr rfl, ?_, fun e _ ↦ by cases e.var <;> simp,
      fun e ↦ by simp [e₀, or_comm], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, PlanR.buildHedge_solT]
      cases χ <;> simp [e₀]
    · intro e he a haA hfL hfR
      rcases List.mem_singleton.mp he with rfl
      exact Finset.mem_union_left _ (mem_solFreshCtx.mpr ⟨rfl, haA, hfL, hfR⟩)
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [e₀]
  | solR s q hcond =>
    intro P₀ S Γ σ χ hmem hinv hsort
    rcases hsort (Or.inr (solRCond_iff.mp hcond).2.1) with ⟨X, rfl⟩
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, s, q⟩
    have hS' : ∀ e, e ∈ insert e₀ S ↔ e = e₀ ∨ e ∈ S := fun _ ↦ Finset.mem_insert
    have hstep : VNAURStep A R Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
        ⟨P₀, insert e₀ S, solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩ :=
      VNAURStep.solR hmem hcond hS'
    refine ⟨insert e₀ S, solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ, Subst.id, [e₀], rfl,
      Relation.ReflTransGen.single hstep, (vnaur_step_invariant_and_theta hinv hstep).1,
      (Subst.comp_id σ).symm, Finset.subset_union_right,
      (PlanR.wellTyped_solR_iff _).mpr rfl, ?_, fun e _ ↦ by cases e.var <;> simp,
      fun e ↦ by simp [e₀, or_comm], ?_, ?_⟩
    · simp [e₀]
    · intro e he a haA hfL hfR
      rcases List.mem_singleton.mp he with rfl
      exact Finset.mem_union_left _ (mem_solFreshCtx.mpr ⟨rfl, haA, hfL, hfR⟩)
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [e₀]
  | decR s q al subs lss hnsing hal hne hlen_s hlss hv_k ih =>
    intro P₀ S Γ σ χ hmem hinv hsort
    rcases hsort (Or.inr hnsing) with ⟨X, rfl⟩
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, s, q⟩
    obtain ⟨Ys, hYs_len, hYs_nodup, hYs_fr⟩ :
        ∃ Ys : List HVar, Ys.length = 2 * al.length + 1 ∧ Ys.Nodup ∧
          ∀ Y ∈ Ys, Var.hvar Y ∉ State.usedVars Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩ :=
      ⟨freshHVarList _ _, freshHVarList_length _ _, freshHVarList_nodup _ _,
        freshHVarList_notMem _ _⟩
    obtain ⟨news, hnews_def⟩ :
        ∃ news : List (AUP Atom Func IVar HVar), news = decRAUPs Ys al s q := ⟨_, rfl⟩
    have hnews_len : news.length = 2 * al.length + 1 := by
      rw [hnews_def]; exact decRAUPs_length hYs_len
    have hnews_get : ∀ m (hm : m < 2 * al.length + 1),
        news[m]'(by omega) = ⟨.hvar (Ys[m]'(by omega)),
          ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).1,
          ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).2⟩ := fun m hm ↦ by
      subst hnews_def; exact decRAUPs_getElem (s := s) (q := q) hYs_len m hm
    let θ₀ : Subst Atom Func IVar HVar := Subst.singleHVar X (Ys.map (HedgeElem.hvar 1))
    have hP₁ : ∀ e, e ∈ P₀ ∪ news.toFinset ↔ e ∈ P₀ ∨ e ∈ decRAUPs Ys al s q := fun e ↦ by
      simp [hnews_def]
    have hstep0 : VNAURStep A R Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
        ⟨P₀ ∪ news.toFinset, S, Γ, σ.comp θ₀⟩ :=
      VNAURStep.decR hmem hnsing hal hne hYs_len hYs_nodup hYs_fr hP₁
    have hinv1 := (vnaur_step_invariant_and_theta hinv hstep0).1
    have hnews_not_P₀ : ∀ a ∈ news, a ∉ P₀ := fun a ha ↦ by
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      have hk' : k < 2 * al.length + 1 := by omega
      have hfr : news[k].var ∉ State.usedVars Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩ := by
        rw [hnews_get k hk']
        exact hYs_fr (Ys[k]'(by omega)) (List.getElem_mem (by omega))
      exact notMem_of_var_notMem_usedVarsR hfr
    have hnews_nodup : news.Nodup := by rw [hnews_def]; exact decRAUPs_nodup hYs_nodup
    -- Sequentially execute the suffix `m .. 2*al.length` of `subs` on `news`.
    have hdown : ∀ (d : ℕ) (hd : d ≤ 2 * al.length + 1) (m : ℕ),
        m = (2 * al.length + 1) - d →
        ∀ (S_cur : Finset (AUP Atom Func IVar HVar)) (Γ_cur : FreshCtx Atom IVar HVar)
          (σ_cur : Subst Atom Func IVar HVar),
          StateInv A Δ ⟨P₀ ∪ (news.drop m).toFinset, S_cur, Γ_cur, σ_cur⟩ →
          ∃ (S_out : Finset (AUP Atom Func IVar HVar)) (Γ_out : FreshCtx Atom IVar HVar)
            (σ_out θ : Subst Atom Func IVar HVar) (entries : List (AUP Atom Func IVar HVar))
            (hlen_ent : entries.length = ((lss.drop m).flatMap id).length),
            VNAURDerivStar A R Δ ⟨P₀ ∪ (news.drop m).toFinset, S_cur, Γ_cur, σ_cur⟩
              ⟨P₀, S_out, Γ_out, σ_out⟩ ∧
            StateInv A Δ ⟨P₀, S_out, Γ_out, σ_out⟩ ∧
            σ_out = σ_cur.comp θ ∧
            Γ_cur ⊆ Γ_out ∧
            PlanR.WellTypedList (subs.drop m) (entries.map fun e ↦ (1, e.var)) ∧
            θ.applyHedge ((Ys.drop m).map (HedgeElem.hvar 1)) =
              PlanR.buildHedgeList (subs.drop m) (entries.map fun e ↦ (1, e.var)) ∧
            (∀ e, (e ∈ P₀ ∨ e ∈ S_cur) → θ.applyVar e.var = Hedge.ofVar 1 e.var) ∧
            (∀ e, e ∈ S_out ↔ e ∈ S_cur ∨ e ∈ entries) ∧
            (∀ e ∈ entries, ∀ a ∈ A, FreshHedge Δ a e.lhs → FreshHedge Δ a e.rhs →
              (a, e.var) ∈ Γ_out) ∧
            (∀ k (hk : k < ((lss.drop m).flatMap id).length),
              (entries[k]'(by omega)).lhs = ((lss.drop m).flatMap id)[k].1 ∧
              (entries[k]'(by omega)).rhs = ((lss.drop m).flatMap id)[k].2) := by
      intro d
      induction d with
      | zero =>
        intro _ m hm S_cur Γ_cur σ_cur hinv_c
        have hm' : m = 2 * al.length + 1 := by omega
        subst hm'
        have hn : news.drop (2 * al.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hl : lss.drop (2 * al.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hs : subs.drop (2 * al.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have hY : Ys.drop (2 * al.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
        simp only [hn, hl, hs, hY, List.toFinset_nil, Finset.union_empty, List.flatMap_nil,
          List.length_nil, List.map_nil] at hinv_c ⊢
        exact ⟨S_cur, Γ_cur, σ_cur, Subst.id, [], rfl, Relation.ReflTransGen.refl, hinv_c,
          (Subst.comp_id _).symm, Finset.Subset.refl _, PlanR.wellTypedList_nil _, by simp,
          fun e _ ↦ by cases e.var <;> simp, fun _ ↦ by simp,
          (fun _ h ↦ by cases h), fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
      | succ d ihd =>
        intro hd m hm_eq S_cur Γ_cur σ_cur hinv_c
        have hm : m < 2 * al.length + 1 := by omega
        have hm1 : m + 1 = (2 * al.length + 1) - d := by omega
        have hdrop_news : news.drop m = news[m]'(by omega) :: news.drop (m + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hdrop_subs : subs.drop m = subs[m]'(by omega) :: subs.drop (m + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hdrop_lss : lss.drop m = lss[m]'(by omega) :: lss.drop (m + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hdrop_Ys : Ys.drop m = Ys[m]'(by omega) :: Ys.drop (m + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hget_m := hnews_get m hm
        let P_rest := P₀ ∪ (news.drop (m + 1)).toFinset
        have hnot_rest : news[m]'(by omega) ∉ P_rest := by
          intro hm_r
          rcases Finset.mem_union.mp hm_r with hP | htl
          · exact hnews_not_P₀ _ (List.getElem_mem (by omega)) hP
          · have hnd : (news.drop m).Nodup := hnews_nodup.sublist (List.drop_sublist _ _)
            rw [hdrop_news, List.nodup_cons] at hnd
            exact hnd.1 (List.mem_toFinset.mp htl)
        have hPeq : P_rest.cons (news[m]'(by omega)) hnot_rest =
            P₀ ∪ (news.drop m).toFinset := by
          ext e
          simp only [P_rest, hdrop_news, List.toFinset_cons, Finset.mem_cons, Finset.mem_union,
            Finset.mem_insert]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases h with rfl | hP | htl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hP
            · exact Or.inr (Or.inr htl)
          · rcases h with hP | rfl | htl
            · exact Or.inr (Or.inl hP)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htl)
        have hnot_rest' : ⟨.hvar (Ys[m]'(by omega)),
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).1,
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).2⟩ ∉ P_rest := by
          rw [← hget_m]; exact hnot_rest
        have hPeq' : P_rest.cons ⟨.hvar (Ys[m]'(by omega)),
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).1,
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).2⟩ hnot_rest' =
            P₀ ∪ (news.drop m).toFinset := by
          rw [← hPeq]
          congr 1
          exact hget_m.symm
        have hinv_m : StateInv A Δ ⟨P_rest.cons ⟨.hvar (Ys[m]'(by omega)),
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).1,
            ((alignPieces al s q)[m]'(by rw [alignPieces_length]; exact hm)).2⟩ hnot_rest',
            S_cur, Γ_cur, σ_cur⟩ := by
          rw [hPeq']; exact hinv_c
        rcases ih m hm hnot_rest' hinv_m (fun _ ↦ ⟨Ys[m]'(by omega), rfl⟩) with
          ⟨S₁, Γ₁, σ₁, θ₁, ent₁, hlen₁, hstar₁, hinv₁, hσ₁, hΓsub₁, hwt₁, hθ₁_m, hfix₁,
           hS₁, hfr₁, hpt₁⟩
        have hstar₁' : VNAURDerivStar A R Δ
            ⟨P₀ ∪ (news.drop m).toFinset, S_cur, Γ_cur, σ_cur⟩ ⟨P_rest, S₁, Γ₁, σ₁⟩ := by
          rw [← hPeq']; exact hstar₁
        rcases ihd (by omega) (m + 1) hm1 S₁ Γ₁ σ₁ hinv₁ with
          ⟨S₂, Γ₂, σ₂, θ₂, ent₂, hlen₂, hstar₂, hinv₂, hσ₂, hΓsub₂, hwt₂, hθ₂_tl, hfix₂,
           hS₂, hfr₂, hpt₂⟩
        have hlen_tot : (ent₁ ++ ent₂).length = ((lss.drop m).flatMap id).length := by
          rw [List.length_append, hlen₁, hlen₂, hdrop_lss, List.flatMap_cons, id_eq,
            List.length_append]
        have hθ₁_ent₁_fix : ∀ e ∈ ent₁, θ₂.applyVar e.var = Hedge.ofVar 1 e.var := fun e he ↦
          hfix₂ e (Or.inr ((hS₁ e).mpr (Or.inr he)))
        have hθ₂_build₁ : θ₂.applyHedge (PlanR.buildHedge (subs[m]'(by omega))
            (ent₁.map fun e ↦ (1, e.var))) =
            PlanR.buildHedge (subs[m]'(by omega)) (ent₁.map fun e ↦ (1, e.var)) :=
          applyHedge_buildHedge_of_fix _ _ hwt₁ (fun pr hpr ↦ by
            rcases List.mem_map.mp hpr with ⟨e, he, rfl⟩
            exact hθ₁_ent₁_fix e he)
        have hθ₁_Ys_tl : θ₁.applyHedge ((Ys.drop (m + 1)).map (HedgeElem.hvar 1)) =
            (Ys.drop (m + 1)).map (HedgeElem.hvar 1) := by
          have haux : ∀ (ys : List HVar), (∀ Y ∈ ys, ∃ a ∈ P_rest, a.var = .hvar Y) →
              θ₁.applyHedge (ys.map (HedgeElem.hvar 1)) = ys.map (HedgeElem.hvar 1) := by
            intro ys hmem_y
            induction ys with
            | nil => simp
            | cons Y rest ihy =>
              rcases hmem_y Y (List.mem_cons_self ..) with ⟨a, haP, hav⟩
              have hf := hfix₁ a (Or.inl haP)
              rw [hav, Subst.applyVar_hvar] at hf
              simp only [List.map_cons, Subst.applyHedge_cons, Subst.applyElem_hvar,
                permActHedge_one]
              rw [hf, ihy (fun Z hZ ↦ hmem_y Z (List.mem_cons_of_mem _ hZ))]
              simp
          refine haux (Ys.drop (m + 1)) (fun Y hY ↦ ?_)
          rcases List.getElem_of_mem hY with ⟨j, hj, rfl⟩
          have hjm : m + 1 + j < 2 * al.length + 1 := by simp at hj; omega
          have hgm := hnews_get (m + 1 + j) hjm
          refine ⟨news[m + 1 + j]'(by omega), Finset.mem_union_right _ (List.mem_toFinset.mpr ?_),
            by rw [hgm, List.getElem_drop]⟩
          have hlt : j < (news.drop (m + 1)).length := by simp [hnews_len]; omega
          have hEq : (news.drop (m + 1))[j]'hlt = news[m + 1 + j]'(by omega) := List.getElem_drop
          rw [← hEq]
          exact List.getElem_mem hlt
        have hlc_m : (ent₁.map fun e ↦ ((1 : AtomPerm Atom), e.var)).length =
            (subs[m]'(by omega)).leafCount := by
          rw [List.length_map, hlen₁, (hv_k m hm).length_eq]
        refine ⟨S₂, Γ₂, σ₂, θ₁.comp θ₂, ent₁ ++ ent₂, hlen_tot,
          hstar₁'.trans hstar₂, hinv₂, by rw [hσ₂, hσ₁, Subst.comp_assoc],
          hΓsub₁.trans hΓsub₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hdrop_subs, PlanR.wellTypedList_cons_iff, List.map_append,
            List.take_left' hlc_m, List.drop_left' hlc_m]
          exact ⟨hwt₁, hwt₂⟩
        · rw [hdrop_Ys, hdrop_subs, List.map_cons, List.map_append, PlanR.buildHedgeList_cons,
            List.take_left' hlc_m, List.drop_left' hlc_m, Subst.applyHedge_comp,
            Subst.applyHedge_cons, Subst.applyElem_hvar, permActHedge_one,
            ← Subst.applyVar_hvar θ₁, hθ₁_m, hθ₁_Ys_tl, Subst.applyHedge_append,
            hθ₂_build₁, hθ₂_tl]
        · intro e he
          have h1 : θ₁.applyVar e.var = Hedge.ofVar 1 e.var := by
            rcases he with hP | hS
            · exact hfix₁ e (Or.inl (Finset.mem_union_left _ hP))
            · exact hfix₁ e (Or.inr hS)
          have h2 : θ₂.applyVar e.var = Hedge.ofVar 1 e.var := by
            rcases he with hP | hS
            · exact hfix₂ e (Or.inl hP)
            · exact hfix₂ e (Or.inr ((hS₁ e).mpr (Or.inl hS)))
          rw [Subst.applyVar_comp, h1]
          cases hv : e.var <;> rw [hv] at h2 <;> simpa using h2
        · intro e; rw [hS₂, hS₁, List.mem_append]; exact or_assoc
        · intro e he a haA hfL hfR
          rcases List.mem_append.mp he with he₁ | he₂
          · exact hΓsub₂ (hfr₁ e he₁ a haA hfL hfR)
          · exact hfr₂ e he₂ a haA hfL hfR
        · intro k hk
          have hk_eq : (lss.drop m).flatMap id =
              lss[m]'(by omega) ++ (lss.drop (m + 1)).flatMap id := by
            rw [hdrop_lss, List.flatMap_cons, id_eq]
          have hget_f : ((lss.drop m).flatMap id)[k]'hk =
              (lss[m]'(by omega) ++ (lss.drop (m + 1)).flatMap id)[k]'(by
                rw [← hk_eq]; exact hk) := by
            have hcongr : ∀ {l₁ l₂ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
                (_ : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
                l₁[i]'h1 = l₂[i]'h2 := by rintro _ _ rfl _ _ _; rfl
            exact hcongr hk_eq k hk _
          rw [hget_f]
          by_cases hk0 : k < (lss[m]'(by omega)).length
          · have hk_e1 : k < ent₁.length := by omega
            rw [List.getElem_append_left hk_e1, List.getElem_append_left hk0]
            exact hpt₁ k hk0
          · have hge1 : (lss[m]'(by omega)).length ≤ k := Nat.le_of_not_lt hk0
            have hge2 : ent₁.length ≤ k := by omega
            have hk1 : k - (lss[m]'(by omega)).length <
                ((lss.drop (m + 1)).flatMap id).length := by
              rw [hk_eq, List.length_append] at hk; omega
            rw [List.getElem_append_right hge2, List.getElem_append_right hge1]
            have hsub_eq : k - ent₁.length = k - (lss[m]'(by omega)).length := by omega
            simp only [hsub_eq]
            exact hpt₂ (k - (lss[m]'(by omega)).length) hk1
    rcases hdown (2 * al.length + 1) (le_refl _) 0 (by omega) S Γ (σ.comp θ₀)
        (by simpa [List.drop_zero] using hinv1) with
      ⟨S_out, Γ_out, σ_out, θ_rest, entries, hlen_ent, hstar_rest, hinv_out, hσ_out, hΓsub,
       hwt_list, hθ_Ys, hfix_rest, hSout, hfr_out, hpt_out⟩
    simp only [List.drop_zero] at hlen_ent hstar_rest hwt_list hθ_Ys hpt_out
    refine ⟨S_out, Γ_out, σ_out, θ₀.comp θ_rest, entries, hlen_ent,
      Relation.ReflTransGen.head hstep0 hstar_rest, hinv_out,
      by rw [hσ_out, Subst.comp_assoc], hΓsub,
      (PlanR.wellTyped_decR_iff al subs _).mpr hwt_list, ?_, ?_, hSout, hfr_out, hpt_out⟩
    · rw [Subst.applyVar_comp]
      simpa [θ₀, PlanR.buildHedge_decR] using hθ_Ys
    · intro e he
      have hne : e.var ≠ .hvar X := fun hEq ↦ by
        rcases he with hP | hS
        · have he_eq := hinv.uniqueVars e
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_of_mem (hb := hmem) hP))) e₀
            (State.mem_allAUPs_iff.mpr (Or.inl (Finset.mem_cons_self (h := hmem) _ _))) hEq
          rw [he_eq] at hP
          exact hmem hP
        · exact hinv.disjointPS e₀ (Finset.mem_cons_self (h := hmem) _ _) e hS hEq.symm
      have hθ₀v : θ₀.applyVar e.var = Hedge.ofVar 1 e.var := by
        cases hv : e.var with
        | ivar z => simp [θ₀]
        | hvar Z =>
          have hZX : Z ≠ X := fun h ↦ hne (hv.trans (congrArg Var.hvar h))
          simp [θ₀, hZX]
      rw [Subst.applyVar_comp, hθ₀v]
      have h1 := hfix_rest e he
      cases hv : e.var <;> rw [hv] at h1 <;> simpa using h1

end RigidCompletenessExec

end Papers.arxiv_2509_25023
