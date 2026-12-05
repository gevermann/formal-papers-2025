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

public import Papers.arxiv_2509_25023.VNAU

/-!
# State Invariant (Lemma 1) and Soundness (Theorem 2) for `VNAU`

This module formalizes the store substitutions `σ_L(M)` and `σ_R(M)`, the reachable-state
invariant `StateInv`, **Lemma 1** (`lem:state-invariant`), and **Theorem 2 (Soundness)**
(`thm:soundness`) of Baumgartner and Kutsia (`arXiv:2509.25023`, Section 4).

## Main definitions

- `sigmaL`, `sigmaR`: left and right substitutions extracted from a finite set of AUPs.
- `StateInv`: well-formedness and generalization invariant of reachable `VNAU` states.

## Main results

- `vnau_step_invariant_and_theta`: single-step preservation of `StateInv` and reconstruction
  via incremental substitution `θ`.
- `vnau_state_invariant` (Lemma 1).
- `vnau_soundness` (Theorem 2).
-/

public section

namespace Papers.arxiv_2509_25023

section Soundness

variable {Atom Func IVar HVar : Type*}

private theorem allAUPs_eq_union [DecidableEq (AUP Atom Func IVar HVar)]
    (st : State Atom Func IVar HVar) : st.allAUPs = st.P ∪ st.S := by
  ext e; simp [State.mem_allAUPs_iff]

/-- Left substitution `σ_L(M) = {χ ↦ l | χ : l ≜ r ∈ M}` constructed from a finite AUP set `M`. -/
public noncomputable def sigmaL (M : Finset (AUP Atom Func IVar HVar)) :
    Subst Atom Func IVar HVar where
  ivarMap x :=
    let _ := Classical.dec
    if h : ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.lhs = [.term t] then
      Classical.choose (Classical.choose_spec h).2.2
    else Term.ivar 1 x
  hvarMap X :=
    let _ := Classical.dec
    if h : ∃ e ∈ M, e.var = .hvar X then
      (Classical.choose h).lhs
    else [HedgeElem.hvar 1 X]
  finDomIVar := by
    classical
    refine (M.finite_toSet.image AUP.var).preimage (fun _ _ _ _ h ↦ Var.ivar.inj h) |>.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_contra hnot
    apply hx
    have hno : ¬ ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.lhs = [.term t] := by
      rintro ⟨e, heM, hev, _⟩
      exact hnot ⟨e, heM, hev⟩
    simp [hno]
  finDomHVar := by
    classical
    refine (M.finite_toSet.image AUP.var).preimage (fun _ _ _ _ h ↦ Var.hvar.inj h) |>.subset ?_
    intro X hX
    simp only [Set.mem_ofPred_eq, ne_eq] at hX
    by_contra hnot
    apply hX
    have hno : ¬ ∃ e ∈ M, e.var = .hvar X := by
      rintro ⟨e, heM, hev⟩
      exact hnot ⟨e, heM, hev⟩
    simp [hno]

/-- Right substitution `σ_R(M) = {χ ↦ r | χ : l ≜ r ∈ M}` constructed from a finite AUP set `M`. -/
public noncomputable def sigmaR (M : Finset (AUP Atom Func IVar HVar)) :
    Subst Atom Func IVar HVar where
  ivarMap x :=
    let _ := Classical.dec
    if h : ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.rhs = [.term t] then
      Classical.choose (Classical.choose_spec h).2.2
    else Term.ivar 1 x
  hvarMap X :=
    let _ := Classical.dec
    if h : ∃ e ∈ M, e.var = .hvar X then
      (Classical.choose h).rhs
    else [HedgeElem.hvar 1 X]
  finDomIVar := by
    classical
    refine (M.finite_toSet.image AUP.var).preimage (fun _ _ _ _ h ↦ Var.ivar.inj h) |>.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_contra hnot
    apply hx
    have hno : ¬ ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.rhs = [.term t] := by
      rintro ⟨e, heM, hev, _⟩
      exact hnot ⟨e, heM, hev⟩
    simp [hno]
  finDomHVar := by
    classical
    refine (M.finite_toSet.image AUP.var).preimage (fun _ _ _ _ h ↦ Var.hvar.inj h) |>.subset ?_
    intro X hX
    simp only [Set.mem_ofPred_eq, ne_eq] at hX
    by_contra hnot
    apply hX
    have hno : ¬ ∃ e ∈ M, e.var = .hvar X := by
      rintro ⟨e, heM, hev⟩
      exact hnot ⟨e, heM, hev⟩
    simp [hno]

public theorem sigmaL_applyVar_of_mem {M : Finset (AUP Atom Func IVar HVar)}
    (huniq : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.var = e₂.var → e₁ = e₂)
    (hws : ∀ e ∈ M, e.IsWellSorted) {e : AUP Atom Func IVar HVar} (he : e ∈ M) :
    (sigmaL M).applyVar e.var = e.lhs := by
  classical
  cases hv : e.var with
  | ivar x =>
    rcases (AUP.isWellSorted_iff.mp (hws e he) x hv).1 with ⟨t, ht⟩
    have hex : ∃ e' ∈ M, e'.var = .ivar x ∧ ∃ u, e'.lhs = [.term u] := ⟨e, he, hv, t, ht⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e := huniq _ hspec.1 e he (hspec.2.1.trans hv.symm)
    have ht' := Classical.choose_spec hspec.2.2
    simp only [Subst.applyVar_ivar, sigmaL, hex, ↓reduceDIte]
    exact ht'.symm.trans (congrArg AUP.lhs heq)
  | hvar X =>
    have hex : ∃ e' ∈ M, e'.var = .hvar X := ⟨e, he, hv⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e := huniq _ hspec.1 e he (hspec.2.trans hv.symm)
    simp only [Subst.applyVar_hvar, sigmaL, hex, ↓reduceDIte, heq]

public theorem sigmaR_applyVar_of_mem {M : Finset (AUP Atom Func IVar HVar)}
    (huniq : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.var = e₂.var → e₁ = e₂)
    (hws : ∀ e ∈ M, e.IsWellSorted) {e : AUP Atom Func IVar HVar} (he : e ∈ M) :
    (sigmaR M).applyVar e.var = e.rhs := by
  classical
  cases hv : e.var with
  | ivar x =>
    rcases (AUP.isWellSorted_iff.mp (hws e he) x hv).2 with ⟨t, ht⟩
    have hex : ∃ e' ∈ M, e'.var = .ivar x ∧ ∃ u, e'.rhs = [.term u] := ⟨e, he, hv, t, ht⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e := huniq _ hspec.1 e he (hspec.2.1.trans hv.symm)
    have ht' := Classical.choose_spec hspec.2.2
    simp only [Subst.applyVar_ivar, sigmaR, hex, ↓reduceDIte]
    exact ht'.symm.trans (congrArg AUP.rhs heq)
  | hvar X =>
    have hex : ∃ e' ∈ M, e'.var = .hvar X := ⟨e, he, hv⟩
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = e := huniq _ hspec.1 e he (hspec.2.trans hv.symm)
    simp only [Subst.applyVar_hvar, sigmaR, hex, ↓reduceDIte, heq]

public theorem sigmaL_applyVar_of_notMem {M : Finset (AUP Atom Func IVar HVar)}
    {χ : Var IVar HVar} (hno : ∀ e ∈ M, e.var ≠ χ) :
    (sigmaL M).applyVar χ = Hedge.ofVar 1 χ := by
  classical
  cases χ with
  | ivar x =>
    have hnex : ¬ ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.lhs = [.term t] := by
      rintro ⟨e, he, hv, _⟩; exact hno e he hv
    simp [sigmaL, hnex]
  | hvar X =>
    have hnex : ¬ ∃ e ∈ M, e.var = .hvar X := by
      rintro ⟨e, he, hv⟩; exact hno e he hv
    simp [sigmaL, hnex]

public theorem sigmaR_applyVar_of_notMem {M : Finset (AUP Atom Func IVar HVar)}
    {χ : Var IVar HVar} (hno : ∀ e ∈ M, e.var ≠ χ) :
    (sigmaR M).applyVar χ = Hedge.ofVar 1 χ := by
  classical
  cases χ with
  | ivar x =>
    have hnex : ¬ ∃ e ∈ M, e.var = .ivar x ∧ ∃ t, e.rhs = [.term t] := by
      rintro ⟨e, he, hv, _⟩; exact hno e he hv
    simp [sigmaR, hnex]
  | hvar X =>
    have hnex : ¬ ∃ e ∈ M, e.var = .hvar X := by
      rintro ⟨e, he, hv⟩; exact hno e he hv
    simp [sigmaR, hnex]

/-- Well-formedness and generalization invariant satisfied by every reachable `VNAU` state. -/
public structure StateInv [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) : Prop where
  /-- Every AUP in `P` is `A`-based. -/
  basedOnP : ∀ e ∈ st.P, e.IsBasedOn A
  /-- Every AUP in `S` is `A`-based. -/
  basedOnS : ∀ e ∈ st.S, e.IsBasedOn A
  /-- The computed freshness context `Γ` is `A`-based. -/
  basedOnCtx : FreshCtx.IsBasedOn A st.ctx
  /-- The computed substitution `σ` is `A`-based. -/
  basedOnSubst : st.subst.IsBasedOn A
  /-- Every AUP in `P` is well-sorted. -/
  wellSortedP : ∀ e ∈ st.P, e.IsWellSorted
  /-- Every AUP in `S` is well-sorted. -/
  wellSortedS : ∀ e ∈ st.S, e.IsWellSorted
  /-- Generalization variables in `P ∪ S` are pairwise distinct. -/
  uniqueVars : ∀ e₁ ∈ st.allAUPs, ∀ e₂ ∈ st.allAUPs, e₁.var = e₂.var → e₁ = e₂
  /-- Pending (`P`) and solved (`S`) AUPs have disjoint generalization variables. -/
  disjointPS : ∀ e₁ ∈ st.P, ∀ e₂ ∈ st.S, e₁.var ≠ e₂.var
  /-- Generalization variables in `P ∪ S` are not instantiated by `σ`. -/
  disjointDom : ∀ e ∈ st.allAUPs, e.var ∉ st.subst.dom
  /-- Generalization variables in `P ∪ S` do not occur in the terms of `P ∪ S`. -/
  disjointTermVars : ∀ e₁ ∈ st.allAUPs, ∀ e₂ ∈ st.allAUPs,
    e₁.var ∉ varsHedge e₂.lhs ∧ e₁.var ∉ varsHedge e₂.rhs
  /-- Every constraint in `Γ` constrains a generalization variable in `S`. -/
  ctxVarsInS : ∀ p ∈ st.ctx, ∃ e ∈ st.S, e.var = p.2
  /-- `σ_L(P ∪ S)` satisfies all freshness constraints in `Γ` under `Δ`. -/
  freshL : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaL st.allAUPs).applyVar p.2)
  /-- `σ_R(P ∪ S)` satisfies all freshness constraints in `Γ` under `Δ`. -/
  freshR : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaR st.allAUPs).applyVar p.2)

/-- Helper: `State.init X l r` satisfies `StateInv` when `l, r` are `A`-based and `X` is fresh. -/
public theorem stateInv_init [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {X : HVar}
    {l r : Hedge Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r) :
    StateInv A Δ (State.init X l r) where
  basedOnP := by
    intro e he
    simp only [State.init_P, Finset.mem_singleton] at he
    subst he
    exact AUP.isBasedOn_iff.mpr ⟨Hedge.isBasedOn_iff.mp hl, Hedge.isBasedOn_iff.mp hr⟩
  basedOnS := by intro e he; simp at he
  basedOnCtx := by rw [State.init_ctx]; exact FreshCtx.isBasedOn_empty A
  basedOnSubst := by rw [State.init_subst]; exact Subst.isBasedOn_id A
  wellSortedP := by
    intro e he
    simp only [State.init_P, Finset.mem_singleton] at he
    subst he
    rw [AUP.isWellSorted_iff]
    intro x hx; cases hx
  wellSortedS := by intro e he; simp at he
  uniqueVars := by
    intro e₁ h₁ e₂ h₂ _
    simp only [State.mem_allAUPs_iff, State.init_P, State.init_S, Finset.notMem_empty,
      or_false, Finset.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  disjointPS := by intro _ _ e₂ h₂; simp at h₂
  disjointDom := by
    intro e _ hdom
    rw [State.init_subst] at hdom
    cases h : e.var with
    | ivar x => rw [h, Subst.mem_dom_ivar] at hdom; simp at hdom
    | hvar Y => rw [h, Subst.mem_dom_hvar] at hdom; simp at hdom
  disjointTermVars := by
    intro e₁ h₁ e₂ h₂
    simp only [State.mem_allAUPs_iff, State.init_P, State.init_S, Finset.notMem_empty,
      or_false, Finset.mem_singleton] at h₁ h₂
    subst h₁; subst h₂
    exact ⟨hXl, hXr⟩
  ctxVarsInS := by intro p hp; simp at hp
  freshL := by intro p hp; simp at hp
  freshR := by intro p hp; simp at hp

/-- Helper: `e ∈ st.allAUPs` implies all variables of `e` belong to `st.usedVars Δ`. -/
public theorem mem_usedVars_of_mem_union [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {st : State Atom Func IVar HVar}
    {e : AUP Atom Func IVar HVar} (he : e ∈ st.allAUPs) {v : Var IVar HVar}
    (hv : v ∈ e.vars) : v ∈ st.usedVars Δ := by
  rw [State.mem_usedVars_iff]
  rcases State.mem_allAUPs_iff.mp he with hP | hS
  · exact Or.inl ⟨e, hP, hv⟩
  · exact Or.inr (Or.inl ⟨e, hS, hv⟩)

/-- Helper: `v ∉ σ.dom` and `v ∉ θ.dom` imply `v ∉ (σ.comp θ).dom`. -/
private theorem notMem_comp_dom {σ θ : Subst Atom Func IVar HVar} {v : Var IVar HVar}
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

/-- Helper: applying `σ` to `Hedge.ofVar 1 v` equals `σ.applyVar v`. -/
private theorem applyHedge_ofVar_one (σ : Subst Atom Func IVar HVar) (v : Var IVar HVar) :
    σ.applyHedge (Hedge.ofVar 1 v) = σ.applyVar v := by
  cases v <;> simp

/-- Helper: variables of `θ.applyHedge u` remain in a target variable set `V'` whenever every
variable of `u` (in `V`) is mapped by `θ` into `V'`. -/
private theorem varsHedge_apply_subset [DecidableEq IVar] [DecidableEq HVar]
    {θ : Subst Atom Func IVar HVar} {V V' : Finset (Var IVar HVar)}
    (hmap : ∀ v, v ∈ V → varsHedge (θ.applyVar v) ⊆ V') :
    ∀ u : Hedge Atom Func IVar HVar, varsHedge u ⊆ V → varsHedge (θ.applyHedge u) ⊆ V' := by
  have hall :
      (∀ t : Term Atom Func IVar HVar, varsTerm t ⊆ V → varsTerm (θ.applyTerm t) ⊆ V') ∧
      (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
        varsElem r ⊆ V → varsHedge (θ.applyElem r) ⊆ V') ∧
      (∀ s : Hedge Atom Func IVar HVar, varsHedge s ⊆ V → varsHedge (θ.applyHedge s) ⊆ V') := by
    refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro π x hx
      have hxV : Var.ivar x ∈ V := hx (by simp)
      have hm := hmap (.ivar x) hxV
      simpa using hm
    · intro a t ih h; rw [varsTerm_abs] at h; rw [Subst.applyTerm_abs, varsTerm_abs]; exact ih h
    · intro f s ih h; rw [varsTerm_app] at h; rw [Subst.applyTerm_app, varsTerm_app]; exact ih h
    · intro π X hX
      have hXV : Var.hvar X ∈ V := hX (by simp)
      have hm := hmap (.hvar X) hXV
      simpa using hm
    · intro t ih ht
      rw [varsElem_term] at ht
      simpa using ih ht
    · intro _; simp
    · intro r s ihr ihs hrs
      simp only [varsHedge_cons, Finset.union_subset_iff] at hrs
      simp only [Subst.applyHedge_cons, varsHedge_append, Finset.union_subset_iff]
      exact ⟨ihr hrs.1, ihs hrs.2⟩
  exact hall.2.2

/-- Helper: minimal freshness context of a single suspension `Hedge.ofVar π v` is a subset of
`{(π⁻¹ · a, v)}`. -/
private theorem minFreshHedge_ofVar_subset [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {a : Atom} {π : AtomPerm Atom} {v : Var IVar HVar} {Γ₀ : FreshCtx Atom IVar HVar}
    (hmin : minFreshHedge (Func := Func) a (Hedge.ofVar π v) = some Γ₀) :
    Γ₀ ⊆ {(AtomPerm.apply π⁻¹ a, v)} := by
  have hfr : FreshHedge ({(AtomPerm.apply π⁻¹ a, v)} : FreshCtx Atom IVar HVar) a
      (Hedge.ofVar (Func := Func) π v) := by
    cases v <;> simp
  rcases (freshHedge_iff_minFresh _ _ _).mp hfr with ⟨Γ₁, hmin₁, hsub⟩
  rw [hmin, Option.some.injEq] at hmin₁
  exact hmin₁ ▸ hsub

/-- Helper: general preservation of `freshL`/`freshR` under `instCtx Γ θ` when `θ` replaces
`v₀` by a single variable suspension `Hedge.ofVar π v₁` and fixes all other variables. -/
private theorem fresh_instCtx_of_single_susp [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {Δ Γ : FreshCtx Atom IVar HVar}
    {θ σ' σ : Subst Atom Func IVar HVar} {v₀ v₁ : Var IVar HVar} {π : AtomPerm Atom}
    (hθ_self : θ.applyVar v₀ = Hedge.ofVar π v₁)
    (hθ_ne : ∀ v, v ≠ v₀ → θ.applyVar v = Hedge.ofVar 1 v)
    (hrecon : ∀ p ∈ Γ, AlphaEqHedge Δ (σ'.applyHedge (θ.applyVar p.2)) (σ.applyVar p.2))
    (hfresh : ∀ p ∈ Γ, FreshHedge Δ p.1 (σ.applyVar p.2)) :
    ∀ q ∈ instCtx Γ θ, FreshHedge Δ q.1 (σ'.applyVar q.2) := by
  have hcase : ∀ (a : Atom) (ρ : AtomPerm Atom) (v : Var IVar HVar)
      {Γ₀ : FreshCtx Atom IVar HVar} {q : Atom × Var IVar HVar},
      minFreshHedge (Func := Func) a (Hedge.ofVar ρ v) = some Γ₀ →
      q ∈ Γ₀ → FreshHedge Δ a (σ'.applyHedge (Hedge.ofVar ρ v)) →
      FreshHedge Δ q.1 (σ'.applyVar q.2) := by
    intro a ρ v Γ₀ q hmin hq hp'
    have hqeq : q = (AtomPerm.apply ρ⁻¹ a, v) :=
      Finset.mem_singleton.mp (minFreshHedge_ofVar_subset hmin hq)
    subst hqeq
    cases v with
    | ivar x =>
      simp only [Hedge.ofVar_ivar, Subst.applyHedge_cons, Subst.applyElem_term,
        Subst.applyTerm_ivar, Subst.applyHedge_nil, List.append_nil, freshHedge_cons,
        freshElem_term, freshTerm_permAct_iff, freshHedge_nil, and_true] at hp'
      simpa using hp'
    | hvar X =>
      simp only [Hedge.ofVar_hvar, Subst.applyHedge_cons, Subst.applyElem_hvar,
        Subst.applyHedge_nil, List.append_nil, freshHedge_permAct_iff] at hp'
      simpa using hp'
  intro q hq
  rcases mem_instCtx_iff.mp hq with ⟨p, hp, Γ₀, hmin, hqp⟩
  have hp' : FreshHedge Δ p.1 (σ'.applyHedge (θ.applyVar p.2)) :=
    (freshHedge_iff_of_alphaEq (hrecon p hp) p.1).mpr (hfresh p hp)
  by_cases hp0 : p.2 = v₀
  · rw [hp0, hθ_self] at hmin hp'
    exact hcase p.1 π v₁ hmin hqp hp'
  · rw [hθ_ne p.2 hp0] at hmin hp'
    exact hcase p.1 1 p.2 hmin hqp hp'

/-- Helper: lift pointwise `θ ∘ σ' ≈ σ` on active variables `(P ∪ S).image AUP.var` to any
hedge whose variables lie in `(P ∪ S).image AUP.var`. -/
public theorem alphaEqHedge_recon_of_active [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {θ σ' σ : Subst Atom Func IVar HVar}
    {V : Finset (Var IVar HVar)} {u : Hedge Atom Func IVar HVar}
    (hu : varsHedge u ⊆ V)
    (hpt : ∀ v ∈ V, AlphaEqHedge Δ (σ'.applyHedge (θ.applyVar v)) (σ.applyVar v)) :
    AlphaEqHedge Δ (σ'.applyHedge (θ.applyHedge u)) (σ.applyHedge u) := by
  rw [← Subst.applyHedge_comp]
  apply alphaEqHedge_apply_congr
  · intro x hx
    have h := hpt (.ivar x) (hu hx)
    simpa [Subst.applyVar_comp] using h
  · intro X hX
    have h := hpt (.hvar X) (hu hX)
    simpa [Subst.applyVar_comp] using h

/-- Internal constructor for `StateInv` using `st.P ∪ st.S` under classical decidability. -/
private theorem mkStateInv [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [DecidableEq (AUP Atom Func IVar HVar)] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st : State Atom Func IVar HVar}
    (basedOnP : ∀ e ∈ st.P, e.IsBasedOn A)
    (basedOnS : ∀ e ∈ st.S, e.IsBasedOn A)
    (basedOnCtx : FreshCtx.IsBasedOn A st.ctx)
    (basedOnSubst : st.subst.IsBasedOn A)
    (wellSortedP : ∀ e ∈ st.P, e.IsWellSorted)
    (wellSortedS : ∀ e ∈ st.S, e.IsWellSorted)
    (uniqueVars : ∀ e₁ ∈ st.P ∪ st.S, ∀ e₂ ∈ st.P ∪ st.S, e₁.var = e₂.var → e₁ = e₂)
    (disjointPS : ∀ e₁ ∈ st.P, ∀ e₂ ∈ st.S, e₁.var ≠ e₂.var)
    (disjointDom : ∀ e ∈ st.P ∪ st.S, e.var ∉ st.subst.dom)
    (disjointTermVars : ∀ e₁ ∈ st.P ∪ st.S, ∀ e₂ ∈ st.P ∪ st.S,
      e₁.var ∉ varsHedge e₂.lhs ∧ e₁.var ∉ varsHedge e₂.rhs)
    (ctxVarsInS : ∀ p ∈ st.ctx, ∃ e ∈ st.S, e.var = p.2)
    (freshL : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaL (st.P ∪ st.S)).applyVar p.2))
    (freshR : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaR (st.P ∪ st.S)).applyVar p.2)) :
    StateInv A Δ st where
  basedOnP := basedOnP
  basedOnS := basedOnS
  basedOnCtx := basedOnCtx
  basedOnSubst := basedOnSubst
  wellSortedP := wellSortedP
  wellSortedS := wellSortedS
  uniqueVars := by rw [allAUPs_eq_union]; exact uniqueVars
  disjointPS := disjointPS
  disjointDom := by rw [allAUPs_eq_union]; exact disjointDom
  disjointTermVars := by rw [allAUPs_eq_union]; exact disjointTermVars
  ctxVarsInS := ctxVarsInS
  freshL := by rw [allAUPs_eq_union]; exact freshL
  freshR := by rw [allAUPs_eq_union]; exact freshR

/-- Shared single-step preservation of `StateInv` for any solving rule (`Sol-T`, `Sol-H`, `Sol-R`)
that moves an AUP `e₀` from `P` to `S` and adds `solFreshCtx A Δ e₀.var e₀.lhs e₀.rhs` to `Γ`. -/
public theorem solStep_invariant_and_theta [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {P₀ S S' : Finset (AUP Atom Func IVar HVar)}
    {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
    {e₀ : AUP Atom Func IVar HVar} (hmem : e₀ ∉ P₀)
    (hS' : ∀ e, e ∈ S' ↔ e = e₀ ∨ e ∈ S)
    (hinv : StateInv A Δ ⟨P₀.cons e₀ hmem, S, Γ, σ⟩) :
    let st : State Atom Func IVar HVar := ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
    let st' : State Atom Func IVar HVar := ⟨P₀, S', solFreshCtx A Δ e₀.var e₀.lhs e₀.rhs ∪ Γ, σ⟩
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
  dsimp only
  rw [allAUPs_eq_union, allAUPs_eq_union]
  have huniqOld : ∀ e₁ ∈ P₀.cons e₀ hmem ∪ S, ∀ e₂ ∈ P₀.cons e₀ hmem ∪ S,
      e₁.var = e₂.var → e₁ = e₂ := by
    simpa [allAUPs_eq_union] using hinv.uniqueVars
  have hdomOld : ∀ e ∈ P₀.cons e₀ hmem ∪ S, e.var ∉ σ.dom := by
    simpa [allAUPs_eq_union] using hinv.disjointDom
  have htvOld : ∀ e₁ ∈ P₀.cons e₀ hmem ∪ S, ∀ e₂ ∈ P₀.cons e₀ hmem ∪ S,
      e₁.var ∉ varsHedge e₂.lhs ∧ e₁.var ∉ varsHedge e₂.rhs := by
    simpa [allAUPs_eq_union] using hinv.disjointTermVars
  have hfLOld : ∀ p ∈ Γ, FreshHedge Δ p.1 ((sigmaL (P₀.cons e₀ hmem ∪ S)).applyVar p.2) := by
    simpa [allAUPs_eq_union] using hinv.freshL
  have hfROld : ∀ p ∈ Γ, FreshHedge Δ p.1 ((sigmaR (P₀.cons e₀ hmem ∪ S)).applyVar p.2) := by
    simpa [allAUPs_eq_union] using hinv.freshR
  have hwsAll : ∀ e ∈ P₀.cons e₀ hmem ∪ S, e.IsWellSorted := fun e he ↦
    (Finset.mem_union.mp he).elim (hinv.wellSortedP e) (hinv.wellSortedS e)
  have hUeq : P₀ ∪ S' = P₀.cons e₀ hmem ∪ S := by
    ext e; simp only [Finset.mem_union, Finset.mem_cons, hS']; tauto
  have hinv' : StateInv A Δ ⟨P₀, S', solFreshCtx A Δ e₀.var e₀.lhs e₀.rhs ∪ Γ, σ⟩ :=
    mkStateInv
      (fun e he ↦ hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) he))
      (fun e he ↦ by
        rcases (hS' e).mp he with heq | hS
        · rw [heq]; exact hinv.basedOnP e₀ (Finset.mem_cons_self (h := hmem) _ _)
        · exact hinv.basedOnS e hS)
      (FreshCtx.isBasedOn_union (solFreshCtx_isBasedOn A Δ e₀.var e₀.lhs e₀.rhs) hinv.basedOnCtx)
      hinv.basedOnSubst
      (fun e he ↦ hinv.wellSortedP e (Finset.mem_cons_of_mem (hb := hmem) he))
      (fun e he ↦ by
        rcases (hS' e).mp he with heq | hS
        · rw [heq]; exact hinv.wellSortedP e₀ (Finset.mem_cons_self (h := hmem) _ _)
        · exact hinv.wellSortedS e hS)
      (by rw [hUeq]; exact huniqOld)
      (fun e₁ h₁ e₂ h₂ ↦ by
        rcases (hS' e₂).mp h₂ with heq2 | hS
        · rw [heq2]; intro hEq
          have heq := huniqOld e₁ (Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hmem) h₁))
            e₀ (Finset.mem_union_left _ (Finset.mem_cons_self (h := hmem) _ _)) hEq
          exact hmem (heq ▸ h₁)
        · exact hinv.disjointPS e₁ (Finset.mem_cons_of_mem (hb := hmem) h₁) e₂ hS)
      (by rw [hUeq]; exact hdomOld)
      (by rw [hUeq]; exact htvOld)
      (fun p hp ↦ by
        rcases Finset.mem_union.mp hp with hsol | hΓ
        · exact ⟨e₀, (hS' e₀).mpr (Or.inl rfl), (mem_solFreshCtx.mp hsol).1.symm⟩
        · rcases hinv.ctxVarsInS p hΓ with ⟨e, heS, hv⟩
          exact ⟨e, (hS' e).mpr (Or.inr heS), hv⟩)
      (fun p hp ↦ by
        rw [hUeq]
        rcases Finset.mem_union.mp hp with hsol | hΓ
        · rcases mem_solFreshCtx.mp hsol with ⟨hp2, _, hfl, _⟩
          rw [hp2, sigmaL_applyVar_of_mem huniqOld hwsAll
            (Finset.mem_union_left _ (Finset.mem_cons_self (h := hmem) _ _))]
          exact hfl
        · exact hfLOld p hΓ)
      (fun p hp ↦ by
        rw [hUeq]
        rcases Finset.mem_union.mp hp with hsol | hΓ
        · rcases mem_solFreshCtx.mp hsol with ⟨hp2, _, _, hfr⟩
          rw [hp2, sigmaR_applyVar_of_mem huniqOld hwsAll
            (Finset.mem_union_left _ (Finset.mem_cons_self (h := hmem) _ _))]
          exact hfr
        · exact hfROld p hΓ)
  refine ⟨hinv', Subst.id, (Subst.comp_id σ).symm, ?_, ?_⟩
  · intro v hv
    rw [hUeq]
    cases v <;> simpa using hv
  · intro v _
    rw [hUeq]
    cases v <;> simp [alphaEqHedge_refl]

/-- Factored single-step preservation of `StateInv` together with an explicit incremental
substitution `θ` satisfying `st'.subst = st.subst.comp θ`, active-variable closure, and
left/right store reconstruction on all active variables of `st`. -/
public theorem vnau_step_invariant_and_theta [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar}
    (hinv : StateInv A Δ st) (hstep : VNAUStep A Δ st st') :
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
  rw [allAUPs_eq_union st, allAUPs_eq_union st']
  have huniqOld : ∀ e₁ ∈ st.P ∪ st.S, ∀ e₂ ∈ st.P ∪ st.S, e₁.var = e₂.var → e₁ = e₂ := by
    rw [← allAUPs_eq_union]; exact hinv.uniqueVars
  have hdomOld : ∀ e ∈ st.P ∪ st.S, e.var ∉ st.subst.dom := by
    rw [← allAUPs_eq_union]; exact hinv.disjointDom
  have htvOld : ∀ e₁ ∈ st.P ∪ st.S, ∀ e₂ ∈ st.P ∪ st.S,
      e₁.var ∉ varsHedge e₂.lhs ∧ e₁.var ∉ varsHedge e₂.rhs := by
    rw [← allAUPs_eq_union]; exact hinv.disjointTermVars
  have hfLOld : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaL (st.P ∪ st.S)).applyVar p.2) := by
    rw [← allAUPs_eq_union]; exact hinv.freshL
  have hfROld : ∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaR (st.P ∪ st.S)).applyVar p.2) := by
    rw [← allAUPs_eq_union]; exact hinv.freshR
  have hwsAll : ∀ e ∈ st.P ∪ st.S, e.IsWellSorted := fun e he ↦
    (Finset.mem_union.mp he).elim (hinv.wellSortedP e) (hinv.wellSortedS e)
  have mkFreshSame :
      ∀ {P' : Finset (AUP Atom Func IVar HVar)},
        (∀ a₁ ∈ P' ∪ st.S, ∀ a₂ ∈ P' ∪ st.S, a₁.var = a₂.var → a₁ = a₂) →
        (∀ e ∈ P' ∪ st.S, e.IsWellSorted) →
        (∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaL (P' ∪ st.S)).applyVar p.2)) ∧
        (∀ p ∈ st.ctx, FreshHedge Δ p.1 ((sigmaR (P' ∪ st.S)).applyVar p.2)) := by
    intro P' huniq' hws'
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
      have hf := hfLOld p hp
      rw [← hv] at hf ⊢
      rw [sigmaL_applyVar_of_mem huniq' hws' (Finset.mem_union_right _ heS),
        ← sigmaL_applyVar_of_mem huniqOld hwsAll (Finset.mem_union_right _ heS)]
      exact hf
    · rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
      have hf := hfROld p hp
      rw [← hv] at hf ⊢
      rw [sigmaR_applyVar_of_mem huniq' hws' (Finset.mem_union_right _ heS),
        ← sigmaR_applyVar_of_mem huniqOld hwsAll (Finset.mem_union_right _ heS)]
      exact hf
  -- Helper: given a rule removing `e₀ ∈ P ∪ S` and keeping `M₀ = (P ∪ S) \ {e₀}` inside `M'`,
  -- prove pointwise active-variable closure and L/R reconstruction on all `v ∈ (P ∪ S).image var`.
  have mkActive :
      ∀ {M' : Finset (AUP Atom Func IVar HVar)} {e₀ : AUP Atom Func IVar HVar}
        {θ : Subst Atom Func IVar HVar},
        e₀ ∈ st.P ∪ st.S →
        (∀ e ∈ st.P ∪ st.S, e ≠ e₀ → e ∈ M') →
        (∀ a₁ ∈ M', ∀ a₂ ∈ M', a₁.var = a₂.var → a₁ = a₂) →
        (∀ e ∈ M', e.IsWellSorted) →
        (∀ v, v ≠ e₀.var → θ.applyVar v = Hedge.ofVar 1 v) →
        varsHedge (θ.applyVar e₀.var) ⊆ M'.image AUP.var →
        AlphaEqHedge Δ ((sigmaL M').applyHedge (θ.applyVar e₀.var)) e₀.lhs →
        AlphaEqHedge Δ ((sigmaR M').applyHedge (θ.applyVar e₀.var)) e₀.rhs →
        (∀ v ∈ (st.P ∪ st.S).image AUP.var, varsHedge (θ.applyVar v) ⊆ M'.image AUP.var) ∧
        (∀ v ∈ (st.P ∪ st.S).image AUP.var,
          AlphaEqHedge Δ ((sigmaL M').applyHedge (θ.applyVar v))
            ((sigmaL (st.P ∪ st.S)).applyVar v) ∧
          AlphaEqHedge Δ ((sigmaR M').applyHedge (θ.applyVar v))
            ((sigmaR (st.P ∪ st.S)).applyVar v)) := by
    intro M' e₀ θ he₀U hkeep huniq' hws' hθ_ne hvars0 hL0 hR0
    constructor
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, heU, rfl⟩
      by_cases heq : e = e₀
      · subst heq; exact hvars0
      · have hne : e.var ≠ e₀.var := fun h ↦ heq (huniqOld e heU e₀ he₀U h)
        rw [hθ_ne e.var hne]
        have heM' : e ∈ M' := hkeep e heU heq
        have hvM' : e.var ∈ M'.image AUP.var := Finset.mem_image.mpr ⟨e, heM', rfl⟩
        cases hv' : e.var <;> simpa [hv'] using hvM'
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨e, heU, rfl⟩
      by_cases heq : e = e₀
      · subst heq
        rw [sigmaL_applyVar_of_mem huniqOld hwsAll he₀U,
          sigmaR_applyVar_of_mem huniqOld hwsAll he₀U]
        exact ⟨hL0, hR0⟩
      · have hne : e.var ≠ e₀.var := fun h ↦ heq (huniqOld e heU e₀ he₀U h)
        rw [hθ_ne e.var hne, applyHedge_ofVar_one, applyHedge_ofVar_one,
          sigmaL_applyVar_of_mem huniq' hws' (hkeep e heU heq),
          sigmaL_applyVar_of_mem huniqOld hwsAll heU,
          sigmaR_applyVar_of_mem huniq' hws' (hkeep e heU heq),
          sigmaR_applyVar_of_mem huniqOld hwsAll heU]
        exact ⟨alphaEqHedge_refl Δ _, alphaEqHedge_refl Δ _⟩
  cases hstep with
  | @triT P₀ S Γ σ χ a hmem =>
    let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩
    let θ := Subst.singleVarTerm (Atom := Atom) (Func := Func) χ (.atom a)
    have he₀P : e₀ ∈ P₀.cons e₀ hmem := Finset.mem_cons_self _ _
    have he₀U : e₀ ∈ P₀.cons e₀ hmem ∪ S := Finset.mem_union_left _ he₀P
    have haA : a ∈ A := by
      have hb := (AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)).1
      simpa [e₀] using hb
    have hsubU : P₀ ∪ S ⊆ P₀.cons e₀ hmem ∪ S := fun e he ↦
      (Finset.mem_union.mp he).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_cons_of_mem h))
        (Finset.mem_union_right _)
    have hkeep : ∀ e ∈ P₀.cons e₀ hmem ∪ S, e ≠ e₀ → e ∈ P₀ ∪ S := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · rcases Finset.mem_cons.mp hP with rfl | hP₀
        · exact (hne rfl).elim
        · exact Finset.mem_union_left _ hP₀
      · exact Finset.mem_union_right _ hS
    have huniq' : ∀ e₁ ∈ P₀ ∪ S, ∀ e₂ ∈ P₀ ∪ S, e₁.var = e₂.var → e₁ = e₂ :=
      fun e₁ h₁ e₂ h₂ hv ↦ huniqOld e₁ (hsubU h₁) e₂ (hsubU h₂) hv
    have hws' : ∀ e ∈ P₀ ∪ S, e.IsWellSorted := fun e he ↦ hwsAll e (hsubU he)
    have hinv' : StateInv A Δ ⟨P₀, S, Γ, σ.comp θ⟩ :=
      mkStateInv
        (fun e he ↦ hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) he))
        hinv.basedOnS
        hinv.basedOnCtx
        (Subst.isBasedOn_comp hinv.basedOnSubst
          (Subst.singleVarTerm_isBasedOn χ (by simpa using haA)))
        (fun e he ↦ hinv.wellSortedP e (Finset.mem_cons_of_mem (hb := hmem) he))
        hinv.wellSortedS
        huniq'
        (fun e₁ h₁ e₂ h₂ ↦ hinv.disjointPS e₁ (Finset.mem_cons_of_mem (hb := hmem) h₁) e₂ h₂)
        (fun e he ↦ notMem_comp_dom (hdomOld e (hsubU he)) (fun hd ↦ by
          have hEq : e.var = χ := Finset.mem_singleton.mp (Subst.singleVarTerm_dom_subset χ _ hd)
          have heq := huniqOld e (hsubU he) e₀ he₀U hEq
          subst heq
          rcases Finset.mem_union.mp he with hP | hS
          · exact hmem hP
          · exact hinv.disjointPS e₀ he₀P e₀ hS rfl))
        (fun e₁ h₁ e₂ h₂ ↦ htvOld e₁ (hsubU h₁) e₂ (hsubU h₂))
        hinv.ctxVarsInS
        (mkFreshSame huniq' hws').1
        (mkFreshSame huniq' hws').2
    have hact := mkActive (M' := P₀ ∪ S) (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws'
      (fun v hne ↦ Subst.singleVarTerm_applyVar_ne hne (.atom a))
      (by simp [θ, e₀, Subst.singleVarTerm_applyVar_self])
      (by simp [θ, e₀, Subst.singleVarTerm_applyVar_self])
      (by simp [θ, e₀, Subst.singleVarTerm_applyVar_self])
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @triH P₀ S Γ σ X hmem =>
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, [], []⟩
    let θ := Subst.singleHVar (Atom := Atom) (Func := Func) (IVar := IVar) X []
    have he₀P : e₀ ∈ P₀.cons e₀ hmem := Finset.mem_cons_self _ _
    have he₀U : e₀ ∈ P₀.cons e₀ hmem ∪ S := Finset.mem_union_left _ he₀P
    have hsubU : P₀ ∪ S ⊆ P₀.cons e₀ hmem ∪ S := fun e he ↦
      (Finset.mem_union.mp he).elim (fun h ↦ Finset.mem_union_left _ (Finset.mem_cons_of_mem h))
        (Finset.mem_union_right _)
    have hkeep : ∀ e ∈ P₀.cons e₀ hmem ∪ S, e ≠ e₀ → e ∈ P₀ ∪ S := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · rcases Finset.mem_cons.mp hP with rfl | hP₀
        · exact (hne rfl).elim
        · exact Finset.mem_union_left _ hP₀
      · exact Finset.mem_union_right _ hS
    have huniq' : ∀ e₁ ∈ P₀ ∪ S, ∀ e₂ ∈ P₀ ∪ S, e₁.var = e₂.var → e₁ = e₂ :=
      fun e₁ h₁ e₂ h₂ hv ↦ huniqOld e₁ (hsubU h₁) e₂ (hsubU h₂) hv
    have hws' : ∀ e ∈ P₀ ∪ S, e.IsWellSorted := fun e he ↦ hwsAll e (hsubU he)
    have hθ_ne : ∀ v, v ≠ .hvar X → θ.applyVar v = Hedge.ofVar 1 v := fun v hv ↦ by
      cases v with
      | ivar x => simp [θ]
      | hvar Z =>
        have hZX : Z ≠ X := fun h ↦ hv (congrArg Var.hvar h)
        simp [θ, hZX]
    have hinv' : StateInv A Δ ⟨P₀, S, Γ, σ.comp θ⟩ :=
      mkStateInv
        (fun e he ↦ hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) he))
        hinv.basedOnS
        hinv.basedOnCtx
        (Subst.isBasedOn_comp hinv.basedOnSubst (Subst.isBasedOn_singleHVar (by simp)))
        (fun e he ↦ hinv.wellSortedP e (Finset.mem_cons_of_mem (hb := hmem) he))
        hinv.wellSortedS
        huniq'
        (fun e₁ h₁ e₂ h₂ ↦ hinv.disjointPS e₁ (Finset.mem_cons_of_mem (hb := hmem) h₁) e₂ h₂)
        (fun e he ↦ notMem_comp_dom (hdomOld e (hsubU he)) (fun hd ↦ by
          have hEq : e.var = .hvar X := by
            cases hv : e.var with
            | ivar x => rw [hv, Subst.mem_dom_ivar] at hd; simp [θ] at hd
            | hvar Z =>
              rw [hv, Subst.mem_dom_hvar] at hd
              by_contra hne
              have hZX : Z ≠ X := fun h ↦ hne (congrArg Var.hvar h)
              simp [θ, hZX] at hd
          have heq := huniqOld e (hsubU he) e₀ he₀U hEq
          subst heq
          rcases Finset.mem_union.mp he with hP | hS
          · exact hmem hP
          · exact hinv.disjointPS e₀ he₀P e₀ hS rfl))
        (fun e₁ h₁ e₂ h₂ ↦ htvOld e₁ (hsubU h₁) e₂ (hsubU h₂))
        hinv.ctxVarsInS
        (mkFreshSame huniq' hws').1
        (mkFreshSame huniq' hws').2
    have hact := mkActive (M' := P₀ ∪ S) (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws' hθ_ne
      (by simp [θ, e₀]) (by simp [θ, e₀]) (by simp [θ, e₀])
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @decT P₀ S Γ σ χ f s q Y hmem hfresh hY =>
    let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩
    let e₁ : AUP Atom Func IVar HVar := ⟨.hvar Y, s, q⟩
    let st0 : State Atom Func IVar HVar := ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
    let θ := Subst.singleVarTerm (Atom := Atom) (Func := Func) χ (.app f [.hvar 1 Y])
    have he₀P : e₀ ∈ st0.P := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.P ∪ st0.S := Finset.mem_union_left _ he₀P
    have hY_not_old : ∀ e ∈ st0.P ∪ st0.S, Var.hvar Y ∉ e.vars := fun e he hm ↦
      hfresh (mem_usedVars_of_mem_union (allAUPs_eq_union st0 ▸ he) hm)
    have hY_ne_old : ∀ e ∈ st0.P ∪ st0.S, e.var ≠ .hvar Y := fun e he heq ↦
      hY_not_old e he (heq ▸ AUP.var_mem_vars e)
    have hY_not_dom : Var.hvar Y ∉ σ.dom := fun hd ↦
      hfresh (State.mem_usedVars_of_mem_dom (st := st0) hd)
    have toOld : ∀ a ∈ P₀ ∪ S, a ∈ st0.P ∪ st0.S := fun a ha ↦
      (Finset.mem_union.mp ha).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hmem) h))
        (Finset.mem_union_right _)
    have hkeep : ∀ e ∈ st0.P ∪ st0.S, e ≠ e₀ → e ∈ P₀.cons e₁ hY ∪ S := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · simp only [st0, Finset.mem_cons] at hP
        rcases hP with rfl | hP₀
        · exact (hne rfl).elim
        · exact Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hY) hP₀)
      · exact Finset.mem_union_right _ hS
    have hcase : ∀ a ∈ P₀.cons e₁ hY ∪ S, a = e₁ ∨ a ∈ P₀ ∪ S := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hP | hS
      · rcases Finset.mem_cons.mp hP with rfl | hP₀
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union_left _ hP₀)
      · exact Or.inr (Finset.mem_union_right _ hS)
    have huniq' : ∀ a₁ ∈ P₀.cons e₁ hY ∪ S, ∀ a₂ ∈ P₀.cons e₁ hY ∪ S,
        a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
      · rfl
      · exact (hY_ne_old a₂ (toOld a₂ h₂) hv.symm).elim
      · exact (hY_ne_old a₁ (toOld a₁ h₁) hv).elim
      · exact huniqOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂) hv
    have hws' : ∀ e ∈ P₀.cons e₁ hY ∪ S, e.IsWellSorted := fun e he ↦ by
      rcases hcase e he with rfl | h
      · rw [AUP.isWellSorted_iff]; intro x hx; cases hx
      · exact hwsAll e (toOld e h)
    have hinv' : StateInv A Δ ⟨P₀.cons e₁ hY, S, Γ, σ.comp θ⟩ :=
      mkStateInv
        (fun e he ↦ by
          simp only [Finset.mem_cons] at he
          rcases he with rfl | hP₀
          · have hb := AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)
            rw [AUP.isBasedOn_iff]
            simpa [e₀, e₁] using hb
          · exact hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) hP₀))
        hinv.basedOnS
        hinv.basedOnCtx
        (Subst.isBasedOn_comp hinv.basedOnSubst (Subst.singleVarTerm_isBasedOn χ (by simp)))
        (fun e he ↦ hws' e (Finset.mem_union_left _ he))
        hinv.wellSortedS
        huniq'
        (fun a₁ h₁ a₂ h₂ ↦ by
          simp only [Finset.mem_cons] at h₁
          rcases h₁ with rfl | hP₀
          · exact (hY_ne_old a₂ (Finset.mem_union_right _ h₂)).symm
          · exact hinv.disjointPS a₁ (Finset.mem_cons_of_mem (hb := hmem) hP₀) a₂ h₂)
        (fun e he ↦ notMem_comp_dom
          (by rcases hcase e he with rfl | h
              · exact hY_not_dom
              · exact hdomOld e (toOld e h))
          (fun hd ↦ by
            have hEq : e.var = χ := Finset.mem_singleton.mp (Subst.singleVarTerm_dom_subset χ _ hd)
            rcases hcase e he with rfl | h
            · exact hY_ne_old e₀ he₀U hEq.symm
            · have heq := huniqOld e (toOld e h) e₀ he₀U hEq
              subst heq
              rcases Finset.mem_union.mp h with hP | hS
              · exact hmem hP
              · exact hinv.disjointPS e₀ he₀P e₀ hS rfl))
        (fun a₁ ha₁ a₂ ha₂ ↦ by
          have hsub : varsHedge e₁.lhs ⊆ varsHedge e₀.lhs ∧
              varsHedge e₁.rhs ⊆ varsHedge e₀.rhs := by simp [e₀, e₁]
          rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
          · exact ⟨fun h ↦ hY_not_old e₀ he₀U (AUP.mem_vars_of_lhs (hsub.1 h)),
              fun h ↦ hY_not_old e₀ he₀U (AUP.mem_vars_of_rhs (hsub.2 h))⟩
          · exact ⟨fun h ↦ hY_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_lhs h),
              fun h ↦ hY_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_rhs h)⟩
          · have hd := htvOld a₁ (toOld a₁ h₁) e₀ he₀U
            exact ⟨fun h ↦ hd.1 (hsub.1 h), fun h ↦ hd.2 (hsub.2 h)⟩
          · exact htvOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂))
        hinv.ctxVarsInS
        (mkFreshSame huniq' hws').1
        (mkFreshSame huniq' hws').2
    have hLY := sigmaL_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hY) e₁ P₀))
    have hRY := sigmaR_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hY) e₁ P₀))
    simp only [Subst.applyVar_hvar, e₁] at hLY hRY
    have hact := mkActive (M' := P₀.cons e₁ hY ∪ S) (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws'
      (fun v hne ↦ Subst.singleVarTerm_applyVar_ne hne _)
      (by
        simp only [θ, e₀, Subst.singleVarTerm_applyVar_self, varsHedge_cons, varsElem_term,
          varsTerm_app, varsElem_hvar, varsHedge_nil, Finset.union_empty,
          Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr
          ⟨e₁, Finset.mem_union_left _ (Finset.mem_cons_self (h := hY) _ _), rfl⟩)
      (by
        simp only [θ, e₀, e₁, Subst.singleVarTerm_applyVar_self, Subst.applyHedge_cons,
          Subst.applyElem_term, Subst.applyTerm_app, Subst.applyElem_hvar, Subst.applyHedge_nil,
          List.append_nil, permActHedge_one, hLY]
        exact alphaEqHedge_refl Δ _)
      (by
        simp only [θ, e₀, e₁, Subst.singleVarTerm_applyVar_self, Subst.applyHedge_cons,
          Subst.applyElem_term, Subst.applyTerm_app, Subst.applyElem_hvar, Subst.applyHedge_nil,
          List.append_nil, permActHedge_one, hRY]
        exact alphaEqHedge_refl Δ _)
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @decH P₀ S Γ σ X Y₁ Y₂ s₁ s₂ q₁ q₂ hmem hhead htail hfresh₁ hfresh₂ hne hY₂ hY₁ =>
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩
    let e₁ : AUP Atom Func IVar HVar := ⟨.hvar Y₁, s₁, q₁⟩
    let e₂ : AUP Atom Func IVar HVar := ⟨.hvar Y₂, s₂, q₂⟩
    let st0 : State Atom Func IVar HVar := ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
    let P' := (P₀.cons e₂ hY₂).cons e₁ hY₁
    let θ := Subst.singleHVar (Atom := Atom) (Func := Func) (IVar := IVar) X
      [.hvar 1 Y₁, .hvar 1 Y₂]
    have he₀P : e₀ ∈ st0.P := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.P ∪ st0.S := Finset.mem_union_left _ he₀P
    have hY₁_not_old : ∀ e ∈ st0.P ∪ st0.S, Var.hvar Y₁ ∉ e.vars := fun e he hm ↦
      hfresh₁ (mem_usedVars_of_mem_union (allAUPs_eq_union st0 ▸ he) hm)
    have hY₂_not_old : ∀ e ∈ st0.P ∪ st0.S, Var.hvar Y₂ ∉ e.vars := fun e he hm ↦
      hfresh₂ (mem_usedVars_of_mem_union (allAUPs_eq_union st0 ▸ he) hm)
    have hY₁_ne_old : ∀ e ∈ st0.P ∪ st0.S, e.var ≠ .hvar Y₁ := fun e he heq ↦
      hY₁_not_old e he (heq ▸ AUP.var_mem_vars e)
    have hY₂_ne_old : ∀ e ∈ st0.P ∪ st0.S, e.var ≠ .hvar Y₂ := fun e he heq ↦
      hY₂_not_old e he (heq ▸ AUP.var_mem_vars e)
    have hY₁_not_dom : Var.hvar Y₁ ∉ σ.dom := fun hd ↦
      hfresh₁ (State.mem_usedVars_of_mem_dom (st := st0) hd)
    have hY₂_not_dom : Var.hvar Y₂ ∉ σ.dom := fun hd ↦
      hfresh₂ (State.mem_usedVars_of_mem_dom (st := st0) hd)
    have toOld : ∀ a ∈ P₀ ∪ S, a ∈ st0.P ∪ st0.S := fun a ha ↦
      (Finset.mem_union.mp ha).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hmem) h))
        (Finset.mem_union_right _)
    have hkeep : ∀ e ∈ st0.P ∪ st0.S, e ≠ e₀ → e ∈ P' ∪ S := fun e he hne' ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · simp only [st0, Finset.mem_cons] at hP
        rcases hP with rfl | hP₀
        · exact (hne' rfl).elim
        · exact Finset.mem_union_left _
            (Finset.mem_cons_of_mem (hb := hY₁) (Finset.mem_cons_of_mem (hb := hY₂) hP₀))
      · exact Finset.mem_union_right _ hS
    have hcase : ∀ a ∈ P' ∪ S, a = e₁ ∨ a = e₂ ∨ a ∈ P₀ ∪ S := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hP | hS
      · simp only [P', Finset.mem_cons] at hP
        rcases hP with rfl | rfl | hP₀
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Finset.mem_union_left _ hP₀))
      · exact Or.inr (Or.inr (Finset.mem_union_right _ hS))
    have huniq' : ∀ a₁ ∈ P' ∪ S, ∀ a₂ ∈ P' ∪ S, a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with rfl | rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | rfl | h₂
      · rfl
      · exact (hne (Var.hvar.inj hv)).elim
      · exact (hY₁_ne_old a₂ (toOld a₂ h₂) hv.symm).elim
      · exact (hne (Var.hvar.inj hv).symm).elim
      · rfl
      · exact (hY₂_ne_old a₂ (toOld a₂ h₂) hv.symm).elim
      · exact (hY₁_ne_old a₁ (toOld a₁ h₁) hv).elim
      · exact (hY₂_ne_old a₁ (toOld a₁ h₁) hv).elim
      · exact huniqOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂) hv
    have hws' : ∀ e ∈ P' ∪ S, e.IsWellSorted := fun e he ↦ by
      rcases hcase e he with rfl | rfl | h
      · rw [AUP.isWellSorted_iff]; intro x hx; cases hx
      · rw [AUP.isWellSorted_iff]; intro x hx; cases hx
      · exact hwsAll e (toOld e h)
    have hθ_ne : ∀ v, v ≠ .hvar X → θ.applyVar v = Hedge.ofVar 1 v := fun v hv ↦ by
      cases v with
      | ivar x => simp [θ]
      | hvar Z =>
        have hZX : Z ≠ X := fun h ↦ hv (congrArg Var.hvar h)
        simp [θ, hZX]
    have hinv' : StateInv A Δ ⟨P', S, Γ, σ.comp θ⟩ :=
      mkStateInv
        (fun e he ↦ by
          simp only [P', Finset.mem_cons] at he
          rcases he with rfl | rfl | hP₀
          · have hb := AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)
            simp only [e₀, atomsHedge_append, Finset.union_subset_iff] at hb
            exact AUP.isBasedOn_iff.mpr ⟨hb.1.1, hb.2.1⟩
          · have hb := AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)
            simp only [e₀, atomsHedge_append, Finset.union_subset_iff] at hb
            exact AUP.isBasedOn_iff.mpr ⟨hb.1.2, hb.2.2⟩
          · exact hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) hP₀))
        hinv.basedOnS
        hinv.basedOnCtx
        (Subst.isBasedOn_comp hinv.basedOnSubst (Subst.isBasedOn_singleHVar (by simp)))
        (fun e he ↦ hws' e (Finset.mem_union_left _ he))
        hinv.wellSortedS
        huniq'
        (fun a₁ h₁ a₂ h₂ ↦ by
          simp only [P', Finset.mem_cons] at h₁
          rcases h₁ with rfl | rfl | hP₀
          · exact (hY₁_ne_old a₂ (Finset.mem_union_right _ h₂)).symm
          · exact (hY₂_ne_old a₂ (Finset.mem_union_right _ h₂)).symm
          · exact hinv.disjointPS a₁ (Finset.mem_cons_of_mem (hb := hmem) hP₀) a₂ h₂)
        (fun e he ↦ notMem_comp_dom
          (by rcases hcase e he with rfl | rfl | h
              · exact hY₁_not_dom
              · exact hY₂_not_dom
              · exact hdomOld e (toOld e h))
          (fun hd ↦ by
            have hEq : e.var = .hvar X := by
              cases hv : e.var with
              | ivar x => rw [hv, Subst.mem_dom_ivar] at hd; simp [θ] at hd
              | hvar Z =>
                rw [hv, Subst.mem_dom_hvar] at hd
                by_contra hneX
                have hZX : Z ≠ X := fun h ↦ hneX (congrArg Var.hvar h)
                simp [θ, hZX] at hd
            rcases hcase e he with rfl | rfl | h
            · exact hY₁_ne_old e₀ he₀U hEq.symm
            · exact hY₂_ne_old e₀ he₀U hEq.symm
            · have heq := huniqOld e (toOld e h) e₀ he₀U hEq
              subst heq
              rcases Finset.mem_union.mp h with hP | hS
              · exact hmem hP
              · exact hinv.disjointPS e₀ he₀P e₀ hS rfl))
        (fun a₁ ha₁ a₂ ha₂ ↦ by
          have hsub1 : varsHedge e₁.lhs ⊆ varsHedge e₀.lhs ∧
              varsHedge e₁.rhs ⊆ varsHedge e₀.rhs := by simp [e₀, e₁]
          have hsub2 : varsHedge e₂.lhs ⊆ varsHedge e₀.lhs ∧
              varsHedge e₂.rhs ⊆ varsHedge e₀.rhs := by simp [e₀, e₂]
          rcases hcase a₁ ha₁ with rfl | rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | rfl | h₂
          · exact ⟨fun h ↦ hY₁_not_old e₀ he₀U (AUP.mem_vars_of_lhs (hsub1.1 h)),
              fun h ↦ hY₁_not_old e₀ he₀U (AUP.mem_vars_of_rhs (hsub1.2 h))⟩
          · exact ⟨fun h ↦ hY₁_not_old e₀ he₀U (AUP.mem_vars_of_lhs (hsub2.1 h)),
              fun h ↦ hY₁_not_old e₀ he₀U (AUP.mem_vars_of_rhs (hsub2.2 h))⟩
          · exact ⟨fun h ↦ hY₁_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_lhs h),
              fun h ↦ hY₁_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_rhs h)⟩
          · exact ⟨fun h ↦ hY₂_not_old e₀ he₀U (AUP.mem_vars_of_lhs (hsub1.1 h)),
              fun h ↦ hY₂_not_old e₀ he₀U (AUP.mem_vars_of_rhs (hsub1.2 h))⟩
          · exact ⟨fun h ↦ hY₂_not_old e₀ he₀U (AUP.mem_vars_of_lhs (hsub2.1 h)),
              fun h ↦ hY₂_not_old e₀ he₀U (AUP.mem_vars_of_rhs (hsub2.2 h))⟩
          · exact ⟨fun h ↦ hY₂_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_lhs h),
              fun h ↦ hY₂_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_rhs h)⟩
          · have hd := htvOld a₁ (toOld a₁ h₁) e₀ he₀U
            exact ⟨fun h ↦ hd.1 (hsub1.1 h), fun h ↦ hd.2 (hsub1.2 h)⟩
          · have hd := htvOld a₁ (toOld a₁ h₁) e₀ he₀U
            exact ⟨fun h ↦ hd.1 (hsub2.1 h), fun h ↦ hd.2 (hsub2.2 h)⟩
          · exact htvOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂))
        hinv.ctxVarsInS
        (mkFreshSame huniq' hws').1
        (mkFreshSame huniq' hws').2
    have hLY₁ := sigmaL_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hY₁) e₁ _))
    have hLY₂ := sigmaL_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S
        (Finset.mem_cons_of_mem (hb := hY₁) (Finset.mem_cons_self (h := hY₂) e₂ P₀)))
    have hRY₁ := sigmaR_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hY₁) e₁ _))
    have hRY₂ := sigmaR_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S
        (Finset.mem_cons_of_mem (hb := hY₁) (Finset.mem_cons_self (h := hY₂) e₂ P₀)))
    simp only [Subst.applyVar_hvar, e₁, e₂] at hLY₁ hLY₂ hRY₁ hRY₂
    have hact := mkActive (M' := P' ∪ S) (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws' hθ_ne
      (by
        intro v hv
        simp only [θ, e₀, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
          varsHedge_cons, varsElem_hvar, varsHedge_nil, Finset.union_empty, Finset.mem_union,
          Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_image.mpr
            ⟨e₁, Finset.mem_union_left _ (Finset.mem_cons_self (h := hY₁) _ _), rfl⟩
        · exact Finset.mem_image.mpr ⟨e₂,
            Finset.mem_union_left _
              (Finset.mem_cons_of_mem (hb := hY₁) (Finset.mem_cons_self (h := hY₂) _ _)), rfl⟩)
      (by
        simp only [θ, e₀, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
          Subst.applyHedge_cons, Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil,
          permActHedge_one, hLY₁, hLY₂]
        exact alphaEqHedge_refl Δ _)
      (by
        simp only [θ, e₀, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
          Subst.applyHedge_cons, Subst.applyElem_hvar, Subst.applyHedge_nil, List.append_nil,
          permActHedge_one, hRY₁, hRY₂]
        exact alphaEqHedge_refl Δ _)
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @absT P₀ S Γ σ χ a b c t₁ t₂ y hmem hcA hfc₁ hfc₂ hfresh hy =>
    let e₀ : AUP Atom Func IVar HVar := ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩
    let t₁' := permActTerm (AtomPerm.swap c a) t₁
    let t₂' := permActTerm (AtomPerm.swap c b) t₂
    let e₁ : AUP Atom Func IVar HVar := ⟨.ivar y, [.term t₁'], [.term t₂']⟩
    let st0 : State Atom Func IVar HVar := ⟨P₀.cons e₀ hmem, S, Γ, σ⟩
    let θ := Subst.singleVarTerm (Atom := Atom) (Func := Func) χ (.abs c (.ivar 1 y))
    have he₀P : e₀ ∈ st0.P := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.P ∪ st0.S := Finset.mem_union_left _ he₀P
    have hy_not_old : ∀ e ∈ st0.P ∪ st0.S, Var.ivar y ∉ e.vars := fun e he hm ↦
      hfresh (mem_usedVars_of_mem_union (allAUPs_eq_union st0 ▸ he) hm)
    have hy_ne_old : ∀ e ∈ st0.P ∪ st0.S, e.var ≠ .ivar y := fun e he heq ↦
      hy_not_old e he (heq ▸ AUP.var_mem_vars e)
    have hy_not_dom : Var.ivar y ∉ σ.dom := fun hd ↦
      hfresh (State.mem_usedVars_of_mem_dom (st := st0) hd)
    have toOld : ∀ a ∈ P₀ ∪ S, a ∈ st0.P ∪ st0.S := fun a ha ↦
      (Finset.mem_union.mp ha).elim
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hmem) h))
        (Finset.mem_union_right _)
    have hkeep : ∀ e ∈ st0.P ∪ st0.S, e ≠ e₀ → e ∈ P₀.cons e₁ hy ∪ S := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · simp only [st0, Finset.mem_cons] at hP
        rcases hP with rfl | hP₀
        · exact (hne rfl).elim
        · exact Finset.mem_union_left _ (Finset.mem_cons_of_mem (hb := hy) hP₀)
      · exact Finset.mem_union_right _ hS
    have hcase : ∀ a ∈ P₀.cons e₁ hy ∪ S, a = e₁ ∨ a ∈ P₀ ∪ S := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hP | hS
      · rcases Finset.mem_cons.mp hP with rfl | hP₀
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union_left _ hP₀)
      · exact Or.inr (Finset.mem_union_right _ hS)
    have huniq' : ∀ a₁ ∈ P₀.cons e₁ hy ∪ S, ∀ a₂ ∈ P₀.cons e₁ hy ∪ S,
        a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
      · rfl
      · exact (hy_ne_old a₂ (toOld a₂ h₂) hv.symm).elim
      · exact (hy_ne_old a₁ (toOld a₁ h₁) hv).elim
      · exact huniqOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂) hv
    have hws' : ∀ e ∈ P₀.cons e₁ hy ∪ S, e.IsWellSorted := fun e he ↦ by
      rcases hcase e he with rfl | h
      · rw [AUP.isWellSorted_iff]; intro z _; exact ⟨⟨t₁', rfl⟩, ⟨t₂', rfl⟩⟩
      · exact hwsAll e (toOld e h)
    have hinv' : StateInv A Δ ⟨P₀.cons e₁ hy, S, Γ, σ.comp θ⟩ :=
      mkStateInv
        (fun e he ↦ by
          simp only [Finset.mem_cons] at he
          rcases he with rfl | hP₀
          · have hb := AUP.isBasedOn_iff.mp (hinv.basedOnP e₀ he₀P)
            simp only [e₀, atomsHedge_cons, atomsElem_term, atomsTerm_abs,
              atomsHedge_nil, Finset.union_empty, Finset.insert_subset_iff] at hb
            exact AUP.isBasedOn_iff.mpr ⟨by simpa [e₁, t₁'] using
                (atoms_permAct_subset_all (AtomPerm.isBasedOn_swap hcA hb.1.1)).1 t₁ hb.1.2,
              by simpa [e₁, t₂'] using
                (atoms_permAct_subset_all (AtomPerm.isBasedOn_swap hcA hb.2.1)).1 t₂ hb.2.2⟩
          · exact hinv.basedOnP e (Finset.mem_cons_of_mem (hb := hmem) hP₀))
        hinv.basedOnS
        hinv.basedOnCtx
        (Subst.isBasedOn_comp hinv.basedOnSubst
          (Subst.singleVarTerm_isBasedOn χ (by simpa using hcA)))
        (fun e he ↦ hws' e (Finset.mem_union_left _ he))
        hinv.wellSortedS
        huniq'
        (fun a₁ h₁ a₂ h₂ ↦ by
          simp only [Finset.mem_cons] at h₁
          rcases h₁ with rfl | hP₀
          · exact (hy_ne_old a₂ (Finset.mem_union_right _ h₂)).symm
          · exact hinv.disjointPS a₁ (Finset.mem_cons_of_mem (hb := hmem) hP₀) a₂ h₂)
        (fun e he ↦ notMem_comp_dom
          (by rcases hcase e he with rfl | h
              · exact hy_not_dom
              · exact hdomOld e (toOld e h))
          (fun hd ↦ by
            have hEq : e.var = χ := Finset.mem_singleton.mp (Subst.singleVarTerm_dom_subset χ _ hd)
            rcases hcase e he with rfl | h
            · exact hy_ne_old e₀ he₀U hEq.symm
            · have heq := huniqOld e (toOld e h) e₀ he₀U hEq
              subst heq
              rcases Finset.mem_union.mp h with hP | hS
              · exact hmem hP
              · exact hinv.disjointPS e₀ he₀P e₀ hS rfl))
        (fun a₁ ha₁ a₂ ha₂ ↦ by
          have hsub : varsHedge e₁.lhs = varsHedge e₀.lhs ∧
              varsHedge e₁.rhs = varsHedge e₀.rhs := by simp [e₀, e₁, t₁', t₂']
          rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
          · rw [hsub.1, hsub.2]
            exact ⟨fun h ↦ hy_not_old e₀ he₀U (AUP.mem_vars_of_lhs h),
              fun h ↦ hy_not_old e₀ he₀U (AUP.mem_vars_of_rhs h)⟩
          · exact ⟨fun h ↦ hy_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_lhs h),
              fun h ↦ hy_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_rhs h)⟩
          · rw [hsub.1, hsub.2]; exact htvOld a₁ (toOld a₁ h₁) e₀ he₀U
          · exact htvOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂))
        hinv.ctxVarsInS
        (mkFreshSame huniq' hws').1
        (mkFreshSame huniq' hws').2
    have hLy := sigmaL_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hy) e₁ P₀))
    have hRy := sigmaR_applyVar_of_mem huniq' hws'
      (Finset.mem_union_left S (Finset.mem_cons_self (h := hy) e₁ P₀))
    simp only [Subst.applyVar_ivar, e₁, List.cons.injEq, HedgeElem.term.injEq, and_true] at hLy hRy
    have hact := mkActive (M' := P₀.cons e₁ hy ∪ S) (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws'
      (fun v hne ↦ Subst.singleVarTerm_applyVar_ne hne _)
      (by
        simp only [θ, e₀, Subst.singleVarTerm_applyVar_self, varsHedge_cons, varsElem_term,
          varsTerm_abs, varsTerm_ivar, varsHedge_nil, Finset.union_empty,
          Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr
          ⟨e₁, Finset.mem_union_left _ (Finset.mem_cons_self (h := hy) _ _), rfl⟩)
      (by
        simp only [θ, e₀, e₁, Subst.singleVarTerm_applyVar_self, Subst.applyHedge_cons,
          Subst.applyElem_term, Subst.applyTerm_abs, Subst.applyTerm_ivar, Subst.applyHedge_nil,
          permActTerm_one, hLy, t₁']
        simp [alphaEqTerm_abs_rename hfc₁])
      (by
        simp only [θ, e₀, e₁, Subst.singleVarTerm_applyVar_self, Subst.applyHedge_cons,
          Subst.applyElem_term, Subst.applyTerm_abs, Subst.applyTerm_ivar, Subst.applyHedge_nil,
          permActTerm_one, hRy, t₂']
        simp [alphaEqTerm_abs_rename hfc₂])
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @solT P₀ S S' Γ σ χ r₁ r₂ hmem _ hS' =>
    simpa [allAUPs_eq_union] using
      solStep_invariant_and_theta (e₀ := ⟨χ, [r₁], [r₂]⟩) hmem hS' hinv
  | @solH P₀ S S' Γ σ X s q hmem _ hS' =>
    simpa [allAUPs_eq_union] using
      solStep_invariant_and_theta (e₀ := ⟨.hvar X, s, q⟩) hmem hS' hinv
  | @mer P S₀ Γ σ e₁ e₂ π h₁ h₂ hsort hπA heqL heqR =>
    let S' := S₀.cons e₁ h₁
    let S_old := S'.cons e₂ h₂
    let θ := Subst.merSubst (Func := Func) e₁.var e₂.var π
    have he₁S' : e₁ ∈ S' := Finset.mem_cons_self (h := h₁) _ _
    have he₁U' : e₁ ∈ P ∪ S' := Finset.mem_union_right _ he₁S'
    have he₂U : e₂ ∈ P ∪ S_old := Finset.mem_union_right _ (Finset.mem_cons_self (h := h₂) _ _)
    have hsubU : P ∪ S' ⊆ P ∪ S_old := fun e he ↦
      (Finset.mem_union.mp he).elim (Finset.mem_union_left _)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_cons_of_mem (hb := h₂) h))
    have hkeep : ∀ e ∈ P ∪ S_old, e ≠ e₂ → e ∈ P ∪ S' := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · exact Finset.mem_union_left _ hP
      · rcases Finset.mem_cons.mp hS with rfl | hS'
        · exact (hne rfl).elim
        · exact Finset.mem_union_right _ hS'
    have huniq' : ∀ a₁ ∈ P ∪ S', ∀ a₂ ∈ P ∪ S', a₁.var = a₂.var → a₁ = a₂ :=
      fun a₁ h₁' a₂ h₂' hv ↦ huniqOld a₁ (hsubU h₁') a₂ (hsubU h₂') hv
    have hws' : ∀ e ∈ P ∪ S', e.IsWellSorted := fun e he ↦ hwsAll e (hsubU he)
    have hL0 : AlphaEqHedge Δ ((sigmaL (P ∪ S')).applyHedge (θ.applyVar e₂.var)) e₂.lhs := by
      rw [Subst.merSubst_applyVar_self hsort π]
      have hL1 := sigmaL_applyVar_of_mem huniq' hws' he₁U'
      cases hv : e₁.var with
      | ivar x =>
        rw [hv, Subst.applyVar_ivar] at hL1
        have hact : (sigmaL (P ∪ S')).applyHedge (Hedge.ofVar π (.ivar x)) =
            permActHedge π e₁.lhs := by
          rw [← hL1]; simp
        rw [hact]; exact heqL
      | hvar X =>
        rw [hv, Subst.applyVar_hvar] at hL1
        simp only [Hedge.ofVar_hvar, Subst.applyHedge_cons, Subst.applyElem_hvar,
          Subst.applyHedge_nil, List.append_nil, hL1]
        exact heqL
    have hR0 : AlphaEqHedge Δ ((sigmaR (P ∪ S')).applyHedge (θ.applyVar e₂.var)) e₂.rhs := by
      rw [Subst.merSubst_applyVar_self hsort π]
      have hR1 := sigmaR_applyVar_of_mem huniq' hws' he₁U'
      cases hv : e₁.var with
      | ivar x =>
        rw [hv, Subst.applyVar_ivar] at hR1
        have hact : (sigmaR (P ∪ S')).applyHedge (Hedge.ofVar π (.ivar x)) =
            permActHedge π e₁.rhs := by
          rw [← hR1]; simp
        rw [hact]; exact heqR
      | hvar X =>
        rw [hv, Subst.applyVar_hvar] at hR1
        simp only [Hedge.ofVar_hvar, Subst.applyHedge_cons, Subst.applyElem_hvar,
          Subst.applyHedge_nil, List.append_nil, hR1]
        exact heqR
    have hact := mkActive (M' := P ∪ S') (e₀ := e₂) (θ := θ) he₂U hkeep huniq' hws'
      (fun v hne ↦ Subst.merSubst_applyVar_ne hne π)
      (by
        rw [Subst.merSubst_applyVar_self hsort π]
        have hv1 : e₁.var ∈ (P ∪ S').image AUP.var := Finset.mem_image.mpr ⟨e₁, he₁U', rfl⟩
        cases hv : e₁.var <;> simpa [hv] using hv1)
      hL0 hR0
    have hinv' : StateInv A Δ ⟨P, S', instCtx Γ θ, σ.comp θ⟩ :=
      mkStateInv
        hinv.basedOnP
        (fun e he ↦ hinv.basedOnS e (Finset.mem_cons_of_mem (hb := h₂) he))
        (instCtx_isBasedOn hinv.basedOnCtx (Subst.merSubst_isBasedOn _ _ hπA))
        (Subst.isBasedOn_comp hinv.basedOnSubst (Subst.merSubst_isBasedOn _ _ hπA))
        hinv.wellSortedP
        (fun e he ↦ hinv.wellSortedS e (Finset.mem_cons_of_mem (hb := h₂) he))
        huniq'
        (fun a₁ h₁' a₂ h₂' ↦ hinv.disjointPS a₁ h₁' a₂ (Finset.mem_cons_of_mem (hb := h₂) h₂'))
        (fun e he ↦ notMem_comp_dom (hdomOld e (hsubU he)) (fun hd ↦ by
          have hEq : e.var = e₂.var := Finset.mem_singleton.mp (Subst.merSubst_dom_subset _ _ _ hd)
          have heq := huniqOld e (hsubU he) e₂ he₂U hEq
          rw [heq] at he
          rcases Finset.mem_union.mp he with hP | hS
          · exact hinv.disjointPS e₂ hP e₂ (Finset.mem_cons_self (h := h₂) _ _) rfl
          · exact h₂ hS))
        (fun a₁ h₁' a₂ h₂' ↦ htvOld a₁ (hsubU h₁') a₂ (hsubU h₂'))
        (fun q hq ↦ by
          have hsub := instCtx_vars_subset Γ θ (FreshCtx.mem_vars_iff.mpr ⟨q, hq, rfl⟩)
          rcases Finset.mem_biUnion.mp hsub with ⟨p, hp, hvp⟩
          by_cases hp2 : p.2 = e₂.var
          · rw [hp2, Subst.merSubst_applyVar_self hsort π] at hvp
            have hq2 : q.2 = e₁.var := by
              cases hv : e₁.var <;> simpa [hv] using hvp
            exact ⟨e₁, he₁S', hq2.symm⟩
          · rw [Subst.merSubst_applyVar_ne hp2] at hvp
            have hq2 : q.2 = p.2 := by
              cases hv : p.2 <;> simpa [hv] using hvp
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            simp only [Finset.mem_cons] at heS
            rcases heS with rfl | heS'
            · exact (hp2 hv.symm).elim
            · exact ⟨e, by simp [S', heS'], hv.trans hq2.symm⟩)
        (fresh_instCtx_of_single_susp
          (Subst.merSubst_applyVar_self hsort π)
          (fun v hne ↦ Subst.merSubst_applyVar_ne hne π)
          (fun p hp ↦ by
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            exact (hact.2 p.2 (Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ heS, hv⟩)).1)
          hfLOld)
        (fresh_instCtx_of_single_susp
          (Subst.merSubst_applyVar_self hsort π)
          (fun v hne ↦ Subst.merSubst_applyVar_ne hne π)
          (fun p hp ↦ by
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            exact (hact.2 p.2 (Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ heS, hv⟩)).2)
          hfROld)
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩
  | @narT P S₀ Γ σ X t₁ t₂ x hmem hfresh hx =>
    let e₀ : AUP Atom Func IVar HVar := ⟨.hvar X, [.term t₁], [.term t₂]⟩
    let e₁ : AUP Atom Func IVar HVar := ⟨.ivar x, [.term t₁], [.term t₂]⟩
    let st0 : State Atom Func IVar HVar := ⟨P, S₀.cons e₀ hmem, Γ, σ⟩
    let S' := S₀.cons e₁ hx
    let θ := Subst.singleHVar (Atom := Atom) (Func := Func) X [.term (.ivar 1 x)]
    have he₀S : e₀ ∈ st0.S := Finset.mem_cons_self (h := hmem) _ _
    have he₀U : e₀ ∈ st0.P ∪ st0.S := Finset.mem_union_right _ he₀S
    have hx_not_old : ∀ e ∈ st0.P ∪ st0.S, Var.ivar x ∉ e.vars := fun e he hm ↦
      hfresh (mem_usedVars_of_mem_union (allAUPs_eq_union st0 ▸ he) hm)
    have hx_ne_old : ∀ e ∈ st0.P ∪ st0.S, e.var ≠ .ivar x := fun e he heq ↦
      hx_not_old e he (heq ▸ AUP.var_mem_vars e)
    have hx_not_dom : Var.ivar x ∉ σ.dom := fun hd ↦
      hfresh (State.mem_usedVars_of_mem_dom (st := st0) hd)
    have toOld : ∀ a ∈ P ∪ S₀, a ∈ st0.P ∪ st0.S := fun a ha ↦
      (Finset.mem_union.mp ha).elim (Finset.mem_union_left _)
        (fun h ↦ Finset.mem_union_right _ (Finset.mem_cons_of_mem (hb := hmem) h))
    have hkeep : ∀ e ∈ st0.P ∪ st0.S, e ≠ e₀ → e ∈ P ∪ S' := fun e he hne ↦ by
      rcases Finset.mem_union.mp he with hP | hS
      · exact Finset.mem_union_left _ hP
      · simp only [st0, Finset.mem_cons] at hS
        rcases hS with rfl | hS₀
        · exact (hne rfl).elim
        · exact Finset.mem_union_right _ (Finset.mem_cons_of_mem (hb := hx) hS₀)
    have hcase : ∀ a ∈ P ∪ S', a = e₁ ∨ a ∈ P ∪ S₀ := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hP | hS
      · exact Or.inr (Finset.mem_union_left _ hP)
      · simp only [S', Finset.mem_cons] at hS
        rcases hS with rfl | hS₀
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_union_right _ hS₀)
    have huniq' : ∀ a₁ ∈ P ∪ S', ∀ a₂ ∈ P ∪ S', a₁.var = a₂.var → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ hv
      rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
      · rfl
      · exact (hx_ne_old a₂ (toOld a₂ h₂) hv.symm).elim
      · exact (hx_ne_old a₁ (toOld a₁ h₁) hv).elim
      · exact huniqOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂) hv
    have hws' : ∀ e ∈ P ∪ S', e.IsWellSorted := fun e he ↦ by
      rcases hcase e he with rfl | h
      · rw [AUP.isWellSorted_iff]; intro z _; exact ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
      · exact hwsAll e (toOld e h)
    have hθ_self : θ.applyVar (.hvar X) = Hedge.ofVar 1 (.ivar x) := by
      simp [θ]
    have hθ_ne : ∀ v, v ≠ .hvar X → θ.applyVar v = Hedge.ofVar 1 v := fun v hv ↦ by
      cases v with
      | ivar z => simp [θ]
      | hvar Z =>
        have hZX : Z ≠ X := fun h ↦ hv (congrArg Var.hvar h)
        simp [θ, hZX]
    have hLx := sigmaL_applyVar_of_mem huniq' hws'
      (Finset.mem_union_right P (Finset.mem_cons_self (h := hx) e₁ S₀))
    have hRx := sigmaR_applyVar_of_mem huniq' hws'
      (Finset.mem_union_right P (Finset.mem_cons_self (h := hx) e₁ S₀))
    simp only [Subst.applyVar_ivar, e₁, List.cons.injEq, HedgeElem.term.injEq, and_true] at hLx hRx
    have hact := mkActive (M' := P ∪ S') (e₀ := e₀) (θ := θ) he₀U hkeep huniq' hws' hθ_ne
      (by
        simp only [e₀, hθ_self, Hedge.ofVar_ivar, varsHedge_cons, varsElem_term, varsTerm_ivar,
          varsHedge_nil, Finset.union_empty, Finset.singleton_subset_iff]
        exact Finset.mem_image.mpr
          ⟨e₁, Finset.mem_union_right _ (Finset.mem_cons_self (h := hx) _ _), rfl⟩)
      (by
        simp only [θ, e₀, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
          Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_ivar, Subst.applyHedge_nil,
          permActTerm_one, hLx]
        exact alphaEqHedge_refl Δ _)
      (by
        simp only [θ, e₀, Subst.applyVar_hvar, Subst.singleHVar_hvarMap, ↓reduceIte,
          Subst.applyHedge_cons, Subst.applyElem_term, Subst.applyTerm_ivar, Subst.applyHedge_nil,
          permActTerm_one, hRx]
        exact alphaEqHedge_refl Δ _)
    have hinv' : StateInv A Δ ⟨P, S', instCtx Γ θ, σ.comp θ⟩ :=
      mkStateInv
        hinv.basedOnP
        (fun e he ↦ by
          simp only [S', Finset.mem_cons] at he
          rcases he with rfl | hS₀
          · have hb := AUP.isBasedOn_iff.mp (hinv.basedOnS e₀ he₀S)
            exact AUP.isBasedOn_iff.mpr hb
          · exact hinv.basedOnS e (Finset.mem_cons_of_mem (hb := hmem) hS₀))
        (instCtx_isBasedOn hinv.basedOnCtx (Subst.isBasedOn_singleHVar (by simp)))
        (Subst.isBasedOn_comp hinv.basedOnSubst (Subst.isBasedOn_singleHVar (by simp)))
        hinv.wellSortedP
        (fun e he ↦ hws' e (Finset.mem_union_right _ he))
        huniq'
        (fun a₁ h₁ a₂ h₂ ↦ by
          simp only [S', Finset.mem_cons] at h₂
          rcases h₂ with rfl | hS₀
          · exact hx_ne_old a₁ (Finset.mem_union_left _ h₁)
          · exact hinv.disjointPS a₁ h₁ a₂ (Finset.mem_cons_of_mem (hb := hmem) hS₀))
        (fun e he ↦ notMem_comp_dom
          (by rcases hcase e he with rfl | h
              · exact hx_not_dom
              · exact hdomOld e (toOld e h))
          (fun hd ↦ by
            have hEq : e.var = .hvar X := by
              cases hv : e.var with
              | ivar z => rw [hv, Subst.mem_dom_ivar] at hd; simp [θ] at hd
              | hvar Z =>
                rw [hv, Subst.mem_dom_hvar] at hd
                by_contra hneX
                have hZX : Z ≠ X := fun h ↦ hneX (congrArg Var.hvar h)
                simp [θ, hZX] at hd
            rcases hcase e he with rfl | h
            · exact hx_ne_old e₀ he₀U hEq.symm
            · have heq := huniqOld e (toOld e h) e₀ he₀U hEq
              subst heq
              rcases Finset.mem_union.mp h with hP | hS
              · exact hinv.disjointPS e₀ hP e₀ he₀S rfl
              · exact hmem hS))
        (fun a₁ ha₁ a₂ ha₂ ↦ by
          rcases hcase a₁ ha₁ with rfl | h₁ <;> rcases hcase a₂ ha₂ with rfl | h₂
          · exact ⟨fun h ↦ hx_not_old e₀ he₀U (AUP.mem_vars_of_lhs h),
              fun h ↦ hx_not_old e₀ he₀U (AUP.mem_vars_of_rhs h)⟩
          · exact ⟨fun h ↦ hx_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_lhs h),
              fun h ↦ hx_not_old a₂ (toOld a₂ h₂) (AUP.mem_vars_of_rhs h)⟩
          · exact htvOld a₁ (toOld a₁ h₁) e₀ he₀U
          · exact htvOld a₁ (toOld a₁ h₁) a₂ (toOld a₂ h₂))
        (fun q hq ↦ by
          have hsub := instCtx_vars_subset Γ θ (FreshCtx.mem_vars_iff.mpr ⟨q, hq, rfl⟩)
          rcases Finset.mem_biUnion.mp hsub with ⟨p, hp, hvp⟩
          by_cases hpX : p.2 = .hvar X
          · rw [hpX, hθ_self] at hvp
            simp only [Hedge.ofVar_ivar, varsHedge_cons, varsElem_term, varsTerm_ivar,
              varsHedge_nil,
              Finset.union_empty, Finset.mem_singleton] at hvp
            exact ⟨e₁, Finset.mem_cons_self (h := hx) _ _, hvp.symm⟩
          · rw [hθ_ne p.2 hpX] at hvp
            have hq2 : q.2 = p.2 := by
              cases hv : p.2 <;> simpa [hv] using hvp
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            simp only [Finset.mem_cons] at heS
            rcases heS with rfl | heS₀
            · exact (hpX hv.symm).elim
            · exact ⟨e, Finset.mem_cons_of_mem (hb := hx) heS₀, hv.trans hq2.symm⟩)
        (fresh_instCtx_of_single_susp hθ_self hθ_ne
          (fun p hp ↦ by
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            exact (hact.2 p.2 (Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ heS, hv⟩)).1)
          hfLOld)
        (fresh_instCtx_of_single_susp hθ_self hθ_ne
          (fun p hp ↦ by
            rcases hinv.ctxVarsInS p hp with ⟨e, heS, hv⟩
            exact (hact.2 p.2 (Finset.mem_image.mpr ⟨e, Finset.mem_union_right _ heS, hv⟩)).2)
          hfROld)
    exact ⟨hinv', θ, rfl, hact.1, hact.2⟩

/-- **Lemma 1** (`lem:state-invariant`): Given a well-formed `A`-based state satisfying
`StateInv A Δ st`, any `VNAU` step `st ⟹ st'` preserves `StateInv` and ensures that for every
`χ : l ≜ r ∈ P ∪ S ∪ P' ∪ S'`, `⟨Γ', χσ'⟩` is an `A`-based generalization of `⟨Δ, l⟩`
and `⟨Δ, r⟩`. -/
public theorem vnau_state_invariant [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar}
    (hinv : StateInv A Δ st) (hstep : VNAUStep A Δ st st') :
    StateInv A Δ st' ∧
      ∀ e, (e ∈ st.P ∨ e ∈ st.S ∨ e ∈ st'.P ∨ e ∈ st'.S) →
        IsABasedGeneralization A ⟨Δ, e.lhs⟩ ⟨Δ, e.rhs⟩ ⟨st'.ctx, st'.subst.applyVar e.var⟩ := by
  classical
  rcases vnau_step_invariant_and_theta hinv hstep with ⟨hinv', θ, hθ, _, hpt⟩
  have hwsOld : ∀ a ∈ st.allAUPs, a.IsWellSorted := fun a ha ↦
    (State.mem_allAUPs_iff.mp ha).elim (hinv.wellSortedP a) (hinv.wellSortedS a)
  have hwsNew : ∀ a ∈ st'.allAUPs, a.IsWellSorted := fun a ha ↦
    (State.mem_allAUPs_iff.mp ha).elim (hinv'.wellSortedP a) (hinv'.wellSortedS a)
  refine ⟨hinv', fun e he ↦ ?_⟩
  rw [isABasedGeneralization_iff, TermInCtx.isBasedOn_iff, isGeneralization_iff]
  have hLR : AlphaEqHedge Δ ((sigmaL st'.allAUPs).applyHedge (st'.subst.applyVar e.var)) e.lhs ∧
      AlphaEqHedge Δ ((sigmaR st'.allAUPs).applyHedge (st'.subst.applyVar e.var)) e.rhs := by
    have hsplit : e ∈ st.allAUPs ∨ e ∈ st'.allAUPs := by
      simp only [State.mem_allAUPs_iff]; tauto
    rcases hsplit with heOld | he'
    · have hact := hpt e.var (Finset.mem_image.mpr ⟨e, heOld, rfl⟩)
      rw [sigmaL_applyVar_of_mem hinv.uniqueVars hwsOld heOld,
        sigmaR_applyVar_of_mem hinv.uniqueVars hwsOld heOld] at hact
      rw [hθ, Subst.applyVar_comp, Subst.applyVar_eq_of_notMem_dom (hinv.disjointDom e heOld),
        applyHedge_ofVar_one]
      exact hact
    · rw [Subst.applyVar_eq_of_notMem_dom (hinv'.disjointDom e he'),
        applyHedge_ofVar_one, applyHedge_ofVar_one,
        sigmaL_applyVar_of_mem hinv'.uniqueVars hwsNew he',
        sigmaR_applyVar_of_mem hinv'.uniqueVars hwsNew he']
      exact ⟨alphaEqHedge_refl Δ _, alphaEqHedge_refl Δ _⟩
  exact ⟨⟨hinv'.basedOnCtx,
      Hedge.isBasedOn_iff.mpr (Subst.isBasedOn_applyVar hinv'.basedOnSubst e.var)⟩,
    moreGeneral_iff.mpr ⟨sigmaL st'.allAUPs, hinv'.freshL, hLR.1⟩,
    moreGeneral_iff.mpr ⟨sigmaR st'.allAUPs, hinv'.freshR, hLR.2⟩⟩

/-- **Theorem 2 (Soundness)** (`thm:soundness`): Given `A`-based hedges `l, r`, an `A`-based
freshness context `Δ`, and a fresh hedge variable `X`, any `VNAU` derivation
`{X : l ≜ r}; ∅; ∅; id ⟹⁺ ∅; S; Γ; σ` computes an `A`-based generalization `⟨Γ, Xσ⟩` of
`⟨Δ, l⟩` and `⟨Δ, r⟩`. -/
public theorem vnau_soundness [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {X : HVar}
    {l r : Hedge Atom Func IVar HVar}
    {S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hl : Hedge.IsBasedOn A l) (hr : Hedge.IsBasedOn A r)
    (hXl : Var.hvar X ∉ varsHedge l) (hXr : Var.hvar X ∉ varsHedge r)
    (hderiv : VNAUDerivPlus A Δ (State.init X l r) ⟨∅, S, Γ, σ⟩) :
    IsABasedGeneralization A ⟨Δ, l⟩ ⟨Δ, r⟩ ⟨Γ, σ.hvarMap X⟩ := by
  classical
  have hmain : ∀ st, VNAUDerivStar A Δ (State.init X l r) st →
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
      · simp only [State.init_subst, Subst.id_hvarMap, varsHedge_cons, varsElem_hvar, varsHedge_nil,
          Finset.union_empty, Finset.singleton_subset_iff]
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
      rcases vnau_step_invariant_and_theta hinv₁ hstep with ⟨hinv₂, θ, hθ, hvarsθ, hpt⟩
      refine ⟨hinv₂, ?_, ?_, ?_⟩
      · rw [hθ, Subst.comp_hvarMap]
        exact varsHedge_apply_subset hvarsθ (st₁.subst.hvarMap X) hvars₁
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
    ?_, ?_⟩
  · rw [moreGeneral_iff]
    exact ⟨sigmaL (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshL, heqLF⟩
  · rw [moreGeneral_iff]
    exact ⟨sigmaR (State.allAUPs ⟨∅, S, Γ, σ⟩), hinvF.freshR, heqRF⟩

end Soundness

end Papers.arxiv_2509_25023
