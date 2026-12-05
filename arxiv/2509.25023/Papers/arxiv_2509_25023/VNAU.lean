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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2509_25023.AlphaEquiv

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Variadic Nominal Anti-Unification (`VNAU`): Rules and Termination

This module formalizes the rule system and Termination theorem of Section 4 of
Baumgartner and Kutsia (`arXiv:2509.25023`):

- anti-unification problems (`AUP`), algorithm states (`State`), initial and final states;
- the nine transformation rules of `VNAU` (`Tri-T`, `Tri-H`, `Dec-T`, `Dec-H`, `Abs-T`,
  `Sol-T`, `Sol-H`, `Mer`, `Nar-T`), together with canonical fresh-variable allocation
  (`VNAUDetStep`) and the literal `Sol-T` side condition (`LiteralSolTCond`) used in
  formalization-notes counterexamples;
- the 5-component lexicographic complexity measure `stateMeasure` and **Theorem 1 (Termination)**
  (`vnau_step_measure_lt`, `vnau_wellFounded`, `vnau_det_finite_branching`, `vnau_termination`).

## Main definitions

- `AUP`, `State`, `State.init`, `VNAUStep`, `VNAUDetStep`, `IsFinalState`.
- `Measure`, `stateMeasure`.

## Main results

- `finalState_P_eq_empty`: every final well-sorted state has empty problem set `P = ∅`.
- `vnau_step_measure_lt`, `vnau_wellFounded`, `vnau_det_finite_branching`, `vnau_termination`
  (Theorem 1).
-/

public section

namespace Papers.arxiv_2509_25023

/-! ### Anti-unification problems (`AUP`) and states -/

/-- An anti-unification problem `χ : l ≜ r` pairing a generalization variable with two hedges. -/
@[ext] public structure AUP (Atom Func IVar HVar : Type*) where
  /-- Generalization variable `χ`. -/
  var : Var IVar HVar
  /-- Left hedge (or singleton term) `l`. -/
  lhs : Hedge Atom Func IVar HVar
  /-- Right hedge (or singleton term) `r`. -/
  rhs : Hedge Atom Func IVar HVar

namespace AUP

variable {Atom Func IVar HVar : Type*}

/-- Sum of function symbol and abstraction occurrences in an AUP. -/
public def funcAbsCount (e : AUP Atom Func IVar HVar) : ℕ :=
  funcAbsCountHedge e.lhs + funcAbsCountHedge e.rhs

public theorem funcAbsCount_eq (e : AUP Atom Func IVar HVar) :
    e.funcAbsCount = funcAbsCountHedge e.lhs + funcAbsCountHedge e.rhs := by rfl

/-- Squared problem length `|l, r|²` of an AUP. -/
public def sqLen (e : AUP Atom Func IVar HVar) : ℕ :=
  (e.lhs.length + e.rhs.length) ^ 2

public theorem sqLen_eq (e : AUP Atom Func IVar HVar) :
    e.sqLen = (e.lhs.length + e.rhs.length) ^ 2 := by rfl

/-- Number of hedge variable occurrences in an AUP (including its generalization variable). -/
public def hvarCount (e : AUP Atom Func IVar HVar) : ℕ :=
  (match e.var with | .hvar _ => 1 | .ivar _ => 0) +
    hvarCountHedge e.lhs + hvarCountHedge e.rhs

public theorem hvarCount_eq (e : AUP Atom Func IVar HVar) :
    e.hvarCount = (match e.var with | .hvar _ => 1 | .ivar _ => 0) +
      hvarCountHedge e.lhs + hvarCountHedge e.rhs := by rfl

/-- All variables occurring in an AUP (generalization variable plus term variables). -/
public def vars [DecidableEq IVar] [DecidableEq HVar] (e : AUP Atom Func IVar HVar) :
    Finset (Var IVar HVar) :=
  insert e.var (varsHedge e.lhs ∪ varsHedge e.rhs)

/-- An AUP is `A`-based iff both sides are `A`-based. -/
public def IsBasedOn [DecidableEq Atom] (A : Finset Atom) (e : AUP Atom Func IVar HVar) : Prop :=
  atomsHedge e.lhs ⊆ A ∧ atomsHedge e.rhs ⊆ A

/-- An AUP is well-sorted iff individual generalization variables pair individual terms. -/
public def IsWellSorted (e : AUP Atom Func IVar HVar) : Prop :=
  ∀ x, e.var = .ivar x →
    (∃ t₁, e.lhs = [HedgeElem.term t₁]) ∧ (∃ t₂, e.rhs = [HedgeElem.term t₂])

public theorem mem_vars_iff [DecidableEq IVar] [DecidableEq HVar]
    {e : AUP Atom Func IVar HVar} {v : Var IVar HVar} :
    v ∈ e.vars ↔ v = e.var ∨ v ∈ varsHedge e.lhs ∨ v ∈ varsHedge e.rhs := by
  simp [AUP.vars]

public theorem var_mem_vars [DecidableEq IVar] [DecidableEq HVar] (e : AUP Atom Func IVar HVar) :
    e.var ∈ e.vars :=
  mem_vars_iff.mpr (Or.inl rfl)

public theorem mem_vars_of_lhs [DecidableEq IVar] [DecidableEq HVar]
    {e : AUP Atom Func IVar HVar} {v : Var IVar HVar} (h : v ∈ varsHedge e.lhs) :
    v ∈ e.vars :=
  mem_vars_iff.mpr (Or.inr (Or.inl h))

public theorem mem_vars_of_rhs [DecidableEq IVar] [DecidableEq HVar]
    {e : AUP Atom Func IVar HVar} {v : Var IVar HVar} (h : v ∈ varsHedge e.rhs) :
    v ∈ e.vars :=
  mem_vars_iff.mpr (Or.inr (Or.inr h))

public theorem isBasedOn_iff [DecidableEq Atom] {A : Finset Atom} {e : AUP Atom Func IVar HVar} :
    e.IsBasedOn A ↔ atomsHedge e.lhs ⊆ A ∧ atomsHedge e.rhs ⊆ A := Iff.rfl

public theorem isWellSorted_iff {e : AUP Atom Func IVar HVar} :
    e.IsWellSorted ↔
      ∀ x, e.var = .ivar x →
        (∃ t₁, e.lhs = [HedgeElem.term t₁]) ∧ (∃ t₂, e.rhs = [HedgeElem.term t₂]) := Iff.rfl

end AUP

/-- A `VNAU` algorithm state `P ; S ; Γ ; σ`. -/
@[ext] public structure State (Atom Func IVar HVar : Type*) where
  /-- Pending anti-unification problem set `P`. -/
  P : Finset (AUP Atom Func IVar HVar)
  /-- Store of solved anti-unification problems `S`. -/
  S : Finset (AUP Atom Func IVar HVar)
  /-- Computed freshness context `Γ`. -/
  ctx : FreshCtx Atom IVar HVar
  /-- Computed generalization substitution `σ`. -/
  subst : Subst Atom Func IVar HVar

namespace State

variable {Atom Func IVar HVar : Type*}

/-- The initial state `{X : l ≜ r} ; ∅ ; ∅ ; id`. -/
public def init (X : HVar) (l r : Hedge Atom Func IVar HVar) :
    State Atom Func IVar HVar where
  P := {⟨.hvar X, l, r⟩}
  S := ∅
  ctx := ∅
  subst := Subst.id

@[simp] public theorem init_P (X : HVar) (l r : Hedge Atom Func IVar HVar) :
    (State.init X l r).P = {⟨.hvar X, l, r⟩} := by rfl

@[simp] public theorem init_S (X : HVar) (l r : Hedge Atom Func IVar HVar) :
    (State.init X l r).S = ∅ := by rfl

@[simp] public theorem init_ctx (X : HVar) (l r : Hedge Atom Func IVar HVar) :
    (State.init X l r).ctx = ∅ := by rfl

@[simp] public theorem init_subst (X : HVar) (l r : Hedge Atom Func IVar HVar) :
    (State.init X l r).subst = Subst.id := by rfl

/-- The union `P ∪ S` of pending and solved AUPs of a state. -/
public noncomputable def allAUPs (st : State Atom Func IVar HVar) :
    Finset (AUP Atom Func IVar HVar) := by
  classical exact st.P ∪ st.S

public theorem mem_allAUPs_iff {st : State Atom Func IVar HVar} {e : AUP Atom Func IVar HVar} :
    e ∈ st.allAUPs ↔ e ∈ st.P ∨ e ∈ st.S := by
  classical simp [State.allAUPs]

/-- Finite set of all variables occurring in a state `st` or in the global freshness context `Δ`. -/
public noncomputable def usedVars [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) (st : State Atom Func IVar HVar) :
    Finset (Var IVar HVar) :=
  st.P.biUnion AUP.vars ∪ st.S.biUnion AUP.vars ∪
    FreshCtx.vars st.ctx ∪ st.subst.usedVars ∪ FreshCtx.vars Δ

public theorem mem_usedVars_iff [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {st : State Atom Func IVar HVar} {v : Var IVar HVar} :
    v ∈ st.usedVars Δ ↔
      (∃ e ∈ st.P, v ∈ e.vars) ∨ (∃ e ∈ st.S, v ∈ e.vars) ∨
        v ∈ FreshCtx.vars st.ctx ∨ v ∈ st.subst.usedVars ∨ v ∈ FreshCtx.vars Δ := by
  simp [State.usedVars]

public theorem mem_usedVars_of_mem_dom [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {st : State Atom Func IVar HVar} {v : Var IVar HVar}
    (hv : v ∈ st.subst.dom) : v ∈ st.usedVars Δ :=
  mem_usedVars_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl (st.subst.dom_subset_usedVars hv)))))

end State

/-! ### Helper substitutions, freshness updates, and canonical fresh variables -/

section Helpers

variable {Atom Func IVar HVar : Type*}

/-- Substitute an individual term `t` for an arbitrary variable `χ`. -/
public def Subst.singleVarTerm [DecidableEq IVar] [DecidableEq HVar]
    (χ : Var IVar HVar) (t : Term Atom Func IVar HVar) : Subst Atom Func IVar HVar :=
  match χ with
  | .ivar x => Subst.singleIVar x t
  | .hvar X => Subst.singleHVar X [.term t]

/-- Sort-compatibility predicate for merging `χ₂` into `χ₁`: individual variables can only be
merged into individual variables. -/
public def SortCompat (χ₁ χ₂ : Var IVar HVar) : Prop :=
  ∀ x, χ₂ = .ivar x → ∃ y, χ₁ = .ivar y

public theorem sortCompat_iff {χ₁ χ₂ : Var IVar HVar} :
    SortCompat χ₁ χ₂ ↔ ∀ x, χ₂ = .ivar x → ∃ y, χ₁ = .ivar y := Iff.rfl

/-- Substitution `{χ₂ ↦ π · χ₁}` used by rule `Mer` (well-sorted under `SortCompat χ₁ χ₂`). -/
public def Subst.merSubst [DecidableEq IVar] [DecidableEq HVar]
    (χ₁ χ₂ : Var IVar HVar) (π : AtomPerm Atom) : Subst Atom Func IVar HVar :=
  match χ₂, χ₁ with
  | .hvar X, _ => Subst.singleHVar X (Hedge.ofVar π χ₁)
  | .ivar x, .ivar y => Subst.singleIVar x (.ivar π y)
  | .ivar _, .hvar _ => Subst.id

public theorem Subst.singleVarTerm_applyVar_self [DecidableEq IVar] [DecidableEq HVar]
    (χ : Var IVar HVar) (t : Term Atom Func IVar HVar) :
    (Subst.singleVarTerm χ t).applyVar χ = [.term t] := by
  cases χ <;> simp [Subst.singleVarTerm]

public theorem Subst.singleVarTerm_applyVar_ne [DecidableEq IVar] [DecidableEq HVar]
    {χ v : Var IVar HVar} (h : v ≠ χ) (t : Term Atom Func IVar HVar) :
    (Subst.singleVarTerm χ t).applyVar v = Hedge.ofVar 1 v := by
  cases χ <;> cases v <;> simp [Subst.singleVarTerm] at h ⊢ <;> simp [h]

public theorem Subst.singleVarTerm_isBasedOn [DecidableEq Atom] [DecidableEq IVar]
    [DecidableEq HVar] {A : Finset Atom} (χ : Var IVar HVar)
    {t : Term Atom Func IVar HVar} (ht : atomsTerm t ⊆ A) :
    (Subst.singleVarTerm χ t).IsBasedOn A := by
  cases χ with
  | ivar x => exact Subst.isBasedOn_singleIVar ht
  | hvar X => exact Subst.isBasedOn_singleHVar (by simpa using ht)

public theorem Subst.singleVarTerm_dom_subset [DecidableEq IVar] [DecidableEq HVar]
    (χ : Var IVar HVar) (t : Term Atom Func IVar HVar) :
    (Subst.singleVarTerm χ t).dom ⊆ {χ} := by
  intro v hv
  cases χ with
  | ivar x =>
    cases v with
    | ivar y =>
      rw [Subst.mem_dom_ivar] at hv
      simp only [Subst.singleVarTerm, Subst.singleIVar_ivarMap, ne_eq] at hv
      by_contra hne
      simp only [Finset.mem_singleton, Var.ivar.injEq] at hne
      exact hv (by simp [hne])
    | hvar Y =>
      rw [Subst.mem_dom_hvar] at hv
      simp [Subst.singleVarTerm] at hv
  | hvar X =>
    cases v with
    | ivar y =>
      rw [Subst.mem_dom_ivar] at hv
      simp [Subst.singleVarTerm] at hv
    | hvar Y =>
      rw [Subst.mem_dom_hvar] at hv
      simp only [Subst.singleVarTerm, Subst.singleHVar_hvarMap, ne_eq] at hv
      by_contra hne
      simp only [Finset.mem_singleton, Var.hvar.injEq] at hne
      exact hv (by simp [hne])

public theorem Subst.merSubst_applyVar_self [DecidableEq IVar] [DecidableEq HVar]
    {χ₁ χ₂ : Var IVar HVar} (hs : SortCompat χ₁ χ₂) (π : AtomPerm Atom) :
    (Subst.merSubst (Func := Func) χ₁ χ₂ π).applyVar χ₂ = Hedge.ofVar π χ₁ := by
  cases χ₂ with
  | hvar X => simp [Subst.merSubst]
  | ivar x =>
    rcases hs x rfl with ⟨y, rfl⟩
    simp [Subst.merSubst]

public theorem Subst.merSubst_applyVar_ne [DecidableEq IVar] [DecidableEq HVar]
    {χ₁ χ₂ v : Var IVar HVar} (hne : v ≠ χ₂) (π : AtomPerm Atom) :
    (Subst.merSubst (Func := Func) χ₁ χ₂ π).applyVar v = Hedge.ofVar 1 v := by
  cases χ₂ with
  | hvar X =>
    cases v with
    | ivar z => simp [Subst.merSubst]
    | hvar Z =>
      have hZX : Z ≠ X := fun h ↦ hne (congrArg Var.hvar h)
      simp [Subst.merSubst, hZX]
  | ivar x =>
    cases χ₁ with
    | ivar y =>
      cases v with
      | hvar Z => simp [Subst.merSubst]
      | ivar z =>
        have hzx : z ≠ x := fun h ↦ hne (congrArg Var.ivar h)
        simp [Subst.merSubst, hzx]
    | hvar Y =>
      cases v <;> simp [Subst.merSubst]

public theorem Subst.merSubst_isBasedOn [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} (χ₁ χ₂ : Var IVar HVar) {π : AtomPerm Atom}
    (hπ : AtomPerm.IsBasedOn A π) :
    (Subst.merSubst (Func := Func) χ₁ χ₂ π).IsBasedOn A := by
  cases χ₂ with
  | hvar X =>
    apply Subst.isBasedOn_singleHVar
    cases χ₁ <;> simpa [AtomPerm.isBasedOn_iff] using hπ
  | ivar x =>
    cases χ₁ with
    | ivar y =>
      apply Subst.isBasedOn_singleIVar
      simpa [AtomPerm.isBasedOn_iff] using hπ
    | hvar Y => exact Subst.isBasedOn_id A

public theorem Subst.merSubst_dom_subset [DecidableEq IVar] [DecidableEq HVar]
    (χ₁ χ₂ : Var IVar HVar) (π : AtomPerm Atom) :
    (Subst.merSubst (Func := Func) χ₁ χ₂ π).dom ⊆ {χ₂} := by
  intro v hv
  cases χ₂ with
  | hvar X =>
    cases v with
    | ivar y =>
      simp only [Subst.merSubst] at hv
      rw [Subst.mem_dom_ivar] at hv; simp at hv
    | hvar Y =>
      simp only [Subst.merSubst] at hv
      rw [Subst.mem_dom_hvar] at hv
      simp only [Subst.singleHVar_hvarMap, ne_eq] at hv
      by_contra hne
      simp only [Finset.mem_singleton, Var.hvar.injEq] at hne
      exact hv (by simp [hne])
  | ivar x =>
    cases χ₁ with
    | ivar y =>
      cases v with
      | hvar Y =>
        simp only [Subst.merSubst] at hv
        rw [Subst.mem_dom_hvar] at hv; simp at hv
      | ivar z =>
        simp only [Subst.merSubst] at hv
        rw [Subst.mem_dom_ivar] at hv
        simp only [Subst.singleIVar_ivarMap, ne_eq] at hv
        by_contra hne
        simp only [Finset.mem_singleton, Var.ivar.injEq] at hne
        exact hv (by simp [hne])
    | hvar Y =>
      cases v with
      | ivar z =>
        simp only [Subst.merSubst] at hv
        rw [Subst.mem_dom_ivar] at hv; simp at hv
      | hvar Z =>
        simp only [Subst.merSubst] at hv
        rw [Subst.mem_dom_hvar] at hv; simp at hv

/-- Freshness constraints `{a # χ | a ∈ A, Δ ⊢ a # l ∧ Δ ⊢ a # r}` added by `Sol-T`/`Sol-H`. -/
public noncomputable def solFreshCtx [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (χ : Var IVar HVar) (l r : Hedge Atom Func IVar HVar) : FreshCtx Atom IVar HVar :=
  let _ := Classical.decPred fun a : Atom ↦ FreshHedge Δ a l ∧ FreshHedge Δ a r
  (A.filter fun a ↦ FreshHedge Δ a l ∧ FreshHedge Δ a r).image (fun a ↦ (a, χ))

public theorem mem_solFreshCtx [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {χ : Var IVar HVar}
    {l r : Hedge Atom Func IVar HVar} {p : Atom × Var IVar HVar} :
    p ∈ solFreshCtx A Δ χ l r ↔
      p.2 = χ ∧ p.1 ∈ A ∧ FreshHedge Δ p.1 l ∧ FreshHedge Δ p.1 r := by
  classical
  simp only [solFreshCtx, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨a, ⟨haA, hfl, hfr⟩, rfl⟩
    exact ⟨rfl, haA, hfl, hfr⟩
  · rintro ⟨hχ, haA, hfl, hfr⟩
    exact ⟨p.1, ⟨haA, hfl, hfr⟩, Prod.ext rfl hχ.symm⟩

public theorem solFreshCtx_isBasedOn [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (χ : Var IVar HVar) (l r : Hedge Atom Func IVar HVar) :
    FreshCtx.IsBasedOn A (solFreshCtx A Δ χ l r) := by
  rw [FreshCtx.isBasedOn_iff]
  intro p hp
  exact (mem_solFreshCtx.mp hp).2.1

/-- Canonical choice of a fresh individual variable outside a finite variable set. -/
public noncomputable def freshIVar [Infinite IVar] (used : Finset (Var IVar HVar)) : IVar :=
  let s : Finset IVar := used.preimage Var.ivar (fun _ _ _ _ h ↦ Var.ivar.inj h)
  Classical.choose (Infinite.exists_notMem_finset s)

public theorem freshIVar_notMem [Infinite IVar] (used : Finset (Var IVar HVar)) :
    Var.ivar (freshIVar used) ∉ used := by
  have h := Classical.choose_spec
    (Infinite.exists_notMem_finset
      (used.preimage Var.ivar (fun _ _ _ _ h ↦ Var.ivar.inj h)))
  exact fun hm ↦ h (Finset.mem_preimage.mpr hm)

/-- Canonical choice of a fresh hedge variable outside a finite variable set. -/
public noncomputable def freshHVar [Infinite HVar] (used : Finset (Var IVar HVar)) : HVar :=
  let s : Finset HVar := used.preimage Var.hvar (fun _ _ _ _ h ↦ Var.hvar.inj h)
  Classical.choose (Infinite.exists_notMem_finset s)

public theorem freshHVar_notMem [Infinite HVar] (used : Finset (Var IVar HVar)) :
    Var.hvar (freshHVar used) ∉ used := by
  have h := Classical.choose_spec
    (Infinite.exists_notMem_finset
      (used.preimage Var.hvar (fun _ _ _ _ h ↦ Var.hvar.inj h)))
  exact fun hm ↦ h (Finset.mem_preimage.mpr hm)

/-- Second distinct canonical fresh hedge variable outside a finite variable set. -/
public noncomputable def freshHVar₂ [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) : HVar :=
  freshHVar (insert (Var.hvar (freshHVar used)) used)

public theorem freshHVar₂_notMem [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) :
    Var.hvar (freshHVar₂ used) ∉ used := by
  have h := freshHVar_notMem (insert (Var.hvar (freshHVar used)) used)
  exact fun hm ↦ h (Finset.mem_insert_of_mem hm)

public theorem freshHVar₂_ne [DecidableEq IVar] [DecidableEq HVar] [Infinite HVar]
    (used : Finset (Var IVar HVar)) :
    freshHVar₂ used ≠ freshHVar used := by
  intro heq
  have h := freshHVar_notMem (insert (Var.hvar (freshHVar used)) used)
  apply h
  rw [show freshHVar (insert (Var.hvar (freshHVar used)) used) = freshHVar used from heq]
  exact Finset.mem_insert_self _ _

end Helpers

/-! ### `VNAU` transformation rules (Section 4) -/

section Rules

variable {Atom Func IVar HVar : Type*}

/-- The `Sol-T` side condition for two hedge elements `r₁, r₂` relative to `(A, Δ)`:
either both are suspensions, their heads differ, or both are abstractions with no atom
in `A` fresh for both under `Δ`. -/
public def SolTCond (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)) : Prop :=
  (r₁.isSuspension ∧ r₂.isSuspension) ∨
    headElem r₁ ≠ headElem r₂ ∨
    (∃ a t₁ b t₂, r₁ = .term (.abs a t₁) ∧ r₂ = .term (.abs b t₂) ∧
      ∀ c ∈ A, ¬(FreshTerm Δ c (.abs a t₁) ∧ FreshTerm Δ c (.abs b t₂)))

public theorem solTCond_iff {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)} :
    SolTCond A Δ r₁ r₂ ↔
      (r₁.isSuspension ∧ r₂.isSuspension) ∨
        headElem r₁ ≠ headElem r₂ ∨
        (∃ a t₁ b t₂, r₁ = .term (.abs a t₁) ∧ r₂ = .term (.abs b t₂) ∧
          ∀ c ∈ A, ¬(FreshTerm Δ c (.abs a t₁) ∧ FreshTerm Δ c (.abs b t₂))) := Iff.rfl

/-- The literal `Sol-T` side condition printed on line 486 of `main.tex` (omitting the
no-fresh-atom abstraction disjunct), recorded solely to formalize the counterexample in
`## Formalization Notes`. -/
public def LiteralSolTCond
    (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)) : Prop :=
  (r₁.isSuspension ∧ r₂.isSuspension) ∨ headElem r₁ ≠ headElem r₂

public theorem literalSolTCond_iff
    {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)} :
    LiteralSolTCond r₁ r₂ ↔
      (r₁.isSuspension ∧ r₂.isSuspension) ∨ headElem r₁ ≠ headElem r₂ := Iff.rfl

/-- One-step transformation relation `st ⟹ st'` of the `VNAU` algorithm (Section 4). -/
public inductive VNAUStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  /-- Rule `Tri-T`: Trivial Term Elimination. -/
  | triT {P₀ : Finset (AUP Atom Func IVar HVar)} {S : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {χ : Var IVar HVar} {a : Atom}
      (hmem : ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ ∉ P₀) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a))⟩
  /-- Rule `Tri-H`: Trivial Hedge Elimination. -/
  | triH {P₀ : Finset (AUP Atom Func IVar HVar)} {S : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {X : HVar}
      (hmem : ⟨.hvar X, [], []⟩ ∉ P₀) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleHVar X [])⟩
  /-- Rule `Dec-T`: Term Decomposition. -/
  | decT {P₀ : Finset (AUP Atom Func IVar HVar)} {S : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {χ : Var IVar HVar} {f : Func} {s q : Hedge Atom Func IVar HVar} {Y : HVar}
      (hmem : ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ ∉ P₀)
      (hfresh : Var.hvar Y ∉
        State.usedVars Δ ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)
      (hY : ⟨.hvar Y, s, q⟩ ∉ P₀) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.hvar Y, s, q⟩ hY, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.app f [.hvar 1 Y]))⟩
  /-- Rule `Dec-H`: Hedge Decomposition. -/
  | decH {P₀ : Finset (AUP Atom Func IVar HVar)} {S : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {X Y₁ Y₂ : HVar} {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ ∉ P₀)
      (hhead : s₁.length + q₁.length = 1 ∨ (s₁.length = 1 ∧ q₁.length = 1))
      (htail : 1 ≤ s₂.length + q₂.length)
      (hfresh₁ : Var.hvar Y₁ ∉
        State.usedVars Δ ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)
      (hfresh₂ : Var.hvar Y₂ ∉
        State.usedVars Δ ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)
      (hne : Y₁ ≠ Y₂)
      (hY₂ : ⟨.hvar Y₂, s₂, q₂⟩ ∉ P₀)
      (hY₁ : ⟨.hvar Y₁, s₁, q₁⟩ ∉ P₀.cons ⟨.hvar Y₂, s₂, q₂⟩ hY₂) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩
        ⟨(P₀.cons ⟨.hvar Y₂, s₂, q₂⟩ hY₂).cons ⟨.hvar Y₁, s₁, q₁⟩ hY₁, S, Γ,
          σ.comp (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂])⟩
  /-- Rule `Abs-T`: Term Abstraction. -/
  | absT {P₀ : Finset (AUP Atom Func IVar HVar)} {S : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {χ : Var IVar HVar} {a b c : Atom} {t₁ t₂ : Term Atom Func IVar HVar} {y : IVar}
      (hmem : ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ ∉ P₀)
      (hcA : c ∈ A)
      (hfc₁ : FreshTerm Δ c (.abs a t₁))
      (hfc₂ : FreshTerm Δ c (.abs b t₂))
      (hfresh : Var.ivar y ∉
        State.usedVars Δ ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)
      (hy : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
        [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a) t₁)],
          [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy, S, Γ,
          σ.comp (Subst.singleVarTerm χ (.abs c (.ivar 1 y)))⟩
  /-- Rule `Sol-T`: Term Solving. -/
  | solT {P₀ S S' : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {χ : Var IVar HVar} {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
      (hmem : ⟨χ, [r₁], [r₂]⟩ ∉ P₀)
      (hcond : SolTCond A Δ r₁ r₂)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨χ, [r₁], [r₂]⟩ ∨ e ∈ S) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨χ, [r₁], [r₂]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩
  /-- Rule `Sol-H`: Hedge Solving. -/
  | solH {P₀ S S' : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {X : HVar} {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hlen : s.length + q.length = 1)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨.hvar X, s, q⟩ ∨ e ∈ S) :
      VNAUStep A Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩
  /-- Rule `Mer`: Term or Hedge Merging. -/
  | mer {P S₀ : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {e₁ e₂ : AUP Atom Func IVar HVar} {π : AtomPerm Atom}
      (h₁ : e₁ ∉ S₀)
      (h₂ : e₂ ∉ S₀.cons e₁ h₁)
      (hsort : SortCompat e₁.var e₂.var)
      (hπA : AtomPerm.IsBasedOn A π)
      (heqL : AlphaEqHedge Δ (permActHedge π e₁.lhs) e₂.lhs)
      (heqR : AlphaEqHedge Δ (permActHedge π e₁.rhs) e₂.rhs) :
      VNAUStep A Δ
        ⟨P, (S₀.cons e₁ h₁).cons e₂ h₂, Γ, σ⟩
        ⟨P, S₀.cons e₁ h₁, instCtx Γ (Subst.merSubst (Func := Func) e₁.var e₂.var π),
          σ.comp (Subst.merSubst (Func := Func) e₁.var e₂.var π)⟩
  /-- Rule `Nar-T`: Term Narrowing. -/
  | narT {P S₀ : Finset (AUP Atom Func IVar HVar)}
      {Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
      {X : HVar} {t₁ t₂ : Term Atom Func IVar HVar} {x : IVar}
      (hmem : ⟨.hvar X, [.term t₁], [.term t₂]⟩ ∉ S₀)
      (hfresh : Var.ivar x ∉
        State.usedVars Δ ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)
      (hx : ⟨.ivar x, [.term t₁], [.term t₂]⟩ ∉ S₀) :
      VNAUStep A Δ
        ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩
        ⟨P, S₀.cons ⟨.ivar x, [.term t₁], [.term t₂]⟩ hx,
          instCtx Γ (Subst.singleHVar (Func := Func) X [.term (.ivar 1 x)]),
          σ.comp (Subst.singleHVar X [.term (.ivar 1 x)])⟩

/-- `VNAU` step using canonical fresh-variable allocation (`freshIVar`, `freshHVar`, `freshHVar₂`),
yielding a finitely branching transition system (Theorem 1). -/
public inductive VNAUDetStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :
    State Atom Func IVar HVar → State Atom Func IVar HVar → Prop
  | triT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a : Atom}
      (hmem : ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ ∉ P₀) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.atom a)], [.term (.atom a)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleVarTerm χ (.atom a))⟩
  | triH {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar}
      (hmem : ⟨.hvar X, [], []⟩ ∉ P₀) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨.hvar X, [], []⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S, Γ, σ.comp (Subst.singleHVar X [])⟩
  | decT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {f : Func}
      {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ ∉ P₀)
      (hY : ⟨.hvar (freshHVar (State.usedVars Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)), s, q⟩ ∉ P₀) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.hvar (freshHVar (State.usedVars Δ
          ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩)), s, q⟩ hY,
          S, Γ, σ.comp (Subst.singleVarTerm χ (.app f [.hvar 1 (freshHVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.app f s)], [.term (.app f q)]⟩ hmem, S, Γ, σ⟩))]))⟩
  | decH {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar} {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ ∉ P₀)
      (hhead : s₁.length + q₁.length = 1 ∨ (s₁.length = 1 ∧ q₁.length = 1))
      (htail : 1 ≤ s₂.length + q₂.length)
      (hY₂ : ⟨.hvar (freshHVar₂ (State.usedVars Δ
        ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)), s₂, q₂⟩ ∉ P₀)
      (hY₁ : ⟨.hvar (freshHVar (State.usedVars Δ
        ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)), s₁, q₁⟩ ∉
        P₀.cons ⟨.hvar (freshHVar₂ (State.usedVars Δ
          ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)), s₂, q₂⟩ hY₂) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩
        ⟨(P₀.cons ⟨.hvar (freshHVar₂ (State.usedVars Δ
            ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)), s₂, q₂⟩ hY₂).cons
            ⟨.hvar (freshHVar (State.usedVars Δ
              ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)), s₁, q₁⟩ hY₁,
          S, Γ, σ.comp (Subst.singleHVar X
            [.hvar 1 (freshHVar (State.usedVars Δ
                ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩)),
             .hvar 1 (freshHVar₂ (State.usedVars Δ
                ⟨P₀.cons ⟨.hvar X, s₁ ++ s₂, q₁ ++ q₂⟩ hmem, S, Γ, σ⟩))])⟩
  | absT {P₀ S : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar} {a b c : Atom}
      {t₁ t₂ : Term Atom Func IVar HVar}
      (hmem : ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ ∉ P₀)
      (hcA : c ∈ A)
      (hfc₁ : FreshTerm Δ c (.abs a t₁))
      (hfc₂ : FreshTerm Δ c (.abs b t₂))
      (hy : ⟨.ivar (freshIVar (State.usedVars Δ
        ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)),
        [.term (permActTerm (AtomPerm.swap c a) t₁)],
        [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ ∉ P₀) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩
        ⟨P₀.cons ⟨.ivar (freshIVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)),
            [.term (permActTerm (AtomPerm.swap c a) t₁)],
            [.term (permActTerm (AtomPerm.swap c b) t₂)]⟩ hy,
          S, Γ, σ.comp (Subst.singleVarTerm χ (.abs c (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P₀.cons ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ hmem, S, Γ, σ⟩)))))⟩
  | solT {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
      {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)}
      (hmem : ⟨χ, [r₁], [r₂]⟩ ∉ P₀)
      (hcond : SolTCond A Δ r₁ r₂)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨χ, [r₁], [r₂]⟩ ∨ e ∈ S) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨χ, [r₁], [r₂]⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ χ [r₁] [r₂] ∪ Γ, σ⟩
  | solH {P₀ S S' : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar} {s q : Hedge Atom Func IVar HVar}
      (hmem : ⟨.hvar X, s, q⟩ ∉ P₀)
      (hlen : s.length + q.length = 1)
      (hS' : ∀ e, e ∈ S' ↔ e = ⟨.hvar X, s, q⟩ ∨ e ∈ S) :
      VNAUDetStep A Δ
        ⟨P₀.cons ⟨.hvar X, s, q⟩ hmem, S, Γ, σ⟩
        ⟨P₀, S', solFreshCtx A Δ (.hvar X) s q ∪ Γ, σ⟩
  | mer {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {e₁ e₂ : AUP Atom Func IVar HVar} {π : AtomPerm Atom}
      (h₁ : e₁ ∉ S₀)
      (h₂ : e₂ ∉ S₀.cons e₁ h₁)
      (hsort : SortCompat e₁.var e₂.var)
      (hπA : AtomPerm.IsBasedOn A π)
      (heqL : AlphaEqHedge Δ (permActHedge π e₁.lhs) e₂.lhs)
      (heqR : AlphaEqHedge Δ (permActHedge π e₁.rhs) e₂.rhs) :
      VNAUDetStep A Δ
        ⟨P, (S₀.cons e₁ h₁).cons e₂ h₂, Γ, σ⟩
        ⟨P, S₀.cons e₁ h₁, instCtx Γ (Subst.merSubst (Func := Func) e₁.var e₂.var π),
          σ.comp (Subst.merSubst (Func := Func) e₁.var e₂.var π)⟩
  | narT {P S₀ : Finset (AUP Atom Func IVar HVar)} {Γ : FreshCtx Atom IVar HVar}
      {σ : Subst Atom Func IVar HVar} {X : HVar} {t₁ t₂ : Term Atom Func IVar HVar}
      (hmem : ⟨.hvar X, [.term t₁], [.term t₂]⟩ ∉ S₀)
      (hx : ⟨.ivar (freshIVar (State.usedVars Δ
        ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)),
        [.term t₁], [.term t₂]⟩ ∉ S₀) :
      VNAUDetStep A Δ
        ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩
        ⟨P, S₀.cons ⟨.ivar (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)),
            [.term t₁], [.term t₂]⟩ hx,
          instCtx Γ (Subst.singleHVar (Func := Func) X [.term (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)))]),
          σ.comp (Subst.singleHVar X [.term (.ivar 1 (freshIVar (State.usedVars Δ
            ⟨P, S₀.cons ⟨.hvar X, [.term t₁], [.term t₂]⟩ hmem, Γ, σ⟩)))])⟩

/-- Every canonical-allocator `VNAUDetStep` is a `VNAUStep`. -/
public theorem VNAUDetStep.toVNAUStep [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar} (h : VNAUDetStep A Δ st st') :
    VNAUStep A Δ st st' := by
  cases h with
  | triT hmem => exact VNAUStep.triT hmem
  | triH hmem => exact VNAUStep.triH hmem
  | decT hmem hY => exact VNAUStep.decT hmem (freshHVar_notMem _) hY
  | decH hmem hhead htail hY₂ hY₁ =>
    exact VNAUStep.decH hmem hhead htail (freshHVar_notMem _) (freshHVar₂_notMem _)
      (freshHVar₂_ne _).symm hY₂ hY₁
  | absT hmem hcA hfc₁ hfc₂ hy => exact VNAUStep.absT hmem hcA hfc₁ hfc₂ (freshIVar_notMem _) hy
  | solT hmem hcond hS' => exact VNAUStep.solT hmem hcond hS'
  | solH hmem hlen hS' => exact VNAUStep.solH hmem hlen hS'
  | mer h₁ h₂ hsort hπA heqL heqR => exact VNAUStep.mer h₁ h₂ hsort hπA heqL heqR
  | narT hmem hx => exact VNAUStep.narT hmem (freshIVar_notMem _) hx

/-- A state is final for `VNAU` iff no `VNAU` rule is applicable to it. -/
public def IsFinalState [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) (st : State Atom Func IVar HVar) : Prop :=
  ∀ st', ¬ VNAUStep A Δ st st'

public theorem isFinalState_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {st : State Atom Func IVar HVar} :
    IsFinalState A Δ st ↔ ∀ st', ¬ VNAUStep A Δ st st' := Iff.rfl

/-- Non-empty `VNAU` derivation `⟹⁺`. -/
public abbrev VNAUDerivPlus [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :=
  Relation.TransGen (VNAUStep (Func := Func) A Δ)

/-- Reflexive-transitive `VNAU` derivation `⟹*`. -/
public abbrev VNAUDerivStar [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :=
  Relation.ReflTransGen (VNAUStep (Func := Func) A Δ)

/-- Every final state of `VNAU` (assuming well-sorted `P` and infinite variable supply) has
`P = ∅`, matching Section 4. -/
public theorem finalState_P_eq_empty [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st : State Atom Func IVar HVar} (hfin : IsFinalState A Δ st)
    (hws : ∀ e ∈ st.P, e.IsWellSorted) : st.P = ∅ := by
  classical
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, heP⟩
  let P₀ := st.P.erase e
  have he_not : e ∉ P₀ := Finset.notMem_erase e st.P
  have hP_eq : st.P = P₀.cons e he_not := by
    ext x; simp [P₀]; aesop
  rcases e with ⟨χ, l, r⟩
  have hst : st = ⟨P₀.cons ⟨χ, l, r⟩ he_not, st.S, st.ctx, st.subst⟩ := by
    cases st; simp only [State.mk.injEq, and_true]; exact hP_eq
  -- Case split on lengths of `l` and `r`
  match hl : l, hr : r with
  | [], [] =>
    cases χ with
    | ivar x =>
      rcases (hws _ heP x rfl).1 with ⟨t₁, ht₁⟩
      cases ht₁
    | hvar X =>
      subst hl; subst hr
      rw [hst] at hfin
      exact hfin _ (VNAUStep.triH he_not)
  | [r₁], [] =>
    cases χ with
    | ivar x =>
      rcases (hws _ heP x rfl).2 with ⟨t₂, ht₂⟩
      cases ht₂
    | hvar X =>
      subst hl; subst hr
      rw [hst] at hfin
      exact hfin _ (VNAUStep.solH he_not rfl (fun x ↦ Finset.mem_insert))
  | [], [r₂] =>
    cases χ with
    | ivar x =>
      rcases (hws _ heP x rfl).1 with ⟨t₁, ht₁⟩
      cases ht₁
    | hvar X =>
      subst hl; subst hr
      rw [hst] at hfin
      exact hfin _ (VNAUStep.solH he_not rfl (fun x ↦ Finset.mem_insert))
  | [r₁], [r₂] =>
    subst hl; subst hr
    by_cases hcond : SolTCond A Δ r₁ r₂
    · rw [hst] at hfin
      exact hfin _ (VNAUStep.solT he_not hcond (fun x ↦ Finset.mem_insert))
    · simp only [SolTCond, not_or, not_and] at hcond
      rcases hcond with ⟨hnsusp, hheq, hnabs⟩
      have hheq' : headElem r₁ = headElem r₂ := by by_contra h; exact hheq h
      cases r₁ with
      | hvar π₁ X₁ =>
        cases r₂ with
        | hvar π₂ X₂ => exact hnsusp trivial trivial
        | term t₂ => cases t₂ <;> simp at hheq'
      | term t₁ =>
        cases r₂ with
        | hvar π₂ X₂ => cases t₁ <;> simp at hheq'
        | term t₂ =>
          cases t₁ with
          | atom a₁ =>
            cases t₂ with
            | atom a₂ =>
              simp only [headElem_term, headTerm_atom, HeadSym.atom.injEq] at hheq'
              subst hheq'
              rw [hst] at hfin
              exact hfin _ (VNAUStep.triT he_not)
            | _ => simp at hheq'
          | ivar π₁ x₁ =>
            cases t₂ with
            | ivar π₂ x₂ => exact hnsusp trivial trivial
            | _ => simp at hheq'
          | abs a₁ u₁ =>
            cases t₂ with
            | abs a₂ u₂ =>
              push Not at hnabs
              rcases hnabs a₁ u₁ a₂ u₂ rfl rfl with ⟨c, hcA, hfc₁, hfc₂⟩
              let st₁ : State Atom Func IVar HVar :=
                ⟨P₀.cons ⟨χ, [.term (.abs a₁ u₁)], [.term (.abs a₂ u₂)]⟩ he_not,
                  st.S, st.ctx, st.subst⟩
              let y := freshIVar (State.usedVars Δ st₁)
              have hy_not : Var.ivar y ∉ State.usedVars Δ st₁ := freshIVar_notMem _
              have hyP : ⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a₁) u₁)],
                  [.term (permActTerm (AtomPerm.swap c a₂) u₂)]⟩ ∉ P₀ := by
                intro hm
                apply hy_not
                simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
                left; left; left; left
                exact ⟨⟨.ivar y, [.term (permActTerm (AtomPerm.swap c a₁) u₁)],
                  [.term (permActTerm (AtomPerm.swap c a₂) u₂)]⟩, by simp [st₁, hm],
                  Finset.mem_insert_self _ _⟩
              rw [hst] at hfin
              exact hfin _ (VNAUStep.absT he_not hcA hfc₁ hfc₂ hy_not hyP)
            | _ => simp at hheq'
          | app f₁ s₁ =>
            cases t₂ with
            | app f₂ s₂ =>
              simp only [headElem_term, headTerm_app, HeadSym.func.injEq] at hheq'
              subst hheq'
              let st₁ : State Atom Func IVar HVar :=
                ⟨P₀.cons ⟨χ, [.term (.app f₁ s₁)], [.term (.app f₁ s₂)]⟩ he_not,
                  st.S, st.ctx, st.subst⟩
              let Y := freshHVar (State.usedVars Δ st₁)
              have hY_not : Var.hvar Y ∉ State.usedVars Δ st₁ := freshHVar_notMem _
              have hYP : ⟨.hvar Y, s₁, s₂⟩ ∉ P₀ := by
                intro hm
                apply hY_not
                simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
                left; left; left; left
                exact ⟨⟨.hvar Y, s₁, s₂⟩, by simp [st₁, hm], Finset.mem_insert_self _ _⟩
              rw [hst] at hfin
              exact hfin _ (VNAUStep.decT he_not hY_not hYP)
            | _ => simp at hheq'
  | r₁ :: r₁' :: rest₁, q =>
    cases χ with
    | ivar x =>
      rcases (hws _ heP x rfl).1 with ⟨t₁, ht₁⟩
      cases ht₁
    | hvar X =>
      subst hl; subst hr
      have he_not' : ⟨.hvar X, [r₁] ++ (r₁' :: rest₁), [] ++ r⟩ ∉ P₀ := by simpa using he_not
      let st₁ : State Atom Func IVar HVar :=
        ⟨P₀.cons ⟨.hvar X, [r₁] ++ (r₁' :: rest₁), [] ++ r⟩ he_not', st.S, st.ctx, st.subst⟩
      let Y₁ := freshHVar (State.usedVars Δ st₁)
      let Y₂ := freshHVar₂ (State.usedVars Δ st₁)
      have hY₁_not : Var.hvar Y₁ ∉ State.usedVars Δ st₁ := freshHVar_notMem _
      have hY₂_not : Var.hvar Y₂ ∉ State.usedVars Δ st₁ := freshHVar₂_notMem _
      have hneY : Y₁ ≠ Y₂ := (freshHVar₂_ne _).symm
      have hY₂P : ⟨.hvar Y₂, r₁' :: rest₁, r⟩ ∉ P₀ := by
        intro hm; apply hY₂_not
        simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
        left; left; left; left
        exact ⟨⟨.hvar Y₂, r₁' :: rest₁, r⟩, by simp [st₁, hm], Finset.mem_insert_self _ _⟩
      have hY₁P : ⟨.hvar Y₁, [r₁], []⟩ ∉ P₀.cons ⟨.hvar Y₂, r₁' :: rest₁, r⟩ hY₂P := by
        intro hm
        rcases Finset.mem_cons.mp hm with heq | hm
        · exact hneY (Var.hvar.inj (congrArg AUP.var heq))
        · apply hY₁_not
          simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
          left; left; left; left
          exact ⟨⟨.hvar Y₁, [r₁], []⟩, by simp [st₁, hm], Finset.mem_insert_self _ _⟩
      have hst' : st = st₁ := by
        rw [hst]; ext1
        · ext x; simp [st₁]
        · rfl
        · rfl
        · rfl
      rw [hst'] at hfin
      exact hfin _ (VNAUStep.decH (s₁ := [r₁]) (s₂ := r₁' :: rest₁) (q₁ := []) (q₂ := r)
        he_not' (Or.inl rfl) (by simp; omega) hY₁_not hY₂_not hneY hY₂P hY₁P)
  | s, q₁ :: q₁' :: rest₂ =>
    cases χ with
    | ivar x =>
      rcases (hws _ heP x rfl).2 with ⟨t₂, ht₂⟩
      cases ht₂
    | hvar X =>
      subst hl; subst hr
      have he_not' : ⟨.hvar X, [] ++ l, [q₁] ++ (q₁' :: rest₂)⟩ ∉ P₀ := by simpa using he_not
      let st₁ : State Atom Func IVar HVar :=
        ⟨P₀.cons ⟨.hvar X, [] ++ l, [q₁] ++ (q₁' :: rest₂)⟩ he_not', st.S, st.ctx, st.subst⟩
      let Y₁ := freshHVar (State.usedVars Δ st₁)
      let Y₂ := freshHVar₂ (State.usedVars Δ st₁)
      have hY₁_not : Var.hvar Y₁ ∉ State.usedVars Δ st₁ := freshHVar_notMem _
      have hY₂_not : Var.hvar Y₂ ∉ State.usedVars Δ st₁ := freshHVar₂_notMem _
      have hneY : Y₁ ≠ Y₂ := (freshHVar₂_ne _).symm
      have hY₂P : ⟨.hvar Y₂, l, q₁' :: rest₂⟩ ∉ P₀ := by
        intro hm; apply hY₂_not
        simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
        left; left; left; left
        exact ⟨⟨.hvar Y₂, l, q₁' :: rest₂⟩, by simp [st₁, hm], Finset.mem_insert_self _ _⟩
      have hY₁P : ⟨.hvar Y₁, [], [q₁]⟩ ∉ P₀.cons ⟨.hvar Y₂, l, q₁' :: rest₂⟩ hY₂P := by
        intro hm
        rcases Finset.mem_cons.mp hm with heq | hm
        · exact hneY (Var.hvar.inj (congrArg AUP.var heq))
        · apply hY₁_not
          simp only [State.usedVars, Finset.mem_union, Finset.mem_biUnion]
          left; left; left; left
          exact ⟨⟨.hvar Y₁, [], [q₁]⟩, by simp [st₁, hm], Finset.mem_insert_self _ _⟩
      have hst' : st = st₁ := by
        rw [hst]; ext1
        · ext x; simp [st₁]
        · rfl
        · rfl
        · rfl
      rw [hst'] at hfin
      exact hfin _ (VNAUStep.decH (s₁ := []) (s₂ := l) (q₁ := [q₁]) (q₂ := q₁' :: rest₂)
        he_not' (Or.inl rfl) (by simp; omega) hY₁_not hY₂_not hneY hY₂P hY₁P)

end Rules

/-! ### Complexity measure `μ` and Theorem 1 (Termination) -/

section Termination

variable {Atom Func IVar HVar : Type*}

/-- Lexicographically ordered 5-tuple `(ℕ, ℕ, ℕ, ℕ, ℕ)` for the termination measure `μ`. -/
public abbrev Measure := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- The 5-component complexity measure `μ : State → (ℕ, ℕ, ℕ, ℕ, ℕ)` from Section 4:
1. sum of function symbol and abstraction occurrences in `P`;
2. sum of squared problem lengths `|l, r|²` in `P`;
3. number of AUPs in `P`;
4. number of AUPs in `S`;
5. sum of hedge variable occurrences in `S`. -/
public def stateMeasure (st : State Atom Func IVar HVar) : Measure :=
  toLex (∑ e ∈ st.P, AUP.funcAbsCount e,
    toLex (∑ e ∈ st.P, AUP.sqLen e,
      toLex (st.P.card,
        toLex (st.S.card, ∑ e ∈ st.S, AUP.hvarCount e))))

public theorem stateMeasure_eq (st : State Atom Func IVar HVar) :
    stateMeasure st =
      toLex (∑ e ∈ st.P, AUP.funcAbsCount e,
        toLex (∑ e ∈ st.P, AUP.sqLen e,
          toLex (st.P.card,
            toLex (st.S.card, ∑ e ∈ st.S, AUP.hvarCount e)))) := by rfl

/-- Every `VNAU` rule application strictly decreases the complexity measure `μ`. -/
public theorem vnau_step_measure_lt [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar}
    {st st' : State Atom Func IVar HVar} (h : VNAUStep A Δ st st') :
    stateMeasure st' < stateMeasure st := by
  cases h with
  | triT hmem =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, AUP.sqLen, funcAbsCountHedge_cons, funcAbsCountElem_term,
      funcAbsCountTerm_atom, funcAbsCountHedge_nil, List.length_cons, List.length_nil]
    right; refine ⟨by omega, ?_⟩
    left; omega
  | triH hmem =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons, Finset.card_cons]
    simp only [AUP.funcAbsCount, AUP.sqLen, funcAbsCountHedge_nil, List.length_nil]
    right; refine ⟨by omega, ?_⟩
    right; refine ⟨by omega, ?_⟩
    left; omega
  | decT hmem _ hY =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, funcAbsCountHedge_cons, funcAbsCountElem_term,
      funcAbsCountTerm_app, funcAbsCountHedge_nil]
    left; omega
  | @decH P₀ S Γ σ X Y₁ Y₂ s₁ s₂ q₁ q₂ hmem hhead htail _ _ _ hY₂ hY₁ =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, AUP.sqLen, funcAbsCountHedge_append, List.length_append]
    right; refine ⟨by omega, ?_⟩
    left
    have h1 : s₁.length + s₂.length + (q₁.length + q₂.length) =
        (s₁.length + q₁.length) + (s₂.length + q₂.length) := by omega
    have hsq_aux : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ^ 2 + b ^ 2 < (a + b) ^ 2 := by
      intro a b ha hb
      have hmul : 1 ≤ a * b := Nat.mul_pos ha hb
      simp only [pow_two, Nat.add_mul, Nat.mul_add]
      omega
    have hsq : (s₁.length + q₁.length) ^ 2 + (s₂.length + q₂.length) ^ 2 <
        (s₁.length + s₂.length + (q₁.length + q₂.length)) ^ 2 := by
      rw [h1]
      exact hsq_aux (s₁.length + q₁.length) (s₂.length + q₂.length) (by omega) htail
    omega
  | absT hmem _ _ _ _ hy =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, funcAbsCountHedge_cons, funcAbsCountElem_term,
      funcAbsCountTerm_abs, funcAbsCountTerm_permAct, funcAbsCountHedge_nil]
    left; omega
  | @solT P₀ S S' Γ σ χ r₁ r₂ hmem _ _ =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, AUP.sqLen, List.length_cons, List.length_nil]
    by_cases h0 : funcAbsCountHedge [r₁] + funcAbsCountHedge [r₂] = 0
    · right; refine ⟨by omega, ?_⟩
      left; omega
    · left; omega
  | @solH P₀ S S' Γ σ X s q hmem hlen _ =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons]
    simp only [AUP.funcAbsCount, AUP.sqLen]
    by_cases h0 : funcAbsCountHedge s + funcAbsCountHedge q = 0
    · right; refine ⟨by omega, ?_⟩
      left
      rw [hlen]
      omega
    · left; omega
  | mer h₁ h₂ _ _ _ _ =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.card_cons]
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    left; omega
  | narT hmem _ hx =>
    simp only [stateMeasure, Prod.Lex.toLex_lt_toLex, Finset.sum_cons, Finset.card_cons]
    simp only [AUP.hvarCount]
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    right; refine ⟨trivial, ?_⟩
    omega

/-- Well-foundedness of `VNAU`: no infinite derivation exists from any state. -/
public theorem vnau_wellFounded [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) :
    WellFounded (fun st' st : State Atom Func IVar HVar ↦ VNAUStep A Δ st st') :=
  Subrelation.wf (fun h ↦ vnau_step_measure_lt h) (InvImage.wf stateMeasure wellFounded_lt)

/-- Finite branching of `VNAUDetStep`: from any state there are only finitely many
possible rule applications (Theorem 1). -/
public theorem vnau_det_finite_branching [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAUDetStep A Δ st st'}.Finite := by
  classical
  -- Each of the 9 rule schemas yields a finite image of finitely many choices.
  let S_triT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨χ, [.term (.atom a)], [.term (.atom _)]⟩ =>
        ⟨st.P.erase e.1, st.S, st.ctx, st.subst.comp (Subst.singleVarTerm χ (.atom a))⟩
      | _ => st) '' Set.univ
  let S_triH : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨.hvar X, [], []⟩ =>
        ⟨st.P.erase e.1, st.S, st.ctx, st.subst.comp (Subst.singleHVar X [])⟩
      | _ => st) '' Set.univ
  let S_decT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      match e.1 with
      | ⟨χ, [.term (.app f s)], [.term (.app _ q)]⟩ =>
        let Y := freshHVar (State.usedVars Δ st)
        ⟨insert ⟨.hvar Y, s, q⟩ (st.P.erase e.1), st.S, st.ctx,
          st.subst.comp (Subst.singleVarTerm χ (.app f [.hvar 1 Y]))⟩
      | _ => st) '' Set.univ
  let S_decH : Set (State Atom Func IVar HVar) :=
    (fun p : {e // e ∈ st.P} × Fin 3 ↦
      match p.1.1, p.2.1 with
      | ⟨.hvar X, r₁ :: s₂, q₁ :: q₂⟩, 0 =>
        let Y₁ := freshHVar (State.usedVars Δ st)
        let Y₂ := freshHVar₂ (State.usedVars Δ st)
        ⟨insert ⟨.hvar Y₁, [r₁], [q₁]⟩ (insert ⟨.hvar Y₂, s₂, q₂⟩ (st.P.erase p.1.1)),
          st.S, st.ctx, st.subst.comp (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂])⟩
      | ⟨.hvar X, r₁ :: s₂, q⟩, 1 =>
        let Y₁ := freshHVar (State.usedVars Δ st)
        let Y₂ := freshHVar₂ (State.usedVars Δ st)
        ⟨insert ⟨.hvar Y₁, [r₁], []⟩ (insert ⟨.hvar Y₂, s₂, q⟩ (st.P.erase p.1.1)),
          st.S, st.ctx, st.subst.comp (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂])⟩
      | ⟨.hvar X, s, q₁ :: q₂⟩, 2 =>
        let Y₁ := freshHVar (State.usedVars Δ st)
        let Y₂ := freshHVar₂ (State.usedVars Δ st)
        ⟨insert ⟨.hvar Y₁, [], [q₁]⟩ (insert ⟨.hvar Y₂, s, q₂⟩ (st.P.erase p.1.1)),
          st.S, st.ctx, st.subst.comp (Subst.singleHVar X [.hvar 1 Y₁, .hvar 1 Y₂])⟩
      | _, _ => st) '' Set.univ
  let S_absT : Set (State Atom Func IVar HVar) :=
    (fun p : {e // e ∈ st.P} × {c // c ∈ A} ↦
      match p.1.1 with
      | ⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩ =>
        let y := freshIVar (State.usedVars Δ st)
        ⟨insert ⟨.ivar y, [.term (permActTerm (AtomPerm.swap p.2.1 a) t₁)],
            [.term (permActTerm (AtomPerm.swap p.2.1 b) t₂)]⟩ (st.P.erase p.1.1),
          st.S, st.ctx, st.subst.comp (Subst.singleVarTerm χ (.abs p.2.1 (.ivar 1 y)))⟩
      | _ => st) '' Set.univ
  let S_sol : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.P} ↦
      ⟨st.P.erase e.1, insert e.1 st.S,
        solFreshCtx A Δ e.1.var e.1.lhs e.1.rhs ∪ st.ctx, st.subst⟩) '' Set.univ
  let S_mer : Set (State Atom Func IVar HVar) :=
    (fun p : ({e // e ∈ st.S} × {e // e ∈ st.S}) × {π : AtomPerm Atom // AtomPerm.IsBasedOn A π} ↦
      ⟨st.P, st.S.erase p.1.2.1,
        instCtx st.ctx (Subst.merSubst (Func := Func) p.1.1.1.var p.1.2.1.var p.2.1),
        st.subst.comp (Subst.merSubst (Func := Func) p.1.1.1.var p.1.2.1.var p.2.1)⟩) '' Set.univ
  let S_narT : Set (State Atom Func IVar HVar) :=
    (fun e : {e // e ∈ st.S} ↦
      match e.1 with
      | ⟨.hvar X, [.term t₁], [.term t₂]⟩ =>
        let x := freshIVar (State.usedVars Δ st)
        ⟨st.P, insert ⟨.ivar x, [.term t₁], [.term t₂]⟩ (st.S.erase e.1),
          instCtx st.ctx (Subst.singleHVar (Func := Func) X [.term (.ivar 1 x)]),
          st.subst.comp (Subst.singleHVar X [.term (.ivar 1 x)])⟩
      | _ => st) '' Set.univ
  have hfinPerm : Finite {π : AtomPerm Atom // AtomPerm.IsBasedOn A π} :=
    Set.finite_coe_iff.mpr (AtomPerm.finite_isBasedOn A)
  have hfinAll : (S_triT ∪ S_triH ∪ S_decT ∪ S_decH ∪ S_absT ∪ S_sol ∪ S_mer ∪ S_narT).Finite := by
    refine (((((((Set.toFinite _).union (Set.toFinite _)).union (Set.toFinite _)).union
      (Set.toFinite _)).union (Set.toFinite _)).union (Set.toFinite _)).union
      (Set.toFinite _)).union (Set.toFinite _)
  refine hfinAll.subset ?_
  intro st' hstep
  cases hstep with
  | @triT P₀ S Γ σ χ a hmem =>
    left; left; left; left; left; left; left
    refine ⟨⟨⟨χ, [.term (.atom a)], [.term (.atom a)]⟩, by simp⟩, trivial, ?_⟩
    simp [hmem]
  | @triH P₀ S Γ σ X hmem =>
    left; left; left; left; left; left; right
    refine ⟨⟨⟨.hvar X, [], []⟩, by simp⟩, trivial, ?_⟩
    simp [hmem]
  | @decT P₀ S Γ σ χ f s q hmem hY =>
    left; left; left; left; left; right
    refine ⟨⟨⟨χ, [.term (.app f s)], [.term (.app f q)]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]
  | @decH P₀ S Γ σ X s₁ s₂ q₁ q₂ hmem hhead _ hY₂ hY₁ =>
    left; left; left; left; right
    rcases hhead with h1 | ⟨hs1, hq1⟩
    · rcases s₁ with _ | ⟨r₁, s₁'⟩
      · rcases q₁ with _ | ⟨q₁', q₁''⟩
        · simp at h1
        · have hq0 : q₁'' = [] := by simpa using h1
          subst hq0
          refine ⟨⟨⟨⟨.hvar X, [] ++ s₂, [q₁'] ++ q₂⟩, by simp⟩, ⟨2, by decide⟩⟩, trivial, ?_⟩
          simp only [List.nil_append, List.singleton_append, Finset.erase_cons]
          ext1 <;> simp [Finset.cons_eq_insert]
      · have hs0 : s₁' = [] := List.eq_nil_of_length_eq_zero (by simp at h1; omega)
        have hq0 : q₁ = [] := List.eq_nil_of_length_eq_zero (by simp at h1; omega)
        subst hs0; subst hq0
        refine ⟨⟨⟨⟨.hvar X, [r₁] ++ s₂, [] ++ q₂⟩, by simp⟩, ⟨1, by decide⟩⟩, trivial, ?_⟩
        simp only [List.nil_append, List.singleton_append, Finset.erase_cons]
        ext1 <;> simp [Finset.cons_eq_insert]
    · rcases s₁ with _ | ⟨r₁, s₁'⟩
      · simp at hs1
      · rcases q₁ with _ | ⟨q₁', q₁''⟩
        · simp at hq1
        · have hs0 : s₁' = [] := by simpa using hs1
          have hq0 : q₁'' = [] := by simpa using hq1
          subst hs0; subst hq0
          refine ⟨⟨⟨⟨.hvar X, [r₁] ++ s₂, [q₁'] ++ q₂⟩, by simp⟩, ⟨0, by decide⟩⟩, trivial, ?_⟩
          simp only [List.singleton_append, Finset.erase_cons]
          ext1 <;> simp [Finset.cons_eq_insert]
  | @absT P₀ S Γ σ χ a b c t₁ t₂ hmem hcA _ _ hy =>
    left; left; left; right
    refine ⟨⟨⟨⟨χ, [.term (.abs a t₁)], [.term (.abs b t₂)]⟩, by simp⟩, ⟨c, hcA⟩⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]
  | @solT P₀ S S' Γ σ χ r₁ r₂ hmem _ hS' =>
    left; left; right
    refine ⟨⟨⟨χ, [r₁], [r₂]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1
    · rfl
    · ext e; rw [hS', Finset.mem_insert]
    · rfl
    · rfl
  | @solH P₀ S S' Γ σ X s q hmem _ hS' =>
    left; left; right
    refine ⟨⟨⟨.hvar X, s, q⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1
    · rfl
    · ext e; rw [hS', Finset.mem_insert]
    · rfl
    · rfl
  | @mer P S₀ Γ σ e₁ e₂ π h₁ h₂ _ hπA _ _ =>
    left; right
    refine ⟨⟨⟨⟨e₁, by simp⟩, ⟨e₂, by simp⟩⟩, ⟨π, hπA⟩⟩, trivial, ?_⟩
    have h₂' : e₂ ≠ e₁ ∧ e₂ ∉ S₀ := by simpa [Finset.mem_cons] using h₂
    simp [h₂'.1, h₂'.2]
  | @narT P S₀ Γ σ X t₁ t₂ hmem hx =>
    right
    refine ⟨⟨⟨.hvar X, [.term t₁], [.term t₂]⟩, by simp⟩, trivial, ?_⟩
    simp only [Finset.erase_cons]
    ext1 <;> simp [Finset.cons_eq_insert]

/-- **Theorem 1 (Termination)** (`thm:termination`): From any state, there are finitely many
possible rule applications (under canonical fresh-variable allocation), and every rule
application strictly decreases the well-founded complexity measure `μ`. -/
public theorem vnau_termination [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    [Infinite IVar] [Infinite HVar] (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar)
    (st : State Atom Func IVar HVar) :
    {st' : State Atom Func IVar HVar | VNAUDetStep A Δ st st'}.Finite ∧
      ∀ st', VNAUStep A Δ st st' → stateMeasure st' < stateMeasure st :=
  ⟨vnau_det_finite_branching A Δ st, fun _ h ↦ vnau_step_measure_lt h⟩

end Termination

end Papers.arxiv_2509_25023
