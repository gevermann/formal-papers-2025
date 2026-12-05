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

public import Papers.arxiv_2509_25023.Syntax

/-!
# Freshness Contexts and Freshness Derivability

This module formalizes freshness contexts, the freshness judgment `Δ ⊢ a # u`,
context satisfaction (`RespectsCtx`), and smallest context instances (`instCtx`, `Δσ`)
from Section 3 of Baumgartner and Kutsia (`arXiv:2509.25023`).

## Main definitions

- `FreshCtx`: finite set of freshness constraints `a # χ`.
- `FreshTerm`, `FreshElem`, `FreshHedge`: freshness derivability `Δ ⊢ a # u`.
- `minFreshTerm`, `minFreshElem`, `minFreshHedge`: minimal freshness context computation.
- `RespectsCtx`, `instCtx`: context satisfaction and smallest substitution instance `Δσ`.
- `closedTermOfList`: atom-closing term constructor used in completeness for unused variables.
-/

public section

namespace Papers.arxiv_2509_25023

/-! ### Freshness contexts -/

/-- A freshness context `Δ` is a finite set of freshness constraints `a # χ`. -/
public abbrev FreshCtx (Atom IVar HVar : Type*) := Finset (Atom × Var IVar HVar)

namespace FreshCtx

variable {Atom IVar HVar : Type*}

/-- Atoms occurring in a freshness context `Δ`. -/
public def atoms [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) : Finset Atom :=
  Δ.image Prod.fst

/-- Variables occurring in a freshness context `Δ`. -/
public def vars [DecidableEq IVar] [DecidableEq HVar] (Δ : FreshCtx Atom IVar HVar) :
    Finset (Var IVar HVar) :=
  Δ.image Prod.snd

public theorem mem_vars_iff [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {v : Var IVar HVar} :
    v ∈ vars Δ ↔ ∃ p ∈ Δ, p.2 = v := by
  simp [vars]

/-- A freshness context `Δ` is `A`-based iff every atom in `Δ` belongs to `A`. -/
public def IsBasedOn [DecidableEq Atom] (A : Finset Atom) (Δ : FreshCtx Atom IVar HVar) : Prop :=
  atoms Δ ⊆ A

public theorem isBasedOn_iff [DecidableEq Atom] {A : Finset Atom}
    {Δ : FreshCtx Atom IVar HVar} :
    IsBasedOn A Δ ↔ ∀ p ∈ Δ, p.1 ∈ A := by
  simp [IsBasedOn, atoms, Finset.subset_iff]

public theorem isBasedOn_empty [DecidableEq Atom] (A : Finset Atom) :
    IsBasedOn A (∅ : FreshCtx Atom IVar HVar) := by
  simp [isBasedOn_iff]

public theorem isBasedOn_union [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    (h₁ : IsBasedOn A Δ₁) (h₂ : IsBasedOn A Δ₂) : IsBasedOn A (Δ₁ ∪ Δ₂) := by
  rw [isBasedOn_iff] at h₁ h₂ ⊢
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact h₁ p hp
  · exact h₂ p hp

end FreshCtx

/-! ### Freshness derivability `Δ ⊢ a # u` -/

section Freshness

variable {Atom Func IVar HVar : Type*}

mutual
  /-- Freshness derivability `Δ ⊢ a # t` for an individual term. -/
  public def FreshTerm (Δ : FreshCtx Atom IVar HVar) (a : Atom) :
      Term Atom Func IVar HVar → Prop
    | .atom b => a ≠ b
    | .ivar π x => (AtomPerm.apply π⁻¹ a, .ivar x) ∈ Δ
    | .abs b t => a = b ∨ FreshTerm Δ a t
    | .app _ args => FreshHedge Δ a args

  /-- Freshness derivability `Δ ⊢ a # r` for a hedge element. -/
  public def FreshElem (Δ : FreshCtx Atom IVar HVar) (a : Atom) :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop
    | .hvar π X => (AtomPerm.apply π⁻¹ a, .hvar X) ∈ Δ
    | .term t => FreshTerm Δ a t

  /-- Freshness derivability `Δ ⊢ a # s̃` for a flat hedge. -/
  public def FreshHedge (Δ : FreshCtx Atom IVar HVar) (a : Atom) :
      Hedge Atom Func IVar HVar → Prop
    | [] => True
    | r :: s => FreshElem Δ a r ∧ FreshHedge Δ a s
end

@[simp] public theorem freshTerm_atom (Δ : FreshCtx Atom IVar HVar) (a b : Atom) :
    FreshTerm Δ a (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) b) ↔ a ≠ b := by
  rw [FreshTerm]

@[simp] public theorem freshTerm_ivar (Δ : FreshCtx Atom IVar HVar)
    (a : Atom) (π : AtomPerm Atom) (x : IVar) :
    FreshTerm Δ a (Term.ivar (Func := Func) (HVar := HVar) π x) ↔
      (AtomPerm.apply π⁻¹ a, .ivar x) ∈ Δ := by
  rw [FreshTerm]

@[simp] public theorem freshTerm_abs (Δ : FreshCtx Atom IVar HVar) (a b : Atom)
    (t : Term Atom Func IVar HVar) :
    FreshTerm Δ a (.abs b t) ↔ a = b ∨ FreshTerm Δ a t := by
  rw [FreshTerm]

@[simp] public theorem freshTerm_app (Δ : FreshCtx Atom IVar HVar) (a : Atom) (f : Func)
    (s : Hedge Atom Func IVar HVar) :
    FreshTerm Δ a (.app f s) ↔ FreshHedge Δ a s := by
  rw [FreshTerm]

@[simp] public theorem freshElem_hvar (Δ : FreshCtx Atom IVar HVar)
    (a : Atom) (π : AtomPerm Atom) (X : HVar) :
    FreshElem Δ a (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) ↔
      (AtomPerm.apply π⁻¹ a, .hvar X) ∈ Δ := by
  rw [FreshElem]

@[simp] public theorem freshElem_term (Δ : FreshCtx Atom IVar HVar) (a : Atom)
    (t : Term Atom Func IVar HVar) :
    FreshElem Δ a (.term t) ↔ FreshTerm Δ a t := by
  rw [FreshElem]

@[simp] public theorem freshHedge_nil (Δ : FreshCtx Atom IVar HVar) (a : Atom) :
    FreshHedge Δ a ([] : Hedge Atom Func IVar HVar) := by
  rw [FreshHedge]
  trivial

@[simp] public theorem freshHedge_cons (Δ : FreshCtx Atom IVar HVar) (a : Atom)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    FreshHedge Δ a (r :: s) ↔ FreshElem Δ a r ∧ FreshHedge Δ a s := by
  rw [FreshHedge]

public theorem freshHedge_iff_forall (Δ : FreshCtx Atom IVar HVar) (a : Atom)
    (s : Hedge Atom Func IVar HVar) :
    FreshHedge Δ a s ↔ ∀ r ∈ s, FreshElem Δ a r := by
  induction s with
  | nil => simp
  | cons r rest ih => simp [ih]

@[simp] public theorem freshHedge_append (Δ : FreshCtx Atom IVar HVar) (a : Atom)
    (s₁ s₂ : Hedge Atom Func IVar HVar) :
    FreshHedge Δ a (s₁ ++ s₂) ↔ FreshHedge Δ a s₁ ∧ FreshHedge Δ a s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, and_assoc]

/-- Rule `(#abs1)`: an atom is always fresh for its own abstraction `a.t`. -/
public theorem freshTerm_abs_self (Δ : FreshCtx Atom IVar HVar) (a : Atom)
    (t : Term Atom Func IVar HVar) : FreshTerm Δ a (.abs a t) := by
  rw [freshTerm_abs]; exact Or.inl rfl

/-- Rule `(#abs2)`: for `a ≠ b`, `Δ ⊢ a # b.t` iff `Δ ⊢ a # t`. -/
public theorem freshTerm_abs_of_ne {Δ : FreshCtx Atom IVar HVar} {a b : Atom}
    (hab : a ≠ b) (t : Term Atom Func IVar HVar) :
    FreshTerm Δ a (.abs b t) ↔ FreshTerm Δ a t := by
  simp [hab]

/-- Freshness is monotone in the freshness context `Δ`. -/
public theorem fresh_mono_all {Δ₁ Δ₂ : FreshCtx Atom IVar HVar} (hsub : Δ₁ ⊆ Δ₂) (a : Atom) :
    (∀ t : Term Atom Func IVar HVar, FreshTerm Δ₁ a t → FreshTerm Δ₂ a t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar), FreshElem Δ₁ a r → FreshElem Δ₂ a r) ∧
    (∀ s : Hedge Atom Func IVar HVar, FreshHedge Δ₁ a s → FreshHedge Δ₂ a s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b h; exact h
  · intro π x h; rw [freshTerm_ivar] at h ⊢; exact hsub h
  · intro b t ih h
    simp only [freshTerm_abs] at h ⊢
    exact h.imp id ih
  · intro f s ih h; rw [freshTerm_app] at h ⊢; exact ih h
  · intro π X h; rw [freshElem_hvar] at h ⊢; exact hsub h
  · intro t ih h; rw [freshElem_term] at h ⊢; exact ih h
  · intro _; simp
  · intro r s ihr ihs h; rw [freshHedge_cons] at h ⊢; exact ⟨ihr h.1, ihs h.2⟩

public theorem freshTerm_mono {Δ₁ Δ₂ : FreshCtx Atom IVar HVar} (hsub : Δ₁ ⊆ Δ₂)
    {a : Atom} {t : Term Atom Func IVar HVar} (h : FreshTerm Δ₁ a t) : FreshTerm Δ₂ a t :=
  (fresh_mono_all hsub a).1 t h

public theorem freshHedge_mono {Δ₁ Δ₂ : FreshCtx Atom IVar HVar} (hsub : Δ₁ ⊆ Δ₂)
    {a : Atom} {s : Hedge Atom Func IVar HVar} (h : FreshHedge Δ₁ a s) : FreshHedge Δ₂ a s :=
  (fresh_mono_all hsub a).2.2 s h

/-- Freshness is equivariant under left permutation actions for every fixed context `Δ`. -/
public theorem fresh_permAct_all (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom) (a : Atom) :
    (∀ t : Term Atom Func IVar HVar,
      FreshTerm Δ (AtomPerm.apply π a) (permActTerm π t) ↔ FreshTerm Δ a t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      FreshElem Δ (AtomPerm.apply π a) (permActElem π r) ↔ FreshElem Δ a r) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      FreshHedge Δ (AtomPerm.apply π a) (permActHedge π s) ↔ FreshHedge Δ a s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b
    simp only [permActTerm_atom, freshTerm_atom, ne_eq]
    exact not_congr ⟨fun h ↦ AtomPerm.apply_injective π h, congrArg (AtomPerm.apply π)⟩
  · intro π' x
    simp only [permActTerm_ivar, freshTerm_ivar, mul_inv_rev, AtomPerm.apply_mul,
      AtomPerm.apply_inv_apply]
  · intro b t ih
    simp only [permActTerm_abs, freshTerm_abs, ih]
    exact or_congr_left ⟨fun h ↦ AtomPerm.apply_injective π h, congrArg (AtomPerm.apply π)⟩
  · intro f s ih
    simp [ih]
  · intro π' X
    simp only [permActElem_hvar, freshElem_hvar, mul_inv_rev, AtomPerm.apply_mul,
      AtomPerm.apply_inv_apply]
  · intro t ih
    simp [ih]
  · simp
  · intro r s ihr ihs
    simp [ihr, ihs]

public theorem freshTerm_permAct (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom)
    (a : Atom) (t : Term Atom Func IVar HVar) :
    FreshTerm Δ (AtomPerm.apply π a) (permActTerm π t) ↔ FreshTerm Δ a t :=
  (fresh_permAct_all Δ π a).1 t

public theorem freshElem_permAct (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom)
    (a : Atom) (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    FreshElem Δ (AtomPerm.apply π a) (permActElem π r) ↔ FreshElem Δ a r :=
  (fresh_permAct_all Δ π a).2.1 r

public theorem freshHedge_permAct (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom)
    (a : Atom) (s : Hedge Atom Func IVar HVar) :
    FreshHedge Δ (AtomPerm.apply π a) (permActHedge π s) ↔ FreshHedge Δ a s :=
  (fresh_permAct_all Δ π a).2.2 s

public theorem freshTerm_permAct_iff (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom)
    (a : Atom) (t : Term Atom Func IVar HVar) :
    FreshTerm Δ a (permActTerm π t) ↔ FreshTerm Δ (AtomPerm.apply π⁻¹ a) t := by
  simpa using freshTerm_permAct Δ π (AtomPerm.apply π⁻¹ a) t

public theorem freshHedge_permAct_iff (Δ : FreshCtx Atom IVar HVar) (π : AtomPerm Atom)
    (a : Atom) (s : Hedge Atom Func IVar HVar) :
    FreshHedge Δ a (permActHedge π s) ↔ FreshHedge Δ (AtomPerm.apply π⁻¹ a) s := by
  simpa using freshHedge_permAct Δ π (AtomPerm.apply π⁻¹ a) s

/-! ### Minimal freshness contexts and substitution instances of contexts -/

mutual
  /-- Compute the smallest freshness context `Γ` (if any exists) such that `Γ ⊢ a # t`. -/
  public def minFreshTerm [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
      (a : Atom) : Term Atom Func IVar HVar → Option (FreshCtx Atom IVar HVar)
    | .atom b => if a = b then none else some ∅
    | .ivar π x => some {(AtomPerm.apply π⁻¹ a, .ivar x)}
    | .abs b t => if a = b then some ∅ else minFreshTerm a t
    | .app _ args => minFreshHedge a args

  /-- Compute the smallest freshness context `Γ` (if any exists) such that `Γ ⊢ a # r`. -/
  public def minFreshElem [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
      (a : Atom) : HedgeElem Atom HVar (Term Atom Func IVar HVar) →
      Option (FreshCtx Atom IVar HVar)
    | .hvar π X => some {(AtomPerm.apply π⁻¹ a, .hvar X)}
    | .term t => minFreshTerm a t

  /-- Compute the smallest freshness context `Γ` (if any exists) such that `Γ ⊢ a # s̃`. -/
  public def minFreshHedge [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
      (a : Atom) : Hedge Atom Func IVar HVar → Option (FreshCtx Atom IVar HVar)
    | [] => some ∅
    | r :: s =>
      match minFreshElem a r, minFreshHedge a s with
      | some Γ₁, some Γ₂ => some (Γ₁ ∪ Γ₂)
      | _, _ => none
end

public theorem fresh_iff_minFresh_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) (a : Atom) :
    (∀ t : Term Atom Func IVar HVar,
      FreshTerm Δ a t ↔ ∃ Γ₀, minFreshTerm a t = some Γ₀ ∧ Γ₀ ⊆ Δ) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      FreshElem Δ a r ↔ ∃ Γ₀, minFreshElem a r = some Γ₀ ∧ Γ₀ ⊆ Δ) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      FreshHedge Δ a s ↔ ∃ Γ₀, minFreshHedge a s = some Γ₀ ∧ Γ₀ ⊆ Δ) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b
    rw [minFreshTerm]
    by_cases h : a = b <;> simp [h]
  · intro π x
    rw [minFreshTerm]
    simp
  · intro b t ih
    rw [minFreshTerm]
    by_cases h : a = b <;> simp [h, ih]
  · intro f s ih
    rw [minFreshTerm]
    simp [ih]
  · intro π X
    rw [minFreshElem]
    simp
  · intro t ih
    rw [minFreshElem]
    simp [ih]
  · rw [minFreshHedge]
    simp
  · intro r s ihr ihs
    rw [minFreshHedge, freshHedge_cons, ihr, ihs]
    constructor
    · rintro ⟨⟨Γ₁, h₁, hsub₁⟩, ⟨Γ₂, h₂, hsub₂⟩⟩
      exact ⟨Γ₁ ∪ Γ₂, by simp [h₁, h₂], Finset.union_subset hsub₁ hsub₂⟩
    · rintro ⟨Γ₀, hEq, hsub⟩
      cases hr : minFreshElem a r with
      | none => simp [hr] at hEq
      | some Γ₁ =>
        cases hs : minFreshHedge a s with
        | none => simp [hr, hs] at hEq
        | some Γ₂ =>
          simp only [hr, hs, Option.some.injEq] at hEq
          subst hEq
          rw [Finset.union_subset_iff] at hsub
          exact ⟨⟨Γ₁, rfl, hsub.1⟩, ⟨Γ₂, rfl, hsub.2⟩⟩

public theorem freshHedge_iff_minFresh [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) (a : Atom) (s : Hedge Atom Func IVar HVar) :
    FreshHedge Δ a s ↔ ∃ Γ₀, minFreshHedge a s = some Γ₀ ∧ Γ₀ ⊆ Δ :=
  (fresh_iff_minFresh_all Δ a).2.2 s

public theorem minFresh_atoms_subset_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {a : Atom} (ha : a ∈ A) :
    (∀ (t : Term Atom Func IVar HVar) (Γ₀ : FreshCtx Atom IVar HVar),
      atomsTerm t ⊆ A → minFreshTerm a t = some Γ₀ → FreshCtx.IsBasedOn A Γ₀) ∧
    (∀ (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (Γ₀ : FreshCtx Atom IVar HVar),
      atomsElem r ⊆ A → minFreshElem a r = some Γ₀ → FreshCtx.IsBasedOn A Γ₀) ∧
    (∀ (s : Hedge Atom Func IVar HVar) (Γ₀ : FreshCtx Atom IVar HVar),
      atomsHedge s ⊆ A → minFreshHedge a s = some Γ₀ → FreshCtx.IsBasedOn A Γ₀) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b Γ₀ _ hEq
    rw [minFreshTerm] at hEq
    by_cases h : a = b
    · simp [h] at hEq
    · simp only [h, ↓reduceIte, Option.some.injEq] at hEq
      subst hEq; exact FreshCtx.isBasedOn_empty A
  · intro π x Γ₀ hπ hEq
    rw [atomsTerm_ivar] at hπ
    rw [minFreshTerm] at hEq
    simp only [Option.some.injEq] at hEq
    subst hEq
    rw [FreshCtx.isBasedOn_iff]
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact AtomPerm.apply_mem_of_isBasedOn
      (AtomPerm.isBasedOn_inv (AtomPerm.isBasedOn_iff.mpr hπ)) ha
  · intro b t ih Γ₀ ht hEq
    rw [minFreshTerm] at hEq
    by_cases h : a = b
    · simp only [h, ↓reduceIte, Option.some.injEq] at hEq
      subst hEq; exact FreshCtx.isBasedOn_empty A
    · simp only [h, ↓reduceIte] at hEq
      simp only [atomsTerm_abs, Finset.insert_subset_iff] at ht
      exact ih Γ₀ ht.2 hEq
  · intro f s ih Γ₀ hs hEq
    rw [atomsTerm_app] at hs
    rw [minFreshTerm] at hEq
    exact ih Γ₀ hs hEq
  · intro π X Γ₀ hπ hEq
    rw [atomsElem_hvar] at hπ
    rw [minFreshElem] at hEq
    simp only [Option.some.injEq] at hEq
    subst hEq
    rw [FreshCtx.isBasedOn_iff]
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact AtomPerm.apply_mem_of_isBasedOn
      (AtomPerm.isBasedOn_inv (AtomPerm.isBasedOn_iff.mpr hπ)) ha
  · intro t ih Γ₀ ht hEq
    rw [atomsElem_term] at ht
    rw [minFreshElem] at hEq
    exact ih Γ₀ ht hEq
  · intro Γ₀ _ hEq
    rw [minFreshHedge] at hEq
    simp only [Option.some.injEq] at hEq
    subst hEq; exact FreshCtx.isBasedOn_empty A
  · intro r s ihr ihs Γ₀ hrs hEq
    rw [minFreshHedge] at hEq
    cases hr : minFreshElem a r with
    | none => simp [hr] at hEq
    | some Γ₁ =>
      cases hs : minFreshHedge a s with
      | none => simp [hr, hs] at hEq
      | some Γ₂ =>
        simp only [hr, hs, Option.some.injEq] at hEq
        subst hEq
        simp only [atomsHedge_cons, Finset.union_subset_iff] at hrs
        exact FreshCtx.isBasedOn_union (ihr Γ₁ hrs.1 hr) (ihs Γ₂ hrs.2 hs)

public theorem minFresh_vars_subset_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (a : Atom) :
    (∀ (t : Term Atom Func IVar HVar) (Γ₀ : FreshCtx Atom IVar HVar),
      minFreshTerm a t = some Γ₀ → FreshCtx.vars Γ₀ ⊆ varsTerm t) ∧
    (∀ (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (Γ₀ : FreshCtx Atom IVar HVar),
      minFreshElem a r = some Γ₀ → FreshCtx.vars Γ₀ ⊆ varsElem r) ∧
    (∀ (s : Hedge Atom Func IVar HVar) (Γ₀ : FreshCtx Atom IVar HVar),
      minFreshHedge a s = some Γ₀ → FreshCtx.vars Γ₀ ⊆ varsHedge s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b Γ₀ hEq
    rw [minFreshTerm] at hEq
    by_cases h : a = b
    · simp [h] at hEq
    · simp only [h, ↓reduceIte, Option.some.injEq] at hEq; subst hEq; simp [FreshCtx.vars]
  · intro π x Γ₀ hEq
    rw [minFreshTerm] at hEq
    simp only [Option.some.injEq] at hEq; subst hEq; simp [FreshCtx.vars]
  · intro b t ih Γ₀ hEq
    rw [minFreshTerm] at hEq
    by_cases h : a = b
    · simp only [h, ↓reduceIte, Option.some.injEq] at hEq; subst hEq; simp [FreshCtx.vars]
    · simp only [h, ↓reduceIte] at hEq; rw [varsTerm_abs]; exact ih Γ₀ hEq
  · intro f s ih Γ₀ hEq
    rw [minFreshTerm] at hEq; rw [varsTerm_app]; exact ih Γ₀ hEq
  · intro π X Γ₀ hEq
    rw [minFreshElem] at hEq
    simp only [Option.some.injEq] at hEq; subst hEq; simp [FreshCtx.vars]
  · intro t ih Γ₀ hEq
    rw [minFreshElem] at hEq; rw [varsElem_term]; exact ih Γ₀ hEq
  · intro Γ₀ hEq
    rw [minFreshHedge] at hEq
    simp only [Option.some.injEq] at hEq; subst hEq; simp [FreshCtx.vars]
  · intro r s ihr ihs Γ₀ hEq
    rw [minFreshHedge] at hEq
    cases hr : minFreshElem a r with
    | none => simp [hr] at hEq
    | some Γ₁ =>
      cases hs : minFreshHedge a s with
      | none => simp [hr, hs] at hEq
      | some Γ₂ =>
        simp only [hr, hs, Option.some.injEq] at hEq
        subst hEq
        simp only [FreshCtx.vars, Finset.image_union, varsHedge_cons]
        exact Finset.union_subset_union (ihr Γ₁ hr) (ihs Γ₂ hs)

/-- A substitution `σ` respects a freshness context `Δ` iff there exists a freshness context `Γ`
under which `Γ ⊢ a # χσ` for every `a # χ ∈ Δ` (so the instance `Δσ` exists). -/
public def RespectsCtx (Δ : FreshCtx Atom IVar HVar) (σ : Subst Atom Func IVar HVar) : Prop :=
  ∃ Γ : FreshCtx Atom IVar HVar, ∀ p ∈ Δ, FreshHedge Γ p.1 (σ.applyVar p.2)

/-- The instance `Δσ` of a freshness context `Δ` under a substitution `σ`, defined as the union
of minimal contexts `minFreshHedge a (σ.applyVar χ)` for `a # χ ∈ Δ`. -/
public def instCtx [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) (σ : Subst Atom Func IVar HVar) :
    FreshCtx Atom IVar HVar :=
  Δ.biUnion fun p ↦ (minFreshHedge p.1 (σ.applyVar p.2)).getD ∅

public theorem mem_instCtx_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar} {q : Atom × Var IVar HVar} :
    q ∈ instCtx Δ σ ↔
      ∃ p ∈ Δ, ∃ Γ₀, minFreshHedge p.1 (σ.applyVar p.2) = some Γ₀ ∧ q ∈ Γ₀ := by
  simp only [instCtx, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hq⟩
    cases h : minFreshHedge p.1 (σ.applyVar p.2) with
    | none => simp [h] at hq
    | some Γ₀ => exact ⟨p, hp, Γ₀, h, by simpa [h] using hq⟩
  · rintro ⟨p, hp, Γ₀, h, hq⟩
    exact ⟨p, hp, by simpa [h] using hq⟩

/-- Characterization of context satisfaction and instance inclusion:
`σ` respects `Δ₁` with `Δ₁σ ⊆ Δ₂` iff `Δ₂ ⊢ a # χσ` for all `a # χ ∈ Δ₁`. -/
public theorem respectsCtx_and_instCtx_subset_iff
    [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ₁ Δ₂ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar} :
    (RespectsCtx Δ₁ σ ∧ instCtx Δ₁ σ ⊆ Δ₂) ↔
      ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2) := by
  constructor
  · rintro ⟨⟨Γ, hΓ⟩, hsub⟩ p hp
    rw [freshHedge_iff_minFresh]
    rcases (freshHedge_iff_minFresh Γ p.1 (σ.applyVar p.2)).mp (hΓ p hp) with ⟨Γ₀, hmin, _⟩
    refine ⟨Γ₀, hmin, ?_⟩
    intro q hq
    apply hsub
    exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa [hmin] using hq⟩
  · intro hall
    refine ⟨⟨Δ₂, hall⟩, ?_⟩
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
    rcases (freshHedge_iff_minFresh Δ₂ p.1 (σ.applyVar p.2)).mp (hall p hp) with ⟨Γ₀, hmin, hsub⟩
    rw [hmin, Option.getD_some] at hqp
    exact hsub hqp

/-- When `σ` respects `Δ`, `instCtx Δ σ` satisfies `Δσ ⊢ a # χσ` for every `a # χ ∈ Δ`. -/
public theorem freshHedge_instCtx [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar} (h : RespectsCtx Δ σ) :
    ∀ p ∈ Δ, FreshHedge (instCtx Δ σ) p.1 (σ.applyVar p.2) :=
  respectsCtx_and_instCtx_subset_iff.mp ⟨h, Finset.Subset.refl _⟩

/-- `instCtx Δ σ` is the smallest freshness context satisfying `Γ ⊢ a # χσ` for all `a # χ ∈ Δ`. -/
public theorem instCtx_subset_of_forall_fresh
    [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ Γ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
    (h : ∀ p ∈ Δ, FreshHedge Γ p.1 (σ.applyVar p.2)) : instCtx Δ σ ⊆ Γ :=
  (respectsCtx_and_instCtx_subset_iff.mpr h).2

public theorem instCtx_isBasedOn [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {Δ : FreshCtx Atom IVar HVar} {σ : Subst Atom Func IVar HVar}
    (hΔ : FreshCtx.IsBasedOn A Δ) (hσ : σ.IsBasedOn A) :
    FreshCtx.IsBasedOn A (instCtx Δ σ) := by
  rw [FreshCtx.isBasedOn_iff] at hΔ ⊢
  intro q hq
  rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
  cases hmin : minFreshHedge p.1 (σ.applyVar p.2) with
  | none => simp [hmin] at hqp
  | some Γ₀ =>
    rw [hmin, Option.getD_some] at hqp
    have hat : atomsHedge (σ.applyVar p.2) ⊆ A := σ.isBasedOn_applyVar hσ p.2
    have hΓ₀ := (minFresh_atoms_subset_all (hΔ p hp)).2.2 _ Γ₀ hat hmin
    exact (FreshCtx.isBasedOn_iff.mp hΓ₀) q hqp

public theorem instCtx_vars_subset [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) (σ : Subst Atom Func IVar HVar) :
    FreshCtx.vars (instCtx Δ σ) ⊆ Δ.biUnion fun p ↦ varsHedge (σ.applyVar p.2) := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
  rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
  cases hmin : minFreshHedge p.1 (σ.applyVar p.2) with
  | none => simp [hmin] at hqp
  | some Γ₀ =>
    rw [hmin, Option.getD_some] at hqp
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    exact (minFresh_vars_subset_all p.1).2.2 _ Γ₀ hmin (Finset.mem_image.mpr ⟨q, hqp, rfl⟩)

/-- Freshness is preserved by substitutions respecting the context. -/
public theorem fresh_apply_all {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2)) (a : Atom) :
    (∀ t : Term Atom Func IVar HVar, FreshTerm Δ₁ a t → FreshTerm Δ₂ a (σ.applyTerm t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      FreshElem Δ₁ a r → FreshHedge Δ₂ a (σ.applyElem r)) ∧
    (∀ s : Hedge Atom Func IVar HVar, FreshHedge Δ₁ a s → FreshHedge Δ₂ a (σ.applyHedge s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b h; rw [Subst.applyTerm_atom]; exact h
  · intro π x h
    rw [freshTerm_ivar] at h
    have hf := hσ _ h
    simp only [Subst.applyVar_ivar, freshHedge_cons, freshElem_term, freshHedge_nil, and_true] at hf
    rw [Subst.applyTerm_ivar, freshTerm_permAct_iff]
    exact hf
  · intro b t ih h
    simp only [Subst.applyTerm_abs, freshTerm_abs] at h ⊢
    exact h.imp id ih
  · intro f s ih h; rw [Subst.applyTerm_app, freshTerm_app]; exact ih h
  · intro π X h
    rw [freshElem_hvar] at h
    have hf := hσ _ h
    rw [Subst.applyElem_hvar, freshHedge_permAct_iff]
    simpa using hf
  · intro t ih h; simp [ih h]
  · intro _; simp
  · intro r s ihr ihs h; rw [freshHedge_cons] at h; simp [ihr h.1, ihs h.2]

public theorem freshTerm_apply {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2))
    {a : Atom} {t : Term Atom Func IVar HVar} (h : FreshTerm Δ₁ a t) :
    FreshTerm Δ₂ a (σ.applyTerm t) :=
  (fresh_apply_all hσ a).1 t h

public theorem freshHedge_apply {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2))
    {a : Atom} {s : Hedge Atom Func IVar HVar} (h : FreshHedge Δ₁ a s) :
    FreshHedge Δ₂ a (σ.applyHedge s) :=
  (fresh_apply_all hσ a).2.2 s h

/-- Helper term closing over all atoms in a finite list `L` around a seed atom `a₀`. -/
public def closedTermOfList (L : List Atom) (a₀ : Atom) : Term Atom Func IVar HVar :=
  L.foldr Term.abs (Term.atom a₀)

public theorem freshTerm_closedTermOfList (Δ : FreshCtx Atom IVar HVar)
    (L : List Atom) (a₀ c : Atom) (hc : c ∈ L) :
    FreshTerm Δ c (closedTermOfList (Func := Func) (IVar := IVar) (HVar := HVar) L a₀) := by
  induction L with
  | nil => simp at hc
  | cons b rest ih =>
    simp only [closedTermOfList, List.foldr_cons, freshTerm_abs]
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (ih hmem)

public theorem atomsTerm_closedTermOfList [DecidableEq Atom] {A : Finset Atom}
    {L : List Atom} {a₀ : Atom} (hL : ∀ a ∈ L, a ∈ A) (ha₀ : a₀ ∈ A) :
    atomsTerm (closedTermOfList (Func := Func) (IVar := IVar) (HVar := HVar) L a₀) ⊆ A := by
  induction L with
  | nil => simpa [closedTermOfList] using ha₀
  | cons b rest ih =>
    simp only [closedTermOfList, List.foldr_cons, atomsTerm_abs, Finset.insert_subset_iff]
    exact ⟨hL b (by simp), ih (fun a ha ↦ hL a (by simp [ha]))⟩

end Freshness

end Papers.arxiv_2509_25023
