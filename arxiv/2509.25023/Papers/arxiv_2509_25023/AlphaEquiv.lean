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

public import Papers.arxiv_2509_25023.Freshness

/-!
# Nominal Alpha-Equivalence and the Generalization Preorder

This module formalizes nominal alpha-equivalence `Δ ⊢ l ≈ r`, terms-in-context `⟨Δ, u⟩`,
the more-general relation `⪯` (Definition 1, `def:more-general-relation`), and generalizations /
least general generalizations (Definition 2) from Section 3 of Baumgartner and Kutsia
(`arXiv:2509.25023`).

## Main definitions

- `AlphaEqTerm`, `AlphaEqElem`, `AlphaEqHedge`: nominal alpha-equivalence `Δ ⊢ l ≈ r`.
- `TermInCtx`: pairs `⟨Δ, u⟩` of a freshness context and a hedge (or singleton term).
- `MoreGeneral`, `EquiGeneral`, `StrictlyMoreGeneral` (Definition 1).
- `IsGeneralization`, `IsABasedGeneralization`, `IsLGG`, `IsABasedLGG` (Definition 2).
-/

public section

namespace Papers.arxiv_2509_25023

/-! ### Nominal alpha-equivalence `Δ ⊢ l ≈ r` -/

section AlphaEq

variable {Atom Func IVar HVar : Type*}

mutual
  /-- Nominal alpha-equivalence `Δ ⊢ t₁ ≈ t₂` for individual terms. -/
  public def AlphaEqTerm [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
      Term Atom Func IVar HVar → Term Atom Func IVar HVar → Prop
    | .atom a, .atom b => a = b
    | .ivar π₁ x₁, .ivar π₂ x₂ =>
      x₁ = x₂ ∧ ∀ a ∈ AtomPerm.ds π₁ π₂, (a, .ivar x₁) ∈ Δ
    | .abs a t₁, .abs b t₂ =>
      AlphaEqTerm Δ t₁ (permActTerm (AtomPerm.swap a b) t₂) ∧ FreshTerm Δ a (.abs b t₂)
    | .app f₁ s₁, .app f₂ s₂ => f₁ = f₂ ∧ AlphaEqHedge Δ s₁ s₂
    | _, _ => False

  /-- Nominal alpha-equivalence `Δ ⊢ r₁ ≈ r₂` for hedge elements. -/
  public def AlphaEqElem [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) →
      HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop
    | .hvar π₁ X₁, .hvar π₂ X₂ =>
      X₁ = X₂ ∧ ∀ a ∈ AtomPerm.ds π₁ π₂, (a, .hvar X₁) ∈ Δ
    | .term t₁, .term t₂ => AlphaEqTerm Δ t₁ t₂
    | _, _ => False

  /-- Nominal alpha-equivalence `Δ ⊢ s̃₁ ≈ s̃₂` for flat hedges. -/
  public def AlphaEqHedge [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
      Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar → Prop
    | [], [] => True
    | r₁ :: s₁, r₂ :: s₂ => AlphaEqElem Δ r₁ r₂ ∧ AlphaEqHedge Δ s₁ s₂
    | _, _ => False
end

@[simp] public theorem alphaEqTerm_atom_atom [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (a b : Atom) :
    AlphaEqTerm Δ (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) (.atom b) ↔
      a = b := by
  rw [AlphaEqTerm]

@[simp] public theorem alphaEqTerm_ivar_ivar [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π₁ π₂ : AtomPerm Atom) (x₁ x₂ : IVar) :
    AlphaEqTerm Δ (Term.ivar (Func := Func) (HVar := HVar) π₁ x₁) (.ivar π₂ x₂) ↔
      x₁ = x₂ ∧ ∀ a ∈ AtomPerm.ds π₁ π₂, (a, .ivar x₁) ∈ Δ := by
  rw [AlphaEqTerm]

@[simp] public theorem alphaEqTerm_abs_abs [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (a b : Atom) (t₁ t₂ : Term Atom Func IVar HVar) :
    AlphaEqTerm Δ (.abs a t₁) (.abs b t₂) ↔
      AlphaEqTerm Δ t₁ (permActTerm (AtomPerm.swap a b) t₂) ∧ FreshTerm Δ a (.abs b t₂) := by
  rw [AlphaEqTerm]

@[simp] public theorem alphaEqTerm_app_app [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (f₁ f₂ : Func) (s₁ s₂ : Hedge Atom Func IVar HVar) :
    AlphaEqTerm Δ (.app f₁ s₁) (.app f₂ s₂) ↔ f₁ = f₂ ∧ AlphaEqHedge Δ s₁ s₂ := by
  rw [AlphaEqTerm]

@[simp] public theorem alphaEqElem_hvar_hvar [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π₁ π₂ : AtomPerm Atom) (X₁ X₂ : HVar) :
    AlphaEqElem Δ (HedgeElem.hvar (α := Term Atom Func IVar HVar) π₁ X₁) (.hvar π₂ X₂) ↔
      X₁ = X₂ ∧ ∀ a ∈ AtomPerm.ds π₁ π₂, (a, .hvar X₁) ∈ Δ := by
  rw [AlphaEqElem]

@[simp] public theorem alphaEqElem_term_term [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (t₁ t₂ : Term Atom Func IVar HVar) :
    AlphaEqElem Δ (.term t₁) (.term t₂) ↔ AlphaEqTerm Δ t₁ t₂ := by
  rw [AlphaEqElem]

@[simp] public theorem alphaEqHedge_nil_nil [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    AlphaEqHedge Δ ([] : Hedge Atom Func IVar HVar) [] := by
  rw [AlphaEqHedge]
  trivial

@[simp] public theorem alphaEqHedge_cons_cons [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar))
    (s₁ s₂ : Hedge Atom Func IVar HVar) :
    AlphaEqHedge Δ (r₁ :: s₁) (r₂ :: s₂) ↔
      AlphaEqElem Δ r₁ r₂ ∧ AlphaEqHedge Δ s₁ s₂ := by
  rw [AlphaEqHedge]

@[simp] public theorem alphaEqElem_hvar_term [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π : AtomPerm Atom) (X : HVar) (t : Term Atom Func IVar HVar) :
    AlphaEqElem Δ (.hvar π X) (.term t) ↔ False := by
  simp [AlphaEqElem]

@[simp] public theorem alphaEqElem_term_hvar [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (t : Term Atom Func IVar HVar) (π : AtomPerm Atom) (X : HVar) :
    AlphaEqElem Δ (.term t) (.hvar π X) ↔ False := by
  simp [AlphaEqElem]

@[simp] public theorem alphaEqHedge_nil_cons [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    AlphaEqHedge Δ [] (r :: s) ↔ False := by
  simp [AlphaEqHedge]

@[simp] public theorem alphaEqHedge_cons_nil [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    AlphaEqHedge Δ (r :: s) [] ↔ False := by
  simp [AlphaEqHedge]

public theorem alphaEqTerm_eq_atom [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} {a : Atom}
    {t : Term Atom Func IVar HVar} (h : AlphaEqTerm Δ (.atom a) t) : t = .atom a := by
  cases t with
  | atom b => exact congrArg Term.atom ((alphaEqTerm_atom_atom Δ a b).mp h).symm
  | _ => simp [AlphaEqTerm] at h

public theorem alphaEqTerm_eq_ivar [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {π : AtomPerm Atom} {x : IVar} {t : Term Atom Func IVar HVar}
    (h : AlphaEqTerm Δ (.ivar π x) t) :
    ∃ π', t = .ivar π' x ∧ ∀ a ∈ AtomPerm.ds π π', (a, .ivar x) ∈ Δ := by
  cases t with
  | ivar π' x' =>
    rcases (alphaEqTerm_ivar_ivar Δ π π' x x').mp h with ⟨rfl, hds⟩
    exact ⟨π', rfl, hds⟩
  | _ => simp [AlphaEqTerm] at h

public theorem alphaEqTerm_eq_abs [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} {a : Atom}
    {u t : Term Atom Func IVar HVar} (h : AlphaEqTerm Δ (.abs a u) t) :
    ∃ b v, t = .abs b v ∧
      AlphaEqTerm Δ u (permActTerm (AtomPerm.swap a b) v) ∧ FreshTerm Δ a (.abs b v) := by
  cases t with
  | abs b v =>
    rcases (alphaEqTerm_abs_abs Δ a b u v).mp h with ⟨h1, h2⟩
    exact ⟨b, v, rfl, h1, h2⟩
  | _ => simp [AlphaEqTerm] at h

public theorem alphaEqTerm_eq_app [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} {f : Func}
    {s : Hedge Atom Func IVar HVar} {t : Term Atom Func IVar HVar}
    (h : AlphaEqTerm Δ (.app f s) t) :
    ∃ q, t = .app f q ∧ AlphaEqHedge Δ s q := by
  cases t with
  | app g q =>
    rcases (alphaEqTerm_app_app Δ f g s q).mp h with ⟨rfl, hq⟩
    exact ⟨q, rfl, hq⟩
  | _ => simp [AlphaEqTerm] at h

public theorem alphaEqElem_isSuspension [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)} (h : AlphaEqElem Δ r₁ r₂) :
    r₁.isSuspension ↔ r₂.isSuspension := by
  cases r₁ with
  | hvar _ _ =>
    cases r₂ with
    | hvar _ _ => simp
    | term _ => simp at h
  | term t₁ =>
    cases r₂ with
    | hvar _ _ => simp at h
    | term t₂ =>
      rw [alphaEqElem_term_term] at h
      cases t₁ <;> cases t₂ <;> simp [AlphaEqTerm] at h ⊢

/-- Rule `(≈abs1)`: equal outer atoms reduce directly to body equivalence. -/
public theorem alphaEqTerm_abs_same [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (a : Atom) (t₁ t₂ : Term Atom Func IVar HVar) :
    AlphaEqTerm Δ (.abs a t₁) (.abs a t₂) ↔ AlphaEqTerm Δ t₁ t₂ := by
  simp

public theorem alphaEqHedge_length [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ s₁ s₂) :
    s₁.length = s₂.length := by
  induction s₁ generalizing s₂ with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons _ _ => simp [AlphaEqHedge] at h
  | cons r₁ rest₁ ih =>
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h
    | cons r₂ rest₂ =>
      rw [alphaEqHedge_cons_cons] at h
      simp [ih h.2]

public theorem alphaEqHedge_append [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar}
    (h₁ : AlphaEqHedge Δ s₁ q₁) (h₂ : AlphaEqHedge Δ s₂ q₂) :
    AlphaEqHedge Δ (s₁ ++ s₂) (q₁ ++ q₂) := by
  induction s₁ generalizing q₁ with
  | nil =>
    cases q₁ with
    | nil => simpa using h₂
    | cons _ _ => simp [AlphaEqHedge] at h₁
  | cons r₁ rest₁ ih =>
    cases q₁ with
    | nil => simp [AlphaEqHedge] at h₁
    | cons r₂ rest₂ =>
      rw [alphaEqHedge_cons_cons] at h₁
      simp [h₁.1, ih h₁.2]

public theorem alphaEqHedge_append_iff [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar} (hlen : s₁.length = q₁.length) :
    AlphaEqHedge Δ (s₁ ++ s₂) (q₁ ++ q₂) ↔
      AlphaEqHedge Δ s₁ q₁ ∧ AlphaEqHedge Δ s₂ q₂ := by
  induction s₁ generalizing q₁ with
  | nil =>
    cases q₁ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r₁ rest₁ ih =>
    cases q₁ with
    | nil => simp at hlen
    | cons r₂ rest₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [ih hlen, and_assoc]

/-- Alpha-equivalence preserves head symbols. -/
public theorem alphaEqElem_headElem [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)} (h : AlphaEqElem Δ r₁ r₂) :
    headElem r₁ = headElem r₂ := by
  cases r₁ with
  | hvar π₁ X₁ =>
    cases r₂ with
    | hvar π₂ X₂ =>
      rw [alphaEqElem_hvar_hvar] at h
      simp [h.1]
    | term _ => simp [AlphaEqElem] at h
  | term t₁ =>
    cases r₂ with
    | hvar _ _ => simp [AlphaEqElem] at h
    | term t₂ =>
      rw [alphaEqElem_term_term] at h
      cases t₁ <;> cases t₂ <;>
        simp only [AlphaEqTerm, headElem_term, headTerm_atom, headTerm_ivar, headTerm_abs,
          headTerm_app] at h ⊢
      · exact congrArg HeadSym.atom h
      · exact congrArg HeadSym.ivar h.1
      · exact congrArg HeadSym.func h.1

/-- Monotonicity of alpha-equivalence in the freshness context `Δ`. -/
public theorem alphaEq_mono_all [DecidableEq Atom] {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    (hsub : Δ₁ ⊆ Δ₂) :
    (∀ t₁ t₂ : Term Atom Func IVar HVar, AlphaEqTerm Δ₁ t₁ t₂ → AlphaEqTerm Δ₂ t₁ t₂) ∧
    (∀ r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      AlphaEqElem Δ₁ r₁ r₂ → AlphaEqElem Δ₂ r₁ r₂) ∧
    (∀ s₁ s₂ : Hedge Atom Func IVar HVar, AlphaEqHedge Δ₁ s₁ s₂ → AlphaEqHedge Δ₂ s₁ s₂) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂ h
    cases t₂ with
    | atom b => exact h
    | _ => simp [AlphaEqTerm] at h
  · intro π x t₂ h
    cases t₂ with
    | ivar π₂ x₂ =>
      rw [alphaEqTerm_ivar_ivar] at h ⊢
      exact ⟨h.1, fun a ha ↦ hsub (h.2 a ha)⟩
    | _ => simp [AlphaEqTerm] at h
  · intro a t ih t₂ h
    cases t₂ with
    | abs b t₂' =>
      rw [alphaEqTerm_abs_abs] at h ⊢
      exact ⟨ih _ h.1, freshTerm_mono hsub h.2⟩
    | _ => simp [AlphaEqTerm] at h
  · intro f s ih t₂ h
    cases t₂ with
    | app f₂ s₂ =>
      rw [alphaEqTerm_app_app] at h ⊢
      exact ⟨h.1, ih _ h.2⟩
    | _ => simp [AlphaEqTerm] at h
  · intro π X r₂ h
    cases r₂ with
    | hvar π₂ X₂ =>
      rw [alphaEqElem_hvar_hvar] at h ⊢
      exact ⟨h.1, fun a ha ↦ hsub (h.2 a ha)⟩
    | _ => simp [AlphaEqElem] at h
  · intro t ih r₂ h
    cases r₂ with
    | term t₂ => rw [alphaEqElem_term_term] at h ⊢; exact ih t₂ h
    | _ => simp [AlphaEqElem] at h
  · intro s₂ h
    cases s₂ with
    | nil => simp
    | cons _ _ => simp [AlphaEqHedge] at h
  · intro r s ihr ihs s₂ h
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h
    | cons r₂ rest₂ => rw [alphaEqHedge_cons_cons] at h ⊢; exact ⟨ihr r₂ h.1, ihs rest₂ h.2⟩

public theorem alphaEqHedge_mono [DecidableEq Atom] {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    (hsub : Δ₁ ⊆ Δ₂) {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ₁ s₁ s₂) :
    AlphaEqHedge Δ₂ s₁ s₂ :=
  (alphaEq_mono_all hsub).2.2 s₁ s₂ h

/-- Reflexivity of nominal alpha-equivalence. -/
public theorem alphaEq_refl_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    (∀ t : Term Atom Func IVar HVar, AlphaEqTerm Δ t t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar), AlphaEqElem Δ r r) ∧
    (∀ s : Hedge Atom Func IVar HVar, AlphaEqHedge Δ s s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all

public theorem alphaEqTerm_refl [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (t : Term Atom Func IVar HVar) : AlphaEqTerm Δ t t := (alphaEq_refl_all Δ).1 t

public theorem alphaEqHedge_refl [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (s : Hedge Atom Func IVar HVar) : AlphaEqHedge Δ s s := (alphaEq_refl_all Δ).2.2 s

/-- Equivariance of alpha-equivalence under left permutation actions for any fixed context `Δ`. -/
public theorem alphaEq_permAct_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π : AtomPerm Atom) :
    (∀ t₁ t₂ : Term Atom Func IVar HVar,
      AlphaEqTerm Δ (permActTerm π t₁) (permActTerm π t₂) ↔ AlphaEqTerm Δ t₁ t₂) ∧
    (∀ r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      AlphaEqElem Δ (permActElem π r₁) (permActElem π r₂) ↔ AlphaEqElem Δ r₁ r₂) ∧
    (∀ s₁ s₂ : Hedge Atom Func IVar HVar,
      AlphaEqHedge Δ (permActHedge π s₁) (permActHedge π s₂) ↔ AlphaEqHedge Δ s₁ s₂) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂
    cases t₂ with
    | atom b =>
      simp only [permActTerm_atom, alphaEqTerm_atom_atom]
      exact ⟨fun h ↦ AtomPerm.apply_injective π h, congrArg (AtomPerm.apply π)⟩
    | _ => simp [AlphaEqTerm]
  · intro π₁ x t₂
    cases t₂ <;> simp [AlphaEqTerm]
  · intro a t₁ ih t₂
    cases t₂ with
    | abs b t₂' =>
      simp only [permActTerm_abs, alphaEqTerm_abs_abs]
      have hswap : permActTerm (AtomPerm.swap (AtomPerm.apply π a) (AtomPerm.apply π b))
          (permActTerm π t₂') = permActTerm π (permActTerm (AtomPerm.swap a b) t₂') := by
        rw [← permActTerm_mul, ← permActTerm_mul, ← AtomPerm.mul_swap_eq_swap_mul]
      rw [hswap, ih]
      have hfr : FreshTerm Δ (AtomPerm.apply π a) (.abs (AtomPerm.apply π b) (permActTerm π t₂')) ↔
          FreshTerm Δ a (.abs b t₂') := by
        simpa [permActTerm_abs] using freshTerm_permAct Δ π a (.abs b t₂')
      rw [hfr]
    | _ => simp [AlphaEqTerm]
  · intro f s ih t₂
    cases t₂ <;> simp [AlphaEqTerm, ih]
  · intro π₁ X r₂
    cases r₂ <;> simp [AlphaEqElem]
  · intro t₁ ih r₂
    cases r₂ <;> simp [AlphaEqElem, ih]
  · intro s₂
    cases s₂ <;> simp [AlphaEqHedge]
  · intro r₁ s₁ ihr ihs s₂
    cases s₂ <;> simp [AlphaEqHedge, ihr, ihs]

public theorem alphaEqTerm_permAct [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π : AtomPerm Atom) (t₁ t₂ : Term Atom Func IVar HVar) :
    AlphaEqTerm Δ (permActTerm π t₁) (permActTerm π t₂) ↔ AlphaEqTerm Δ t₁ t₂ :=
  (alphaEq_permAct_all Δ π).1 t₁ t₂

public theorem alphaEqHedge_permAct [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (π : AtomPerm Atom) (s₁ s₂ : Hedge Atom Func IVar HVar) :
    AlphaEqHedge Δ (permActHedge π s₁) (permActHedge π s₂) ↔ AlphaEqHedge Δ s₁ s₂ :=
  (alphaEq_permAct_all Δ π).2.2 s₁ s₂

/-- Swapping two atoms fresh for a term yields an alpha-equivalent term. -/
public theorem alphaEq_swap_of_fresh_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar)
    (a b : Atom) :
    (∀ t : Term Atom Func IVar HVar,
      FreshTerm Δ a t → FreshTerm Δ b t → AlphaEqTerm Δ (permActTerm (AtomPerm.swap a b) t) t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      FreshElem Δ a r → FreshElem Δ b r → AlphaEqElem Δ (permActElem (AtomPerm.swap a b) r) r) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      FreshHedge Δ a s → FreshHedge Δ b s →
      AlphaEqHedge Δ (permActHedge (AtomPerm.swap a b) s) s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro c ha hb
    simp only [freshTerm_atom] at ha hb
    simp [AtomPerm.apply_swap_of_ne ha.symm hb.symm]
  · intro π x ha hb
    simp only [freshTerm_ivar] at ha hb
    rw [permActTerm_ivar, alphaEqTerm_ivar_ivar]
    refine ⟨rfl, fun c hc ↦ ?_⟩
    rw [AtomPerm.mem_ds, AtomPerm.apply_mul] at hc
    have hmem : AtomPerm.apply π c ∈ AtomPerm.supp (AtomPerm.swap a b) := by
      rwa [AtomPerm.mem_supp]
    have hsub := AtomPerm.supp_swap_subset a b hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with hca | hcb
    · have : c = AtomPerm.apply π⁻¹ a := by simpa using congrArg (AtomPerm.apply π⁻¹) hca
      simpa [this] using ha
    · have : c = AtomPerm.apply π⁻¹ b := by simpa using congrArg (AtomPerm.apply π⁻¹) hcb
      simpa [this] using hb
  · intro c t ih ha hb
    rw [permActTerm_abs, alphaEqTerm_abs_abs]
    simp only [freshTerm_abs] at ha hb
    by_cases hca : c = a
    · subst hca
      simp only [AtomPerm.apply_swap_left]
      by_cases hab : c = b
      · subst hab; simp [alphaEqTerm_refl]
      · have hbt : FreshTerm Δ b t := hb.resolve_left (Ne.symm hab)
        have hswap_t : permActTerm (AtomPerm.swap b c) t = permActTerm (AtomPerm.swap c b) t := by
          rw [AtomPerm.swap_comm]
        rw [hswap_t, freshTerm_abs]
        exact ⟨alphaEqTerm_refl Δ _, Or.inr hbt⟩
    · by_cases hcb : c = b
      · subst hcb
        simp only [AtomPerm.apply_swap_right]
        have hat : FreshTerm Δ a t := ha.resolve_left (Ne.symm hca)
        rw [freshTerm_abs]
        exact ⟨alphaEqTerm_refl Δ _, Or.inr hat⟩
      · rw [AtomPerm.apply_swap_of_ne hca hcb]
        simp only [AtomPerm.swap_self, permActTerm_one, freshTerm_abs, true_or, and_true]
        exact ih (ha.resolve_left (Ne.symm hca)) (hb.resolve_left (Ne.symm hcb))
  · intro f s ih ha hb
    rw [freshTerm_app] at ha hb
    rw [permActTerm_app, alphaEqTerm_app_app]
    exact ⟨rfl, ih ha hb⟩
  · intro π X ha hb
    simp only [freshElem_hvar] at ha hb
    rw [permActElem_hvar, alphaEqElem_hvar_hvar]
    refine ⟨rfl, fun c hc ↦ ?_⟩
    rw [AtomPerm.mem_ds, AtomPerm.apply_mul] at hc
    have hmem : AtomPerm.apply π c ∈ AtomPerm.supp (AtomPerm.swap a b) := by
      rwa [AtomPerm.mem_supp]
    have hsub := AtomPerm.supp_swap_subset a b hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with hca | hcb
    · have : c = AtomPerm.apply π⁻¹ a := by simpa using congrArg (AtomPerm.apply π⁻¹) hca
      simpa [this] using ha
    · have : c = AtomPerm.apply π⁻¹ b := by simpa using congrArg (AtomPerm.apply π⁻¹) hcb
      simpa [this] using hb
  · intro t ih ha hb
    rw [freshElem_term] at ha hb
    rw [permActElem_term, alphaEqElem_term_term]
    exact ih ha hb
  · intro _ _; simp
  · intro r s ihr ihs ha hb
    rw [freshHedge_cons] at ha hb
    rw [permActHedge_cons, alphaEqHedge_cons_cons]
    exact ⟨ihr ha.1 hb.1, ihs ha.2 hb.2⟩

/-- Freshness is invariant under nominal alpha-equivalence. -/
public theorem fresh_of_alphaEq_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    (∀ t₁ t₂ : Term Atom Func IVar HVar, AlphaEqTerm Δ t₁ t₂ →
      ∀ c, FreshTerm Δ c t₁ ↔ FreshTerm Δ c t₂) ∧
    (∀ r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar), AlphaEqElem Δ r₁ r₂ →
      ∀ c, FreshElem Δ c r₁ ↔ FreshElem Δ c r₂) ∧
    (∀ s₁ s₂ : Hedge Atom Func IVar HVar, AlphaEqHedge Δ s₁ s₂ →
      ∀ c, FreshHedge Δ c s₁ ↔ FreshHedge Δ c s₂) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂ h c
    cases t₂ with
    | atom b => rw [alphaEqTerm_atom_atom] at h; subst h; rfl
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ x₁ t₂ h c
    cases t₂ with
    | ivar π₂ x₂ =>
      rw [alphaEqTerm_ivar_ivar] at h
      rcases h with ⟨rfl, hds⟩
      simp only [freshTerm_ivar]
      by_cases heq : AtomPerm.apply π₁⁻¹ c = AtomPerm.apply π₂⁻¹ c
      · rw [heq]
      · have h1 : AtomPerm.apply π₁⁻¹ c ∈ AtomPerm.ds π₁ π₂ := by
          rw [AtomPerm.mem_ds, AtomPerm.apply_apply_inv]
          intro hc
          exact heq (by simpa using congrArg (AtomPerm.apply π₂⁻¹) hc.symm)
        have h2 : AtomPerm.apply π₂⁻¹ c ∈ AtomPerm.ds π₁ π₂ := by
          rw [AtomPerm.mem_ds, AtomPerm.apply_apply_inv]
          intro hc
          exact heq (by simpa using congrArg (AtomPerm.apply π₁⁻¹) hc.symm)
        exact ⟨fun _ ↦ hds _ h2, fun _ ↦ hds _ h1⟩
    | _ => simp [AlphaEqTerm] at h
  · intro a t₁ ih t₂ h c
    cases t₂ with
    | abs b t₂' =>
      rw [alphaEqTerm_abs_abs] at h
      rcases h with ⟨hbody, hfa⟩
      have ihc := ih _ hbody
      simp only [freshTerm_abs] at hfa ⊢
      by_cases hca : c = a
      · subst hca; simp [hfa]
      · by_cases hcb : c = b
        · subst hcb
          constructor
          · intro _; exact Or.inl rfl
          · intro _
            have hsw : FreshTerm Δ c (permActTerm (AtomPerm.swap a c) t₂') ↔
                FreshTerm Δ a t₂' := by
              simpa [AtomPerm.swap_inv, AtomPerm.apply_swap_right] using
                freshTerm_permAct_iff Δ (AtomPerm.swap a c) c t₂'
            exact Or.inr ((ihc c).mpr (hsw.mpr (hfa.resolve_left (Ne.symm hca))))
        · have hsw : FreshTerm Δ c (permActTerm (AtomPerm.swap a b) t₂') ↔
              FreshTerm Δ c t₂' := by
            simpa [AtomPerm.swap_inv, AtomPerm.apply_swap_of_ne hca hcb] using
              freshTerm_permAct_iff Δ (AtomPerm.swap a b) c t₂'
          simp [hca, hcb, ihc c, hsw]
    | _ => simp [AlphaEqTerm] at h
  · intro f s ih t₂ h c
    cases t₂ with
    | app f₂ s₂ =>
      rw [alphaEqTerm_app_app] at h
      simp only [freshTerm_app]
      exact ih s₂ h.2 c
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ X₁ r₂ h c
    cases r₂ with
    | hvar π₂ X₂ =>
      rw [alphaEqElem_hvar_hvar] at h
      rcases h with ⟨rfl, hds⟩
      simp only [freshElem_hvar]
      by_cases heq : AtomPerm.apply π₁⁻¹ c = AtomPerm.apply π₂⁻¹ c
      · rw [heq]
      · have h1 : AtomPerm.apply π₁⁻¹ c ∈ AtomPerm.ds π₁ π₂ := by
          rw [AtomPerm.mem_ds, AtomPerm.apply_apply_inv]
          intro hc
          exact heq (by simpa using congrArg (AtomPerm.apply π₂⁻¹) hc.symm)
        have h2 : AtomPerm.apply π₂⁻¹ c ∈ AtomPerm.ds π₁ π₂ := by
          rw [AtomPerm.mem_ds, AtomPerm.apply_apply_inv]
          intro hc
          exact heq (by simpa using congrArg (AtomPerm.apply π₁⁻¹) hc.symm)
        exact ⟨fun _ ↦ hds _ h2, fun _ ↦ hds _ h1⟩
    | _ => simp [AlphaEqElem] at h
  · intro t₁ ih r₂ h c
    cases r₂ with
    | term t₂ =>
      rw [alphaEqElem_term_term] at h
      simp only [freshElem_term]
      exact ih t₂ h c
    | _ => simp [AlphaEqElem] at h
  · intro s₂ h c
    cases s₂ with
    | nil => rfl
    | cons _ _ => simp [AlphaEqHedge] at h
  · intro r₁ s₁ ihr ihs s₂ h c
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h
    | cons r₂ rest₂ =>
      rw [alphaEqHedge_cons_cons] at h
      simp [ihr r₂ h.1 c, ihs rest₂ h.2 c]

public theorem freshTerm_iff_of_alphaEq [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {t₁ t₂ : Term Atom Func IVar HVar} (h : AlphaEqTerm Δ t₁ t₂) (c : Atom) :
    FreshTerm Δ c t₁ ↔ FreshTerm Δ c t₂ :=
  (fresh_of_alphaEq_all Δ).1 t₁ t₂ h c

public theorem freshHedge_iff_of_alphaEq [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ s₁ s₂) (c : Atom) :
    FreshHedge Δ c s₁ ↔ FreshHedge Δ c s₂ :=
  (fresh_of_alphaEq_all Δ).2.2 s₁ s₂ h c

/-- Symmetry of nominal alpha-equivalence. -/
public theorem alphaEq_symm_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    (∀ t₁ t₂ : Term Atom Func IVar HVar, AlphaEqTerm Δ t₁ t₂ → AlphaEqTerm Δ t₂ t₁) ∧
    (∀ r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      AlphaEqElem Δ r₁ r₂ → AlphaEqElem Δ r₂ r₁) ∧
    (∀ s₁ s₂ : Hedge Atom Func IVar HVar, AlphaEqHedge Δ s₁ s₂ → AlphaEqHedge Δ s₂ s₁) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂ h
    cases t₂ with
    | atom b => rw [alphaEqTerm_atom_atom] at h ⊢; exact h.symm
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ x₁ t₂ h
    cases t₂ with
    | ivar π₂ x₂ =>
      rw [alphaEqTerm_ivar_ivar] at h ⊢
      rcases h with ⟨rfl, hds⟩
      exact ⟨rfl, fun a ha ↦ hds a (by rwa [AtomPerm.ds_comm])⟩
    | _ => simp [AlphaEqTerm] at h
  · intro a t₁ ih t₂ h
    cases t₂ with
    | abs b t₂' =>
      rw [alphaEqTerm_abs_abs] at h ⊢
      rcases h with ⟨hbody, hfa⟩
      have hsym : AlphaEqTerm Δ (permActTerm (AtomPerm.swap a b) t₂') t₁ := ih _ hbody
      have hact : AlphaEqTerm Δ t₂' (permActTerm (AtomPerm.swap b a) t₁) := by
        have := (alphaEqTerm_permAct Δ (AtomPerm.swap a b) _ _).mpr hsym
        rw [← permActTerm_mul, AtomPerm.swap_mul_self, permActTerm_one,
          AtomPerm.swap_comm a b] at this
        exact this
      refine ⟨hact, ?_⟩
      by_cases hab : a = b
      · subst hab; exact freshTerm_abs_self Δ _ _
      · have hfat' : FreshTerm Δ a t₂' := by
          simp only [freshTerm_abs] at hfa; exact hfa.resolve_left hab
        have hfb_sw : FreshTerm Δ b (permActTerm (AtomPerm.swap a b) t₂') := by
          rw [freshTerm_permAct_iff, AtomPerm.swap_inv, AtomPerm.apply_swap_right]
          exact hfat'
        rw [freshTerm_abs]
        exact Or.inr ((freshTerm_iff_of_alphaEq hbody b).mpr hfb_sw)
    | _ => simp [AlphaEqTerm] at h
  · intro f s ih t₂ h
    cases t₂ with
    | app f₂ s₂ =>
      rw [alphaEqTerm_app_app] at h ⊢
      exact ⟨h.1.symm, ih s₂ h.2⟩
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ X₁ r₂ h
    cases r₂ with
    | hvar π₂ X₂ =>
      rw [alphaEqElem_hvar_hvar] at h ⊢
      rcases h with ⟨rfl, hds⟩
      exact ⟨rfl, fun a ha ↦ hds a (by rwa [AtomPerm.ds_comm])⟩
    | _ => simp [AlphaEqElem] at h
  · intro t₁ ih r₂ h
    cases r₂ with
    | term t₂ => rw [alphaEqElem_term_term] at h ⊢; exact ih t₂ h
    | _ => simp [AlphaEqElem] at h
  · intro s₂ h
    cases s₂ with
    | nil => simp
    | cons _ _ => simp [AlphaEqHedge] at h
  · intro r₁ s₁ ihr ihs s₂ h
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h
    | cons r₂ rest₂ => rw [alphaEqHedge_cons_cons] at h ⊢; exact ⟨ihr r₂ h.1, ihs rest₂ h.2⟩

public theorem alphaEqTerm_symm [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {t₁ t₂ : Term Atom Func IVar HVar} (h : AlphaEqTerm Δ t₁ t₂) : AlphaEqTerm Δ t₂ t₁ :=
  (alphaEq_symm_all Δ).1 t₁ t₂ h

public theorem alphaEqHedge_symm [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ s₁ s₂) : AlphaEqHedge Δ s₂ s₁ :=
  (alphaEq_symm_all Δ).2.2 s₁ s₂ h

/-- Transitivity of nominal alpha-equivalence. -/
public theorem alphaEq_trans_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    (∀ t₁ t₂ t₃ : Term Atom Func IVar HVar,
      AlphaEqTerm Δ t₁ t₂ → AlphaEqTerm Δ t₂ t₃ → AlphaEqTerm Δ t₁ t₃) ∧
    (∀ r₁ r₂ r₃ : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      AlphaEqElem Δ r₁ r₂ → AlphaEqElem Δ r₂ r₃ → AlphaEqElem Δ r₁ r₃) ∧
    (∀ s₁ s₂ s₃ : Hedge Atom Func IVar HVar,
      AlphaEqHedge Δ s₁ s₂ → AlphaEqHedge Δ s₂ s₃ → AlphaEqHedge Δ s₁ s₃) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂ t₃ h₁ h₂
    cases t₂ <;> cases t₃ <;> simp only [AlphaEqTerm] at h₁ h₂ ⊢
    exact h₁.trans h₂
  · intro π₁ x₁ t₂ t₃ h₁ h₂
    cases t₂ with
    | ivar π₂ x₂ =>
      cases t₃ with
      | ivar π₃ x₃ =>
        rw [alphaEqTerm_ivar_ivar] at h₁ h₂ ⊢
        rcases h₁ with ⟨rfl, hds₁⟩
        rcases h₂ with ⟨rfl, hds₂⟩
        refine ⟨rfl, fun a ha ↦ ?_⟩
        rcases Finset.mem_union.mp (AtomPerm.ds_triangle π₁ π₂ π₃ ha) with h | h
        · exact hds₁ a h
        · exact hds₂ a h
      | _ => simp [AlphaEqTerm] at h₂
    | _ => simp [AlphaEqTerm] at h₁
  · intro a t₁ ih t₂ t₃ h₁ h₂
    cases t₂ with
    | abs b t₂' =>
      cases t₃ with
      | abs c t₃' =>
        have hfa₃ : FreshTerm Δ a (.abs c t₃') :=
          (freshTerm_iff_of_alphaEq h₂ a).mp ((alphaEqTerm_abs_abs Δ a b t₁ t₂').mp h₁).2
        rw [alphaEqTerm_abs_abs] at h₁ h₂ ⊢
        rcases h₁ with ⟨hb₁, _⟩
        rcases h₂ with ⟨hb₂, hfb₃⟩
        refine ⟨?_, hfa₃⟩
        have hb₂_sw : AlphaEqTerm Δ (permActTerm (AtomPerm.swap a b) t₂')
            (permActTerm (AtomPerm.swap a b) (permActTerm (AtomPerm.swap b c) t₃')) :=
          (alphaEqTerm_permAct Δ (AtomPerm.swap a b) _ _).mpr hb₂
        have hstep1 : AlphaEqTerm Δ t₁
            (permActTerm (AtomPerm.swap a b * AtomPerm.swap b c) t₃') := by
          rw [permActTerm_mul]
          exact ih _ _ hb₁ hb₂_sw
        by_cases hab : a = b
        · subst hab; simpa using hstep1
        · by_cases hbc : b = c
          · subst hbc; simpa using hstep1
          · by_cases hac : a = c
            · subst hac
              have heq : AtomPerm.swap a b * AtomPerm.swap b a = 1 := by
                rw [AtomPerm.swap_comm b a, AtomPerm.swap_mul_self]
              simpa [heq] using hstep1
            · have hcomp : AtomPerm.swap a b * AtomPerm.swap b c =
                  AtomPerm.swap a c * AtomPerm.swap a b := by
                apply AtomPerm.ext_apply; intro d
                simp only [AtomPerm.apply_mul]
                by_cases hda : d = a
                · subst hda
                  rw [AtomPerm.apply_swap_of_ne hab hac, AtomPerm.apply_swap_left,
                    AtomPerm.apply_swap_of_ne (Ne.symm hab) hbc]
                · by_cases hdb : d = b
                  · subst hdb
                    rw [AtomPerm.apply_swap_left,
                      AtomPerm.apply_swap_of_ne (Ne.symm hac) (Ne.symm hbc),
                      AtomPerm.apply_swap_right, AtomPerm.apply_swap_left]
                  · by_cases hdc : d = c
                    · subst hdc
                      rw [AtomPerm.apply_swap_right, AtomPerm.apply_swap_right,
                        AtomPerm.apply_swap_of_ne (Ne.symm hac) (Ne.symm hbc),
                        AtomPerm.apply_swap_right]
                    · rw [AtomPerm.apply_swap_of_ne hdb hdc,
                        AtomPerm.apply_swap_of_ne hda hdb,
                        AtomPerm.apply_swap_of_ne hda hdc]
              rw [hcomp, permActTerm_mul] at hstep1
              have hfat₃ : FreshTerm Δ a t₃' := by
                simp only [freshTerm_abs] at hfa₃; exact hfa₃.resolve_left hac
              have hfbt₃ : FreshTerm Δ b t₃' := by
                simp only [freshTerm_abs] at hfb₃; exact hfb₃.resolve_left hbc
              have hsw_id : AlphaEqTerm Δ (permActTerm (AtomPerm.swap a b) t₃') t₃' :=
                (alphaEq_swap_of_fresh_all Δ a b).1 t₃' hfat₃ hfbt₃
              have hsw_ac : AlphaEqTerm Δ
                  (permActTerm (AtomPerm.swap a c) (permActTerm (AtomPerm.swap a b) t₃'))
                  (permActTerm (AtomPerm.swap a c) t₃') :=
                (alphaEqTerm_permAct Δ (AtomPerm.swap a c) _ _).mpr hsw_id
              exact ih _ _ hstep1 hsw_ac
      | _ => simp [AlphaEqTerm] at h₂
    | _ => simp [AlphaEqTerm] at h₁
  · intro f₁ s₁ ih t₂ t₃ h₁ h₂
    cases t₂ with
    | app f₂ s₂ =>
      cases t₃ with
      | app f₃ s₃ =>
        rw [alphaEqTerm_app_app] at h₁ h₂ ⊢
        exact ⟨h₁.1.trans h₂.1, ih s₂ s₃ h₁.2 h₂.2⟩
      | _ => simp [AlphaEqTerm] at h₂
    | _ => simp [AlphaEqTerm] at h₁
  · intro π₁ X₁ r₂ r₃ h₁ h₂
    cases r₂ with
    | hvar π₂ X₂ =>
      cases r₃ with
      | hvar π₃ X₃ =>
        rw [alphaEqElem_hvar_hvar] at h₁ h₂ ⊢
        rcases h₁ with ⟨rfl, hds₁⟩
        rcases h₂ with ⟨rfl, hds₂⟩
        refine ⟨rfl, fun a ha ↦ ?_⟩
        rcases Finset.mem_union.mp (AtomPerm.ds_triangle π₁ π₂ π₃ ha) with h | h
        · exact hds₁ a h
        · exact hds₂ a h
      | _ => simp [AlphaEqElem] at h₂
    | _ => simp [AlphaEqElem] at h₁
  · intro t₁ ih r₂ r₃ h₁ h₂
    cases r₂ with
    | term t₂ =>
      cases r₃ with
      | term t₃ => rw [alphaEqElem_term_term] at h₁ h₂ ⊢; exact ih t₂ t₃ h₁ h₂
      | _ => simp [AlphaEqElem] at h₂
    | _ => simp [AlphaEqElem] at h₁
  · intro s₂ s₃ h₁ h₂
    cases s₂ with
    | nil => exact h₂
    | cons _ _ => simp [AlphaEqHedge] at h₁
  · intro r₁ s₁ ihr ihs s₂ s₃ h₁ h₂
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h₁
    | cons r₂ rest₂ =>
      cases s₃ with
      | nil => simp [AlphaEqHedge] at h₂
      | cons r₃ rest₃ =>
        rw [alphaEqHedge_cons_cons] at h₁ h₂ ⊢
        exact ⟨ihr r₂ r₃ h₁.1 h₂.1, ihs rest₂ rest₃ h₁.2 h₂.2⟩

public theorem alphaEqTerm_trans [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {t₁ t₂ t₃ : Term Atom Func IVar HVar}
    (h₁ : AlphaEqTerm Δ t₁ t₂) (h₂ : AlphaEqTerm Δ t₂ t₃) : AlphaEqTerm Δ t₁ t₃ :=
  (alphaEq_trans_all Δ).1 t₁ t₂ t₃ h₁ h₂

public theorem alphaEqHedge_trans [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {s₁ s₂ s₃ : Hedge Atom Func IVar HVar}
    (h₁ : AlphaEqHedge Δ s₁ s₂) (h₂ : AlphaEqHedge Δ s₂ s₃) : AlphaEqHedge Δ s₁ s₃ :=
  (alphaEq_trans_all Δ).2.2 s₁ s₂ s₃ h₁ h₂

/-- Renaming a bound atom to a fresh atom `c` yields an alpha-equivalent abstraction:
if `Δ ⊢ c # a.t`, then `Δ ⊢ c.((c a)·t) ≈ a.t`. -/
public theorem alphaEqTerm_abs_rename [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {a c : Atom} {t : Term Atom Func IVar HVar} (hc : FreshTerm Δ c (.abs a t)) :
    AlphaEqTerm Δ (.abs c (permActTerm (AtomPerm.swap c a) t)) (.abs a t) := by
  rw [alphaEqTerm_abs_abs]
  exact ⟨alphaEqTerm_refl Δ _, hc⟩

/-- If `Δ ⊢ a.t₁ ≈ b.t₂` and `Δ ⊢ c # a.t₁`, then `Δ ⊢ (c a)·t₁ ≈ (c b)·t₂`. -/
public theorem alphaEqTerm_swap_of_abs [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    {a b c : Atom} {t₁ t₂ : Term Atom Func IVar HVar}
    (h : AlphaEqTerm Δ (.abs a t₁) (.abs b t₂)) (hc : FreshTerm Δ c (.abs a t₁)) :
    AlphaEqTerm Δ (permActTerm (AtomPerm.swap c a) t₁) (permActTerm (AtomPerm.swap c b) t₂) := by
  have hc₂ : FreshTerm Δ c (.abs b t₂) := (freshTerm_iff_of_alphaEq h c).mp hc
  have h1 := alphaEqTerm_abs_rename hc
  have h2 := alphaEqTerm_abs_rename hc₂
  have hcomb : AlphaEqTerm Δ (.abs c (permActTerm (AtomPerm.swap c a) t₁))
      (.abs c (permActTerm (AtomPerm.swap c b) t₂)) :=
    alphaEqTerm_trans h1 (alphaEqTerm_trans h (alphaEqTerm_symm h2))
  exact (alphaEqTerm_abs_same Δ c _ _).mp hcomb

/-- Permutations agreeing outside fresh atoms act identically modulo alpha-equivalence. -/
public theorem alphaEq_perm_of_ds_fresh_all [DecidableEq Atom] (Δ : FreshCtx Atom IVar HVar) :
    (∀ t : Term Atom Func IVar HVar, ∀ π₁ π₂ : AtomPerm Atom,
      (∀ a ∈ AtomPerm.ds π₁ π₂, FreshTerm Δ a t) →
      AlphaEqTerm Δ (permActTerm π₁ t) (permActTerm π₂ t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar), ∀ π₁ π₂ : AtomPerm Atom,
      (∀ a ∈ AtomPerm.ds π₁ π₂, FreshElem Δ a r) →
      AlphaEqElem Δ (permActElem π₁ r) (permActElem π₂ r)) ∧
    (∀ s : Hedge Atom Func IVar HVar, ∀ π₁ π₂ : AtomPerm Atom,
      (∀ a ∈ AtomPerm.ds π₁ π₂, FreshHedge Δ a s) →
      AlphaEqHedge Δ (permActHedge π₁ s) (permActHedge π₂ s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b π₁ π₂ hb
    rw [permActTerm_atom, permActTerm_atom, alphaEqTerm_atom_atom]
    by_contra hne
    exact ((freshTerm_atom Δ b b).mp (hb b (AtomPerm.mem_ds.mpr hne))) rfl
  · intro π x π₁ π₂ hx
    rw [permActTerm_ivar, permActTerm_ivar, alphaEqTerm_ivar_ivar]
    refine ⟨rfl, fun c hc ↦ ?_⟩
    have hmem : AtomPerm.apply π c ∈ AtomPerm.ds π₁ π₂ := (AtomPerm.ds_mul_right π₁ π₂ π c).mp hc
    simpa [freshTerm_ivar] using hx _ hmem
  · intro b t ih π₁ π₂ hb
    rw [permActTerm_abs, permActTerm_abs, alphaEqTerm_abs_abs]
    have hfresh_b : FreshTerm Δ (AtomPerm.apply π₁ b) (.abs (AtomPerm.apply π₂ b)
        (permActTerm π₂ t)) := by
      by_cases heq : AtomPerm.apply π₁ b = AtomPerm.apply π₂ b
      · rw [heq]; exact freshTerm_abs_self Δ _ _
      · rw [freshTerm_abs]; right
        rw [freshTerm_permAct_iff]
        have hmem : AtomPerm.apply π₂⁻¹ (AtomPerm.apply π₁ b) ∈ AtomPerm.ds π₁ π₂ := by
          rw [AtomPerm.mem_ds, AtomPerm.apply_apply_inv]
          intro hc
          have h1 : AtomPerm.apply π₂⁻¹ (AtomPerm.apply π₁ b) = b :=
            AtomPerm.apply_injective π₁ (by simpa using hc)
          exact heq (by simpa using congrArg (AtomPerm.apply π₂) h1)
        have hf := hb _ hmem
        simp only [freshTerm_abs] at hf
        refine hf.resolve_left ?_
        intro hEqb
        exact heq (by simpa using congrArg (AtomPerm.apply π₂) hEqb)
    refine ⟨?_, hfresh_b⟩
    rw [← permActTerm_mul]
    apply ih π₁ (AtomPerm.swap (AtomPerm.apply π₁ b) (AtomPerm.apply π₂ b) * π₂)
    intro c hc
    rw [AtomPerm.mem_ds, AtomPerm.apply_mul] at hc
    by_cases hcb : c = b
    · subst hcb; simp at hc
    · have hne₂ : AtomPerm.apply π₂ c ≠ AtomPerm.apply π₂ b :=
        fun h ↦ hcb (AtomPerm.apply_injective π₂ h)
      by_cases h1 : AtomPerm.apply π₂ c = AtomPerm.apply π₁ b
      · have hmem : c ∈ AtomPerm.ds π₁ π₂ := AtomPerm.mem_ds.mpr (fun heq ↦
          hcb (AtomPerm.apply_injective π₁ (heq.trans h1)))
        have hf := hb c hmem
        simp only [freshTerm_abs] at hf
        exact hf.resolve_left hcb
      · rw [AtomPerm.apply_swap_of_ne h1 hne₂] at hc
        have hf := hb c (AtomPerm.mem_ds.mpr hc)
        simp only [freshTerm_abs] at hf
        exact hf.resolve_left hcb
  · intro f s ih π₁ π₂ hs
    rw [permActTerm_app, permActTerm_app, alphaEqTerm_app_app]
    exact ⟨rfl, ih π₁ π₂ (fun a ha ↦ (freshTerm_app Δ a f s).mp (hs a ha))⟩
  · intro π X π₁ π₂ hX
    rw [permActElem_hvar, permActElem_hvar, alphaEqElem_hvar_hvar]
    refine ⟨rfl, fun c hc ↦ ?_⟩
    have hmem : AtomPerm.apply π c ∈ AtomPerm.ds π₁ π₂ := (AtomPerm.ds_mul_right π₁ π₂ π c).mp hc
    simpa [freshElem_hvar] using hX _ hmem
  · intro t ih π₁ π₂ ht
    rw [permActElem_term, permActElem_term, alphaEqElem_term_term]
    exact ih π₁ π₂ (fun a ha ↦ (freshElem_term Δ a t).mp (ht a ha))
  · intro _ _ _; simp
  · intro r s ihr ihs π₁ π₂ hrs
    rw [permActHedge_cons, permActHedge_cons, alphaEqHedge_cons_cons]
    exact ⟨ihr π₁ π₂ (fun a ha ↦ ((freshHedge_cons _ _ _ _).mp (hrs a ha)).1),
      ihs π₁ π₂ (fun a ha ↦ ((freshHedge_cons _ _ _ _).mp (hrs a ha)).2)⟩

/-- Substitution preserves alpha-equivalence when respecting the source context. -/
public theorem alphaEq_apply_all [DecidableEq Atom] {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2)) :
    (∀ t₁ t₂ : Term Atom Func IVar HVar,
      AlphaEqTerm Δ₁ t₁ t₂ → AlphaEqTerm Δ₂ (σ.applyTerm t₁) (σ.applyTerm t₂)) ∧
    (∀ r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      AlphaEqElem Δ₁ r₁ r₂ → AlphaEqHedge Δ₂ (σ.applyElem r₁) (σ.applyElem r₂)) ∧
    (∀ s₁ s₂ : Hedge Atom Func IVar HVar,
      AlphaEqHedge Δ₁ s₁ s₂ → AlphaEqHedge Δ₂ (σ.applyHedge s₁) (σ.applyHedge s₂)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a t₂ h
    cases t₂ with
    | atom b => rw [alphaEqTerm_atom_atom] at h; subst h; simp
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ x₁ t₂ h
    cases t₂ with
    | ivar π₂ x₂ =>
      rw [alphaEqTerm_ivar_ivar] at h
      rcases h with ⟨rfl, hds⟩
      rw [Subst.applyTerm_ivar, Subst.applyTerm_ivar]
      apply (alphaEq_perm_of_ds_fresh_all Δ₂).1 (σ.ivarMap x₁) π₁ π₂
      intro a ha
      have hf := hσ _ (hds a ha)
      simpa using hf
    | _ => simp [AlphaEqTerm] at h
  · intro a t₁ ih t₂ h
    cases t₂ with
    | abs b t₂' =>
      rw [alphaEqTerm_abs_abs] at h
      rw [Subst.applyTerm_abs, Subst.applyTerm_abs, alphaEqTerm_abs_abs]
      refine ⟨?_, ?_⟩
      · simpa [Subst.applyTerm_permAct] using ih _ h.1
      · simpa [Subst.applyTerm_abs] using freshTerm_apply hσ h.2
    | _ => simp [AlphaEqTerm] at h
  · intro f₁ s₁ ih t₂ h
    cases t₂ with
    | app f₂ s₂ =>
      rw [alphaEqTerm_app_app] at h
      rw [Subst.applyTerm_app, Subst.applyTerm_app, alphaEqTerm_app_app]
      exact ⟨h.1, ih s₂ h.2⟩
    | _ => simp [AlphaEqTerm] at h
  · intro π₁ X₁ r₂ h
    cases r₂ with
    | hvar π₂ X₂ =>
      rw [alphaEqElem_hvar_hvar] at h
      rcases h with ⟨rfl, hds⟩
      rw [Subst.applyElem_hvar, Subst.applyElem_hvar]
      apply (alphaEq_perm_of_ds_fresh_all Δ₂).2.2 (σ.hvarMap X₁) π₁ π₂
      intro a ha
      simpa using hσ _ (hds a ha)
    | _ => simp [AlphaEqElem] at h
  · intro t₁ ih r₂ h
    cases r₂ with
    | term t₂ => rw [alphaEqElem_term_term] at h; simp [ih t₂ h]
    | _ => simp [AlphaEqElem] at h
  · intro s₂ h
    cases s₂ with
    | nil => simp
    | cons _ _ => simp [AlphaEqHedge] at h
  · intro r₁ s₁ ihr ihs s₂ h
    cases s₂ with
    | nil => simp [AlphaEqHedge] at h
    | cons r₂ rest₂ =>
      rw [alphaEqHedge_cons_cons] at h
      rw [Subst.applyHedge_cons, Subst.applyHedge_cons]
      exact alphaEqHedge_append (ihr r₂ h.1) (ihs rest₂ h.2)

public theorem alphaEqTerm_apply [DecidableEq Atom] {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2))
    {t₁ t₂ : Term Atom Func IVar HVar} (h : AlphaEqTerm Δ₁ t₁ t₂) :
    AlphaEqTerm Δ₂ (σ.applyTerm t₁) (σ.applyTerm t₂) :=
  (alphaEq_apply_all hσ).1 t₁ t₂ h

public theorem alphaEqHedge_apply [DecidableEq Atom] {Δ₁ Δ₂ : FreshCtx Atom IVar HVar}
    {σ : Subst Atom Func IVar HVar}
    (hσ : ∀ p ∈ Δ₁, FreshHedge Δ₂ p.1 (σ.applyVar p.2))
    {s₁ s₂ : Hedge Atom Func IVar HVar} (h : AlphaEqHedge Δ₁ s₁ s₂) :
    AlphaEqHedge Δ₂ (σ.applyHedge s₁) (σ.applyHedge s₂) :=
  (alphaEq_apply_all hσ).2.2 s₁ s₂ h

/-- Pointwise alpha-equivalent substitutions yield alpha-equivalent instances. -/
public theorem alphaEq_apply_congr_all [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (Δ : FreshCtx Atom IVar HVar) {σ₁ σ₂ : Subst Atom Func IVar HVar} :
    (∀ t : Term Atom Func IVar HVar,
      (∀ x, Var.ivar x ∈ varsTerm t → AlphaEqTerm Δ (σ₁.ivarMap x) (σ₂.ivarMap x)) →
      (∀ X, Var.hvar X ∈ varsTerm t → AlphaEqHedge Δ (σ₁.hvarMap X) (σ₂.hvarMap X)) →
      AlphaEqTerm Δ (σ₁.applyTerm t) (σ₂.applyTerm t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      (∀ x, Var.ivar x ∈ varsElem r → AlphaEqTerm Δ (σ₁.ivarMap x) (σ₂.ivarMap x)) →
      (∀ X, Var.hvar X ∈ varsElem r → AlphaEqHedge Δ (σ₁.hvarMap X) (σ₂.hvarMap X)) →
      AlphaEqHedge Δ (σ₁.applyElem r) (σ₂.applyElem r)) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      (∀ x, Var.ivar x ∈ varsHedge s → AlphaEqTerm Δ (σ₁.ivarMap x) (σ₂.ivarMap x)) →
      (∀ X, Var.hvar X ∈ varsHedge s → AlphaEqHedge Δ (σ₁.hvarMap X) (σ₂.hvarMap X)) →
      AlphaEqHedge Δ (σ₁.applyHedge s) (σ₂.applyHedge s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a _ _; simp
  · intro π x hx _
    rw [Subst.applyTerm_ivar, Subst.applyTerm_ivar, alphaEqTerm_permAct]
    exact hx x (by simp)
  · intro a t ih hx hX
    simp only [varsTerm_abs] at hx hX
    rw [Subst.applyTerm_abs, Subst.applyTerm_abs, alphaEqTerm_abs_same]
    exact ih hx hX
  · intro f s ih hx hX
    simp only [varsTerm_app] at hx hX
    rw [Subst.applyTerm_app, Subst.applyTerm_app, alphaEqTerm_app_app]
    exact ⟨rfl, ih hx hX⟩
  · intro π X _ hX
    rw [Subst.applyElem_hvar, Subst.applyElem_hvar, alphaEqHedge_permAct]
    exact hX X (by simp)
  · intro t ih hx hX
    simp only [varsElem_term] at hx hX
    simp [ih hx hX]
  · intro _ _; simp
  · intro r s ihr ihs hx hX
    rw [Subst.applyHedge_cons, Subst.applyHedge_cons]
    exact alphaEqHedge_append
      (ihr (fun x h ↦ hx x (by simp [h])) (fun X h ↦ hX X (by simp [h])))
      (ihs (fun x h ↦ hx x (by simp [h])) (fun X h ↦ hX X (by simp [h])))

public theorem alphaEqHedge_apply_congr [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {Δ : FreshCtx Atom IVar HVar} {σ₁ σ₂ : Subst Atom Func IVar HVar}
    {s : Hedge Atom Func IVar HVar}
    (hx : ∀ x, Var.ivar x ∈ varsHedge s → AlphaEqTerm Δ (σ₁.ivarMap x) (σ₂.ivarMap x))
    (hX : ∀ X, Var.hvar X ∈ varsHedge s → AlphaEqHedge Δ (σ₁.hvarMap X) (σ₂.hvarMap X)) :
    AlphaEqHedge Δ (σ₁.applyHedge s) (σ₂.applyHedge s) :=
  (alphaEq_apply_congr_all Δ).2.2 s hx hX

end AlphaEq

/-! ### Terms-in-context and the generalization order (Definitions 1 & 2) -/

/-- A term-in-context `⟨Δ, u⟩` pairs a freshness context `Δ` with a hedge (or singleton term). -/
@[ext] public structure TermInCtx (Atom Func IVar HVar : Type*) where
  /-- Freshness context `Δ`. -/
  ctx : FreshCtx Atom IVar HVar
  /-- Hedge (or singleton individual term) `u`. -/
  term : Hedge Atom Func IVar HVar

section Generalization

variable {Atom Func IVar HVar : Type*}

/-- A term-in-context `⟨Δ, u⟩` is `A`-based iff both `Δ` and `u` are `A`-based. -/
public def TermInCtx.IsBasedOn [DecidableEq Atom] (A : Finset Atom)
    (T : TermInCtx Atom Func IVar HVar) : Prop :=
  FreshCtx.IsBasedOn A T.ctx ∧ Hedge.IsBasedOn A T.term

/-- Definition 1 (`def:more-general-relation`): `⟨Δ₁, u₁⟩ ⪯ ⟨Δ₂, u₂⟩` holds iff there exists a
substitution `σ` respecting `Δ₁` such that `Δ₁σ ⊆ Δ₂` and `Δ₂ ⊢ u₁σ ≈ u₂`. -/
public def MoreGeneral [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T₁ T₂ : TermInCtx Atom Func IVar HVar) : Prop :=
  ∃ σ : Subst Atom Func IVar HVar,
    RespectsCtx T₁.ctx σ ∧ instCtx T₁.ctx σ ⊆ T₂.ctx ∧
      AlphaEqHedge T₂.ctx (σ.applyHedge T₁.term) T₂.term

/-- Characterization of `MoreGeneral` via direct freshness derivability
`∀ a#χ ∈ Δ₁, Δ₂ ⊢ a # χσ`. -/
public theorem moreGeneral_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ : TermInCtx Atom Func IVar HVar} :
    MoreGeneral T₁ T₂ ↔
      ∃ σ : Subst Atom Func IVar HVar,
        (∀ p ∈ T₁.ctx, FreshHedge T₂.ctx p.1 (σ.applyVar p.2)) ∧
          AlphaEqHedge T₂.ctx (σ.applyHedge T₁.term) T₂.term := by
  constructor
  · rintro ⟨σ, hresp, hsub, heq⟩
    exact ⟨σ, respectsCtx_and_instCtx_subset_iff.mp ⟨hresp, hsub⟩, heq⟩
  · rintro ⟨σ, hfr, heq⟩
    rcases respectsCtx_and_instCtx_subset_iff.mpr hfr with ⟨hresp, hsub⟩
    exact ⟨σ, hresp, hsub, heq⟩

/-- Equi-generality `T₁ ≃ T₂` (`T₁ ⪯ T₂ ∧ T₂ ⪯ T₁`). -/
public def EquiGeneral [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T₁ T₂ : TermInCtx Atom Func IVar HVar) : Prop :=
  MoreGeneral T₁ T₂ ∧ MoreGeneral T₂ T₁

/-- Strict generality `T₁ ≺ T₂` (`T₁ ⪯ T₂ ∧ ¬ T₂ ⪯ T₁`). -/
public def StrictlyMoreGeneral [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T₁ T₂ : TermInCtx Atom Func IVar HVar) : Prop :=
  MoreGeneral T₁ T₂ ∧ ¬ MoreGeneral T₂ T₁

public theorem moreGeneral_refl [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T : TermInCtx Atom Func IVar HVar) : MoreGeneral T T := by
  rw [moreGeneral_iff]
  refine ⟨Subst.id, ?_, by simpa using alphaEqHedge_refl T.ctx T.term⟩
  rintro ⟨a, χ⟩ hp
  cases χ with
  | ivar x =>
    simpa [Subst.applyVar_ivar, Subst.id_ivarMap, freshHedge_cons, freshElem_term,
      freshTerm_ivar, inv_one, AtomPerm.apply_one] using hp
  | hvar X =>
    simpa [Subst.applyVar_hvar, Subst.id_hvarMap, freshHedge_cons, freshElem_hvar,
      inv_one, AtomPerm.apply_one] using hp

public theorem moreGeneral_trans [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ T₃ : TermInCtx Atom Func IVar HVar}
    (h₁ : MoreGeneral T₁ T₂) (h₂ : MoreGeneral T₂ T₃) : MoreGeneral T₁ T₃ := by
  rw [moreGeneral_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨σ₁, hfr₁, heq₁⟩
  rcases h₂ with ⟨σ₂, hfr₂, heq₂⟩
  refine ⟨σ₁.comp σ₂, ?_, ?_⟩
  · intro p hp
    rw [Subst.applyVar_comp]
    exact freshHedge_apply hfr₂ (hfr₁ p hp)
  · rw [Subst.applyHedge_comp]
    exact alphaEqHedge_trans (alphaEqHedge_apply hfr₂ heq₁) heq₂

public theorem equiGeneral_refl [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T : TermInCtx Atom Func IVar HVar) : EquiGeneral T T :=
  ⟨moreGeneral_refl T, moreGeneral_refl T⟩

public theorem equiGeneral_symm [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ : TermInCtx Atom Func IVar HVar} (h : EquiGeneral T₁ T₂) : EquiGeneral T₂ T₁ :=
  ⟨h.2, h.1⟩

public theorem equiGeneral_trans [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ T₃ : TermInCtx Atom Func IVar HVar}
    (h₁ : EquiGeneral T₁ T₂) (h₂ : EquiGeneral T₂ T₃) : EquiGeneral T₁ T₃ :=
  ⟨moreGeneral_trans h₁.1 h₂.1, moreGeneral_trans h₂.2 h₁.2⟩

/-- Definition 2: `G` is a generalization of `T` and `U` iff `G ⪯ T` and `G ⪯ U`. -/
public def IsGeneralization [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  MoreGeneral G T ∧ MoreGeneral G U

/-- An `A`-based generalization of `T` and `U`. -/
public def IsABasedGeneralization [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  G.IsBasedOn A ∧ IsGeneralization T U G

/-- Definition 2: `G` is a least general generalization (`lgg`) of `T` and `U`. -/
public def IsLGG [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  IsGeneralization T U G ∧ ∀ G', IsGeneralization T U G' → ¬ StrictlyMoreGeneral G G'

/-- An `A`-based least general generalization (`A`-based `lgg`) of `T` and `U`. -/
public def IsABasedLGG [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    (A : Finset Atom) (T U G : TermInCtx Atom Func IVar HVar) : Prop :=
  IsABasedGeneralization A T U G ∧
    ∀ G', IsABasedGeneralization A T U G' → ¬ StrictlyMoreGeneral G G'

public theorem TermInCtx.isBasedOn_iff [DecidableEq Atom]
    {A : Finset Atom} {T : TermInCtx Atom Func IVar HVar} :
    T.IsBasedOn A ↔ FreshCtx.IsBasedOn A T.ctx ∧ Hedge.IsBasedOn A T.term := Iff.rfl

public theorem equiGeneral_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ : TermInCtx Atom Func IVar HVar} :
    EquiGeneral T₁ T₂ ↔ MoreGeneral T₁ T₂ ∧ MoreGeneral T₂ T₁ := Iff.rfl

public theorem strictlyMoreGeneral_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T₁ T₂ : TermInCtx Atom Func IVar HVar} :
    StrictlyMoreGeneral T₁ T₂ ↔ MoreGeneral T₁ T₂ ∧ ¬ MoreGeneral T₂ T₁ := Iff.rfl

public theorem isGeneralization_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T U G : TermInCtx Atom Func IVar HVar} :
    IsGeneralization T U G ↔ MoreGeneral G T ∧ MoreGeneral G U := Iff.rfl

public theorem isABasedGeneralization_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {T U G : TermInCtx Atom Func IVar HVar} :
    IsABasedGeneralization A T U G ↔ G.IsBasedOn A ∧ IsGeneralization T U G := Iff.rfl

public theorem isLGG_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {T U G : TermInCtx Atom Func IVar HVar} :
    IsLGG T U G ↔
      IsGeneralization T U G ∧ ∀ G', IsGeneralization T U G' → ¬ StrictlyMoreGeneral G G' :=
  Iff.rfl

public theorem isABasedLGG_iff [DecidableEq Atom] [DecidableEq IVar] [DecidableEq HVar]
    {A : Finset Atom} {T U G : TermInCtx Atom Func IVar HVar} :
    IsABasedLGG A T U G ↔
      IsABasedGeneralization A T U G ∧
        ∀ G', IsABasedGeneralization A T U G' → ¬ StrictlyMoreGeneral G G' := Iff.rfl

end Generalization

end Papers.arxiv_2509_25023
