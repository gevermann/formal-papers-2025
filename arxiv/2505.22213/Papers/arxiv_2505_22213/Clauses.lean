module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2505_22213.Syntax

import Mathlib.Data.Multiset.Fold
import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Literals, Multiset Clauses, and First-Order Semantics

This module defines unordered equational literals (`Literal` using `Sym2`), multiset clauses
(`Clause`), grounding substitutions for clauses, ground instances `C*`, and first-order
satisfiability and semantic entailment (Section 2 of *Partial Redundancy in Saturation*,
`arXiv:2505.22213`).

## Main definitions

- `Literal`, `GroundLiteral`: unordered equational literals `s ≈ t` and `s ≉ t`.
- `Clause`, `GroundClause`, `emptyClause`: multiset clauses and the empty clause `□`.
- `Clause.IsGroundingFor`, `Clause.groundInstances`: grounding substitutions and `C*`.
- `ModelsClauses`, `Satisfiable`, `Entails`, `GroundEntails`: first-order clause semantics.

## Main results

- `Clause.mem_groundInstances_iff_subst`: characterization of ground instances `C*` via
  finite-support grounding substitutions.
- `GroundEntails.realize_any`: universe-polymorphic soundness of ground entailment via the
  ground-term quotient algebra.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Equational literals -/

/-- An equational literal: an unordered pair of terms with polarity (`true` = `≈`, `false` = `≉`).
Matches Section 2 of `arXiv:2505.22213`. -/
@[ext] structure Literal (L : Language.{u, v}) (α : Type w) where
  /-- The unordered pair of terms. -/
  terms : Sym2 (L.Term α)
  /-- Polarity: `true` for equality `s ≈ t`, `false` for disequality `s ≉ t`. -/
  polarity : Bool

/-- Ground equational literals. -/
abbrev GroundLiteral (L : Language.{u, v}) : Type u :=
  Literal L Empty

/-- A clause is a multiset of equational literals (Section 2 of `arXiv:2505.22213`). -/
abbrev Clause (L : Language.{u, v}) (α : Type w) : Type max u w :=
  Multiset (Literal L α)

/-- Ground clauses. -/
abbrev GroundClause (L : Language.{u, v}) : Type u :=
  Clause L Empty

/-- The empty clause `□`. -/
abbrev emptyClause {L : Language.{u, v}} {α : Type w} : Clause L α := 0

@[simp] theorem emptyClause_eq_zero {L : Language.{u, v}} {α : Type w} :
    (emptyClause : Clause L α) = 0 := rfl

namespace Literal

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Positive equality literal `s ≈ t`. -/
@[expose] def pos (s t : L.Term α) : Literal L α := ⟨s(s, t), true⟩

/-- Negative disequality literal `s ≉ t`. -/
@[expose] def neg (s t : L.Term α) : Literal L α := ⟨s(s, t), false⟩

/-- Literal with explicit polarity `pol`. -/
@[expose] def mkPol (pol : Bool) (s t : L.Term α) : Literal L α := ⟨s(s, t), pol⟩

@[simp] theorem pos_terms (s t : L.Term α) : (pos s t).terms = s(s, t) := rfl
@[simp] theorem pos_polarity (s t : L.Term α) : (pos s t).polarity = true := rfl
@[simp] theorem neg_terms (s t : L.Term α) : (neg s t).terms = s(s, t) := rfl
@[simp] theorem neg_polarity (s t : L.Term α) : (neg s t).polarity = false := rfl
@[simp] theorem mkPol_terms (pol : Bool) (s t : L.Term α) : (mkPol pol s t).terms = s(s, t) := rfl
@[simp] theorem mkPol_polarity (pol : Bool) (s t : L.Term α) : (mkPol pol s t).polarity = pol := rfl

@[simp] theorem pos_ne_neg (s t u v : L.Term α) : pos s t ≠ neg u v := by
  intro h
  have := congrArg Literal.polarity h
  simp at this

@[simp] theorem neg_ne_pos (s t u v : L.Term α) : neg s t ≠ pos u v :=
  (pos_ne_neg u v s t).symm

theorem pos_eq_pos_iff (s t u v : L.Term α) :
    pos s t = pos u v ↔ (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
  simp [pos]

theorem neg_eq_neg_iff (s t u v : L.Term α) :
    neg s t = neg u v ↔ (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
  simp [neg]

theorem mkPol_eq_mkPol_iff (p₁ p₂ : Bool) (s t u v : L.Term α) :
    mkPol p₁ s t = mkPol p₂ u v ↔ ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) ∧ p₁ = p₂ := by
  simp [mkPol]

theorem mkPol_eq_pos_iff (pol : Bool) (s t u v : L.Term α) :
    mkPol pol s t = pos u v ↔ ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) ∧ pol = true := by
  simp [mkPol, pos]

theorem mkPol_eq_neg_iff (pol : Bool) (s t u v : L.Term α) :
    mkPol pol s t = neg u v ↔ ((s = u ∧ t = v) ∨ (s = v ∧ t = u)) ∧ pol = false := by
  simp [mkPol, neg]

theorem pos_comm (s t : L.Term α) : pos s t = pos t s := by
  simp [pos, Sym2.eq_swap]

theorem neg_comm (s t : L.Term α) : neg s t = neg t s := by
  simp [neg, Sym2.eq_swap]

theorem mkPol_comm (pol : Bool) (s t : L.Term α) : mkPol pol s t = mkPol pol t s := by
  simp [mkPol, Sym2.eq_swap]

@[simp] theorem mkPol_true (s t : L.Term α) : mkPol true s t = pos s t := rfl

@[simp] theorem mkPol_false (s t : L.Term α) : mkPol false s t = neg s t := rfl

/-- Relabel variables in a literal. -/
@[expose] def relabel (g : α → β) (lit : Literal L α) : Literal L β :=
  ⟨lit.terms.map (Term.relabel g), lit.polarity⟩

/-- Apply a substitution to a literal. -/
@[expose] def subst (σ : α → L.Term β) (lit : Literal L α) : Literal L β :=
  ⟨lit.terms.map (fun t ↦ t.subst σ), lit.polarity⟩

/-- Embed a ground literal into `Literal L α`. -/
@[expose] def ofGround (lit : GroundLiteral L) : Literal L α :=
  lit.relabel Empty.elim

/-- A literal is ground if it lies in the image of `ofGround`. -/
@[expose] def IsGround (lit : Literal L α) : Prop :=
  ∃ g : GroundLiteral L, ofGround g = lit

@[simp] theorem subst_pos (σ : α → L.Term β) (s t : L.Term α) :
    (pos s t).subst σ = pos (s.subst σ) (t.subst σ) := rfl

@[simp] theorem subst_neg (σ : α → L.Term β) (s t : L.Term α) :
    (neg s t).subst σ = neg (s.subst σ) (t.subst σ) := rfl

@[simp] theorem subst_mkPol (σ : α → L.Term β) (pol : Bool) (s t : L.Term α) :
    (mkPol pol s t).subst σ = mkPol pol (s.subst σ) (t.subst σ) := rfl

@[simp] theorem relabel_pos (g : α → β) (s t : L.Term α) :
    (pos s t).relabel g = pos (s.relabel g) (t.relabel g) := rfl

@[simp] theorem relabel_neg (g : α → β) (s t : L.Term α) :
    (neg s t).relabel g = neg (s.relabel g) (t.relabel g) := rfl

@[simp] theorem relabel_mkPol (g : α → β) (pol : Bool) (s t : L.Term α) :
    (mkPol pol s t).relabel g = mkPol pol (s.relabel g) (t.relabel g) := rfl

@[simp] theorem subst_terms (σ : α → L.Term β) (lit : Literal L α) :
    (lit.subst σ).terms = lit.terms.map (fun t ↦ t.subst σ) := rfl

@[simp] theorem subst_polarity (σ : α → L.Term β) (lit : Literal L α) :
    (lit.subst σ).polarity = lit.polarity := rfl

@[simp] theorem relabel_terms (g : α → β) (lit : Literal L α) :
    (lit.relabel g).terms = lit.terms.map (Term.relabel g) := rfl

@[simp] theorem relabel_polarity (g : α → β) (lit : Literal L α) :
    (lit.relabel g).polarity = lit.polarity := rfl

theorem subst_subst {γ : Type*} (lit : Literal L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (lit.subst σ).subst τ = lit.subst (fun x ↦ (σ x).subst τ) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  simp [subst, Term.subst_subst]

theorem subst_var (lit : Literal L α) : lit.subst Term.var = lit := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  simp [subst, Term.subst_var]

theorem relabel_relabel {γ : Type*} (lit : Literal L α) (f : α → β) (g : β → γ) :
    (lit.relabel f).relabel g = lit.relabel (g ∘ f) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  simp [relabel, Term.relabel_relabel]

theorem subst_relabel {γ : Type*} (lit : Literal L α) (f : α → β) (σ : β → L.Term γ) :
    (lit.relabel f).subst σ = lit.subst (σ ∘ f) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  simp [relabel, subst, Term.subst_relabel]

theorem ofGround_injective : Function.Injective (ofGround (L := L) (α := α)) := by
  intro ⟨p₁, pol₁⟩ ⟨p₂, pol₂⟩ h
  simp only [ofGround, relabel, Literal.mk.injEq] at h
  rcases h with ⟨hp, rfl⟩
  congr 1
  exact Sym2.map.injective ofGroundTerm_injective hp

theorem ofGround_subst (lit : GroundLiteral L) (σ : α → L.Term β) :
    (ofGround lit).subst σ = ofGround lit := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  change Literal.mk s((ofGroundTerm s).subst σ, (ofGroundTerm t).subst σ) pol =
    Literal.mk s(ofGroundTerm s, ofGroundTerm t) pol
  rw [ofGroundTerm_subst, ofGroundTerm_subst]

theorem ofGround_groundSubst (lit : Literal L α) (θ : α → GroundTerm L) :
    ofGround (α := β) (lit.subst θ) = lit.subst (fun x ↦ ofGroundTerm (θ x)) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  change Literal.mk s(ofGroundTerm (s.subst θ), ofGroundTerm (t.subst θ)) pol =
    Literal.mk s(s.subst (fun x ↦ ofGroundTerm (θ x)), t.subst (fun x ↦ ofGroundTerm (θ x))) pol
  rw [toGroundTerm_subst, toGroundTerm_subst]

/-- Set of free variables occurring in a literal. -/
def varFinset [DecidableEq α] (lit : Literal L α) : Finset α :=
  Sym2.lift ⟨fun s t ↦ s.varFinset ∪ t.varFinset, fun _ _ ↦ Finset.union_comm _ _⟩ lit.terms

@[simp] theorem varFinset_pos [DecidableEq α] (s t : L.Term α) :
    (pos s t).varFinset = s.varFinset ∪ t.varFinset := by rfl

@[simp] theorem varFinset_neg [DecidableEq α] (s t : L.Term α) :
    (neg s t).varFinset = s.varFinset ∪ t.varFinset := by rfl

@[simp] theorem varFinset_mkPol [DecidableEq α] (pol : Bool) (s t : L.Term α) :
    (mkPol pol s t).varFinset = s.varFinset ∪ t.varFinset := by rfl

theorem subst_eq_of_eq_on_varFinset [DecidableEq α] {lit : Literal L α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ lit.varFinset, σ x = τ x) : lit.subst σ = lit.subst τ := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  simp only [varFinset, Sym2.lift_mk, Finset.mem_union] at h
  change Literal.mk s(s.subst σ, t.subst σ) pol = Literal.mk s(s.subst τ, t.subst τ) pol
  rw [term_subst_eq_of_eq_on_varFinset (fun x hx ↦ h x (Or.inl hx)),
    term_subst_eq_of_eq_on_varFinset (fun x hx ↦ h x (Or.inr hx))]

theorem varFinset_relabel [DecidableEq α] [DecidableEq β] (g : α → β) (lit : Literal L α) :
    (lit.relabel g).varFinset = lit.varFinset.image g := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  change (s.relabel g).varFinset ∪ (t.relabel g).varFinset =
    (s.varFinset ∪ t.varFinset).image g
  simp [term_varFinset_relabel, Finset.image_union]

theorem isGround_iff_varFinset_empty [DecidableEq α] (lit : Literal L α) :
    lit.IsGround ↔ lit.varFinset = ∅ := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  constructor
  · rintro ⟨⟨q, pol'⟩, hq⟩
    induction q using Sym2.ind with | _ g₁ g₂ =>
    change Literal.mk s(ofGroundTerm g₁, ofGroundTerm g₂) pol' = Literal.mk s(s, t) pol at hq
    simp only [Literal.mk.injEq, Sym2.eq_iff] at hq
    rcases hq with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ <;>
      simp [varFinset, varFinset_ofGroundTerm]
  · intro h
    simp only [varFinset, Sym2.lift_mk, Finset.union_eq_empty] at h
    obtain ⟨g₁, hg₁⟩ := (isGroundTerm_iff_varFinset_empty s).mpr h.1
    obtain ⟨g₂, hg₂⟩ := (isGroundTerm_iff_varFinset_empty t).mpr h.2
    refine ⟨⟨s(g₁, g₂), pol⟩, ?_⟩
    change Literal.mk s(ofGroundTerm g₁, ofGroundTerm g₂) pol = Literal.mk s(s, t) pol
    rw [hg₁, hg₂]

/-- First-order satisfaction of an equational literal in an `L.Structure M`. -/
@[expose] def Realize (M : Type*) [L.Structure M] (v : α → M) (lit : Literal L α) : Prop :=
  Sym2.lift
    ⟨fun s t ↦ if lit.polarity then s.realize v = t.realize v else s.realize v ≠ t.realize v,
      fun s t ↦ by cases lit.polarity <;> simp [eq_comm]⟩
    lit.terms

@[simp] theorem realize_pos {M : Type*} [L.Structure M] (v : α → M) (s t : L.Term α) :
    (pos s t).Realize M v ↔ s.realize v = t.realize v := Iff.rfl

@[simp] theorem realize_neg {M : Type*} [L.Structure M] (v : α → M) (s t : L.Term α) :
    (neg s t).Realize M v ↔ s.realize v ≠ t.realize v := Iff.rfl

theorem realize_mkPol {M : Type*} [L.Structure M] (v : α → M) (pol : Bool) (s t : L.Term α) :
    (mkPol pol s t).Realize M v ↔
      if pol then s.realize v = t.realize v else s.realize v ≠ t.realize v := Iff.rfl

theorem realize_subst {M : Type*} [L.Structure M] (v : β → M) (σ : α → L.Term β)
    (lit : Literal L α) :
    (lit.subst σ).Realize M v ↔ lit.Realize M (fun x ↦ (σ x).realize v) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  cases pol <;> simp [subst, Realize, Term.realize_subst]

theorem realize_relabel {M : Type*} [L.Structure M] (v : β → M) (g : α → β)
    (lit : Literal L α) :
    (lit.relabel g).Realize M v ↔ lit.Realize M (v ∘ g) := by
  rcases lit with ⟨p, pol⟩
  induction p using Sym2.ind with | _ s t =>
  cases pol <;> simp [relabel, Realize, Term.realize_relabel]

theorem realize_ofGround {M : Type*} [L.Structure M] (v : α → M) (lit : GroundLiteral L) :
    (ofGround lit).Realize M v ↔ lit.Realize M Empty.elim := by
  rw [ofGround, realize_relabel]
  have h : v ∘ Empty.elim = Empty.elim := by funext e; exact Empty.elim e
  rw [h]

end Literal

/-! ### Clause operations and first-order semantics -/

namespace Clause

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Relabel variables across all literals of a clause. -/
@[expose] def relabel (g : α → β) (C : Clause L α) : Clause L β :=
  C.map (Literal.relabel g)

/-- Apply a substitution across all literals of a clause. -/
@[expose] def subst (σ : α → L.Term β) (C : Clause L α) : Clause L β :=
  C.map (Literal.subst σ)

/-- Embed a ground clause into `Clause L α`. -/
@[expose] def ofGround (C : GroundClause L) : Clause L α :=
  C.relabel Empty.elim

/-- A clause is ground if it lies in the image of `ofGround`. -/
@[expose] def IsGround (C : Clause L α) : Prop :=
  ∃ G : GroundClause L, ofGround G = C

@[simp] theorem subst_zero (σ : α → L.Term β) : Clause.subst σ (0 : Clause L α) = 0 := rfl

@[simp] theorem subst_add (σ : α → L.Term β) (C₁ C₂ : Clause L α) :
    Clause.subst σ (C₁ + C₂) = Clause.subst σ C₁ + Clause.subst σ C₂ :=
  Multiset.map_add _ _ _

@[simp] theorem subst_cons (σ : α → L.Term β) (lit : Literal L α) (C : Clause L α) :
    Clause.subst σ (lit ::ₘ C) = lit.subst σ ::ₘ Clause.subst σ C :=
  Multiset.map_cons _ _ _

@[simp] theorem subst_singleton (σ : α → L.Term β) (lit : Literal L α) :
    Clause.subst σ ({lit} : Clause L α) = {lit.subst σ} :=
  Multiset.map_singleton _ _

@[simp] theorem relabel_zero (g : α → β) : Clause.relabel g (0 : Clause L α) = 0 := rfl

@[simp] theorem relabel_add (g : α → β) (C₁ C₂ : Clause L α) :
    Clause.relabel g (C₁ + C₂) = Clause.relabel g C₁ + Clause.relabel g C₂ :=
  Multiset.map_add _ _ _

@[simp] theorem relabel_cons (g : α → β) (lit : Literal L α) (C : Clause L α) :
    Clause.relabel g (lit ::ₘ C) = lit.relabel g ::ₘ Clause.relabel g C :=
  Multiset.map_cons _ _ _

@[simp] theorem relabel_singleton (g : α → β) (lit : Literal L α) :
    Clause.relabel g ({lit} : Clause L α) = {lit.relabel g} :=
  Multiset.map_singleton _ _

theorem mem_subst_iff (σ : α → L.Term β) (C : Clause L α) (lit : Literal L β) :
    lit ∈ Clause.subst σ C ↔ ∃ l ∈ C, l.subst σ = lit :=
  Multiset.mem_map

theorem mem_relabel_iff (g : α → β) (C : Clause L α) (lit : Literal L β) :
    lit ∈ Clause.relabel g C ↔ ∃ l ∈ C, l.relabel g = lit :=
  Multiset.mem_map

theorem card_subst (σ : α → L.Term β) (C : Clause L α) :
    Multiset.card (Clause.subst σ C) = Multiset.card C :=
  Multiset.card_map _ _

theorem subst_subst {γ : Type*} (C : Clause L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    Clause.subst τ (Clause.subst σ C) = Clause.subst (fun x ↦ (σ x).subst τ) C := by
  simp only [subst, Multiset.map_map]
  congr 1
  funext lit
  exact lit.subst_subst σ τ

theorem subst_var (C : Clause L α) : Clause.subst Term.var C = C := by
  simp [subst, Literal.subst_var]

theorem subst_relabel {γ : Type*} (C : Clause L α) (f : α → β) (σ : β → L.Term γ) :
    Clause.subst σ (Clause.relabel f C) = Clause.subst (σ ∘ f) C := by
  simp only [relabel, subst, Multiset.map_map]
  congr 1
  funext lit
  exact lit.subst_relabel f σ

theorem ofGround_injective : Function.Injective (ofGround (L := L) (α := α)) := by
  classical
  have hcount : ∀ (C : GroundClause L) (lit : GroundLiteral L),
      Multiset.count (Literal.ofGround (α := α) lit) (ofGround C) = Multiset.count lit C := by
    intro C lit
    induction C using Multiset.induction_on with
    | empty => simp [ofGround, relabel]
    | cons a C ih =>
      have hcons : ofGround (α := α) (a ::ₘ C) = Literal.ofGround a ::ₘ ofGround C :=
        relabel_cons Empty.elim a C
      rw [hcons, Multiset.count_cons, Multiset.count_cons, ih]
      congr 1
      by_cases ha : lit = a
      · subst ha; simp
      · have hne : Literal.ofGround (α := α) lit ≠ Literal.ofGround a :=
          fun h ↦ ha (Literal.ofGround_injective h)
        simp [ha, hne]
  intro C₁ C₂ h
  ext lit
  rw [← hcount C₁ lit, ← hcount C₂ lit, h]

theorem ofGround_groundSubst (C : Clause L α) (θ : α → GroundTerm L) :
    ofGround (α := β) (Clause.subst θ C) = Clause.subst (fun x ↦ ofGroundTerm (θ x)) C := by
  simp only [ofGround, relabel, subst, Multiset.map_map]
  congr 1
  funext lit
  exact lit.ofGround_groundSubst θ

/-- Set of free variables occurring in a clause. -/
def varFinset [DecidableEq α] (C : Clause L α) : Finset α :=
  (C.map Literal.varFinset).fold (· ∪ ·) ∅

@[simp] theorem varFinset_zero [DecidableEq α] :
    Clause.varFinset (0 : Clause L α) = ∅ := by simp [varFinset]

theorem varFinset_cons [DecidableEq α] (lit : Literal L α) (C : Clause L α) :
    Clause.varFinset (lit ::ₘ C) = lit.varFinset ∪ Clause.varFinset C := by
  simp [varFinset]

theorem varFinset_add [DecidableEq α] (C₁ C₂ : Clause L α) :
    Clause.varFinset (C₁ + C₂) = Clause.varFinset C₁ ∪ Clause.varFinset C₂ := by
  induction C₁ using Multiset.induction_on with
  | empty => simp
  | cons lit C₁ ih => simp [varFinset_cons, ih, Finset.union_assoc]

theorem mem_varFinset_iff [DecidableEq α] {C : Clause L α} {x : α} :
    x ∈ Clause.varFinset C ↔ ∃ lit ∈ C, x ∈ lit.varFinset := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    simp only [varFinset_cons, Finset.mem_union, Multiset.mem_cons, ih]
    constructor
    · rintro (hx | ⟨l, hl, hxl⟩)
      · exact ⟨lit, Or.inl rfl, hx⟩
      · exact ⟨l, Or.inr hl, hxl⟩
    · rintro ⟨l, rfl | hl, hxl⟩
      · exact Or.inl hxl
      · exact Or.inr ⟨l, hl, hxl⟩

theorem varFinset_relabel [DecidableEq α] [DecidableEq β] (g : α → β) (C : Clause L α) :
    Clause.varFinset (Clause.relabel g C) = (Clause.varFinset C).image g := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    simp [relabel_cons, varFinset_cons, Literal.varFinset_relabel, ih, Finset.image_union]

theorem subst_eq_of_eq_on_varFinset [DecidableEq α] {C : Clause L α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ Clause.varFinset C, σ x = τ x) :
    Clause.subst σ C = Clause.subst τ C := by
  apply Multiset.map_congr rfl
  intro lit hlit
  apply Literal.subst_eq_of_eq_on_varFinset
  intro x hx
  exact h x (mem_varFinset_iff.mpr ⟨lit, hlit, hx⟩)

theorem isGround_iff_forall_lit (C : Clause L α) :
    Clause.IsGround C ↔ ∀ lit ∈ C, lit.IsGround := by
  constructor
  · rintro ⟨G, rfl⟩ lit hlit
    rw [ofGround, relabel, Multiset.mem_map] at hlit
    obtain ⟨g, _, rfl⟩ := hlit
    exact ⟨g, rfl⟩
  · intro h
    induction C using Multiset.induction_on with
    | empty => exact ⟨0, rfl⟩
    | cons lit C ih =>
      obtain ⟨g, rfl⟩ := h lit (Multiset.mem_cons_self _ _)
      obtain ⟨G, rfl⟩ := ih (fun l hl ↦ h l (Multiset.mem_cons_of_mem hl))
      exact ⟨g ::ₘ G, relabel_cons _ _ _⟩

/-- `θ` is grounding for a clause `C` if `Cθ` is ground (Section 2 of `arXiv:2505.22213`). -/
abbrev IsGroundingFor (θ : Subst L α) (C : Clause L α) : Prop :=
  Clause.IsGround (Clause.subst θ C)

theorem isGroundingFor_iff_varFinset [DecidableEq α] (θ : Subst L α) (C : Clause L α) :
    IsGroundingFor θ C ↔ ∀ x ∈ Clause.varFinset C, IsGroundTerm (θ x) := by
  rw [IsGroundingFor, isGround_iff_forall_lit]
  constructor
  · intro h x hx
    obtain ⟨lit, hlit, hx⟩ := mem_varFinset_iff.mp hx
    have hgl := (Literal.isGround_iff_varFinset_empty _).mp
      (h (lit.subst θ) (Multiset.mem_map_of_mem _ hlit))
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    simp only [Literal.varFinset, Sym2.lift_mk, Finset.mem_union] at hx
    have hgl' : (s.subst θ).varFinset ∪ (t.subst θ).varFinset = ∅ := hgl
    rw [Finset.union_eq_empty] at hgl'
    rw [isGroundTerm_iff_varFinset_empty]
    rcases hx with hs | ht
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hmem : y ∈ (s.subst θ).varFinset := by
        rw [term_varFinset_subst]
        exact Finset.mem_biUnion.mpr ⟨x, hs, hy⟩
      rw [hgl'.1] at hmem
      exact Finset.notMem_empty y hmem
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hmem : y ∈ (t.subst θ).varFinset := by
        rw [term_varFinset_subst]
        exact Finset.mem_biUnion.mpr ⟨x, ht, hy⟩
      rw [hgl'.2] at hmem
      exact Finset.notMem_empty y hmem
  · intro h lit' hlit'
    rw [subst, Multiset.mem_map] at hlit'
    obtain ⟨lit, hlit, rfl⟩ := hlit'
    rw [Literal.isGround_iff_varFinset_empty]
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    change (s.subst θ).varFinset ∪ (t.subst θ).varFinset = ∅
    rw [Finset.union_eq_empty]
    constructor
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [term_varFinset_subst, Finset.mem_biUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hxg := (isGroundTerm_iff_varFinset_empty (θ x)).mp
        (h x (mem_varFinset_iff.mpr ⟨⟨s(s, t), pol⟩, hlit,
          by simp [Literal.varFinset, hx]⟩))
      rw [hxg] at hyx
      exact Finset.notMem_empty y hyx
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [term_varFinset_subst, Finset.mem_biUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hxg := (isGroundTerm_iff_varFinset_empty (θ x)).mp
        (h x (mem_varFinset_iff.mpr ⟨⟨s(s, t), pol⟩, hlit,
          by simp [Literal.varFinset, hx]⟩))
      rw [hxg] at hyx
      exact Finset.notMem_empty y hyx

/-- Extract the ground clause corresponding to `Cθ` when `θ` is grounding for `C`. -/
noncomputable def toGround (C : Clause L α) (h : Clause.IsGround C) : GroundClause L :=
  Classical.choose h

theorem ofGround_toGround (C : Clause L α) (h : Clause.IsGround C) :
    ofGround (toGround C h) = C :=
  Classical.choose_spec h

theorem isGround_ofGround (G : GroundClause L) : Clause.IsGround (ofGround (α := α) G) :=
  ⟨G, rfl⟩

theorem toGround_ofGround (G : GroundClause L) :
    toGround (ofGround (α := α) G) (isGround_ofGround G) = G :=
  ofGround_injective (ofGround_toGround _ _)

theorem toGround_subst_eq_groundSubst [Nonempty L.Constants]
    (C : Clause L α) (θ : Subst L α) (hθ : IsGroundingFor θ C) :
    toGround (Clause.subst θ C) hθ = Clause.subst θ.toGroundAssign C := by
  classical
  apply ofGround_injective (α := α)
  rw [ofGround_toGround, ofGround_groundSubst]
  apply subst_eq_of_eq_on_varFinset
  intro x hx
  exact (Subst.ofGroundTerm_toGroundAssign_of_isGround θ
    ((isGroundingFor_iff_varFinset θ C).mp hθ x hx)).symm

/-- Satisfaction of a clause under assignment `v` in `L.Structure M`. -/
@[expose] def Realize (M : Type*) [L.Structure M] (v : α → M) (C : Clause L α) : Prop :=
  ∃ lit ∈ C, lit.Realize M v

/-- Universal validity of a clause in `L.Structure M`. -/
@[expose] def ValidIn (M : Type*) [L.Structure M] (C : Clause L α) : Prop :=
  ∀ v : α → M, Clause.Realize M v C

/-- Ground-clause satisfaction in `L.Structure M`. -/
@[expose] def GroundRealize (M : Type*) [L.Structure M] (C : GroundClause L) : Prop :=
  Clause.Realize M Empty.elim C

theorem groundRealize_iff_realize {M : Type*} [L.Structure M] (C : GroundClause L) :
    GroundRealize M C ↔ Clause.Realize M Empty.elim C :=
  Iff.rfl

theorem groundRealize_iff_validIn {M : Type*} [L.Structure M] (C : GroundClause L) :
    GroundRealize M C ↔ ValidIn M C := by
  constructor
  · intro h v
    have hv : v = Empty.elim := by funext e; exact Empty.elim e
    rwa [hv]
  · intro h; exact h Empty.elim

theorem not_realize_empty {M : Type*} [L.Structure M] (v : α → M) :
    ¬ Clause.Realize M v (emptyClause : Clause L α) := by
  rintro ⟨lit, hlit, _⟩
  exact Multiset.notMem_zero lit hlit

theorem not_validIn_empty {M : Type*} [Nonempty M] [L.Structure M] :
    ¬ ValidIn M (emptyClause : Clause L α) := by
  intro h
  exact not_realize_empty (fun _ ↦ Classical.arbitrary M) (h _)

theorem realize_add {M : Type*} [L.Structure M] (v : α → M) (C₁ C₂ : Clause L α) :
    Clause.Realize M v (C₁ + C₂) ↔ Clause.Realize M v C₁ ∨ Clause.Realize M v C₂ := by
  simp only [Realize, Multiset.mem_add]
  constructor
  · rintro ⟨lit, h₁ | h₂, hr⟩
    · exact Or.inl ⟨lit, h₁, hr⟩
    · exact Or.inr ⟨lit, h₂, hr⟩
  · rintro (⟨lit, h₁, hr⟩ | ⟨lit, h₂, hr⟩)
    · exact ⟨lit, Or.inl h₁, hr⟩
    · exact ⟨lit, Or.inr h₂, hr⟩

theorem realize_cons {M : Type*} [L.Structure M] (v : α → M) (lit : Literal L α) (C : Clause L α) :
    Clause.Realize M v (lit ::ₘ C) ↔ lit.Realize M v ∨ Clause.Realize M v C := by
  simp only [Realize, Multiset.mem_cons]
  constructor
  · rintro ⟨l, rfl | hl, hr⟩
    · exact Or.inl hr
    · exact Or.inr ⟨l, hl, hr⟩
  · rintro (hr | ⟨l, hl, hr⟩)
    · exact ⟨lit, Or.inl rfl, hr⟩
    · exact ⟨l, Or.inr hl, hr⟩

theorem groundRealize_cons {M : Type*} [L.Structure M] (lit : GroundLiteral L)
    (C : GroundClause L) :
    GroundRealize M (lit ::ₘ C) ↔ lit.Realize M Empty.elim ∨ GroundRealize M C :=
  realize_cons Empty.elim lit C

theorem groundRealize_add {M : Type*} [L.Structure M] (C₁ C₂ : GroundClause L) :
    GroundRealize M (C₁ + C₂) ↔ GroundRealize M C₁ ∨ GroundRealize M C₂ :=
  realize_add Empty.elim C₁ C₂

theorem realize_subst {M : Type*} [L.Structure M] (v : β → M) (σ : α → L.Term β)
    (C : Clause L α) :
    Clause.Realize M v (Clause.subst σ C) ↔ Clause.Realize M (fun x ↦ (σ x).realize v) C := by
  simp only [Realize, subst, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨lit, hlit, rfl⟩, hr⟩
    exact ⟨lit, hlit, (lit.realize_subst v σ).mp hr⟩
  · rintro ⟨lit, hlit, hr⟩
    exact ⟨lit.subst σ, ⟨lit, hlit, rfl⟩, (lit.realize_subst v σ).mpr hr⟩

theorem realize_relabel {M : Type*} [L.Structure M] (v : β → M) (g : α → β)
    (C : Clause L α) :
    Clause.Realize M v (Clause.relabel g C) ↔ Clause.Realize M (v ∘ g) C := by
  simp only [Realize, relabel, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨lit, hlit, rfl⟩, hr⟩
    exact ⟨lit, hlit, (lit.realize_relabel v g).mp hr⟩
  · rintro ⟨lit, hlit, hr⟩
    exact ⟨lit.relabel g, ⟨lit, hlit, rfl⟩, (lit.realize_relabel v g).mpr hr⟩

theorem validIn_subst {M : Type*} [L.Structure M] {C : Clause L α} (h : ValidIn M C)
    (σ : α → L.Term β) : ValidIn M (Clause.subst σ C) := by
  intro v
  rw [realize_subst]
  exact h _

theorem validIn_relabel {M : Type*} [L.Structure M] {C : Clause L α} (h : ValidIn M C)
    (g : α → β) : ValidIn M (Clause.relabel g C) := by
  intro v
  rw [realize_relabel]
  exact h _

theorem groundRealize_subst_of_validIn {M : Type*} [L.Structure M] {C : Clause L α}
    (h : ValidIn M C) (θ : α → GroundTerm L) :
    GroundRealize M (Clause.subst θ C) := by
  rw [GroundRealize, realize_subst]
  exact h _

/-- The set of all ground instances `C*` of a clause `C`. -/
@[expose] def groundInstances (C : Clause L α) : Set (GroundClause L) :=
  {G : GroundClause L | ∃ θ : α → GroundTerm L, Clause.subst θ C = G}

theorem mem_groundInstances_iff {C : Clause L α} {G : GroundClause L} :
    G ∈ groundInstances C ↔ ∃ θ : α → GroundTerm L, Clause.subst θ C = G :=
  Iff.rfl

theorem mem_groundInstances_iff_subst [Nonempty L.Constants]
    {C : Clause L α} {G : GroundClause L} :
    G ∈ groundInstances C ↔
      ∃ (θ : Subst L α) (hθ : IsGroundingFor θ C), toGround (Clause.subst θ C) hθ = G := by
  classical
  constructor
  · rintro ⟨ρ, rfl⟩
    let θ := Subst.ofGroundOn (Clause.varFinset C) ρ
    have hθ : IsGroundingFor θ C := by
      rw [isGroundingFor_iff_varFinset]
      intro x hx
      exact ⟨ρ x, (Subst.ofGroundOn_apply_mem hx).symm⟩
    refine ⟨θ, hθ, ?_⟩
    apply ofGround_injective (α := α)
    rw [ofGround_toGround, ofGround_groundSubst]
    apply subst_eq_of_eq_on_varFinset
    intro x hx
    exact Subst.ofGroundOn_apply_mem hx
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ.toGroundAssign, (toGround_subst_eq_groundSubst C θ hθ).symm⟩

end Clause

/-! ### Satisfiability and semantic entailment -/

/-- `M` is a model of a set of clauses `S`. -/
@[expose] def ModelsClauses {L : Language.{u, v}} {α : Type w} (M : Type*) [L.Structure M]
    (S : Set (Clause L α)) : Prop :=
  ∀ C ∈ S, Clause.ValidIn M C

/-- A set of clauses `S` is satisfiable if it has a nonempty `L.Structure` model (at the language
universe `u`). -/
@[expose] def Satisfiable {L : Language.{u, v}} {α : Type w} (S : Set (Clause L α)) : Prop :=
  ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), ModelsClauses M S

/-- Semantic entailment `S ⊨ C` across all nonempty `L.Structure` models at universe `u`. -/
@[expose] def Entails {L : Language.{u, v}} {α : Type w} (S : Set (Clause L α))
    (C : Clause L α) : Prop :=
  ∀ (M : Type u) [Nonempty M] [L.Structure M], ModelsClauses M S → Clause.ValidIn M C

/-- Semantic entailment between ground clauses `T ⊨ D`. -/
@[expose] def GroundEntails {L : Language.{u, v}} (T : Set (GroundClause L))
    (D : GroundClause L) : Prop :=
  ∀ (M : Type u) [Nonempty M] [L.Structure M],
    (∀ C ∈ T, Clause.GroundRealize M C) → Clause.GroundRealize M D

theorem groundEntails_iff_entails {L : Language.{u, v}} (T : Set (GroundClause L))
    (D : GroundClause L) : GroundEntails T D ↔ Entails T D := by
  constructor <;> intro h M _ _ hM
  · rw [← Clause.groundRealize_iff_validIn]
    exact h M fun C hC ↦ (Clause.groundRealize_iff_validIn C).mpr (hM C hC)
  · rw [Clause.groundRealize_iff_validIn]
    exact h M fun C hC ↦ (Clause.groundRealize_iff_validIn C).mp (hM C hC)

/-- Every model `M` in any universe `w'` induces a ground-term quotient model in universe `u`
with the same ground-literal truth values, so ground entailment lifts to all universes. -/
theorem GroundEntails.realize_any {L : Language.{u, v}} [Nonempty L.Constants]
    {T : Set (GroundClause L)} {D : GroundClause L} (h : GroundEntails T D)
    (M : Type w') [L.Structure M] (hM : ∀ C ∈ T, Clause.GroundRealize M C) :
    Clause.GroundRealize M D := by
  let r : GroundTerm L → GroundTerm L → Prop :=
    fun s t ↦ Term.realize (M := M) Empty.elim s = Term.realize (M := M) Empty.elim t
  let setoid : Setoid (GroundTerm L) := ⟨r, ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  let Q : Type u := Quotient setoid
  have _ : Nonempty Q := ⟨Quotient.mk setoid (Classical.arbitrary L.Constants).term⟩
  let _ : L.Structure Q :=
    { funMap := fun f xs ↦
        Quotient.mk setoid (Term.func f (fun i ↦ Quotient.out (xs i)))
      RelMap := fun _ _ ↦ False }
  have hreal : ∀ g : GroundTerm L, g.realize (M := Q) Empty.elim = Quotient.mk setoid g := by
    intro g
    induction g with
    | var e => exact Empty.elim e
    | func f ts ih =>
      simp only [Term.realize]
      apply Quotient.sound
      change Term.realize (M := M) Empty.elim
          (Term.func f (fun i ↦ Quotient.out ((ts i).realize (M := Q) Empty.elim))) =
        Term.realize (M := M) Empty.elim (Term.func f ts)
      simp only [Term.realize]
      congr 1
      funext i
      rw [ih i]
      exact Quotient.exact (Quotient.out_eq (Quotient.mk setoid (ts i)))
  have hlit : ∀ lit : GroundLiteral L, lit.Realize Q Empty.elim ↔ lit.Realize M Empty.elim := by
    rintro ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    cases pol
    · simp only [Literal.Realize, Sym2.lift_mk, Bool.false_eq_true, ↓reduceIte, hreal]
      exact ⟨fun hne heq ↦ hne (Quotient.sound (s := setoid) heq),
        fun hne heq ↦ hne (Quotient.exact (s := setoid) heq)⟩
    · simp only [Literal.Realize, Sym2.lift_mk, ↓reduceIte, hreal]
      exact ⟨fun heq ↦ Quotient.exact (s := setoid) heq,
        fun heq ↦ Quotient.sound (s := setoid) heq⟩
  have hcl : ∀ C : GroundClause L, Clause.GroundRealize Q C ↔ Clause.GroundRealize M C := by
    intro C
    simp only [Clause.GroundRealize, Clause.Realize]
    exact exists_congr fun lit ↦ and_congr_right fun _ ↦ hlit lit
  exact (hcl D).mp (h Q fun C hC ↦ (hcl C).mpr (hM C hC))

theorem GroundEntails.of_mem {L : Language.{u, v}} {T : Set (GroundClause L)} {C : GroundClause L}
    (hC : C ∈ T) : GroundEntails T C :=
  fun _ _ _ hM ↦ hM C hC

theorem GroundEntails.mono {L : Language.{u, v}} {T₁ T₂ : Set (GroundClause L)} {D : GroundClause L}
    (hsub : T₁ ⊆ T₂) (h : GroundEntails T₁ D) : GroundEntails T₂ D :=
  fun M _ _ hM ↦ h M fun C hC ↦ hM C (hsub hC)

theorem GroundEntails.cut {L : Language.{u, v}} {T₁ T₂ : Set (GroundClause L)} {D : GroundClause L}
    (h₁ : ∀ C ∈ T₁, GroundEntails T₂ C) (h₂ : GroundEntails T₁ D) : GroundEntails T₂ D :=
  fun M _ _ hM ↦ h₂ M fun C hC ↦ h₁ C hC M hM

theorem GroundEntails.of_refl_mem {L : Language.{u, v}} {T : Set (GroundClause L)}
    {D : GroundClause L} {s : GroundTerm L} (hs : Literal.pos s s ∈ D) : GroundEntails T D :=
  fun _ _ _ _ ↦ ⟨Literal.pos s s, hs, rfl⟩

end Papers.arxiv_2505_22213

end
