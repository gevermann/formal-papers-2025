/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.RelationsAndSyntax
public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
import Mathlib.Tactic.Tauto

/-!
# HOLMS Labelled Sequent Calculi: Syntax, Rules, Soundness, and Canonical Bridge

This module formalizes the definitions and soundness of the labelled sequent calculi from
Section 1.8 (Tables 1.5–1.9) and Section 4.6 of Antonella Bilotta, *"Growing a Modular Framework for
Modal Systems- HOLMS: a HOL Light Library"* (`arXiv:2506.10048v1`):

* **Labelled Syntax & Semantics (§1.8.2.1)**: `LSFormula` (`w : A` and `w R x`), label
  occurrence predicates (`LSFormula.occurs`, `occursInSeq`), semantic interpretation
  `LSFormula.holds`, and sequent validity `SeqValidOn`.
* **Propositional & Modal Labelled Calculi (Tables 1.5–1.8)**: `G3cpDeriv` (`G3cp`), `G3KDeriv`
  (`G3K`), modular geometric rules `G3Rule` (`ser`, `refl`, `trans`, `sym`, `eucl`) with
  `G3KExtDeriv` (`G3KD`, `G3KT`, `G3KK4`, `G3KS4`, `G3KB`, `G3KS5`), and `G3KGLDeriv` (`G3KGL`
  with corrected `L□` and `R□_Lob`, `Trans`, `Irref`).
* **Soundness**: soundness of `G3cpDeriv` (`FRAME`), `G3KDeriv` (`FRAME`), `G3KExtDeriv`
  (`SER`..`S5Frame`), and `G3KGLDeriv` (`TRANSNT` and `ITF`).
* **Canonical `PaperLib` Bridge & Printed-Rule Counterexamples**: translation from
  `PaperLib`'s `G3Deriv` (`PropForm String`) into `G3cpDeriv`, plus `G3KGLBadDeriv` with
  `g3kgl_printed_lbox_unsound` (refuting the printed `L□` rule on `ITF`) and `G3KDBadDeriv` with
  `g3kd_printed_ser_unsound` (refuting the unrestricted printed `Ser` rule on `SER`).
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Section 1.8.2.1: Labelled Formulas, Eigenvariables, and Sequent Semantics -/

/-- Formulas of the enriched labelled language `L_LS` (Section 1.8.2.1): either a labelled modal
formula `w : A` or a relational atom `w R x`. -/
inductive LSFormula : Type where
  | labelled (w : ℕ) (p : Form) : LSFormula
  | rel (w x : ℕ) : LSFormula
  deriving DecidableEq, Repr

namespace LSFormula

/-- Label occurrence predicate for eigenvariable freshness conditions `(x!)`. -/
def occurs (z : ℕ) : LSFormula → Prop
  | labelled w _ => z = w
  | rel w x => z = w ∨ z = x

@[simp] theorem occurs_labelled (z w : ℕ) (p : Form) :
    (labelled w p).occurs z ↔ z = w := Iff.rfl

@[simp] theorem occurs_rel (z w x : ℕ) :
    (rel w x).occurs z ↔ z = w ∨ z = x := Iff.rfl

/-- Interpretation of an `L_LS`-formula in a Kripke model `(W, R, V)` under label assignment
`ρ : ℕ → α`. -/
def holds {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (ρ : ℕ → α) : LSFormula → Prop
  | labelled w p => Papers.arxiv_2506_10048.holds W R V p (ρ w)
  | rel w x => R (ρ w) (ρ x)

@[simp] theorem holds_labelled {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (ρ : ℕ → α) (w : ℕ) (p : Form) :
    holds W R V ρ (labelled w p) ↔
      Papers.arxiv_2506_10048.holds W R V p (ρ w) := Iff.rfl

@[simp] theorem holds_rel {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (ρ : ℕ → α) (w x : ℕ) :
    holds W R V ρ (rel w x) ↔ R (ρ w) (ρ x) := Iff.rfl

/-- Agreement of two label assignments outside `z` preserves `LSFormula.holds` whenever `z` does
not occur in the formula. -/
theorem holds_update_of_not_occurs {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (ρ : ℕ → α) {z : ℕ} (y : α) {φ : LSFormula}
    (h : ¬ φ.occurs z) :
    holds W R V (Function.update ρ z y) φ ↔ holds W R V ρ φ := by
  cases φ with
  | labelled w p =>
    simp only [occurs_labelled] at h
    simp only [holds_labelled, Function.update_of_ne (Ne.symm h)]
  | rel w x =>
    simp only [occurs_rel, not_or] at h
    simp only [holds_rel, Function.update_of_ne (Ne.symm h.1),
      Function.update_of_ne (Ne.symm h.2)]

end LSFormula

/-- Label `z` occurs anywhere in the sequent `Γ ⇒ Δ`. -/
def occursInSeq (z : ℕ) (Γ Δ : List LSFormula) : Prop :=
  (∃ φ ∈ Γ, φ.occurs z) ∨ (∃ ψ ∈ Δ, ψ.occurs z)

@[simp] theorem occursInSeq_iff (z : ℕ) (Γ Δ : List LSFormula) :
    occursInSeq z Γ Δ ↔ (∃ φ ∈ Γ, φ.occurs z) ∨ (∃ ψ ∈ Δ, ψ.occurs z) := Iff.rfl

/-- Semantic satisfaction of a labelled sequent `Γ ⇒ Δ` under `(W, R, V)` and assignment `ρ`. -/
def SeqSatisfies {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop)
    (ρ : ℕ → α) (Γ Δ : List LSFormula) : Prop :=
  (∀ n : ℕ, ρ n ∈ W) → (∀ φ ∈ Γ, φ.holds W R V ρ) → ∃ ψ ∈ Δ, ψ.holds W R V ρ

/-- Semantic validity of a labelled sequent `Γ ⇒ Δ` across a class of Kripke frames `L`. -/
def SeqValidOn {α : Type u} (L : Set (Set α × (α → α → Prop)))
    (Γ Δ : List LSFormula) : Prop :=
  ∀ f ∈ L, ∀ (V : String → α → Prop) (ρ : ℕ → α), SeqSatisfies f.1 f.2 V ρ Γ Δ

@[simp] theorem seqSatisfies_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (ρ : ℕ → α) (Γ Δ : List LSFormula) :
    SeqSatisfies W R V ρ Γ Δ ↔
      ((∀ n : ℕ, ρ n ∈ W) → (∀ φ ∈ Γ, φ.holds W R V ρ) →
        ∃ ψ ∈ Δ, ψ.holds W R V ρ) := Iff.rfl

@[simp] theorem seqValidOn_iff {α : Type u} (L : Set (Set α × (α → α → Prop)))
    (Γ Δ : List LSFormula) :
    SeqValidOn L Γ Δ ↔
      ∀ f ∈ L, ∀ (V : String → α → Prop) (ρ : ℕ → α), SeqSatisfies f.1 f.2 V ρ Γ Δ := Iff.rfl

/-- Validity of the root sequent `⇒ w : A` on frame class `L` implies modal validity `L ⊨ A`. -/
theorem valid_of_seqValidOn {α : Type u} {L : Set (Set α × (α → α → Prop))}
    {w : ℕ} {p : Form} (h : SeqValidOn L [] [.labelled w p]) : valid L p := by
  intro f hf V u hu
  have hsat := h f hf V (fun _ => u) (fun _ => hu)
    (fun _ hmem => False.elim (List.not_mem_nil hmem))
  rcases hsat with ⟨ψ, hmem, hψ⟩
  rw [List.mem_singleton] at hmem
  subst hmem
  exact hψ

/-! ## Section 1.8.1–1.8.2: Calculi `G3cp`, `G3K`, Modular `G3K*`, and `G3KGL` -/

/-- Labelled propositional sequent calculus `G3cp` (Table 1.5, extended with `topR` and
`iffL`/`iffR` for all of `Form`). -/
inductive G3cpDeriv : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3cpDeriv Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3cpDeriv Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3cpDeriv Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3cpDeriv Γ (.labelled w A :: Δ) → G3cpDeriv Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3cpDeriv (.labelled w A :: Γ) Δ → G3cpDeriv Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3cpDeriv (.labelled w A :: .labelled w B :: Γ) Δ → G3cpDeriv Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3cpDeriv Γ (.labelled w A :: Δ) → G3cpDeriv Γ (.labelled w B :: Δ) → G3cpDeriv Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3cpDeriv (.labelled w A :: Γ) Δ → G3cpDeriv (.labelled w B :: Γ) Δ → G3cpDeriv Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3cpDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3cpDeriv Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3cpDeriv Γ (.labelled w A :: Δ) → G3cpDeriv (.labelled w B :: Γ) Δ → G3cpDeriv Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3cpDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) → G3cpDeriv Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3cpDeriv (.labelled w A :: .labelled w B :: Γ) Δ →
      G3cpDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3cpDeriv Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3cpDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3cpDeriv (.labelled w B :: Γ) (.labelled w A :: Δ) → G3cpDeriv Γ Δ

/-- Negri's labelled sequent calculus `G3K` for minimal normal modal logic `K` (Table 1.6). -/
inductive G3KDeriv : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KDeriv Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KDeriv Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KDeriv Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KDeriv Γ (.labelled w A :: Δ) → G3KDeriv Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KDeriv (.labelled w A :: Γ) Δ → G3KDeriv Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KDeriv (.labelled w A :: .labelled w B :: Γ) Δ → G3KDeriv Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3KDeriv Γ (.labelled w A :: Δ) → G3KDeriv Γ (.labelled w B :: Δ) → G3KDeriv Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KDeriv (.labelled w A :: Γ) Δ → G3KDeriv (.labelled w B :: Γ) Δ → G3KDeriv Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KDeriv Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3KDeriv Γ (.labelled w A :: Δ) → G3KDeriv (.labelled w B :: Γ) Δ → G3KDeriv Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KDeriv Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3KDeriv (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KDeriv Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3KDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KDeriv (.labelled w B :: Γ) (.labelled w A :: Δ) → G3KDeriv Γ Δ
  | boxL (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KDeriv (.labelled x A :: Γ) Δ → G3KDeriv Γ Δ
  | boxR (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KDeriv (.rel w x :: Γ) (.labelled x A :: Δ) → G3KDeriv Γ Δ

/-- Geometric relational rules extending `G3K` to the modal cube (`Table 1.7`). -/
inductive G3Rule : Type where
  | ser
  | refl
  | trans
  | sym
  | eucl
  deriving DecidableEq, Repr

/-- Semantic frame condition associated with each geometric rule in `G3Rule`. -/
def G3Rule.FrameProp {α : Type u} (r : G3Rule) (f : Set α × (α → α → Prop)) : Prop :=
  match r with
  | .ser => IsSerialOn f.2 f.1
  | .refl => IsReflOn f.2 f.1
  | .trans => IsTransOn f.2 f.1
  | .sym => IsSymmOn f.2 f.1
  | .eucl => IsEuclOn f.2 f.1

@[simp] theorem G3Rule.frameProp_ser {α : Type u} (f : Set α × (α → α → Prop)) :
    G3Rule.ser.FrameProp f ↔ IsSerialOn f.2 f.1 := Iff.rfl
@[simp] theorem G3Rule.frameProp_refl {α : Type u} (f : Set α × (α → α → Prop)) :
    G3Rule.refl.FrameProp f ↔ IsReflOn f.2 f.1 := Iff.rfl
@[simp] theorem G3Rule.frameProp_trans {α : Type u} (f : Set α × (α → α → Prop)) :
    G3Rule.trans.FrameProp f ↔ IsTransOn f.2 f.1 := Iff.rfl
@[simp] theorem G3Rule.frameProp_sym {α : Type u} (f : Set α × (α → α → Prop)) :
    G3Rule.sym.FrameProp f ↔ IsSymmOn f.2 f.1 := Iff.rfl
@[simp] theorem G3Rule.frameProp_eucl {α : Type u} (f : Set α × (α → α → Prop)) :
    G3Rule.eucl.FrameProp f ↔ IsEuclOn f.2 f.1 := Iff.rfl

/-- Modular labelled sequent calculus `G3K*` parameterized by a set of active geometric rules
`rules : G3Rule → Prop` (Table 1.8). Note the eigenvariable freshness condition
`(y ≠ w ∧ ¬ occursInSeq y Γ Δ)` on `ser`. -/
inductive G3KExtDeriv (rules : G3Rule → Prop) : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KExtDeriv rules Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KExtDeriv rules Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KExtDeriv rules Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KExtDeriv rules Γ (.labelled w A :: Δ) → G3KExtDeriv rules Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KExtDeriv rules (.labelled w A :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KExtDeriv rules (.labelled w A :: .labelled w B :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3KExtDeriv rules Γ (.labelled w A :: Δ) →
      G3KExtDeriv rules Γ (.labelled w B :: Δ) → G3KExtDeriv rules Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KExtDeriv rules (.labelled w A :: Γ) Δ →
      G3KExtDeriv rules (.labelled w B :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KExtDeriv rules Γ (.labelled w A :: .labelled w B :: Δ) → G3KExtDeriv rules Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3KExtDeriv rules Γ (.labelled w A :: Δ) →
      G3KExtDeriv rules (.labelled w B :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KExtDeriv rules (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KExtDeriv rules Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3KExtDeriv rules (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KExtDeriv rules Γ (.labelled w A :: .labelled w B :: Δ) → G3KExtDeriv rules Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3KExtDeriv rules (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KExtDeriv rules (.labelled w B :: Γ) (.labelled w A :: Δ) → G3KExtDeriv rules Γ Δ
  | boxL (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KExtDeriv rules (.labelled x A :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | boxR (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KExtDeriv rules (.rel w x :: Γ) (.labelled x A :: Δ) → G3KExtDeriv rules Γ Δ
  | ser (w y : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .ser) (hne : y ≠ w) (hfresh : ¬ occursInSeq y Γ Δ) :
      G3KExtDeriv rules (.rel w y :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | refl (w : ℕ) {Γ Δ : List LSFormula} (hr : rules .refl) :
      G3KExtDeriv rules (.rel w w :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | trans (w x z : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .trans) (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) :
      G3KExtDeriv rules (.rel w z :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | sym (w x : ℕ) {Γ Δ : List LSFormula} (hr : rules .sym) (h1 : .rel w x ∈ Γ) :
      G3KExtDeriv rules (.rel x w :: Γ) Δ → G3KExtDeriv rules Γ Δ
  | eucl (w x y : ℕ) {Γ Δ : List LSFormula}
      (hr : rules .eucl) (h1 : .rel w x ∈ Γ) (h2 : .rel w y ∈ Γ) :
      G3KExtDeriv rules (.rel y x :: Γ) Δ → G3KExtDeriv rules Γ Δ

/-- Empty extra geometric rule set for minimal labelled calculus `G3K` (Table 1.8). -/
def G3KRules : G3Rule → Prop := fun r => r ∈ (∅ : Set G3Rule)
/-- Extra geometric rule set `{.ser}` for deontic calculus `G3KD` (Table 1.8). -/
def G3KDRules : G3Rule → Prop := fun r => r = .ser
/-- Extra geometric rule set `{.refl}` for reflexive calculus `G3KT` (Table 1.8). -/
def G3KTRules : G3Rule → Prop := fun r => r = .refl
/-- Extra geometric rule set `{.trans}` for transitive calculus `G3KK4` (Table 1.8). -/
def G3KK4Rules : G3Rule → Prop := fun r => r = .trans
/-- Extra geometric rule set `{.refl, .trans}` for `G3KS4` (Table 1.8). -/
def G3KS4Rules : G3Rule → Prop := fun r => r = .refl ∨ r = .trans
/-- Extra geometric rule set `{.refl, .sym}` for symmetric reflexive calculus `G3KB` (Table 1.8). -/
def G3KBRules : G3Rule → Prop := fun r => r = .refl ∨ r = .sym
/-- Extra geometric rule set `{.refl, .eucl}` for `G3KS5` (Table 1.8). -/
def G3KS5Rules : G3Rule → Prop := fun r => r = .refl ∨ r = .eucl

/-- Negri's labelled sequent calculus `G3KGL` for Gödel-Löb provability logic `GL` (§1.8.2.4),
with the sound `L□` rule (`x : A, w R x, w : □A, Γ ⇒ Δ`), `R□_Lob`, `Trans`, and `Irref`. -/
inductive G3KGLDeriv : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KGLDeriv Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KGLDeriv Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KGLDeriv Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KGLDeriv Γ (.labelled w A :: Δ) → G3KGLDeriv Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KGLDeriv (.labelled w A :: Γ) Δ → G3KGLDeriv Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KGLDeriv (.labelled w A :: .labelled w B :: Γ) Δ → G3KGLDeriv Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3KGLDeriv Γ (.labelled w A :: Δ) → G3KGLDeriv Γ (.labelled w B :: Δ) → G3KGLDeriv Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KGLDeriv (.labelled w A :: Γ) Δ → G3KGLDeriv (.labelled w B :: Γ) Δ → G3KGLDeriv Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KGLDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KGLDeriv Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3KGLDeriv Γ (.labelled w A :: Δ) → G3KGLDeriv (.labelled w B :: Γ) Δ → G3KGLDeriv Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KGLDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KGLDeriv Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3KGLDeriv (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KGLDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KGLDeriv Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3KGLDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KGLDeriv (.labelled w B :: Γ) (.labelled w A :: Δ) → G3KGLDeriv Γ Δ
  | boxL (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KGLDeriv (.labelled x A :: Γ) Δ → G3KGLDeriv Γ Δ
  | boxRLob (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KGLDeriv (.rel w x :: .labelled x (.box A) :: Γ) (.labelled x A :: Δ) → G3KGLDeriv Γ Δ
  | trans (w x z : ℕ) {Γ Δ : List LSFormula}
      (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) :
      G3KGLDeriv (.rel w z :: Γ) Δ → G3KGLDeriv Γ Δ
  | irref (w : ℕ) {Γ Δ : List LSFormula} (h : .rel w w ∈ Γ) : G3KGLDeriv Γ Δ

/-- Embedding of `G3cpDeriv` into `G3KDeriv`. -/
theorem G3cpDeriv.toG3K {Γ Δ : List LSFormula} (hd : G3cpDeriv Γ Δ) : G3KDeriv Γ Δ := by
  induction hd with
  | ax w a hL hR => exact .ax w a hL hR
  | botL w h => exact .botL w h
  | topR w h => exact .topR w h
  | negL w A h _ ih => exact .negL w A h ih
  | negR w A h _ ih => exact .negR w A h ih
  | andL w A B h _ ih => exact .andL w A B h ih
  | andR w A B h _ _ ih1 ih2 => exact .andR w A B h ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL w A B h ih1 ih2
  | orR w A B h _ ih => exact .orR w A B h ih
  | impL w A B h _ _ ih1 ih2 => exact .impL w A B h ih1 ih2
  | impR w A B h _ ih => exact .impR w A B h ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL w A B h ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR w A B h ih1 ih2

/-- Embedding of `G3KDeriv` into `G3KExtDeriv rules` for any rule set `rules`. -/
theorem G3KDeriv.toExt {rules : G3Rule → Prop} {Γ Δ : List LSFormula} (hd : G3KDeriv Γ Δ) :
    G3KExtDeriv rules Γ Δ := by
  induction hd with
  | ax w a hL hR => exact .ax w a hL hR
  | botL w h => exact .botL w h
  | topR w h => exact .topR w h
  | negL w A h _ ih => exact .negL w A h ih
  | negR w A h _ ih => exact .negR w A h ih
  | andL w A B h _ ih => exact .andL w A B h ih
  | andR w A B h _ _ ih1 ih2 => exact .andR w A B h ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL w A B h ih1 ih2
  | orR w A B h _ ih => exact .orR w A B h ih
  | impL w A B h _ _ ih1 ih2 => exact .impL w A B h ih1 ih2
  | impR w A B h _ ih => exact .impR w A B h ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL w A B h ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR w A B h ih1 ih2
  | boxL w x A hr hb _ ih => exact .boxL w x A hr hb ih
  | boxR w x A hmem hfresh _ ih => exact .boxR w x A hmem hfresh ih

/-- Monotonicity of `G3KExtDeriv` in the geometric rule predicate. -/
theorem G3KExtDeriv.mono {r₁ r₂ : G3Rule → Prop} (hsub : ∀ r, r₁ r → r₂ r)
    {Γ Δ : List LSFormula} (hd : G3KExtDeriv r₁ Γ Δ) : G3KExtDeriv r₂ Γ Δ := by
  induction hd with
  | ax w a hL hR => exact .ax w a hL hR
  | botL w h => exact .botL w h
  | topR w h => exact .topR w h
  | negL w A h _ ih => exact .negL w A h ih
  | negR w A h _ ih => exact .negR w A h ih
  | andL w A B h _ ih => exact .andL w A B h ih
  | andR w A B h _ _ ih1 ih2 => exact .andR w A B h ih1 ih2
  | orL w A B h _ _ ih1 ih2 => exact .orL w A B h ih1 ih2
  | orR w A B h _ ih => exact .orR w A B h ih
  | impL w A B h _ _ ih1 ih2 => exact .impL w A B h ih1 ih2
  | impR w A B h _ ih => exact .impR w A B h ih
  | iffL w A B h _ _ ih1 ih2 => exact .iffL w A B h ih1 ih2
  | iffR w A B h _ _ ih1 ih2 => exact .iffR w A B h ih1 ih2
  | boxL w x A hr hb _ ih => exact .boxL w x A hr hb ih
  | boxR w x A hmem hfresh _ ih => exact .boxR w x A hmem hfresh ih
  | ser w y hr hne hfresh _ ih => exact .ser w y (hsub .ser hr) hne hfresh ih
  | refl w hr _ ih => exact .refl w (hsub .refl hr) ih
  | trans w x z hr h1 h2 _ ih => exact .trans w x z (hsub .trans hr) h1 h2 ih
  | sym w x hr h1 _ ih => exact .sym w x (hsub .sym hr) h1 ih
  | eucl w x y hr h1 h2 _ ih => exact .eucl w x y (hsub .eucl hr) h1 h2 ih

/-! ## Soundness Theorems for `G3cp`, `G3K`, `G3K*`, and `G3KGL` -/

private theorem seq_holds_update {α : Type u} {W : Set α} {R : α → α → Prop}
    {V : String → α → Prop} {ρ : ℕ → α} {z : ℕ} {y : α} {Γ Δ : List LSFormula}
    (hfresh : ¬ occursInSeq z Γ Δ)
    (hΓ : ∀ φ ∈ Γ, φ.holds W R V ρ)
    (hΔ : ∀ ψ ∈ Δ, ¬ ψ.holds W R V ρ) :
    (∀ φ ∈ Γ, φ.holds W R V (Function.update ρ z y)) ∧
      (∀ ψ ∈ Δ, ¬ ψ.holds W R V (Function.update ρ z y)) := by
  refine ⟨fun φ hφ => ?_, fun ψ hψ => ?_⟩
  · have hn : ¬ φ.occurs z := fun hc => hfresh (Or.inl ⟨φ, hφ, hc⟩)
    exact (LSFormula.holds_update_of_not_occurs W R V ρ y hn).mpr (hΓ φ hφ)
  · have hn : ¬ ψ.occurs z := fun hc => hfresh (Or.inr ⟨ψ, hψ, hc⟩)
    exact mt (LSFormula.holds_update_of_not_occurs W R V ρ y hn).mp (hΔ ψ hψ)

/-- Soundness of `G3KExtDeriv rules` on frames validating every active rule in `rules`. -/
theorem G3KExtDeriv.sound {α : Type u} {rules : G3Rule → Prop}
    {Γ Δ : List LSFormula} (hd : G3KExtDeriv rules Γ Δ) :
    SeqValidOn {f : Set α × (α → α → Prop) | f ∈ FRAME ∧ ∀ r, rules r → r.FrameProp f}
      Γ Δ := by
  intro f ⟨_, hrules⟩ V ρ hW hΓ
  induction hd generalizing ρ with
  | ax w a hL hR =>
    exact ⟨.labelled w (.atom a), hR, hΓ (.labelled w (.atom a)) hL⟩
  | botL w h =>
    exact False.elim (hΓ (.labelled w .bot) h)
  | topR w h =>
    exact ⟨.labelled w .top, h, trivial⟩
  | negL w A h _ ih =>
    rcases ih ρ hW hΓ with ⟨ψ, hψ, hholds⟩
    rw [List.mem_cons] at hψ
    rcases hψ with rfl | hψ'
    · exact False.elim ((hΓ (.labelled w (.neg A)) h) hholds)
    · exact ⟨ψ, hψ', hholds⟩
  | negR w A h _ ih =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · exact ih ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ))
    · exact ⟨.labelled w (.neg A), h, hA⟩
  | andL w A B h _ ih =>
    have hAB : (LSFormula.labelled w (.and A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.and A B)) h
    simp only [LSFormula.holds_labelled, holds_and] at hAB
    refine ih ρ hW (fun φ hφ => ?_)
    simp only [List.mem_cons] at hφ
    rcases hφ with rfl | rfl | hφ'
    · exact hAB.1
    · exact hAB.2
    · exact hΓ φ hφ'
  | andR w A B h _ _ ih1 ih2 =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · exact ⟨.labelled w (.and A B), h, ⟨hA, hB⟩⟩
      · rcases ih2 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hB hholds)
        · exact ⟨ψ, hψ', hholds⟩
    · rcases ih1 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact False.elim (hA hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | orL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.or A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.or A B)) h
    simp only [LSFormula.holds_labelled, holds_or] at hAB
    rcases hAB with hA | hB
    · exact ih1 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ))
    · exact ih2 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hB) (hΓ φ))
  | orR w A B h _ ih =>
    rcases ih ρ hW hΓ with ⟨ψ, hψ, hholds⟩
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | rfl | hψ'
    · exact ⟨.labelled w (.or A B), h, Or.inl hholds⟩
    · exact ⟨.labelled w (.or A B), h, Or.inr hholds⟩
    · exact ⟨ψ, hψ', hholds⟩
  | impL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.imp A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.imp A B)) h
    simp only [LSFormula.holds_labelled, holds_imp] at hAB
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · exact ih2 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ (hAB hA)) (hΓ φ))
    · rcases ih1 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact False.elim (hA hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | impR w A B h _ ih =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · rcases ih ρ hW (fun φ hφ => by
          rw [List.mem_cons] at hφ
          exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact ⟨.labelled w (.imp A B), h, fun _ => hholds⟩
      · exact ⟨ψ, hψ', hholds⟩
    · exact ⟨.labelled w (.imp A B), h, fun h' => False.elim (hA h')⟩
  | iffL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.iff A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.iff A B)) h
    simp only [LSFormula.holds_labelled, holds_iff] at hAB
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · refine ih1 ρ hW (fun φ hφ => ?_)
      simp only [List.mem_cons] at hφ
      rcases hφ with rfl | rfl | hφ'
      · exact hA
      · exact hAB.mp hA
      · exact hΓ φ hφ'
    · have hB : ¬ (LSFormula.labelled w B).holds f.1 f.2 V ρ := fun hb => hA (hAB.mpr hb)
      rcases ih2 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      simp only [List.mem_cons] at hψ
      rcases hψ with rfl | rfl | hψ'
      · exact False.elim (hA hholds)
      · exact False.elim (hB hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | iffR w A B h _ _ ih1 ih2 =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · exact ⟨.labelled w (.iff A B), h, iff_of_true hA hB⟩
      · rcases ih1 ρ hW (fun φ hφ => by
            rw [List.mem_cons] at hφ
            exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hB hholds)
        · exact ⟨ψ, hψ', hholds⟩
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · rcases ih2 ρ hW (fun φ hφ => by
            rw [List.mem_cons] at hφ
            exact hφ.elim (fun heq => heq ▸ hB) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hA hholds)
        · exact ⟨ψ, hψ', hholds⟩
      · exact ⟨.labelled w (.iff A B), h, iff_of_false hA hB⟩
  | boxL w x A hr hb _ ih =>
    have hrel : f.2 (ρ w) (ρ x) := hΓ (.rel w x) hr
    have hbox : ∀ y ∈ f.1, f.2 (ρ w) y → holds f.1 f.2 V A y := hΓ (.labelled w (.box A)) hb
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸ (hbox (ρ x) (hW x) hrel)) (hΓ φ))
  | boxR w x A hmem hfresh _ ih =>
    by_contra hnone
    push Not at hnone
    have hnot_box : ¬ holds f.1 f.2 V (.box A) (ρ w) := hnone (.labelled w (.box A)) hmem
    simp only [holds_box, not_forall] at hnot_box
    rcases hnot_box with ⟨y, hyW, hry, hnAy⟩
    let ρ' := Function.update ρ x y
    have hW' : ∀ n, ρ' n ∈ f.1 := fun n => by
      by_cases hn : n = x
      · subst hn; simp only [ρ', Function.update_self]; exact hyW
      · simp only [ρ', Function.update_of_ne hn]; exact hW n
    obtain ⟨hΓ', hΔ'⟩ := seq_holds_update hfresh hΓ hnone
    have hxw : x ≠ w := fun heq => hfresh (Or.inr ⟨.labelled w (.box A), hmem, heq⟩)
    have hrel' : (LSFormula.rel w x).holds f.1 f.2 V ρ' := by
      simp only [LSFormula.holds_rel, ρ', Function.update_of_ne hxw.symm, Function.update_self]
      exact hry
    rcases ih ρ' hW' (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hrel') (hΓ' φ)) with ⟨ψ, hψ, hholds⟩
    rw [List.mem_cons] at hψ
    rcases hψ with rfl | hψ'
    · simp only [LSFormula.holds_labelled, ρ', Function.update_self] at hholds
      exact hnAy hholds
    · exact hΔ' ψ hψ' hholds
  | ser w y hr hne hfresh _ ih =>
    by_contra hnone
    push Not at hnone
    have hser : IsSerialOn f.2 f.1 := hrules .ser hr
    obtain ⟨u, huW, hwu⟩ := hser.2 (ρ w) (hW w)
    let ρ' := Function.update ρ y u
    have hW' : ∀ n, ρ' n ∈ f.1 := fun n => by
      by_cases hn : n = y
      · subst hn; simp only [ρ', Function.update_self]; exact huW
      · simp only [ρ', Function.update_of_ne hn]; exact hW n
    obtain ⟨hΓ', hΔ'⟩ := seq_holds_update hfresh hΓ hnone
    have hrel' : (LSFormula.rel w y).holds f.1 f.2 V ρ' := by
      simp only [LSFormula.holds_rel, ρ', Function.update_of_ne hne.symm, Function.update_self]
      exact hwu
    rcases ih ρ' hW' (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hrel') (hΓ' φ)) with ⟨ψ, hψ, hholds⟩
    exact hΔ' ψ hψ hholds
  | refl w hr _ ih =>
    have hrefl : IsReflOn f.2 f.1 := hrules .refl hr
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸ (hrefl.2 (ρ w) (hW w))) (hΓ φ))
  | trans w x z hr h1 h2 _ ih =>
    have htrans : IsTransOn f.2 f.1 := hrules .trans hr
    have hr1 : f.2 (ρ w) (ρ x) := hΓ (.rel w x) h1
    have hr2 : f.2 (ρ x) (ρ z) := hΓ (.rel x z) h2
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸
        (htrans.2 (ρ w) (hW w) (ρ x) (hW x) (ρ z) (hW z) hr1 hr2)) (hΓ φ))
  | sym w x hr h1 _ ih =>
    have hsym : IsSymmOn f.2 f.1 := hrules .sym hr
    have hr1 : f.2 (ρ w) (ρ x) := hΓ (.rel w x) h1
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸ (hsym.2 (ρ w) (hW w) (ρ x) (hW x) hr1)) (hΓ φ))
  | eucl w x y hr h1 h2 _ ih =>
    have heucl : IsEuclOn f.2 f.1 := hrules .eucl hr
    have hr1 : f.2 (ρ w) (ρ x) := hΓ (.rel w x) h1
    have hr2 : f.2 (ρ w) (ρ y) := hΓ (.rel w y) h2
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸
        (heucl.2 (ρ w) (hW w) (ρ y) (hW y) (ρ x) (hW x) hr2 hr1)) (hΓ φ))

/-- Soundness of `G3KDeriv` w.r.t. all Kripke frames `FRAME`. -/
theorem G3KDeriv.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KDeriv Γ Δ) :
    SeqValidOn (FRAME : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  exact G3KExtDeriv.sound (rules := G3KRules) hd.toExt f
    ⟨hf, fun _ hr => absurd hr (Set.notMem_empty _)⟩

/-- Soundness of `G3cpDeriv` w.r.t. all Kripke frames `FRAME`. -/
theorem G3cpDeriv.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3cpDeriv Γ Δ) :
    SeqValidOn (FRAME : Set (Set α × (α → α → Prop))) Γ Δ :=
  hd.toG3K.sound

/-- System-specific soundness theorems for `G3KD` through `G3KS5`. -/
theorem G3KDRules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KDRules Γ Δ) :
    SeqValidOn (SER : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  cases hr
  exact hf.2

theorem G3KTRules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KTRules Γ Δ) :
    SeqValidOn (REFL : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  cases hr
  exact hf.2

theorem G3KK4Rules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KK4Rules Γ Δ) :
    SeqValidOn (TRANS : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  cases hr
  exact hf.2

theorem G3KS4Rules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KS4Rules Γ Δ) :
    SeqValidOn (S4Frame : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  rcases hr with rfl | rfl
  · exact hf.2.1
  · exact hf.2.2

theorem G3KBRules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KBRules Γ Δ) :
    SeqValidOn (BFrame : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  rcases hr with rfl | rfl
  · exact hf.2.1
  · exact hf.2.2

theorem G3KS5Rules.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KExtDeriv G3KS5Rules Γ Δ) :
    SeqValidOn (S5Frame : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  refine G3KExtDeriv.sound hd f ⟨hf.1, fun r hr => ?_⟩
  rcases hr with rfl | rfl
  · exact hf.2.1
  · exact hf.2.2

/-- Soundness of `G3KGLDeriv` w.r.t. `TRANSNT` (transitive converse well-founded frames,
and hence `ITF`, §1.8.2.4). -/
theorem G3KGLDeriv.sound {α : Type u} {Γ Δ : List LSFormula} (hd : G3KGLDeriv Γ Δ) :
    SeqValidOn (TRANSNT : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f ⟨hframe, htrans, hno⟩ V ρ hW hΓ
  have hcwf : IsConverseWellFoundedOn f.2 f.1 :=
    (isConverseWellFoundedOn_iff_hasNoInfiniteChainOn f.2 f.1).mpr hno
  induction hd generalizing ρ with
  | ax w a hL hR =>
    exact ⟨.labelled w (.atom a), hR, hΓ (.labelled w (.atom a)) hL⟩
  | botL w h =>
    exact False.elim (hΓ (.labelled w .bot) h)
  | topR w h =>
    exact ⟨.labelled w .top, h, trivial⟩
  | negL w A h _ ih =>
    rcases ih ρ hW hΓ with ⟨ψ, hψ, hholds⟩
    rw [List.mem_cons] at hψ
    rcases hψ with rfl | hψ'
    · exact False.elim ((hΓ (.labelled w (.neg A)) h) hholds)
    · exact ⟨ψ, hψ', hholds⟩
  | negR w A h _ ih =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · exact ih ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ))
    · exact ⟨.labelled w (.neg A), h, hA⟩
  | andL w A B h _ ih =>
    have hAB : (LSFormula.labelled w (.and A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.and A B)) h
    simp only [LSFormula.holds_labelled, holds_and] at hAB
    refine ih ρ hW (fun φ hφ => ?_)
    simp only [List.mem_cons] at hφ
    rcases hφ with rfl | rfl | hφ'
    · exact hAB.1
    · exact hAB.2
    · exact hΓ φ hφ'
  | andR w A B h _ _ ih1 ih2 =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · exact ⟨.labelled w (.and A B), h, ⟨hA, hB⟩⟩
      · rcases ih2 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hB hholds)
        · exact ⟨ψ, hψ', hholds⟩
    · rcases ih1 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact False.elim (hA hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | orL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.or A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.or A B)) h
    simp only [LSFormula.holds_labelled, holds_or] at hAB
    rcases hAB with hA | hB
    · exact ih1 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ))
    · exact ih2 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ hB) (hΓ φ))
  | orR w A B h _ ih =>
    rcases ih ρ hW hΓ with ⟨ψ, hψ, hholds⟩
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | rfl | hψ'
    · exact ⟨.labelled w (.or A B), h, Or.inl hholds⟩
    · exact ⟨.labelled w (.or A B), h, Or.inr hholds⟩
    · exact ⟨ψ, hψ', hholds⟩
  | impL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.imp A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.imp A B)) h
    simp only [LSFormula.holds_labelled, holds_imp] at hAB
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · exact ih2 ρ hW (fun φ hφ => by
        rw [List.mem_cons] at hφ
        exact hφ.elim (fun heq => heq ▸ (hAB hA)) (hΓ φ))
    · rcases ih1 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact False.elim (hA hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | impR w A B h _ ih =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · rcases ih ρ hW (fun φ hφ => by
          rw [List.mem_cons] at hφ
          exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
      rw [List.mem_cons] at hψ
      rcases hψ with rfl | hψ'
      · exact ⟨.labelled w (.imp A B), h, fun _ => hholds⟩
      · exact ⟨ψ, hψ', hholds⟩
    · exact ⟨.labelled w (.imp A B), h, fun h' => False.elim (hA h')⟩
  | iffL w A B h _ _ ih1 ih2 =>
    have hAB : (LSFormula.labelled w (.iff A B)).holds f.1 f.2 V ρ :=
      hΓ (.labelled w (.iff A B)) h
    simp only [LSFormula.holds_labelled, holds_iff] at hAB
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · refine ih1 ρ hW (fun φ hφ => ?_)
      simp only [List.mem_cons] at hφ
      rcases hφ with rfl | rfl | hφ'
      · exact hA
      · exact hAB.mp hA
      · exact hΓ φ hφ'
    · have hB : ¬ (LSFormula.labelled w B).holds f.1 f.2 V ρ := fun hb => hA (hAB.mpr hb)
      rcases ih2 ρ hW hΓ with ⟨ψ, hψ, hholds⟩
      simp only [List.mem_cons] at hψ
      rcases hψ with rfl | rfl | hψ'
      · exact False.elim (hA hholds)
      · exact False.elim (hB hholds)
      · exact ⟨ψ, hψ', hholds⟩
  | iffR w A B h _ _ ih1 ih2 =>
    by_cases hA : (LSFormula.labelled w A).holds f.1 f.2 V ρ
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · exact ⟨.labelled w (.iff A B), h, iff_of_true hA hB⟩
      · rcases ih1 ρ hW (fun φ hφ => by
            rw [List.mem_cons] at hφ
            exact hφ.elim (fun heq => heq ▸ hA) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hB hholds)
        · exact ⟨ψ, hψ', hholds⟩
    · by_cases hB : (LSFormula.labelled w B).holds f.1 f.2 V ρ
      · rcases ih2 ρ hW (fun φ hφ => by
            rw [List.mem_cons] at hφ
            exact hφ.elim (fun heq => heq ▸ hB) (hΓ φ)) with ⟨ψ, hψ, hholds⟩
        rw [List.mem_cons] at hψ
        rcases hψ with rfl | hψ'
        · exact False.elim (hA hholds)
        · exact ⟨ψ, hψ', hholds⟩
      · exact ⟨.labelled w (.iff A B), h, iff_of_false hA hB⟩
  | boxL w x A hr hb _ ih =>
    have hrel : f.2 (ρ w) (ρ x) := hΓ (.rel w x) hr
    have hbox : ∀ y ∈ f.1, f.2 (ρ w) y → holds f.1 f.2 V A y := hΓ (.labelled w (.box A)) hb
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸ (hbox (ρ x) (hW x) hrel)) (hΓ φ))
  | boxRLob w x A hmem hfresh _ ih =>
    by_contra hnone
    push Not at hnone
    have hnot_box : ¬ holds f.1 f.2 V (.box A) (ρ w) := hnone (.labelled w (.box A)) hmem
    simp only [holds_box, not_forall] at hnot_box
    rcases hnot_box with ⟨y, hyW, hry, hnAy⟩
    let S : Set α := {u ∈ f.1 | f.2 (ρ w) u ∧ ¬ holds f.1 f.2 V A u}
    have hSW : S ⊆ f.1 := fun _ hu => hu.1
    have hSne : S.Nonempty := ⟨y, hyW, hry, hnAy⟩
    obtain ⟨y₀, hy₀S, hy₀max⟩ := hcwf S hSW hSne
    rcases hy₀S with ⟨hy₀W, hry₀, hnAy₀⟩
    have hbox_y₀ : holds f.1 f.2 V (.box A) y₀ := by
      intro z hzW hzrel
      by_contra hnAz
      exact hy₀max z ⟨hzW, htrans.2 (ρ w) (hW w) y₀ hy₀W z hzW hry₀ hzrel, hnAz⟩ hzrel
    let ρ' := Function.update ρ x y₀
    have hW' : ∀ n, ρ' n ∈ f.1 := fun n => by
      by_cases hn : n = x
      · subst hn; simp only [ρ', Function.update_self]; exact hy₀W
      · simp only [ρ', Function.update_of_ne hn]; exact hW n
    obtain ⟨hΓ', hΔ'⟩ := seq_holds_update hfresh hΓ hnone
    have hxw : x ≠ w := fun heq => hfresh (Or.inr ⟨.labelled w (.box A), hmem, heq⟩)
    have hrel' : (LSFormula.rel w x).holds f.1 f.2 V ρ' := by
      simp only [LSFormula.holds_rel, ρ', Function.update_of_ne hxw.symm, Function.update_self]
      exact hry₀
    have hbox' : (LSFormula.labelled x (.box A)).holds f.1 f.2 V ρ' := by
      simp only [LSFormula.holds_labelled, ρ', Function.update_self]
      exact hbox_y₀
    rcases ih ρ' hW' (fun φ hφ => by
        simp only [List.mem_cons] at hφ
        rcases hφ with rfl | rfl | hφ'
        · exact hrel'
        · exact hbox'
        · exact hΓ' φ hφ') with ⟨ψ, hψ, hholds⟩
    rw [List.mem_cons] at hψ
    rcases hψ with rfl | hψ'
    · simp only [LSFormula.holds_labelled, ρ', Function.update_self] at hholds
      exact hnAy₀ hholds
    · exact hΔ' ψ hψ' hholds
  | trans w x z h1 h2 _ ih =>
    have hr1 : f.2 (ρ w) (ρ x) := hΓ (.rel w x) h1
    have hr2 : f.2 (ρ x) (ρ z) := hΓ (.rel x z) h2
    exact ih ρ hW (fun φ hφ => by
      rw [List.mem_cons] at hφ
      exact hφ.elim (fun heq => heq ▸
        (htrans.2 (ρ w) (hW w) (ρ x) (hW x) (ρ z) (hW z) hr1 hr2)) (hΓ φ))
  | irref w h =>
    have hirrefl := isIrreflOn_of_isConverseWellFoundedOn hframe.2 hcwf
    exact False.elim (hirrefl.2 (ρ w) (hW w) (hΓ (.rel w w) h))

/-- Soundness of `G3KGLDeriv` w.r.t. finite irreflexive transitive frames `ITF`. -/
theorem G3KGLDeriv.sound_ITF {α : Type u} {Γ Δ : List LSFormula} (hd : G3KGLDeriv Γ Δ) :
    SeqValidOn (ITF : Set (Set α × (α → α → Prop))) Γ Δ := by
  intro f hf
  have hf' : f ∈ (TRANSNT : Set (Set α × (α → α → Prop))) := by
    rw [← FINITE_EQ_ITF_TRANSNT] at hf
    exact hf.1
  exact G3KGLDeriv.sound hd f hf'

/-! ## Canonical `PaperLib` `G3Deriv` Bridge and Printed `G3KGL L□` Counterexample -/

/-- Translation from `PaperLib`'s `PropForm String` into HOLMS `Form`. -/
def formOfPropForm : PropForm String → Form
  | .var a => .atom a
  | .bot => .bot
  | .imp p q => .imp (formOfPropForm p) (formOfPropForm q)

@[simp] theorem formOfPropForm_var (a : String) : formOfPropForm (.var a) = .atom a := rfl
@[simp] theorem formOfPropForm_bot : formOfPropForm .bot = .bot := rfl
@[simp] theorem formOfPropForm_imp (p q : PropForm String) :
    formOfPropForm (.imp p q) = .imp (formOfPropForm p) (formOfPropForm q) := rfl

/-- Lifts a propositional `G3` derivation (`PaperLib.Logic.ProofTheory.SequentCalculus.Defs`)
to a single-world `G3cpDeriv` derivation at label `w`. -/
theorem g3cpDeriv_of_paperLib_g3Deriv {w : ℕ} {Γ Δ : List (PropForm String)}
    (hd : G3Deriv Γ Δ) :
    G3cpDeriv (Γ.map (fun p => LSFormula.labelled w (formOfPropForm p)))
      (Δ.map (fun p => LSFormula.labelled w (formOfPropForm p))) := by
  induction hd with
  | ax a hL hR =>
    exact .ax w a (List.mem_map.mpr ⟨.var a, hL, rfl⟩)
      (List.mem_map.mpr ⟨.var a, hR, rfl⟩)
  | botL h =>
    exact .botL w (List.mem_map.mpr ⟨.bot, h, rfl⟩)
  | impL φ ψ h _ _ ih1 ih2 =>
    exact .impL w (formOfPropForm φ) (formOfPropForm ψ)
      (List.mem_map.mpr ⟨.imp φ ψ, h, rfl⟩) ih1 ih2
  | impR φ ψ h _ ih =>
    exact .impR w (formOfPropForm φ) (formOfPropForm ψ)
      (List.mem_map.mpr ⟨.imp φ ψ, h, rfl⟩) ih

/-- Exact bridge from `PropForm.G3Proves` in `PaperLib` to `G3cpDeriv`. -/
theorem g3cpDeriv_of_paperLib_g3Proves {w : ℕ} {Γ Δ : List (PropForm String)}
    (hp : PropForm.G3Proves Γ Δ) :
    G3cpDeriv (Γ.map (fun p => LSFormula.labelled w (formOfPropForm p)))
      (Δ.map (fun p => LSFormula.labelled w (formOfPropForm p))) := by
  rcases hp with ⟨d⟩
  exact g3cpDeriv_of_paperLib_g3Deriv d

/-- Full printed calculus `G3KGL` from `chapters/Modal-Logic.tex`, identical to `G3KGLDeriv` except
that `L□` is replaced by the printed rule `badBoxL` whose premise adds `w : A` and `x : □A` instead
of `x : A` and `w : □A`. -/
inductive G3KGLBadDeriv : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KGLBadDeriv Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KGLBadDeriv Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KGLBadDeriv Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KGLBadDeriv Γ (.labelled w A :: Δ) → G3KGLBadDeriv Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KGLBadDeriv (.labelled w A :: Γ) Δ → G3KGLBadDeriv Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KGLBadDeriv (.labelled w A :: .labelled w B :: Γ) Δ → G3KGLBadDeriv Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3KGLBadDeriv Γ (.labelled w A :: Δ) → G3KGLBadDeriv Γ (.labelled w B :: Δ) →
      G3KGLBadDeriv Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KGLBadDeriv (.labelled w A :: Γ) Δ → G3KGLBadDeriv (.labelled w B :: Γ) Δ →
      G3KGLBadDeriv Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KGLBadDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KGLBadDeriv Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3KGLBadDeriv Γ (.labelled w A :: Δ) → G3KGLBadDeriv (.labelled w B :: Γ) Δ →
      G3KGLBadDeriv Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KGLBadDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KGLBadDeriv Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3KGLBadDeriv (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KGLBadDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KGLBadDeriv Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3KGLBadDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KGLBadDeriv (.labelled w B :: Γ) (.labelled w A :: Δ) → G3KGLBadDeriv Γ Δ
  | badBoxL (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KGLBadDeriv (.labelled w A :: .labelled x (.box A) :: Γ) Δ → G3KGLBadDeriv Γ Δ
  | boxRLob (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KGLBadDeriv (.rel w x :: .labelled x (.box A) :: Γ) (.labelled x A :: Δ) →
      G3KGLBadDeriv Γ Δ
  | trans (w x z : ℕ) {Γ Δ : List LSFormula}
      (h1 : .rel w x ∈ Γ) (h2 : .rel x z ∈ Γ) :
      G3KGLBadDeriv (.rel w z :: Γ) Δ → G3KGLBadDeriv Γ Δ
  | irref (w : ℕ) {Γ Δ : List LSFormula} (h : .rel w w ∈ Γ) : G3KGLBadDeriv Γ Δ

/-- **Counterexample to the printed `L□` rule in `G3KGL`** (`chapters/Modal-Logic.tex`):
the closed modal formula `□a → (a ∨ □⊥)` is derivable in `G3KGLBadDeriv`, yet fails on
the two-world irreflexive transitive frame `W = {0, 1}`, `R = {(0, 1)}`, `V "a" = {1}` in `ITF`. -/
theorem g3kgl_printed_lbox_unsound :
    let φ : Form := .imp (.box (.atom "a")) (.or (.atom "a") (.box .bot))
    G3KGLBadDeriv [] [.labelled 0 φ] ∧
      ¬ valid (ITF : Set (Set ℕ × (ℕ → ℕ → Prop))) φ := by
  intro φ
  constructor
  · apply G3KGLBadDeriv.impR 0 (.box (.atom "a")) (.or (.atom "a") (.box .bot)) List.mem_cons_self
    apply G3KGLBadDeriv.orR 0 (.atom "a") (.box .bot) List.mem_cons_self
    refine G3KGLBadDeriv.boxRLob 0 1 .bot (by simp) (by simp) ?_
    refine G3KGLBadDeriv.badBoxL 0 1 (.atom "a") (by simp) (by simp) ?_
    exact G3KGLBadDeriv.ax 0 "a" (by simp) (by simp)
  · intro hval
    let W : Set ℕ := {0, 1}
    let R : ℕ → ℕ → Prop := fun x y => x = 0 ∧ y = 1
    have hITF : (W, R) ∈ (ITF : Set (Set ℕ × (ℕ → ℕ → Prop))) := by
      refine ⟨⟨⟨⟨0, by simp [W]⟩, by rintro x y ⟨rfl, rfl⟩; simp [W]⟩,
        Set.Finite.insert 0 (Set.finite_singleton 1)⟩,
        ⟨by rintro x y ⟨rfl, rfl⟩; simp [W], by rintro x _ ⟨h0, h1⟩; omega⟩,
        ⟨by rintro x y ⟨rfl, rfl⟩; simp [W], by
          rintro x _ y _ z _ ⟨rfl, rfl⟩ ⟨hy, _⟩; exact absurd hy (by decide)⟩⟩
    have hholds := hval (W, R) hITF (fun _ u => u = 1) 0 (by simp [W])
    simp only [φ, holds_imp, holds_box, holds_or, holds_atom, holds_bot] at hholds
    have hbox : ∀ w' ∈ W, R 0 w' → w' = 1 := by
      rintro w' _ ⟨_, rfl⟩
      rfl
    rcases hholds hbox with h0 | h1
    · exact absurd h0 (by decide)
    · exact h1 1 (by simp [W]) ⟨rfl, rfl⟩

/-- Full printed calculus `G3KD` (`G3K` + `Ser` from `Table~\ref{tab:corresponding-rules}` in
`chapters/Modal-Logic.tex`), containing all rules of `G3KDeriv` together with the unrestricted
`badSer` rule omitting both the eigenvariable freshness condition `¬ occursInSeq y Γ Δ` and the
distinctness condition `y ≠ w`. -/
inductive G3KDBadDeriv : List LSFormula → List LSFormula → Prop where
  | ax (w : ℕ) (a : String) {Γ Δ : List LSFormula}
      (hL : .labelled w (.atom a) ∈ Γ) (hR : .labelled w (.atom a) ∈ Δ) : G3KDBadDeriv Γ Δ
  | botL (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .bot ∈ Γ) : G3KDBadDeriv Γ Δ
  | topR (w : ℕ) {Γ Δ : List LSFormula} (h : .labelled w .top ∈ Δ) : G3KDBadDeriv Γ Δ
  | negL (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Γ) :
      G3KDBadDeriv Γ (.labelled w A :: Δ) → G3KDBadDeriv Γ Δ
  | negR (w : ℕ) (A : Form) {Γ Δ : List LSFormula} (h : .labelled w (.neg A) ∈ Δ) :
      G3KDBadDeriv (.labelled w A :: Γ) Δ → G3KDBadDeriv Γ Δ
  | andL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Γ) :
      G3KDBadDeriv (.labelled w A :: .labelled w B :: Γ) Δ → G3KDBadDeriv Γ Δ
  | andR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.and A B) ∈ Δ) :
      G3KDBadDeriv Γ (.labelled w A :: Δ) → G3KDBadDeriv Γ (.labelled w B :: Δ) →
      G3KDBadDeriv Γ Δ
  | orL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Γ) :
      G3KDBadDeriv (.labelled w A :: Γ) Δ → G3KDBadDeriv (.labelled w B :: Γ) Δ →
      G3KDBadDeriv Γ Δ
  | orR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.or A B) ∈ Δ) :
      G3KDBadDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KDBadDeriv Γ Δ
  | impL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Γ) :
      G3KDBadDeriv Γ (.labelled w A :: Δ) → G3KDBadDeriv (.labelled w B :: Γ) Δ →
      G3KDBadDeriv Γ Δ
  | impR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.imp A B) ∈ Δ) :
      G3KDBadDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) → G3KDBadDeriv Γ Δ
  | iffL (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Γ) :
      G3KDBadDeriv (.labelled w A :: .labelled w B :: Γ) Δ →
      G3KDBadDeriv Γ (.labelled w A :: .labelled w B :: Δ) → G3KDBadDeriv Γ Δ
  | iffR (w : ℕ) (A B : Form) {Γ Δ : List LSFormula} (h : .labelled w (.iff A B) ∈ Δ) :
      G3KDBadDeriv (.labelled w A :: Γ) (.labelled w B :: Δ) →
      G3KDBadDeriv (.labelled w B :: Γ) (.labelled w A :: Δ) → G3KDBadDeriv Γ Δ
  | boxL (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hr : .rel w x ∈ Γ) (hb : .labelled w (.box A) ∈ Γ) :
      G3KDBadDeriv (.labelled x A :: Γ) Δ → G3KDBadDeriv Γ Δ
  | boxR (w x : ℕ) (A : Form) {Γ Δ : List LSFormula}
      (hmem : .labelled w (.box A) ∈ Δ) (hfresh : ¬ occursInSeq x Γ Δ) :
      G3KDBadDeriv (.rel w x :: Γ) (.labelled x A :: Δ) → G3KDBadDeriv Γ Δ
  | badSer (w y : ℕ) {Γ Δ : List LSFormula} :
      G3KDBadDeriv (.rel w y :: Γ) Δ → G3KDBadDeriv Γ Δ

/-- **Counterexample to the unrestricted printed `Ser` rule in `G3KD`**
(`Table~\ref{tab:corresponding-rules}` in `chapters/Modal-Logic.tex`): omitting the eigenvariable
freshness and distinctness conditions on `Ser` makes the reflexivity schema `□a → a` derivable in
`G3KDBadDeriv`, even though `□a → a` fails on the two-world serial frame `W = {0, 1}`,
`R = {(0, 1), (1, 0)}` with `V "a" = {1}` in `SER`. -/
theorem g3kd_printed_ser_unsound :
    let φ : Form := .imp (.box (.atom "a")) (.atom "a")
    G3KDBadDeriv [] [.labelled 0 φ] ∧
      ¬ valid (SER : Set (Set ℕ × (ℕ → ℕ → Prop))) φ := by
  intro φ
  constructor
  · apply G3KDBadDeriv.impR 0 (.box (.atom "a")) (.atom "a") List.mem_cons_self
    apply G3KDBadDeriv.badSer 0 0
    apply G3KDBadDeriv.boxL 0 0 (.atom "a") List.mem_cons_self (by simp)
    exact G3KDBadDeriv.ax 0 "a" List.mem_cons_self List.mem_cons_self
  · intro hval
    let W : Set ℕ := {0, 1}
    let R : ℕ → ℕ → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    have hbin : IsBinaryRelOn R W := by
      rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [W]
    have hSER : (W, R) ∈ (SER : Set (Set ℕ × (ℕ → ℕ → Prop))) := by
      refine ⟨⟨⟨0, by simp [W]⟩, hbin⟩, ⟨hbin, fun x hx => ?_⟩⟩
      simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, by simp [W], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, by simp [W], Or.inr ⟨rfl, rfl⟩⟩
    have hholds := hval (W, R) hSER (fun _ u => u = 1) 0 (by simp [W])
    simp only [φ, holds_imp, holds_box, holds_atom] at hholds
    have hbox : ∀ y ∈ W, R 0 y → y = 1 := by
      rintro y _ (⟨_, rfl⟩ | ⟨h01, _⟩)
      · rfl
      · omega
    exact absurd (hholds hbox) (by decide)

end Papers.arxiv_2506_10048

end
