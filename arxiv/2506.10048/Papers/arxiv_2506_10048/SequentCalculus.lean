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

public import Papers.arxiv_2506_10048.SequentCalculusStructural
public import Papers.arxiv_2506_10048.SoundnessAndCube
import Mathlib.Tactic.Tauto

/-!
# HOLMS Sequent Derivations, Admissible `RN`, Goal-Stack Rules, and Countermodels

This module formalizes the proof-theoretic derivations, admissible rules, shallow goal-stack
machinery, and finite countermodel examples from Sections 1.8 and 4.6 (Figures 1.3 and 4.1–4.2,
Listings 4.26–4.32) of Antonella Bilotta, *"Growing a Modular Framework for Modal Systems- HOLMS:
a HOL Light Library"* (`arXiv:2506.10048v1`):

* **General Identity & Admissibility of Necessitation (`RN`, §1.8.2.2)**:
  `g3K_ax_general`, `g3KExt_ax_general`, `g3KGL_ax_general`, and syntactic `RN` admissibility
  (`g3K_rn_admissible`, `g3KExt_rn_admissible`, `g3KGL_rn_admissible`).
* **Modal Derivations (`fig:G3K-prove-k`, `D..GL`, `fig:enter-label`)**:
  derivations of `K`, `D`, `T`, `4`, `B`, `5`, `GL`, and `□(□A → ◇A)` in `G3KT`, together with
  their validity corollaries via `valid_of_seqValidOn`.
* **Goal-Stack Shallow Embedding (§4.6.2) & `fig:countermodel-GL` (§4.6.1)**:
  HOLMS normal-form unfoldings (`HOLDS_NNFC_*`), goal-stack modal rules (`goalstack_refl`,
  `goalstack_boxr1/2`, `goalstack_boxr1_mem/2_mem`, `goalstack_boxl1/2`,
  `goalstack_boxrLob1/2`), and the finite relational countermodels for `□(□a → ◇a)` in `K` and
  `GL` in `T`.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## General Identity and Syntactic Admissibility of Necessitation (`RN`) -/

/-- General identity axiom `w : A, Γ ⇒ Δ, w : A` is derivable in `G3KDeriv` for every formula
`A : Form` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem g3K_ax_general (A : Form) (w : ℕ) {Γ Δ : List LSFormula}
    (hL : .labelled w A ∈ Γ) (hR : .labelled w A ∈ Δ) : G3KDeriv Γ Δ := by
  induction A generalizing w Γ Δ with
  | bot => exact .botL w hL
  | top => exact .topR w hR
  | atom a => exact .ax w a hL hR
  | neg B ih =>
    apply G3KDeriv.negL w B hL
    apply G3KDeriv.negR w B (List.mem_cons_of_mem _ hR)
    exact ih w List.mem_cons_self List.mem_cons_self
  | and B C ihB ihC =>
    apply G3KDeriv.andL w B C hL
    apply G3KDeriv.andR w B C hR
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | or B C ihB ihC =>
    apply G3KDeriv.orR w B C hR
    apply G3KDeriv.orL w B C hL
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | imp B C ihB ihC =>
    apply G3KDeriv.impR w B C hR
    apply G3KDeriv.impL w B C (List.mem_cons_of_mem _ hL)
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w List.mem_cons_self List.mem_cons_self
  | iff B C ihB ihC =>
    apply G3KDeriv.iffR w B C hR
    · apply G3KDeriv.iffL w B C (List.mem_cons_of_mem _ hL)
      · exact ihC w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      · exact ihB w List.mem_cons_self List.mem_cons_self
    · apply G3KDeriv.iffL w B C (List.mem_cons_of_mem _ hL)
      · exact ihB w List.mem_cons_self List.mem_cons_self
      · exact ihC w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | box B ih =>
    let x := freshLabel Γ Δ
    apply G3KDeriv.boxR w x B hR (not_occurs_of_le_fresh Γ Δ (le_refl _))
    apply G3KDeriv.boxL w x B List.mem_cons_self (List.mem_cons_of_mem _ hL)
    exact ih x List.mem_cons_self List.mem_cons_self

/-- General identity `w : A, Γ ⇒ Δ, w : A` in `G3KExtDeriv`. -/
theorem g3KExt_ax_general {rules : G3Rule → Prop} (A : Form) (w : ℕ) {Γ Δ : List LSFormula}
    (hL : .labelled w A ∈ Γ) (hR : .labelled w A ∈ Δ) : G3KExtDeriv rules Γ Δ :=
  (g3K_ax_general A w hL hR).toExt

/-- General identity `w : A, Γ ⇒ Δ, w : A` in `G3KGLDeriv`. -/
theorem g3KGL_ax_general (A : Form) (w : ℕ) {Γ Δ : List LSFormula}
    (hL : .labelled w A ∈ Γ) (hR : .labelled w A ∈ Δ) : G3KGLDeriv Γ Δ := by
  induction A generalizing w Γ Δ with
  | bot => exact .botL w hL
  | top => exact .topR w hR
  | atom a => exact .ax w a hL hR
  | neg B ih =>
    apply G3KGLDeriv.negL w B hL
    apply G3KGLDeriv.negR w B (List.mem_cons_of_mem _ hR)
    exact ih w List.mem_cons_self List.mem_cons_self
  | and B C ihB ihC =>
    apply G3KGLDeriv.andL w B C hL
    apply G3KGLDeriv.andR w B C hR
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | or B C ihB ihC =>
    apply G3KGLDeriv.orR w B C hR
    apply G3KGLDeriv.orL w B C hL
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | imp B C ihB ihC =>
    apply G3KGLDeriv.impR w B C hR
    apply G3KGLDeriv.impL w B C (List.mem_cons_of_mem _ hL)
    · exact ihB w List.mem_cons_self List.mem_cons_self
    · exact ihC w List.mem_cons_self List.mem_cons_self
  | iff B C ihB ihC =>
    apply G3KGLDeriv.iffR w B C hR
    · apply G3KGLDeriv.iffL w B C (List.mem_cons_of_mem _ hL)
      · exact ihC w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      · exact ihB w List.mem_cons_self List.mem_cons_self
    · apply G3KGLDeriv.iffL w B C (List.mem_cons_of_mem _ hL)
      · exact ihB w List.mem_cons_self List.mem_cons_self
      · exact ihC w List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | box B ih =>
    let x := freshLabel Γ Δ
    apply G3KGLDeriv.boxRLob w x B hR (not_occurs_of_le_fresh Γ Δ (le_refl _))
    apply G3KGLDeriv.boxL w x B List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL))
    exact ih x List.mem_cons_self List.mem_cons_self

/-- Syntactic admissibility of necessitation `RN` in `G3KDeriv` (`Modal-Logic.tex`, §1.8.2.2). -/
theorem g3K_rn_admissible {w : ℕ} {A : Form} (hd : G3KDeriv [] [.labelled w A]) :
    G3KDeriv [] [.labelled w (.box A)] := by
  refine .boxR w (w + 1) A List.mem_cons_self (by simp) ?_
  have hd' := hd.mapLabel (Equiv.swap w (w + 1)).injective
  simp only [List.map_nil, List.map_cons, LSFormula.mapLabel_labelled, Equiv.swap_apply_left] at hd'
  exact hd'.weak (fun _ h => by cases h)
    (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ List.mem_cons_self)

/-- Syntactic admissibility of necessitation `RN` in `G3KExtDeriv rules`. -/
theorem g3KExt_rn_admissible {rules : G3Rule → Prop} {w : ℕ} {A : Form}
    (hd : G3KExtDeriv rules [] [.labelled w A]) :
    G3KExtDeriv rules [] [.labelled w (.box A)] := by
  refine .boxR w (w + 1) A List.mem_cons_self (by simp) ?_
  have hd' := hd.mapLabel (Equiv.swap w (w + 1)).injective
  simp only [List.map_nil, List.map_cons, LSFormula.mapLabel_labelled, Equiv.swap_apply_left] at hd'
  exact hd'.weak (fun _ h => by cases h)
    (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ List.mem_cons_self)

/-- Syntactic admissibility of necessitation `RN` in `G3KGLDeriv`. -/
theorem g3KGL_rn_admissible {w : ℕ} {A : Form} (hd : G3KGLDeriv [] [.labelled w A]) :
    G3KGLDeriv [] [.labelled w (.box A)] := by
  refine .boxRLob w (w + 1) A List.mem_cons_self (by simp) ?_
  have hd' := hd.mapLabel (Equiv.swap w (w + 1)).injective
  simp only [List.map_nil, List.map_cons, LSFormula.mapLabel_labelled, Equiv.swap_apply_left] at hd'
  exact hd'.weak (fun _ h => by cases h)
    (fun ψ hψ => by rw [List.mem_singleton] at hψ; exact hψ ▸ List.mem_cons_self)

/-! ## Modal Axiom Derivations (`fig:G3K-prove-k`, `D..GL`, `fig:enter-label`) -/

/-- **Figure 1.3 (`fig:G3K-prove-k`)**: Derivation of distribution schema
`□(A → B) → (□A → □B)` in `G3KDeriv`. -/
theorem g3K_derives_K (w : ℕ) (A B : Form) :
    G3KDeriv [] [.labelled w (.imp (.box (.imp A B)) (.imp (.box A) (.box B)))] := by
  apply G3KDeriv.impR w (.box (.imp A B)) (.imp (.box A) (.box B)) List.mem_cons_self
  apply G3KDeriv.impR w (.box A) (.box B) List.mem_cons_self
  refine .boxR w (w + 1) B List.mem_cons_self (by simp) ?_
  apply G3KDeriv.boxL w (w + 1) A List.mem_cons_self (by simp)
  apply G3KDeriv.boxL w (w + 1) (.imp A B) (by simp) (by simp)
  apply G3KDeriv.impL (w + 1) A B List.mem_cons_self
  · exact g3K_ax_general A (w + 1) (by simp) (by simp)
  · exact g3K_ax_general B (w + 1) (by simp) (by simp)

/-- Derivation of seriality axiom `□A → ◇A` in `G3KD`. -/
theorem g3KD_derives_D (w : ℕ) (A : Form) :
    G3KExtDeriv G3KDRules [] [.labelled w (.imp (.box A) (Form.diam A))] := by
  rw [Form.diam_def]
  apply G3KExtDeriv.impR w (.box A) (.neg (.box (.neg A))) List.mem_cons_self
  apply G3KExtDeriv.negR w (.box (.neg A)) List.mem_cons_self
  have hser : G3KDRules .ser := rfl
  refine .ser w (w + 1) hser (by omega) (by simp) ?_
  apply G3KExtDeriv.boxL w (w + 1) A List.mem_cons_self (by simp)
  apply G3KExtDeriv.boxL w (w + 1) (.neg A) (by simp) (by simp)
  apply G3KExtDeriv.negL (w + 1) A List.mem_cons_self
  exact g3KExt_ax_general A (w + 1) (by simp) (by simp)

/-- Derivation of reflexivity axiom `□A → A` in `G3KT`. -/
theorem g3KT_derives_T (w : ℕ) (A : Form) :
    G3KExtDeriv G3KTRules [] [.labelled w (.imp (.box A) A)] := by
  apply G3KExtDeriv.impR w (.box A) A List.mem_cons_self
  have hrefl : G3KTRules .refl := rfl
  apply G3KExtDeriv.refl w hrefl
  apply G3KExtDeriv.boxL w w A List.mem_cons_self (by simp)
  exact g3KExt_ax_general A w (by simp) (by simp)

/-- Derivation of transitivity axiom `□A → □□A` in `G3KK4`. -/
theorem g3KK4_derives_4 (w : ℕ) (A : Form) :
    G3KExtDeriv G3KK4Rules [] [.labelled w (.imp (.box A) (.box (.box A)))] := by
  apply G3KExtDeriv.impR w (.box A) (.box (.box A)) List.mem_cons_self
  refine .boxR w (w + 1) (.box A) List.mem_cons_self (by simp) ?_
  refine .boxR (w + 1) (w + 2) A List.mem_cons_self (by simp) ?_
  have htrans : G3KK4Rules .trans := rfl
  apply G3KExtDeriv.trans w (w + 1) (w + 2) htrans (by simp) List.mem_cons_self
  apply G3KExtDeriv.boxL w (w + 2) A List.mem_cons_self (by simp)
  exact g3KExt_ax_general A (w + 2) (by simp) (by simp)

/-- Derivation of symmetry axiom `A → □◇A` in `G3KB`. -/
theorem g3KB_derives_B (w : ℕ) (A : Form) :
    G3KExtDeriv G3KBRules [] [.labelled w (.imp A (.box (Form.diam A)))] := by
  rw [Form.diam_def]
  apply G3KExtDeriv.impR w A (.box (.neg (.box (.neg A)))) List.mem_cons_self
  refine .boxR w (w + 1) (.neg (.box (.neg A))) List.mem_cons_self (by simp) ?_
  apply G3KExtDeriv.negR (w + 1) (.box (.neg A)) List.mem_cons_self
  have hsym : G3KBRules .sym := Or.inr rfl
  apply G3KExtDeriv.sym w (w + 1) hsym (by simp)
  apply G3KExtDeriv.boxL (w + 1) w (.neg A) List.mem_cons_self (by simp)
  apply G3KExtDeriv.negL w A List.mem_cons_self
  exact g3KExt_ax_general A w (by simp) (by simp)

/-- Derivation of Euclidean axiom `◇A → □◇A` in `G3KS5`. -/
theorem g3KS5_derives_5 (w : ℕ) (A : Form) :
    G3KExtDeriv G3KS5Rules [] [.labelled w (.imp (Form.diam A) (.box (Form.diam A)))] := by
  rw [Form.diam_def]
  apply G3KExtDeriv.impR w (.neg (.box (.neg A))) (.box (.neg (.box (.neg A)))) List.mem_cons_self
  apply G3KExtDeriv.negL w (.box (.neg A)) List.mem_cons_self
  refine .boxR w (w + 1) (.neg (.box (.neg A))) (by simp) (by simp) ?_
  apply G3KExtDeriv.negR (w + 1) (.box (.neg A)) List.mem_cons_self
  refine .boxR w (w + 2) (.neg A) (by simp) (by simp) ?_
  apply G3KExtDeriv.negR (w + 2) A List.mem_cons_self
  have heucl : G3KS5Rules .eucl := Or.inr rfl
  apply G3KExtDeriv.eucl w (w + 2) (w + 1) heucl (by simp) (by simp)
  apply G3KExtDeriv.boxL (w + 1) (w + 2) (.neg A) List.mem_cons_self (by simp)
  apply G3KExtDeriv.negL (w + 2) A List.mem_cons_self
  exact g3KExt_ax_general A (w + 2) (by simp) (by simp)

/-- Derivation of Löb's axiom `□(□A → A) → □A` in `G3KGL`. -/
theorem g3KGL_derives_GL (w : ℕ) (A : Form) :
    G3KGLDeriv [] [.labelled w (.imp (.box (.imp (.box A) A)) (.box A))] := by
  apply G3KGLDeriv.impR w (.box (.imp (.box A) A)) (.box A) List.mem_cons_self
  refine .boxRLob w (w + 1) A List.mem_cons_self (by simp) ?_
  apply G3KGLDeriv.boxL w (w + 1) (.imp (.box A) A) List.mem_cons_self (by simp)
  apply G3KGLDeriv.impL (w + 1) (.box A) A List.mem_cons_self
  · exact g3KGL_ax_general (.box A) (w + 1) (by simp) (by simp)
  · exact g3KGL_ax_general A (w + 1) (by simp) (by simp)

/-- **Figure 4.2 (`fig:enter-label`, Listing `lst:holms-tac`)**:
Derivation of `□(□A → ◇A)` in `G3KT` (`G3KExtDeriv G3KTRules`). -/
theorem g3KT_derives_box_box_imp_diam (w : ℕ) (A : Form) :
    G3KExtDeriv G3KTRules [] [.labelled w (.box (.imp (.box A) (Form.diam A)))] := by
  rw [Form.diam_def]
  refine .boxR w (w + 1) (.imp (.box A) (.neg (.box (.neg A)))) List.mem_cons_self (by simp) ?_
  apply G3KExtDeriv.impR (w + 1) (.box A) (.neg (.box (.neg A))) List.mem_cons_self
  apply G3KExtDeriv.negR (w + 1) (.box (.neg A)) List.mem_cons_self
  have hrefl : G3KTRules .refl := rfl
  apply G3KExtDeriv.refl (w + 1) hrefl
  apply G3KExtDeriv.boxL (w + 1) (w + 1) A List.mem_cons_self (by simp)
  apply G3KExtDeriv.boxL (w + 1) (w + 1) (.neg A) (by simp) (by simp)
  apply G3KExtDeriv.negL (w + 1) A List.mem_cons_self
  exact g3KExt_ax_general A (w + 1) (by simp) (by simp)

/-- Semantic validity corollary of `fig:enter-label`: `□(□A → ◇A)` is valid on all reflexive
frames `REFL` (and hence provable in `T`). -/
theorem valid_REFL_box_box_imp_diam {α : Type u} (A : Form) :
    valid (REFL : Set (Set α × (α → α → Prop))) (.box (.imp (.box A) (Form.diam A))) :=
  valid_of_seqValidOn (G3KTRules.sound (g3KT_derives_box_box_imp_diam 0 A))

/-! ## Section 4.6.2: Goal-Stack Shallow Embedding Rules & `HOLDS_NNFC` -/

/-- Normal-form negation of `holds (.neg p)` (`HOLDS_NNFC_UNFOLD_CONV`, Section 4.6.2). -/
theorem holds_nnfc_neg {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : α) :
    (¬ holds W R V (.neg p) w) ↔ holds W R V p w := by
  simp

/-- Normal-form negation of `holds (.and p q)` (`HOLDS_NNFC_UNFOLD_CONV`, Section 4.6.2). -/
theorem holds_nnfc_and {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    (¬ holds W R V (.and p q) w) ↔ ¬ holds W R V p w ∨ ¬ holds W R V q w := by
  simp only [holds_and, not_and_or]

/-- Normal-form negation of `holds (.or p q)` (`HOLDS_NNFC_UNFOLD_CONV`, Section 4.6.2). -/
theorem holds_nnfc_or {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    (¬ holds W R V (.or p q) w) ↔ ¬ holds W R V p w ∧ ¬ holds W R V q w := by
  simp only [holds_or, not_or]

/-- Normal-form negation of `holds (.imp p q)` (`HOLDS_NNFC_UNFOLD_CONV`, Section 4.6.2). -/
theorem holds_nnfc_imp {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    (¬ holds W R V (.imp p q) w) ↔ holds W R V p w ∧ ¬ holds W R V q w := by
  simp

/-- Normal-form negation of `holds (.iff p q)` (`HOLDS_NNFC_UNFOLD_CONV`, Section 4.6.2). -/
theorem holds_nnfc_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    (¬ holds W R V (.iff p q) w) ↔
      (holds W R V p w ∧ ¬ holds W R V q w) ∨ (¬ holds W R V p w ∧ holds W R V q w) := by
  simp; tauto

/-- Goal-stack reflexivity rule on `(W, R) ∈ REFL` (`Listing lst:assumption`). -/
theorem goalstack_refl {α : Type u} {W : Set α} {R : α → α → Prop}
    (hf : (W, R) ∈ (REFL : Set (Set α × (α → α → Prop)))) :
    ∀ x y : α, R x y → R y y := by
  intro x y hxy
  exact hf.2.2 y (hf.1.2 x y hxy).2

/-- Goal-stack `R□` (single-disjunct form `boxr1`, `Listing lst:assumption`).
Omits the redundant `w ∈ W` antecedent, strictly generalizing the HOLMS statement. -/
theorem goalstack_boxr1 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    {p : Form} {w : α} (h : ∀ y : α, y ∈ W ∧ R w y → holds W R V p y) :
    holds W R V (.box p) w := by
  intro y hy hr
  exact h y ⟨hy, hr⟩

/-- Goal-stack `R□` (disjunctive-tail form `boxr2`, `Listing lst:assumption`).
Omits the redundant `w ∈ W` antecedent, strictly generalizing the HOLMS statement. -/
theorem goalstack_boxr2 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    {Q : Prop} {p : Form} {w : α}
    (h : ∀ y : α, y ∈ W ∧ R w y → holds W R V p y ∨ Q) :
    holds W R V (.box p) w ∨ Q := by
  by_cases hQ : Q
  · exact Or.inr hQ
  · exact Or.inl (goalstack_boxr1 fun y hy => (h y hy).resolve_right hQ)

/-- Literal HOLMS goal-stack `R□` (`boxr1`, `Listing lst:assumption`) retaining the `w ∈ W`
conjunct in the antecedent; delegates directly to `goalstack_boxr1`. -/
theorem goalstack_boxr1_mem {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    {p : Form} {w : α} (h : w ∈ W ∧ ∀ y : α, y ∈ W ∧ R w y → holds W R V p y) :
    holds W R V (.box p) w :=
  goalstack_boxr1 h.2

/-- Literal HOLMS goal-stack `R□` (`boxr2`, `Listing lst:assumption`) retaining the `w ∈ W`
conjunct in the antecedent; delegates directly to `goalstack_boxr2`. -/
theorem goalstack_boxr2_mem {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    {Q : Prop} {p : Form} {w : α}
    (h : w ∈ W ∧ ∀ y : α, y ∈ W ∧ R w y → holds W R V p y ∨ Q) :
    holds W R V (.box p) w ∨ Q :=
  goalstack_boxr2 h.2

/-- Goal-stack `L□` (accessibility-first form `boxl1`, `Listing lst:assumption`). -/
theorem goalstack_boxl1 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    (hf : (W, R) ∈ (FRAME : Set (Set α × (α → α → Prop)))) {w w' : α} (hr : R w w')
    {p : Form} (hb : holds W R V (.box p) w) : holds W R V p w' :=
  hb w' (hf.2 w w' hr).2 hr

/-- Goal-stack `L□` (box-first form `boxl2`, `Listing lst:assumption`). -/
theorem goalstack_boxl2 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    (hf : (W, R) ∈ (FRAME : Set (Set α × (α → α → Prop)))) {p : Form} {w : α}
    (hb : holds W R V (.box p) w) {w' : α} (hr : R w w') : holds W R V p w' :=
  hb w' (hf.2 w w' hr).2 hr

/-- Goal-stack `R□_Lob` rule on `(W, R) ∈ TRANSNT` (and hence `ITF`). -/
theorem goalstack_boxrLob1 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    (hf : (W, R) ∈ (TRANSNT : Set (Set α × (α → α → Prop)))) {p : Form} {w : α} (hw : w ∈ W)
    (h : ∀ y : α, y ∈ W ∧ R w y ∧ holds W R V (.box p) y → holds W R V p y) :
    holds W R V (.box p) w := by
  have hcwf : IsConverseWellFoundedOn R W :=
    (isConverseWellFoundedOn_iff_hasNoInfiniteChainOn R W).mpr hf.2.2
  intro y hy hr
  by_contra hn
  let S : Set α := {u ∈ W | R w u ∧ ¬ holds W R V p u}
  obtain ⟨y₀, ⟨hy₀W, hry₀, hn₀⟩, hy₀max⟩ := hcwf S (fun _ hu => hu.1) ⟨y, hy, hr, hn⟩
  have hbox_y₀ : holds W R V (.box p) y₀ := by
    intro z hz hr'
    by_contra hnz
    exact hy₀max z ⟨hz, hf.2.1.2 w hw y₀ hy₀W z hz hry₀ hr', hnz⟩ hr'
  exact hn₀ (h y₀ ⟨hy₀W, hry₀, hbox_y₀⟩)

/-- Goal-stack `R□_Lob` rule (disjunctive-tail form) on `(W, R) ∈ TRANSNT`. -/
theorem goalstack_boxrLob2 {α : Type u} {W : Set α} {R : α → α → Prop} {V : String → α → Prop}
    (hf : (W, R) ∈ (TRANSNT : Set (Set α × (α → α → Prop)))) {Q : Prop} {p : Form} {w : α}
    (hw : w ∈ W) (h : ∀ y : α, y ∈ W ∧ R w y ∧ holds W R V (.box p) y → holds W R V p y ∨ Q) :
    holds W R V (.box p) w ∨ Q := by
  by_cases hQ : Q
  · exact Or.inr hQ
  · exact Or.inl (goalstack_boxrLob1 hf hw fun y hy => (h y hy).resolve_right hQ)

/-! ## Section 4.6.1 & Figure 4.1 (`fig:countermodel-GL`): Finite Countermodels -/

/-- **Figure 4.1(left) (`fig:countermodel-GL`, Listing `lst:holms-tac`)**:
Two-world countermodel `W = {w, y}` (`{0, 1}`), `R = {(0, 1)}`, refuting `□(□a → ◇a)` in `K`. -/
theorem countermodel_K_box_box_imp_diam :
    let φ : Form := .box (.imp (.box (.atom "a")) (Form.diam (.atom "a")))
    ¬ valid (FiniteFrame : Set (Set ℕ × (ℕ → ℕ → Prop))) φ := by
  intro φ hval
  let W : Set ℕ := {0, 1}
  let R : ℕ → ℕ → Prop := fun u v => u = 0 ∧ v = 1
  have hfin : (W, R) ∈ (FiniteFrame : Set (Set ℕ × (ℕ → ℕ → Prop))) :=
    ⟨⟨⟨0, by simp [W]⟩, by rintro u v ⟨rfl, rfl⟩; simp [W]⟩,
      Set.Finite.insert 0 (Set.finite_singleton 1)⟩
  have h := hval (W, R) hfin (fun _ _ => False) 0 (by simp [W])
  simp only [φ, holds_box, holds_imp, holds_diam, holds_atom] at h
  obtain ⟨z, _, ⟨hz, _⟩, _⟩ := h 1 (by simp [W]) ⟨rfl, rfl⟩ (fun _ _ h01 => by omega)
  omega

/-- **Figure 4.1(right) (`fig:countermodel-GL`, Listing `lst:holms-tac`)**:
Three-world reflexive countermodel `W = {w, y, y'}` (`{0, 1, 2}`), refuting `□(□a → a) → □a` in
`T`. -/
theorem countermodel_T_GL :
    let φ : Form := .imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a"))
    ¬ valid (RF : Set (Set ℕ × (ℕ → ℕ → Prop))) φ := by
  intro φ hval
  let W : Set ℕ := {0, 1, 2}
  let R : ℕ → ℕ → Prop := fun u v =>
    u ∈ W ∧ v ∈ W ∧ (u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
  have hbin : IsBinaryRelOn R W := fun _ _ h => ⟨h.1, h.2.1⟩
  have hRF : (W, R) ∈ (RF : Set (Set ℕ × (ℕ → ℕ → Prop))) :=
    ⟨⟨⟨⟨0, by simp [W]⟩, hbin⟩, ⟨hbin, fun u hu => ⟨hu, hu, Or.inl rfl⟩⟩⟩,
      Set.Finite.insert 0 (Set.Finite.insert 1 (Set.finite_singleton 2))⟩
  have h := hval (W, R) hRF (fun _ u => u = 0) 0 (by simp [W])
  simp only [φ, holds_imp, holds_box, holds_atom] at h
  have hbox_lob : ∀ u ∈ W, R 0 u → (∀ v ∈ W, R u v → v = 0) → u = 0 := by
    intro u hu hr hsucc
    rcases hr with ⟨_, _, rfl | ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩⟩
    · rfl
    · have h1 := hsucc 1 (by simp [W]) ⟨by simp [W], by simp [W], Or.inl rfl⟩
      omega
    · omega
    · omega
  have h1 := h hbox_lob 1 (by simp [W]) ⟨by simp [W], by simp [W], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  omega

end Papers.arxiv_2506_10048

end
