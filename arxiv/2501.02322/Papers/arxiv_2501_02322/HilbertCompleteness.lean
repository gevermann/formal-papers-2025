module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Sequent
   calculus for the subintuitionistic logic ${\sf WF_{N_{2}}} $", arXiv:2501.02322,
   https://arxiv.org/abs/2501.02322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02322.SyntaxSemantics

import Mathlib.Order.Zorn

/-!
# Hilbert-Style System, Soundness, and Completeness of $\mathsf{WF_{N_2}}$

This module formalizes the Hilbert-style axiomatic system for the subintuitionistic logic
$\mathsf{WF_{N_2}}$, its local consequence relation from assumptions, the Weak Deduction Theorem,
soundness with respect to superset-closed $N$-neighborhood frames via a fresh-root extension, and
strong completeness via Zorn's Lemma on prime deductively closed consistent theories under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02322.IsWFAxiom`: axiom schemas 1–6 and 14 of $\mathsf{WF_{N_2}}$.
- `Papers.arxiv_2501_02322.WFDerives`, `Papers.arxiv_2501_02322.WFProves`: Hilbert-style
  derivability from assumptions $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$ and theoremhood
  $\vdash_{\mathsf{WF_{N_2}}} A$.
- `Papers.arxiv_2501_02322.WFDerives.mono`, `Papers.arxiv_2501_02322.WFDerives.cut`:
  monotonicity and cut for Hilbert derivations.
- `Papers.arxiv_2501_02322.WFProves.conjList_imp_mem`,
  `Papers.arxiv_2501_02322.WFProves.imp_disjList_of_mem`,
  `Papers.arxiv_2501_02322.WFProves.imp_conjList`,
  `Papers.arxiv_2501_02322.WFProves.disjList_imp`,
  `Papers.arxiv_2501_02322.WFProves.conjList_perm`,
  `Papers.arxiv_2501_02322.WFProves.disjList_perm`,
  `Papers.arxiv_2501_02322.WFProves.conj_imp_conj`,
  `Papers.arxiv_2501_02322.WFProves.disj_imp_disj`,
  `Papers.arxiv_2501_02322.WFProves.imp_ruleN2`: derived Hilbert combinators for finite
  conjunctions, finite disjunctions, and strict implication.
- `Papers.arxiv_2501_02322.wfDerives_singleton_iff`,
  `Papers.arxiv_2501_02322.wfDerives_list_iff`: Weak Deduction Theorem.
- `Papers.arxiv_2501_02322.wfDerives_sound`, `Papers.arxiv_2501_02322.wfProves_sound`:
  soundness of $\mathsf{WF_{N_2}}$ with respect to superset-closed $N$-neighborhood frames.
- `Papers.arxiv_2501_02322.IsPrimeTheory`, `Papers.arxiv_2501_02322.CanonicalWorld`,
  `Papers.arxiv_2501_02322.canonicalNFrame`,
  `Papers.arxiv_2501_02322.isSupersetClosed_canonicalNFrame`,
  `Papers.arxiv_2501_02322.canonicalNModel`,
  `Papers.arxiv_2501_02322.satisfies_canonicalNModel_iff`,
  `Papers.arxiv_2501_02322.wfDerives_complete`,
  `Papers.arxiv_2501_02322.wfDerives_iff_entails`,
  `Papers.arxiv_2501_02322.wfProves_iff_valid`: canonical model, Truth Lemma, and strong
  completeness.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - `\label{fig:axioms:wf}` & `\label{def:hilbert:wf}`: `IsWFAxiom`, `WFProves`.
  - `\label{hh}`: `WFDerives`.
  - `\label{z3}` (Weak Deduction Theorem): `wfDerives_singleton_iff`, `wfDerives_list_iff`.
  - Theorem 2.5 (Soundness and Strong Completeness): `wfDerives_sound`, `wfProves_sound`,
    `CanonicalWorld`, `canonicalNFrame`, `isSupersetClosed_canonicalNFrame`, `canonicalNModel`,
    `satisfies_canonicalNModel_iff`, `wfDerives_complete`, `wfDerives_iff_entails`,
    `wfProves_iff_valid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

variable {V : Type u}

/-! ### Hilbert Axioms and Consequence Relation of $\mathsf{WF_{N_2}}$ -/

/-- Axiom schemas of $\mathsf{WF_{N_2}}$: disjunction introductions, conjunction eliminations,
distributivity of conjunction over disjunction, identity implication, and ex falso quodlibet. -/
def IsWFAxiom (A : WFForm V) : Prop :=
  (∃ B C : WFForm V, A = B.imp (B.or C)) ∨
  (∃ B C : WFForm V, A = C.imp (B.or C)) ∨
  (∃ B C : WFForm V, A = (B.and C).imp B) ∨
  (∃ B C : WFForm V, A = (B.and C).imp C) ∨
  (∃ B C D : WFForm V, A = (B.and (C.or D)).imp ((B.and C).or (B.and D))) ∨
  (∃ B : WFForm V, A = B.imp B) ∨
  (∃ B : WFForm V, A = (WFForm.bot : WFForm V).imp B)

/-- Definitional expansion of `IsWFAxiom`. -/
lemma isWFAxiom_def (A : WFForm V) :
    IsWFAxiom A =
      ((∃ B C : WFForm V, A = B.imp (B.or C)) ∨
      (∃ B C : WFForm V, A = C.imp (B.or C)) ∨
      (∃ B C : WFForm V, A = (B.and C).imp B) ∨
      (∃ B C : WFForm V, A = (B.and C).imp C) ∨
      (∃ B C D : WFForm V, A = (B.and (C.or D)).imp ((B.and C).or (B.and D))) ∨
      (∃ B : WFForm V, A = B.imp B) ∨
      (∃ B : WFForm V, A = (WFForm.bot : WFForm V).imp B)) := rfl

/-- Characterization of `IsWFAxiom`. -/
@[simp, grind =] theorem isWFAxiom_iff {A : WFForm V} :
    IsWFAxiom A ↔
      (∃ B C : WFForm V, A = B.imp (B.or C)) ∨
      (∃ B C : WFForm V, A = C.imp (B.or C)) ∨
      (∃ B C : WFForm V, A = (B.and C).imp B) ∨
      (∃ B C : WFForm V, A = (B.and C).imp C) ∨
      (∃ B C D : WFForm V, A = (B.and (C.or D)).imp ((B.and C).or (B.and D))) ∨
      (∃ B : WFForm V, A = B.imp B) ∨
      (∃ B : WFForm V, A = (WFForm.bot : WFForm V).imp B) := Iff.rfl

namespace IsWFAxiom

/-- Left disjunction introduction axiom $A \rightarrow (A \vee B)$. -/
theorem or_intro_left (A B : WFForm V) : IsWFAxiom (A.imp (A.or B)) :=
  Or.inl ⟨A, B, rfl⟩

/-- Right disjunction introduction axiom $B \rightarrow (A \vee B)$. -/
theorem or_intro_right (A B : WFForm V) : IsWFAxiom (B.imp (A.or B)) :=
  Or.inr (Or.inl ⟨A, B, rfl⟩)

/-- Left conjunction elimination axiom $(A \wedge B) \rightarrow A$. -/
theorem and_elim_left (A B : WFForm V) : IsWFAxiom ((A.and B).imp A) :=
  Or.inr (Or.inr (Or.inl ⟨A, B, rfl⟩))

/-- Right conjunction elimination axiom $(A \wedge B) \rightarrow B$. -/
theorem and_elim_right (A B : WFForm V) : IsWFAxiom ((A.and B).imp B) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, rfl⟩)))

/-- Distributivity axiom $A \wedge (B \vee C) \rightarrow (A \wedge B) \vee (A \wedge C)$. -/
theorem and_or_distrib (A B C : WFForm V) :
    IsWFAxiom ((A.and (B.or C)).imp ((A.and B).or (A.and C))) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, C, rfl⟩))))

/-- Identity implication axiom $A \rightarrow A$. -/
theorem imp_refl (A : WFForm V) : IsWFAxiom (A.imp A) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl⟩)))))

/-- Ex falso quodlibet axiom $\bot \rightarrow A$. -/
theorem bot_elim (A : WFForm V) : IsWFAxiom ((WFForm.bot : WFForm V).imp A) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)))))

end IsWFAxiom

/-- Hilbert-style derivability $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$ from a set of assumptions
`Γ`: assumptions are drawn from `Γ`, axioms and implicational/disjunctive rules apply only with no
assumptions, modus ponens requires its implication premise to have no assumptions, and conjunction
introduction is unrestricted. -/
inductive WFDerives : Set (WFForm V) → WFForm V → Prop
  /-- Assumption rule: $A \in \Gamma$ yields $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$. -/
  | mem {Γ : Set (WFForm V)} {A : WFForm V} (h : A ∈ Γ) : WFDerives Γ A
  /-- Axiom introduction from no assumptions. -/
  | ax {A : WFForm V} (h : IsWFAxiom A) : WFDerives ∅ A
  /-- Modus ponens with the second premise derived from no assumptions. -/
  | mp {Γ : Set (WFForm V)} {A B : WFForm V} :
      WFDerives Γ A → WFDerives ∅ (A.imp B) → WFDerives Γ B
  /-- *A fortiori* rule from no assumptions: $\vdash A$ yields $\vdash B \rightarrow A$. -/
  | af {A B : WFForm V} : WFDerives ∅ A → WFDerives ∅ (B.imp A)
  /-- Implication transitivity from no assumptions. -/
  | imp_trans {A B C : WFForm V} :
      WFDerives ∅ (A.imp B) → WFDerives ∅ (B.imp C) → WFDerives ∅ (A.imp C)
  /-- Right conjunction under implication from no assumptions. -/
  | imp_and {A B C : WFForm V} :
      WFDerives ∅ (A.imp B) → WFDerives ∅ (A.imp C) → WFDerives ∅ (A.imp (B.and C))
  /-- Left disjunction under implication from no assumptions. -/
  | or_imp {A B C : WFForm V} :
      WFDerives ∅ (A.imp C) → WFDerives ∅ (B.imp C) → WFDerives ∅ ((A.or B).imp C)
  /-- Unrestricted conjunction introduction. -/
  | and_intro {Γ : Set (WFForm V)} {A B : WFForm V} :
      WFDerives Γ A → WFDerives Γ B → WFDerives Γ (A.and B)
  /-- Subintuitionistic strict implication rule $\mathsf{N_2}$ from no assumptions. -/
  | ruleN2 {A B C D : WFForm V} :
      WFDerives ∅ (C.imp (A.or D)) → WFDerives ∅ ((C.and B).imp D) →
        WFDerives ∅ ((A.imp B).imp (C.imp D))

/-- Theoremhood $\vdash_{\mathsf{WF_{N_2}}} A$ in the Hilbert system $\mathsf{WF_{N_2}}$, defined
as derivability from the empty set of assumptions. -/
def WFProves (A : WFForm V) : Prop := WFDerives ∅ A

/-- Definitional expansion of `WFProves`. -/
lemma wfProves_def (A : WFForm V) : WFProves A = WFDerives ∅ A := rfl

/-- Characterization of `WFProves`. -/
@[simp, grind =] theorem wfProves_iff {A : WFForm V} : WFProves A ↔ WFDerives ∅ A := Iff.rfl

namespace WFProves

/-- Axiom introduction in `WFProves`. -/
theorem ax {A : WFForm V} (h : IsWFAxiom A) : WFProves A :=
  WFDerives.ax h

/-- Modus ponens in `WFProves`. -/
theorem mp {A B : WFForm V} (h1 : WFProves A) (h2 : WFProves (A.imp B)) : WFProves B :=
  WFDerives.mp h1 h2

/-- *A fortiori* rule in `WFProves`. -/
theorem af {A B : WFForm V} (h : WFProves A) : WFProves (B.imp A) :=
  WFDerives.af h

/-- Implication transitivity in `WFProves`. -/
theorem imp_trans {A B C : WFForm V} (h1 : WFProves (A.imp B)) (h2 : WFProves (B.imp C)) :
    WFProves (A.imp C) :=
  WFDerives.imp_trans h1 h2

/-- Right conjunction under implication in `WFProves`. -/
theorem imp_and {A B C : WFForm V} (h1 : WFProves (A.imp B)) (h2 : WFProves (A.imp C)) :
    WFProves (A.imp (B.and C)) :=
  WFDerives.imp_and h1 h2

/-- Left disjunction under implication in `WFProves`. -/
theorem or_imp {A B C : WFForm V} (h1 : WFProves (A.imp C)) (h2 : WFProves (B.imp C)) :
    WFProves ((A.or B).imp C) :=
  WFDerives.or_imp h1 h2

/-- Conjunction introduction in `WFProves`. -/
theorem and_intro {A B : WFForm V} (h1 : WFProves A) (h2 : WFProves B) :
    WFProves (A.and B) :=
  WFDerives.and_intro h1 h2

/-- Subintuitionistic strict implication rule $\mathsf{N_2}$ in `WFProves`. -/
theorem imp_ruleN2 {A B C D : WFForm V}
    (h1 : WFProves (C.imp (A.or D))) (h2 : WFProves ((C.and B).imp D)) :
    WFProves ((A.imp B).imp (C.imp D)) :=
  WFDerives.ruleN2 h1 h2

/-- Left disjunction introduction theorem $\vdash A \rightarrow (A \vee B)$. -/
theorem or_intro_left (A B : WFForm V) : WFProves (A.imp (A.or B)) :=
  ax (IsWFAxiom.or_intro_left A B)

/-- Right disjunction introduction theorem $\vdash B \rightarrow (A \vee B)$. -/
theorem or_intro_right (A B : WFForm V) : WFProves (B.imp (A.or B)) :=
  ax (IsWFAxiom.or_intro_right A B)

/-- Left conjunction elimination theorem $\vdash (A \wedge B) \rightarrow A$. -/
theorem and_elim_left (A B : WFForm V) : WFProves ((A.and B).imp A) :=
  ax (IsWFAxiom.and_elim_left A B)

/-- Right conjunction elimination theorem $\vdash (A \wedge B) \rightarrow B$. -/
theorem and_elim_right (A B : WFForm V) : WFProves ((A.and B).imp B) :=
  ax (IsWFAxiom.and_elim_right A B)

/-- Distributivity theorem $\vdash A \wedge (B \vee C) \rightarrow (A \wedge B) \vee
(A \wedge C)$. -/
theorem and_or_distrib (A B C : WFForm V) :
    WFProves ((A.and (B.or C)).imp ((A.and B).or (A.and C))) :=
  ax (IsWFAxiom.and_or_distrib A B C)

/-- Identity implication theorem $\vdash A \rightarrow A$. -/
theorem refl (A : WFForm V) : WFProves (A.imp A) :=
  ax (IsWFAxiom.imp_refl A)

/-- Ex falso quodlibet theorem $\vdash \bot \rightarrow A$. -/
theorem bot_elim (A : WFForm V) : WFProves ((WFForm.bot : WFForm V).imp A) :=
  ax (IsWFAxiom.bot_elim A)

/-- Verum theorem $\vdash \top$. -/
theorem top : WFProves (WFForm.top : WFForm V) :=
  WFForm.top_def (V := V) ▸ refl .bot

/-- Every formula implies $\top$: $\vdash A \rightarrow \top$. -/
theorem af_top (A : WFForm V) : WFProves (A.imp .top) :=
  af top

end WFProves

/-! ### Structural Rules and Derived Combinators -/

/-- Any theorem proved from empty assumptions is derivable from any assumption set `Γ`. -/
theorem wfDerives_of_empty {Γ : Set (WFForm V)} {A : WFForm V}
    (h : WFDerives ∅ A) : WFDerives Γ A := by
  classical
  by_cases hΓ : Γ = ∅
  · exact hΓ ▸ h
  · obtain ⟨B, hB⟩ := Set.nonempty_iff_ne_empty.mpr hΓ
    exact .mp (.mem hB) (.af h)

/-- Lift a theorem `WFProves A` to `WFDerives Γ A` for any assumption set `Γ`. -/
theorem WFProves.wfDerives {A : WFForm V} (h : WFProves A) (Γ : Set (WFForm V)) :
    WFDerives Γ A :=
  wfDerives_of_empty h

/-- Monotonicity of `WFDerives`: if $\Gamma \subseteq \Delta$ and $\Gamma \vdash A$, then
$\Delta \vdash A$. -/
theorem WFDerives.mono {Γ Δ : Set (WFForm V)} {A : WFForm V}
    (hsub : Γ ⊆ Δ) (h : WFDerives Γ A) : WFDerives Δ A := by
  induction h generalizing Δ with
  | mem hA => exact .mem (hsub hA)
  | ax hAx => exact wfDerives_of_empty (.ax hAx)
  | mp _ h2 ih1 => exact .mp (ih1 hsub) h2
  | af h1 => exact wfDerives_of_empty (.af h1)
  | imp_trans h1 h2 => exact wfDerives_of_empty (.imp_trans h1 h2)
  | imp_and h1 h2 => exact wfDerives_of_empty (.imp_and h1 h2)
  | or_imp h1 h2 => exact wfDerives_of_empty (.or_imp h1 h2)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 hsub) (ih2 hsub)
  | ruleN2 h1 h2 => exact wfDerives_of_empty (.ruleN2 h1 h2)

private theorem wfDerives_cut_aux {Γ Δ Γ' : Set (WFForm V)} {A B : WFForm V}
    (h1 : WFDerives Γ A) (hsub : Γ' ⊆ insert A Δ) (h2 : WFDerives Γ' B) :
    WFDerives (Γ ∪ Δ) B := by
  induction h2 with
  | mem hB =>
    rcases Set.mem_insert_iff.mp (hsub hB) with rfl | hΔ
    · exact h1.mono Set.subset_union_left
    · exact (WFDerives.mem hΔ).mono Set.subset_union_right
  | ax hAx => exact wfDerives_of_empty (.ax hAx)
  | mp _ h2b ih => exact .mp (ih hsub) h2b
  | af h1a => exact wfDerives_of_empty (.af h1a)
  | imp_trans h1a h2a => exact wfDerives_of_empty (.imp_trans h1a h2a)
  | imp_and h1a h2a => exact wfDerives_of_empty (.imp_and h1a h2a)
  | or_imp h1a h2a => exact wfDerives_of_empty (.or_imp h1a h2a)
  | and_intro _ _ ih1 ih2 => exact .and_intro (ih1 hsub) (ih2 hsub)
  | ruleN2 h1a h2a => exact wfDerives_of_empty (.ruleN2 h1a h2a)

/-- Cut rule for `WFDerives`: from $\Gamma \vdash A$ and $\Delta, A \vdash B$, derive
$\Gamma \cup \Delta \vdash B$. -/
theorem WFDerives.cut {Γ Δ : Set (WFForm V)} {A B : WFForm V}
    (h1 : WFDerives Γ A) (h2 : WFDerives (insert A Δ) B) : WFDerives (Γ ∪ Δ) B :=
  wfDerives_cut_aux h1 Set.Subset.rfl h2

/-- Single-context cut rule for `WFDerives`: from $\Gamma \vdash A$ and $\Gamma, A \vdash B$,
derive $\Gamma \vdash B$. -/
theorem WFDerives.cut_self {Γ : Set (WFForm V)} {A B : WFForm V}
    (h1 : WFDerives Γ A) (h2 : WFDerives (insert A Γ) B) : WFDerives Γ B :=
  Set.union_self Γ ▸ h1.cut h2

/-- Singleton cut rule for `WFDerives`: from $\Gamma \vdash A$ and $\{A\} \vdash B$, derive
$\Gamma \vdash B$. -/
theorem WFDerives.cut_singleton {Γ : Set (WFForm V)} {A B : WFForm V}
    (h1 : WFDerives Γ A) (h2 : WFDerives {A} B) : WFDerives Γ B :=
  Set.union_empty Γ ▸
    wfDerives_cut_aux h1 (fun _ hx ↦ (Set.mem_singleton_iff.mp hx) ▸ Set.mem_insert A ∅) h2

namespace WFProves

/-- Commutativity of conjunction under strict implication: $\vdash (A \wedge B) \rightarrow
(B \wedge A)$. -/
theorem and_comm (A B : WFForm V) : WFProves ((A.and B).imp (B.and A)) :=
  imp_and (and_elim_right A B) (and_elim_left A B)

/-- Commutativity of disjunction under strict implication: $\vdash (A \vee B) \rightarrow
(B \vee A)$. -/
theorem or_comm (A B : WFForm V) : WFProves ((A.or B).imp (B.or A)) :=
  or_imp (or_intro_right B A) (or_intro_left B A)

/-- Monotonicity of conjunction under strict implication: if $\vdash A \rightarrow C$ and
$\vdash B \rightarrow D$, then $\vdash (A \wedge B) \rightarrow (C \wedge D)$. -/
theorem conj_imp_conj {A B C D : WFForm V}
    (h1 : WFProves (A.imp C)) (h2 : WFProves (B.imp D)) :
    WFProves ((A.and B).imp (C.and D)) :=
  imp_and ((and_elim_left A B).imp_trans h1) ((and_elim_right A B).imp_trans h2)

/-- Monotonicity of disjunction under strict implication: if $\vdash A \rightarrow C$ and
$\vdash B \rightarrow D$, then $\vdash (A \vee B) \rightarrow (C \vee D)$. -/
theorem disj_imp_disj {A B C D : WFForm V}
    (h1 : WFProves (A.imp C)) (h2 : WFProves (B.imp D)) :
    WFProves ((A.or B).imp (C.or D)) :=
  or_imp (h1.imp_trans (or_intro_left C D)) (h2.imp_trans (or_intro_right C D))

/-- Commuted-conjunction variant of rule $\mathsf{N_2}$: from $\vdash C \rightarrow (A \vee D)$
and $\vdash (B \wedge C) \rightarrow D$, derive $\vdash (A \rightarrow B) \rightarrow
(C \rightarrow D)$. -/
theorem imp_ruleN2_comm {A B C D : WFForm V}
    (h1 : WFProves (C.imp (A.or D))) (h2 : WFProves ((B.and C).imp D)) :
    WFProves ((A.imp B).imp (C.imp D)) :=
  imp_ruleN2 h1 ((and_comm C B).imp_trans h2)

/-- Projection from a finite conjunction `conjList l` to any member `A ∈ l`. -/
theorem conjList_imp_mem {l : List (WFForm V)} {A : WFForm V} (h : A ∈ l) :
    WFProves ((WFForm.conjList l).imp A) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x tl ih =>
    cases tl with
    | nil =>
      rcases List.mem_singleton.mp h with rfl
      exact refl A
    | cons y tl' =>
      rw [WFForm.conjList_cons_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact and_elim_left A (WFForm.conjList (y :: tl'))
      · exact (and_elim_right x (WFForm.conjList (y :: tl'))).imp_trans (ih htl)

/-- Injection from any member `A ∈ l` into a finite disjunction `disjList l`. -/
theorem imp_disjList_of_mem {l : List (WFForm V)} {A : WFForm V} (h : A ∈ l) :
    WFProves (A.imp (WFForm.disjList l)) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x tl ih =>
    cases tl with
    | nil =>
      rcases List.mem_singleton.mp h with rfl
      exact refl A
    | cons y tl' =>
      rw [WFForm.disjList_cons_cons]
      rcases List.mem_cons.mp h with rfl | htl
      · exact or_intro_left A (WFForm.disjList (y :: tl'))
      · exact (ih htl).imp_trans (or_intro_right x (WFForm.disjList (y :: tl')))

/-- Introduction of a finite conjunction on the right of an implication: if $\vdash A \rightarrow
B$ for all $B \in l$, then $\vdash A \rightarrow \bigwedge l$. -/
theorem imp_conjList (A : WFForm V) (l : List (WFForm V))
    (h : ∀ B ∈ l, WFProves (A.imp B)) :
    WFProves (A.imp (WFForm.conjList l)) := by
  induction l with
  | nil => exact af_top A
  | cons x tl ih =>
    cases tl with
    | nil => exact h x List.mem_cons_self
    | cons y tl' =>
      rw [WFForm.conjList_cons_cons]
      exact imp_and (h x List.mem_cons_self)
        (ih (fun B hB ↦ h B (List.mem_cons_of_mem x hB)))

/-- Elimination of a finite disjunction on the left of an implication: if $\vdash A \rightarrow C$
for all $A \in l$, then $\vdash \bigvee l \rightarrow C$. -/
theorem disjList_imp (l : List (WFForm V)) (C : WFForm V)
    (h : ∀ A ∈ l, WFProves (A.imp C)) :
    WFProves ((WFForm.disjList l).imp C) := by
  induction l with
  | nil => exact bot_elim C
  | cons x tl ih =>
    cases tl with
    | nil => exact h x List.mem_cons_self
    | cons y tl' =>
      rw [WFForm.disjList_cons_cons]
      exact or_imp (h x List.mem_cons_self)
        (ih (fun A hA ↦ h A (List.mem_cons_of_mem x hA)))

/-- Inclusion monotonicity for finite conjunctions: $l_1 \subseteq l_2$ implies $\vdash \bigwedge
l_2 \rightarrow \bigwedge l_1$. -/
theorem conjList_imp_of_subset {l₁ l₂ : List (WFForm V)} (h : l₁ ⊆ l₂) :
    WFProves ((WFForm.conjList l₂).imp (WFForm.conjList l₁)) :=
  imp_conjList (WFForm.conjList l₂) l₁ (fun _ hA ↦ conjList_imp_mem (h hA))

/-- Inclusion monotonicity for finite disjunctions: $l_1 \subseteq l_2$ implies $\vdash \bigvee
l_1 \rightarrow \bigvee l_2$. -/
theorem disjList_imp_of_subset {l₁ l₂ : List (WFForm V)} (h : l₁ ⊆ l₂) :
    WFProves ((WFForm.disjList l₁).imp (WFForm.disjList l₂)) :=
  disjList_imp l₁ (WFForm.disjList l₂) (fun _ hA ↦ imp_disjList_of_mem (h hA))

/-- Permutation invariance for finite conjunctions: if `l₁.Perm l₂`, then $\vdash \bigwedge l_1
\rightarrow \bigwedge l_2$. -/
theorem conjList_perm {l₁ l₂ : List (WFForm V)} (h : l₁.Perm l₂) :
    WFProves ((WFForm.conjList l₁).imp (WFForm.conjList l₂)) :=
  conjList_imp_of_subset h.symm.subset

/-- Permutation invariance for finite disjunctions: if `l₁.Perm l₂`, then $\vdash \bigvee l_1
\rightarrow \bigvee l_2$. -/
theorem disjList_perm {l₁ l₂ : List (WFForm V)} (h : l₁.Perm l₂) :
    WFProves ((WFForm.disjList l₁).imp (WFForm.disjList l₂)) :=
  disjList_imp_of_subset h.subset

/-- Folding a head formula into `conjList`: $\vdash (A \wedge \bigwedge l) \rightarrow
\bigwedge (A :: l)$. -/
theorem conjList_cons (A : WFForm V) (l : List (WFForm V)) :
    WFProves ((A.and (WFForm.conjList l)).imp (WFForm.conjList (A :: l))) := by
  cases l with
  | nil => exact and_elim_left A .top
  | cons B tl => exact refl (A.and (WFForm.conjList (B :: tl)))

/-- Unfolding a head formula from `conjList`: $\vdash \bigwedge (A :: l) \rightarrow
(A \wedge \bigwedge l)$. -/
theorem conjList_cons_inv (A : WFForm V) (l : List (WFForm V)) :
    WFProves ((WFForm.conjList (A :: l)).imp (A.and (WFForm.conjList l))) := by
  cases l with
  | nil => exact imp_and (refl A) (af_top A)
  | cons B tl => exact refl (A.and (WFForm.conjList (B :: tl)))

/-- Folding a head formula into `disjList`: $\vdash (A \vee \bigvee l) \rightarrow
\bigvee (A :: l)$. -/
theorem disjList_cons (A : WFForm V) (l : List (WFForm V)) :
    WFProves ((A.or (WFForm.disjList l)).imp (WFForm.disjList (A :: l))) := by
  cases l with
  | nil => exact or_imp (refl A) (bot_elim A)
  | cons _ _ => exact refl _

/-- Unfolding a head formula from `disjList`: $\vdash \bigvee (A :: l) \rightarrow
(A \vee \bigvee l)$. -/
theorem disjList_cons_inv (A : WFForm V) (l : List (WFForm V)) :
    WFProves ((WFForm.disjList (A :: l)).imp (A.or (WFForm.disjList l))) := by
  cases l with
  | nil => exact or_intro_left A .bot
  | cons _ _ => exact refl _

end WFProves

/-! ### Weak Deduction Theorem and Finiteness of Derivability -/

private theorem wfDerives_singleton_mp_aux {Γ : Set (WFForm V)} {A B : WFForm V}
    (hsub : Γ ⊆ {A}) (h : WFDerives Γ B) : WFProves (A.imp B) := by
  revert hsub
  induction h with
  | mem hB =>
    intro hsub
    rw [Set.mem_singleton_iff.mp (hsub hB)]
    exact WFProves.refl A
  | ax hAx =>
    intro _
    exact WFProves.af (.ax hAx)
  | mp _ h2 ih1 =>
    intro hsub
    exact (ih1 hsub).imp_trans h2
  | af h1 =>
    intro _
    exact WFProves.af (.af h1)
  | imp_trans h1 h2 =>
    intro _
    exact WFProves.af (.imp_trans h1 h2)
  | imp_and h1 h2 =>
    intro _
    exact WFProves.af (.imp_and h1 h2)
  | or_imp h1 h2 =>
    intro _
    exact WFProves.af (.or_imp h1 h2)
  | and_intro _ _ ih1 ih2 =>
    intro hsub
    exact WFProves.imp_and (ih1 hsub) (ih2 hsub)
  | ruleN2 h1 h2 =>
    intro _
    exact WFProves.af (.ruleN2 h1 h2)

/-- Weak Deduction Theorem for a single assumption: $\{A\} \vdash_{\mathsf{WF_{N_2}}} B$ if and
only if $\vdash_{\mathsf{WF_{N_2}}} A \rightarrow B$. -/
theorem wfDerives_singleton_iff (A B : WFForm V) :
    WFDerives {A} B ↔ WFProves (A.imp B) :=
  ⟨wfDerives_singleton_mp_aux Set.Subset.rfl, fun h ↦ .mp (.mem (Set.mem_singleton A)) h⟩

/-- Every list of formulas derives its conjunction `conjList l`. -/
theorem wfDerives_conjList (l : List (WFForm V)) :
    WFDerives {A | A ∈ l} (WFForm.conjList l) := by
  induction l with
  | nil => exact wfDerives_of_empty WFProves.top
  | cons x tl ih =>
    cases tl with
    | nil => exact .mem List.mem_cons_self
    | cons y tl' =>
      rw [WFForm.conjList_cons_cons]
      exact .and_intro (.mem List.mem_cons_self)
        (ih.mono (fun z hz ↦ List.mem_cons_of_mem x hz))

private theorem wfDerives_list_to_conjList {Γ : Set (WFForm V)} (l : List (WFForm V))
    {B : WFForm V} (hsub : Γ ⊆ {A | A ∈ l}) (h : WFDerives Γ B) :
    WFDerives {WFForm.conjList l} B := by
  revert hsub
  induction h with
  | mem hB =>
    intro hsub
    exact .mp (.mem (Set.mem_singleton _)) (WFProves.conjList_imp_mem (hsub hB))
  | ax hAx =>
    intro _
    exact wfDerives_of_empty (.ax hAx)
  | mp _ h2 ih1 =>
    intro hsub
    exact .mp (ih1 hsub) h2
  | af h1 =>
    intro _
    exact wfDerives_of_empty (.af h1)
  | imp_trans h1 h2 =>
    intro _
    exact wfDerives_of_empty (.imp_trans h1 h2)
  | imp_and h1 h2 =>
    intro _
    exact wfDerives_of_empty (.imp_and h1 h2)
  | or_imp h1 h2 =>
    intro _
    exact wfDerives_of_empty (.or_imp h1 h2)
  | and_intro _ _ ih1 ih2 =>
    intro hsub
    exact .and_intro (ih1 hsub) (ih2 hsub)
  | ruleN2 h1 h2 =>
    intro _
    exact wfDerives_of_empty (.ruleN2 h1 h2)

/-- Weak Deduction Theorem for finitely many assumptions: $\{A \mid A \in l\}
\vdash_{\mathsf{WF_{N_2}}} B$ if and only if $\vdash_{\mathsf{WF_{N_2}}} \bigwedge l \rightarrow
B$. -/
theorem wfDerives_list_iff (l : List (WFForm V)) (B : WFForm V) :
    WFDerives {A | A ∈ l} B ↔ WFProves ((WFForm.conjList l).imp B) := by
  constructor
  · intro h
    exact (wfDerives_singleton_iff (WFForm.conjList l) B).mp
      (wfDerives_list_to_conjList l Set.Subset.rfl h)
  · intro h
    exact .mp (wfDerives_conjList l) h

/-- Finiteness (compactness) of Hilbert derivability: $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$ if
and only if there is a finite list $l$ of formulas in $\Gamma$ such that
$\vdash_{\mathsf{WF_{N_2}}} \bigwedge l \rightarrow A$. -/
theorem wfDerives_iff_exists_list {Γ : Set (WFForm V)} {A : WFForm V} :
    WFDerives Γ A ↔
      ∃ l : List (WFForm V), (∀ B ∈ l, B ∈ Γ) ∧ WFProves ((WFForm.conjList l).imp A) := by
  constructor
  · intro h
    induction h with
    | mem hA =>
      exact ⟨_, fun B hB ↦ (List.mem_singleton.mp hB) ▸ hA, WFProves.refl _⟩
    | ax hAx =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.ax hAx)⟩
    | mp _ h2 ih =>
      obtain ⟨l, hl, hp⟩ := ih
      exact ⟨l, hl, hp.imp_trans h2⟩
    | af h1 =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.af h1)⟩
    | imp_trans h1 h2 =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.imp_trans h1 h2)⟩
    | imp_and h1 h2 =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.imp_and h1 h2)⟩
    | or_imp h1 h2 =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.or_imp h1 h2)⟩
    | and_intro _ _ ih1 ih2 =>
      obtain ⟨l₁, hl₁, hp₁⟩ := ih1
      obtain ⟨l₂, hl₂, hp₂⟩ := ih2
      refine ⟨l₁ ++ l₂, fun B hB ↦ (List.mem_append.mp hB).elim (hl₁ B) (hl₂ B), ?_⟩
      have hsub₁ := WFProves.conjList_imp_of_subset (List.subset_append_left (l₁ := l₁) (l₂ := l₂))
      have hsub₂ := WFProves.conjList_imp_of_subset
        (List.subset_append_right (l₁ := l₁) (l₂ := l₂))
      exact WFProves.imp_and (hsub₁.imp_trans hp₁) (hsub₂.imp_trans hp₂)
    | ruleN2 h1 h2 =>
      exact ⟨[], fun B hB ↦ False.elim (List.not_mem_nil hB), WFProves.af (.ruleN2 h1 h2)⟩
  · rintro ⟨l, hl, hp⟩
    exact ((wfDerives_list_iff l A).mpr hp).mono (fun B hB ↦ hl B hB)

/-! ### Soundness for Superset-Closed $N$-Neighborhood Frames -/

section Soundness

universe w

/-- Adjoining a fresh root world `none` to an $N$-neighborhood frame `F` with neighborhood
`{Set.univ}` at `none` and preimage neighborhoods at `some v`. -/
def rootExtendNFrame {W : Type w} (F : NFrame W) : NFrame (Option W) :=
  NFrame.ofNbhd
    (fun u ↦ match u with
      | none => {Set.univ}
      | some v => {X : Set (Option W) | Option.some ⁻¹' X ∈ F.nbhd v})
    ⟨none⟩
    (fun u ↦ match u with
      | none => Set.mem_singleton Set.univ
      | some v => F.univ_mem v)

/-- Definitional expansion of `rootExtendNFrame`. -/
lemma rootExtendNFrame_def {W : Type w} (F : NFrame W) :
    rootExtendNFrame F =
      NFrame.ofNbhd
        (fun u ↦ match u with
          | none => {Set.univ}
          | some v => {X : Set (Option W) | Option.some ⁻¹' X ∈ F.nbhd v})
        ⟨none⟩
        (fun u ↦ match u with
          | none => Set.mem_singleton Set.univ
          | some v => F.univ_mem v) := rfl

/-- Local neighborhood at the adjoined root `none` of `rootExtendNFrame F`. -/
@[simp, grind =] theorem nbhd_rootExtendNFrame_none {W : Type w} (F : NFrame W) :
    (rootExtendNFrame F).nbhd none = {Set.univ} := rfl

/-- Local neighborhood at an embedded world `some v` of `rootExtendNFrame F`. -/
@[simp, grind =] theorem nbhd_rootExtendNFrame_some {W : Type w} (F : NFrame W) (v : W) :
    (rootExtendNFrame F).nbhd (some v) = {X : Set (Option W) | Option.some ⁻¹' X ∈ F.nbhd v} :=
  rfl

/-- Fresh-root extension preserves superset closure of $N$-neighborhood frames. -/
theorem isSupersetClosed_rootExtendNFrame {W : Type w} {F : NFrame W} (hF : F.IsSupersetClosed) :
    (rootExtendNFrame F).IsSupersetClosed := by
  intro u X Y hX hXY
  cases u with
  | none =>
    rw [nbhd_rootExtendNFrame_none, Set.mem_singleton_iff] at hX ⊢
    exact Set.univ_subset_iff.mp (hX ▸ hXY)
  | some v =>
    rw [nbhd_rootExtendNFrame_some, Set.mem_ofPred_eq] at hX ⊢
    exact hF v hX (Set.preimage_mono hXY)

/-- Fresh-root extension of an $N$-neighborhood model `M` to `Option W`. -/
def rootExtendNModel {W : Type w} (M : NModel W V) : NModel (Option W) V where
  frame := rootExtendNFrame M.frame
  val p := Option.some '' M.val p

/-- Definitional expansion of `rootExtendNModel`. -/
lemma rootExtendNModel_def {W : Type w} (M : NModel W V) :
    rootExtendNModel M = ⟨rootExtendNFrame M.frame, fun p ↦ Option.some '' M.val p⟩ := rfl

/-- Underlying frame of `rootExtendNModel M` is `rootExtendNFrame M.frame`. -/
@[simp, grind =] theorem frame_rootExtendNModel {W : Type w} (M : NModel W V) :
    (rootExtendNModel M).frame = rootExtendNFrame M.frame := rfl

/-- Atomic valuation of `rootExtendNModel M` is `Option.some '' M.val p`. -/
@[simp, grind =] theorem val_rootExtendNModel {W : Type w} (M : NModel W V) (p : V) :
    (rootExtendNModel M).val p = Option.some '' M.val p := rfl

/-- Preimage under `Option.some` of any formula's truth set in `rootExtendNModel M` equals its
truth set in `M`. -/
theorem preimage_truthSet_rootExtendNModel {W : Type w} (M : NModel W V) (A : WFForm V) :
    Option.some ⁻¹' (A.truthSet (rootExtendNModel M)) = A.truthSet M := by
  induction A with
  | var p =>
    ext v
    simp [Option.some.injEq]
  | bot => rfl
  | and B C ihB ihC =>
    simp only [WFForm.truthSet_and, Set.preimage_inter, ihB, ihC]
  | or B C ihB ihC =>
    simp only [WFForm.truthSet_or, Set.preimage_union, ihB, ihC]
  | imp B C ihB ihC =>
    ext v
    simp only [Set.mem_preimage, WFForm.truthSet_imp, Set.mem_ofPred_eq, frame_rootExtendNModel,
      nbhd_rootExtendNFrame_some, Set.preimage_union, Set.preimage_compl, ihB, ihC]

/-- Semantic implication validity on superset-closed $N$-neighborhood frames implies global
truth-set inclusion in every superset-closed $N$-neighborhood model. -/
theorem truthSet_subset_of_valid_imp {W : Type w} {M : NModel W V} (hF : M.frame.IsSupersetClosed)
    {A B : WFForm V} (h : WFForm.Entails.{u, w} ∅ (A.imp B)) :
    A.truthSet M ⊆ B.truthSet M := by
  have hroot := h (rootExtendNModel M).frame (isSupersetClosed_rootExtendNFrame hF)
    (rootExtendNModel M).val none (fun C hC ↦ False.elim hC)
  rw [WFForm.satisfies_imp, frame_rootExtendNModel, nbhd_rootExtendNFrame_none,
    Set.mem_singleton_iff] at hroot
  intro v hv
  have hv' : some v ∈ A.truthSet (rootExtendNModel M) := by
    rw [← preimage_truthSet_rootExtendNModel M A] at hv
    exact hv
  have huniv : some v ∈ (A.truthSet (rootExtendNModel M))ᶜ ∪ B.truthSet (rootExtendNModel M) :=
    hroot ▸ Set.mem_univ (some v)
  rcases huniv with hnotA | hB
  · exact False.elim (hnotA hv')
  · rw [← preimage_truthSet_rootExtendNModel M B]
    exact hB

private theorem satisfies_imp_of_truthSet_subset {W : Type w} (M : NModel W V) (w : W)
    {A B : WFForm V} (hsub : A.truthSet M ⊆ B.truthSet M) :
    (A.imp B).Satisfies M w := by
  rw [WFForm.satisfies_imp]
  have huniv : (A.truthSet M)ᶜ ∪ B.truthSet M = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact or_iff_not_imp_left.mpr (fun hv ↦ hsub (not_not.mp hv))
  rw [huniv]
  exact M.frame.univ_mem w

private theorem isWFAxiom_sound {A : WFForm V} (h : IsWFAxiom A) :
    WFForm.Entails.{u, w} ∅ A := by
  intro W F _ val w _
  let M : NModel W V := ⟨F, val⟩
  change A.Satisfies M w
  rcases h with ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ | ⟨B, C, rfl⟩ |
    ⟨B, C, D, rfl⟩ | ⟨B, rfl⟩ | ⟨B, rfl⟩
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ Or.inl hv)
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ Or.inr hv)
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ hv.1)
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ hv.2)
  · refine satisfies_imp_of_truthSet_subset M w (fun v hv ↦ ?_)
    rcases hv with ⟨hvB, hvC | hvD⟩
    · exact Or.inl ⟨hvB, hvC⟩
    · exact Or.inr ⟨hvB, hvD⟩
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ hv)
  · exact satisfies_imp_of_truthSet_subset M w (fun v hv ↦ False.elim hv)

/-- Soundness of Hilbert derivability $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$ with respect to
local semantic entailment over superset-closed $N$-neighborhood frames. -/
theorem wfDerives_sound {Γ : Set (WFForm V)} {A : WFForm V} (h : WFDerives Γ A) :
    WFForm.Entails.{u, w} Γ A := by
  induction h with
  | mem hA =>
    intro W F _ val w hΓ
    exact hΓ _ hA
  | ax hAx =>
    intro W F hF val w _
    exact isWFAxiom_sound hAx F hF val w (fun B hB ↦ False.elim hB)
  | mp _ _ ih1 ih2 =>
    intro W F hF val w hΓ
    exact truthSet_subset_of_valid_imp hF ih2 (ih1 F hF val w hΓ)
  | af _ ih1 =>
    intro W F hF val w _
    refine satisfies_imp_of_truthSet_subset ⟨F, val⟩ w (fun v _ ↦ ?_)
    exact ih1 F hF val v (fun C hC ↦ False.elim hC)
  | imp_trans _ _ ih1 ih2 =>
    intro W F hF val w _
    exact satisfies_imp_of_truthSet_subset ⟨F, val⟩ w
      ((truthSet_subset_of_valid_imp hF ih1).trans (truthSet_subset_of_valid_imp hF ih2))
  | imp_and _ _ ih1 ih2 =>
    intro W F hF val w _
    refine satisfies_imp_of_truthSet_subset ⟨F, val⟩ w (fun v hv ↦ ?_)
    exact ⟨truthSet_subset_of_valid_imp hF ih1 hv, truthSet_subset_of_valid_imp hF ih2 hv⟩
  | or_imp _ _ ih1 ih2 =>
    intro W F hF val w _
    refine satisfies_imp_of_truthSet_subset ⟨F, val⟩ w (fun v hv ↦ ?_)
    rcases hv with hv | hv
    · exact truthSet_subset_of_valid_imp hF ih1 hv
    · exact truthSet_subset_of_valid_imp hF ih2 hv
  | and_intro _ _ ih1 ih2 =>
    intro W F hF val w hΓ
    exact ⟨ih1 F hF val w hΓ, ih2 F hF val w hΓ⟩
  | @ruleN2 A B C D _ _ ih1 ih2 =>
    intro W F hF val w _
    let M : NModel W V := ⟨F, val⟩
    have hsub1 : C.truthSet M ⊆ A.truthSet M ∪ D.truthSet M :=
      truthSet_subset_of_valid_imp hF ih1
    have hsub2 : C.truthSet M ∩ B.truthSet M ⊆ D.truthSet M :=
      truthSet_subset_of_valid_imp hF ih2
    refine satisfies_imp_of_truthSet_subset M w (fun v hvAB ↦ ?_)
    rw [WFForm.truthSet_imp, Set.mem_ofPred_eq] at hvAB ⊢
    refine hF v hvAB (fun u hu ↦ ?_)
    by_cases huC : u ∈ C.truthSet M
    · refine Or.inr ?_
      rcases hu with huA | huB
      · exact (hsub1 huC).resolve_left huA
      · exact hsub2 ⟨huC, huB⟩
    · exact Or.inl huC

/-- Soundness of Hilbert theoremhood $\vdash_{\mathsf{WF_{N_2}}} A$ with respect to validity in
all superset-closed $N$-neighborhood frames. -/
theorem wfProves_sound {A : WFForm V} (h : WFProves A) : WFForm.Valid.{u, w} A :=
  wfDerives_sound h

end Soundness

/-! ### Prime Theories, Canonical Model, and Strong Completeness -/

/-- Consistency of $\mathsf{WF_{N_2}}$: $\bot$ is not provable. -/
theorem not_wfProves_bot : ¬ WFProves (WFForm.bot : WFForm V) := by
  intro hbot
  exact wfProves_sound (W := Bool) hbot WFForm.twoWorldPrincipalNFrame
    WFForm.isSupersetClosed_twoWorldPrincipalNFrame (fun _ ↦ ∅) true
    (fun C hC ↦ False.elim hC)

/-- A set of formulas `Δ` is a *prime theory* of $\mathsf{WF_{N_2}}$ if it is consistent
($\bot \notin \Delta$), deductively closed under `WFDerives`, and prime with respect to
disjunction. -/
def IsPrimeTheory (Δ : Set (WFForm V)) : Prop :=
  (WFForm.bot : WFForm V) ∉ Δ ∧
  (∀ {A : WFForm V}, WFDerives Δ A → A ∈ Δ) ∧
  (∀ {A B : WFForm V}, A.or B ∈ Δ → A ∈ Δ ∨ B ∈ Δ)

/-- Definitional expansion of `IsPrimeTheory`. -/
lemma isPrimeTheory_def (Δ : Set (WFForm V)) :
    IsPrimeTheory Δ =
      ((WFForm.bot : WFForm V) ∉ Δ ∧
      (∀ {A : WFForm V}, WFDerives Δ A → A ∈ Δ) ∧
      (∀ {A B : WFForm V}, A.or B ∈ Δ → A ∈ Δ ∨ B ∈ Δ)) := rfl

/-- Characterization of `IsPrimeTheory`. -/
@[simp, grind =] theorem isPrimeTheory_iff {Δ : Set (WFForm V)} :
    IsPrimeTheory Δ ↔
      (WFForm.bot : WFForm V) ∉ Δ ∧
      (∀ {A : WFForm V}, WFDerives Δ A → A ∈ Δ) ∧
      (∀ {A B : WFForm V}, A.or B ∈ Δ → A ∈ Δ ∨ B ∈ Δ) := Iff.rfl

namespace IsPrimeTheory

/-- Deductive closure of a prime theory under `WFDerives`. -/
theorem wfDerives_mem {Δ : Set (WFForm V)} (hΔ : IsPrimeTheory Δ) {A : WFForm V}
    (h : WFDerives Δ A) : A ∈ Δ :=
  hΔ.2.1 h

/-- Every theorem of $\mathsf{WF_{N_2}}$ belongs to every prime theory. -/
theorem wfProves_mem {Δ : Set (WFForm V)} (hΔ : IsPrimeTheory Δ) {A : WFForm V}
    (h : WFProves A) : A ∈ Δ :=
  hΔ.wfDerives_mem (h.wfDerives Δ)

/-- Closure of a prime theory under provable strict implication. -/
theorem mp {Δ : Set (WFForm V)} (hΔ : IsPrimeTheory Δ) {A B : WFForm V}
    (hA : A ∈ Δ) (hAB : WFProves (A.imp B)) : B ∈ Δ :=
  hΔ.wfDerives_mem (.mp (.mem hA) hAB)

/-- Conjunction membership inside a prime theory. -/
theorem and_mem_iff {Δ : Set (WFForm V)} (hΔ : IsPrimeTheory Δ) (A B : WFForm V) :
    A.and B ∈ Δ ↔ A ∈ Δ ∧ B ∈ Δ :=
  ⟨fun h ↦ ⟨hΔ.mp h (WFProves.and_elim_left A B), hΔ.mp h (WFProves.and_elim_right A B)⟩,
   fun ⟨hA, hB⟩ ↦ hΔ.wfDerives_mem (.and_intro (.mem hA) (.mem hB))⟩

/-- Disjunction membership inside a prime theory. -/
theorem or_mem_iff {Δ : Set (WFForm V)} (hΔ : IsPrimeTheory Δ) (A B : WFForm V) :
    A.or B ∈ Δ ↔ A ∈ Δ ∨ B ∈ Δ :=
  ⟨hΔ.2.2, fun h ↦ h.elim
    (fun hA ↦ hΔ.mp hA (WFProves.or_intro_left A B))
    (fun hB ↦ hΔ.mp hB (WFProves.or_intro_right A B))⟩

end IsPrimeTheory

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (l : List β) (hl : ∀ x ∈ l, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ l, x ∈ U := by
  induction l with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun x hx ↦ False.elim (List.not_mem_nil hx)⟩
  | cons a tl ih =>
    rcases hl a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, htlU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦ (List.mem_cons.mp hx).elim
      (fun hEq ↦ hEq ▸ hU₁W haU₁) (fun hxtl ↦ hU₂W (htlU₂ x hxtl))⟩

private lemma exists_list_insert_imp {Δ : Set (WFForm V)} {A C : WFForm V}
    (h : WFDerives (insert A Δ) C) :
    ∃ l : List (WFForm V), (∀ X ∈ l, X ∈ Δ) ∧
      WFProves ((A.and (WFForm.conjList l)).imp C) := by
  classical
  obtain ⟨l, hl, hp⟩ := wfDerives_iff_exists_list.mp h
  let l' := l.filter (fun X ↦ decide (X ≠ A))
  refine ⟨l', fun X hX ↦ ?_, ?_⟩
  · have hmem := List.mem_filter.mp hX
    have hne : X ≠ A := by simpa using hmem.2
    exact (Set.mem_insert_iff.mp (hl X hmem.1)).resolve_left hne
  · have hsub : l ⊆ A :: l' := by
      intro X hX
      by_cases hXA : X = A
      · exact hXA ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem A (List.mem_filter.mpr ⟨hX, by simpa using hXA⟩)
    exact ((WFProves.conjList_cons A l').imp_trans (WFProves.conjList_imp_of_subset hsub)).imp_trans
      hp

/-- Lindenbaum-style prime theory extension lemma via Zorn's Lemma: if $\Gamma
\nvdash_{\mathsf{WF_{N_2}}} C$, there exists a prime theory $\Delta \supseteq \Gamma$ with
$C \notin \Delta$. -/
theorem exists_primeTheory_superset {Γ : Set (WFForm V)} {C : WFForm V}
    (hnot : ¬ WFDerives Γ C) :
    ∃ Δ : Set (WFForm V), Γ ⊆ Δ ∧ IsPrimeTheory Δ ∧ C ∉ Δ := by
  let S : Set (Set (WFForm V)) := {Δ | Γ ⊆ Δ ∧ ¬ WFDerives Δ C}
  have hZorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc
    by_cases hne : c.Nonempty
    · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
      · rcases hne with ⟨s₀, hs₀⟩
        exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
      · intro hder
        obtain ⟨l, hl, hp⟩ := wfDerives_iff_exists_list.mp hder
        rcases exists_mem_chain_of_list_subset_sUnion hc hne l hl with ⟨U, hUc, hU⟩
        exact (hcS hUc).2 (wfDerives_iff_exists_list.mpr ⟨l, hU, hp⟩)
    · refine ⟨Γ, ⟨Set.Subset.rfl, hnot⟩, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩
  obtain ⟨Δ, ⟨hΓΔ, hΔnot⟩, hmax⟩ := zorn_subset S hZorn
  have hclosed : ∀ {A : WFForm V}, WFDerives Δ A → A ∈ Δ := by
    intro A hA
    have hnot' : ¬ WFDerives (insert A Δ) C := fun hC ↦ hΔnot (hA.cut_self hC)
    have heq : insert A Δ = Δ := Set.Subset.antisymm
      (hmax ⟨hΓΔ.trans (Set.subset_insert A Δ), hnot'⟩ (Set.subset_insert A Δ))
      (Set.subset_insert A Δ)
    exact heq ▸ Set.mem_insert A Δ
  have hbot : (WFForm.bot : WFForm V) ∉ Δ := by
    intro hmem
    exact hΔnot (.mp (.mem hmem) (WFProves.bot_elim C))
  have hprime : ∀ {A B : WFForm V}, A.or B ∈ Δ → A ∈ Δ ∨ B ∈ Δ := by
    intro A B hAB
    by_cases hA : A ∈ Δ
    · exact Or.inl hA
    · by_cases hB : B ∈ Δ
      · exact Or.inr hB
      · exfalso
        have hderA : WFDerives (insert A Δ) C := by
          by_contra hnotA
          have heq := Set.Subset.antisymm
            (hmax ⟨hΓΔ.trans (Set.subset_insert A Δ), hnotA⟩ (Set.subset_insert A Δ))
            (Set.subset_insert A Δ)
          exact hA (heq ▸ Set.mem_insert A Δ)
        have hderB : WFDerives (insert B Δ) C := by
          by_contra hnotB
          have heq := Set.Subset.antisymm
            (hmax ⟨hΓΔ.trans (Set.subset_insert B Δ), hnotB⟩ (Set.subset_insert B Δ))
            (Set.subset_insert B Δ)
          exact hB (heq ▸ Set.mem_insert B Δ)
        obtain ⟨l₁, hl₁, hp₁⟩ := exists_list_insert_imp hderA
        obtain ⟨l₂, hl₂, hp₂⟩ := exists_list_insert_imp hderB
        let l := l₁ ++ l₂
        let D := WFForm.conjList l
        have hD : WFDerives Δ D :=
          (wfDerives_conjList l).mono (fun X hX ↦ (List.mem_append.mp hX).elim (hl₁ X) (hl₂ X))
        have hDC1 : WFProves ((D.and A).imp C) :=
          (WFProves.imp_and (WFProves.and_elim_right D A)
            ((WFProves.and_elim_left D A).imp_trans
              (WFProves.conjList_imp_of_subset
                (List.subset_append_left (l₁ := l₁) (l₂ := l₂))))).imp_trans hp₁
        have hDC2 : WFProves ((D.and B).imp C) :=
          (WFProves.imp_and (WFProves.and_elim_right D B)
            ((WFProves.and_elim_left D B).imp_trans
              (WFProves.conjList_imp_of_subset
                (List.subset_append_right (l₁ := l₁) (l₂ := l₂))))).imp_trans hp₂
        have hDAC : WFProves ((D.and (A.or B)).imp C) :=
          (WFProves.and_or_distrib D A B).imp_trans (WFProves.or_imp hDC1 hDC2)
        exact hΔnot (.mp (.and_intro hD (.mem hAB)) hDAC)
  exact ⟨Δ, hΓΔ, ⟨hbot, hclosed, hprime⟩, fun hC ↦ hΔnot (.mem hC)⟩

/-- A world of the canonical $N$-neighborhood frame for $\mathsf{WF_{N_2}}$, consisting of a
prime deductively closed consistent theory `carrier : Set (WFForm V)`. -/
@[ext]
structure CanonicalWorld (V : Type u) where
  /-- Underlying set of formulas of the prime theory. -/
  carrier : Set (WFForm V)
  /-- Proof that `carrier` is a prime deductively closed consistent theory. -/
  isPrime : IsPrimeTheory carrier

/-- `CanonicalWorld V` is nonempty by consistency of $\mathsf{WF_{N_2}}$ and Lindenbaum's
extension lemma. -/
instance instNonemptyCanonicalWorld : Nonempty (CanonicalWorld V) := by
  obtain ⟨Δ, _, hΔ, _⟩ := exists_primeTheory_superset (not_wfProves_bot (V := V))
  exact ⟨⟨Δ, hΔ⟩⟩

/-- Canonical proof-set inclusion lemma: `{w | A ∈ w.carrier} ⊆ {w | B ∈ w.carrier}` if and
only if $\vdash_{\mathsf{WF_{N_2}}} A \rightarrow B$. -/
theorem proofSet_subset_iff (A B : WFForm V) :
    {w : CanonicalWorld V | A ∈ w.carrier} ⊆ {w : CanonicalWorld V | B ∈ w.carrier} ↔
      WFProves (A.imp B) := by
  constructor
  · intro hsub
    rw [← wfDerives_singleton_iff]
    by_contra hnot
    obtain ⟨Δ, hAΔ, hΔ, hBΔ⟩ := exists_primeTheory_superset hnot
    have hwA : (⟨Δ, hΔ⟩ : CanonicalWorld V) ∈ {w : CanonicalWorld V | A ∈ w.carrier} :=
      hAΔ (Set.mem_singleton A)
    exact hBΔ (hsub hwA)
  · intro hAB w hA
    exact w.isPrime.mp hA hAB

/-- The canonical $N$-neighborhood frame for $\mathsf{WF_{N_2}}$ over atomic propositions `V`. -/
def canonicalNFrame (V : Type u) : NFrame (CanonicalWorld V) :=
  NFrame.ofNbhd
    (fun w ↦ {X : Set (CanonicalWorld V) |
      ∃ A B : WFForm V, A.imp B ∈ w.carrier ∧
        {v : CanonicalWorld V | A ∈ v.carrier}ᶜ ∪
          {v : CanonicalWorld V | B ∈ v.carrier} ⊆ X})
    instNonemptyCanonicalWorld
    (fun w ↦ ⟨.bot, .bot, w.isPrime.wfProves_mem WFProves.top, Set.subset_univ _⟩)

/-- Definitional expansion of `canonicalNFrame`. -/
lemma canonicalNFrame_def (V : Type u) :
    canonicalNFrame V =
      NFrame.ofNbhd
        (fun w ↦ {X : Set (CanonicalWorld V) |
          ∃ A B : WFForm V, A.imp B ∈ w.carrier ∧
            {v : CanonicalWorld V | A ∈ v.carrier}ᶜ ∪
              {v : CanonicalWorld V | B ∈ v.carrier} ⊆ X})
        instNonemptyCanonicalWorld
        (fun w ↦ ⟨.bot, .bot, w.isPrime.wfProves_mem WFProves.top, Set.subset_univ _⟩) := rfl

/-- Characterization of local neighborhoods in `canonicalNFrame V`. -/
@[simp, grind =] theorem nbhd_canonicalNFrame (V : Type u) (w : CanonicalWorld V) :
    (canonicalNFrame V).nbhd w =
      {X : Set (CanonicalWorld V) |
        ∃ A B : WFForm V, A.imp B ∈ w.carrier ∧
          {v : CanonicalWorld V | A ∈ v.carrier}ᶜ ∪
            {v : CanonicalWorld V | B ∈ v.carrier} ⊆ X} := rfl

/-- The canonical $N$-neighborhood frame `canonicalNFrame V` is closed under supersets. -/
theorem isSupersetClosed_canonicalNFrame (V : Type u) :
    (canonicalNFrame V).IsSupersetClosed := by
  intro w X Y hX hXY
  rcases hX with ⟨A, B, hAB, hsub⟩
  exact ⟨A, B, hAB, hsub.trans hXY⟩

/-- The canonical $N$-neighborhood model for $\mathsf{WF_{N_2}}$ over atomic propositions `V`. -/
def canonicalNModel (V : Type u) : NModel (CanonicalWorld V) V where
  frame := canonicalNFrame V
  val p := {w : CanonicalWorld V | WFForm.var p ∈ w.carrier}

/-- Definitional expansion of `canonicalNModel`. -/
lemma canonicalNModel_def (V : Type u) :
    canonicalNModel V =
      ⟨canonicalNFrame V, fun p ↦ {w : CanonicalWorld V | WFForm.var p ∈ w.carrier}⟩ := rfl

/-- Underlying frame of `canonicalNModel V` is `canonicalNFrame V`. -/
@[simp, grind =] theorem frame_canonicalNModel (V : Type u) :
    (canonicalNModel V).frame = canonicalNFrame V := rfl

/-- Valuation of `canonicalNModel V` on variable `p` is `{w | WFForm.var p ∈ w.carrier}`. -/
@[simp, grind =] theorem val_canonicalNModel (V : Type u) (p : V) :
    (canonicalNModel V).val p = {w : CanonicalWorld V | WFForm.var p ∈ w.carrier} := rfl

/-- Truth Lemma for `canonicalNModel V`: every formula $A$ is satisfied at a canonical world $w$
if and only if $A \in w.\mathrm{carrier}$. -/
theorem satisfies_canonicalNModel_iff (w : CanonicalWorld V) (A : WFForm V) :
    A.Satisfies (canonicalNModel V) w ↔ A ∈ w.carrier := by
  induction A generalizing w with
  | var p => simp [WFForm.satisfies_var]
  | bot =>
    simp only [WFForm.not_satisfies_bot, false_iff]
    exact w.isPrime.1
  | and B C ihB ihC =>
    rw [WFForm.satisfies_and, ihB w, ihC w, w.isPrime.and_mem_iff]
  | or B C ihB ihC =>
    rw [WFForm.satisfies_or, ihB w, ihC w, w.isPrime.or_mem_iff]
  | imp C D ihC ihD =>
    have htsC : C.truthSet (canonicalNModel V) = {v : CanonicalWorld V | C ∈ v.carrier} := by
      ext v; exact ihC v
    have htsD : D.truthSet (canonicalNModel V) = {v : CanonicalWorld V | D ∈ v.carrier} := by
      ext v; exact ihD v
    rw [WFForm.satisfies_imp, frame_canonicalNModel, nbhd_canonicalNFrame, htsC, htsD,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, B, hAB, hsub⟩
      have h1 : WFProves (C.imp (A.or D)) := by
        rw [← proofSet_subset_iff]
        intro v hvC
        rw [Set.mem_ofPred_eq, v.isPrime.or_mem_iff]
        by_cases hvA : A ∈ v.carrier
        · exact Or.inl hvA
        · refine Or.inr ?_
          have hv_in : v ∈ {u : CanonicalWorld V | A ∈ u.carrier}ᶜ ∪
              {u : CanonicalWorld V | B ∈ u.carrier} := Or.inl hvA
          rcases hsub hv_in with hv_notC | hvD
          · exact False.elim (hv_notC hvC)
          · exact hvD
      have h2 : WFProves ((C.and B).imp D) := by
        rw [← proofSet_subset_iff]
        intro v hvCB
        rw [Set.mem_ofPred_eq, v.isPrime.and_mem_iff] at hvCB
        have hv_in : v ∈ {u : CanonicalWorld V | A ∈ u.carrier}ᶜ ∪
            {u : CanonicalWorld V | B ∈ u.carrier} := Or.inr hvCB.2
        rcases hsub hv_in with hv_notC | hvD
        · exact False.elim (hv_notC hvCB.1)
        · exact hvD
      exact w.isPrime.mp hAB (WFProves.imp_ruleN2 h1 h2)
    · intro hCD
      exact ⟨C, D, hCD, Set.Subset.rfl⟩

/-- Truth set of any formula $A$ in `canonicalNModel V` is `{w | A ∈ w.carrier}`. -/
theorem truthSet_canonicalNModel (A : WFForm V) :
    A.truthSet (canonicalNModel V) = {w : CanonicalWorld V | A ∈ w.carrier} := by
  ext w
  exact satisfies_canonicalNModel_iff w A

/-- Strong completeness of $\mathsf{WF_{N_2}}$ with respect to superset-closed $N$-neighborhood
frames: if $\Gamma \Vdash A$, then $\Gamma \vdash_{\mathsf{WF_{N_2}}} A$. -/
theorem wfDerives_complete {Γ : Set (WFForm V)} {A : WFForm V}
    (h : WFForm.Entails.{u, u} Γ A) : WFDerives Γ A := by
  by_contra hnot
  obtain ⟨Δ, hΓΔ, hΔ, hAΔ⟩ := exists_primeTheory_superset hnot
  let w : CanonicalWorld V := ⟨Δ, hΔ⟩
  have hsat : A.Satisfies (canonicalNModel V) w :=
    h (canonicalNFrame V) (isSupersetClosed_canonicalNFrame V) (canonicalNModel V).val w
      (fun B hB ↦ (satisfies_canonicalNModel_iff w B).mpr (hΓΔ hB))
  exact hAΔ ((satisfies_canonicalNModel_iff w A).mp hsat)

/-- Soundness and strong completeness of local Hilbert derivability $\Gamma
\vdash_{\mathsf{WF_{N_2}}} A$ with respect to superset-closed $N$-neighborhood frames. -/
theorem wfDerives_iff_entails {Γ : Set (WFForm V)} {A : WFForm V} :
    WFDerives Γ A ↔ WFForm.Entails.{u, u} Γ A :=
  ⟨wfDerives_sound.{u, u}, wfDerives_complete⟩

/-- Soundness and completeness of Hilbert theoremhood $\vdash_{\mathsf{WF_{N_2}}} A$ with
respect to validity in superset-closed $N$-neighborhood frames. -/
theorem wfProves_iff_valid {A : WFForm V} :
    WFProves A ↔ WFForm.Valid.{u, u} A :=
  ⟨wfProves_sound.{u, u}, wfDerives_complete⟩

end Papers.arxiv_2501_02322
