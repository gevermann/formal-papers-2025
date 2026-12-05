module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, "The Disjunction-Free Fragment
   of D_2 is Three-Valued", arXiv:2501.00501v1, https://arxiv.org/abs/2501.00501v1 (EPTCS 415,
   2024, pp. 257-270, doi:10.4204/EPTCS.415.22). Original paper copyright (c) 2024 H. Omori,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2501_00501.Defs

import Mathlib.Order.Zorn

/-!
# Left Discussive Conjunction $\mathcal{L}_l^-$ and the Negation-Conditional Fragment

Formalization of two disjunction-free discussive logic variants from Sections 5.1 and 5.2 of
Hitoshi Omori, *The Disjunction-Free Fragment of $\mathbf{D}_2$ is Three-Valued*
(`arXiv:2501.00501v1`):

1. **Left discussive conjunction ($\mathcal{L}_l^-$)** in `Papers.arxiv_2501_00501.LeftD2Minus`:
   replaces right discussive conjunction $\land_d^r$ by left discussive conjunction $\land_d^l$,
   updating the Kripke clause, four- and three-valued truth tables (`FourVal.andL`,
   `ThreeVal.andL`), and replacing `(Ax9)` by `(Ax9')` $\sim(A \land_d^l B) \leftrightarrow_d
   (A \to_d \sim B)$.
2. **Negation-conditional fragment of $\mathcal{L}$** in `Papers.arxiv_2501_00501.NegImp`:
   restricts to connectives $\{\sim, \to_d\}$ with conjunction-free Hilbert axiomatization
   splitting `(Ax8)` into $\sim\sim A \to_d A$ and $A \to_d \sim\sim A$ and replacing `(Ax10)` by
   `(Ax10.1)`–`(Ax10.3)`.

For both systems, we establish three-valued soundness and strong completeness (via Schumm's
maximally non-trivial sets and canonical valuation), the four-to-three reduction, two-world Kripke
correspondence, Kripke soundness, and the full four-way equivalence between $\vdash$, $\models_3$,
$\models_4^-$, and $\models_d$.

## Main declarations

- `Papers.arxiv_2501_00501.FourVal.andL`, `Papers.arxiv_2501_00501.ThreeVal.andL`: four- and
  three-valued truth tables for left discussive conjunction $\land_d^l$.
- `Papers.arxiv_2501_00501.LeftD2Minus.LeftFormula`,
  `Papers.arxiv_2501_00501.LeftD2Minus.LeftFormula.equiv`,
  `Papers.arxiv_2501_00501.LeftD2Minus.forces`,
  `Papers.arxiv_2501_00501.LeftD2Minus.SemConsequenceD`,
  `Papers.arxiv_2501_00501.LeftD2Minus.LeftFormula.eval4`,
  `Papers.arxiv_2501_00501.LeftD2Minus.SemConsequence4`,
  `Papers.arxiv_2501_00501.LeftD2Minus.LeftFormula.eval3`,
  `Papers.arxiv_2501_00501.LeftD2Minus.SemConsequence3`,
  `Papers.arxiv_2501_00501.LeftD2Minus.IsAxiom`,
  `Papers.arxiv_2501_00501.LeftD2Minus.Provable`: syntax, Kripke, four-valued, three-valued
  semantics, and Hilbert calculus for $\mathcal{L}_l^-$.
- `Papers.arxiv_2501_00501.LeftD2Minus.provable_insert_iff`,
  `Papers.arxiv_2501_00501.LeftD2Minus.exists_isMaxNonTrivial_superset`,
  `Papers.arxiv_2501_00501.LeftD2Minus.IsMaxNonTrivial.eval3_canonVal_iff`,
  `Papers.arxiv_2501_00501.LeftD2Minus.provable_iff_semConsequence3`,
  `Papers.arxiv_2501_00501.LeftD2Minus.semConsequence3_of_semConsequence4`,
  `Papers.arxiv_2501_00501.LeftD2Minus.Provable.semConsequenceD`,
  `Papers.arxiv_2501_00501.LeftD2Minus.semConsequence3_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.LeftD2Minus.semConsequence4_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.LeftD2Minus.semConsequence3_iff_semConsequence4`,
  `Papers.arxiv_2501_00501.LeftD2Minus.provable_iff_semConsequenceD`: deduction theorem,
  canonical valuation, strong completeness, four-to-three reduction, Kripke soundness, and main
  equivalences for $\mathcal{L}_l^-$.
- `Papers.arxiv_2501_00501.NegImp.NegImpFormula`, `Papers.arxiv_2501_00501.NegImp.forces`,
  `Papers.arxiv_2501_00501.NegImp.SemConsequenceD`,
  `Papers.arxiv_2501_00501.NegImp.NegImpFormula.eval4`,
  `Papers.arxiv_2501_00501.NegImp.SemConsequence4`,
  `Papers.arxiv_2501_00501.NegImp.NegImpFormula.eval3`,
  `Papers.arxiv_2501_00501.NegImp.SemConsequence3`, `Papers.arxiv_2501_00501.NegImp.IsAxiom`,
  `Papers.arxiv_2501_00501.NegImp.Provable`,
  `Papers.arxiv_2501_00501.NegImp.Provable.neg_imp_iff`: syntax, semantics, conjunction-free
  Hilbert calculus, and unrestricted negated-implication characterization for the
  negation-conditional fragment of $\mathcal{L}$.
- `Papers.arxiv_2501_00501.NegImp.provable_insert_iff`,
  `Papers.arxiv_2501_00501.NegImp.exists_isMaxNonTrivial_superset`,
  `Papers.arxiv_2501_00501.NegImp.IsMaxNonTrivial.eval3_canonVal_iff`,
  `Papers.arxiv_2501_00501.NegImp.provable_iff_semConsequence3`,
  `Papers.arxiv_2501_00501.NegImp.semConsequence3_of_semConsequence4`,
  `Papers.arxiv_2501_00501.NegImp.Provable.semConsequenceD`,
  `Papers.arxiv_2501_00501.NegImp.semConsequence3_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.NegImp.semConsequence4_iff_semConsequenceD`,
  `Papers.arxiv_2501_00501.NegImp.semConsequence3_iff_semConsequence4`,
  `Papers.arxiv_2501_00501.NegImp.provable_iff_semConsequenceD`: deduction theorem, canonical
  valuation, strong completeness, four-to-three reduction, Kripke soundness, and main equivalences
  for the negation-conditional fragment of $\mathcal{L}$.

## Source correspondence

Corresponds to Sections 5.1 and 5.2 of `final_paper21_.tex`
(`arXiv:2501.00501v1`):
- Section 5.1 (`\label{subsec:left-discussive-conjunction}`, lines 429–504):
  - Kripke truth condition for $\land_d^l$ (line 439): `LeftD2Minus.forces`,
    `LeftD2Minus.forces_andL`.
  - Three- and four-valued truth tables for $\land_d^l$ (lines 445–460): `ThreeVal.andL`,
    `FourVal.andL`.
  - Axiom `(Ax9')` (`\label{ENKpqCpNq}`, line 463): `LeftD2Minus.IsAxiom.ax9'`.
  - Canonical valuation conjunction cases (lines 476–489):
    `LeftD2Minus.IsMaxNonTrivial.eval3_canonVal_iff`.
  - Kripke soundness and four-to-three reduction (lines 491–503):
    `LeftD2Minus.Provable.semConsequenceD`, `LeftD2Minus.semConsequence3_of_semConsequence4`,
    `LeftD2Minus.semConsequence3_iff_semConsequenceD`,
    `LeftD2Minus.semConsequence4_iff_semConsequenceD`,
    `LeftD2Minus.provable_iff_semConsequenceD`. (Note: at line 501, the prose sketch writes
    "and" and "or" in two intermediate steps where the truth table and inductive hypothesis yield
    "or" and "and"; the formal proof uses the exact truth-table equivalences.)
- Section 5.2 (`\label{subsec:non-discussive-conjunction}`, lines 505–544):
  - Negation-conditional truth tables (lines 509–524): `NegImp.NegImpFormula.eval3`,
    `NegImp.NegImpFormula.eval4`.
  - Axioms `(Ax10.1)`–`(Ax10.3)` (`\label{ENCpqKpNq1}`–`\label{ENCpqKpNq3}`, lines 536–538) and
    conjunction-free splitting of `(Ax8)` into $\sim\sim A \to_d A$ and $A \to_d \sim\sim A$:
    `NegImp.IsAxiom`.
  - Unrestricted equivalence $\Sigma \vdash \sim(A \to_d B) \iff \Sigma \vdash A \land
    \Sigma \vdash \sim B$ (line 540): `NegImp.Provable.neg_imp_iff`.
  - Completeness and main equivalences (lines 526–542):
    `NegImp.provable_iff_semConsequence3`, `NegImp.semConsequence3_iff_semConsequenceD`,
    `NegImp.semConsequence4_iff_semConsequenceD`, `NegImp.provable_iff_semConsequenceD`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00501

universe u v

/-! ### Left Discussive Conjunction Truth Tables on `FourVal` and `ThreeVal` -/

namespace FourVal

/-- Four-valued truth function for left discussive conjunction `∧_d^l`. -/
def andL : FourVal → FourVal → FourVal
  | a, b => match a with | .zero => .zero | _ => b

lemma andL_def (a b : FourVal) : a.andL b = match a with | .zero => .zero | _ => b := rfl

@[simp] lemma andL_zero_left (b : FourVal) : andL .zero b = .zero := rfl
@[simp] lemma andL_one_left (b : FourVal) : andL .one b = b := rfl
@[simp] lemma andL_i_left (b : FourVal) : andL .i b = b := rfl
@[simp] lemma andL_j_left (b : FourVal) : andL .j b = b := rfl
@[simp] lemma andL_zero_right (a : FourVal) : andL a .zero = .zero := by cases a <;> rfl

lemma andL_eq_one_iff {a b : FourVal} : a.andL b = .one ↔ a ≠ .zero ∧ b = .one := by
  cases a <;> cases b <;> simp

lemma andL_eq_zero_iff {a b : FourVal} : a.andL b = .zero ↔ a = .zero ∨ b = .zero := by
  cases a <;> cases b <;> simp

end FourVal

namespace ThreeVal

/-- Three-valued truth function for left discussive conjunction `∧_d^l`. -/
def andL : ThreeVal → ThreeVal → ThreeVal
  | a, b => match a with | .zero => .zero | _ => b

lemma andL_def (a b : ThreeVal) : a.andL b = match a with | .zero => .zero | _ => b := rfl

@[simp] lemma andL_zero_left (b : ThreeVal) : andL .zero b = .zero := rfl
@[simp] lemma andL_one_left (b : ThreeVal) : andL .one b = b := rfl
@[simp] lemma andL_i_left (b : ThreeVal) : andL .i b = b := rfl
@[simp] lemma andL_zero_right (a : ThreeVal) : andL a .zero = .zero := by cases a <;> rfl

lemma andL_eq_one_iff {a b : ThreeVal} : a.andL b = .one ↔ a ≠ .zero ∧ b = .one := by
  cases a <;> cases b <;> simp

lemma andL_eq_i_iff {a b : ThreeVal} : a.andL b = .i ↔ a ≠ .zero ∧ b = .i := by
  cases a <;> cases b <;> simp

lemma andL_eq_zero_iff {a b : ThreeVal} : a.andL b = .zero ↔ a = .zero ∨ b = .zero := by
  cases a <;> cases b <;> simp

end ThreeVal

/-! ### Shared Generic Machinery for Implicational Hilbert Calculi and Semantic Bridges -/

private def embedThreeToFourV : ThreeVal → FourVal
  | .one => .one
  | .i => .i
  | .zero => .zero

private lemma sem3_of_sem4_via_embed {F α : Type u} {eval4 : (α → FourVal) → F → FourVal}
    {eval3 : (α → ThreeVal) → F → ThreeVal}
    (heq0 : ∀ (v₀ : α → ThreeVal) (B : F),
      eval4 (embedThreeToFourV ∘ v₀) B = .zero ↔ eval3 v₀ B = .zero)
    {Γ : Set F} {A : F}
    (h : ∀ v : α → FourVal, (∀ B ∈ Γ, (eval4 v B).IsDesignated) → (eval4 v A).IsDesignated)
    (v₀ : α → ThreeVal) (hΓ : ∀ B ∈ Γ, (eval3 v₀ B).IsDesignated) :
    (eval3 v₀ A).IsDesignated := by
  have h4 : (eval4 (embedThreeToFourV ∘ v₀) A).IsDesignated :=
    h (embedThreeToFourV ∘ v₀) fun B hB ↦ by
      rw [FourVal.isDesignated_def, ne_eq, heq0]
      exact hΓ B hB
  rw [FourVal.isDesignated_def, ne_eq, heq0] at h4
  exact h4

private lemma exists_forces_imp_of_or {W : Type v} (hne : Nonempty W) {PA PB : W → Prop} :
    (∃ w : W, (∀ x : W, ¬ PA x) ∨ PB w) ↔ ((∃ w : W, PA w) → (∃ w : W, PB w)) := by
  constructor
  · rintro ⟨w, hnoA | hwB⟩ ⟨x, hxA⟩
    · exact False.elim (hnoA x hxA)
    · exact ⟨w, hwB⟩
  · intro h
    classical
    by_cases hA : ∃ w : W, PA w
    · rcases h hA with ⟨w, hwB⟩; exact ⟨w, Or.inr hwB⟩
    · rcases hne with ⟨w₀⟩; exact ⟨w₀, Or.inl fun x hx ↦ hA ⟨x, hx⟩⟩

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type u} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    refine ⟨W, hW, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact hU₁W haU₁
    · exact hU₂W (hLU₂ x hxL)

private lemma zorn_maxNonTrivial {F : Type u} {Prv : Set F → F → Prop} {imp : F → F → F}
    (hhyp : ∀ {Γ A}, A ∈ Γ → Prv Γ A)
    (hmono : ∀ {Γ₁ Γ₂}, Γ₁ ⊆ Γ₂ → ∀ {A}, Prv Γ₁ A → Prv Γ₂ A)
    (hmp : ∀ {Γ A B}, Prv Γ (imp A B) → Prv Γ A → Prv Γ B)
    (hded : ∀ Γ A B, Prv (insert A Γ) B ↔ Prv Γ (imp A B))
    (hcompact : ∀ Γ A, Prv Γ A → ∃ L : List F, (∀ B ∈ L, B ∈ Γ) ∧ Prv {B | B ∈ L} A)
    (hax3 : ∀ Γ A B, Prv Γ (imp (imp (imp A B) A) A))
    {Γ : Set F} {A : F} (h : ¬ Prv Γ A) :
    ∃ M, Γ ⊆ M ∧ ((∃ C, ¬ Prv M C) ∧ ∀ C, C ∉ M → ∀ B, Prv (insert C M) B) ∧ A ∉ M := by
  let fam : Set (Set F) := {T | Γ ⊆ T ∧ ¬ Prv T A}
  have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩
      exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hprov
      rcases hcompact (⋃₀ c) A hprov with ⟨L, hLsub, hLprov⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne L hLsub with ⟨U, hUc, hLU⟩
      exact (hc hUc).2 (hmono (fun x hx ↦ hLU x hx) hLprov)
  rcases zorn_subset_nonempty fam hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨M, hΓM, hmax⟩
  have hM_sub : Γ ⊆ M := hmax.prop.1
  have hM_not_A : ¬ Prv M A := hmax.prop.2
  have himpA : ∀ {X : F}, X ∉ M → Prv M (imp X A) := by
    intro X hX
    rw [← hded]
    by_contra hnot
    have hle := hmax.le_of_ge ⟨hM_sub.trans (Set.subset_insert X M), hnot⟩ (Set.subset_insert X M)
    exact hX (hle (Set.mem_insert X M))
  refine ⟨M, hΓM, ⟨⟨A, hM_not_A⟩, fun C hC B ↦ ?_⟩, fun hA ↦ hM_not_A (hhyp hA)⟩
  by_contra hnotCB
  have hCB_not_mem : imp C B ∉ M := fun hmem ↦ hnotCB ((hded M C B).mpr (hhyp hmem))
  have hAB_imp_A : Prv M (imp (imp A B) A) := by
    rw [← hded]
    have hCA' := hmono (Set.subset_insert (imp A B) M) (himpA hC)
    have hCB' : Prv (insert (imp A B) M) (imp C B) := by
      rw [← hded]
      exact hmp (hmono (Set.subset_insert C _) (hhyp (Set.mem_insert (imp A B) M)))
        (hmp (hmono (Set.subset_insert C _) hCA') (hhyp (Set.mem_insert C _)))
    exact hmp (hmono (Set.subset_insert (imp A B) M) (himpA hCB_not_mem)) hCB'
  exact hM_not_A (hmp (hax3 M A B) hAB_imp_A)

private lemma val_ofFourVal_split {α : Type u} (val4 : α → FourVal) (p : α) :
    ((D2Model.ofFourVal.{u, v} val4).val (.up true) p = true ↔
        val4 p = .one ∨ val4 p = .i) ∧
      ((D2Model.ofFourVal.{u, v} val4).val (.up false) p = true ↔
        val4 p = .one ∨ val4 p = .j) := by
  change ((val4 p == .one || val4 p == .i) = true ↔ _) ∧
    ((val4 p == .one || val4 p == .j) = true ↔ _)
  constructor <;> cases val4 p <;> simp

private lemma exists_uliftBool_iff_ne_zero (P : ULift.{v} Bool → Prop) {x : FourVal}
    (h1 : P (.up true) ↔ x = .one ∨ x = .i) (h2 : P (.up false) ↔ x = .one ∨ x = .j) :
    (∃ w : ULift.{v} Bool, P w) ↔ x ≠ .zero := by
  constructor
  · rintro ⟨⟨b⟩, hb⟩
    cases b
    · rcases h2.mp hb with h | h <;> simp [h]
    · rcases h1.mp hb with h | h <;> simp [h]
  · intro hnz
    cases hx : x with
    | one => exact ⟨.up true, h1.mpr (Or.inl hx)⟩
    | i => exact ⟨.up true, h1.mpr (Or.inr hx)⟩
    | j => exact ⟨.up false, h2.mpr (Or.inr hx)⟩
    | zero => exact False.elim (hnz hx)

private lemma forall_not_uliftBool_iff_eq_zero (P : ULift.{v} Bool → Prop) {x : FourVal}
    (h1 : P (.up true) ↔ x = .one ∨ x = .i) (h2 : P (.up false) ↔ x = .one ∨ x = .j) :
    (∀ w : ULift.{v} Bool, ¬ P w) ↔ x = .zero := by
  have hex := exists_uliftBool_iff_ne_zero P h1 h2
  constructor
  · intro hall
    by_contra hnz
    rcases hex.mpr hnz with ⟨w, hw⟩
    exact hall w hw
  · intro hz w hw
    exact (hex.mp ⟨w, hw⟩) hz

/-! ### Section 5.1: Left Discussive Conjunction $\mathcal{L}_l^-$ -/

namespace LeftD2Minus

/-- Propositional formulas of the disjunction-free left-conjunction language $\mathcal{L}_l^-$
over a variable type `α`. -/
inductive LeftFormula (α : Type u) : Type u
  /-- Propositional variable `p`. -/
  | var : α → LeftFormula α
  /-- Negation `~A`. -/
  | neg : LeftFormula α → LeftFormula α
  /-- Left discussive conjunction `A ∧_d^l B`. -/
  | andL : LeftFormula α → LeftFormula α → LeftFormula α
  /-- Discussive implication `A →_d B`. -/
  | imp : LeftFormula α → LeftFormula α → LeftFormula α
  deriving DecidableEq, Repr

namespace LeftFormula

variable {α : Type u}

/-- Derived discussive biconditional `A ↔_d B := (A →_d B) ∧_d^l (B →_d A)` in
$\mathcal{L}_l^-$. -/
def equiv (A B : LeftFormula α) : LeftFormula α := (A.imp B).andL (B.imp A)

lemma equiv_def (A B : LeftFormula α) : A.equiv B = (A.imp B).andL (B.imp A) := rfl

/-- Four-valued semantic evaluation of a formula in $\mathcal{L}_l^-$ under `v : α → FourVal`. -/
def eval4 (v : α → FourVal) : LeftFormula α → FourVal
  | .var p => v p
  | .neg A => (A.eval4 v).neg
  | .andL A B => (A.eval4 v).andL (B.eval4 v)
  | .imp A B => (A.eval4 v).imp (B.eval4 v)

lemma eval4_def (v : α → FourVal) (A : LeftFormula α) :
    A.eval4 v = match A with
      | .var p => v p
      | .neg B => (B.eval4 v).neg
      | .andL B C => (B.eval4 v).andL (C.eval4 v)
      | .imp B C => (B.eval4 v).imp (C.eval4 v) := by cases A <;> rfl

@[simp, grind =] lemma eval4_var (v : α → FourVal) (p : α) : (var p).eval4 v = v p := rfl
@[simp, grind =] lemma eval4_neg (v : α → FourVal) (A : LeftFormula α) :
    (neg A).eval4 v = (A.eval4 v).neg := rfl
@[simp, grind =] lemma eval4_andL (v : α → FourVal) (A B : LeftFormula α) :
    (andL A B).eval4 v = (A.eval4 v).andL (B.eval4 v) := rfl
@[simp, grind =] lemma eval4_imp (v : α → FourVal) (A B : LeftFormula α) :
    (imp A B).eval4 v = (A.eval4 v).imp (B.eval4 v) := rfl
@[simp, grind =] lemma eval4_equiv (v : α → FourVal) (A B : LeftFormula α) :
    (A.equiv B).eval4 v = ((A.eval4 v).imp (B.eval4 v)).andL ((B.eval4 v).imp (A.eval4 v)) := rfl

/-- Three-valued semantic evaluation of a formula in $\mathcal{L}_l^-$ under
`v : α → ThreeVal`. -/
def eval3 (v : α → ThreeVal) : LeftFormula α → ThreeVal
  | .var p => v p
  | .neg A => (A.eval3 v).neg
  | .andL A B => (A.eval3 v).andL (B.eval3 v)
  | .imp A B => (A.eval3 v).imp (B.eval3 v)

lemma eval3_def (v : α → ThreeVal) (A : LeftFormula α) :
    A.eval3 v = match A with
      | .var p => v p
      | .neg B => (B.eval3 v).neg
      | .andL B C => (B.eval3 v).andL (C.eval3 v)
      | .imp B C => (B.eval3 v).imp (C.eval3 v) := by cases A <;> rfl

@[simp, grind =] lemma eval3_var (v : α → ThreeVal) (p : α) : (var p).eval3 v = v p := rfl
@[simp, grind =] lemma eval3_neg (v : α → ThreeVal) (A : LeftFormula α) :
    (neg A).eval3 v = (A.eval3 v).neg := rfl
@[simp, grind =] lemma eval3_andL (v : α → ThreeVal) (A B : LeftFormula α) :
    (andL A B).eval3 v = (A.eval3 v).andL (B.eval3 v) := rfl
@[simp, grind =] lemma eval3_imp (v : α → ThreeVal) (A B : LeftFormula α) :
    (imp A B).eval3 v = (A.eval3 v).imp (B.eval3 v) := rfl
@[simp, grind =] lemma eval3_equiv (v : α → ThreeVal) (A B : LeftFormula α) :
    (A.equiv B).eval3 v = ((A.eval3 v).imp (B.eval3 v)).andL ((B.eval3 v).imp (A.eval3 v)) := rfl

end LeftFormula

/-- Kripke satisfaction in a $\mathbf{D}_2^-$-model `M` at world `w` for $\mathcal{L}_l^-$, using
the left discussive conjunction condition
$v(w, A \land_d^l B) = 1 \iff (\exists x \in W,\, v(x, A) = 1) \land v(w, B) = 1$. -/
def forces {α : Type u} (M : D2Model.{u, v} α) : M.W → LeftFormula α → Prop
  | w, .var p => M.val w p = true
  | w, .neg A => ¬ forces M w A
  | w, .andL A B => (∃ x : M.W, forces M x A) ∧ forces M w B
  | w, .imp A B => (∀ x : M.W, ¬ forces M x A) ∨ forces M w B

lemma forces_def {α : Type u} (M : D2Model.{u, v} α) (w : M.W) (A : LeftFormula α) :
    forces M w A = match A with
      | .var p => M.val w p = true
      | .neg B => ¬ forces M w B
      | .andL B C => (∃ x : M.W, forces M x B) ∧ forces M w C
      | .imp B C => (∀ x : M.W, ¬ forces M x B) ∨ forces M w C := by cases A <;> rfl

@[simp, grind =] lemma forces_var {α : Type u} (M : D2Model.{u, v} α) (w : M.W) (p : α) :
    forces M w (.var p) ↔ M.val w p = true := Iff.rfl
@[simp, grind =] lemma forces_neg {α : Type u} (M : D2Model.{u, v} α) (w : M.W)
    (A : LeftFormula α) : forces M w (.neg A) ↔ ¬ forces M w A := Iff.rfl
@[simp, grind =] lemma forces_andL {α : Type u} (M : D2Model.{u, v} α) (w : M.W)
    (A B : LeftFormula α) :
    forces M w (.andL A B) ↔ (∃ x : M.W, forces M x A) ∧ forces M w B := Iff.rfl
@[simp, grind =] lemma forces_imp {α : Type u} (M : D2Model.{u, v} α) (w : M.W)
    (A B : LeftFormula α) :
    forces M w (.imp A B) ↔ (∀ x : M.W, ¬ forces M x A) ∨ forces M w B := Iff.rfl

lemma exists_forces_andL_iff {α : Type u} (M : D2Model.{u, v} α) (A B : LeftFormula α) :
    (∃ w : M.W, forces M w (.andL A B)) ↔
      (∃ w : M.W, forces M w A) ∧ (∃ w : M.W, forces M w B) := by
  simp only [forces_andL]
  exact ⟨fun ⟨w, hA, hwB⟩ ↦ ⟨hA, ⟨w, hwB⟩⟩, fun ⟨hA, ⟨w, hwB⟩⟩ ↦ ⟨w, hA, hwB⟩⟩

lemma exists_forces_imp_iff {α : Type u} (M : D2Model.{u, v} α) (A B : LeftFormula α) :
    (∃ w : M.W, forces M w (.imp A B)) ↔
      ((∃ w : M.W, forces M w A) → (∃ w : M.W, forces M w B)) :=
  exists_forces_imp_of_or M.nonempty

lemma exists_forces_equiv_iff {α : Type u} (M : D2Model.{u, v} α) (A B : LeftFormula α) :
    (∃ w : M.W, forces M w (A.equiv B)) ↔
      ((∃ w : M.W, forces M w A) ↔ (∃ w : M.W, forces M w B)) := by
  rw [LeftFormula.equiv_def, exists_forces_andL_iff, exists_forces_imp_iff, exists_forces_imp_iff]
  exact iff_iff_implies_and_implies.symm

/-- Discussive Kripke semantic consequence $\Gamma \models_d A$ for $\mathcal{L}_l^-$. -/
def SemConsequenceD.{u', v'} {α : Type u'} (Γ : Set (LeftFormula α)) (A : LeftFormula α) : Prop :=
  ∀ M : D2Model.{u', v'} α, (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A

lemma semConsequenceD_def {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequenceD.{u, v} Γ A =
      (∀ M : D2Model.{u, v} α, (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A) :=
  rfl

lemma semConsequenceD_iff {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequenceD.{u, v} Γ A ↔
      ∀ M : D2Model.{u, v} α, (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A :=
  Iff.rfl

/-- Four-valued semantic consequence $\Gamma \models_4^- A$ for $\mathcal{L}_l^-$. -/
def SemConsequence4 {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) : Prop :=
  ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated

lemma semConsequence4_def {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence4 Γ A =
      (∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated) := rfl

lemma semConsequence4_iff {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence4 Γ A ↔
      ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated := Iff.rfl

/-- Three-valued semantic consequence $\Gamma \models_3 A$ for $\mathcal{L}_l^-$. -/
def SemConsequence3 {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) : Prop :=
  ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated

lemma semConsequence3_def {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence3 Γ A =
      (∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated) := rfl

lemma semConsequence3_iff {α : Type u} (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence3 Γ A ↔
      ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated := Iff.rfl

private lemma forces_ofFourVal_neg {α : Type u} (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B : LeftFormula α) :
    forces (D2Model.ofFourVal.{u, v} val4) w (.neg B) ↔
      ¬ forces (D2Model.ofFourVal.{u, v} val4) w B := Iff.rfl

private lemma forces_ofFourVal_andL {α : Type u} (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B C : LeftFormula α) :
    forces (D2Model.ofFourVal.{u, v} val4) w (.andL B C) ↔
      (∃ x : ULift.{v} Bool, forces (D2Model.ofFourVal.{u, v} val4) x B) ∧
        forces (D2Model.ofFourVal.{u, v} val4) w C := Iff.rfl

private lemma forces_ofFourVal_imp {α : Type u} (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B C : LeftFormula α) :
    forces (D2Model.ofFourVal.{u, v} val4) w (.imp B C) ↔
      (∀ x : ULift.{v} Bool, ¬ forces (D2Model.ofFourVal.{u, v} val4) x B) ∨
        forces (D2Model.ofFourVal.{u, v} val4) w C := Iff.rfl

private lemma forces_ofFourVal_split {α : Type u} (val4 : α → FourVal) (A : LeftFormula α) :
    (forces (D2Model.ofFourVal.{u, v} val4) (.up true) A ↔
        A.eval4 val4 = .one ∨ A.eval4 val4 = .i) ∧
      (forces (D2Model.ofFourVal.{u, v} val4) (.up false) A ↔
        A.eval4 val4 = .one ∨ A.eval4 val4 = .j) := by
  induction A with
  | var p => simp only [LeftFormula.eval4_var]; exact val_ofFourVal_split.{u, v} val4 p
  | neg B ih =>
    simp only [forces_ofFourVal_neg, LeftFormula.eval4_neg]
    rw [ih.1, ih.2]; cases B.eval4 val4 <;> simp
  | andL B C ihB ihC =>
    simp only [forces_ofFourVal_andL, LeftFormula.eval4_andL]
    rw [exists_uliftBool_iff_ne_zero (fun w ↦ forces (D2Model.ofFourVal.{u, v} val4) w B)
      ihB.1 ihB.2, ihC.1, ihC.2]
    cases B.eval4 val4 <;> cases C.eval4 val4 <;> simp
  | imp B C ihB ihC =>
    simp only [forces_ofFourVal_imp, LeftFormula.eval4_imp]
    rw [forall_not_uliftBool_iff_eq_zero (fun w ↦ forces (D2Model.ofFourVal.{u, v} val4) w B)
      ihB.1 ihB.2, ihC.1, ihC.2]
    cases B.eval4 val4 <;> cases C.eval4 val4 <;> simp

lemma exists_forces_ofFourVal_iff {α : Type u} (val4 : α → FourVal) (A : LeftFormula α) :
    (∃ x, forces (D2Model.ofFourVal.{u, v} val4) x A) ↔ (A.eval4 val4).IsDesignated := by
  rcases forces_ofFourVal_split.{u, v} val4 A with ⟨h1, h2⟩
  rw [FourVal.isDesignated_def]
  exact exists_uliftBool_iff_ne_zero (fun w ↦ forces (D2Model.ofFourVal.{u, v} val4) w A) h1 h2

/-- Discussive Kripke consequence implies four-valued consequence for $\mathcal{L}_l^-$. -/
theorem semConsequence4_of_semConsequenceD {α : Type u} {Γ : Set (LeftFormula α)}
    {A : LeftFormula α} (h : SemConsequenceD.{u, v} Γ A) : SemConsequence4 Γ A := by
  rw [semConsequence4_iff]; intro val4 hΓ; rw [← exists_forces_ofFourVal_iff.{u, v}]
  exact h (D2Model.ofFourVal.{u, v} val4) fun B hB ↦
    (exists_forces_ofFourVal_iff.{u, v} val4 B).mpr (hΓ B hB)

/-- Axiom schemata `(Ax1)`–`(Ax8)`, `(Ax9')`, `(Ax10)` for the Hilbert calculus on
$\mathcal{L}_l^-$. -/
inductive IsAxiom {α : Type u} : LeftFormula α → Prop
  /-- `(Ax1)`: $A \to_d (B \to_d A)$. -/
  | ax1 (A B : LeftFormula α) : IsAxiom (A.imp (B.imp A))
  /-- `(Ax2)`: $(A \to_d (B \to_d C)) \to_d ((A \to_d B) \to_d (A \to_d C))$. -/
  | ax2 (A B C : LeftFormula α) : IsAxiom ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- `(Ax3)` (Peirce's law): $((A \to_d B) \to_d A) \to_d A$. -/
  | ax3 (A B : LeftFormula α) : IsAxiom (((A.imp B).imp A).imp A)
  /-- `(Ax4)`: $(A \land_d^l B) \to_d A$. -/
  | ax4 (A B : LeftFormula α) : IsAxiom ((A.andL B).imp A)
  /-- `(Ax5)`: $(A \land_d^l B) \to_d B$. -/
  | ax5 (A B : LeftFormula α) : IsAxiom ((A.andL B).imp B)
  /-- `(Ax6)`: $(C \to_d A) \to_d ((C \to_d B) \to_d (C \to_d (A \land_d^l B)))$. -/
  | ax6 (A B C : LeftFormula α) : IsAxiom ((C.imp A).imp ((C.imp B).imp (C.imp (A.andL B))))
  /-- `(Ax7)`: $(\sim A \to_d A) \to_d A$. -/
  | ax7 (A : LeftFormula α) : IsAxiom ((A.neg.imp A).imp A)
  /-- `(Ax8)`: $\sim \sim A \leftrightarrow_d A$. -/
  | ax8 (A : LeftFormula α) : IsAxiom (A.neg.neg.equiv A)
  /-- `(Ax9')`: $\sim (A \land_d^l B) \leftrightarrow_d (A \to_d \sim B)$. -/
  | ax9' (A B : LeftFormula α) : IsAxiom ((A.andL B).neg.equiv (A.imp B.neg))
  /-- `(Ax10)`: $\sim (A \to_d B) \leftrightarrow_d (A \land_d^l \sim B)$. -/
  | ax10 (A B : LeftFormula α) : IsAxiom ((A.imp B).neg.equiv (A.andL B.neg))

/-- Syntactic provability $\Gamma \vdash A$ in the left-conjunction calculus on
$\mathcal{L}_l^-$. -/
inductive Provable {α : Type u} (Γ : Set (LeftFormula α)) : LeftFormula α → Prop
  /-- Hypothesis rule. -/
  | hyp {A : LeftFormula α} : A ∈ Γ → Provable Γ A
  /-- Axiom rule. -/
  | ax {A : LeftFormula α} : IsAxiom A → Provable Γ A
  /-- Modus ponens `(MP)`. -/
  | mp {A B : LeftFormula α} : Provable Γ (A.imp B) → Provable Γ A → Provable Γ B

section Calculus

variable {α : Type u}

/-- Monotonicity (weakening) of provability in $\mathcal{L}_l^-$. -/
theorem Provable.mono {Γ₁ Γ₂ : Set (LeftFormula α)} (hsub : Γ₁ ⊆ Γ₂) {A : LeftFormula α}
    (h : Provable Γ₁ A) : Provable Γ₂ A := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Implication reflexivity $\Gamma \vdash A \to_d A$ in $\mathcal{L}_l^-$. -/
theorem Provable.id (Γ : Set (LeftFormula α)) (A : LeftFormula α) : Provable Γ (A.imp A) :=
  .mp (.mp (.ax (.ax2 A (A.imp A) A)) (.ax (.ax1 A (A.imp A)))) (.ax (.ax1 A A))

/-- Transitivity of implication in $\mathcal{L}_l^-$. -/
theorem Provable.imp_trans {Γ : Set (LeftFormula α)} {A B C : LeftFormula α}
    (hAB : Provable Γ (A.imp B)) (hBC : Provable Γ (B.imp C)) : Provable Γ (A.imp C) :=
  .mp (.mp (.ax (.ax2 A B C)) (.mp (.ax (.ax1 (B.imp C) A)) hBC)) hAB

/-- Deduction theorem for $\mathcal{L}_l^-$: $\Gamma, A \vdash B$ iff $\Gamma \vdash A \to_d B$. -/
theorem provable_insert_iff (Γ : Set (LeftFormula α)) (A B : LeftFormula α) :
    Provable (insert A Γ) B ↔ Provable Γ (A.imp B) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))⟩
  induction h with
  | @hyp C hC =>
    by_cases hCA : C = A
    · subst hCA; exact .id Γ C
    · exact .mp (.ax (.ax1 C A)) (.hyp ((Set.mem_insert_iff.mp hC).resolve_left hCA))
  | ax hax => exact .mp (.ax (.ax1 _ A)) (.ax hax)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax (.ax2 A _ _)) ih₁) ih₂

/-- Provability of `A ∧_d^l B` is equivalent to provability of both conjuncts. -/
theorem Provable.provable_andL_iff {Γ : Set (LeftFormula α)} {A B : LeftFormula α} :
    Provable Γ (A.andL B) ↔ Provable Γ A ∧ Provable Γ B :=
  ⟨fun h ↦ ⟨.mp (.ax (.ax4 A B)) h, .mp (.ax (.ax5 A B)) h⟩,
    fun ⟨hA, hB⟩ ↦ .mp (.mp (.mp (.ax (.ax6 A B A)) (.id Γ A)) (.mp (.ax (.ax1 B A)) hB)) hA⟩

/-- Equivalence preservation for provability in $\mathcal{L}_l^-$. -/
theorem Provable.equiv_iff {Γ : Set (LeftFormula α)} {A B : LeftFormula α}
    (h : Provable Γ (A.equiv B)) : Provable Γ A ↔ Provable Γ B := by
  rw [LeftFormula.equiv_def, Provable.provable_andL_iff] at h
  exact ⟨.mp h.1, .mp h.2⟩

/-- List-based syntactic compactness for $\mathcal{L}_l^-$. -/
theorem provable_iff_exists_list_subset (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    Provable Γ A ↔
      ∃ L : List (LeftFormula α), (∀ B ∈ L, B ∈ Γ) ∧ Provable {B | B ∈ L} A := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hsub, hd⟩ ↦ hd.mono (fun _ hB ↦ hsub _ hB)⟩
  induction h with
  | @hyp B hmem => exact ⟨[B], fun C hC ↦ (List.mem_singleton.mp hC) ▸ hmem, .hyp (by simp)⟩
  | ax hax => exact ⟨[], fun _ hC ↦ False.elim (List.not_mem_nil hC), .ax hax⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨L₂, hs₂, hd₂⟩
    refine ⟨L₁ ++ L₂, fun C hC ↦ ?_,
      .mp (hd₁.mono fun _ ↦ List.mem_append_left L₂) (hd₂.mono fun _ ↦ List.mem_append_right L₁)⟩
    rcases List.mem_append.mp hC with h1 | h2
    · exact hs₁ C h1
    · exact hs₂ C h2

/-- Every axiom schema of the $\mathcal{L}_l^-$ calculus takes a designated value in
`ThreeVal`. -/
theorem IsAxiom.eval3_isDesignated {A : LeftFormula α} (h : IsAxiom A) (v : α → ThreeVal) :
    (A.eval3 v).IsDesignated := by
  cases h with
  | ax1 A B | ax3 A B | ax4 A B | ax5 A B | ax9' A B | ax10 A B =>
    simp only [LeftFormula.eval3_equiv, LeftFormula.eval3_neg, LeftFormula.eval3_andL,
      LeftFormula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax2 A B C | ax6 A B C =>
    simp only [LeftFormula.eval3_imp, LeftFormula.eval3_andL]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax7 A | ax8 A =>
    simp only [LeftFormula.eval3_equiv, LeftFormula.eval3_imp, LeftFormula.eval3_neg]
    cases A.eval3 v <;> simp

/-- Soundness of the $\mathcal{L}_l^-$ calculus with respect to three-valued semantics. -/
theorem Provable.semConsequence3 {Γ : Set (LeftFormula α)} {A : LeftFormula α}
    (h : Provable Γ A) : SemConsequence3 Γ A := by
  rw [semConsequence3_iff]; intro v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.eval3_isDesignated v
  | mp _ _ ih₁ ih₂ =>
    rw [LeftFormula.eval3_imp, ThreeVal.isDesignated_def] at ih₁
    exact ThreeVal.isDesignated_mp ih₁ ih₂

/-- Maximally non-trivial sets of formulas in $\mathcal{L}_l^-$. -/
def IsMaxNonTrivial (S : Set (LeftFormula α)) : Prop :=
  (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B

lemma isMaxNonTrivial_def (S : Set (LeftFormula α)) :
    IsMaxNonTrivial S =
      ((∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B) := rfl

lemma isMaxNonTrivial_iff (S : Set (LeftFormula α)) :
    IsMaxNonTrivial S ↔
      (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B := Iff.rfl

/-- A maximally non-trivial set in $\mathcal{L}_l^-$ is deductively closed. -/
theorem IsMaxNonTrivial.mem_iff_provable {S : Set (LeftFormula α)} (hS : IsMaxNonTrivial S)
    {A : LeftFormula α} : A ∈ S ↔ Provable S A := by
  refine ⟨Provable.hyp, fun hprov ↦ ?_⟩
  by_contra hnot
  rcases hS.1 with ⟨B, hB⟩
  exact hB (.mp ((provable_insert_iff S A B).mp (hS.2 A hnot B)) hprov)

/-- Schumm / Lindenbaum extension lemma for $\mathcal{L}_l^-$. -/
theorem exists_isMaxNonTrivial_superset {Γ : Set (LeftFormula α)} {A : LeftFormula α}
    (h : ¬ Provable Γ A) : ∃ Δ, Γ ⊆ Δ ∧ IsMaxNonTrivial Δ ∧ A ∉ Δ :=
  zorn_maxNonTrivial Provable.hyp Provable.mono Provable.mp provable_insert_iff
    (fun T B ↦ (provable_iff_exists_list_subset T B).mp) (fun _ B C ↦ .ax (.ax3 B C)) h

/-- Implication characterization in a maximally non-trivial set for $\mathcal{L}_l^-$. -/
theorem IsMaxNonTrivial.provable_imp_iff {S : Set (LeftFormula α)} (hS : IsMaxNonTrivial S)
    (A B : LeftFormula α) : Provable S (A.imp B) ↔ (¬ Provable S A ∨ Provable S B) := by
  classical
  refine ⟨fun himp ↦ ?_, fun h ↦ h.elim
    (fun hnA ↦ (provable_insert_iff S A B).mp (hS.2 A (fun hmem ↦ hnA (.hyp hmem)) B))
    (fun hB ↦ .mp (.ax (.ax1 B A)) hB)⟩
  by_cases hA : Provable S A
  · exact Or.inr (.mp himp hA)
  · exact Or.inl hA

private lemma IsMaxNonTrivial.provable_or_provable_neg {S : Set (LeftFormula α)}
    (hS : IsMaxNonTrivial S) (A : LeftFormula α) : Provable S A ∨ Provable S A.neg := by
  classical
  by_cases hn : Provable S A.neg
  · exact Or.inr hn
  · exact Or.inl (.mp (.ax (.ax7 A)) ((hS.provable_imp_iff A.neg A).mpr (Or.inl hn)))

/-- Canonical three-valued valuation associated with a maximally non-trivial set in
$\mathcal{L}_l^-$. -/
noncomputable def canonVal (S : Set (LeftFormula α)) (p : α) : ThreeVal :=
  @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
    (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one)

lemma canonVal_def (S : Set (LeftFormula α)) (p : α) :
    canonVal S p =
      @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
        (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one) := rfl

/-- Canonical valuation lemma for $\mathcal{L}_l^-$. -/
theorem IsMaxNonTrivial.eval3_canonVal_iff {S : Set (LeftFormula α)} (hS : IsMaxNonTrivial S)
    (B : LeftFormula α) :
    (B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B) := by
  classical
  induction B with
  | var p =>
    rw [LeftFormula.eval3_var, canonVal_def]
    have hcov := hS.provable_or_provable_neg (.var p)
    by_cases hp : Provable S (.var p) <;> by_cases hnp : Provable S (.neg (.var p)) <;>
      simp [hp, hnp] at hcov ⊢
  | neg C ih =>
    rcases ih with ⟨ih1, ihi, ih0⟩
    rw [LeftFormula.eval3_neg, ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_i_iff,
      ThreeVal.neg_eq_zero_iff, ih0, ihi, ih1, Provable.equiv_iff (.ax (.ax8 C))]
    exact ⟨Iff.rfl, and_comm, Iff.rfl⟩
  | andL C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩
    rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [LeftFormula.eval3_andL, ThreeVal.andL_eq_one_iff, ThreeVal.andL_eq_i_iff,
      ThreeVal.andL_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      Provable.provable_andL_iff, Provable.equiv_iff (.ax (.ax9' C D)), hS.provable_imp_iff]
    exact ⟨⟨fun ⟨hC, hDn⟩ h ↦ h.elim hC hDn,
        fun h ↦ ⟨fun hC ↦ h (Or.inl hC), fun hDn ↦ h (Or.inr hDn)⟩⟩,
      ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨⟨not_not.mp hC, hD⟩, Or.inr hDn⟩,
        fun ⟨⟨hC, hD⟩, h⟩ ↦ ⟨not_not.mpr hC, hD, h.resolve_left (not_not.mpr hC)⟩⟩,
      not_and_or.symm⟩
  | imp C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩
    rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [LeftFormula.eval3_imp, ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_i_iff,
      ThreeVal.imp_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      hS.provable_imp_iff, Provable.equiv_iff (.ax (.ax10 C D)), Provable.provable_andL_iff]
    exact ⟨not_and_or.symm,
      ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨Or.inr hD, not_not.mp hC, hDn⟩,
        fun ⟨himp, hC, hDn⟩ ↦ ⟨not_not.mpr hC, himp.resolve_left (not_not.mpr hC), hDn⟩⟩,
      ⟨fun ⟨hC, hD⟩ h ↦ h.elim hC hD,
        fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩⟩⟩

/-- A formula in $\mathcal{L}_l^-$ is designated under `canonVal S` iff it is provable from
`S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_isDesignated_iff {S : Set (LeftFormula α)}
    (hS : IsMaxNonTrivial S) (B : LeftFormula α) :
    (B.eval3 (canonVal S)).IsDesignated ↔ Provable S B := by
  rw [ThreeVal.isDesignated_def, ne_eq, (hS.eval3_canonVal_iff B).2.2, Classical.not_not]

/-- Strong completeness of the $\mathcal{L}_l^-$ calculus with respect to three-valued
semantics. -/
theorem provable_of_semConsequence3 {Γ : Set (LeftFormula α)} {A : LeftFormula α}
    (h : SemConsequence3 Γ A) : Provable Γ A := by
  by_contra hnot
  rcases exists_isMaxNonTrivial_superset hnot with ⟨M, hΓM, hM, hA⟩
  have hdes := h (canonVal M) fun B hB ↦
    (hM.eval3_canonVal_isDesignated_iff B).mpr (.hyp (hΓM hB))
  exact hA (hM.mem_iff_provable.mpr ((hM.eval3_canonVal_isDesignated_iff A).mp hdes))

/-- Soundness and completeness of the $\mathcal{L}_l^-$ calculus for three-valued semantics. -/
theorem provable_iff_semConsequence3 (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    Provable Γ A ↔ SemConsequence3 Γ A :=
  ⟨Provable.semConsequence3, provable_of_semConsequence3⟩

private lemma eval4_embedThreeToFour_iff (v₀ : α → ThreeVal) (A : LeftFormula α) :
    (A.eval4 (embedThreeToFourV ∘ v₀) = .one ↔ A.eval3 v₀ = .one) ∧
      (A.eval4 (embedThreeToFourV ∘ v₀) = .zero ↔ A.eval3 v₀ = .zero) := by
  induction A with
  | var p =>
    simp only [LeftFormula.eval4_var, LeftFormula.eval3_var, Function.comp_apply]
    cases v₀ p <;> simp [embedThreeToFourV]
  | neg B ih =>
    simp only [LeftFormula.eval4_neg, LeftFormula.eval3_neg,
      FourVal.neg_eq_one_iff, FourVal.neg_eq_zero_iff,
      ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_zero_iff]
    exact ⟨ih.2, ih.1⟩
  | andL B C ihB ihC =>
    simp only [LeftFormula.eval4_andL, LeftFormula.eval3_andL,
      FourVal.andL_eq_one_iff, FourVal.andL_eq_zero_iff,
      ThreeVal.andL_eq_one_iff, ThreeVal.andL_eq_zero_iff]
    exact ⟨and_congr (not_congr ihB.2) ihC.1, or_congr ihB.2 ihC.2⟩
  | imp B C ihB ihC =>
    simp only [LeftFormula.eval4_imp, LeftFormula.eval3_imp,
      FourVal.imp_eq_one_iff, FourVal.imp_eq_zero_iff,
      ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_zero_iff]
    exact ⟨or_congr ihB.2 ihC.1, and_congr (not_congr ihB.2) ihC.2⟩

/-- Four-valued semantic consequence implies three-valued semantic consequence in
$\mathcal{L}_l^-$. -/
theorem semConsequence3_of_semConsequence4 {Γ : Set (LeftFormula α)} {A : LeftFormula α}
    (h : SemConsequence4 Γ A) : SemConsequence3 Γ A :=
  sem3_of_sem4_via_embed (fun v₀ B ↦ (eval4_embedThreeToFour_iff v₀ B).2) h

/-- Every axiom schema of the $\mathcal{L}_l^-$ calculus holds at some world in every
$\mathbf{D}_2^-$-model. -/
theorem IsAxiom.exists_forces {A : LeftFormula α} (M : D2Model.{u, v} α) (h : IsAxiom A) :
    ∃ w : M.W, forces M w A := by
  cases h with
  | ax1 A B => simp only [exists_forces_imp_iff]; intro hA _; exact hA
  | ax2 A B C => simp only [exists_forces_imp_iff]; intro hABC hAB hA; exact hABC hA (hAB hA)
  | ax3 A B =>
    simp only [exists_forces_imp_iff]
    intro hABA
    by_contra hnA
    exact hnA (hABA fun hA ↦ False.elim (hnA hA))
  | ax4 A B => rw [exists_forces_imp_iff, exists_forces_andL_iff]; exact And.left
  | ax5 A B => rw [exists_forces_imp_iff, exists_forces_andL_iff]; exact And.right
  | ax6 A B C =>
    simp only [exists_forces_imp_iff, exists_forces_andL_iff]
    intro hCA hCB hC; exact ⟨hCA hC, hCB hC⟩
  | ax7 A =>
    simp only [exists_forces_imp_iff, forces_neg]
    intro hnAA
    by_contra hnA
    rcases M.nonempty with ⟨w₀⟩
    exact hnA (hnAA ⟨w₀, fun hw ↦ hnA ⟨w₀, hw⟩⟩)
  | ax8 A => rw [exists_forces_equiv_iff]; simp only [forces_neg, not_not]
  | ax9' A B =>
    rw [exists_forces_equiv_iff, exists_forces_imp_iff]
    simp only [forces_neg, forces_andL]
    refine ⟨fun ⟨w, hw⟩ hA ↦ ⟨w, fun hwB ↦ hw ⟨hA, hwB⟩⟩, fun h ↦ ?_⟩
    classical
    by_cases hA : ∃ x : M.W, forces M x A
    · rcases h hA with ⟨w, hwB⟩; exact ⟨w, fun ⟨_, h2⟩ ↦ hwB h2⟩
    · rcases M.nonempty with ⟨w₀⟩; exact ⟨w₀, fun ⟨h1, _⟩ ↦ hA h1⟩
  | ax10 A B =>
    rw [exists_forces_equiv_iff, exists_forces_andL_iff]
    simp only [forces_neg, forces_imp]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_,
      fun ⟨⟨x, hx⟩, w, hwB⟩ ↦ ⟨w, fun h ↦ h.elim (fun hnoA ↦ hnoA x hx) hwB⟩⟩
    push Not at hw
    exact ⟨hw.1, w, hw.2⟩

/-- Soundness of the $\mathcal{L}_l^-$ calculus with respect to discussive Kripke semantics. -/
theorem Provable.semConsequenceD {Γ : Set (LeftFormula α)} {A : LeftFormula α}
    (h : Provable Γ A) : SemConsequenceD.{u, v} Γ A := by
  rw [semConsequenceD_iff]; intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.exists_forces M
  | mp _ _ ih₁ ih₂ => rw [exists_forces_imp_iff] at ih₁; exact ih₁ ih₂

/-- Three-valued consequence coincides with discussive Kripke consequence for
$\mathcal{L}_l^-$. -/
theorem semConsequence3_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence3 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (provable_of_semConsequence3 h).semConsequenceD,
    fun h ↦ semConsequence3_of_semConsequence4 (semConsequence4_of_semConsequenceD h)⟩

/-- Four-valued consequence coincides with discussive Kripke consequence for
$\mathcal{L}_l^-$. -/
theorem semConsequence4_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence4 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (semConsequence3_iff_semConsequenceD.{u', v'} Γ A).mp
      (semConsequence3_of_semConsequence4 h),
    semConsequence4_of_semConsequenceD⟩

/-- Three-valued consequence coincides with four-valued consequence for $\mathcal{L}_l^-$. -/
theorem semConsequence3_iff_semConsequence4 (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    SemConsequence3 Γ A ↔ SemConsequence4 Γ A :=
  (semConsequence3_iff_semConsequenceD.{u, 0} Γ A).trans
    (semConsequence4_iff_semConsequenceD.{u, 0} Γ A).symm

/-- Completeness of the $\mathcal{L}_l^-$ calculus with respect to discussive Kripke semantics. -/
theorem provable_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (LeftFormula α)) (A : LeftFormula α) :
    Provable Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  (provable_iff_semConsequence3 Γ A).trans (semConsequence3_iff_semConsequenceD.{u', v'} Γ A)

end Calculus

end LeftD2Minus

/-! ### Section 5.2: The Negation-Conditional Fragment of $\mathcal{L}$ -/

namespace NegImp

/-- Propositional formulas of the negation-conditional fragment of $\mathcal{L}$ over a variable
type `α`, generated by variables, negation `~`, and discussive implication `→_d`. -/
inductive NegImpFormula (α : Type u) : Type u
  /-- Propositional variable `p`. -/
  | var : α → NegImpFormula α
  /-- Negation `~A`. -/
  | neg : NegImpFormula α → NegImpFormula α
  /-- Discussive implication `A →_d B`. -/
  | imp : NegImpFormula α → NegImpFormula α → NegImpFormula α
  deriving DecidableEq, Repr

namespace NegImpFormula

variable {α : Type u}

/-- Four-valued semantic evaluation in the negation-conditional fragment. -/
def eval4 (v : α → FourVal) : NegImpFormula α → FourVal
  | .var p => v p
  | .neg A => (A.eval4 v).neg
  | .imp A B => (A.eval4 v).imp (B.eval4 v)

lemma eval4_def (v : α → FourVal) (A : NegImpFormula α) :
    A.eval4 v = match A with
      | .var p => v p
      | .neg B => (B.eval4 v).neg
      | .imp B C => (B.eval4 v).imp (C.eval4 v) := by cases A <;> rfl

@[simp, grind =] lemma eval4_var (v : α → FourVal) (p : α) : (var p).eval4 v = v p := rfl
@[simp, grind =] lemma eval4_neg (v : α → FourVal) (A : NegImpFormula α) :
    (neg A).eval4 v = (A.eval4 v).neg := rfl
@[simp, grind =] lemma eval4_imp (v : α → FourVal) (A B : NegImpFormula α) :
    (imp A B).eval4 v = (A.eval4 v).imp (B.eval4 v) := rfl

/-- Three-valued semantic evaluation in the negation-conditional fragment. -/
def eval3 (v : α → ThreeVal) : NegImpFormula α → ThreeVal
  | .var p => v p
  | .neg A => (A.eval3 v).neg
  | .imp A B => (A.eval3 v).imp (B.eval3 v)

lemma eval3_def (v : α → ThreeVal) (A : NegImpFormula α) :
    A.eval3 v = match A with
      | .var p => v p
      | .neg B => (B.eval3 v).neg
      | .imp B C => (B.eval3 v).imp (C.eval3 v) := by cases A <;> rfl

@[simp, grind =] lemma eval3_var (v : α → ThreeVal) (p : α) : (var p).eval3 v = v p := rfl
@[simp, grind =] lemma eval3_neg (v : α → ThreeVal) (A : NegImpFormula α) :
    (neg A).eval3 v = (A.eval3 v).neg := rfl
@[simp, grind =] lemma eval3_imp (v : α → ThreeVal) (A B : NegImpFormula α) :
    (imp A B).eval3 v = (A.eval3 v).imp (B.eval3 v) := rfl

end NegImpFormula

/-- Kripke satisfaction in a $\mathbf{D}_2^-$-model `M` at world `w` for the negation-conditional
fragment of $\mathcal{L}$. -/
def forces {α : Type u} (M : D2Model.{u, v} α) : M.W → NegImpFormula α → Prop
  | w, .var p => M.val w p = true
  | w, .neg A => ¬ forces M w A
  | w, .imp A B => (∀ x : M.W, ¬ forces M x A) ∨ forces M w B

lemma forces_def {α : Type u} (M : D2Model.{u, v} α) (w : M.W) (A : NegImpFormula α) :
    forces M w A = match A with
      | .var p => M.val w p = true
      | .neg B => ¬ forces M w B
      | .imp B C => (∀ x : M.W, ¬ forces M x B) ∨ forces M w C := by cases A <;> rfl

@[simp, grind =] lemma forces_var {α : Type u} (M : D2Model.{u, v} α) (w : M.W) (p : α) :
    forces M w (.var p) ↔ M.val w p = true := Iff.rfl
@[simp, grind =] lemma forces_neg {α : Type u} (M : D2Model.{u, v} α) (w : M.W)
    (A : NegImpFormula α) : forces M w (.neg A) ↔ ¬ forces M w A := Iff.rfl
@[simp, grind =] lemma forces_imp {α : Type u} (M : D2Model.{u, v} α) (w : M.W)
    (A B : NegImpFormula α) :
    forces M w (.imp A B) ↔ (∀ x : M.W, ¬ forces M x A) ∨ forces M w B := Iff.rfl

lemma exists_forces_imp_iff {α : Type u} (M : D2Model.{u, v} α) (A B : NegImpFormula α) :
    (∃ w : M.W, forces M w (.imp A B)) ↔
      ((∃ w : M.W, forces M w A) → (∃ w : M.W, forces M w B)) :=
  exists_forces_imp_of_or M.nonempty

/-- Discussive Kripke semantic consequence $\Gamma \models_d A$ for the negation-conditional
fragment of $\mathcal{L}$. -/
def SemConsequenceD.{u', v'} {α : Type u'} (Γ : Set (NegImpFormula α))
    (A : NegImpFormula α) : Prop :=
  ∀ M : D2Model.{u', v'} α, (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A

lemma semConsequenceD_def {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequenceD.{u, v} Γ A =
      (∀ M : D2Model.{u, v} α,
        (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A) := rfl

lemma semConsequenceD_iff {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequenceD.{u, v} Γ A ↔
      ∀ M : D2Model.{u, v} α, (∀ B ∈ Γ, ∃ x : M.W, forces M x B) → ∃ y : M.W, forces M y A :=
  Iff.rfl

/-- Four-valued semantic consequence $\Gamma \models_4^- A$ for the negation-conditional
fragment. -/
def SemConsequence4 {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) : Prop :=
  ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated

lemma semConsequence4_def {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence4 Γ A =
      (∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated) := rfl

lemma semConsequence4_iff {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence4 Γ A ↔
      ∀ v : α → FourVal, (∀ B ∈ Γ, (B.eval4 v).IsDesignated) → (A.eval4 v).IsDesignated := Iff.rfl

/-- Three-valued semantic consequence $\Gamma \models_3 A$ for the negation-conditional
fragment. -/
def SemConsequence3 {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) : Prop :=
  ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated

lemma semConsequence3_def {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence3 Γ A =
      (∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated) := rfl

lemma semConsequence3_iff {α : Type u} (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence3 Γ A ↔
      ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated := Iff.rfl

private lemma forces_ofFourVal_neg {α : Type u} (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B : NegImpFormula α) :
    forces (D2Model.ofFourVal.{u, v} val4) w (.neg B) ↔
      ¬ forces (D2Model.ofFourVal.{u, v} val4) w B := Iff.rfl

private lemma forces_ofFourVal_imp {α : Type u} (val4 : α → FourVal) (w : ULift.{v} Bool)
    (B C : NegImpFormula α) :
    forces (D2Model.ofFourVal.{u, v} val4) w (.imp B C) ↔
      (∀ x : ULift.{v} Bool, ¬ forces (D2Model.ofFourVal.{u, v} val4) x B) ∨
        forces (D2Model.ofFourVal.{u, v} val4) w C := Iff.rfl

private lemma forces_ofFourVal_split {α : Type u} (val4 : α → FourVal) (A : NegImpFormula α) :
    (forces (D2Model.ofFourVal.{u, v} val4) (.up true) A ↔
        A.eval4 val4 = .one ∨ A.eval4 val4 = .i) ∧
      (forces (D2Model.ofFourVal.{u, v} val4) (.up false) A ↔
        A.eval4 val4 = .one ∨ A.eval4 val4 = .j) := by
  induction A with
  | var p => simp only [NegImpFormula.eval4_var]; exact val_ofFourVal_split.{u, v} val4 p
  | neg B ih =>
    simp only [forces_ofFourVal_neg, NegImpFormula.eval4_neg]
    rw [ih.1, ih.2]; cases B.eval4 val4 <;> simp
  | imp B C ihB ihC =>
    simp only [forces_ofFourVal_imp, NegImpFormula.eval4_imp]
    rw [forall_not_uliftBool_iff_eq_zero (fun w ↦ forces (D2Model.ofFourVal.{u, v} val4) w B)
      ihB.1 ihB.2, ihC.1, ihC.2]
    cases B.eval4 val4 <;> cases C.eval4 val4 <;> simp

lemma exists_forces_ofFourVal_iff {α : Type u} (val4 : α → FourVal) (A : NegImpFormula α) :
    (∃ x, forces (D2Model.ofFourVal.{u, v} val4) x A) ↔ (A.eval4 val4).IsDesignated := by
  rcases forces_ofFourVal_split.{u, v} val4 A with ⟨h1, h2⟩
  rw [FourVal.isDesignated_def]
  exact exists_uliftBool_iff_ne_zero (fun w ↦ forces (D2Model.ofFourVal.{u, v} val4) w A) h1 h2

/-- Discussive Kripke consequence implies four-valued consequence in the negation-conditional
fragment. -/
theorem semConsequence4_of_semConsequenceD {α : Type u} {Γ : Set (NegImpFormula α)}
    {A : NegImpFormula α} (h : SemConsequenceD.{u, v} Γ A) : SemConsequence4 Γ A := by
  rw [semConsequence4_iff]; intro val4 hΓ; rw [← exists_forces_ofFourVal_iff.{u, v}]
  exact h (D2Model.ofFourVal.{u, v} val4) fun B hB ↦
    (exists_forces_ofFourVal_iff.{u, v} val4 B).mpr (hΓ B hB)

/-- Conjunction-free axiom schemata for the Hilbert calculus on the negation-conditional
fragment of $\mathcal{L}$: `(Ax1)`–`(Ax3)`, `(Ax7)`, the directional double-negation schemata
`(Ax8.1)`–`(Ax8.2)`, and `(Ax10.1)`–`(Ax10.3)`. -/
inductive IsAxiom {α : Type u} : NegImpFormula α → Prop
  /-- `(Ax1)`: $A \to_d (B \to_d A)$. -/
  | ax1 (A B : NegImpFormula α) : IsAxiom (A.imp (B.imp A))
  /-- `(Ax2)`: $(A \to_d (B \to_d C)) \to_d ((A \to_d B) \to_d (A \to_d C))$. -/
  | ax2 (A B C : NegImpFormula α) : IsAxiom ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- `(Ax3)` (Peirce's law): $((A \to_d B) \to_d A) \to_d A$. -/
  | ax3 (A B : NegImpFormula α) : IsAxiom (((A.imp B).imp A).imp A)
  /-- `(Ax7)`: $(\sim A \to_d A) \to_d A$. -/
  | ax7 (A : NegImpFormula α) : IsAxiom ((A.neg.imp A).imp A)
  /-- `(Ax8.1)`: $\sim \sim A \to_d A$. -/
  | ax8_left (A : NegImpFormula α) : IsAxiom (A.neg.neg.imp A)
  /-- `(Ax8.2)`: $A \to_d \sim \sim A$. -/
  | ax8_right (A : NegImpFormula α) : IsAxiom (A.imp A.neg.neg)
  /-- `(Ax10.1)`: $\sim (A \to_d B) \to_d A$. -/
  | ax10_left (A B : NegImpFormula α) : IsAxiom ((A.imp B).neg.imp A)
  /-- `(Ax10.2)`: $\sim (A \to_d B) \to_d \sim B$. -/
  | ax10_right (A B : NegImpFormula α) : IsAxiom ((A.imp B).neg.imp B.neg)
  /-- `(Ax10.3)`: $A \to_d (\sim B \to_d \sim (A \to_d B))$. -/
  | ax10_intro (A B : NegImpFormula α) : IsAxiom (A.imp (B.neg.imp (A.imp B).neg))

/-- Syntactic provability $\Gamma \vdash A$ in the conjunction-free negation-conditional
calculus. -/
inductive Provable {α : Type u} (Γ : Set (NegImpFormula α)) : NegImpFormula α → Prop
  /-- Hypothesis rule. -/
  | hyp {A : NegImpFormula α} : A ∈ Γ → Provable Γ A
  /-- Axiom rule. -/
  | ax {A : NegImpFormula α} : IsAxiom A → Provable Γ A
  /-- Modus ponens `(MP)`. -/
  | mp {A B : NegImpFormula α} : Provable Γ (A.imp B) → Provable Γ A → Provable Γ B

section Calculus

variable {α : Type u}

/-- Monotonicity (weakening) of provability in the negation-conditional fragment. -/
theorem Provable.mono {Γ₁ Γ₂ : Set (NegImpFormula α)} (hsub : Γ₁ ⊆ Γ₂) {A : NegImpFormula α}
    (h : Provable Γ₁ A) : Provable Γ₂ A := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Implication reflexivity $\Gamma \vdash A \to_d A$ in the negation-conditional fragment. -/
theorem Provable.id (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) : Provable Γ (A.imp A) :=
  .mp (.mp (.ax (.ax2 A (A.imp A) A)) (.ax (.ax1 A (A.imp A)))) (.ax (.ax1 A A))

/-- Transitivity of implication in the negation-conditional fragment. -/
theorem Provable.imp_trans {Γ : Set (NegImpFormula α)} {A B C : NegImpFormula α}
    (hAB : Provable Γ (A.imp B)) (hBC : Provable Γ (B.imp C)) : Provable Γ (A.imp C) :=
  .mp (.mp (.ax (.ax2 A B C)) (.mp (.ax (.ax1 (B.imp C) A)) hBC)) hAB

/-- Deduction theorem for the negation-conditional fragment:
$\Gamma, A \vdash B$ iff $\Gamma \vdash A \to_d B$. -/
theorem provable_insert_iff (Γ : Set (NegImpFormula α)) (A B : NegImpFormula α) :
    Provable (insert A Γ) B ↔ Provable Γ (A.imp B) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))⟩
  induction h with
  | @hyp C hC =>
    by_cases hCA : C = A
    · subst hCA; exact .id Γ C
    · exact .mp (.ax (.ax1 C A)) (.hyp ((Set.mem_insert_iff.mp hC).resolve_left hCA))
  | ax hax => exact .mp (.ax (.ax1 _ A)) (.ax hax)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax (.ax2 A _ _)) ih₁) ih₂

/-- Double-negation equivalence for arbitrary premise sets in the negation-conditional
fragment. -/
theorem Provable.neg_neg_iff {Γ : Set (NegImpFormula α)} (A : NegImpFormula α) :
    Provable Γ A.neg.neg ↔ Provable Γ A :=
  ⟨.mp (.ax (.ax8_left A)), .mp (.ax (.ax8_right A))⟩

/-- Negated-implication equivalence for arbitrary premise sets (requiring no maximal
non-triviality): $\Gamma \vdash \sim(A \to_d B)$ iff $\Gamma \vdash A$ and
$\Gamma \vdash \sim B$. -/
theorem Provable.neg_imp_iff {Γ : Set (NegImpFormula α)} (A B : NegImpFormula α) :
    Provable Γ (A.imp B).neg ↔ Provable Γ A ∧ Provable Γ B.neg :=
  ⟨fun h ↦ ⟨.mp (.ax (.ax10_left A B)) h, .mp (.ax (.ax10_right A B)) h⟩,
    fun ⟨hA, hnB⟩ ↦ .mp (.mp (.ax (.ax10_intro A B)) hA) hnB⟩

/-- List-based syntactic compactness for the negation-conditional fragment. -/
theorem provable_iff_exists_list_subset (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    Provable Γ A ↔
      ∃ L : List (NegImpFormula α), (∀ B ∈ L, B ∈ Γ) ∧ Provable {B | B ∈ L} A := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hsub, hd⟩ ↦ hd.mono (fun _ hB ↦ hsub _ hB)⟩
  induction h with
  | @hyp B hmem => exact ⟨[B], fun C hC ↦ (List.mem_singleton.mp hC) ▸ hmem, .hyp (by simp)⟩
  | ax hax => exact ⟨[], fun _ hC ↦ False.elim (List.not_mem_nil hC), .ax hax⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨L₂, hs₂, hd₂⟩
    refine ⟨L₁ ++ L₂, fun C hC ↦ ?_,
      .mp (hd₁.mono fun _ ↦ List.mem_append_left L₂) (hd₂.mono fun _ ↦ List.mem_append_right L₁)⟩
    rcases List.mem_append.mp hC with h1 | h2
    · exact hs₁ C h1
    · exact hs₂ C h2

/-- Every axiom schema of the negation-conditional calculus takes a designated value in
`ThreeVal`. -/
theorem IsAxiom.eval3_isDesignated {A : NegImpFormula α} (h : IsAxiom A) (v : α → ThreeVal) :
    (A.eval3 v).IsDesignated := by
  cases h with
  | ax1 A B | ax3 A B | ax10_left A B | ax10_right A B | ax10_intro A B =>
    simp only [NegImpFormula.eval3_imp, NegImpFormula.eval3_neg]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax2 A B C =>
    simp only [NegImpFormula.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax7 A | ax8_left A | ax8_right A =>
    simp only [NegImpFormula.eval3_imp, NegImpFormula.eval3_neg]
    cases A.eval3 v <;> simp

/-- Soundness of the negation-conditional calculus with respect to three-valued semantics. -/
theorem Provable.semConsequence3 {Γ : Set (NegImpFormula α)} {A : NegImpFormula α}
    (h : Provable Γ A) : SemConsequence3 Γ A := by
  rw [semConsequence3_iff]; intro v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.eval3_isDesignated v
  | mp _ _ ih₁ ih₂ =>
    rw [NegImpFormula.eval3_imp, ThreeVal.isDesignated_def] at ih₁
    exact ThreeVal.isDesignated_mp ih₁ ih₂

/-- Maximally non-trivial sets of formulas in the negation-conditional fragment. -/
def IsMaxNonTrivial (S : Set (NegImpFormula α)) : Prop :=
  (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B

lemma isMaxNonTrivial_def (S : Set (NegImpFormula α)) :
    IsMaxNonTrivial S =
      ((∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B) := rfl

lemma isMaxNonTrivial_iff (S : Set (NegImpFormula α)) :
    IsMaxNonTrivial S ↔
      (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B := Iff.rfl

/-- A maximally non-trivial set in the negation-conditional fragment is deductively closed. -/
theorem IsMaxNonTrivial.mem_iff_provable {S : Set (NegImpFormula α)} (hS : IsMaxNonTrivial S)
    {A : NegImpFormula α} : A ∈ S ↔ Provable S A := by
  refine ⟨Provable.hyp, fun hprov ↦ ?_⟩
  by_contra hnot
  rcases hS.1 with ⟨B, hB⟩
  exact hB (.mp ((provable_insert_iff S A B).mp (hS.2 A hnot B)) hprov)

/-- Schumm / Lindenbaum extension lemma for the negation-conditional fragment. -/
theorem exists_isMaxNonTrivial_superset {Γ : Set (NegImpFormula α)} {A : NegImpFormula α}
    (h : ¬ Provable Γ A) : ∃ Δ, Γ ⊆ Δ ∧ IsMaxNonTrivial Δ ∧ A ∉ Δ :=
  zorn_maxNonTrivial Provable.hyp Provable.mono Provable.mp provable_insert_iff
    (fun T B ↦ (provable_iff_exists_list_subset T B).mp) (fun _ B C ↦ .ax (.ax3 B C)) h

/-- Implication characterization in a maximally non-trivial set for the negation-conditional
fragment. -/
theorem IsMaxNonTrivial.provable_imp_iff {S : Set (NegImpFormula α)} (hS : IsMaxNonTrivial S)
    (A B : NegImpFormula α) : Provable S (A.imp B) ↔ (¬ Provable S A ∨ Provable S B) := by
  classical
  refine ⟨fun himp ↦ ?_, fun h ↦ h.elim
    (fun hnA ↦ (provable_insert_iff S A B).mp (hS.2 A (fun hmem ↦ hnA (.hyp hmem)) B))
    (fun hB ↦ .mp (.ax (.ax1 B A)) hB)⟩
  by_cases hA : Provable S A
  · exact Or.inr (.mp himp hA)
  · exact Or.inl hA

private lemma IsMaxNonTrivial.provable_or_provable_neg {S : Set (NegImpFormula α)}
    (hS : IsMaxNonTrivial S) (A : NegImpFormula α) : Provable S A ∨ Provable S A.neg := by
  classical
  by_cases hn : Provable S A.neg
  · exact Or.inr hn
  · exact Or.inl (.mp (.ax (.ax7 A)) ((hS.provable_imp_iff A.neg A).mpr (Or.inl hn)))

/-- Canonical three-valued valuation associated with a maximally non-trivial set in the
negation-conditional fragment. -/
noncomputable def canonVal (S : Set (NegImpFormula α)) (p : α) : ThreeVal :=
  @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
    (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one)

lemma canonVal_def (S : Set (NegImpFormula α)) (p : α) :
    canonVal S p =
      @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
        (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one) := rfl

/-- Canonical valuation lemma for the negation-conditional fragment. -/
theorem IsMaxNonTrivial.eval3_canonVal_iff {S : Set (NegImpFormula α)} (hS : IsMaxNonTrivial S)
    (B : NegImpFormula α) :
    (B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B) := by
  classical
  induction B with
  | var p =>
    rw [NegImpFormula.eval3_var, canonVal_def]
    have hcov := hS.provable_or_provable_neg (.var p)
    by_cases hp : Provable S (.var p) <;> by_cases hnp : Provable S (.neg (.var p)) <;>
      simp [hp, hnp] at hcov ⊢
  | neg C ih =>
    rcases ih with ⟨ih1, ihi, ih0⟩
    rw [NegImpFormula.eval3_neg, ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_i_iff,
      ThreeVal.neg_eq_zero_iff, ih0, ihi, ih1, Provable.neg_neg_iff]
    exact ⟨Iff.rfl, and_comm, Iff.rfl⟩
  | imp C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩
    rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [NegImpFormula.eval3_imp, ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_i_iff,
      ThreeVal.imp_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      hS.provable_imp_iff, Provable.neg_imp_iff]
    exact ⟨not_and_or.symm,
      ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨Or.inr hD, not_not.mp hC, hDn⟩,
        fun ⟨himp, hC, hDn⟩ ↦ ⟨not_not.mpr hC, himp.resolve_left (not_not.mpr hC), hDn⟩⟩,
      ⟨fun ⟨hC, hD⟩ h ↦ h.elim hC hD,
        fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩⟩⟩

/-- A formula in the negation-conditional fragment is designated under `canonVal S` iff it is
provable from `S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_isDesignated_iff {S : Set (NegImpFormula α)}
    (hS : IsMaxNonTrivial S) (B : NegImpFormula α) :
    (B.eval3 (canonVal S)).IsDesignated ↔ Provable S B := by
  rw [ThreeVal.isDesignated_def, ne_eq, (hS.eval3_canonVal_iff B).2.2, Classical.not_not]

/-- Strong completeness of the negation-conditional calculus with respect to three-valued
semantics. -/
theorem provable_of_semConsequence3 {Γ : Set (NegImpFormula α)} {A : NegImpFormula α}
    (h : SemConsequence3 Γ A) : Provable Γ A := by
  by_contra hnot
  rcases exists_isMaxNonTrivial_superset hnot with ⟨M, hΓM, hM, hA⟩
  have hdes := h (canonVal M) fun B hB ↦
    (hM.eval3_canonVal_isDesignated_iff B).mpr (.hyp (hΓM hB))
  exact hA (hM.mem_iff_provable.mpr ((hM.eval3_canonVal_isDesignated_iff A).mp hdes))

/-- Soundness and completeness of the negation-conditional calculus for three-valued semantics. -/
theorem provable_iff_semConsequence3 (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    Provable Γ A ↔ SemConsequence3 Γ A :=
  ⟨Provable.semConsequence3, provable_of_semConsequence3⟩

private lemma eval4_embedThreeToFour_iff (v₀ : α → ThreeVal) (A : NegImpFormula α) :
    (A.eval4 (embedThreeToFourV ∘ v₀) = .one ↔ A.eval3 v₀ = .one) ∧
      (A.eval4 (embedThreeToFourV ∘ v₀) = .zero ↔ A.eval3 v₀ = .zero) := by
  induction A with
  | var p =>
    simp only [NegImpFormula.eval4_var, NegImpFormula.eval3_var, Function.comp_apply]
    cases v₀ p <;> simp [embedThreeToFourV]
  | neg B ih =>
    simp only [NegImpFormula.eval4_neg, NegImpFormula.eval3_neg,
      FourVal.neg_eq_one_iff, FourVal.neg_eq_zero_iff,
      ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_zero_iff]
    exact ⟨ih.2, ih.1⟩
  | imp B C ihB ihC =>
    simp only [NegImpFormula.eval4_imp, NegImpFormula.eval3_imp,
      FourVal.imp_eq_one_iff, FourVal.imp_eq_zero_iff,
      ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_zero_iff]
    exact ⟨or_congr ihB.2 ihC.1, and_congr (not_congr ihB.2) ihC.2⟩

/-- Four-valued semantic consequence implies three-valued semantic consequence in the
negation-conditional fragment. -/
theorem semConsequence3_of_semConsequence4 {Γ : Set (NegImpFormula α)} {A : NegImpFormula α}
    (h : SemConsequence4 Γ A) : SemConsequence3 Γ A :=
  sem3_of_sem4_via_embed (fun v₀ B ↦ (eval4_embedThreeToFour_iff v₀ B).2) h

/-- Every axiom schema of the negation-conditional calculus holds at some world in every
$\mathbf{D}_2^-$-model. -/
theorem IsAxiom.exists_forces {A : NegImpFormula α} (M : D2Model.{u, v} α) (h : IsAxiom A) :
    ∃ w : M.W, forces M w A := by
  cases h with
  | ax1 A B => simp only [exists_forces_imp_iff]; intro hA _; exact hA
  | ax2 A B C => simp only [exists_forces_imp_iff]; intro hABC hAB hA; exact hABC hA (hAB hA)
  | ax3 A B =>
    simp only [exists_forces_imp_iff]
    intro hABA
    by_contra hnA
    exact hnA (hABA fun hA ↦ False.elim (hnA hA))
  | ax7 A =>
    simp only [exists_forces_imp_iff, forces_neg]
    intro hnAA
    by_contra hnA
    rcases M.nonempty with ⟨w₀⟩
    exact hnA (hnAA ⟨w₀, fun hw ↦ hnA ⟨w₀, hw⟩⟩)
  | ax8_left A | ax8_right A =>
    rw [exists_forces_imp_iff]; simp only [forces_neg, not_not]; exact id
  | ax10_left A B =>
    rw [exists_forces_imp_iff]; simp only [forces_neg, forces_imp]
    rintro ⟨w, hw⟩; push Not at hw; exact hw.1
  | ax10_right A B =>
    rw [exists_forces_imp_iff]; simp only [forces_neg, forces_imp]
    rintro ⟨w, hw⟩; push Not at hw; exact ⟨w, hw.2⟩
  | ax10_intro A B =>
    rw [exists_forces_imp_iff, exists_forces_imp_iff]; simp only [forces_neg, forces_imp]
    rintro ⟨x, hxA⟩ ⟨w, hwB⟩
    exact ⟨w, fun h ↦ h.elim (fun hnoA ↦ hnoA x hxA) hwB⟩

/-- Soundness of the negation-conditional calculus with respect to discussive Kripke
semantics. -/
theorem Provable.semConsequenceD {Γ : Set (NegImpFormula α)} {A : NegImpFormula α}
    (h : Provable Γ A) : SemConsequenceD.{u, v} Γ A := by
  rw [semConsequenceD_iff]; intro M hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.exists_forces M
  | mp _ _ ih₁ ih₂ => rw [exists_forces_imp_iff] at ih₁; exact ih₁ ih₂

/-- Three-valued consequence coincides with discussive Kripke consequence in the
negation-conditional fragment. -/
theorem semConsequence3_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence3 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (provable_of_semConsequence3 h).semConsequenceD,
    fun h ↦ semConsequence3_of_semConsequence4 (semConsequence4_of_semConsequenceD h)⟩

/-- Four-valued consequence coincides with discussive Kripke consequence in the
negation-conditional fragment. -/
theorem semConsequence4_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence4 Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  ⟨fun h ↦ (semConsequence3_iff_semConsequenceD.{u', v'} Γ A).mp
      (semConsequence3_of_semConsequence4 h),
    semConsequence4_of_semConsequenceD⟩

/-- Three-valued consequence coincides with four-valued consequence in the negation-conditional
fragment. -/
theorem semConsequence3_iff_semConsequence4 (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    SemConsequence3 Γ A ↔ SemConsequence4 Γ A :=
  (semConsequence3_iff_semConsequenceD.{u, 0} Γ A).trans
    (semConsequence4_iff_semConsequenceD.{u, 0} Γ A).symm

/-- Completeness of the negation-conditional calculus with respect to discussive Kripke
semantics. -/
theorem provable_iff_semConsequenceD.{u', v'} {α : Type u'}
    (Γ : Set (NegImpFormula α)) (A : NegImpFormula α) :
    Provable Γ A ↔ SemConsequenceD.{u', v'} Γ A :=
  (provable_iff_semConsequence3 Γ A).trans (semConsequence3_iff_semConsequenceD.{u', v'} Γ A)

end Calculus

end NegImp

end Papers.arxiv_2501_00501
