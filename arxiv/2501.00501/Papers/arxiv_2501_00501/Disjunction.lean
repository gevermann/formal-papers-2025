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

import Papers.arxiv_2501_00501.Completeness
import Mathlib.Order.Zorn

/-!
# Disjunction Expansion $\mathbf{D}_2^+$ and Incomparability with $\mathbf{D}_2$

This module formalizes the disjunction expansion $\mathbf{D}_2^+$ of the disjunction-free fragment
$\mathbf{D}_2^-$ in the full language $\mathcal{L}_r = \{\sim, \to_d, \land_d^r, \lor\}$, its
three-valued matrix semantics $\models_3^+$, strong soundness and completeness, conservativity
over $\mathbf{D}_2^-$, and mutual incomparability with Jaśkowski's full discussive logic
$\mathbf{D}_2$, following Section 5.4 of Hitoshi Omori, *The Disjunction-Free Fragment of
$\mathbf{D}_2$ is Three-Valued* (`arXiv:2501.00501v1`).

## Main declarations

- `Papers.arxiv_2501_00501.FormulaPlus`, `Papers.arxiv_2501_00501.FormulaPlus.equiv`,
  `Papers.arxiv_2501_00501.Formula.toPlus`, `Papers.arxiv_2501_00501.Formula.toPlus_injective`:
  syntax of $\mathcal{L}_r$ and canonical embedding
  $\mathcal{L}_r^- \hookrightarrow \mathcal{L}_r$.
- `Papers.arxiv_2501_00501.ThreeVal.or`, `Papers.arxiv_2501_00501.FormulaPlus.eval3`,
  `Papers.arxiv_2501_00501.SemConsequence3Plus`,
  `Papers.arxiv_2501_00501.semConsequence3Plus_toPlus_iff`: three-valued truth table for
  disjunction, valuation homomorphism, and consequence $\models_3^+$.
- `Papers.arxiv_2501_00501.D2Model.forcesPlus`, `Papers.arxiv_2501_00501.SemConsequenceDPlus`,
  `Papers.arxiv_2501_00501.semConsequenceDPlus_toPlus_iff`: Ciuciura-style discussive Kripke
  semantics extending `D2Model` with standard disjunction for full $\mathbf{D}_2$ in
  $\mathcal{L}_r$.
- `Papers.arxiv_2501_00501.D2Plus.IsAxiom`, `Papers.arxiv_2501_00501.D2Plus.Provable`,
  `Papers.arxiv_2501_00501.D2Plus.provable_insert_iff`,
  `Papers.arxiv_2501_00501.D2Plus.provable_iff_exists_list_subset`: Hilbert-style calculus
  $\mathbf{D}_2^+$ adding `(Ax13)`–`(Ax16)`, deduction theorem, and syntactic compactness.
- `Papers.arxiv_2501_00501.D2Plus.IsAxiom.eval3_isDesignated`,
  `Papers.arxiv_2501_00501.D2Plus.Provable.semConsequence3`: soundness of $\mathbf{D}_2^+$ for
  $\models_3^+$.
- `Papers.arxiv_2501_00501.D2Plus.IsMaxNonTrivial`,
  `Papers.arxiv_2501_00501.D2Plus.exists_isMaxNonTrivial_superset`,
  `Papers.arxiv_2501_00501.D2Plus.IsMaxNonTrivial.provable_imp_iff`,
  `Papers.arxiv_2501_00501.D2Plus.IsMaxNonTrivial.provable_or_iff`,
  `Papers.arxiv_2501_00501.D2Plus.canonVal`,
  `Papers.arxiv_2501_00501.D2Plus.IsMaxNonTrivial.eval3_canonVal_iff`,
  `Papers.arxiv_2501_00501.D2Plus.provable_of_semConsequence3`,
  `Papers.arxiv_2501_00501.D2Plus.provable_iff_semConsequence3`,
  `Papers.arxiv_2501_00501.D2Plus.provable_toPlus_iff`: maximally non-trivial sets, disjunction
  property, canonical valuation, strong completeness of $\mathbf{D}_2^+$ for $\models_3^+$, and
  conservativity over $\mathbf{D}_2^-$.
- `Papers.arxiv_2501_00501.semConsequenceDPlus_empty_neg_em_imp`,
  `Papers.arxiv_2501_00501.D2Plus.not_provable_neg_em_imp_of_ne`,
  `Papers.arxiv_2501_00501.D2Plus.not_provable_neg_em_imp`,
  `Papers.arxiv_2501_00501.D2Plus.provable_neg_or_equiv`,
  `Papers.arxiv_2501_00501.not_semConsequenceDPlus_neg_or_equiv_of_ne`,
  `Papers.arxiv_2501_00501.not_semConsequenceDPlus_neg_or_equiv`,
  `Papers.arxiv_2501_00501.D2Plus.incomparable_d2_d2Plus`: mutual incomparability of $\mathbf{D}_2$
  and $\mathbf{D}_2^+$ via the two separating formulas.

## Source correspondence

Corresponds to Section 5.4 (`\label{subsec:non-discussive-disjunction}`, lines 616–713) of
`final_paper21_.tex` (`arXiv:2501.00501v1`):
- Language $\mathcal{L}_r$ (line 70) and Hilbert calculus $\mathbf{D}_2^+$ adding `(Ax13)`–`(Ax16)`
  (lines 621–639): `FormulaPlus`, `FormulaPlus.equiv`, `D2Plus.IsAxiom`, `D2Plus.Provable`.
- Three-valued truth tables for $\mathbf{D}_2^+$-valuations and $\models_3^+$ (lines 641–675):
  `ThreeVal.or`, `FormulaPlus.eval3`, `SemConsequence3Plus`.
- Lemma 21 (`\label{lem:4addingdisjunction}`, line 678):
  `D2Plus.IsMaxNonTrivial.provable_or_iff`.
- Soundness and completeness of $\mathbf{D}_2^+$ for $\models_3^+$, including the disjunction
  cases of the canonical valuation lemma (lines 681–704): `D2Plus.IsAxiom.eval3_isDesignated`,
  `D2Plus.Provable.semConsequence3`, `D2Plus.IsMaxNonTrivial.eval3_canonVal_iff`,
  `D2Plus.provable_of_semConsequence3`, `D2Plus.provable_iff_semConsequence3`.
- Mutual incomparability of $\mathbf{D}_2$ and $\mathbf{D}_2^+$ (lines 706–712): formalized via
  the Ciuciura discussive Kripke consequence `SemConsequenceDPlus` for full $\mathbf{D}_2$
  (equivalent to $\vdash_{\mathbf{D}_2}$ by Omori–Alama, Studia Logica 2018) in
  `semConsequenceDPlus_empty_neg_em_imp`, `D2Plus.not_provable_neg_em_imp`,
  `D2Plus.provable_neg_or_equiv`, `not_semConsequenceDPlus_neg_or_equiv`, and
  `D2Plus.incomparable_d2_d2Plus`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00501

universe u v

/-! ### Propositional Language $\mathcal{L}_r$ and Embedding of $\mathcal{L}_r^-$ -/

/-- Propositional formulas of the discussive language $\mathcal{L}_r$ over a variable type `α`,
expanding $\mathcal{L}_r^-$ with disjunction `∨`. -/
inductive FormulaPlus (α : Type u) : Type u
  /-- Propositional variable `p`. -/
  | var : α → FormulaPlus α
  /-- Negation `~A`. -/
  | neg : FormulaPlus α → FormulaPlus α
  /-- Right discussive conjunction `A ∧_d^r B`. -/
  | andR : FormulaPlus α → FormulaPlus α → FormulaPlus α
  /-- Discussive implication `A →_d B`. -/
  | imp : FormulaPlus α → FormulaPlus α → FormulaPlus α
  /-- Disjunction `A ∨ B`. -/
  | or : FormulaPlus α → FormulaPlus α → FormulaPlus α
  deriving DecidableEq, Repr

namespace FormulaPlus

variable {α : Type u}

/-- Derived discussive biconditional `A ↔_d B := (A →_d B) ∧_d^r (B →_d A)` in $\mathcal{L}_r$. -/
def equiv (A B : FormulaPlus α) : FormulaPlus α := (A.imp B).andR (B.imp A)

/-- Definitional expansion of `FormulaPlus.equiv`. -/
lemma equiv_def (A B : FormulaPlus α) : A.equiv B = (A.imp B).andR (B.imp A) := rfl

end FormulaPlus

namespace Formula

variable {α : Type u}

/-- Canonical syntactic embedding of disjunction-free formulas $\mathcal{L}_r^-$ into
$\mathcal{L}_r$. -/
def toPlus : Formula α → FormulaPlus α
  | .var p => .var p
  | .neg A => .neg A.toPlus
  | .andR A B => .andR A.toPlus B.toPlus
  | .imp A B => .imp A.toPlus B.toPlus

/-- Definitional case-split equation for `Formula.toPlus`. -/
lemma toPlus_def (A : Formula α) :
    A.toPlus = match A with
      | .var p => .var p
      | .neg B => .neg B.toPlus
      | .andR B C => .andR B.toPlus C.toPlus
      | .imp B C => .imp B.toPlus C.toPlus := by cases A <;> rfl

@[simp, grind =] lemma toPlus_var (p : α) : (Formula.var p).toPlus = .var p := rfl
@[simp, grind =] lemma toPlus_neg (A : Formula α) : (Formula.neg A).toPlus = .neg A.toPlus := rfl
@[simp, grind =] lemma toPlus_andR (A B : Formula α) :
    (Formula.andR A B).toPlus = .andR A.toPlus B.toPlus := rfl
@[simp, grind =] lemma toPlus_imp (A B : Formula α) :
    (Formula.imp A B).toPlus = .imp A.toPlus B.toPlus := rfl
@[simp, grind =] lemma toPlus_equiv (A B : Formula α) :
    (A.equiv B).toPlus = A.toPlus.equiv B.toPlus := rfl

/-- The embedding `Formula.toPlus : Formula α → FormulaPlus α` is injective. -/
theorem toPlus_injective : Function.Injective (toPlus (α := α)) := by
  intro A; induction A with
  | var p => intro B h; cases B <;> simp_all
  | neg A ih =>
    intro B h; cases B with
    | neg B => simp only [toPlus_neg, FormulaPlus.neg.injEq] at h; exact congrArg Formula.neg (ih h)
    | _ => simp at h
  | andR A₁ A₂ ih₁ ih₂ =>
    intro B h; cases B with
    | andR B₁ B₂ =>
      simp only [toPlus_andR, FormulaPlus.andR.injEq] at h
      exact congrArg₂ Formula.andR (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | imp A₁ A₂ ih₁ ih₂ =>
    intro B h; cases B with
    | imp B₁ B₂ =>
      simp only [toPlus_imp, FormulaPlus.imp.injEq] at h
      exact congrArg₂ Formula.imp (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h

end Formula

/-! ### Three-Valued Semantics for $\mathbf{D}_2^+$ -/

namespace ThreeVal

/-- Three-valued truth function for disjunction `∨` in $\mathbf{D}_2^+$: maximum with respect to
the linear order $\mathbf{0} < \mathbf{i} < \mathbf{1}$. -/
def or : ThreeVal → ThreeVal → ThreeVal
  | .one, _ => .one
  | _, .one => .one
  | .i, _ => .i
  | _, .i => .i
  | .zero, .zero => .zero

/-- Definitional case-split equation for `ThreeVal.or`. -/
lemma or_def (a b : ThreeVal) :
    a.or b = match a, b with
      | .one, _ => .one
      | _, .one => .one
      | .i, _ => .i
      | _, .i => .i
      | .zero, .zero => .zero := rfl

@[simp] lemma or_one_left (b : ThreeVal) : or .one b = .one := rfl
@[simp] lemma or_one_right (a : ThreeVal) : or a .one = .one := by cases a <;> rfl
@[simp] lemma or_zero_left (b : ThreeVal) : or .zero b = b := by cases b <;> rfl
@[simp] lemma or_zero_right (a : ThreeVal) : or a .zero = a := by cases a <;> rfl
@[simp] lemma or_i_i : or .i .i = .i := rfl

/-- Commutativity of three-valued disjunction. -/
lemma or_comm (a b : ThreeVal) : a.or b = b.or a := by cases a <;> cases b <;> rfl

/-- Associativity of three-valued disjunction. -/
lemma or_assoc (a b c : ThreeVal) : (a.or b).or c = a.or (b.or c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Idempotence of three-valued disjunction. -/
lemma or_idem (a : ThreeVal) : a.or a = a := by cases a <;> rfl

lemma or_eq_one_iff {a b : ThreeVal} : a.or b = .one ↔ a = .one ∨ b = .one := by
  cases a <;> cases b <;> simp

lemma or_eq_i_iff {a b : ThreeVal} :
    a.or b = .i ↔ (a ≠ .one ∧ b = .i) ∨ (b ≠ .one ∧ a = .i) := by
  cases a <;> cases b <;> simp

lemma or_eq_zero_iff {a b : ThreeVal} : a.or b = .zero ↔ a = .zero ∧ b = .zero := by
  cases a <;> cases b <;> simp

lemma isDesignated_or_iff {a b : ThreeVal} :
    (a.or b).IsDesignated ↔ a.IsDesignated ∨ b.IsDesignated := by
  cases a <;> cases b <;> simp

end ThreeVal

namespace FormulaPlus

variable {α : Type u}

/-- Three-valued semantic evaluation of a formula in $\mathcal{L}_r$ under `v : α → ThreeVal`. -/
def eval3 (v : α → ThreeVal) : FormulaPlus α → ThreeVal
  | .var p => v p
  | .neg A => (A.eval3 v).neg
  | .andR A B => (A.eval3 v).andR (B.eval3 v)
  | .imp A B => (A.eval3 v).imp (B.eval3 v)
  | .or A B => (A.eval3 v).or (B.eval3 v)

/-- Definitional case-split equation for `FormulaPlus.eval3`. -/
lemma eval3_def (v : α → ThreeVal) (A : FormulaPlus α) :
    A.eval3 v = match A with
      | .var p => v p
      | .neg B => (B.eval3 v).neg
      | .andR B C => (B.eval3 v).andR (C.eval3 v)
      | .imp B C => (B.eval3 v).imp (C.eval3 v)
      | .or B C => (B.eval3 v).or (C.eval3 v) := by cases A <;> rfl

@[simp, grind =] lemma eval3_var (v : α → ThreeVal) (p : α) : (var p).eval3 v = v p := rfl
@[simp, grind =] lemma eval3_neg (v : α → ThreeVal) (A : FormulaPlus α) :
    (neg A).eval3 v = (A.eval3 v).neg := rfl
@[simp, grind =] lemma eval3_andR (v : α → ThreeVal) (A B : FormulaPlus α) :
    (andR A B).eval3 v = (A.eval3 v).andR (B.eval3 v) := rfl
@[simp, grind =] lemma eval3_imp (v : α → ThreeVal) (A B : FormulaPlus α) :
    (imp A B).eval3 v = (A.eval3 v).imp (B.eval3 v) := rfl
@[simp, grind =] lemma eval3_or (v : α → ThreeVal) (A B : FormulaPlus α) :
    (or A B).eval3 v = (A.eval3 v).or (B.eval3 v) := rfl
@[simp, grind =] lemma eval3_equiv (v : α → ThreeVal) (A B : FormulaPlus α) :
    (A.equiv B).eval3 v =
      ((A.eval3 v).imp (B.eval3 v)).andR ((B.eval3 v).imp (A.eval3 v)) := rfl

end FormulaPlus

/-- Three-valued evaluation of an embedded disjunction-free formula agrees with `Formula.eval3`. -/
@[simp, grind =] lemma Formula.eval3_toPlus {α : Type u} (v : α → ThreeVal) (A : Formula α) :
    A.toPlus.eval3 v = A.eval3 v := by
  induction A <;> simp_all

/-- Three-valued semantic consequence $\Gamma \models_3^+ A$ for $\mathbf{D}_2^+$: preservation
of designated values $\mathcal{D}_3 = \{\mathbf{1}, \mathbf{i}\}$ across all valuations. -/
def SemConsequence3Plus {α : Type u} (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) : Prop :=
  ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated

/-- Definitional expansion of `SemConsequence3Plus`. -/
lemma semConsequence3Plus_def {α : Type u} (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    SemConsequence3Plus Γ A =
      (∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated) := rfl

/-- Characterization of `SemConsequence3Plus`. -/
lemma semConsequence3Plus_iff {α : Type u} (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    SemConsequence3Plus Γ A ↔
      ∀ v : α → ThreeVal, (∀ B ∈ Γ, (B.eval3 v).IsDesignated) → (A.eval3 v).IsDesignated :=
  Iff.rfl

/-- Semantic conservativity of $\models_3^+$ over $\models_3$ on disjunction-free formulas. -/
theorem semConsequence3Plus_toPlus_iff {α : Type u} (Γ : Set (Formula α)) (A : Formula α) :
    SemConsequence3Plus (Formula.toPlus '' Γ) A.toPlus ↔ SemConsequence3 Γ A := by
  rw [semConsequence3Plus_iff, semConsequence3_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Formula.eval3_toPlus]

/-! ### Kripke / Discussive Semantics for Full $\mathbf{D}_2$ in $\mathcal{L}_r$ -/

namespace D2Model

variable {α : Type u}

/-- Kripke satisfaction $I(w, A) = 1$ in a $\mathbf{D}_2$-model `M` at world `w` for the full
language $\mathcal{L}_r$, extending `D2Model.forces` with standard non-discussive disjunction. -/
def forcesPlus (M : D2Model.{u, v} α) : M.W → FormulaPlus α → Prop
  | w, .var p => M.val w p = true
  | w, .neg A => ¬ M.forcesPlus w A
  | w, .andR A B => M.forcesPlus w A ∧ ∃ x : M.W, M.forcesPlus x B
  | w, .imp A B => (∀ x : M.W, ¬ M.forcesPlus x A) ∨ M.forcesPlus w B
  | w, .or A B => M.forcesPlus w A ∨ M.forcesPlus w B

/-- Definitional case-split characterization of `D2Model.forcesPlus`. -/
lemma forcesPlus_def (M : D2Model.{u, v} α) (w : M.W) (A : FormulaPlus α) :
    M.forcesPlus w A = match A with
      | .var p => M.val w p = true
      | .neg B => ¬ M.forcesPlus w B
      | .andR B C => M.forcesPlus w B ∧ ∃ x : M.W, M.forcesPlus x C
      | .imp B C => (∀ x : M.W, ¬ M.forcesPlus x B) ∨ M.forcesPlus w C
      | .or B C => M.forcesPlus w B ∨ M.forcesPlus w C := by cases A <;> rfl

@[simp, grind =] lemma forcesPlus_var (M : D2Model.{u, v} α) (w : M.W) (p : α) :
    M.forcesPlus w (.var p) ↔ M.val w p = true := Iff.rfl
@[simp, grind =] lemma forcesPlus_neg (M : D2Model.{u, v} α) (w : M.W) (A : FormulaPlus α) :
    M.forcesPlus w (.neg A) ↔ ¬ M.forcesPlus w A := Iff.rfl
@[simp, grind =] lemma forcesPlus_andR (M : D2Model.{u, v} α) (w : M.W) (A B : FormulaPlus α) :
    M.forcesPlus w (.andR A B) ↔ M.forcesPlus w A ∧ ∃ x : M.W, M.forcesPlus x B := Iff.rfl
@[simp, grind =] lemma forcesPlus_imp (M : D2Model.{u, v} α) (w : M.W) (A B : FormulaPlus α) :
    M.forcesPlus w (.imp A B) ↔ (∀ x : M.W, ¬ M.forcesPlus x A) ∨ M.forcesPlus w B := Iff.rfl
@[simp, grind =] lemma forcesPlus_or (M : D2Model.{u, v} α) (w : M.W) (A B : FormulaPlus α) :
    M.forcesPlus w (.or A B) ↔ M.forcesPlus w A ∨ M.forcesPlus w B := Iff.rfl

/-- Satisfaction of derived discussive equivalence `A ↔_d B` in `D2Model.forcesPlus`. -/
@[simp, grind =] lemma forcesPlus_equiv (M : D2Model.{u, v} α) (w : M.W) (A B : FormulaPlus α) :
    M.forcesPlus w (A.equiv B) ↔
      ((∀ x : M.W, ¬ M.forcesPlus x A) ∧ (∀ y : M.W, ¬ M.forcesPlus y B)) ∨
        ((∃ x : M.W, M.forcesPlus x A) ∧ M.forcesPlus w B) := by
  rw [FormulaPlus.equiv_def, forcesPlus_andR, forcesPlus_imp]; simp only [forcesPlus_imp]
  constructor
  · rintro ⟨hAB, x, hx⟩
    rcases hAB with hnoA | hB
    · exact hx.elim (fun hnoB ↦ Or.inl ⟨hnoA, hnoB⟩) (fun hA ↦ False.elim (hnoA x hA))
    · exact Or.inr ⟨⟨x, hx.resolve_left (fun hnoB ↦ hnoB w hB)⟩, hB⟩
  · rintro (⟨hnoA, hnoB⟩ | ⟨⟨x, hxA⟩, hwB⟩)
    · rcases M.nonempty with ⟨w₀⟩; exact ⟨Or.inl hnoA, w₀, Or.inl hnoB⟩
    · exact ⟨Or.inr hwB, x, Or.inr hxA⟩

/-- Kripke satisfaction on embedded disjunction-free formulas agrees with `D2Model.forces`. -/
@[simp, grind =] lemma forcesPlus_toPlus (M : D2Model.{u, v} α) (w : M.W) (A : Formula α) :
    M.forcesPlus w A.toPlus ↔ M.forces w A := by
  induction A generalizing w <;> simp_all

/-- Existential satisfaction of `A ∧_d^r B` in `D2Model.forcesPlus` factors into separate
witnesses. -/
lemma exists_forcesPlus_andR_iff (M : D2Model.{u, v} α) (A B : FormulaPlus α) :
    (∃ w : M.W, M.forcesPlus w (.andR A B)) ↔
      (∃ w : M.W, M.forcesPlus w A) ∧ (∃ w : M.W, M.forcesPlus w B) := by
  simp only [forcesPlus_andR]
  exact ⟨fun ⟨w, hwA, x, hxB⟩ ↦ ⟨⟨w, hwA⟩, ⟨x, hxB⟩⟩,
    fun ⟨⟨w, hwA⟩, ⟨x, hxB⟩⟩ ↦ ⟨w, hwA, x, hxB⟩⟩

/-- Existential satisfaction of `A →_d B` in `D2Model.forcesPlus` is classical implication of
existential satisfactions. -/
lemma exists_forcesPlus_imp_iff (M : D2Model.{u, v} α) (A B : FormulaPlus α) :
    (∃ w : M.W, M.forcesPlus w (.imp A B)) ↔
      ((∃ w : M.W, M.forcesPlus w A) → (∃ w : M.W, M.forcesPlus w B)) := by
  simp only [forcesPlus_imp]
  constructor
  · rintro ⟨w, hnoA | hwB⟩ ⟨x, hxA⟩
    · exact False.elim (hnoA x hxA)
    · exact ⟨w, hwB⟩
  · intro h; classical
    by_cases hA : ∃ w : M.W, M.forcesPlus w A
    · rcases h hA with ⟨w, hwB⟩; exact ⟨w, Or.inr hwB⟩
    · rcases M.nonempty with ⟨w₀⟩; exact ⟨w₀, Or.inl fun x hx ↦ hA ⟨x, hx⟩⟩

/-- Existential satisfaction of `A ∨ B` in `D2Model.forcesPlus` distributes over disjunction. -/
lemma exists_forcesPlus_or_iff (M : D2Model.{u, v} α) (A B : FormulaPlus α) :
    (∃ w : M.W, M.forcesPlus w (.or A B)) ↔
      (∃ w : M.W, M.forcesPlus w A) ∨ (∃ w : M.W, M.forcesPlus w B) := by
  simp only [forcesPlus_or, exists_or]

/-- Existential satisfaction of `A ↔_d B` in `D2Model.forcesPlus` is equivalence of existential
satisfactions. -/
lemma exists_forcesPlus_equiv_iff (M : D2Model.{u, v} α) (A B : FormulaPlus α) :
    (∃ w : M.W, M.forcesPlus w (A.equiv B)) ↔
      ((∃ w : M.W, M.forcesPlus w A) ↔ (∃ w : M.W, M.forcesPlus w B)) := by
  rw [FormulaPlus.equiv_def, exists_forcesPlus_andR_iff, exists_forcesPlus_imp_iff,
    exists_forcesPlus_imp_iff]
  exact iff_iff_implies_and_implies.symm

end D2Model

/-- Discussive semantic consequence $\Gamma \models_d A$ for full $\mathbf{D}_2$ in
$\mathcal{L}_r$: every $\mathbf{D}_2$-model existentially satisfying all formulas in `Γ`
existentially satisfies `A`. -/
def SemConsequenceDPlus.{u', v'} {α : Type u'} (Γ : Set (FormulaPlus α))
    (A : FormulaPlus α) : Prop :=
  ∀ M : D2Model.{u', v'} α,
    (∀ B ∈ Γ, ∃ x : M.W, M.forcesPlus x B) → ∃ y : M.W, M.forcesPlus y A

/-- Definitional expansion of `SemConsequenceDPlus`. -/
lemma semConsequenceDPlus_def {α : Type u} (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    SemConsequenceDPlus.{u, v} Γ A =
      (∀ M : D2Model.{u, v} α,
        (∀ B ∈ Γ, ∃ x : M.W, M.forcesPlus x B) → ∃ y : M.W, M.forcesPlus y A) := rfl

/-- Characterization of `SemConsequenceDPlus`. -/
lemma semConsequenceDPlus_iff {α : Type u} (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    SemConsequenceDPlus.{u, v} Γ A ↔
      ∀ M : D2Model.{u, v} α,
        (∀ B ∈ Γ, ∃ x : M.W, M.forcesPlus x B) → ∃ y : M.W, M.forcesPlus y A := Iff.rfl

/-- Discussive consequence in $\mathcal{L}_r$ restricts to `SemConsequenceD` on embedded
disjunction-free formulas. -/
theorem semConsequenceDPlus_toPlus_iff.{u', v'} {α : Type u'} (Γ : Set (Formula α))
    (A : Formula α) :
    SemConsequenceDPlus.{u', v'} (Formula.toPlus '' Γ) A.toPlus ↔ SemConsequenceD.{u', v'} Γ A := by
  rw [semConsequenceDPlus_iff, semConsequenceD_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    D2Model.forcesPlus_toPlus]

/-! ### Hilbert-Style Proof System $\mathbf{D}_2^+$ -/

namespace D2Plus

/-- Axiom schemata `(Ax1)`–`(Ax10)` and `(Ax13)`–`(Ax16)` of the Hilbert-style calculus
$\mathbf{D}_2^+$. -/
inductive IsAxiom {α : Type u} : FormulaPlus α → Prop
  /-- `(Ax1)`: $A \to_d (B \to_d A)$. -/
  | ax1 (A B : FormulaPlus α) : IsAxiom (A.imp (B.imp A))
  /-- `(Ax2)`: $(A \to_d (B \to_d C)) \to_d ((A \to_d B) \to_d (A \to_d C))$. -/
  | ax2 (A B C : FormulaPlus α) : IsAxiom ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- `(Ax3)` (Peirce's law): $((A \to_d B) \to_d A) \to_d A$. -/
  | ax3 (A B : FormulaPlus α) : IsAxiom (((A.imp B).imp A).imp A)
  /-- `(Ax4)`: $(A \land_d^r B) \to_d A$. -/
  | ax4 (A B : FormulaPlus α) : IsAxiom ((A.andR B).imp A)
  /-- `(Ax5)`: $(A \land_d^r B) \to_d B$. -/
  | ax5 (A B : FormulaPlus α) : IsAxiom ((A.andR B).imp B)
  /-- `(Ax6)`: $(C \to_d A) \to_d ((C \to_d B) \to_d (C \to_d (A \land_d^r B)))$. -/
  | ax6 (A B C : FormulaPlus α) : IsAxiom ((C.imp A).imp ((C.imp B).imp (C.imp (A.andR B))))
  /-- `(Ax7)` (consequentia mirabilis): $(\sim A \to_d A) \to_d A$. -/
  | ax7 (A : FormulaPlus α) : IsAxiom ((A.neg.imp A).imp A)
  /-- `(Ax8)` (double negation): $\sim \sim A \leftrightarrow_d A$. -/
  | ax8 (A : FormulaPlus α) : IsAxiom (A.neg.neg.equiv A)
  /-- `(Ax9)`: $\sim (A \land_d^r B) \leftrightarrow_d (B \to_d \sim A)$. -/
  | ax9 (A B : FormulaPlus α) : IsAxiom ((A.andR B).neg.equiv (B.imp A.neg))
  /-- `(Ax10)`: $\sim (A \to_d B) \leftrightarrow_d (A \land_d^r \sim B)$. -/
  | ax10 (A B : FormulaPlus α) : IsAxiom ((A.imp B).neg.equiv (A.andR B.neg))
  /-- `(Ax13)`: $A \to_d (A \lor B)$. -/
  | ax13 (A B : FormulaPlus α) : IsAxiom (A.imp (A.or B))
  /-- `(Ax14)`: $B \to_d (A \lor B)$. -/
  | ax14 (A B : FormulaPlus α) : IsAxiom (B.imp (A.or B))
  /-- `(Ax15)`: $(A \to_d C) \to_d ((B \to_d C) \to_d ((A \lor B) \to_d C))$. -/
  | ax15 (A B C : FormulaPlus α) : IsAxiom ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  /-- `(Ax16)`: $\sim (A \lor B) \leftrightarrow_d (\sim A \land_d^r \sim B)$. -/
  | ax16 (A B : FormulaPlus α) : IsAxiom ((A.or B).neg.equiv (A.neg.andR B.neg))

/-- Syntactic provability $\Gamma \vdash_{\mathbf{D}_2^+} A$, inductively generated by hypotheses
in `Γ`, axiom schemata `(Ax1)`–`(Ax10)` and `(Ax13)`–`(Ax16)`, and modus ponens `(MP)`. -/
inductive Provable {α : Type u} (Γ : Set (FormulaPlus α)) : FormulaPlus α → Prop
  /-- Hypothesis rule: every formula in `Γ` is provable from `Γ`. -/
  | hyp {A : FormulaPlus α} : A ∈ Γ → Provable Γ A
  /-- Axiom rule: every instance of `(Ax1)`–`(Ax10)` and `(Ax13)`–`(Ax16)` is provable. -/
  | ax {A : FormulaPlus α} : IsAxiom A → Provable Γ A
  /-- Modus ponens `(MP)`: from `A →_d B` and `A`, infer `B`. -/
  | mp {A B : FormulaPlus α} : Provable Γ (A.imp B) → Provable Γ A → Provable Γ B

section Structural

variable {α : Type u}

/-- Monotonicity (weakening) of $\mathbf{D}_2^+$-provability under set inclusion. -/
theorem Provable.mono {Γ₁ Γ₂ : Set (FormulaPlus α)} (hsub : Γ₁ ⊆ Γ₂) {A : FormulaPlus α}
    (h : Provable Γ₁ A) : Provable Γ₂ A := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Implication reflexivity $\Gamma \vdash_{\mathbf{D}_2^+} A \to_d A$ derived from `(Ax1)` and
`(Ax2)`. -/
theorem Provable.id (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) : Provable Γ (A.imp A) :=
  .mp (.mp (.ax (.ax2 A (A.imp A) A)) (.ax (.ax1 A (A.imp A)))) (.ax (.ax1 A A))

/-- Cut (admissibility of substituting derivations) for $\mathbf{D}_2^+$. -/
theorem Provable.cut {Γ Δ : Set (FormulaPlus α)} {A : FormulaPlus α}
    (h : Provable Γ A) (hΔ : ∀ C ∈ Γ, Provable Δ C) : Provable Δ A := by
  induction h with
  | hyp hmem => exact hΔ _ hmem
  | ax hax => exact .ax hax
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- List-based syntactic compactness for $\mathbf{D}_2^+$: $\Gamma \vdash_{\mathbf{D}_2^+} A$
iff `A` is provable from some finite list of formulas contained in `Γ`. -/
theorem provable_iff_exists_list_subset (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    Provable Γ A ↔
      ∃ L : List (FormulaPlus α), (∀ B ∈ L, B ∈ Γ) ∧ Provable {B | B ∈ L} A := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hsub, hd⟩ ↦ hd.mono fun _ hB ↦ hsub _ hB⟩
  induction h with
  | @hyp B hmem => refine ⟨[B], fun C hC ↦ (List.mem_singleton.mp hC) ▸ hmem, .hyp ?_⟩; simp
  | ax hax => exact ⟨[], fun _ hC ↦ False.elim (List.not_mem_nil hC), .ax hax⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hs₁, hd₁⟩
    rcases ih₂ with ⟨L₂, hs₂, hd₂⟩
    exact ⟨L₁ ++ L₂, fun C hC ↦ (List.mem_append.mp hC).elim (hs₁ C) (hs₂ C),
      .mp (hd₁.mono fun _ hC ↦ List.mem_append_left L₂ hC)
        (hd₂.mono fun _ hC ↦ List.mem_append_right L₁ hC)⟩

/-- Deduction theorem for $\mathbf{D}_2^+$: $\Gamma, A \vdash_{\mathbf{D}_2^+} B$ iff
$\Gamma \vdash_{\mathbf{D}_2^+} A \to_d B$. -/
theorem provable_insert_iff (Γ : Set (FormulaPlus α)) (A B : FormulaPlus α) :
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

/-- Transitivity of implication in $\mathbf{D}_2^+$: from $\Gamma \vdash_{\mathbf{D}_2^+}
A \to_d B$ and $\Gamma \vdash_{\mathbf{D}_2^+} B \to_d C$, infer
$\Gamma \vdash_{\mathbf{D}_2^+} A \to_d C$. -/
theorem Provable.imp_trans {Γ : Set (FormulaPlus α)} {A B C : FormulaPlus α}
    (hAB : Provable Γ (A.imp B)) (hBC : Provable Γ (B.imp C)) : Provable Γ (A.imp C) :=
  .mp (.mp (.ax (.ax2 A B C)) (.mp (.ax (.ax1 (B.imp C) A)) hBC)) hAB

/-- Conjunction introduction in $\mathbf{D}_2^+$: from `Γ ⊢ A` and `Γ ⊢ B`, infer
`Γ ⊢ A ∧_d^r B`. -/
theorem Provable.andR_intro {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (hA : Provable Γ A) (hB : Provable Γ B) : Provable Γ (A.andR B) :=
  .mp (.mp (.mp (.ax (.ax6 A B A)) (.id Γ A)) (.mp (.ax (.ax1 B A)) hB)) hA

/-- Left conjunction elimination in $\mathbf{D}_2^+$: `Γ ⊢ A ∧_d^r B` implies `Γ ⊢ A`. -/
theorem Provable.andR_left {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (h : Provable Γ (A.andR B)) : Provable Γ A := .mp (.ax (.ax4 A B)) h

/-- Right conjunction elimination in $\mathbf{D}_2^+$: `Γ ⊢ A ∧_d^r B` implies `Γ ⊢ B`. -/
theorem Provable.andR_right {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (h : Provable Γ (A.andR B)) : Provable Γ B := .mp (.ax (.ax5 A B)) h

/-- Provability of `A ∧_d^r B` in $\mathbf{D}_2^+$ is equivalent to provability of both
conjuncts. -/
theorem Provable.provable_andR_iff {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α} :
    Provable Γ (A.andR B) ↔ Provable Γ A ∧ Provable Γ B :=
  ⟨fun h ↦ ⟨h.andR_left, h.andR_right⟩, fun ⟨hA, hB⟩ ↦ hA.andR_intro hB⟩

/-- From $\Gamma \vdash_{\mathbf{D}_2^+} A \leftrightarrow_d B$, extract
$\Gamma \vdash_{\mathbf{D}_2^+} A \to_d B$. -/
theorem Provable.equiv_left {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (h : Provable Γ (A.equiv B)) : Provable Γ (A.imp B) := by
  rw [FormulaPlus.equiv_def] at h; exact h.andR_left

/-- From $\Gamma \vdash_{\mathbf{D}_2^+} A \leftrightarrow_d B$, extract
$\Gamma \vdash_{\mathbf{D}_2^+} B \to_d A$. -/
theorem Provable.equiv_right {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (h : Provable Γ (A.equiv B)) : Provable Γ (B.imp A) := by
  rw [FormulaPlus.equiv_def] at h; exact h.andR_right

/-- Equivalence preservation for $\mathbf{D}_2^+$-provability:
$\Gamma \vdash_{\mathbf{D}_2^+} A \leftrightarrow_d B$ yields
$\Gamma \vdash_{\mathbf{D}_2^+} A \iff \Gamma \vdash_{\mathbf{D}_2^+} B$. -/
theorem Provable.equiv_iff {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (h : Provable Γ (A.equiv B)) : Provable Γ A ↔ Provable Γ B :=
  ⟨fun hA ↦ .mp h.equiv_left hA, fun hB ↦ .mp h.equiv_right hB⟩

/-- Left disjunction introduction in $\mathbf{D}_2^+$: `Γ ⊢ A` implies `Γ ⊢ A ∨ B`. -/
theorem Provable.or_inl {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (hA : Provable Γ A) : Provable Γ (A.or B) := .mp (.ax (.ax13 A B)) hA

/-- Right disjunction introduction in $\mathbf{D}_2^+$: `Γ ⊢ B` implies `Γ ⊢ A ∨ B`. -/
theorem Provable.or_inr {Γ : Set (FormulaPlus α)} {A B : FormulaPlus α}
    (hB : Provable Γ B) : Provable Γ (A.or B) := .mp (.ax (.ax14 A B)) hB

/-- Disjunction elimination in $\mathbf{D}_2^+$ from `(Ax15)`. -/
theorem Provable.or_elim {Γ : Set (FormulaPlus α)} {A B C : FormulaPlus α}
    (hAC : Provable Γ (A.imp C)) (hBC : Provable Γ (B.imp C))
    (hAB : Provable Γ (A.or B)) : Provable Γ C :=
  .mp (.mp (.mp (.ax (.ax15 A B C)) hAC) hBC) hAB

/-- Every axiom of $\mathbf{D}_2^-$ embeds into an axiom of $\mathbf{D}_2^+$ under
`Formula.toPlus`. -/
theorem isAxiom_toPlus {A : Formula α} (h : D2Minus.IsAxiom A) : IsAxiom A.toPlus := by
  cases h with
  | ax1 A B => exact .ax1 A.toPlus B.toPlus
  | ax2 A B C => exact .ax2 A.toPlus B.toPlus C.toPlus
  | ax3 A B => exact .ax3 A.toPlus B.toPlus
  | ax4 A B => exact .ax4 A.toPlus B.toPlus
  | ax5 A B => exact .ax5 A.toPlus B.toPlus
  | ax6 A B C => exact .ax6 A.toPlus B.toPlus C.toPlus
  | ax7 A => exact .ax7 A.toPlus
  | ax8 A => exact .ax8 A.toPlus
  | ax9 A B => exact .ax9 A.toPlus B.toPlus
  | ax10 A B => exact .ax10 A.toPlus B.toPlus

/-- Every $\mathbf{D}_2^-$-derivation embeds into a $\mathbf{D}_2^+$-derivation under
`Formula.toPlus`. -/
theorem provable_toPlus_of_d2Minus {Γ : Set (Formula α)} {A : Formula α}
    (h : D2Minus.Provable Γ A) : Provable (Formula.toPlus '' Γ) A.toPlus := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | ax hax => exact .ax (isAxiom_toPlus hax)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

end Structural

/-! ### Soundness of $\mathbf{D}_2^+$ for the Three-Valued Semantics -/

section Soundness3

variable {α : Type u}

/-- Every instance of an axiom schema `(Ax1)`–`(Ax10)` and `(Ax13)`–`(Ax16)` of $\mathbf{D}_2^+$
takes a designated value in `ThreeVal`. -/
theorem IsAxiom.eval3_isDesignated {A : FormulaPlus α} (h : IsAxiom A) (v : α → ThreeVal) :
    (A.eval3 v).IsDesignated := by
  cases h with
  | ax1 A B | ax3 A B =>
    simp only [FormulaPlus.eval3_imp]; cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax2 A B C =>
    simp only [FormulaPlus.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax4 A B | ax5 A B =>
    simp only [FormulaPlus.eval3_imp, FormulaPlus.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax6 A B C =>
    simp only [FormulaPlus.eval3_imp, FormulaPlus.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax7 A => simp only [FormulaPlus.eval3_imp, FormulaPlus.eval3_neg]; cases A.eval3 v <;> simp
  | ax8 A => simp only [FormulaPlus.eval3_equiv, FormulaPlus.eval3_neg]; cases A.eval3 v <;> simp
  | ax9 A B | ax10 A B =>
    simp only [FormulaPlus.eval3_equiv, FormulaPlus.eval3_neg, FormulaPlus.eval3_andR,
      FormulaPlus.eval3_imp]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax13 A B | ax14 A B =>
    simp only [FormulaPlus.eval3_imp, FormulaPlus.eval3_or]
    cases A.eval3 v <;> cases B.eval3 v <;> simp
  | ax15 A B C =>
    simp only [FormulaPlus.eval3_imp, FormulaPlus.eval3_or]
    cases A.eval3 v <;> cases B.eval3 v <;> cases C.eval3 v <;> simp
  | ax16 A B =>
    simp only [FormulaPlus.eval3_equiv, FormulaPlus.eval3_neg, FormulaPlus.eval3_or,
      FormulaPlus.eval3_andR]
    cases A.eval3 v <;> cases B.eval3 v <;> simp

/-- Soundness of $\mathbf{D}_2^+$ with respect to the three-valued semantics $\models_3^+$:
$\Gamma \vdash_{\mathbf{D}_2^+} A$ implies $\Gamma \models_3^+ A$. -/
theorem Provable.semConsequence3 {Γ : Set (FormulaPlus α)} {A : FormulaPlus α}
    (h : Provable Γ A) : SemConsequence3Plus Γ A := by
  rw [semConsequence3Plus_iff]; intro v hΓ
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | ax hax => exact hax.eval3_isDesignated v
  | @mp B C _ _ ih₁ ih₂ =>
    rw [FormulaPlus.eval3_imp, ThreeVal.isDesignated_def] at ih₁
    rw [ThreeVal.isDesignated_def] at ih₂ ⊢
    exact ThreeVal.isDesignated_mp ih₁ ih₂

end Soundness3

/-! ### Maximally Non-Trivial Sets, Disjunction Property, and Strong Completeness -/

section Completeness3

variable {α : Type u}

/-- A set of formulas `S` in $\mathcal{L}_r$ is *maximally non-trivial* for $\mathbf{D}_2^+$ if
some formula is unprovable from `S` and adjoining any formula outside `S` renders every formula
provable. -/
def IsMaxNonTrivial (S : Set (FormulaPlus α)) : Prop :=
  (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B

/-- Definitional expansion of `D2Plus.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_def (S : Set (FormulaPlus α)) :
    IsMaxNonTrivial S =
      ((∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B) := rfl

/-- Characterization of `D2Plus.IsMaxNonTrivial`. -/
lemma isMaxNonTrivial_iff (S : Set (FormulaPlus α)) :
    IsMaxNonTrivial S ↔
      (∃ A, ¬ Provable S A) ∧ ∀ A, A ∉ S → ∀ B, Provable (insert A S) B := Iff.rfl

/-- A maximally non-trivial set `S` is deductively closed in $\mathbf{D}_2^+$:
`A ∈ S ↔ S ⊢_{D₂⁺} A`. -/
theorem IsMaxNonTrivial.mem_iff_provable {S : Set (FormulaPlus α)} (hS : IsMaxNonTrivial S)
    {A : FormulaPlus α} : A ∈ S ↔ Provable S A := by
  refine ⟨Provable.hyp, fun hprov ↦ ?_⟩; by_contra hnot; rcases hS.1 with ⟨B, hB⟩
  exact hB (.mp ((provable_insert_iff S A B).mp (hS.2 A hnot B)) hprov)

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type u} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hU₁W haU₁) (fun h ↦ hU₂W (hLU₂ x h))⟩

/-- Schumm / Lindenbaum extension lemma for $\mathbf{D}_2^+$: if
$\Gamma \not\vdash_{\mathbf{D}_2^+} A$, then there exists a maximally non-trivial superset
$\Delta \supseteq \Gamma$ with $A \notin \Delta$. -/
theorem exists_isMaxNonTrivial_superset {Γ : Set (FormulaPlus α)} {A : FormulaPlus α}
    (h : ¬ Provable Γ A) : ∃ Δ, Γ ⊆ Δ ∧ IsMaxNonTrivial Δ ∧ A ∉ Δ := by
  let fam : Set (Set (FormulaPlus α)) := {T | Γ ⊆ T ∧ ¬ Provable T A}
  have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hprov
      rcases (provable_iff_exists_list_subset (⋃₀ c) A).mp hprov with ⟨L, hLsub, hLprov⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne L hLsub with ⟨U, hUc, hLU⟩
      exact (hc hUc).2 (hLprov.mono fun x hx ↦ hLU x hx)
  rcases zorn_subset_nonempty fam hchain Γ ⟨Set.Subset.rfl, h⟩ with ⟨M, hΓM, hmax⟩
  have hM_sub : Γ ⊆ M := hmax.prop.1
  have hM_not_A : ¬ Provable M A := hmax.prop.2
  have himpA : ∀ {X : FormulaPlus α}, X ∉ M → Provable M (X.imp A) := by
    intro X hX; rw [← provable_insert_iff]; by_contra hnot
    have hmem : insert X M ∈ fam := ⟨hM_sub.trans (Set.subset_insert X M), hnot⟩
    exact hX (hmax.le_of_ge hmem (Set.subset_insert X M) (Set.mem_insert X M))
  refine ⟨M, hΓM, ⟨⟨A, hM_not_A⟩, fun C hC B ↦ ?_⟩, fun hA ↦ hM_not_A (.hyp hA)⟩
  by_contra hnotCB
  have hnCB : ¬ Provable M (C.imp B) := fun hCB ↦ hnotCB ((provable_insert_iff M C B).mpr hCB)
  have hCA : Provable M (C.imp A) := himpA hC
  have hCBA : Provable M ((C.imp B).imp A) := himpA (fun hmem ↦ hnCB (.hyp hmem))
  have hAB_imp_A : Provable M ((A.imp B).imp A) := by
    rw [← provable_insert_iff]
    have hCB' : Provable (insert (A.imp B) M) (C.imp B) :=
      (hCA.mono (Set.subset_insert _ _)).imp_trans (.hyp (Set.mem_insert _ _))
    exact .mp (hCBA.mono (Set.subset_insert _ _)) hCB'
  exact hM_not_A (.mp (.ax (.ax3 A B)) hAB_imp_A)

/-- Implication characterization in a maximally non-trivial set `S`:
$S \vdash_{\mathbf{D}_2^+} A \to_d B$ iff $S \not\vdash_{\mathbf{D}_2^+} A$ or
$S \vdash_{\mathbf{D}_2^+} B$. -/
theorem IsMaxNonTrivial.provable_imp_iff {S : Set (FormulaPlus α)} (hS : IsMaxNonTrivial S)
    (A B : FormulaPlus α) : Provable S (A.imp B) ↔ (¬ Provable S A ∨ Provable S B) := by
  classical
  refine ⟨fun himp ↦ if hA : Provable S A then Or.inr (.mp himp hA) else Or.inl hA, ?_⟩
  rintro (hnA | hB)
  · exact (provable_insert_iff S A B).mp (hS.2 A (fun hmem ↦ hnA (.hyp hmem)) B)
  · exact .mp (.ax (.ax1 B A)) hB

/-- Disjunction characterization (primality) in a maximally non-trivial set `S`:
$S \vdash_{\mathbf{D}_2^+} A \lor B$ iff $S \vdash_{\mathbf{D}_2^+} A$ or
$S \vdash_{\mathbf{D}_2^+} B$. -/
theorem IsMaxNonTrivial.provable_or_iff {S : Set (FormulaPlus α)} (hS : IsMaxNonTrivial S)
    (A B : FormulaPlus α) : Provable S (A.or B) ↔ Provable S A ∨ Provable S B := by
  refine ⟨fun hAB ↦ ?_, fun h ↦ h.elim Provable.or_inl Provable.or_inr⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnA, hnB⟩; rcases hS.1 with ⟨C, hnC⟩
  exact hnC (Provable.or_elim ((hS.provable_imp_iff A C).mpr (Or.inl hnA))
    ((hS.provable_imp_iff B C).mpr (Or.inl hnB)) hAB)

/-- Exhaustiveness of negation in a maximally non-trivial set `S`: for every formula `A`,
$S \vdash_{\mathbf{D}_2^+} A$ or $S \vdash_{\mathbf{D}_2^+} \sim A$. -/
theorem IsMaxNonTrivial.provable_or_provable_neg {S : Set (FormulaPlus α)} (hS : IsMaxNonTrivial S)
    (A : FormulaPlus α) : Provable S A ∨ Provable S A.neg := by
  classical
  exact if hn : Provable S A.neg then Or.inr hn
    else Or.inl (.mp (.ax (.ax7 A)) ((hS.provable_imp_iff A.neg A).mpr (Or.inl hn)))

private lemma Provable.neg_neg_iff {Γ : Set (FormulaPlus α)} (A : FormulaPlus α) :
    Provable Γ A.neg.neg ↔ Provable Γ A := Provable.equiv_iff (.ax (.ax8 A))

private lemma Provable.neg_andR_iff {Γ : Set (FormulaPlus α)} (A B : FormulaPlus α) :
    Provable Γ (A.andR B).neg ↔ Provable Γ (B.imp A.neg) := Provable.equiv_iff (.ax (.ax9 A B))

private lemma Provable.neg_imp_iff {Γ : Set (FormulaPlus α)} (A B : FormulaPlus α) :
    Provable Γ (A.imp B).neg ↔ Provable Γ (A.andR B.neg) := Provable.equiv_iff (.ax (.ax10 A B))

private lemma Provable.neg_or_iff {Γ : Set (FormulaPlus α)} (A B : FormulaPlus α) :
    Provable Γ (A.or B).neg ↔ Provable Γ (A.neg.andR B.neg) := Provable.equiv_iff (.ax (.ax16 A B))

/-- Canonical three-valued valuation $v_S : \alpha \to \{\mathbf{1}, \mathbf{i}, \mathbf{0}\}$
associated with a maximally non-trivial set `S` in $\mathbf{D}_2^+$. -/
noncomputable def canonVal (S : Set (FormulaPlus α)) (p : α) : ThreeVal :=
  @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
    (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one)

/-- Definitional expansion of `D2Plus.canonVal`. -/
lemma canonVal_def (S : Set (FormulaPlus α)) (p : α) :
    canonVal S p =
      @ite ThreeVal (¬ Provable S (.var p)) (Classical.propDecidable _) .zero
        (@ite ThreeVal (Provable S (.neg (.var p))) (Classical.propDecidable _) .i .one) := rfl

/-- Fundamental canonical valuation lemma for $\mathbf{D}_2^+$: for maximally non-trivial `S`, the
three-valued evaluation `B.eval3 (canonVal S)` tracks provability of `B` and `~B` from `S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_iff {S : Set (FormulaPlus α)} (hS : IsMaxNonTrivial S)
    (B : FormulaPlus α) :
    (B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg) ∧
      (B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B) := by
  classical
  induction B with
  | var p =>
    rw [FormulaPlus.eval3_var, canonVal_def]
    have hcov := hS.provable_or_provable_neg (.var p)
    by_cases hp : Provable S (.var p) <;> by_cases hnp : Provable S (.neg (.var p)) <;>
      simp [hp, hnp] at hcov ⊢
  | neg C ih =>
    rcases ih with ⟨ih1, ihi, ih0⟩
    rw [FormulaPlus.eval3_neg, ThreeVal.neg_eq_one_iff, ThreeVal.neg_eq_i_iff,
      ThreeVal.neg_eq_zero_iff, ih0, ihi, ih1, Provable.neg_neg_iff]
    exact ⟨Iff.rfl, and_comm, Iff.rfl⟩
  | andR C D ihC ihD =>
    rcases ihC with ⟨ihC1, ihCi, ihC0⟩; rcases ihD with ⟨_, _, ihD0⟩
    simp only [FormulaPlus.eval3_andR, ThreeVal.andR_eq_one_iff, ThreeVal.andR_eq_i_iff,
      ThreeVal.andR_eq_zero_iff, ne_eq, ihC1, ihCi, ihC0, ihD0,
      Provable.provable_andR_iff, Provable.neg_andR_iff, hS.provable_imp_iff]
    refine ⟨?_, ?_, not_and_or.symm⟩
    · exact ⟨fun ⟨h1, h2⟩ h ↦ h.elim h2 h1,
        fun h ↦ ⟨fun h1 ↦ h (Or.inr h1), fun h2 ↦ h (Or.inl h2)⟩⟩
    · exact ⟨fun ⟨⟨hC, hCn⟩, hD⟩ ↦ ⟨⟨hC, not_not.mp hD⟩, Or.inr hCn⟩,
        fun ⟨⟨hC, hD⟩, h⟩ ↦ ⟨⟨hC, h.resolve_left (not_not.mpr hD)⟩, not_not.mpr hD⟩⟩
  | imp C D ihC ihD =>
    rcases ihC with ⟨_, _, ihC0⟩; rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [FormulaPlus.eval3_imp, ThreeVal.imp_eq_one_iff, ThreeVal.imp_eq_i_iff,
      ThreeVal.imp_eq_zero_iff, ne_eq, ihC0, ihD1, ihDi, ihD0,
      hS.provable_imp_iff, Provable.neg_imp_iff, Provable.provable_andR_iff]
    refine ⟨not_and_or.symm, ?_, ?_⟩
    · exact ⟨fun ⟨hC, hD, hDn⟩ ↦ ⟨Or.inr hD, not_not.mp hC, hDn⟩,
        fun ⟨himp, hC, hDn⟩ ↦ ⟨not_not.mpr hC, himp.resolve_left (not_not.mpr hC), hDn⟩⟩
    · exact ⟨fun ⟨hC, hD⟩ h ↦ h.elim hC hD,
        fun h ↦ ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩⟩
  | or C D ihC ihD =>
    rcases ihC with ⟨ihC1, ihCi, ihC0⟩; rcases ihD with ⟨ihD1, ihDi, ihD0⟩
    simp only [FormulaPlus.eval3_or, ThreeVal.or_eq_one_iff, ThreeVal.or_eq_i_iff,
      ThreeVal.or_eq_zero_iff, ne_eq, ihC1, ihCi, ihC0, ihD1, ihDi, ihD0,
      not_not, hS.provable_or_iff, Provable.neg_or_iff, Provable.provable_andR_iff]
    refine ⟨not_and_or.symm, ⟨?_, ?_⟩, not_or.symm⟩
    · rintro (⟨hCn, hD, hDn⟩ | ⟨hDn, hC, hCn⟩)
      · exact ⟨Or.inr hD, hCn, hDn⟩
      · exact ⟨Or.inl hC, hCn, hDn⟩
    · rintro ⟨hC | hD, hCn, hDn⟩
      · exact Or.inr ⟨hDn, hC, hCn⟩
      · exact Or.inl ⟨hCn, hD, hDn⟩

/-- Canonical valuation characterization for value $\mathbf{1}$ in $\mathbf{D}_2^+$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_one_iff {S : Set (FormulaPlus α)}
    (hS : IsMaxNonTrivial S) (B : FormulaPlus α) :
    B.eval3 (canonVal S) = .one ↔ ¬ Provable S B.neg := (hS.eval3_canonVal_iff B).1

/-- Canonical valuation characterization for value $\mathbf{i}$ in $\mathbf{D}_2^+$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_i_iff {S : Set (FormulaPlus α)}
    (hS : IsMaxNonTrivial S) (B : FormulaPlus α) :
    B.eval3 (canonVal S) = .i ↔ Provable S B ∧ Provable S B.neg := (hS.eval3_canonVal_iff B).2.1

/-- Canonical valuation characterization for value $\mathbf{0}$ in $\mathbf{D}_2^+$. -/
theorem IsMaxNonTrivial.eval3_canonVal_eq_zero_iff {S : Set (FormulaPlus α)}
    (hS : IsMaxNonTrivial S) (B : FormulaPlus α) :
    B.eval3 (canonVal S) = .zero ↔ ¬ Provable S B := (hS.eval3_canonVal_iff B).2.2

/-- A formula in $\mathcal{L}_r$ is designated under `canonVal S` iff it is provable from `S`. -/
theorem IsMaxNonTrivial.eval3_canonVal_isDesignated_iff {S : Set (FormulaPlus α)}
    (hS : IsMaxNonTrivial S) (B : FormulaPlus α) :
    (B.eval3 (canonVal S)).IsDesignated ↔ Provable S B := by
  rw [ThreeVal.isDesignated_def, ne_eq, hS.eval3_canonVal_eq_zero_iff, Classical.not_not]

/-- Strong completeness of $\mathbf{D}_2^+$ with respect to the three-valued semantics
$\models_3^+$: $\Gamma \models_3^+ A$ implies $\Gamma \vdash_{\mathbf{D}_2^+} A$. -/
theorem provable_of_semConsequence3 {Γ : Set (FormulaPlus α)} {A : FormulaPlus α}
    (h : SemConsequence3Plus Γ A) : Provable Γ A := by
  by_contra hnot
  rcases exists_isMaxNonTrivial_superset hnot with ⟨M, hΓM, hM, hA⟩
  rw [semConsequence3Plus_iff] at h
  have hdes : (A.eval3 (canonVal M)).IsDesignated :=
    h (canonVal M) fun B hB ↦ (hM.eval3_canonVal_isDesignated_iff B).mpr (.hyp (hΓM hB))
  exact hA (hM.mem_iff_provable.mpr ((hM.eval3_canonVal_isDesignated_iff A).mp hdes))

/-- Soundness and strong completeness of $\mathbf{D}_2^+$ for the three-valued semantics
$\models_3^+$: $\Gamma \vdash_{\mathbf{D}_2^+} A$ iff $\Gamma \models_3^+ A$. -/
theorem provable_iff_semConsequence3 (Γ : Set (FormulaPlus α)) (A : FormulaPlus α) :
    Provable Γ A ↔ SemConsequence3Plus Γ A :=
  ⟨Provable.semConsequence3, provable_of_semConsequence3⟩

/-- Conservativity of $\mathbf{D}_2^+$ over $\mathbf{D}_2^-$ on disjunction-free formulas:
$\Gamma \vdash_{\mathbf{D}_2^+} A$ (under `Formula.toPlus`) iff
$\Gamma \vdash_{\mathbf{D}_2^-} A$. -/
theorem provable_toPlus_iff (Γ : Set (Formula α)) (A : Formula α) :
    Provable (Formula.toPlus '' Γ) A.toPlus ↔ D2Minus.Provable Γ A :=
  (provable_iff_semConsequence3 _ _).trans
    ((semConsequence3Plus_toPlus_iff Γ A).trans (D2Minus.provable_iff_semConsequence3 Γ A).symm)

end Completeness3

end D2Plus

/-! ### Incomparability of $\mathbf{D}_2$ and $\mathbf{D}_2^+$ -/

section Incomparability

variable {α : Type u}

/-- In full $\mathbf{D}_2$, $\sim(A \lor \sim A) \to_d B$ is valid in every discussive Kripke
model: $\emptyset \models_d \sim(A \lor \sim A) \to_d B$. -/
theorem semConsequenceDPlus_empty_neg_em_imp.{u', v'} {α : Type u'} (A B : FormulaPlus α) :
    SemConsequenceDPlus.{u', v'} ∅ ((A.or A.neg).neg.imp B) := by
  rw [semConsequenceDPlus_iff]; intro M _; rcases M.nonempty with ⟨w₀⟩
  refine ⟨w₀, Or.inl fun x hx ↦ ?_⟩
  rw [D2Model.forcesPlus_neg, D2Model.forcesPlus_or, D2Model.forcesPlus_neg] at hx
  exact hx (Classical.em (M.forcesPlus x A))

/-- In the three-valued semantics $\models_3^+$ of $\mathbf{D}_2^+$,
$\sim(p \lor \sim p) \to_d q$ fails whenever $p \neq q$. -/
theorem not_semConsequence3Plus_neg_em_imp_of_ne {p q : α} (hpq : p ≠ q) :
    ¬ SemConsequence3Plus (∅ : Set (FormulaPlus α))
        (((FormulaPlus.var p).or (FormulaPlus.var p).neg).neg.imp (.var q)) := by
  classical
  intro h; rw [semConsequence3Plus_iff] at h
  let v : α → ThreeVal := fun x ↦ if x = p then .i else .zero
  have hdes := h v (fun _ hmem ↦ False.elim hmem)
  have hvp : v p = .i := by simp [v]
  have hvq : v q = .zero := by simp [v, hpq.symm]
  simp [hvp, hvq] at hdes

/-- Concrete counterexample on `Nat`:
$\emptyset \not\models_3^+ \sim(p_0 \lor \sim p_0) \to_d p_1$. -/
theorem not_semConsequence3Plus_neg_em_imp :
    ¬ SemConsequence3Plus (∅ : Set (FormulaPlus Nat))
        (((FormulaPlus.var 0).or (FormulaPlus.var 0).neg).neg.imp (.var 1)) :=
  not_semConsequence3Plus_neg_em_imp_of_ne (by decide)

/-- In $\mathbf{D}_2^+$, $\sim(p \lor \sim p) \to_d q$ is unprovable whenever $p \neq q$. -/
theorem D2Plus.not_provable_neg_em_imp_of_ne {p q : α} (hpq : p ≠ q) :
    ¬ D2Plus.Provable (∅ : Set (FormulaPlus α))
        (((FormulaPlus.var p).or (FormulaPlus.var p).neg).neg.imp (.var q)) := by
  rw [D2Plus.provable_iff_semConsequence3]; exact not_semConsequence3Plus_neg_em_imp_of_ne hpq

/-- Concrete counterexample on `Nat`:
$\not\vdash_{\mathbf{D}_2^+} \sim(p_0 \lor \sim p_0) \to_d p_1$. -/
theorem D2Plus.not_provable_neg_em_imp :
    ¬ D2Plus.Provable (∅ : Set (FormulaPlus Nat))
        (((FormulaPlus.var 0).or (FormulaPlus.var 0).neg).neg.imp (.var 1)) :=
  D2Plus.not_provable_neg_em_imp_of_ne (by decide)

/-- De Morgan equivalence $\sim(A \lor B) \leftrightarrow_d (\sim A \land_d^r \sim B)$ is a
theorem of $\mathbf{D}_2^+$ (instance of `(Ax16)`). -/
theorem D2Plus.provable_neg_or_equiv (A B : FormulaPlus α) :
    D2Plus.Provable (∅ : Set (FormulaPlus α)) ((A.or B).neg.equiv (A.neg.andR B.neg)) :=
  .ax (.ax16 A B)

/-- De Morgan equivalence $\sim(A \lor B) \leftrightarrow_d (\sim A \land_d^r \sim B)$ is valid in
$\models_3^+$. -/
theorem semConsequence3Plus_empty_neg_or_equiv (A B : FormulaPlus α) :
    SemConsequence3Plus (∅ : Set (FormulaPlus α)) ((A.or B).neg.equiv (A.neg.andR B.neg)) :=
  (D2Plus.provable_neg_or_equiv A B).semConsequence3

/-- In full $\mathbf{D}_2$, $\sim(p \lor q) \leftrightarrow_d (\sim p \land_d^r \sim q)$ fails in
a two-world discussive Kripke model whenever $p \neq q$. -/
theorem not_semConsequenceDPlus_neg_or_equiv_of_ne.{u', v'} {α : Type u'} {p q : α} (hpq : p ≠ q) :
    ¬ SemConsequenceDPlus.{u', v'} (∅ : Set (FormulaPlus α))
        (((FormulaPlus.var p).or (.var q)).neg.equiv
          ((FormulaPlus.var p).neg.andR (FormulaPlus.var q).neg)) := by
  classical
  intro h; rw [semConsequenceDPlus_iff] at h
  let M : D2Model.{u', v'} α :=
    { W := ULift.{v'} Bool, nonempty := ⟨.up true⟩,
      val := fun w x ↦ match w with | .up true => decide (x = p) | .up false => decide (x = q) }
  have hex := h M (fun _ hmem ↦ False.elim hmem)
  rw [D2Model.exists_forcesPlus_equiv_iff, D2Model.exists_forcesPlus_andR_iff] at hex
  have hrhs : (∃ w : M.W, M.forcesPlus w (FormulaPlus.var p).neg) ∧
      (∃ w : M.W, M.forcesPlus w (FormulaPlus.var q).neg) := by
    refine ⟨⟨.up false, ?_⟩, ⟨.up true, ?_⟩⟩
    · change ¬ decide (p = q) = true; simp [hpq]
    · change ¬ decide (q = p) = true; simp [hpq.symm]
  rcases hex.mpr hrhs with ⟨⟨b⟩, hb⟩
  cases b
  · exact hb (Or.inr (show decide (q = q) = true by simp))
  · exact hb (Or.inl (show decide (p = p) = true by simp))

/-- Concrete counterexample on `Nat`:
$\emptyset \not\models_d \sim(p_0 \lor p_1) \leftrightarrow_d (\sim p_0 \land_d^r \sim p_1)$. -/
theorem not_semConsequenceDPlus_neg_or_equiv.{v'} :
    ¬ SemConsequenceDPlus.{0, v'} (∅ : Set (FormulaPlus Nat))
        (((FormulaPlus.var 0).or (.var 1)).neg.equiv
          ((FormulaPlus.var 0).neg.andR (FormulaPlus.var 1).neg)) :=
  not_semConsequenceDPlus_neg_or_equiv_of_ne.{0, v'} (by decide)

/-- Mutual incomparability of full $\mathbf{D}_2$ (via its Kripke consequence $\models_d$) and
the three-valued expansion $\mathbf{D}_2^+$: neither contains the other. -/
theorem D2Plus.incomparable_d2_d2Plus.{v'} :
    (∃ A : FormulaPlus Nat,
        SemConsequenceDPlus.{0, v'} ∅ A ∧ ¬ D2Plus.Provable ∅ A) ∧
      (∃ B : FormulaPlus Nat,
        D2Plus.Provable ∅ B ∧ ¬ SemConsequenceDPlus.{0, v'} ∅ B) :=
  ⟨⟨(((FormulaPlus.var 0).or (FormulaPlus.var 0).neg).neg.imp (.var 1)),
      semConsequenceDPlus_empty_neg_em_imp.{0, v'} (.var 0) (.var 1),
      D2Plus.not_provable_neg_em_imp⟩,
    ⟨(((FormulaPlus.var 0).or (.var 1)).neg.equiv
        ((FormulaPlus.var 0).neg.andR (FormulaPlus.var 1).neg)),
      D2Plus.provable_neg_or_equiv (.var 0) (.var 1),
      not_semConsequenceDPlus_neg_or_equiv.{v'}⟩⟩

end Incomparability

end Papers.arxiv_2501_00501
