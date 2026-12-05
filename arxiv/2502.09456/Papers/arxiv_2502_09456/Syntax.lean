module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Majid
   Alizadeh, Alireza Mahmoudian, "A Cut-free Sequent Calculus for Basic Intuitionistic Dynamic
   Topological Logic", arXiv:2502.09456 (v1), https://arxiv.org/abs/2502.09456v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Multiset.AddSub

/-!
# Syntax, Multisets, and Sequents for Intuitionistic Dynamic Topological Logic

This module formalizes the syntactic foundations from Sections 2, 3.3, and 4 of Amirhossein Akbar
Tabatabai, Majid Alizadeh, and Alireza Mahmoudian, *"A Cut-free Sequent Calculus for Basic
Intuitionistic Dynamic Topological Logic"*, arXiv:2502.09456v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_09456.Formula` and `Papers.arxiv_2502_09456.FormulaStar`: formulas over
  $\mathcal{L} = \{\top, \bot, \wedge, \vee, \supset, \to, \nabla\}$ and the
  Heyting-implication-free fragment $\mathcal{L}_* = \mathcal{L} \setminus \{\supset\}$, with
  inclusion `FormulaStar.toFormula`, fragment characterization `Formula.IsLStar` /
  `Formula.toFormulaStar`, modal shorthand `Formula.box`, iterated $\nabla$ `Formula.nablaIter`,
  variable sets `Formula.vars`, cut-elimination rank `Formula.rank`, finite and multiset
  conjunctions/disjunctions `Formula.bigConj`, `Formula.bigDisj`, `Formula.multisetConj`, and
  `Formula.multisetDisj`, subformula relations `Formula.IsSubformula` and
  `Formula.IsNablaSubformula`, and modal variants `Formula.IsVariant`.
- `Papers.arxiv_2502_09456.Sequent` and `Papers.arxiv_2502_09456.SequentStar`: single-succedent
  sequents $\Gamma \Rightarrow \Delta$ over $\mathcal{L}$ and $\mathcal{L}_*$, together with the
  bijection `Papers.arxiv_2502_09456.succedentEquiv` identifying `Option α` with multisets of
  cardinality at most $1$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec: preliminaries}`, lines
  152–162): `Formula`, `FormulaStar`, `Formula.box`, `Formula.nablaIter`, `Formula.vars`,
  `nablaMultiset`, `varsMultiset`, `Formula.bigConj`, `Formula.bigDisj`, `Formula.multisetConj`,
  `Formula.multisetDisj`, `Formula.IsSubformula`, `Sequent`, `SequentStar`, `succedentEquiv`.
- `main.tex`, Section 3.1 (lines 527–530):
  `Formula.IsNablaSubformula`.
- `main.tex`, Section 3.3 (Definition of variants, lines 864–873):
  `Formula.IsVariant`, `Formula.variants`, `FormulaStar.IsVariant`, `FormulaStar.variants`.
- `main.tex`, Section 4 (Definition of rank $\rho(A)$, lines
  968–976): `Formula.rank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_09456

universe u w

/-! ### Formulas over $\mathcal{L}$ and $\mathcal{L}_*$ -/

/-- Formulas of $\mathcal{L} = \{\top, \bot, \wedge, \vee, \supset, \to, \nabla\}$ over `V`. -/
inductive Formula (V : Type u) : Type u
  | atom (p : V) | top | bot
  | and (A B : Formula V) | or (A B : Formula V)
  | himp (A B : Formula V) | imp (A B : Formula V) | nabla (A : Formula V)
  deriving DecidableEq

/-- Formulas of the Heyting-implication-free fragment $\mathcal{L}_*$ over `V`. -/
inductive FormulaStar (V : Type u) : Type u
  | atom (p : V) | top | bot
  | and (A B : FormulaStar V) | or (A B : FormulaStar V)
  | imp (A B : FormulaStar V) | nabla (A : FormulaStar V)
  deriving DecidableEq

namespace FormulaStar
variable {V : Type u}

/-- Canonical syntactic inclusion of $\mathcal{L}_*$-formulas into $\mathcal{L}$-formulas. -/
@[expose] def toFormula : FormulaStar V → Formula V
  | .atom p => .atom p | .top => .top | .bot => .bot
  | .and A B => .and A.toFormula B.toFormula | .or A B => .or A.toFormula B.toFormula
  | .imp A B => .imp A.toFormula B.toFormula | .nabla A => .nabla A.toFormula

@[simp, grind =] theorem toFormula_atom (p : V) : (atom p).toFormula = .atom p := rfl
@[simp, grind =] theorem toFormula_top : (top : FormulaStar V).toFormula = .top := rfl
@[simp, grind =] theorem toFormula_bot : (bot : FormulaStar V).toFormula = .bot := rfl
@[simp, grind =] theorem toFormula_and (A B : FormulaStar V) :
    (and A B).toFormula = .and A.toFormula B.toFormula := rfl
@[simp, grind =] theorem toFormula_or (A B : FormulaStar V) :
    (or A B).toFormula = .or A.toFormula B.toFormula := rfl
@[simp, grind =] theorem toFormula_imp (A B : FormulaStar V) :
    (imp A B).toFormula = .imp A.toFormula B.toFormula := rfl
@[simp, grind =] theorem toFormula_nabla (A : FormulaStar V) :
    (nabla A).toFormula = .nabla A.toFormula := rfl

/-- The inclusion `FormulaStar.toFormula` is injective. -/
theorem toFormula_injective : Function.Injective (@FormulaStar.toFormula V) := by
  intro A B h; induction A generalizing B with
  | atom _ | top | bot => cases B <;> simp_all
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    cases B <;> simp only [toFormula, Formula.and.injEq, Formula.or.injEq, Formula.imp.injEq,
      reduceCtorEq] at h
    first
    | exact congrArg₂ FormulaStar.and (ih₁ h.1) (ih₂ h.2)
    | exact congrArg₂ FormulaStar.or (ih₁ h.1) (ih₂ h.2)
    | exact congrArg₂ FormulaStar.imp (ih₁ h.1) (ih₂ h.2)
  | nabla _ ih =>
    cases B <;> simp only [toFormula, Formula.nabla.injEq, reduceCtorEq] at h
    exact congrArg FormulaStar.nabla (ih h)

@[simp, grind =] theorem toFormula_inj {A B : FormulaStar V} :
    A.toFormula = B.toFormula ↔ A = B := toFormula_injective.eq_iff

end FormulaStar

namespace Formula
variable {V : Type u}

/-- Predicate characterizing $\mathcal{L}$-formulas containing no Heyting implication $\supset$. -/
@[expose] def IsLStar : Formula V → Prop
  | .atom _ | .top | .bot => True
  | .and A B | .or A B | .imp A B => A.IsLStar ∧ B.IsLStar
  | .himp _ _ => False | .nabla A => A.IsLStar

@[simp] theorem isLStar_atom (p : V) : (atom p).IsLStar := trivial
@[simp] theorem isLStar_top : (top : Formula V).IsLStar := trivial
@[simp] theorem isLStar_bot : (bot : Formula V).IsLStar := trivial
@[simp, grind =] theorem isLStar_and (A B : Formula V) :
    (and A B).IsLStar ↔ A.IsLStar ∧ B.IsLStar := Iff.rfl
@[simp, grind =] theorem isLStar_or (A B : Formula V) :
    (or A B).IsLStar ↔ A.IsLStar ∧ B.IsLStar := Iff.rfl
@[simp] theorem isLStar_himp (A B : Formula V) : ¬ (himp A B).IsLStar := id
@[simp, grind =] theorem isLStar_imp (A B : Formula V) :
    (imp A B).IsLStar ↔ A.IsLStar ∧ B.IsLStar := Iff.rfl
@[simp, grind =] theorem isLStar_nabla (A : Formula V) : (nabla A).IsLStar ↔ A.IsLStar := Iff.rfl

/-- Retraction extracting a `FormulaStar V` from an $\mathcal{L}$-formula satisfying `IsLStar`. -/
@[expose] def toFormulaStar : (A : Formula V) → A.IsLStar → FormulaStar V
  | .atom p, _ => .atom p | .top, _ => .top | .bot, _ => .bot
  | .and A B, h => .and (A.toFormulaStar h.1) (B.toFormulaStar h.2)
  | .or A B, h => .or (A.toFormulaStar h.1) (B.toFormulaStar h.2)
  | .himp _ _, h => False.elim h
  | .imp A B, h => .imp (A.toFormulaStar h.1) (B.toFormulaStar h.2)
  | .nabla A, h => .nabla (A.toFormulaStar h)

@[simp] theorem toFormula_toFormulaStar (A : Formula V) (h : A.IsLStar) :
    (A.toFormulaStar h).toFormula = A := by
  induction A with
  | atom _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ Formula.and (ih₁ h.1) (ih₂ h.2)
  | or _ _ ih₁ ih₂ => exact congrArg₂ Formula.or (ih₁ h.1) (ih₂ h.2)
  | himp _ _ => cases h
  | imp _ _ ih₁ ih₂ => exact congrArg₂ Formula.imp (ih₁ h.1) (ih₂ h.2)
  | nabla _ ih => exact congrArg Formula.nabla (ih h)

end Formula

@[simp] theorem FormulaStar.toFormula_isLStar {V : Type u} (A : FormulaStar V) :
    A.toFormula.IsLStar := by
  induction A <;> simp_all

@[simp] theorem Formula.toFormulaStar_toFormula {V : Type u} (A : FormulaStar V) :
    A.toFormula.toFormulaStar A.toFormula_isLStar = A := by
  rw [← FormulaStar.toFormula_inj, Formula.toFormula_toFormulaStar]

/-- An $\mathcal{L}$-formula contains no $\supset$ iff it lies in `Set.range FormulaStar.toFormula`.
-/
theorem Formula.isLStar_iff_exists_toFormula {V : Type u} (A : Formula V) :
    A.IsLStar ↔ ∃ A₀ : FormulaStar V, A₀.toFormula = A :=
  ⟨fun h ↦ ⟨A.toFormulaStar h, A.toFormula_toFormulaStar h⟩,
    fun ⟨A₀, h⟩ ↦ h ▸ A₀.toFormula_isLStar⟩

namespace Formula
variable {V : Type u}

/-- The universal modality shorthand $\Box A := \top \to A$ in $\mathcal{L}$. -/
@[expose] def box (A : Formula V) : Formula V := .imp .top A
theorem box_def (A : Formula V) : A.box = .imp .top A := rfl
@[simp, grind =] theorem isLStar_box (A : Formula V) : A.box.IsLStar ↔ A.IsLStar := by simp [box]

/-- The $n$-fold application $\nabla^n A$ of $\nabla$ to an $\mathcal{L}$-formula $A$. -/
@[expose] def nablaIter : ℕ → Formula V → Formula V
  | 0, A => A | n + 1, A => .nabla (nablaIter n A)

@[simp, grind =] theorem nablaIter_zero (A : Formula V) : A.nablaIter 0 = A := rfl
theorem nablaIter_succ (n : ℕ) (A : Formula V) : A.nablaIter (n + 1) = .nabla (A.nablaIter n) :=
  rfl
theorem nablaIter_one (A : Formula V) : A.nablaIter 1 = .nabla A := rfl
@[simp, grind =] theorem nablaIter_succ_right (n : ℕ) (A : Formula V) :
    (Formula.nabla A).nablaIter n = A.nablaIter (n + 1) := by
  induction n with | zero => rfl | succ _ ih => exact congrArg Formula.nabla ih
theorem nablaIter_add (m n : ℕ) (A : Formula V) :
    A.nablaIter (m + n) = (A.nablaIter n).nablaIter m := by
  induction m with
  | zero => simp | succ m ih => rw [Nat.succ_add, nablaIter_succ, nablaIter_succ, ih]

/-- Iterated application of $\nabla$ is injective for every exponent $n$. -/
theorem nablaIter_injective (n : ℕ) : Function.Injective (@Formula.nablaIter V n) := by
  induction n with
  | zero => intro _ _ h; exact h | succ _ ih => intro _ _ h; injection h with h'; exact ih h'
@[simp, grind =] theorem nablaIter_inj {n : ℕ} {A B : Formula V} :
    A.nablaIter n = B.nablaIter n ↔ A = B := (nablaIter_injective n).eq_iff
@[simp, grind =] theorem isLStar_nablaIter (n : ℕ) (A : Formula V) :
    (A.nablaIter n).IsLStar ↔ A.IsLStar := by
  induction n with | zero => rfl | succ _ ih => simp [nablaIter_succ, ih]

/-- Predicate testing whether the outermost connective of an $\mathcal{L}$-formula is $\nabla$. -/
@[expose] def IsNabla : Formula V → Prop | .nabla _ => True | _ => False

@[simp] theorem isNabla_nabla (A : Formula V) : (nabla A).IsNabla := trivial
@[simp] theorem not_isNabla_atom (p : V) : ¬ (atom p).IsNabla := id
@[simp] theorem not_isNabla_top : ¬ (top : Formula V).IsNabla := id
@[simp] theorem not_isNabla_bot : ¬ (bot : Formula V).IsNabla := id
@[simp] theorem not_isNabla_and (A B : Formula V) : ¬ (and A B).IsNabla := id
@[simp] theorem not_isNabla_or (A B : Formula V) : ¬ (or A B).IsNabla := id
@[simp] theorem not_isNabla_himp (A B : Formula V) : ¬ (himp A B).IsNabla := id
@[simp] theorem not_isNabla_imp (A B : Formula V) : ¬ (imp A B).IsNabla := id
@[simp] theorem not_isNabla_box (A : Formula V) : ¬ A.box.IsNabla := id
theorem isNabla_iff (A : Formula V) : A.IsNabla ↔ ∃ B, A = .nabla B := by cases A <;> simp

/-- Stripping leading $\nabla$ operators uniquely determines both the count and the body. -/
theorem nablaIter_eq_nablaIter_iff_of_not_isNabla {A B : Formula V} {m n : ℕ}
    (hA : ¬ A.IsNabla) (hB : ¬ B.IsNabla) :
    A.nablaIter m = B.nablaIter n ↔ m = n ∧ A = B := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [nablaIter_zero, nablaIter_succ, Nat.zero_ne_add_one, false_and, iff_false]
      rintro rfl; exact hA trivial
  | succ m ih =>
    cases n with
    | zero =>
      simp only [nablaIter_succ, nablaIter_zero, Nat.add_one_ne_zero, false_and, iff_false]
      rintro rfl; exact hB trivial
    | succ n => rw [nablaIter_succ, nablaIter_succ, Formula.nabla.injEq, ih, Nat.succ_inj]

/-- Decomposition of an $\mathcal{L}$-formula into a $\nabla$-free head and a $\nabla$-prefix count.
-/
theorem exists_not_isNabla_nablaIter (A : Formula V) :
    ∃ (n : ℕ) (B : Formula V), ¬ B.IsNabla ∧ A = B.nablaIter n := by
  induction A with
  | nabla _ ih => rcases ih with ⟨n, B, hB, rfl⟩; exact ⟨n + 1, B, hB, rfl⟩
  | atom p => exact ⟨0, .atom p, id, rfl⟩ | top => exact ⟨0, .top, id, rfl⟩
  | bot => exact ⟨0, .bot, id, rfl⟩ | and B C _ _ => exact ⟨0, .and B C, id, rfl⟩
  | or B C _ _ => exact ⟨0, .or B C, id, rfl⟩ | himp B C _ _ => exact ⟨0, .himp B C, id, rfl⟩
  | imp B C _ _ => exact ⟨0, .imp B C, id, rfl⟩

/-- Rank $\rho(A)$ of an $\mathcal{L}$-formula $A$, assigning $1$ to atoms and constants, leaving
$\nabla$ invariant, and incrementing `max` across binary connectives. -/
@[expose] def rank : Formula V → ℕ
  | .atom _ | .top | .bot => 1
  | .nabla B => B.rank
  | .and B C | .or B C | .himp B C | .imp B C => max B.rank C.rank + 1

@[simp, grind =] theorem rank_atom (p : V) : (atom p).rank = 1 := rfl
@[simp, grind =] theorem rank_top : (top : Formula V).rank = 1 := rfl
@[simp, grind =] theorem rank_bot : (bot : Formula V).rank = 1 := rfl
@[simp, grind =] theorem rank_nabla (B : Formula V) : (nabla B).rank = B.rank := rfl
@[simp, grind =] theorem rank_and (B C : Formula V) : (and B C).rank = max B.rank C.rank + 1 := rfl
@[simp, grind =] theorem rank_or (B C : Formula V) : (or B C).rank = max B.rank C.rank + 1 := rfl
@[simp, grind =] theorem rank_himp (B C : Formula V) : (himp B C).rank = max B.rank C.rank + 1 :=
  rfl
@[simp, grind =] theorem rank_imp (B C : Formula V) : (imp B C).rank = max B.rank C.rank + 1 := rfl
@[simp, grind =] theorem rank_nablaIter (n : ℕ) (A : Formula V) :
    (A.nablaIter n).rank = A.rank := by
  induction n with | zero => rfl | succ _ ih => simp [nablaIter_succ, ih]

/-- Every formula has positive rank $\rho(A) \ge 1$. -/
theorem rank_pos (A : Formula V) : 1 ≤ A.rank := by
  induction A with
  | atom _ | top | bot => exact le_rfl
  | nabla _ ih => exact ih
  | and _ _ _ _ | or _ _ _ _ | himp _ _ _ _ | imp _ _ _ _ => simp

/-- Set of atomic propositions $V(A)$ occurring in an $\mathcal{L}$-formula $A$. -/
@[expose] def vars : Formula V → Set V
  | .atom p => {p} | .top | .bot => ∅
  | .and A B | .or A B | .himp A B | .imp A B => A.vars ∪ B.vars | .nabla A => A.vars

@[simp] theorem vars_atom (p : V) : (atom p).vars = {p} := rfl
@[simp] theorem vars_top : (top : Formula V).vars = ∅ := rfl
@[simp] theorem vars_bot : (bot : Formula V).vars = ∅ := rfl
@[simp] theorem vars_and (A B : Formula V) : (and A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_or (A B : Formula V) : (or A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_himp (A B : Formula V) : (himp A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_imp (A B : Formula V) : (imp A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_nabla (A : Formula V) : (nabla A).vars = A.vars := rfl
@[simp] theorem vars_box (A : Formula V) : A.box.vars = A.vars := by simp [box]
@[simp] theorem vars_nablaIter (n : ℕ) (A : Formula V) : (A.nablaIter n).vars = A.vars := by
  induction n with | zero => rfl | succ _ ih => simp [nablaIter_succ, ih]

end Formula

namespace FormulaStar
variable {V : Type u}

/-- The universal modality shorthand $\Box A := \top \to A$ in $\mathcal{L}_*$. -/
@[expose] def box (A : FormulaStar V) : FormulaStar V := .imp .top A
theorem box_def (A : FormulaStar V) : A.box = .imp .top A := rfl
@[simp, grind =] theorem toFormula_box (A : FormulaStar V) : A.box.toFormula = A.toFormula.box :=
  rfl

/-- The $n$-fold application $\nabla^n A$ of $\nabla$ to an $\mathcal{L}_*$-formula $A$. -/
@[expose] def nablaIter : ℕ → FormulaStar V → FormulaStar V
  | 0, A => A | n + 1, A => .nabla (nablaIter n A)

@[simp, grind =] theorem nablaIter_zero (A : FormulaStar V) : A.nablaIter 0 = A := rfl
theorem nablaIter_succ (n : ℕ) (A : FormulaStar V) :
    A.nablaIter (n + 1) = .nabla (A.nablaIter n) := rfl
theorem nablaIter_one (A : FormulaStar V) : A.nablaIter 1 = .nabla A := rfl
@[simp, grind =] theorem toFormula_nablaIter (n : ℕ) (A : FormulaStar V) :
    (A.nablaIter n).toFormula = A.toFormula.nablaIter n := by
  induction n with | zero => rfl | succ _ ih => simp [nablaIter_succ, Formula.nablaIter_succ, ih]
@[simp, grind =] theorem nablaIter_succ_right (n : ℕ) (A : FormulaStar V) :
    (FormulaStar.nabla A).nablaIter n = A.nablaIter (n + 1) := by rw [← toFormula_inj]; simp
theorem nablaIter_add (m n : ℕ) (A : FormulaStar V) :
    A.nablaIter (m + n) = (A.nablaIter n).nablaIter m := by
  rw [← toFormula_inj]; simp [Formula.nablaIter_add]
theorem nablaIter_injective (n : ℕ) : Function.Injective (@FormulaStar.nablaIter V n) := by
  intro A B h; rw [← toFormula_inj]
  exact Formula.nablaIter_injective n (by simpa using congrArg toFormula h)
@[simp, grind =] theorem nablaIter_inj {n : ℕ} {A B : FormulaStar V} :
    A.nablaIter n = B.nablaIter n ↔ A = B := (nablaIter_injective n).eq_iff

/-- Predicate testing whether the outermost connective of an $\mathcal{L}_*$-formula is $\nabla$. -/
@[expose] def IsNabla : FormulaStar V → Prop | .nabla _ => True | _ => False
@[simp, grind =] theorem isNabla_toFormula (A : FormulaStar V) :
    A.toFormula.IsNabla ↔ A.IsNabla := by cases A <;> rfl
theorem nablaIter_eq_nablaIter_iff_of_not_isNabla {A B : FormulaStar V} {m n : ℕ}
    (hA : ¬ A.IsNabla) (hB : ¬ B.IsNabla) :
    A.nablaIter m = B.nablaIter n ↔ m = n ∧ A = B := by
  rw [← toFormula_inj, toFormula_nablaIter, toFormula_nablaIter,
    Formula.nablaIter_eq_nablaIter_iff_of_not_isNabla (by simpa using hA) (by simpa using hB),
    toFormula_inj]

/-- Set of atomic propositions $V(A)$ occurring in an $\mathcal{L}_*$-formula $A$. -/
@[expose] def vars : FormulaStar V → Set V
  | .atom p => {p} | .top | .bot => ∅
  | .and A B | .or A B | .imp A B => A.vars ∪ B.vars | .nabla A => A.vars

@[simp] theorem vars_atom (p : V) : (atom p).vars = {p} := rfl
@[simp] theorem vars_top : (top : FormulaStar V).vars = ∅ := rfl
@[simp] theorem vars_bot : (bot : FormulaStar V).vars = ∅ := rfl
@[simp] theorem vars_and (A B : FormulaStar V) : (and A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_or (A B : FormulaStar V) : (or A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_imp (A B : FormulaStar V) : (imp A B).vars = A.vars ∪ B.vars := rfl
@[simp] theorem vars_nabla (A : FormulaStar V) : (nabla A).vars = A.vars := rfl
@[simp] theorem vars_toFormula (A : FormulaStar V) : A.toFormula.vars = A.vars := by
  induction A <;> simp_all
@[simp] theorem vars_box (A : FormulaStar V) : A.box.vars = A.vars := by simp [box]
@[simp] theorem vars_nablaIter (n : ℕ) (A : FormulaStar V) : (A.nablaIter n).vars = A.vars := by
  rw [← vars_toFormula, toFormula_nablaIter, Formula.vars_nablaIter, vars_toFormula]

end FormulaStar

/-! ### Multiset Operations and Structural Decompositions -/

section MultisetHelpers
variable {V : Type u}

/-- Multiset $\nabla^n \Gamma := \{\nabla^n A \mid A \in \Gamma\}$ of $\mathcal{L}$-formulas. -/
@[expose] def nablaMultiset (n : ℕ) (Γ : Multiset (Formula V)) : Multiset (Formula V) :=
  Γ.map (Formula.nablaIter n)

/-- Multiset $\nabla^n \Gamma := \{\nabla^n A \mid A \in \Gamma\}$ of $\mathcal{L}_*$-formulas. -/
@[expose] def nablaStarMultiset (n : ℕ) (Γ : Multiset (FormulaStar V)) : Multiset (FormulaStar V) :=
  Γ.map (FormulaStar.nablaIter n)

@[simp] theorem nablaMultiset_zero (Γ : Multiset (Formula V)) : nablaMultiset 0 Γ = Γ :=
  Multiset.map_id Γ
@[simp] theorem nablaMultiset_zero_multiset (n : ℕ) : nablaMultiset n (0 : Multiset (Formula V)) = 0
    := rfl
@[simp] theorem nablaMultiset_singleton (n : ℕ) (A : Formula V) :
    nablaMultiset n {A} = {A.nablaIter n} := rfl
@[simp] theorem nablaMultiset_cons (n : ℕ) (A : Formula V) (Γ : Multiset (Formula V)) :
    nablaMultiset n (A ::ₘ Γ) = A.nablaIter n ::ₘ nablaMultiset n Γ := Multiset.map_cons _ _ _
@[simp] theorem nablaMultiset_add_multiset (n : ℕ) (Γ Θ : Multiset (Formula V)) :
    nablaMultiset n (Γ + Θ) = nablaMultiset n Γ + nablaMultiset n Θ := Multiset.map_add _ _ _
@[simp] theorem nablaMultiset_add (m n : ℕ) (Γ : Multiset (Formula V)) :
    nablaMultiset (m + n) Γ = nablaMultiset m (nablaMultiset n Γ) := by
  simp [nablaMultiset, Multiset.map_map, Formula.nablaIter_add]
theorem nablaMultiset_one (Γ : Multiset (Formula V)) : nablaMultiset 1 Γ = Γ.map Formula.nabla :=
  rfl
@[simp] theorem nablaMultiset_inj {n : ℕ} {Γ Θ : Multiset (Formula V)} :
    nablaMultiset n Γ = nablaMultiset n Θ ↔ Γ = Θ :=
  (Multiset.map_injective (Formula.nablaIter_injective n)).eq_iff
@[simp] theorem mem_nablaMultiset {n : ℕ} {Γ : Multiset (Formula V)} {B : Formula V} :
    B ∈ nablaMultiset n Γ ↔ ∃ A ∈ Γ, A.nablaIter n = B := Multiset.mem_map

@[simp] theorem nablaStarMultiset_zero (Γ : Multiset (FormulaStar V)) : nablaStarMultiset 0 Γ = Γ :=
  Multiset.map_id Γ
@[simp] theorem nablaStarMultiset_zero_multiset (n : ℕ) :
    nablaStarMultiset n (0 : Multiset (FormulaStar V)) = 0 := rfl
@[simp] theorem nablaStarMultiset_singleton (n : ℕ) (A : FormulaStar V) :
    nablaStarMultiset n {A} = {A.nablaIter n} := rfl
@[simp] theorem nablaStarMultiset_cons (n : ℕ) (A : FormulaStar V) (Γ : Multiset (FormulaStar V)) :
    nablaStarMultiset n (A ::ₘ Γ) = A.nablaIter n ::ₘ nablaStarMultiset n Γ :=
  Multiset.map_cons _ _ _
@[simp] theorem nablaStarMultiset_add_multiset (n : ℕ) (Γ Θ : Multiset (FormulaStar V)) :
    nablaStarMultiset n (Γ + Θ) = nablaStarMultiset n Γ + nablaStarMultiset n Θ :=
  Multiset.map_add _ _ _
@[simp] theorem nablaStarMultiset_add (m n : ℕ) (Γ : Multiset (FormulaStar V)) :
    nablaStarMultiset (m + n) Γ = nablaStarMultiset m (nablaStarMultiset n Γ) := by
  simp [nablaStarMultiset, Multiset.map_map, FormulaStar.nablaIter_add]
theorem nablaStarMultiset_one (Γ : Multiset (FormulaStar V)) :
    nablaStarMultiset 1 Γ = Γ.map FormulaStar.nabla := rfl
@[simp] theorem nablaStarMultiset_inj {n : ℕ} {Γ Θ : Multiset (FormulaStar V)} :
    nablaStarMultiset n Γ = nablaStarMultiset n Θ ↔ Γ = Θ :=
  (Multiset.map_injective (FormulaStar.nablaIter_injective n)).eq_iff
@[simp] theorem mem_nablaStarMultiset {n : ℕ} {Γ : Multiset (FormulaStar V)} {B : FormulaStar V} :
    B ∈ nablaStarMultiset n Γ ↔ ∃ A ∈ Γ, A.nablaIter n = B := Multiset.mem_map
@[simp] theorem map_toFormula_nablaStarMultiset (n : ℕ) (Γ : Multiset (FormulaStar V)) :
    (nablaStarMultiset n Γ).map FormulaStar.toFormula =
      nablaMultiset n (Γ.map FormulaStar.toFormula) := by
  simp [nablaStarMultiset, nablaMultiset, Multiset.map_map]

/-- Multiset $\Box \Gamma := \{\Box A \mid A \in \Gamma\}$ of $\mathcal{L}$-formulas. -/
@[expose] def boxMultiset (Γ : Multiset (Formula V)) : Multiset (Formula V) := Γ.map Formula.box

/-- Multiset $\Box \Gamma := \{\Box A \mid A \in \Gamma\}$ of $\mathcal{L}_*$-formulas. -/
@[expose] def boxStarMultiset (Γ : Multiset (FormulaStar V)) : Multiset (FormulaStar V) :=
  Γ.map FormulaStar.box

@[simp] theorem boxMultiset_zero : boxMultiset (0 : Multiset (Formula V)) = 0 := rfl
@[simp] theorem boxMultiset_singleton (A : Formula V) : boxMultiset {A} = {A.box} := rfl
@[simp] theorem boxMultiset_cons (A : Formula V) (Γ : Multiset (Formula V)) :
    boxMultiset (A ::ₘ Γ) = A.box ::ₘ boxMultiset Γ := Multiset.map_cons _ _ _
@[simp] theorem boxMultiset_add (Γ Θ : Multiset (Formula V)) :
    boxMultiset (Γ + Θ) = boxMultiset Γ + boxMultiset Θ := Multiset.map_add _ _ _
@[simp] theorem mem_boxMultiset {Γ : Multiset (Formula V)} {B : Formula V} :
    B ∈ boxMultiset Γ ↔ ∃ A ∈ Γ, A.box = B := Multiset.mem_map
@[simp] theorem boxStarMultiset_zero : boxStarMultiset (0 : Multiset (FormulaStar V)) = 0 := rfl
@[simp] theorem boxStarMultiset_singleton (A : FormulaStar V) : boxStarMultiset {A} = {A.box} := rfl
@[simp] theorem boxStarMultiset_cons (A : FormulaStar V) (Γ : Multiset (FormulaStar V)) :
    boxStarMultiset (A ::ₘ Γ) = A.box ::ₘ boxStarMultiset Γ := Multiset.map_cons _ _ _
@[simp] theorem boxStarMultiset_add (Γ Θ : Multiset (FormulaStar V)) :
    boxStarMultiset (Γ + Θ) = boxStarMultiset Γ + boxStarMultiset Θ := Multiset.map_add _ _ _
@[simp] theorem map_toFormula_boxStarMultiset (Γ : Multiset (FormulaStar V)) :
    (boxStarMultiset Γ).map FormulaStar.toFormula = boxMultiset (Γ.map FormulaStar.toFormula) := by
  simp [boxStarMultiset, boxMultiset, Multiset.map_map, Function.comp_def]

/-- Set of atomic propositions $V(\Gamma) := \bigcup_{A \in \Gamma} V(A)$ occurring in $\Gamma$. -/
@[expose] def varsMultiset (Γ : Multiset (Formula V)) : Set V := {p | ∃ A ∈ Γ, p ∈ A.vars}

@[simp] theorem mem_varsMultiset {Γ : Multiset (Formula V)} {p : V} :
    p ∈ varsMultiset Γ ↔ ∃ A ∈ Γ, p ∈ A.vars := Iff.rfl
@[simp] theorem varsMultiset_zero : varsMultiset (0 : Multiset (Formula V)) = ∅ := by
  ext p; simp [varsMultiset]
@[simp] theorem varsMultiset_singleton (A : Formula V) : varsMultiset {A} = A.vars := by
  ext p; simp [varsMultiset]
@[simp] theorem varsMultiset_cons (A : Formula V) (Γ : Multiset (Formula V)) :
    varsMultiset (A ::ₘ Γ) = A.vars ∪ varsMultiset Γ := by
  ext p; simp [varsMultiset, or_and_right, exists_or]
@[simp] theorem varsMultiset_add (Γ Θ : Multiset (Formula V)) :
    varsMultiset (Γ + Θ) = varsMultiset Γ ∪ varsMultiset Θ := by
  ext p; simp [varsMultiset, or_and_right, exists_or]
@[simp] theorem varsMultiset_nablaMultiset (n : ℕ) (Γ : Multiset (Formula V)) :
    varsMultiset (nablaMultiset n Γ) = varsMultiset Γ := by ext p; simp [varsMultiset]
@[simp] theorem varsMultiset_boxMultiset (Γ : Multiset (Formula V)) :
    varsMultiset (boxMultiset Γ) = varsMultiset Γ := by ext p; simp [varsMultiset]
theorem varsMultiset_mono {Γ Θ : Multiset (Formula V)} (h : Γ ≤ Θ) :
    varsMultiset Γ ⊆ varsMultiset Θ := fun _ ⟨A, hA, hp⟩ ↦ ⟨A, Multiset.mem_of_le h hA, hp⟩

/-- Case-split characterization for equality of two singleton-extended multisets. -/
theorem multiset_add_singleton_eq_add_singleton {α : Type u} {Γ₁ Γ₂ : Multiset α} {a b : α} :
    Γ₁ + {a} = Γ₂ + {b} ↔
      (a = b ∧ Γ₁ = Γ₂) ∨ (a ≠ b ∧ ∃ Ξ, Γ₁ = Ξ + {b} ∧ Γ₂ = Ξ + {a}) := by
  classical
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab; exact Or.inl ⟨rfl, Multiset.add_left_inj.mp h⟩
    · have hb : b ∈ Γ₁ + {a} := h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self b))
      have hb₁ : b ∈ Γ₁ := (Multiset.mem_add.mp hb).resolve_right
        (fun hba ↦ hab (Multiset.mem_singleton.mp hba).symm)
      have hΓ₁ : Γ₁ = Γ₁.erase b + {b} :=
        (Multiset.cons_erase hb₁).symm.trans (by rw [← Multiset.singleton_add, Multiset.add_comm])
      refine Or.inr ⟨hab, Γ₁.erase b, hΓ₁, ?_⟩
      have h' : (Γ₁.erase b + {a}) + {b} = Γ₂ + {b} := by
        calc
          (Γ₁.erase b + {a}) + {b} = (Γ₁.erase b + {b}) + {a} := by
            rw [Multiset.add_assoc, Multiset.add_comm {a} {b}, ← Multiset.add_assoc]
          _ = Γ₁ + {a} := by rw [← hΓ₁]
          _ = Γ₂ + {b} := h
      exact (Multiset.add_left_inj.mp h').symm
  · rintro (⟨rfl, rfl⟩ | ⟨_, Ξ, rfl, rfl⟩)
    · rfl
    · rw [Multiset.add_assoc, Multiset.add_comm {b} {a}, ← Multiset.add_assoc]

/-- Case-split characterization for `Γ + {a} = Γ₁ + Θ`. -/
theorem multiset_add_singleton_eq_add {α : Type u} {Γ Γ₁ Θ : Multiset α} {a : α} :
    Γ + {a} = Γ₁ + Θ ↔
      (∃ Γ₁', Γ₁ = Γ₁' + {a} ∧ Γ = Γ₁' + Θ) ∨ (∃ Θ', Θ = Θ' + {a} ∧ Γ = Γ₁ + Θ') := by
  classical
  constructor
  · intro h
    have ha : a ∈ Γ₁ + Θ := h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self a))
    rcases Multiset.mem_add.mp ha with ha₁ | ha₂
    · have hΓ₁ : Γ₁ = Γ₁.erase a + {a} :=
        (Multiset.cons_erase ha₁).symm.trans (by rw [← Multiset.singleton_add, Multiset.add_comm])
      refine Or.inl ⟨Γ₁.erase a, hΓ₁, (Multiset.add_left_inj (u := {a})).mp ?_⟩
      calc
        Γ + {a} = Γ₁ + Θ := h
        _ = (Γ₁.erase a + {a}) + Θ := by rw [← hΓ₁]
        _ = (Γ₁.erase a + Θ) + {a} := by
          rw [Multiset.add_assoc, Multiset.add_comm {a} Θ, ← Multiset.add_assoc]
    · have hΘ : Θ = Θ.erase a + {a} :=
        (Multiset.cons_erase ha₂).symm.trans (by rw [← Multiset.singleton_add, Multiset.add_comm])
      refine Or.inr ⟨Θ.erase a, hΘ, (Multiset.add_left_inj (u := {a})).mp ?_⟩
      calc
        Γ + {a} = Γ₁ + Θ := h
        _ = Γ₁ + (Θ.erase a + {a}) := by rw [← hΘ]
        _ = (Γ₁ + Θ.erase a) + {a} := (Multiset.add_assoc _ _ _).symm
  · rintro (⟨Γ₁', rfl, rfl⟩ | ⟨Θ', rfl, rfl⟩)
    · rw [Multiset.add_assoc, Multiset.add_comm Θ {a}, ← Multiset.add_assoc]
    · rw [Multiset.add_assoc]

/-- Decomposition of `Γ + {A} = nablaMultiset 1 Θ`. -/
theorem multiset_add_singleton_eq_nablaMultiset_one {Γ Θ : Multiset (Formula V)} {A : Formula V} :
    Γ + {A} = nablaMultiset 1 Θ ↔
      ∃ B Θ', A = .nabla B ∧ Θ = Θ' + {B} ∧ Γ = nablaMultiset 1 Θ' := by
  classical
  constructor
  · intro h
    have hA : A ∈ nablaMultiset 1 Θ :=
      h ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self A))
    rcases mem_nablaMultiset.mp hA with ⟨B, hB, rfl⟩
    have hΘ : Θ = Θ.erase B + {B} :=
      (Multiset.cons_erase hB).symm.trans (by rw [← Multiset.singleton_add, Multiset.add_comm])
    refine ⟨B, Θ.erase B, rfl, hΘ, (Multiset.add_left_inj (u := {.nabla B})).mp ?_⟩
    calc
      Γ + {.nabla B} = nablaMultiset 1 Θ := h
      _ = nablaMultiset 1 (Θ.erase B + {B}) := by rw [← hΘ]
      _ = nablaMultiset 1 (Θ.erase B) + {.nabla B} := by simp [Formula.nablaIter_one]
  · rintro ⟨B, Θ', rfl, rfl, rfl⟩
    simp [Formula.nablaIter_one]

/-- Common refinement of two binary partitions `Γ₁ + Γ₂ = Θ₁ + Θ₂` of the same multiset. -/
theorem multiset_add_eq_add_partition {α : Type u} {Γ₁ Γ₂ Θ₁ Θ₂ : Multiset α}
    (h : Γ₁ + Γ₂ = Θ₁ + Θ₂) :
    ∃ M₁₁ M₁₂ M₂₁ M₂₂ : Multiset α,
      Γ₁ = M₁₁ + M₁₂ ∧ Γ₂ = M₂₁ + M₂₂ ∧ Θ₁ = M₁₁ + M₂₁ ∧ Θ₂ = M₁₂ + M₂₂ := by
  induction Γ₁ using Multiset.induction_on generalizing Θ₁ Θ₂ with
  | empty =>
    rw [Multiset.zero_add] at h
    exact ⟨0, 0, Θ₁, Θ₂, by simp, h, by simp, by simp⟩
  | cons a Γ₁ ih =>
    have h' : (Γ₁ + Γ₂) + {a} = Θ₁ + Θ₂ := by
      calc
        (Γ₁ + Γ₂) + {a} = {a} + (Γ₁ + Γ₂) := Multiset.add_comm _ _
        _ = ({a} + Γ₁) + Γ₂ := (Multiset.add_assoc _ _ _).symm
        _ = (a ::ₘ Γ₁) + Γ₂ := by rw [Multiset.singleton_add]
        _ = Θ₁ + Θ₂ := h
    rcases multiset_add_singleton_eq_add.mp h' with ⟨Θ₁', rfl, h''⟩ | ⟨Θ₂', rfl, h''⟩
    · rcases ih h'' with ⟨M₁₁, M₁₂, M₂₁, M₂₂, rfl, rfl, rfl, rfl⟩
      refine ⟨a ::ₘ M₁₁, M₁₂, M₂₁, M₂₂, ?_, rfl, ?_, rfl⟩
      · rw [← Multiset.singleton_add, ← Multiset.add_assoc, Multiset.singleton_add]
      · calc
          (M₁₁ + M₂₁) + {a} = {a} + (M₁₁ + M₂₁) := Multiset.add_comm _ _
          _ = ({a} + M₁₁) + M₂₁ := (Multiset.add_assoc _ _ _).symm
          _ = a ::ₘ M₁₁ + M₂₁ := by rw [Multiset.singleton_add]
    · rcases ih h'' with ⟨M₁₁, M₁₂, M₂₁, M₂₂, rfl, rfl, rfl, rfl⟩
      refine ⟨M₁₁, a ::ₘ M₁₂, M₂₁, M₂₂, ?_, rfl, rfl, ?_⟩
      · calc
          a ::ₘ (M₁₁ + M₁₂) = {a} + (M₁₁ + M₁₂) := by rw [← Multiset.singleton_add]
          _ = ({a} + M₁₁) + M₁₂ := (Multiset.add_assoc _ _ _).symm
          _ = (M₁₁ + {a}) + M₁₂ := by rw [Multiset.add_comm {a} M₁₁]
          _ = M₁₁ + ({a} + M₁₂) := Multiset.add_assoc _ _ _
          _ = M₁₁ + a ::ₘ M₁₂ := by rw [Multiset.singleton_add]
      · calc
          (M₁₂ + M₂₂) + {a} = {a} + (M₁₂ + M₂₂) := Multiset.add_comm _ _
          _ = ({a} + M₁₂) + M₂₂ := (Multiset.add_assoc _ _ _).symm
          _ = a ::ₘ M₁₂ + M₂₂ := by rw [Multiset.singleton_add]

/-- Splitting `Γ₁ + Γ₂ = nablaMultiset 1 Θ` into `∇`-images. -/
theorem multiset_add_eq_nablaMultiset_one {Γ₁ Γ₂ Θ : Multiset (Formula V)}
    (h : Γ₁ + Γ₂ = nablaMultiset 1 Θ) :
    ∃ Γ₁' Γ₂' : Multiset (Formula V),
      Γ₁ = nablaMultiset 1 Γ₁' ∧ Γ₂ = nablaMultiset 1 Γ₂' ∧ Θ = Γ₁' + Γ₂' := by
  induction Γ₁ using Multiset.induction_on generalizing Θ with
  | empty =>
    rw [Multiset.zero_add] at h
    exact ⟨0, Θ, rfl, h, by simp⟩
  | cons A Γ₁ ih =>
    have h' : (Γ₁ + Γ₂) + {A} = nablaMultiset 1 Θ := by
      calc
        (Γ₁ + Γ₂) + {A} = {A} + (Γ₁ + Γ₂) := Multiset.add_comm _ _
        _ = ({A} + Γ₁) + Γ₂ := (Multiset.add_assoc _ _ _).symm
        _ = (A ::ₘ Γ₁) + Γ₂ := by rw [Multiset.singleton_add]
        _ = nablaMultiset 1 Θ := h
    rcases multiset_add_singleton_eq_nablaMultiset_one.mp h' with ⟨B, Θ', rfl, rfl, h''⟩
    rcases ih h'' with ⟨Γ₁', Γ₂', rfl, rfl, rfl⟩
    refine ⟨B ::ₘ Γ₁', Γ₂', by simp [Formula.nablaIter_one], rfl, ?_⟩
    calc
      (Γ₁' + Γ₂') + {B} = {B} + (Γ₁' + Γ₂') := Multiset.add_comm _ _
      _ = ({B} + Γ₁') + Γ₂' := (Multiset.add_assoc _ _ _).symm
      _ = B ::ₘ Γ₁' + Γ₂' := by rw [Multiset.singleton_add]

end MultisetHelpers

/-! ### Finite and Multiset Conjunctions and Disjunctions -/

/-- Canonical list representative chosen for a multiset `M : Multiset α`, sending `0` to `[]`. -/
noncomputable def multisetToList {α : Type w} (M : Multiset α) : List α := by
  classical exact if M = 0 then [] else Classical.choose (Quot.exists_rep M)

@[simp] theorem multisetToList_zero {α : Type w} : multisetToList (0 : Multiset α) = [] := by
  unfold multisetToList; split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp] theorem ofList_multisetToList {α : Type w} (M : Multiset α) :
    Multiset.ofList (multisetToList M) = M := by
  unfold multisetToList; split_ifs with h
  · subst h; rfl
  · exact Classical.choose_spec (Quot.exists_rep M)

@[simp] theorem mem_multisetToList {α : Type w} {M : Multiset α} {a : α} :
    a ∈ multisetToList M ↔ a ∈ M := by
  rw [← Multiset.mem_coe, ofList_multisetToList]

@[simp] theorem multisetToList_singleton {α : Type w} (a : α) :
    multisetToList ({a} : Multiset α) = [a] := by
  have h : Multiset.ofList (multisetToList ({a} : Multiset α)) = Multiset.ofList [a] := by
    rw [ofList_multisetToList]; rfl
  exact List.perm_singleton.mp (Multiset.coe_eq_coe.mp h)

/-- Canonical list representative chosen for `I : Finset ι`, sending `∅` to `[]` without requiring
`[DecidableEq ι]`. -/
noncomputable def finsetToList {ι : Type w} (I : Finset ι) : List ι :=
  multisetToList I.val

@[simp] theorem finsetToList_empty {ι : Type w} : finsetToList (∅ : Finset ι) = [] :=
  multisetToList_zero
@[simp] theorem ofList_finsetToList {ι : Type w} (I : Finset ι) :
    Multiset.ofList (finsetToList I) = I.val := ofList_multisetToList I.val
theorem nodup_finsetToList {ι : Type w} (I : Finset ι) : (finsetToList I).Nodup := by
  rw [← Multiset.coe_nodup, ofList_finsetToList]; exact I.nodup
@[simp] theorem mem_finsetToList {ι : Type w} {I : Finset ι} {i : ι} :
    i ∈ finsetToList I ↔ i ∈ I := mem_multisetToList
@[simp] theorem finsetToList_singleton {ι : Type w} (i : ι) :
    finsetToList ({i} : Finset ι) = [i] := multisetToList_singleton i

namespace Formula
variable {V : Type u}

/-- Right-associated conjunction of a list of $\mathcal{L}$-formulas. -/
@[expose] def conjList : List (Formula V) → Formula V
  | [] => .top | [A] => A | A :: B :: L => .and A (conjList (B :: L))
@[simp] theorem conjList_nil : conjList ([] : List (Formula V)) = .top := rfl
@[simp] theorem conjList_singleton (A : Formula V) : conjList [A] = A := rfl
@[simp] theorem conjList_cons_cons (A B : Formula V) (L : List (Formula V)) :
    conjList (A :: B :: L) = .and A (conjList (B :: L)) := rfl

/-- Right-associated disjunction of a list of $\mathcal{L}$-formulas. -/
@[expose] def disjList : List (Formula V) → Formula V
  | [] => .bot | [A] => A | A :: B :: L => .or A (disjList (B :: L))
@[simp] theorem disjList_nil : disjList ([] : List (Formula V)) = .bot := rfl
@[simp] theorem disjList_singleton (A : Formula V) : disjList [A] = A := rfl
@[simp] theorem disjList_cons_cons (A B : Formula V) (L : List (Formula V)) :
    disjList (A :: B :: L) = .or A (disjList (B :: L)) := rfl

/-- Finite conjunction $\bigwedge \Gamma$ of a multiset of $\mathcal{L}$-formulas ($\bigwedge
\varnothing = \top$). -/
noncomputable def multisetConj (Γ : Multiset (Formula V)) : Formula V :=
  conjList (multisetToList Γ)
theorem multisetConj_def (Γ : Multiset (Formula V)) :
    multisetConj Γ = conjList (multisetToList Γ) := by rfl
@[simp] theorem multisetConj_zero : multisetConj (0 : Multiset (Formula V)) = .top := by
  simp [multisetConj]
@[simp] theorem multisetConj_singleton (A : Formula V) : multisetConj {A} = A := by
  simp [multisetConj]
theorem exists_list_multisetConj (Γ : Multiset (Formula V)) :
    ∃ L : List (Formula V), Multiset.ofList L = Γ ∧ multisetConj Γ = conjList L := by
  exact ⟨multisetToList Γ, ofList_multisetToList Γ, rfl⟩

/-- Finite disjunction $\bigvee \Gamma$ of a multiset of $\mathcal{L}$-formulas ($\bigvee
\varnothing = \bot$). -/
noncomputable def multisetDisj (Γ : Multiset (Formula V)) : Formula V :=
  disjList (multisetToList Γ)
theorem multisetDisj_def (Γ : Multiset (Formula V)) :
    multisetDisj Γ = disjList (multisetToList Γ) := by rfl
@[simp] theorem multisetDisj_zero : multisetDisj (0 : Multiset (Formula V)) = .bot := by
  simp [multisetDisj]
@[simp] theorem multisetDisj_singleton (A : Formula V) : multisetDisj {A} = A := by
  simp [multisetDisj]

/-- Finite conjunction $\bigwedge_{i \in I} f(i)$ over `I : Finset ι` in $\mathcal{L}$. -/
noncomputable def bigConj {ι : Type w} (I : Finset ι) (f : ι → Formula V) : Formula V :=
  conjList ((finsetToList I).map f)
theorem bigConj_def {ι : Type w} (I : Finset ι) (f : ι → Formula V) :
    bigConj I f = conjList ((finsetToList I).map f) := by rfl
@[simp] theorem bigConj_empty {ι : Type w} (f : ι → Formula V) : bigConj (∅ : Finset ι) f = .top :=
  by simp [bigConj]
@[simp] theorem bigConj_singleton {ι : Type w} (i : ι) (f : ι → Formula V) :
    bigConj ({i} : Finset ι) f = f i := by simp [bigConj]
theorem exists_list_bigConj {ι : Type w} (I : Finset ι) (f : ι → Formula V) :
    ∃ L : List ι, Multiset.ofList L = I.val ∧ bigConj I f = conjList (L.map f) := by
  exact ⟨finsetToList I, ofList_finsetToList I, rfl⟩

/-- Finite disjunction $\bigvee_{i \in I} f(i)$ over `I : Finset ι` in $\mathcal{L}$. -/
noncomputable def bigDisj {ι : Type w} (I : Finset ι) (f : ι → Formula V) : Formula V :=
  disjList ((finsetToList I).map f)
theorem bigDisj_def {ι : Type w} (I : Finset ι) (f : ι → Formula V) :
    bigDisj I f = disjList ((finsetToList I).map f) := by rfl
@[simp] theorem bigDisj_empty {ι : Type w} (f : ι → Formula V) : bigDisj (∅ : Finset ι) f = .bot :=
  by simp [bigDisj]
@[simp] theorem bigDisj_singleton {ι : Type w} (i : ι) (f : ι → Formula V) :
    bigDisj ({i} : Finset ι) f = f i := by simp [bigDisj]
theorem exists_list_bigDisj {ι : Type w} (I : Finset ι) (f : ι → Formula V) :
    ∃ L : List ι, Multiset.ofList L = I.val ∧ bigDisj I f = disjList (L.map f) := by
  exact ⟨finsetToList I, ofList_finsetToList I, rfl⟩

end Formula

namespace FormulaStar
variable {V : Type u}

/-- Right-associated conjunction of a list of $\mathcal{L}_*$-formulas. -/
@[expose] def conjList : List (FormulaStar V) → FormulaStar V
  | [] => .top | [A] => A | A :: B :: L => .and A (conjList (B :: L))
@[simp] theorem conjList_nil : conjList ([] : List (FormulaStar V)) = .top := rfl
@[simp] theorem conjList_singleton (A : FormulaStar V) : conjList [A] = A := rfl
@[simp] theorem conjList_cons_cons (A B : FormulaStar V) (L : List (FormulaStar V)) :
    conjList (A :: B :: L) = .and A (conjList (B :: L)) := rfl
@[simp] theorem toFormula_conjList (L : List (FormulaStar V)) :
    (conjList L).toFormula = Formula.conjList (L.map toFormula) := by
  match L with | [] | [_] => rfl | _ :: B :: rest => simp [toFormula_conjList (B :: rest)]

/-- Right-associated disjunction of a list of $\mathcal{L}_*$-formulas. -/
@[expose] def disjList : List (FormulaStar V) → FormulaStar V
  | [] => .bot | [A] => A | A :: B :: L => .or A (disjList (B :: L))
@[simp] theorem disjList_nil : disjList ([] : List (FormulaStar V)) = .bot := rfl
@[simp] theorem disjList_singleton (A : FormulaStar V) : disjList [A] = A := rfl
@[simp] theorem disjList_cons_cons (A B : FormulaStar V) (L : List (FormulaStar V)) :
    disjList (A :: B :: L) = .or A (disjList (B :: L)) := rfl
@[simp] theorem toFormula_disjList (L : List (FormulaStar V)) :
    (disjList L).toFormula = Formula.disjList (L.map toFormula) := by
  match L with | [] | [_] => rfl | _ :: B :: rest => simp [toFormula_disjList (B :: rest)]

/-- Finite conjunction $\bigwedge_{i \in I} f(i)$ over `I : Finset ι` in $\mathcal{L}_*$. -/
noncomputable def bigConj {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) : FormulaStar V :=
  conjList ((finsetToList I).map f)
theorem bigConj_def {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) :
    bigConj I f = conjList ((finsetToList I).map f) := by rfl
@[simp] theorem bigConj_empty {ι : Type w} (f : ι → FormulaStar V) :
    bigConj (∅ : Finset ι) f = .top := by simp [bigConj]
@[simp] theorem bigConj_singleton {ι : Type w} (i : ι) (f : ι → FormulaStar V) :
    bigConj ({i} : Finset ι) f = f i := by simp [bigConj]
@[simp] theorem toFormula_bigConj {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) :
    (bigConj I f).toFormula = Formula.bigConj I (fun i ↦ (f i).toFormula) := by
  simp [bigConj, Formula.bigConj, List.map_map, Function.comp_def]
theorem exists_list_bigConj {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) :
    ∃ L : List ι, Multiset.ofList L = I.val ∧ bigConj I f = conjList (L.map f) := by
  exact ⟨finsetToList I, ofList_finsetToList I, rfl⟩

/-- Finite disjunction $\bigvee_{i \in I} f(i)$ over `I : Finset ι` in $\mathcal{L}_*$. -/
noncomputable def bigDisj {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) : FormulaStar V :=
  disjList ((finsetToList I).map f)
theorem bigDisj_def {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) :
    bigDisj I f = disjList ((finsetToList I).map f) := by rfl
@[simp] theorem bigDisj_empty {ι : Type w} (f : ι → FormulaStar V) :
    bigDisj (∅ : Finset ι) f = .bot := by simp [bigDisj]
@[simp] theorem bigDisj_singleton {ι : Type w} (i : ι) (f : ι → FormulaStar V) :
    bigDisj ({i} : Finset ι) f = f i := by simp [bigDisj]
@[simp] theorem toFormula_bigDisj {ι : Type w} (I : Finset ι) (f : ι → FormulaStar V) :
    (bigDisj I f).toFormula = Formula.bigDisj I (fun i ↦ (f i).toFormula) := by
  simp [bigDisj, Formula.bigDisj, List.map_map, Function.comp_def]

end FormulaStar

/-! ### Subformulas, $\nabla$-Subformulas, and Modal Variants -/

namespace Formula
variable {V : Type u}

/-- Reflexive-transitive subformula relation `Formula.IsSubformula A B`. -/
@[expose] def IsSubformula (A : Formula V) : Formula V → Prop
  | .atom p => A = .atom p | .top => A = .top | .bot => A = .bot
  | .and B C => A = .and B C ∨ IsSubformula A B ∨ IsSubformula A C
  | .or B C => A = .or B C ∨ IsSubformula A B ∨ IsSubformula A C
  | .himp B C => A = .himp B C ∨ IsSubformula A B ∨ IsSubformula A C
  | .imp B C => A = .imp B C ∨ IsSubformula A B ∨ IsSubformula A C
  | .nabla B => A = .nabla B ∨ IsSubformula A B

@[simp] theorem isSubformula_atom {A : Formula V} {p : V} :
    A.IsSubformula (.atom p) ↔ A = .atom p := Iff.rfl
@[simp] theorem isSubformula_top {A : Formula V} : A.IsSubformula .top ↔ A = .top := Iff.rfl
@[simp] theorem isSubformula_bot {A : Formula V} : A.IsSubformula .bot ↔ A = .bot := Iff.rfl
@[simp] theorem isSubformula_and {A B C : Formula V} :
    A.IsSubformula (.and B C) ↔ A = .and B C ∨ A.IsSubformula B ∨ A.IsSubformula C := Iff.rfl
@[simp] theorem isSubformula_or {A B C : Formula V} :
    A.IsSubformula (.or B C) ↔ A = .or B C ∨ A.IsSubformula B ∨ A.IsSubformula C := Iff.rfl
@[simp] theorem isSubformula_himp {A B C : Formula V} :
    A.IsSubformula (.himp B C) ↔ A = .himp B C ∨ A.IsSubformula B ∨ A.IsSubformula C := Iff.rfl
@[simp] theorem isSubformula_imp {A B C : Formula V} :
    A.IsSubformula (.imp B C) ↔ A = .imp B C ∨ A.IsSubformula B ∨ A.IsSubformula C := Iff.rfl
@[simp] theorem isSubformula_nabla {A B : Formula V} :
    A.IsSubformula (.nabla B) ↔ A = .nabla B ∨ A.IsSubformula B := Iff.rfl

@[simp, refl] theorem IsSubformula.refl (A : Formula V) : A.IsSubformula A := by
  cases A <;> simp

theorem IsSubformula.trans {A B C : Formula V} (hAB : A.IsSubformula B)
    (hBC : B.IsSubformula C) : A.IsSubformula C := by
  induction C with
  | atom _ | top | bot => rcases hBC with rfl; exact hAB
  | and _ _ ihD ihE | or _ _ ihD ihE | himp _ _ ihD ihE | imp _ _ ihD ihE =>
    rcases hBC with rfl | hBD | hBE
    · exact hAB
    · exact Or.inr (Or.inl (ihD hBD))
    · exact Or.inr (Or.inr (ihE hBE))
  | nabla _ ihD =>
    rcases hBC with rfl | hBD
    · exact hAB
    · exact Or.inr (ihD hBD)

theorem isSubformula_nablaIter (n : ℕ) (A : Formula V) : A.IsSubformula (A.nablaIter n) := by
  induction n with | zero => exact .refl A | succ _ ih => exact Or.inr ih

/-- Membership in $\mathcal{L}_*$ is inherited downward by subformulas. -/
theorem IsLStar.of_isSubformula {A B : Formula V} (hB : B.IsLStar) (hAB : A.IsSubformula B) :
    A.IsLStar := by
  induction B with
  | atom _ | top | bot => rcases hAB with rfl; exact hB
  | and _ _ ihC ihD | or _ _ ihC ihD | imp _ _ ihC ihD =>
    rcases hAB with rfl | hAC | hAD
    · exact hB
    · exact ihC hB.1 hAC
    · exact ihD hB.2 hAD
  | himp _ _ => cases hB
  | nabla _ ihC =>
    rcases hAB with rfl | hAC
    · exact hB
    · exact ihC hB hAC

/-- Subformula-up-to-$\nabla$ relation: $A = \nabla^n C$ for some subformula $C$ of $B$. -/
def IsNablaSubformula (A B : Formula V) : Prop :=
  ∃ C, Formula.IsSubformula C B ∧ ∃ n : ℕ, A = C.nablaIter n

theorem isNablaSubformula_def (A B : Formula V) :
    A.IsNablaSubformula B = (∃ C, Formula.IsSubformula C B ∧ ∃ n : ℕ, A = C.nablaIter n) := by rfl
@[grind =] theorem isNablaSubformula_iff {A B : Formula V} :
    A.IsNablaSubformula B ↔ ∃ C, Formula.IsSubformula C B ∧ ∃ n : ℕ, A = C.nablaIter n := by
  exact Iff.rfl
@[simp, refl] theorem IsNablaSubformula.refl (A : Formula V) : A.IsNablaSubformula A := by
  exact ⟨A, .refl A, 0, rfl⟩
theorem IsSubformula.isNablaSubformula {A B : Formula V} (h : A.IsSubformula B) :
    A.IsNablaSubformula B := by
  exact ⟨A, h, 0, rfl⟩
theorem IsNablaSubformula.nabla {A B : Formula V} (h : A.IsNablaSubformula B) :
    (Formula.nabla A).IsNablaSubformula B := by
  rcases h with ⟨C, hCB, n, rfl⟩; exact ⟨C, hCB, n + 1, rfl⟩
theorem IsNablaSubformula.nablaIter {A B : Formula V} (m : ℕ) (h : A.IsNablaSubformula B) :
    (A.nablaIter m).IsNablaSubformula B := by
  rcases h with ⟨C, hCB, n, rfl⟩; exact ⟨C, hCB, m + n, (Formula.nablaIter_add m n C).symm⟩

theorem IsNablaSubformula.trans {A B C : Formula V} (hAB : A.IsNablaSubformula B)
    (hBC : B.IsNablaSubformula C) : A.IsNablaSubformula C := by
  rcases hAB with ⟨D, hDB, m, rfl⟩; rcases hBC with ⟨E, hEC, n, rfl⟩
  have hSub : ∀ (k : ℕ) {X Y : Formula V}, X.IsSubformula (Y.nablaIter k) →
      X.IsNablaSubformula Y := by
    intro k; induction k with
    | zero => intro _ _ hXY; exact hXY.isNablaSubformula
    | succ k ih =>
      intro _ Y hXY; rcases hXY with rfl | hXY'
      · exact ⟨Y, .refl Y, k + 1, rfl⟩
      · exact ih hXY'
  rcases hSub n hDB with ⟨F, hFE, k, rfl⟩
  exact ⟨F, hFE.trans hEC, m + k, (Formula.nablaIter_add m k F).symm⟩

/-- Membership in $\mathcal{L}_*$ is preserved under taking $\nabla$-subformulas. -/
theorem IsLStar.of_isNablaSubformula {A B : Formula V} (hB : B.IsLStar)
    (hAB : A.IsNablaSubformula B) : A.IsLStar := by
  rcases hAB with ⟨C, hCB, n, rfl⟩; exact (isLStar_nablaIter n C).mpr (hB.of_isSubformula hCB)

/-- Inductive relation `Formula.IsVariant A B` for $\nabla$-$\Box$ variants in $\mathcal{L}$. -/
inductive IsVariant (A : Formula V) : Formula V → Prop
  | refl : IsVariant A A
  | nabla {B : Formula V} : IsVariant A B → IsVariant A (.nabla B)
  | box {B : Formula V} : IsVariant A B → IsVariant A B.box

/-- Set of all modal variants ($\nabla$-$\Box$-combinations) of an $\mathcal{L}$-formula $A$. -/
def variants (A : Formula V) : Set (Formula V) := {B | A.IsVariant B}
theorem variants_def (A : Formula V) : A.variants = {B | A.IsVariant B} := by rfl
@[simp] theorem mem_variants_iff {A B : Formula V} : B ∈ A.variants ↔ A.IsVariant B := by
  exact Iff.rfl
theorem IsVariant.nablaIter {A B : Formula V} (n : ℕ) (h : A.IsVariant B) :
    A.IsVariant (B.nablaIter n) := by
  induction n with | zero => exact h | succ _ ih => exact .nabla ih

/-- Every modal variant of $A$ has the exact same set of atomic propositions $V(B) = V(A)$. -/
theorem IsVariant.vars_eq {A B : Formula V} (h : A.IsVariant B) : B.vars = A.vars := by
  induction h with
  | refl => rfl
  | nabla _ ih => simpa using ih
  | box _ ih => simpa using ih

end Formula

namespace FormulaStar
variable {V : Type u}

/-- Inductive relation `FormulaStar.IsVariant A B` for $\nabla$-$\Box$ variants in $\mathcal{L}_*$.
-/
inductive IsVariant (A : FormulaStar V) : FormulaStar V → Prop
  | refl : IsVariant A A
  | nabla {B : FormulaStar V} : IsVariant A B → IsVariant A (.nabla B)
  | box {B : FormulaStar V} : IsVariant A B → IsVariant A B.box

/-- Set of all modal variants of an $\mathcal{L}_*$-formula $A$. -/
def variants (A : FormulaStar V) : Set (FormulaStar V) := {B | A.IsVariant B}
theorem variants_def (A : FormulaStar V) : A.variants = {B | A.IsVariant B} := by rfl
@[simp] theorem mem_variants_iff {A B : FormulaStar V} : B ∈ A.variants ↔ A.IsVariant B := by
  exact Iff.rfl
theorem IsVariant.toFormula {A B : FormulaStar V} (h : A.IsVariant B) :
    A.toFormula.IsVariant B.toFormula := by
  induction h with | refl => exact .refl | nabla _ ih => exact .nabla ih | box _ ih => exact .box ih

end FormulaStar

/-! ### Sequents over $\mathcal{L}$ and $\mathcal{L}_*$ -/

/-- A single-conclusion sequent $\Gamma \Rightarrow \Delta$ over $\mathcal{L}$. -/
@[ext] structure Sequent (V : Type u) : Type u where
  /-- Left-hand side (antecedent) multiset $\Gamma$ of the sequent. -/
  antecedent : Multiset (Formula V)
  /-- Right-hand side (succedent) $\Delta$ containing at most one formula. -/
  succedent : Option (Formula V)
  deriving DecidableEq

/-- A single-conclusion sequent $\Gamma \Rightarrow \Delta$ over $\mathcal{L}_*$. -/
@[ext] structure SequentStar (V : Type u) : Type u where
  /-- Left-hand side (antecedent) multiset $\Gamma$ of $\mathcal{L}_*$-formulas. -/
  antecedent : Multiset (FormulaStar V)
  /-- Right-hand side (succedent) $\Delta$ containing at most one $\mathcal{L}_*$-formula. -/
  succedent : Option (FormulaStar V)
  deriving DecidableEq

/-- Canonical inclusion of an $\mathcal{L}_*$-sequent into $\mathcal{L}$-sequents. -/
@[expose] def SequentStar.toSequent {V : Type u} (S : SequentStar V) : Sequent V :=
  ⟨S.antecedent.map FormulaStar.toFormula, S.succedent.map FormulaStar.toFormula⟩

@[simp] theorem SequentStar.toSequent_antecedent {V : Type u} (S : SequentStar V) :
    S.toSequent.antecedent = S.antecedent.map FormulaStar.toFormula := rfl
@[simp] theorem SequentStar.toSequent_succedent {V : Type u} (S : SequentStar V) :
    S.toSequent.succedent = S.succedent.map FormulaStar.toFormula := rfl
@[simp] theorem SequentStar.toSequent_mk {V : Type u} (Γ : Multiset (FormulaStar V))
    (Δ : Option (FormulaStar V)) :
    (SequentStar.mk Γ Δ).toSequent =
      ⟨Γ.map FormulaStar.toFormula, Δ.map FormulaStar.toFormula⟩ := rfl

theorem SequentStar.toSequent_injective {V : Type u} :
    Function.Injective (@SequentStar.toSequent V) := by
  intro ⟨Γ₁, Δ₁⟩ ⟨Γ₂, Δ₂⟩ h; simp only [SequentStar.toSequent, Sequent.mk.injEq] at h; ext1
  · exact Multiset.map_injective FormulaStar.toFormula_injective h.1
  · cases Δ₁ <;> cases Δ₂ <;> simp_all
@[simp] theorem SequentStar.toSequent_inj {V : Type u} {S₁ S₂ : SequentStar V} :
    S₁.toSequent = S₂.toSequent ↔ S₁ = S₂ := SequentStar.toSequent_injective.eq_iff

/-- Predicate expressing that every formula in `S : Sequent V` belongs to $\mathcal{L}_*$. -/
@[expose] def Sequent.IsLStar {V : Type u} (S : Sequent V) : Prop :=
  (∀ A ∈ S.antecedent, A.IsLStar) ∧ ∀ B ∈ S.succedent, B.IsLStar

@[simp] theorem Sequent.isLStar_mk {V : Type u} (Γ : Multiset (Formula V))
    (Δ : Option (Formula V)) :
    (Sequent.mk Γ Δ).IsLStar ↔ (∀ A ∈ Γ, A.IsLStar) ∧ ∀ B ∈ Δ, B.IsLStar := Iff.rfl
@[simp] theorem SequentStar.toSequent_isLStar {V : Type u} (S : SequentStar V) :
    S.toSequent.IsLStar := by
  rcases S with ⟨Γ, Δ⟩; refine ⟨by simp, ?_⟩; cases Δ <;> simp

private theorem exists_multiset_toFormula {V : Type u} {Γ : Multiset (Formula V)}
    (hΓ : ∀ A ∈ Γ, A.IsLStar) :
    ∃ Γ₀ : Multiset (FormulaStar V), Γ₀.map FormulaStar.toFormula = Γ := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons A Γ ih =>
    rcases (Formula.isLStar_iff_exists_toFormula A).mp
      (hΓ A (Multiset.mem_cons_self A Γ)) with ⟨A₀, rfl⟩
    rcases ih (fun X hX ↦ hΓ X (Multiset.mem_cons_of_mem hX)) with ⟨Γ₀, rfl⟩
    exact ⟨A₀ ::ₘ Γ₀, by simp⟩

/-- An $\mathcal{L}$-sequent belongs to $\mathcal{L}_*$ iff it lies in the image of
`SequentStar.toSequent`. -/
theorem Sequent.isLStar_iff_exists_toSequent {V : Type u} (S : Sequent V) :
    S.IsLStar ↔ ∃ S₀ : SequentStar V, S₀.toSequent = S := by
  rcases S with ⟨Γ, Δ⟩; refine ⟨?_, fun ⟨S₀, hS₀⟩ ↦ hS₀ ▸ S₀.toSequent_isLStar⟩
  rintro ⟨hΓ, hΔ⟩; rcases exists_multiset_toFormula hΓ with ⟨Γ₀, rfl⟩
  cases Δ with
  | none => exact ⟨⟨Γ₀, none⟩, rfl⟩
  | some B =>
    rcases (Formula.isLStar_iff_exists_toFormula B).mp (hΔ B rfl) with ⟨B₀, rfl⟩
    exact ⟨⟨Γ₀, some B₀⟩, rfl⟩

/-- Conversion of an optional succedent formula into a multiset of cardinality at most $1$. -/
@[expose] def succedentToMultiset {α : Type u} : Option α → Multiset α | none => 0 | some a => {a}
@[simp] theorem succedentToMultiset_none {α : Type u} :
    succedentToMultiset (none : Option α) = 0 := rfl
@[simp] theorem succedentToMultiset_some {α : Type u} (a : α) :
    succedentToMultiset (some a) = {a} := rfl
theorem card_succedentToMultiset_le_one {α : Type u} (o : Option α) :
    (succedentToMultiset o).card ≤ 1 := by cases o <;> simp

/-- Canonical bijection between `Option α` and multisets `Δ : Multiset α` with `Δ.card ≤ 1`. -/
def succedentEquiv {α : Type u} : Option α ≃ {Δ : Multiset α // Δ.card ≤ 1} where
  toFun o := ⟨succedentToMultiset o, card_succedentToMultiset_le_one o⟩
  invFun Δ := Quot.liftOn Δ.1 (fun | [a] => some a | _ => none) (by
    intro l₁ l₂ h; change List.Perm l₁ l₂ at h
    match l₁ with
    | [] => cases h.symm.eq_nil; rfl
    | [a] => cases List.perm_singleton.mp h.symm; rfl
    | _ :: _ :: _ =>
      match l₂ with
      | [] => cases h.eq_nil | [_] => cases List.perm_singleton.mp h | _ :: _ :: _ => rfl)
  left_inv o := by cases o <;> rfl
  right_inv := by
    rintro ⟨Δ, hΔ⟩; refine Subtype.ext ?_
    induction Δ using Multiset.induction_on with
    | empty => rfl
    | cons _ Δ _ =>
      induction Δ using Multiset.induction_on with
      | empty => rfl | cons _ _ _ => simp only [Multiset.card_cons] at hΔ; omega

@[simp] theorem succedentEquiv_apply_coe {α : Type u} (o : Option α) :
    (succedentEquiv o : Multiset α) = succedentToMultiset o := by rfl

/-- Atomic propositions occurring in a sequent succedent `Δ : Option (Formula V)`. -/
@[expose] def succedentVars {V : Type u} : Option (Formula V) → Set V
  | none => ∅ | some A => A.vars
@[simp] theorem succedentVars_none {V : Type u} :
    succedentVars (none : Option (Formula V)) = ∅ := rfl
@[simp] theorem succedentVars_some {V : Type u} (A : Formula V) :
    succedentVars (some A) = A.vars := rfl
@[simp] theorem succedentVars_map_nabla {V : Type u} (Δ : Option (Formula V)) :
    succedentVars (Δ.map Formula.nabla) = succedentVars Δ := by cases Δ <;> simp
@[simp] theorem succedentVars_map_nablaIter {V : Type u} (n : ℕ) (Δ : Option (Formula V)) :
    succedentVars (Δ.map (Formula.nablaIter n)) = succedentVars Δ := by cases Δ <;> simp

/-- Atomic propositions $V(\Gamma \Rightarrow \Delta)$ occurring anywhere in a sequent. -/
@[expose] def Sequent.vars {V : Type u} (S : Sequent V) : Set V :=
  varsMultiset S.antecedent ∪ succedentVars S.succedent
@[simp] theorem Sequent.vars_mk {V : Type u} (Γ : Multiset (Formula V)) (Δ : Option (Formula V)) :
    (Sequent.mk Γ Δ).vars = varsMultiset Γ ∪ succedentVars Δ := rfl

/-- Componentwise $n$-fold $\nabla$ application on an $\mathcal{L}$-sequent. -/
@[expose] def Sequent.nablaIter {V : Type u} (n : ℕ) (S : Sequent V) : Sequent V :=
  ⟨nablaMultiset n S.antecedent, S.succedent.map (Formula.nablaIter n)⟩

/-- Componentwise $n$-fold $\nabla$ application on an $\mathcal{L}_*$-sequent. -/
@[expose] def SequentStar.nablaIter {V : Type u} (n : ℕ) (S : SequentStar V) : SequentStar V :=
  ⟨nablaStarMultiset n S.antecedent, S.succedent.map (FormulaStar.nablaIter n)⟩

@[simp] theorem Sequent.nablaIter_zero {V : Type u} (S : Sequent V) : S.nablaIter 0 = S := by
  rcases S with ⟨_, Δ⟩; cases Δ <;> simp [Sequent.nablaIter]
@[simp] theorem Sequent.nablaIter_mk {V : Type u} (n : ℕ) (Γ : Multiset (Formula V))
    (Δ : Option (Formula V)) :
    (Sequent.mk Γ Δ).nablaIter n = ⟨nablaMultiset n Γ, Δ.map (Formula.nablaIter n)⟩ := rfl
@[simp] theorem Sequent.nablaIter_add {V : Type u} (m n : ℕ) (S : Sequent V) :
    S.nablaIter (m + n) = (S.nablaIter n).nablaIter m := by
  rcases S with ⟨_, Δ⟩; cases Δ <;> simp [Sequent.nablaIter, Formula.nablaIter_add]
@[simp] theorem Sequent.vars_nablaIter {V : Type u} (n : ℕ) (S : Sequent V) :
    (S.nablaIter n).vars = S.vars := by cases S; simp [Sequent.vars, Sequent.nablaIter]
@[simp] theorem SequentStar.nablaIter_zero {V : Type u} (S : SequentStar V) :
    S.nablaIter 0 = S := by rcases S with ⟨_, Δ⟩; cases Δ <;> simp [SequentStar.nablaIter]
@[simp] theorem SequentStar.toSequent_nablaIter {V : Type u} (n : ℕ) (S : SequentStar V) :
    (S.nablaIter n).toSequent = S.toSequent.nablaIter n := by
  rcases S with ⟨_, Δ⟩; cases Δ <;> simp [SequentStar.nablaIter, Sequent.nablaIter]

end Papers.arxiv_2502_09456

end
