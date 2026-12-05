module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Waldinger, "Automating the
   Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis",
   arXiv:2508.11136, https://arxiv.org/abs/2508.11136. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Defs

/-!
# Deductive Program Synthesis Syntax and Substitutions

This module formalizes quantifier-free first-order signatures, primitive symbol specifications,
terms with conditional expressions, formulas, free variables, ground/primitive predicates,
and proper finite-domain substitutions (including permutation renamings and standardizing apart)
from Richard Waldinger, *"Automating the Derivation of Unification Algorithms: A Case Study in
Deductive Program Synthesis"* (`arXiv:2508.11136`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_11136.Signature`, `Papers.arxiv_2508_11136.PrimitiveSpec`:
  first-order signatures with constant symbols and arity-graded function/relation symbols.
* `Papers.arxiv_2508_11136.SynTerm`, `Papers.arxiv_2508_11136.SynFormula`:
  mutually recursive quantifier-free first-order terms (including conditional terms
  `cond P t₁ t₂`) and formulas (`trueF`, `falseF`, relations, equality, and full propositional
  connectives), with `freeVars`, `IsGround`, `IsPrimitive`, and `substVars`.
* `Papers.arxiv_2508_11136.TermSubst`: proper finite-domain substitutions with `dom`, `empty`,
  `single`, parallel addition `add` (`+`), domain restriction `restrict`, sequential composition
  `comp` (`◆`), permutation substitutions (`IsPermutation`, `permInv`), and standardizing apart
  over infinite variable supplies.

## Source correspondence

* Subject Domain Theory, Formulas/Terms, and Substitutions:
  `unify.tex`, lines 1070–1143 (`prop-subst-dist`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe uC uF uR uV uW uU

/-! ### 1. Subject Domain Syntax and Proper Substitutions -/

/-- First-order signature with constant symbols and arity-graded function and relation symbols. -/
structure Signature where
  /-- Constant symbols of the language. -/
  Const : Type uC
  /-- `n`-ary function symbols of the language. -/
  Func : ℕ → Type uF
  /-- `n`-ary relation symbols of the language. -/
  Rel : ℕ → Type uR

/-- Declaration of which symbols in `L` (and whether equality) are computable primitives permitted
in synthesized program terms. -/
structure PrimitiveSpec (L : Signature) where
  /-- Primitive constant symbols. -/
  primConst : Set L.Const
  /-- Primitive `n`-ary function symbols. -/
  primFunc : ∀ n, Set (L.Func n)
  /-- Primitive `n`-ary relation symbols. -/
  primRel : ∀ n, Set (L.Rel n)
  /-- Whether the equality relation `=` is primitive. -/
  primEq : Prop

mutual
  /-- Quantifier-free first-order terms over signature `L` and variable type `V`, closed under
  constants, variables, `n`-ary function application, and formula-guarded conditional terms. -/
  inductive SynTerm (L : Signature.{uC, uF, uR}) (V : Type uV) : Type (max uC uF uR uV)
    /-- Constant symbol term. -/
    | const (c : L.Const) : SynTerm L V
    /-- Variable term. -/
    | var (x : V) : SynTerm L V
    /-- Application of an `n`-ary function symbol to `n` argument terms. -/
    | func {n : ℕ} (f : L.Func n) (args : Fin n → SynTerm L V) : SynTerm L V
    /-- Conditional term `if test then thenBr else elseBr`. -/
    | cond (test : SynFormula L V) (thenBr elseBr : SynTerm L V) : SynTerm L V

  /-- Quantifier-free first-order formulas over signature `L` and variable type `V`, closed under
  truth constants, `n`-ary relations, term equality, and propositional connectives. -/
  inductive SynFormula (L : Signature.{uC, uF, uR}) (V : Type uV) : Type (max uC uF uR uV)
    /-- Propositional truth constant. -/
    | trueF : SynFormula L V
    /-- Propositional falsity constant. -/
    | falseF : SynFormula L V
    /-- Application of an `n`-ary relation symbol to `n` argument terms. -/
    | rel {n : ℕ} (r : L.Rel n) (args : Fin n → SynTerm L V) : SynFormula L V
    /-- Equality atomic formula `lhs = rhs`. -/
    | eqF (lhs rhs : SynTerm L V) : SynFormula L V
    /-- Negation `¬ sub`. -/
    | notF (sub : SynFormula L V) : SynFormula L V
    /-- Conjunction `lhs ∧ rhs`. -/
    | andF (lhs rhs : SynFormula L V) : SynFormula L V
    /-- Disjunction `lhs ∨ rhs`. -/
    | orF (lhs rhs : SynFormula L V) : SynFormula L V
    /-- Implication `lhs ⇒ rhs`. -/
    | impF (lhs rhs : SynFormula L V) : SynFormula L V
    /-- Reverse implication `lhs ⇐ rhs` (meaning `rhs ⇒ lhs`). -/
    | impByF (lhs rhs : SynFormula L V) : SynFormula L V
    /-- Equivalence `lhs ⇔ rhs`. -/
    | iffF (lhs rhs : SynFormula L V) : SynFormula L V
end

section SyntaxAPI

variable {L : Signature.{uC, uF, uR}} {V : Type uV} {W : Type uW} {U : Type uU}

mutual
  /-- Set of variables occurring in a term `t`. -/
  def SynTerm.freeVars : SynTerm L V → Set V
    | .const _ => ∅
    | .var x => {x}
    | .func _ args => ⋃ i, (args i).freeVars
    | .cond P t₁ t₂ => P.freeVars ∪ t₁.freeVars ∪ t₂.freeVars

  /-- Set of variables occurring in a formula `F`. -/
  def SynFormula.freeVars : SynFormula L V → Set V
    | .trueF | .falseF => ∅
    | .rel _ args => ⋃ i, (args i).freeVars
    | .eqF t₁ t₂ => t₁.freeVars ∪ t₂.freeVars
    | .notF P => P.freeVars
    | .andF P Q | .orF P Q | .impF P Q | .impByF P Q | .iffF P Q => P.freeVars ∪ Q.freeVars
end

attribute [simp] SynTerm.freeVars SynFormula.freeVars

/-- Three-argument congruence lemma for mutually recursive term proofs. -/
theorem congrArg3 {α β γ δ : Type*} (f : α → β → γ → δ)
    {a₁ a₂ : α} (ha : a₁ = a₂) {b₁ b₂ : β} (hb : b₁ = b₂) {c₁ c₂ : γ} (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by subst ha hb hc; rfl

mutual
  /-- Every term contains only finitely many variables. -/
  theorem SynTerm.finite_freeVars : ∀ t : SynTerm L V, t.freeVars.Finite
    | .const _ => Set.finite_empty
    | .var x => Set.finite_singleton x
    | .func _ args => by
        rw [SynTerm.freeVars]
        exact Set.finite_iUnion fun i ↦ (args i).finite_freeVars
    | .cond P t₁ t₂ => (P.finite_freeVars.union t₁.finite_freeVars).union t₂.finite_freeVars

  /-- Every formula contains only finitely many variables. -/
  theorem SynFormula.finite_freeVars : ∀ F : SynFormula L V, F.freeVars.Finite
    | .trueF | .falseF => Set.finite_empty
    | .rel _ args => by
        rw [SynFormula.freeVars]
        exact Set.finite_iUnion fun i ↦ (args i).finite_freeVars
    | .eqF t₁ t₂ => t₁.finite_freeVars.union t₂.finite_freeVars
    | .notF P => P.finite_freeVars
    | .andF P Q | .orF P Q | .impF P Q | .impByF P Q | .iffF P Q =>
        P.finite_freeVars.union Q.finite_freeVars
end

/-- A term is ground if no variables occur in it. -/
def SynTerm.IsGround (t : SynTerm L V) : Prop := t.freeVars = ∅

/-- A formula is ground if no variables occur in it. -/
def SynFormula.IsGround (F : SynFormula L V) : Prop := F.freeVars = ∅

/-- Unfolding characterization of ground terms. -/
@[simp, grind =]
theorem SynTerm.isGround_iff (t : SynTerm L V) : t.IsGround ↔ t.freeVars = ∅ := Iff.rfl

/-- Unfolding characterization of ground formulas. -/
@[simp, grind =]
theorem SynFormula.isGround_iff (F : SynFormula L V) : F.IsGround ↔ F.freeVars = ∅ := Iff.rfl

mutual
  /-- A term is primitive with respect to `prim` if every constant, function, and relation symbol
  (including equality) occurring in it is declared primitive. -/
  def SynTerm.IsPrimitive (prim : PrimitiveSpec L) : SynTerm L V → Prop
    | .const c => c ∈ prim.primConst
    | .var _ => True
    | .func f args => f ∈ prim.primFunc _ ∧ ∀ i, (args i).IsPrimitive prim
    | .cond P t₁ t₂ => P.IsPrimitive prim ∧ t₁.IsPrimitive prim ∧ t₂.IsPrimitive prim

  /-- A formula is primitive with respect to `prim` if every constant, function, and relation
  symbol (including equality) occurring in it is declared primitive. -/
  def SynFormula.IsPrimitive (prim : PrimitiveSpec L) : SynFormula L V → Prop
    | .trueF | .falseF => True
    | .rel r args => r ∈ prim.primRel _ ∧ ∀ i, (args i).IsPrimitive prim
    | .eqF t₁ t₂ => prim.primEq ∧ t₁.IsPrimitive prim ∧ t₂.IsPrimitive prim
    | .notF P => P.IsPrimitive prim
    | .andF P Q | .orF P Q | .impF P Q | .impByF P Q | .iffF P Q =>
        P.IsPrimitive prim ∧ Q.IsPrimitive prim
end

attribute [simp] SynTerm.IsPrimitive SynFormula.IsPrimitive

mutual
  /-- Simultaneous variable-to-term substitution across variable types for terms. -/
  def SynTerm.substVars (σ : V → SynTerm L W) : SynTerm L V → SynTerm L W
    | .const c => .const c
    | .var x => σ x
    | .func f args => .func f fun i ↦ (args i).substVars σ
    | .cond P t₁ t₂ => .cond (P.substVars σ) (t₁.substVars σ) (t₂.substVars σ)

  /-- Simultaneous variable-to-term substitution across variable types for formulas. -/
  def SynFormula.substVars (σ : V → SynTerm L W) : SynFormula L V → SynFormula L W
    | .trueF => .trueF
    | .falseF => .falseF
    | .rel r args => .rel r fun i ↦ (args i).substVars σ
    | .eqF t₁ t₂ => .eqF (t₁.substVars σ) (t₂.substVars σ)
    | .notF P => .notF (P.substVars σ)
    | .andF P Q => .andF (P.substVars σ) (Q.substVars σ)
    | .orF P Q => .orF (P.substVars σ) (Q.substVars σ)
    | .impF P Q => .impF (P.substVars σ) (Q.substVars σ)
    | .impByF P Q => .impByF (P.substVars σ) (Q.substVars σ)
    | .iffF P Q => .iffF (P.substVars σ) (Q.substVars σ)
end

mutual
  /-- Identity law for `SynTerm.substVars`. -/
  @[simp]
  theorem SynTerm.substVars_var : ∀ t : SynTerm L V, t.substVars SynTerm.var = t
    | .const _ | .var _ => rfl
    | .func _ args => congrArg _ (funext fun i ↦ (args i).substVars_var)
    | .cond P t₁ t₂ =>
        congrArg3 SynTerm.cond P.substVars_var t₁.substVars_var t₂.substVars_var

  /-- Identity law for `SynFormula.substVars`. -/
  @[simp]
  theorem SynFormula.substVars_var : ∀ F : SynFormula L V, F.substVars SynTerm.var = F
    | .trueF | .falseF => rfl
    | .rel _ args => congrArg _ (funext fun i ↦ (args i).substVars_var)
    | .eqF t₁ t₂ => congrArg₂ SynFormula.eqF t₁.substVars_var t₂.substVars_var
    | .notF P => congrArg SynFormula.notF P.substVars_var
    | .andF P Q => congrArg₂ SynFormula.andF P.substVars_var Q.substVars_var
    | .orF P Q => congrArg₂ SynFormula.orF P.substVars_var Q.substVars_var
    | .impF P Q => congrArg₂ SynFormula.impF P.substVars_var Q.substVars_var
    | .impByF P Q => congrArg₂ SynFormula.impByF P.substVars_var Q.substVars_var
    | .iffF P Q => congrArg₂ SynFormula.iffF P.substVars_var Q.substVars_var
end

mutual
  /-- Sequential composition law for `SynTerm.substVars`. -/
  theorem SynTerm.substVars_substVars (σ₁ : V → SynTerm L W) (σ₂ : W → SynTerm L U) :
      ∀ t : SynTerm L V,
        (t.substVars σ₁).substVars σ₂ = t.substVars (fun x ↦ (σ₁ x).substVars σ₂)
    | .const _ | .var _ => rfl
    | .func _ args => congrArg _ (funext fun i ↦ (args i).substVars_substVars σ₁ σ₂)
    | .cond P t₁ t₂ =>
        congrArg3 SynTerm.cond (P.substVars_substVars σ₁ σ₂)
          (t₁.substVars_substVars σ₁ σ₂) (t₂.substVars_substVars σ₁ σ₂)

  /-- Sequential composition law for `SynFormula.substVars`. -/
  theorem SynFormula.substVars_substVars (σ₁ : V → SynTerm L W) (σ₂ : W → SynTerm L U) :
      ∀ F : SynFormula L V,
        (F.substVars σ₁).substVars σ₂ = F.substVars (fun x ↦ (σ₁ x).substVars σ₂)
    | .trueF | .falseF => rfl
    | .rel _ args => congrArg _ (funext fun i ↦ (args i).substVars_substVars σ₁ σ₂)
    | .eqF t₁ t₂ =>
        congrArg₂ SynFormula.eqF (t₁.substVars_substVars σ₁ σ₂) (t₂.substVars_substVars σ₁ σ₂)
    | .notF P => congrArg SynFormula.notF (P.substVars_substVars σ₁ σ₂)
    | .andF P Q =>
        congrArg₂ SynFormula.andF (P.substVars_substVars σ₁ σ₂) (Q.substVars_substVars σ₁ σ₂)
    | .orF P Q =>
        congrArg₂ SynFormula.orF (P.substVars_substVars σ₁ σ₂) (Q.substVars_substVars σ₁ σ₂)
    | .impF P Q =>
        congrArg₂ SynFormula.impF (P.substVars_substVars σ₁ σ₂) (Q.substVars_substVars σ₁ σ₂)
    | .impByF P Q =>
        congrArg₂ SynFormula.impByF (P.substVars_substVars σ₁ σ₂) (Q.substVars_substVars σ₁ σ₂)
    | .iffF P Q =>
        congrArg₂ SynFormula.iffF (P.substVars_substVars σ₁ σ₂) (Q.substVars_substVars σ₁ σ₂)
end

mutual
  /-- Substitutions agreeing on all free variables of a term yield identical results. -/
  theorem SynTerm.substVars_congr {σ₁ σ₂ : V → SynTerm L W} :
      ∀ {t : SynTerm L V}, (∀ x ∈ t.freeVars, σ₁ x = σ₂ x) → t.substVars σ₁ = t.substVars σ₂
    | .const _, _ => rfl
    | .var x, h => h x (Set.mem_singleton x)
    | .func _ args, h =>
        congrArg _ (funext fun i ↦ (args i).substVars_congr fun x hx ↦
          h x (by rw [SynTerm.freeVars]; exact Set.mem_iUnion.mpr ⟨i, hx⟩))
    | .cond P t₁ t₂, h =>
        congrArg3 SynTerm.cond
          (P.substVars_congr fun x hx ↦ h x (Or.inl (Or.inl hx)))
          (t₁.substVars_congr fun x hx ↦ h x (Or.inl (Or.inr hx)))
          (t₂.substVars_congr fun x hx ↦ h x (Or.inr hx))

  /-- Substitutions agreeing on all free variables of a formula yield identical results. -/
  theorem SynFormula.substVars_congr {σ₁ σ₂ : V → SynTerm L W} :
      ∀ {F : SynFormula L V}, (∀ x ∈ F.freeVars, σ₁ x = σ₂ x) → F.substVars σ₁ = F.substVars σ₂
    | .trueF, _ | .falseF, _ => rfl
    | .rel _ args, h =>
        congrArg _ (funext fun i ↦ (args i).substVars_congr fun x hx ↦
          h x (by rw [SynFormula.freeVars]; exact Set.mem_iUnion.mpr ⟨i, hx⟩))
    | .eqF t₁ t₂, h =>
        congrArg₂ SynFormula.eqF
          (t₁.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (t₂.substVars_congr fun x hx ↦ h x (Or.inr hx))
    | .notF P, h => congrArg SynFormula.notF (P.substVars_congr h)
    | .andF P Q, h =>
        congrArg₂ SynFormula.andF
          (P.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (Q.substVars_congr fun x hx ↦ h x (Or.inr hx))
    | .orF P Q, h =>
        congrArg₂ SynFormula.orF
          (P.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (Q.substVars_congr fun x hx ↦ h x (Or.inr hx))
    | .impF P Q, h =>
        congrArg₂ SynFormula.impF
          (P.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (Q.substVars_congr fun x hx ↦ h x (Or.inr hx))
    | .impByF P Q, h =>
        congrArg₂ SynFormula.impByF
          (P.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (Q.substVars_congr fun x hx ↦ h x (Or.inr hx))
    | .iffF P Q, h =>
        congrArg₂ SynFormula.iffF
          (P.substVars_congr fun x hx ↦ h x (Or.inl hx))
          (Q.substVars_congr fun x hx ↦ h x (Or.inr hx))
end

mutual
  /-- Free variables of a substituted term equal the union of free variables of images of its
  original free variables. -/
  theorem SynTerm.freeVars_substVars (σ : V → SynTerm L W) :
      ∀ t : SynTerm L V, (t.substVars σ).freeVars = ⋃ x ∈ t.freeVars, (σ x).freeVars
    | .const _ => by simp [SynTerm.substVars]
    | .var x => by simp [SynTerm.substVars]
    | .func _ args => by
        ext y
        simp only [SynTerm.substVars, SynTerm.freeVars, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hy⟩
          rw [(args i).freeVars_substVars σ] at hy
          rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
          exact ⟨x, ⟨i, hx⟩, hyx⟩
        · rintro ⟨x, ⟨i, hx⟩, hyx⟩
          refine ⟨i, ?_⟩
          rw [(args i).freeVars_substVars σ]
          exact Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩
    | .cond P t₁ t₂ => by
        ext y
        simp only [SynTerm.substVars, SynTerm.freeVars, P.freeVars_substVars σ,
          t₁.freeVars_substVars σ, t₂.freeVars_substVars σ, Set.mem_union, Set.mem_iUnion,
          exists_prop]
        aesop

  /-- Free variables of a substituted formula equal the union of free variables of images of its
  original free variables. -/
  theorem SynFormula.freeVars_substVars (σ : V → SynTerm L W) :
      ∀ F : SynFormula L V, (F.substVars σ).freeVars = ⋃ x ∈ F.freeVars, (σ x).freeVars
    | .trueF => by simp [SynFormula.substVars]
    | .falseF => by simp [SynFormula.substVars]
    | .rel _ args => by
        ext y
        simp only [SynFormula.substVars, SynFormula.freeVars, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hy⟩
          rw [(args i).freeVars_substVars σ] at hy
          rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
          exact ⟨x, ⟨i, hx⟩, hyx⟩
        · rintro ⟨x, ⟨i, hx⟩, hyx⟩
          refine ⟨i, ?_⟩
          rw [(args i).freeVars_substVars σ]
          exact Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩
    | .eqF t₁ t₂ => by
        ext y
        simp only [SynFormula.substVars, SynFormula.freeVars, t₁.freeVars_substVars σ,
          t₂.freeVars_substVars σ, Set.mem_union, Set.mem_iUnion, exists_prop]
        aesop
    | .notF P => P.freeVars_substVars σ
    | .andF P Q | .orF P Q | .impF P Q | .impByF P Q | .iffF P Q => by
        ext y
        simp only [SynFormula.substVars, SynFormula.freeVars, P.freeVars_substVars σ,
          Q.freeVars_substVars σ, Set.mem_union, Set.mem_iUnion, exists_prop]
        aesop
end

end SyntaxAPI

/-- Proper substitution mapping variables to terms while moving only finitely many variables. -/
@[ext]
structure TermSubst (L : Signature.{uC, uF, uR}) (V : Type uV) where
  /-- Action of the substitution on variables. -/
  toFun : V → SynTerm L V
  /-- Finiteness of the set of variables moved by the substitution. -/
  finite_dom : {x : V | toFun x ≠ .var x}.Finite

namespace TermSubst

variable {L : Signature.{uC, uF, uR}} {V : Type uV}

instance : CoeFun (TermSubst L V) (fun _ ↦ V → SynTerm L V) := ⟨TermSubst.toFun⟩

/-- Simplification of coercion of an explicit `TermSubst` constructor. -/
@[simp]
theorem coe_mk (f : V → SynTerm L V) (hf : {x : V | f x ≠ .var x}.Finite) :
    (⟨f, hf⟩ : TermSubst L V) = f := rfl

/-- Domain (support) of a proper substitution: the finite set of moved variables. -/
def dom (θ : TermSubst L V) : Set V := {x : V | θ x ≠ .var x}

/-- Membership in `θ.dom` holds precisely when `θ x ≠ .var x`. -/
@[simp, grind =]
theorem mem_dom (θ : TermSubst L V) (x : V) : x ∈ θ.dom ↔ θ x ≠ .var x := Iff.rfl

/-- Non-membership in `θ.dom` holds precisely when `θ` fixes `x`. -/
theorem notMem_dom (θ : TermSubst L V) (x : V) : x ∉ θ.dom ↔ θ x = .var x := not_ne_iff

/-- The domain of any proper substitution is finite. -/
theorem dom_finite (θ : TermSubst L V) : θ.dom.Finite := θ.finite_dom

/-- Apply a proper substitution `θ` to a term `t`. -/
def applyTerm (θ : TermSubst L V) (t : SynTerm L V) : SynTerm L V := t.substVars θ

/-- Apply a proper substitution `θ` to a formula `F`. -/
def applyFormula (θ : TermSubst L V) (F : SynFormula L V) : SynFormula L V := F.substVars θ

end TermSubst

/-- Postfix-style application `t.apply θ` of a proper substitution `θ` to a term `t`. -/
def SynTerm.apply {L : Signature.{uC, uF, uR}} {V : Type uV}
    (t : SynTerm L V) (θ : TermSubst L V) : SynTerm L V := t.substVars θ

/-- Postfix-style application `F.apply θ` of a proper substitution `θ` to a formula `F`. -/
def SynFormula.apply {L : Signature.{uC, uF, uR}} {V : Type uV}
    (F : SynFormula L V) (θ : TermSubst L V) : SynFormula L V := F.substVars θ

section SubstDistributivity

variable {L : Signature.{uC, uF, uR}} {V : Type uV}

/-- Equivalence between `TermSubst.applyTerm` and `SynTerm.apply`. -/
@[simp]
theorem TermSubst.applyTerm_eq_apply (θ : TermSubst L V) (t : SynTerm L V) :
    θ.applyTerm t = t.apply θ := rfl

/-- Equivalence between `TermSubst.applyFormula` and `SynFormula.apply`. -/
@[simp]
theorem TermSubst.applyFormula_eq_apply (θ : TermSubst L V) (F : SynFormula L V) :
    θ.applyFormula F = F.apply θ := rfl

/-- Substitution distributes as the identity on constants. -/
@[simp, grind =]
theorem SynTerm.apply_const (c : L.Const) (θ : TermSubst L V) :
    (SynTerm.const c).apply θ = .const c := rfl

/-- Substitution on a variable evaluates the substitution map. -/
@[simp, grind =]
theorem SynTerm.apply_var (x : V) (θ : TermSubst L V) : (SynTerm.var x).apply θ = θ x := rfl

/-- Substitution distributes over `n`-ary function symbols. -/
@[simp, grind =]
theorem SynTerm.apply_func {n : ℕ} (f : L.Func n) (args : Fin n → SynTerm L V)
    (θ : TermSubst L V) :
    (SynTerm.func f args).apply θ = .func f fun i ↦ (args i).apply θ := rfl

/-- Substitution distributes over conditional terms. -/
@[simp, grind =]
theorem SynTerm.apply_cond (P : SynFormula L V) (t₁ t₂ : SynTerm L V) (θ : TermSubst L V) :
    (SynTerm.cond P t₁ t₂).apply θ = .cond (P.apply θ) (t₁.apply θ) (t₂.apply θ) := rfl

/-- Substitution preserves the truth constant `trueF`. -/
@[simp, grind =]
theorem SynFormula.apply_trueF (θ : TermSubst L V) :
    (SynFormula.trueF : SynFormula L V).apply θ = .trueF := rfl

/-- Substitution preserves the falsity constant `falseF`. -/
@[simp, grind =]
theorem SynFormula.apply_falseF (θ : TermSubst L V) :
    (SynFormula.falseF : SynFormula L V).apply θ = .falseF := rfl

/-- Substitution distributes over `n`-ary relation symbols. -/
@[simp, grind =]
theorem SynFormula.apply_rel {n : ℕ} (r : L.Rel n) (args : Fin n → SynTerm L V)
    (θ : TermSubst L V) :
    (SynFormula.rel r args).apply θ = .rel r fun i ↦ (args i).apply θ := rfl

/-- Substitution distributes over term equality. -/
@[simp, grind =]
theorem SynFormula.apply_eqF (t₁ t₂ : SynTerm L V) (θ : TermSubst L V) :
    (SynFormula.eqF t₁ t₂).apply θ = .eqF (t₁.apply θ) (t₂.apply θ) := rfl

/-- Substitution distributes over negation. -/
@[simp, grind =]
theorem SynFormula.apply_notF (P : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.notF P).apply θ = .notF (P.apply θ) := rfl

/-- Substitution distributes over conjunction. -/
@[simp, grind =]
theorem SynFormula.apply_andF (P Q : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.andF P Q).apply θ = .andF (P.apply θ) (Q.apply θ) := rfl

/-- Substitution distributes over disjunction. -/
@[simp, grind =]
theorem SynFormula.apply_orF (P Q : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.orF P Q).apply θ = .orF (P.apply θ) (Q.apply θ) := rfl

/-- Substitution distributes over implication. -/
@[simp, grind =]
theorem SynFormula.apply_impF (P Q : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.impF P Q).apply θ = .impF (P.apply θ) (Q.apply θ) := rfl

/-- Substitution distributes over reverse implication. -/
@[simp, grind =]
theorem SynFormula.apply_impByF (P Q : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.impByF P Q).apply θ = .impByF (P.apply θ) (Q.apply θ) := rfl

/-- Substitution distributes over equivalence. -/
@[simp, grind =]
theorem SynFormula.apply_iffF (P Q : SynFormula L V) (θ : TermSubst L V) :
    (SynFormula.iffF P Q).apply θ = .iffF (P.apply θ) (Q.apply θ) := rfl

/-- Two proper substitutions agreeing on `t.freeVars` produce the same instance of `t`. -/
theorem SynTerm.apply_congr_freeVars {t : SynTerm L V} {θ₁ θ₂ : TermSubst L V}
    (h : ∀ x ∈ t.freeVars, θ₁ x = θ₂ x) : t.apply θ₁ = t.apply θ₂ :=
  t.substVars_congr h

/-- Two proper substitutions agreeing on `F.freeVars` produce the same instance of `F`. -/
theorem SynFormula.apply_congr_freeVars {F : SynFormula L V} {θ₁ θ₂ : TermSubst L V}
    (h : ∀ x ∈ F.freeVars, θ₁ x = θ₂ x) : F.apply θ₁ = F.apply θ₂ :=
  F.substVars_congr h

/-- Free variables of `t.apply θ`. -/
theorem SynTerm.freeVars_apply (t : SynTerm L V) (θ : TermSubst L V) :
    (t.apply θ).freeVars = ⋃ x ∈ t.freeVars, (θ x).freeVars :=
  t.freeVars_substVars θ

/-- Free variables of `F.apply θ`. -/
theorem SynFormula.freeVars_apply (F : SynFormula L V) (θ : TermSubst L V) :
    (F.apply θ).freeVars = ⋃ x ∈ F.freeVars, (θ x).freeVars :=
  F.freeVars_substVars θ

end SubstDistributivity

namespace TermSubst

variable {L : Signature.{uC, uF, uR}} {V : Type uV}

/-- The empty substitution `{}` fixing every variable. -/
def empty : TermSubst L V where
  toFun := SynTerm.var
  finite_dom := by simp

/-- Action of the empty substitution on a variable. -/
@[simp, grind =]
theorem empty_apply (x : V) : (empty : TermSubst L V) x = .var x := rfl

/-- Domain of the empty substitution is empty. -/
@[simp]
theorem dom_empty : (empty : TermSubst L V).dom = ∅ := by ext x; simp [dom]

/-- Applying the empty substitution leaves any term unchanged. -/
@[simp, grind =]
theorem apply_empty_term (t : SynTerm L V) : t.apply empty = t := t.substVars_var

/-- Applying the empty substitution leaves any formula unchanged. -/
@[simp, grind =]
theorem apply_empty_formula (F : SynFormula L V) : F.apply empty = F := F.substVars_var

/-- Single-variable replacement substitution `{x ↦ t}`. -/
noncomputable def single (x : V) (t : SynTerm L V) : TermSubst L V where
  toFun y := @ite _ (y = x) (Classical.propDecidable _) t (.var y)
  finite_dom := by
    refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq] at hy
    split_ifs at hy with h
    · exact Set.mem_singleton_iff.mpr h
    · exact absurd rfl hy

/-- Evaluating `{x ↦ t}` at `x` yields `t`. -/
@[simp, grind =]
theorem single_apply_self (x : V) (t : SynTerm L V) : single x t x = t := by simp [single]

/-- Evaluating `{x ↦ t}` at `y ≠ x` leaves `y` fixed. -/
@[simp]
theorem single_apply_of_ne {x y : V} (t : SynTerm L V) (h : y ≠ x) :
    single x t y = .var y := by simp [single, h]

/-- If `x ∉ t.freeVars`, applying `{x ↦ u}` leaves `t` unchanged. -/
theorem apply_single_of_notMem_term {x : V} {t : SynTerm L V} (u : SynTerm L V)
    (hx : x ∉ t.freeVars) : t.apply (single x u) = t := by
  refine (SynTerm.apply_congr_freeVars (θ₁ := single x u) (θ₂ := empty) fun y hy ↦ ?_).trans
    (apply_empty_term t)
  exact (single_apply_of_ne u fun heq ↦ hx (by rwa [← heq])).trans (empty_apply y).symm

/-- If `x ∉ F.freeVars`, applying `{x ↦ u}` leaves `F` unchanged. -/
theorem apply_single_of_notMem_formula {x : V} {F : SynFormula L V} (u : SynTerm L V)
    (hx : x ∉ F.freeVars) : F.apply (single x u) = F := by
  refine (SynFormula.apply_congr_freeVars (θ₁ := single x u) (θ₂ := empty) fun y hy ↦ ?_).trans
    (apply_empty_formula F)
  exact (single_apply_of_ne u fun heq ↦ hx (by rwa [← heq])).trans (empty_apply y).symm

/-- Parallel addition `θ₁ + θ₂` of two substitutions, prioritizing `θ₁` on `θ₁.dom`. -/
noncomputable def add (θ₁ θ₂ : TermSubst L V) : TermSubst L V where
  toFun x := @ite _ (x ∈ θ₁.dom) (Classical.propDecidable _) (θ₁ x) (θ₂ x)
  finite_dom := by
    refine (θ₁.finite_dom.union θ₂.finite_dom).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    split_ifs at hx with h
    · exact Or.inl h
    · exact Or.inr hx

noncomputable instance : Add (TermSubst L V) := ⟨add⟩

/-- Characterization of `(θ₁ + θ₂) x` on `x ∈ θ₁.dom`. -/
@[simp]
theorem add_apply_of_mem {θ₁ θ₂ : TermSubst L V} {x : V} (hx : x ∈ θ₁.dom) :
    (θ₁ + θ₂) x = θ₁ x := by
  change add θ₁ θ₂ x = θ₁ x
  simp [add, hx]

/-- Characterization of `(θ₁ + θ₂) x` outside `θ₁.dom`. -/
@[simp]
theorem add_apply_of_notMem {θ₁ θ₂ : TermSubst L V} {x : V} (hx : x ∉ θ₁.dom) :
    (θ₁ + θ₂) x = θ₂ x := by
  change add θ₁ θ₂ x = θ₂ x
  simp [add, hx]

/-- Restriction of a substitution `θ` to a variable set `s`, fixing all variables outside `s`. -/
noncomputable def restrict (θ : TermSubst L V) (s : Set V) : TermSubst L V where
  toFun x := @ite _ (x ∈ s) (Classical.propDecidable _) (θ x) (.var x)
  finite_dom := by
    refine θ.finite_dom.subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    split_ifs at hx with h
    · exact hx
    · exact absurd rfl hx

/-- Value of `θ.restrict s` on `x ∈ s`. -/
@[simp]
theorem restrict_apply_of_mem (θ : TermSubst L V) {s : Set V} {x : V} (hx : x ∈ s) :
    θ.restrict s x = θ x := by simp [restrict, hx]

/-- Value of `θ.restrict s` on `x ∉ s`. -/
@[simp]
theorem restrict_apply_of_notMem (θ : TermSubst L V) {s : Set V} {x : V} (hx : x ∉ s) :
    θ.restrict s x = .var x := by simp [restrict, hx]

/-- Domain of `θ.restrict s` is contained in `s`. -/
theorem dom_restrict_subset (θ : TermSubst L V) (s : Set V) : (θ.restrict s).dom ⊆ s :=
  fun x hx ↦ by by_contra hns; exact hx (restrict_apply_of_notMem θ hns)

/-- Sequential composition `θ₁ ◆ θ₂` of proper substitutions (`x ↦ (θ₁ x).apply θ₂`). -/
def comp (θ₁ θ₂ : TermSubst L V) : TermSubst L V where
  toFun x := (θ₁ x).apply θ₂
  finite_dom := by
    refine (θ₁.finite_dom.union θ₂.finite_dom).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    rcases not_or.mp hnot with ⟨h₁, h₂⟩
    rw [not_ne_iff.mp h₁, SynTerm.apply_var, not_ne_iff.mp h₂] at hx
    exact hx rfl

/-- Scoped infix notation `θ₁ ◆ θ₂` for sequential substitution composition. -/
scoped infixl:70 " ◆ " => TermSubst.comp

/-- Variable-level characterization of `(θ₁.comp θ₂) x`. -/
@[simp, grind =]
theorem comp_apply (θ₁ θ₂ : TermSubst L V) (x : V) : (θ₁.comp θ₂) x = (θ₁ x).apply θ₂ := rfl

/-- Sequential application of substitutions on terms equals application of their composition. -/
@[simp, grind =]
theorem apply_comp_term (t : SynTerm L V) (θ₁ θ₂ : TermSubst L V) :
    (t.apply θ₁).apply θ₂ = t.apply (θ₁.comp θ₂) :=
  t.substVars_substVars θ₁ θ₂

/-- Sequential application of substitutions on formulas equals application of their composition. -/
@[simp, grind =]
theorem apply_comp_formula (F : SynFormula L V) (θ₁ θ₂ : TermSubst L V) :
    (F.apply θ₁).apply θ₂ = F.apply (θ₁.comp θ₂) :=
  F.substVars_substVars θ₁ θ₂

/-- Left identity law for substitution composition. -/
@[simp]
theorem empty_comp (θ : TermSubst L V) : empty.comp θ = θ := by ext x; rfl

/-- Right identity law for substitution composition. -/
@[simp]
theorem comp_empty (θ : TermSubst L V) : θ.comp empty = θ := by
  ext x; exact apply_empty_term (θ x)

/-- Associativity of substitution composition. -/
theorem comp_assoc (θ₁ θ₂ θ₃ : TermSubst L V) :
    (θ₁.comp θ₂).comp θ₃ = θ₁.comp (θ₂.comp θ₃) := by
  ext x; exact apply_comp_term (θ₁ x) θ₂ θ₃

/-- A substitution `π` is a permutation substitution if it acts on variables via a bijection of
`V` (automatically fixing all variables outside its finite domain). -/
def IsPermutation (π : TermSubst L V) : Prop :=
  ∃ f : V → V, Function.Bijective f ∧ ∀ x, π x = .var (f x)

/-- Unfolding characterization of `IsPermutation`. -/
@[grind =]
theorem isPermutation_iff (π : TermSubst L V) :
    π.IsPermutation ↔ ∃ f : V → V, Function.Bijective f ∧ ∀ x, π x = .var (f x) := Iff.rfl

/-- The empty substitution is a permutation substitution. -/
theorem isPermutation_empty : (empty : TermSubst L V).IsPermutation :=
  ⟨id, Function.bijective_id, fun _ ↦ rfl⟩

/-- Construct a permutation substitution from an equivalence `e : V ≃ V` with finite support. -/
def ofEquiv (e : V ≃ V) (hfin : {x : V | e x ≠ x}.Finite) : TermSubst L V where
  toFun x := .var (e x)
  finite_dom := hfin.subset fun _ hx hex ↦ hx (congrArg SynTerm.var hex)

/-- Value of `ofEquiv e hfin` at a variable `x`. -/
@[simp]
theorem ofEquiv_apply (e : V ≃ V) (hfin : {x : V | e x ≠ x}.Finite) (x : V) :
    (ofEquiv (L := L) e hfin) x = .var (e x) := rfl

/-- Any `ofEquiv` substitution is a permutation substitution. -/
theorem isPermutation_ofEquiv (e : V ≃ V) (hfin : {x : V | e x ≠ x}.Finite) :
    (ofEquiv (L := L) e hfin).IsPermutation := ⟨e, e.bijective, fun _ ↦ rfl⟩

/-- Equivalence on `V` witnessing a permutation substitution `π`. -/
noncomputable def permEquiv {π : TermSubst L V} (hπ : π.IsPermutation) : V ≃ V :=
  Equiv.ofBijective hπ.choose hπ.choose_spec.1

/-- Inverse substitution `π.permInv` of a permutation substitution `π` (defaulting to `empty`
when `π` is not a permutation). -/
noncomputable def permInv (π : TermSubst L V) : TermSubst L V :=
  @dite (TermSubst L V) π.IsPermutation (Classical.propDecidable _)
    (fun h ↦
      { toFun := fun x ↦ .var ((permEquiv h).symm x)
        finite_dom := by
          refine π.finite_dom.subset fun x hx ↦ ?_
          simp only [Set.mem_ofPred_eq] at hx
          change π x ≠ .var x
          rw [h.choose_spec.2 x]
          intro hfx
          apply hx
          have hfx' : h.choose x = x := by injection hfx
          have hex : permEquiv h x = x := hfx'
          exact congrArg SynTerm.var ((permEquiv h).symm_apply_eq.mpr hex.symm) })
    (fun _ ↦ empty)

/-- Application formula for `π.permInv` when `π.IsPermutation`. -/
@[simp]
theorem permInv_apply {π : TermSubst L V} (hπ : π.IsPermutation) (x : V) :
    π.permInv x = .var ((permEquiv hπ).symm x) := by
  have hdef : π.permInv =
      { toFun := fun y ↦ .var ((permEquiv hπ).symm y)
        finite_dom := by
          refine π.finite_dom.subset fun y hy ↦ ?_
          simp only [Set.mem_ofPred_eq] at hy
          change π y ≠ .var y
          rw [hπ.choose_spec.2 y]
          intro hfy
          apply hy
          have hfy' : hπ.choose y = y := by injection hfy
          have hex : permEquiv hπ y = y := hfy'
          exact congrArg SynTerm.var ((permEquiv hπ).symm_apply_eq.mpr hex.symm) } := by
    unfold permInv
    exact dite_eq_left hπ
  rw [hdef]

/-- If `π` is a permutation substitution, its inverse `π.permInv` is also a permutation. -/
theorem IsPermutation.permInv {π : TermSubst L V} (hπ : π.IsPermutation) :
    π.permInv.IsPermutation :=
  ⟨(permEquiv hπ).symm, (permEquiv hπ).symm.bijective, fun x ↦ permInv_apply hπ x⟩

/-- Right inverse law `π ◆ π.permInv = empty` for permutation substitutions. -/
theorem IsPermutation.comp_permInv {π : TermSubst L V} (hπ : π.IsPermutation) :
    π.comp π.permInv = TermSubst.empty := by
  ext x
  simp only [comp_apply, hπ.choose_spec.2 x, SynTerm.apply_var, empty_apply, permInv_apply hπ]
  exact congrArg SynTerm.var ((permEquiv hπ).symm_apply_apply x)

/-- Left inverse law `π.permInv ◆ π = empty` for permutation substitutions. -/
theorem IsPermutation.permInv_comp {π : TermSubst L V} (hπ : π.IsPermutation) :
    π.permInv.comp π = TermSubst.empty := by
  ext x
  simp only [comp_apply, empty_apply, permInv_apply hπ, SynTerm.apply_var, hπ.choose_spec.2]
  exact congrArg SynTerm.var ((permEquiv hπ).apply_symm_apply x)

/-- Over an infinite variable type `V`, for any finite sets `bad` and `s`, there exists a finitely
supported permutation `e : V ≃ V` mapping `s` outside `bad`. -/
private theorem exists_equiv_disjoint_of_finite [Infinite V] {bad s : Set V}
    (hbad : bad.Finite) (hs : s.Finite) :
    ∃ e : V ≃ V, {x : V | e x ≠ x}.Finite ∧ ∀ x ∈ s, e x ∉ bad := by
  classical
  have h_n : ∀ n : ℕ, ∀ t : Finset V, t.card = n →
      ∃ e : V ≃ V, {x : V | e x ≠ x}.Finite ∧ ∀ x ∈ t, e x ∉ bad := by
    intro n
    induction n with
    | zero =>
        intro t ht
        rw [Finset.card_eq_zero.mp ht]
        exact ⟨Equiv.refl V, by simp, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
    | succ n ih =>
        intro t ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
        have hcard : (t.erase a).card = n := by rw [Finset.card_erase_of_mem ha, ht]; omega
        obtain ⟨e, he_fin, he_disj⟩ := ih (t.erase a) hcard
        by_cases ha_bad : e a ∉ bad
        · refine ⟨e, he_fin, fun x hx ↦ ?_⟩
          by_cases hxa : x = a
          · exact hxa ▸ ha_bad
          · exact he_disj x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
        · push Not at ha_bad
          have hforb_fin : (bad ∪ e '' (t.erase a : Set V)).Finite :=
            hbad.union ((t.erase a).finite_toSet.image e)
          have hex : ∃ z : V, z ∉ bad ∪ e '' (t.erase a : Set V) := by
            by_contra h_all
            push Not at h_all
            have huniv : (Set.univ : Set V) = bad ∪ e '' (t.erase a : Set V) :=
              (Set.eq_univ_of_forall h_all).symm
            have : Finite V := Set.finite_univ_iff.mp (huniv ▸ hforb_fin)
            exact not_finite V
          rcases hex with ⟨z, hz⟩
          have hz_bad : z ∉ bad := fun h ↦ hz (Or.inl h)
          have hz_img : z ∉ e '' (t.erase a : Set V) := fun h ↦ hz (Or.inr h)
          refine ⟨e.trans (Equiv.swap (e a) z), ?_, ?_⟩
          · refine (he_fin.union ((Set.finite_singleton a).insert (e.symm z))).subset fun x hx ↦ ?_
            simp only [Set.mem_ofPred_eq] at hx
            by_cases hxa : x = a
            · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr hxa))
            · by_cases hxz : x = e.symm z
              · exact Or.inr (Or.inl hxz)
              · left
                have hea : e x ≠ e a := fun h ↦ hxa (e.injective h)
                have hez : e x ≠ z := fun h ↦ hxz (e.injective (by simpa using h))
                change Equiv.swap (e a) z (e x) ≠ x at hx
                rwa [Equiv.swap_apply_of_ne_of_ne hea hez] at hx
          · intro x hx
            by_cases hxa : x = a
            · subst hxa
              change Equiv.swap (e x) z (e x) ∉ bad
              rwa [Equiv.swap_apply_left]
            · have hx_er : x ∈ t.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
              have hea : e x ≠ e a := fun h ↦ hxa (e.injective h)
              have hez : e x ≠ z := fun h ↦ hz_img ⟨x, hx_er, h⟩
              change Equiv.swap (e a) z (e x) ∉ bad
              rw [Equiv.swap_apply_of_ne_of_ne hea hez]
              exact he_disj x hx_er
  obtain ⟨e, he_fin, he_disj⟩ := h_n hs.toFinset.card hs.toFinset rfl
  exact ⟨e, he_fin, fun x hx ↦ he_disj x (hs.mem_toFinset.mpr hx)⟩

/-- Over an infinite variable type `V`, any two finite variable sets can be separated by a
permutation substitution. -/
theorem exists_permutation_disjoint_sets [Infinite V] {s₁ s₂ : Set V}
    (hs₁ : s₁.Finite) (hs₂ : s₂.Finite) :
    ∃ π : TermSubst (L := L) V, π.IsPermutation ∧ Disjoint s₁ (⋃ x ∈ s₂, (π x).freeVars) := by
  rcases exists_equiv_disjoint_of_finite hs₁ hs₂ with ⟨e, he_fin, he_disj⟩
  refine ⟨ofEquiv e he_fin, isPermutation_ofEquiv e he_fin, Set.disjoint_left.mpr ?_⟩
  intro y hy₁ hy₂
  rcases Set.mem_iUnion₂.mp hy₂ with ⟨x, hx₂, hyx⟩
  simp only [ofEquiv_apply, SynTerm.freeVars, Set.mem_singleton_iff] at hyx
  exact he_disj x hx₂ (hyx ▸ hy₁)

/-- Standardizing apart two formulas via a permutation substitution when `V` is infinite. -/
theorem exists_standardizeApart_formulas [Infinite V] (F₁ F₂ : SynFormula L V) :
    ∃ π : TermSubst L V, π.IsPermutation ∧ Disjoint F₁.freeVars (F₂.apply π).freeVars := by
  rcases exists_permutation_disjoint_sets (L := L) F₁.finite_freeVars F₂.finite_freeVars with
    ⟨π, hπ, hdisj⟩
  exact ⟨π, hπ, by rwa [SynFormula.freeVars_apply]⟩

end TermSubst

end Papers.arxiv_2508_11136
