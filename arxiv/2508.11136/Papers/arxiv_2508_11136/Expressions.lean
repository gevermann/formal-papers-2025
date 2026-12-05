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
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Symbolic Expressions, Occurrence Relations, Size, and Variables

This module formalizes the subject-domain theory of symbolic expressions (Lisp-style
S-expressions) from Richard Waldinger's paper *"Automating the Derivation of Unification
Algorithms: A Case Study in Deductive Program Synthesis"* (`arXiv:2508.11136`, Section
"A Theory of Expressions, Substitutions, and Unifiers", Subsection "Expressions").

Atoms comprise ordinary constants from a type `C`, the distinguished empty-tuple constant
`SConst.nil`, the black-hole constant `SConst.blackHole` (used later as the value produced by
the improper failure substitution), and variables from a type `V`. Nonatomic expressions are
formed from binary `SExpr.cons` cells. All definitions and theorems are universe-polymorphic
over `{C : Type u}` and `{V : Type v}` without decidable-equality assumptions.

## Main declarations

* `Papers.arxiv_2508_11136.SConst`: constants of the expression language (`nil`, `blackHole`,
  and `of c` for `c : C`).
* `Papers.arxiv_2508_11136.SExpr`: symbolic expressions (`const`, `var`, `cons`), together
  with distinguished constants `SExpr.nil` and `SExpr.blackHole` and syntactic predicates
  `SExpr.IsConst`, `SExpr.IsVar`, and `SExpr.IsAtom`.
* `Papers.arxiv_2508_11136.SExpr.left`, `Papers.arxiv_2508_11136.SExpr.right`: left and
  right decomposers of nonatomic expressions, satisfying the nonatomic reconstruction and atomic
  distinctness properties (`SExpr.cons_left_right_of_not_isAtom`, `SExpr.ne_cons_of_isAtom`,
  `SExpr.eq_iff_left_eq_and_right_eq_of_not_isAtom`).
* `Papers.arxiv_2508_11136.SExpr.OccursProperly`, `Papers.arxiv_2508_11136.SExpr.OccursIn`:
  proper subexpression (`ε`) and reflexive subexpression (`ε̲`) relations, with reflexive-closure,
  atomic, cons, left/right, and transitivity laws.
* `Papers.arxiv_2508_11136.SExpr.size`: non-variable symbol count (`1` on constants, `0` on
  variables, `1 + e₁.size + e₂.size` on conses), strictly monotonic along `OccursProperly`
  (`SExpr.size_lt_of_occursProperly`), yielding irreflexivity, asymmetry, and antisymmetry.
* `Papers.arxiv_2508_11136.SExpr.vars`, `Papers.arxiv_2508_11136.SExpr.varsPair`,
  `Papers.arxiv_2508_11136.SExpr.varsList`, `Papers.arxiv_2508_11136.SExpr.varsSet`: sets of
  variables occurring in an expression, pair, list, or set of expressions, with finiteness
  (`SExpr.finite_vars`, `SExpr.finite_varsSet`), occurrence characterization
  (`SExpr.mem_vars_iff_var_occursIn`), monotonicity (`SExpr.vars_subset_of_occursIn`), and
  non-strictness witness (`SExpr.occursProperly_cons_self_and_vars_eq`).
* `Papers.arxiv_2508_11136.SExpr.tuple`, `Papers.arxiv_2508_11136.SExpr.singletonTuple`,
  `Papers.arxiv_2508_11136.SExpr.pair`, `Papers.arxiv_2508_11136.SExpr.triple`,
  `Papers.arxiv_2508_11136.SExpr.head`, `Papers.arxiv_2508_11136.SExpr.tail`,
  `Papers.arxiv_2508_11136.SExpr.first`, `Papers.arxiv_2508_11136.SExpr.second`: Lisp-style
  tuple encodings, selectors, injectivity, and variable-set identities.

## Source correspondence

* `unify.tex`, lines 327–331 (`par:exp`): `SConst`, `SExpr`, `SExpr.nil`, `SExpr.blackHole`,
  `SExpr.IsConst`, `SExpr.IsVar`, `SExpr.IsAtom`.
* `unify.tex`, lines 332–352 (`prop:nonatom`, `prop:atom`): `SExpr.left`, `SExpr.right`,
  `SExpr.cons_left_right_of_not_isAtom`, `SExpr.ne_cons_of_isAtom`,
  `SExpr.eq_iff_left_eq_and_right_eq_of_not_isAtom`, `SExpr.exists_not_isAtom_and_left_ne`.
* `unify.tex`, lines 353–366 (`prop:occurs-ref`, `prop:occur-atom`, `prop:occur-cons`) and
  lines 1293, 4320–4323: `SExpr.OccursProperly`, `SExpr.OccursIn`, `SExpr.occursIn_iff`,
  `SExpr.not_occursProperly_of_isAtom`, `SExpr.occursProperly_cons_iff`,
  `SExpr.occursProperly_left_of_not_isAtom`, `SExpr.occursProperly_right_of_not_isAtom`.
* `unify.tex`, lines 367–381 (`def:size`): `SExpr.size`, `SExpr.size_lt_of_occursProperly`,
  `SExpr.size_left_lt_of_not_isAtom`, `SExpr.size_right_lt_of_not_isAtom`.
* `unify.tex`, lines 383–405 (`def:vars`, `prop:vars-left-right`, `prop-vars-union`,
  `prop:occ-sub`): `SExpr.vars`, `SExpr.vars_eq_left_union_right_of_not_isAtom`,
  `SExpr.varsPair`, `SExpr.varsList`, `SExpr.vars_subset_of_occursIn`,
  `SExpr.occursProperly_cons_self_and_vars_eq`.
* `unify.tex`, lines 407–433 (`prop:vars-union`, `prop:vars-set`): `SExpr.tuple`,
  `SExpr.singletonTuple`, `SExpr.pair`, `SExpr.triple`, `SExpr.vars_tuple`, `SExpr.head`,
  `SExpr.tail`, `SExpr.first`, `SExpr.second`, `SExpr.varsSet`.

## Formalization Notes

* In `unify.tex`, lines 345–349, the prose states *"Two nonatomic expressions `d` and `e` are
  equal if their corresponding left and right components are equal"*, while the displayed formula
  reads `¬ is-atom(d) ∧ ¬ is-atom(e) ⇒ left(d) = left(e))` (with an unmatched closing
  parenthesis), omitting the equality `d = e` and the right-component clause `right(d) = right(e)`.
  Taken literally, the displayed implication fails on `d = nil • nil` and `e = * • *`
  (`SExpr.exists_not_isAtom_and_left_ne`). The intended characterization of equality on nonatomic
  expressions is formalized in `SExpr.eq_iff_left_eq_and_right_eq_of_not_isAtom`.
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe u v

/-! ### Constants -/

/-- Constants of the symbolic expression language, comprising the empty-tuple constant `nil`,
the distinguished `blackHole` constant (`*`), and ordinary constants `of c` from `C`. -/
inductive SConst (C : Type u) : Type u
  /-- The empty-tuple constant `nil`. -/
  | nil : SConst C
  /-- The distinguished black-hole constant `*`. -/
  | blackHole : SConst C
  /-- An ordinary constant embedded from `C`. -/
  | of (c : C) : SConst C

namespace SConst

section

variable {C : Type u}

/-- The constants `nil` and `blackHole` are distinct. -/
theorem nil_ne_blackHole : (SConst.nil : SConst C) ≠ SConst.blackHole := by
  intro h
  cases h

/-- The constant `nil` is distinct from any ordinary constant `of c`. -/
@[simp]
theorem nil_ne_of (c : C) : (SConst.nil : SConst C) ≠ SConst.of c := by
  intro h
  cases h

/-- The constant `blackHole` is distinct from any ordinary constant `of c`. -/
@[simp]
theorem blackHole_ne_of (c : C) : (SConst.blackHole : SConst C) ≠ SConst.of c := by
  intro h
  cases h

/-- Embedding ordinary constants from `C` into `SConst C` is injective. -/
theorem of_injective : Function.Injective (SConst.of : C → SConst C) := by
  intro c₁ c₂ h
  cases h
  rfl

/-- Two embedded ordinary constants `of c₁` and `of c₂` are equal if and only if `c₁ = c₂`. -/
@[grind =]
theorem of_inj {c₁ c₂ : C} : (SConst.of c₁ : SConst C) = SConst.of c₂ ↔ c₁ = c₂ :=
  of_injective.eq_iff

end

end SConst

/-! ### Symbolic Expressions and Atomicity Predicates -/

/-- Lisp-style symbolic expressions over constant symbols `C` and variables `V`. Atoms are either
constants (`const c` for `c : SConst C`) or variables (`var v` for `v : V`); nonatomic
expressions are binary pairs (`cons leftExpr rightExpr`). -/
inductive SExpr (C : Type u) (V : Type v) : Type (max u v)
  /-- A constant symbolic expression. -/
  | const (c : SConst C) : SExpr C V
  /-- A variable symbolic expression. -/
  | var (v : V) : SExpr C V
  /-- Binary cons cell combining two subexpressions. -/
  | cons (leftExpr rightExpr : SExpr C V) : SExpr C V

namespace SExpr

section

variable {C : Type u} {V : Type v}

/-- The empty-tuple constant expression `nil`. -/
def nil : SExpr C V :=
  .const .nil

/-- Definitional unfolding of `SExpr.nil`. -/
theorem nil_def : (SExpr.nil : SExpr C V) = .const .nil :=
  rfl

/-- The black-hole constant expression `*`. -/
def blackHole : SExpr C V :=
  .const .blackHole

/-- Definitional unfolding of `SExpr.blackHole`. -/
theorem blackHole_def : (SExpr.blackHole : SExpr C V) = .const .blackHole :=
  rfl

/-- The expressions `nil` and `blackHole` are distinct. -/
theorem nil_ne_blackHole : (SExpr.nil : SExpr C V) ≠ SExpr.blackHole := by
  intro h
  cases h

/-- Embedding constants into symbolic expressions is injective. -/
theorem const_injective : Function.Injective (SExpr.const : SConst C → SExpr C V) := by
  intro c₁ c₂ h
  cases h
  rfl

/-- Two constant expressions `const c₁` and `const c₂` are equal if and only if `c₁ = c₂`. -/
@[grind =]
theorem const_inj {c₁ c₂ : SConst C} :
    (SExpr.const c₁ : SExpr C V) = SExpr.const c₂ ↔ c₁ = c₂ :=
  const_injective.eq_iff

/-- Embedding variables into symbolic expressions is injective. -/
theorem var_injective : Function.Injective (SExpr.var : V → SExpr C V) := by
  intro v₁ v₂ h
  cases h
  rfl

/-- Two variable expressions `var v₁` and `var v₂` are equal if and only if `v₁ = v₂`. -/
@[grind =]
theorem var_inj {v₁ v₂ : V} :
    (SExpr.var v₁ : SExpr C V) = SExpr.var v₂ ↔ v₁ = v₂ :=
  var_injective.eq_iff

/-- Predicate characterizing constant expressions (`is-const`). -/
def IsConst : SExpr C V → Prop
  | .const _ => True
  | .var _ => False
  | .cons _ _ => False

/-- Predicate characterizing variable expressions (`is-var`). -/
def IsVar : SExpr C V → Prop
  | .const _ => False
  | .var _ => True
  | .cons _ _ => False

/-- Predicate characterizing atomic expressions (`is-atom`), namely constants and variables. -/
def IsAtom (e : SExpr C V) : Prop :=
  e.IsConst ∨ e.IsVar

/-- Definitional unfolding of `SExpr.IsAtom`. -/
theorem isAtom_def (e : SExpr C V) : e.IsAtom = (e.IsConst ∨ e.IsVar) :=
  rfl

@[simp, grind .]
theorem isConst_const (c : SConst C) : (SExpr.const c : SExpr C V).IsConst :=
  trivial

@[simp, grind .]
theorem not_isConst_var (v : V) : ¬ (SExpr.var v : SExpr C V).IsConst :=
  not_false

@[simp, grind .]
theorem not_isConst_cons (e₁ e₂ : SExpr C V) : ¬ (SExpr.cons e₁ e₂).IsConst :=
  not_false

@[simp, grind .]
theorem isConst_nil : (SExpr.nil : SExpr C V).IsConst :=
  trivial

@[simp, grind .]
theorem isConst_blackHole : (SExpr.blackHole : SExpr C V).IsConst :=
  trivial

/-- An expression satisfies `IsConst` if and only if it is constructed via `SExpr.const`. -/
theorem isConst_iff {e : SExpr C V} : e.IsConst ↔ ∃ c : SConst C, e = .const c := by
  cases e <;> simp

@[simp, grind .]
theorem isVar_var (v : V) : (SExpr.var v : SExpr C V).IsVar :=
  trivial

@[simp, grind .]
theorem not_isVar_const (c : SConst C) : ¬ (SExpr.const c : SExpr C V).IsVar :=
  not_false

@[simp, grind .]
theorem not_isVar_cons (e₁ e₂ : SExpr C V) : ¬ (SExpr.cons e₁ e₂).IsVar :=
  not_false

@[simp, grind .]
theorem not_isVar_nil : ¬ (SExpr.nil : SExpr C V).IsVar :=
  not_false

@[simp, grind .]
theorem not_isVar_blackHole : ¬ (SExpr.blackHole : SExpr C V).IsVar :=
  not_false

/-- An expression satisfies `IsVar` if and only if it is constructed via `SExpr.var`. -/
theorem isVar_iff {e : SExpr C V} : e.IsVar ↔ ∃ v : V, e = .var v := by
  cases e <;> simp

/-- Characterization of `IsAtom` as the disjunction of `IsConst` and `IsVar`. -/
@[grind =]
theorem isAtom_iff {e : SExpr C V} : e.IsAtom ↔ e.IsConst ∨ e.IsVar :=
  Iff.rfl

@[simp, grind .]
theorem isAtom_const (c : SConst C) : (SExpr.const c : SExpr C V).IsAtom :=
  Or.inl trivial

@[simp, grind .]
theorem isAtom_var (v : V) : (SExpr.var v : SExpr C V).IsAtom :=
  Or.inr trivial

@[simp, grind .]
theorem not_isAtom_cons (e₁ e₂ : SExpr C V) : ¬ (SExpr.cons e₁ e₂).IsAtom := by
  rintro (h | h) <;> cases h

@[simp, grind .]
theorem isAtom_nil : (SExpr.nil : SExpr C V).IsAtom :=
  Or.inl trivial

@[simp, grind .]
theorem isAtom_blackHole : (SExpr.blackHole : SExpr C V).IsAtom :=
  Or.inl trivial

/-- No expression is simultaneously a constant and a variable. -/
theorem not_isConst_and_isVar {e : SExpr C V} (hc : e.IsConst) : ¬ e.IsVar := by
  cases e <;> simp_all

/-- An expression is nonatomic if and only if it is a `cons` of two subexpressions. -/
theorem not_isAtom_iff_exists_cons {e : SExpr C V} :
    ¬ e.IsAtom ↔ ∃ e₁ e₂ : SExpr C V, e = .cons e₁ e₂ := by
  cases e <;> simp

/-- Syntactic trichotomy: every expression is a constant, a variable, or nonatomic. -/
theorem isConst_or_isVar_or_not_isAtom (e : SExpr C V) :
    e.IsConst ∨ e.IsVar ∨ ¬ e.IsAtom := by
  cases e <;> simp

/-! ### Left and Right Decomposers -/

/-- Left component (`car`) of a symbolic expression; returns the expression itself on atoms, for
which the axiomatic theory leaves the value unspecified. -/
def left : SExpr C V → SExpr C V
  | .cons l _ => l
  | e => e

/-- Right component (`cdr`) of a symbolic expression; returns the expression itself on atoms, for
which the axiomatic theory leaves the value unspecified. -/
def right : SExpr C V → SExpr C V
  | .cons _ r => r
  | e => e

@[simp, grind =]
theorem left_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).left = e₁ :=
  rfl

@[simp, grind =]
theorem right_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).right = e₂ :=
  rfl

/-- Nonatomic reconstruction property: every nonatomic expression equals the `cons` of its left
and right components. -/
theorem cons_left_right_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e = .cons e.left e.right := by
  rcases not_isAtom_iff_exists_cons.mp h with ⟨e₁, e₂, rfl⟩
  rfl

/-- Atomic distinctness property: no atomic expression equals a `cons` expression. -/
theorem ne_cons_of_isAtom {e : SExpr C V} (h : e.IsAtom) (e₁ e₂ : SExpr C V) :
    e ≠ .cons e₁ e₂ := by
  rintro rfl
  exact not_isAtom_cons e₁ e₂ h

/-- Two nonatomic expressions are equal if and only if both their left and right components are
equal. -/
theorem eq_iff_left_eq_and_right_eq_of_not_isAtom {d e : SExpr C V}
    (hd : ¬ d.IsAtom) (he : ¬ e.IsAtom) :
    d = e ↔ d.left = e.left ∧ d.right = e.right := by
  rcases not_isAtom_iff_exists_cons.mp hd with ⟨d₁, d₂, rfl⟩
  rcases not_isAtom_iff_exists_cons.mp he with ⟨e₁, e₂, rfl⟩
  simp

/-- Counterexample to the truncated display formula in the source text stating that any two
nonatomic expressions have equal `left` components: `nil • nil` and `* • *` are both nonatomic
with distinct left components. -/
theorem exists_not_isAtom_and_left_ne :
    ∃ d e : SExpr C V, ¬ d.IsAtom ∧ ¬ e.IsAtom ∧ d.left ≠ e.left :=
  ⟨.cons .nil .nil, .cons .blackHole .blackHole,
    not_isAtom_cons _ _, not_isAtom_cons _ _, nil_ne_blackHole⟩

/-! ### Occurrence Relations -/

/-- Proper subexpression relation (`d ε e`), defined structurally on the second argument. -/
def OccursProperly (d : SExpr C V) : SExpr C V → Prop
  | .const _ => False
  | .var _ => False
  | .cons e₁ e₂ => (d.OccursProperly e₁ ∨ d = e₁) ∨ (d.OccursProperly e₂ ∨ d = e₂)

/-- Reflexive subexpression relation (`d ε̲ e`), holding when `d` occurs properly in `e` or equals
`e`. -/
def OccursIn (d e : SExpr C V) : Prop :=
  d.OccursProperly e ∨ d = e

/-- Definitional unfolding of `SExpr.OccursIn`. -/
theorem occursIn_def (d e : SExpr C V) : d.OccursIn e = (d.OccursProperly e ∨ d = e) :=
  rfl

/-- Reflexive-closure characterization of `OccursIn` in terms of `OccursProperly` and equality. -/
@[grind =]
theorem occursIn_iff {e₁ e₂ : SExpr C V} :
    e₁.OccursIn e₂ ↔ e₁.OccursProperly e₂ ∨ e₁ = e₂ :=
  Iff.rfl

@[simp, grind .]
theorem not_occursProperly_const (d : SExpr C V) (c : SConst C) :
    ¬ d.OccursProperly (.const c) :=
  not_false

@[simp, grind .]
theorem not_occursProperly_var (d : SExpr C V) (v : V) :
    ¬ d.OccursProperly (.var v) :=
  not_false

/-- Atomic property of proper occurrence: no expression occurs properly in an atom. -/
theorem not_occursProperly_of_isAtom {d e : SExpr C V} (h : e.IsAtom) :
    ¬ d.OccursProperly e := by
  cases e with
  | const c => exact not_false
  | var v => exact not_false
  | cons e₁ e₂ => exact absurd h (not_isAtom_cons e₁ e₂)

@[simp, grind =]
theorem occursIn_const_iff {d : SExpr C V} {c : SConst C} :
    d.OccursIn (.const c) ↔ d = .const c := by
  simp [occursIn_iff]

@[simp, grind =]
theorem occursIn_var_iff {d : SExpr C V} {v : V} :
    d.OccursIn (.var v) ↔ d = .var v := by
  simp [occursIn_iff]

/-- Cons property of proper occurrence: `d` occurs properly in `e₁ • e₂` if and only if `d`
occurs in `e₁` or `d` occurs in `e₂`. -/
@[simp, grind =]
theorem occursProperly_cons_iff {d e₁ e₂ : SExpr C V} :
    d.OccursProperly (.cons e₁ e₂) ↔ d.OccursIn e₁ ∨ d.OccursIn e₂ :=
  Iff.rfl

/-- Characterization of reflexive occurrence in a `cons` expression. -/
theorem occursIn_cons_iff {d e₁ e₂ : SExpr C V} :
    d.OccursIn (.cons e₁ e₂) ↔ (d.OccursIn e₁ ∨ d.OccursIn e₂) ∨ d = .cons e₁ e₂ :=
  Iff.rfl

/-- Every expression occurs in itself. -/
@[simp]
theorem occursIn_refl (e : SExpr C V) : e.OccursIn e :=
  Or.inr rfl

/-- Any proper subexpression is also a subexpression. -/
theorem OccursProperly.occursIn {d e : SExpr C V} (h : d.OccursProperly e) : d.OccursIn e :=
  Or.inl h

/-- The left immediate component of a `cons` occurs properly in it. -/
theorem occursProperly_left_cons (e₁ e₂ : SExpr C V) : e₁.OccursProperly (.cons e₁ e₂) :=
  Or.inl (Or.inr rfl)

/-- The right immediate component of a `cons` occurs properly in it. -/
theorem occursProperly_right_cons (e₁ e₂ : SExpr C V) : e₂.OccursProperly (.cons e₁ e₂) :=
  Or.inr (Or.inr rfl)

/-- The left immediate component of a `cons` occurs in it. -/
@[simp]
theorem occursIn_left_cons (e₁ e₂ : SExpr C V) : e₁.OccursIn (.cons e₁ e₂) :=
  (occursProperly_left_cons e₁ e₂).occursIn

/-- The right immediate component of a `cons` occurs in it. -/
@[simp]
theorem occursIn_right_cons (e₁ e₂ : SExpr C V) : e₂.OccursIn (.cons e₁ e₂) :=
  (occursProperly_right_cons e₁ e₂).occursIn

/-- Left property of proper occurrence: for any nonatomic expression `e`, `e.left` occurs
properly in `e`. -/
theorem occursProperly_left_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.left.OccursProperly e := by
  rcases not_isAtom_iff_exists_cons.mp h with ⟨e₁, e₂, rfl⟩
  exact occursProperly_left_cons e₁ e₂

/-- Right property of proper occurrence: for any nonatomic expression `e`, `e.right` occurs
properly in `e`. -/
theorem occursProperly_right_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.right.OccursProperly e := by
  rcases not_isAtom_iff_exists_cons.mp h with ⟨e₁, e₂, rfl⟩
  exact occursProperly_right_cons e₁ e₂

/-- For any nonatomic expression `e`, `e.left` occurs in `e`. -/
theorem occursIn_left_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.left.OccursIn e :=
  (occursProperly_left_of_not_isAtom h).occursIn

/-- For any nonatomic expression `e`, `e.right` occurs in `e`. -/
theorem occursIn_right_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.right.OccursIn e :=
  (occursProperly_right_of_not_isAtom h).occursIn

/-- Mixed transitivity: `d ε e₁` and `e₁ ε̲ e₂` imply `d ε e₂`. -/
theorem OccursProperly.trans_occursIn {d e₁ e₂ : SExpr C V}
    (h₁ : d.OccursProperly e₁) (h₂ : e₁.OccursIn e₂) : d.OccursProperly e₂ := by
  induction e₂ with
  | const c =>
    rcases occursIn_const_iff.mp h₂ with rfl
    exact h₁
  | var v =>
    rcases occursIn_var_iff.mp h₂ with rfl
    exact h₁
  | cons a b iha ihb =>
    rcases occursIn_cons_iff.mp h₂ with (ha | hb) | rfl
    · exact occursProperly_cons_iff.mpr (Or.inl (iha ha).occursIn)
    · exact occursProperly_cons_iff.mpr (Or.inr (ihb hb).occursIn)
    · exact h₁

/-- Mixed transitivity: `d ε̲ e₁` and `e₁ ε e₂` imply `d ε e₂`. -/
theorem OccursIn.trans_occursProperly {d e₁ e₂ : SExpr C V}
    (h₁ : d.OccursIn e₁) (h₂ : e₁.OccursProperly e₂) : d.OccursProperly e₂ := by
  rcases h₁ with hp | rfl
  · exact hp.trans_occursIn h₂.occursIn
  · exact h₂

/-- Transitivity of proper occurrence (`ε`). -/
theorem OccursProperly.trans {d e₁ e₂ : SExpr C V}
    (h₁ : d.OccursProperly e₁) (h₂ : e₁.OccursProperly e₂) : d.OccursProperly e₂ :=
  h₁.trans_occursIn h₂.occursIn

/-- Transitivity of reflexive occurrence (`ε̲`). -/
theorem OccursIn.trans {d e₁ e₂ : SExpr C V}
    (h₁ : d.OccursIn e₁) (h₂ : e₁.OccursIn e₂) : d.OccursIn e₂ := by
  rcases h₂ with hp | rfl
  · exact (h₁.trans_occursProperly hp).occursIn
  · exact h₁

/-! ### Size of Expressions -/

/-- Number of nonvariable symbols (constants and `cons` nodes) in a symbolic expression. -/
def size : SExpr C V → ℕ
  | .const _ => 1
  | .var _ => 0
  | .cons e₁ e₂ => 1 + e₁.size + e₂.size

@[simp, grind =]
theorem size_const (c : SConst C) : (SExpr.const c : SExpr C V).size = 1 :=
  rfl

@[simp, grind =]
theorem size_var (v : V) : (SExpr.var v : SExpr C V).size = 0 :=
  rfl

@[simp, grind =]
theorem size_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).size = 1 + e₁.size + e₂.size :=
  rfl

@[simp, grind =]
theorem size_nil : (SExpr.nil : SExpr C V).size = 1 :=
  rfl

@[simp, grind =]
theorem size_blackHole : (SExpr.blackHole : SExpr C V).size = 1 :=
  rfl

/-- An expression has size `0` if and only if it is a variable. -/
theorem size_eq_zero_iff_isVar {e : SExpr C V} : e.size = 0 ↔ e.IsVar := by
  cases e <;> simp

/-- Every constant expression has size `1`. -/
theorem size_eq_one_of_isConst {e : SExpr C V} (h : e.IsConst) : e.size = 1 := by
  rcases isConst_iff.mp h with ⟨c, rfl⟩
  rfl

/-- Every non-variable expression has size at least `1`. -/
theorem one_le_size_of_not_isVar {e : SExpr C V} (h : ¬ e.IsVar) : 1 ≤ e.size := by
  cases e with
  | const _ => exact Nat.le_refl 1
  | var _ => exact absurd trivial h
  | cons e₁ e₂ =>
    simp only [size_cons]
    omega

/-- Every nonatomic expression has size at least `1`. -/
theorem one_le_size_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) : 1 ≤ e.size :=
  one_le_size_of_not_isVar fun hv => h (Or.inr hv)

/-- Proper subexpressions have strictly smaller size (`e₁ ε e₂ ⇒ size(e₁) < size(e₂)`). -/
theorem size_lt_of_occursProperly {e₁ e₂ : SExpr C V} (h : e₁.OccursProperly e₂) :
    e₁.size < e₂.size := by
  induction e₂ with
  | const _ => cases h
  | var _ => cases h
  | cons a b iha ihb =>
    simp only [occursProperly_cons_iff, occursIn_iff] at h
    simp only [size_cons]
    rcases h with (ha | rfl) | (hb | rfl)
    · have ha' := iha ha
      omega
    · omega
    · have hb' := ihb hb
      omega
    · omega

/-- Subexpressions have size at most that of the ambient expression. -/
theorem size_le_of_occursIn {e₁ e₂ : SExpr C V} (h : e₁.OccursIn e₂) :
    e₁.size ≤ e₂.size := by
  rcases h with hp | rfl
  · exact Nat.le_of_lt (size_lt_of_occursProperly hp)
  · exact Nat.le_refl _

/-- Proper occurrence is irreflexive. -/
theorem occursProperly_irrefl (e : SExpr C V) : ¬ e.OccursProperly e :=
  fun h => Nat.lt_irrefl e.size (size_lt_of_occursProperly h)

/-- Proper occurrence is asymmetric. -/
theorem occursProperly_asymm {e₁ e₂ : SExpr C V}
    (h₁ : e₁.OccursProperly e₂) (h₂ : e₂.OccursProperly e₁) : False :=
  occursProperly_irrefl e₁ (h₁.trans h₂)

/-- Reflexive occurrence is antisymmetric. -/
theorem occursIn_antisymm {e₁ e₂ : SExpr C V}
    (h₁ : e₁.OccursIn e₂) (h₂ : e₂.OccursIn e₁) : e₁ = e₂ := by
  rcases h₁ with hp₁ | rfl
  · rcases h₂ with hp₂ | rfl
    · exact False.elim (occursProperly_asymm hp₁ hp₂)
    · rfl
  · rfl

/-- The left component of a nonatomic expression has strictly smaller size. -/
theorem size_left_lt_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.left.size < e.size :=
  size_lt_of_occursProperly (occursProperly_left_of_not_isAtom h)

/-- The right component of a nonatomic expression has strictly smaller size. -/
theorem size_right_lt_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.right.size < e.size :=
  size_lt_of_occursProperly (occursProperly_right_of_not_isAtom h)

/-! ### Variable Sets of Expressions, Pairs, and Lists -/

/-- Set of variables occurring in a symbolic expression (`vars(e)`). -/
def vars : SExpr C V → Set V
  | .const _ => ∅
  | .var v => {v}
  | .cons e₁ e₂ => e₁.vars ∪ e₂.vars

@[simp, grind =]
theorem vars_const (c : SConst C) : (SExpr.const c : SExpr C V).vars = ∅ :=
  rfl

@[simp, grind =]
theorem vars_var (v : V) : (SExpr.var v : SExpr C V).vars = {v} :=
  rfl

@[simp, grind =]
theorem vars_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).vars = e₁.vars ∪ e₂.vars :=
  rfl

@[simp, grind =]
theorem vars_nil : (SExpr.nil : SExpr C V).vars = ∅ :=
  rfl

@[simp, grind =]
theorem vars_blackHole : (SExpr.blackHole : SExpr C V).vars = ∅ :=
  rfl

/-- Constant expressions contain no variables. -/
@[grind =]
theorem vars_eq_empty_of_isConst {e : SExpr C V} (h : e.IsConst) : e.vars = ∅ := by
  rcases isConst_iff.mp h with ⟨c, rfl⟩
  rfl

/-- A variable expression has a singleton variable set. -/
theorem vars_of_isVar {e : SExpr C V} (h : e.IsVar) : ∃ v : V, e.vars = {v} := by
  rcases isVar_iff.mp h with ⟨v, rfl⟩
  exact ⟨v, rfl⟩

/-- Every symbolic expression contains only finitely many variables. -/
theorem finite_vars (e : SExpr C V) : e.vars.Finite := by
  induction e with
  | const _ => exact Set.finite_empty
  | var v => exact Set.finite_singleton v
  | cons e₁ e₂ ih₁ ih₂ => exact ih₁.union ih₂

/-- A variable `v` belongs to `e.vars` if and only if `SExpr.var v` occurs in `e`. -/
theorem mem_vars_iff_var_occursIn {v : V} {e : SExpr C V} :
    v ∈ e.vars ↔ (SExpr.var v : SExpr C V).OccursIn e := by
  induction e with
  | const c => simp
  | var w => simp
  | cons e₁ e₂ ih₁ ih₂ =>
    simp [occursIn_cons_iff, ih₁, ih₂]

/-- Left-right property of `vars`: for any nonatomic expression `e`,
`vars(e) = vars(left(e)) ∪ vars(right(e))`. -/
theorem vars_eq_left_union_right_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) :
    e.vars = e.left.vars ∪ e.right.vars := by
  rcases not_isAtom_iff_exists_cons.mp h with ⟨e₁, e₂, rfl⟩
  rfl

/-- Union of the variable sets of two expressions (`vars(e₁, e₂)`). -/
def varsPair (e₁ e₂ : SExpr C V) : Set V :=
  e₁.vars ∪ e₂.vars

/-- Definitional unfolding of `SExpr.varsPair`. -/
@[simp]
theorem varsPair_def (e₁ e₂ : SExpr C V) : varsPair e₁ e₂ = e₁.vars ∪ e₂.vars :=
  rfl

/-- Membership in `SExpr.varsPair e₁ e₂` holds iff the variable belongs to `e₁.vars` or
`e₂.vars`. -/
@[grind =]
theorem mem_varsPair_iff {v : V} {e₁ e₂ : SExpr C V} :
    v ∈ varsPair e₁ e₂ ↔ v ∈ e₁.vars ∨ v ∈ e₂.vars :=
  Iff.rfl

/-- Symmetry of `varsPair`. -/
theorem varsPair_comm (e₁ e₂ : SExpr C V) : varsPair e₁ e₂ = varsPair e₂ e₁ :=
  Set.union_comm e₁.vars e₂.vars

/-- Variable set of a finite list of expressions (`vars(e₁, ..., eₙ)`). -/
def varsList : List (SExpr C V) → Set V
  | [] => ∅
  | e :: es => e.vars ∪ varsList es

@[simp, grind =]
theorem varsList_nil : varsList ([] : List (SExpr C V)) = ∅ :=
  rfl

@[simp, grind =]
theorem varsList_cons (e : SExpr C V) (es : List (SExpr C V)) :
    varsList (e :: es) = e.vars ∪ varsList es :=
  rfl

@[simp]
theorem varsList_append (es₁ es₂ : List (SExpr C V)) :
    varsList (es₁ ++ es₂) = varsList es₁ ∪ varsList es₂ := by
  induction es₁ with
  | nil => simp
  | cons e es₁ ih => simp [ih, Set.union_assoc]

/-- The variable set of any list of expressions is finite. -/
theorem finite_varsList (es : List (SExpr C V)) : (varsList es).Finite := by
  induction es with
  | nil => exact Set.finite_empty
  | cons e es ih => exact (finite_vars e).union ih

/-- Occurs-subset property of `vars`: if `e₁` occurs in `e₂`, then `vars(e₁) ⊆ vars(e₂)`. -/
theorem vars_subset_of_occursIn {e₁ e₂ : SExpr C V} (h : e₁.OccursIn e₂) :
    e₁.vars ⊆ e₂.vars := by
  intro v hv
  exact mem_vars_iff_var_occursIn.mpr ((mem_vars_iff_var_occursIn.mp hv).trans h)

/-- If `e₁` occurs properly in `e₂`, then `vars(e₁) ⊆ vars(e₂)`. -/
theorem vars_subset_of_occursProperly {e₁ e₂ : SExpr C V} (h : e₁.OccursProperly e₂) :
    e₁.vars ⊆ e₂.vars :=
  vars_subset_of_occursIn h.occursIn

/-- Non-strictness witness for `vars_subset_of_occursProperly`: for any variable `x`, `x` occurs
properly in `x • x`, yet `vars(x • x) = vars(x)`. -/
theorem occursProperly_cons_self_and_vars_eq (x : V) :
    (SExpr.var x : SExpr C V).OccursProperly (.cons (.var x) (.var x)) ∧
      (SExpr.cons (.var x) (.var x) : SExpr C V).vars = (SExpr.var x : SExpr C V).vars := by
  exact ⟨occursProperly_left_cons _ _, by simp⟩

/-! ### Pairs, Triples, Tuples, and Expression Sets -/

/-- Lisp-style tuple encoding `⟨e₁, ..., eₙ⟩ = e₁ • (e₂ • ... (eₙ • nil)...)`. -/
def tuple : List (SExpr C V) → SExpr C V
  | [] => .nil
  | e :: es => .cons e (tuple es)

@[simp, grind =]
theorem tuple_nil : tuple ([] : List (SExpr C V)) = .nil :=
  rfl

@[simp, grind =]
theorem tuple_cons (e : SExpr C V) (es : List (SExpr C V)) :
    tuple (e :: es) = .cons e (tuple es) :=
  rfl

/-- Singleton tuple `⟨e⟩ = e • nil`. -/
def singletonTuple (e : SExpr C V) : SExpr C V :=
  tuple [e]

/-- Definitional unfolding of `SExpr.singletonTuple`. -/
theorem singletonTuple_def (e : SExpr C V) : singletonTuple e = tuple [e] :=
  rfl

@[simp, grind =]
theorem singletonTuple_eq_cons (e : SExpr C V) : singletonTuple e = .cons e .nil :=
  rfl

/-- Ordered pair encoding `⟨e₁, e₂⟩ = e₁ • (e₂ • nil)`. -/
def pair (e₁ e₂ : SExpr C V) : SExpr C V :=
  tuple [e₁, e₂]

/-- Definitional unfolding of `SExpr.pair`. -/
theorem pair_def (e₁ e₂ : SExpr C V) : pair e₁ e₂ = tuple [e₁, e₂] :=
  rfl

@[simp, grind =]
theorem pair_eq_cons (e₁ e₂ : SExpr C V) : pair e₁ e₂ = .cons e₁ (.cons e₂ .nil) :=
  rfl

/-- Ordered triple encoding `⟨e₁, e₂, e₃⟩ = e₁ • (e₂ • (e₃ • nil))`. -/
def triple (e₁ e₂ e₃ : SExpr C V) : SExpr C V :=
  tuple [e₁, e₂, e₃]

/-- Definitional unfolding of `SExpr.triple`. -/
theorem triple_def (e₁ e₂ e₃ : SExpr C V) : triple e₁ e₂ e₃ = tuple [e₁, e₂, e₃] :=
  rfl

@[simp, grind =]
theorem triple_eq_cons (e₁ e₂ e₃ : SExpr C V) :
    triple e₁ e₂ e₃ = .cons e₁ (.cons e₂ (.cons e₃ .nil)) :=
  rfl

/-- Vars-union property of tuples: `vars(⟨e₁, ..., eₙ⟩) = vars(e₁) ∪ ... ∪ vars(eₙ)`. -/
@[simp, grind =]
theorem vars_tuple (es : List (SExpr C V)) : (tuple es).vars = varsList es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ih]

/-- Variable set of a singleton tuple. -/
@[grind =]
theorem vars_singletonTuple (e : SExpr C V) : (singletonTuple e).vars = e.vars := by
  simp

/-- Variable set of an ordered pair. -/
@[grind =]
theorem vars_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).vars = e₁.vars ∪ e₂.vars := by
  simp

/-- Variable set of an ordered triple. -/
@[grind =]
theorem vars_triple (e₁ e₂ e₃ : SExpr C V) :
    (triple e₁ e₂ e₃).vars = e₁.vars ∪ (e₂.vars ∪ e₃.vars) := by
  simp

/-- Size of an ordered pair `⟨e₁, e₂⟩`. -/
@[grind =]
theorem size_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).size = 3 + e₁.size + e₂.size := by
  simp only [pair_eq_cons, size_cons, size_nil]
  omega

/-- Tuple encoding is injective on lists of symbolic expressions. -/
theorem tuple_injective : Function.Injective (tuple : List (SExpr C V) → SExpr C V) := by
  intro es₁
  induction es₁ with
  | nil =>
    intro es₂ h
    cases es₂ with
    | nil => rfl
    | cons e₂ es₂ => cases h
  | cons e₁ es₁ ih =>
    intro es₂ h
    cases es₂ with
    | nil => cases h
    | cons e₂ es₂ =>
      injection h with he hes
      subst he
      rw [ih hes]

/-- Pair encoding is injective in both arguments. -/
theorem pair_injective {d₁ d₂ e₁ e₂ : SExpr C V} (h : pair d₁ d₂ = pair e₁ e₂) :
    d₁ = e₁ ∧ d₂ = e₂ := by
  have ht := tuple_injective h
  injection ht with h₁ ht'
  injection ht' with h₂ _
  exact ⟨h₁, h₂⟩

/-- Triple encoding is injective in all three arguments. -/
theorem triple_injective {d₁ d₂ d₃ e₁ e₂ e₃ : SExpr C V}
    (h : triple d₁ d₂ d₃ = triple e₁ e₂ e₃) : d₁ = e₁ ∧ d₂ = e₂ ∧ d₃ = e₃ := by
  have ht := tuple_injective h
  injection ht with h₁ ht₁
  injection ht₁ with h₂ ht₂
  injection ht₂ with h₃ _
  exact ⟨h₁, h₂, h₃⟩

/-- Tuple `head` selector, synonymous with `SExpr.left`. -/
def head (e : SExpr C V) : SExpr C V :=
  e.left

/-- Definitional unfolding of `SExpr.head`. -/
theorem head_def (e : SExpr C V) : e.head = e.left :=
  rfl

/-- Tuple `tail` selector, synonymous with `SExpr.right`. -/
def tail (e : SExpr C V) : SExpr C V :=
  e.right

/-- Definitional unfolding of `SExpr.tail`. -/
theorem tail_def (e : SExpr C V) : e.tail = e.right :=
  rfl

/-- First-element tuple selector (`first`), synonymous with `SExpr.head`. -/
def first (e : SExpr C V) : SExpr C V :=
  e.head

/-- Definitional unfolding of `SExpr.first`. -/
theorem first_def (e : SExpr C V) : e.first = e.head :=
  rfl

/-- Second-element tuple selector (`second`), extracting the head of the tail. -/
def second (e : SExpr C V) : SExpr C V :=
  e.tail.head

/-- Definitional unfolding of `SExpr.second`. -/
theorem second_def (e : SExpr C V) : e.second = e.tail.head :=
  rfl

@[simp, grind =]
theorem head_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).head = e₁ :=
  rfl

@[simp, grind =]
theorem tail_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).tail = e₂ :=
  rfl

/-- First element of a `cons` expression. -/
@[simp, grind =]
theorem first_cons (e₁ e₂ : SExpr C V) : (SExpr.cons e₁ e₂).first = e₁ :=
  rfl

/-- Second element of a nested `cons` expression. -/
@[simp, grind =]
theorem second_cons (e₁ e₂ e₃ : SExpr C V) : (SExpr.cons e₁ (.cons e₂ e₃)).second = e₂ :=
  rfl

@[simp, grind =]
theorem head_tuple_cons (e₁ : SExpr C V) (es : List (SExpr C V)) :
    (tuple (e₁ :: es)).head = e₁ :=
  rfl

@[simp, grind =]
theorem tail_tuple_cons (e₁ : SExpr C V) (es : List (SExpr C V)) :
    (tuple (e₁ :: es)).tail = tuple es :=
  rfl

/-- First element of a non-empty encoded tuple. -/
@[grind =]
theorem first_tuple_cons (e₁ : SExpr C V) (es : List (SExpr C V)) :
    (tuple (e₁ :: es)).first = e₁ :=
  rfl

/-- Second element of a tuple of length at least two. -/
@[grind =]
theorem second_tuple_cons (e₁ e₂ : SExpr C V) (es : List (SExpr C V)) :
    (tuple (e₁ :: e₂ :: es)).second = e₂ :=
  rfl

@[simp, grind =]
theorem head_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).head = e₁ :=
  rfl

@[simp, grind =]
theorem tail_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).tail = singletonTuple e₂ :=
  rfl

/-- First element of an ordered pair `⟨e₁, e₂⟩`. -/
@[grind =]
theorem first_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).first = e₁ :=
  rfl

/-- Second element of an ordered pair `⟨e₁, e₂⟩`. -/
@[grind =]
theorem second_pair (e₁ e₂ : SExpr C V) : (pair e₁ e₂).second = e₂ :=
  rfl

@[simp, grind =]
theorem head_triple (e₁ e₂ e₃ : SExpr C V) : (triple e₁ e₂ e₃).head = e₁ :=
  rfl

@[simp, grind =]
theorem tail_triple (e₁ e₂ e₃ : SExpr C V) : (triple e₁ e₂ e₃).tail = pair e₂ e₃ :=
  rfl

/-- First element of an ordered triple `⟨e₁, e₂, e₃⟩`. -/
@[grind =]
theorem first_triple (e₁ e₂ e₃ : SExpr C V) : (triple e₁ e₂ e₃).first = e₁ :=
  rfl

/-- Second element of an ordered triple `⟨e₁, e₂, e₃⟩`. -/
@[grind =]
theorem second_triple (e₁ e₂ e₃ : SExpr C V) : (triple e₁ e₂ e₃).second = e₂ :=
  rfl

/-- Set of variables occurring in any member of a set of expressions (`vars(S)`). -/
def varsSet (S : Set (SExpr C V)) : Set V :=
  ⋃ e ∈ S, e.vars

/-- Definitional unfolding of `SExpr.varsSet`. -/
theorem varsSet_def (S : Set (SExpr C V)) : varsSet S = ⋃ e ∈ S, e.vars :=
  rfl

@[simp]
theorem mem_varsSet_iff {v : V} {S : Set (SExpr C V)} :
    v ∈ varsSet S ↔ ∃ e ∈ S, v ∈ e.vars := by
  simp [varsSet_def]

@[simp]
theorem varsSet_empty : varsSet (∅ : Set (SExpr C V)) = ∅ := by
  simp [varsSet_def]

@[simp]
theorem varsSet_singleton (e : SExpr C V) : varsSet ({e} : Set (SExpr C V)) = e.vars := by
  simp [varsSet_def]

@[simp]
theorem varsSet_insert (e : SExpr C V) (S : Set (SExpr C V)) :
    varsSet (insert e S) = e.vars ∪ varsSet S := by
  simp [varsSet_def]

@[simp]
theorem varsSet_union (S₁ S₂ : Set (SExpr C V)) :
    varsSet (S₁ ∪ S₂) = varsSet S₁ ∪ varsSet S₂ := by
  ext v
  simp [or_and_right, exists_or]

/-- A finite set of symbolic expressions contains only finitely many variables in total. -/
theorem finite_varsSet {S : Set (SExpr C V)} (hS : S.Finite) : (varsSet S).Finite :=
  hS.biUnion fun e _ => finite_vars e

end

end SExpr

end Papers.arxiv_2508_11136
