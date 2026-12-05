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

/-!
# Belnap–Dunn Four-Valued Semantics and Routley Star Semantics for FDE, NFL, and ETL

This module formalizes the syntax, Belnap–Dunn four-valued matrix semantics, Routley star
semantics, and semantic equivalence results for First-Degree Entailment ($\mathbf{FDE}$),
Non-Falsity Logic ($\mathbf{NFL}$), and Exact Truth Logic ($\mathbf{ETL}$):

- **Syntax (`FDEFormula`)**: propositional formulas generated from atomic variables `α : Type u`
  by negation, conjunction, and disjunction.
- **Belnap–Dunn four-valued semantics (`BelnapVal`, `FDEFormula.evalBD`)**: the four truth values
  `t`, `b`, `n`, `f`, truth functions `BelnapVal.neg`, `BelnapVal.or`, `BelnapVal.and`, designated
  value predicates (`BelnapVal.IsFDE`, `BelnapVal.IsNFL`, `BelnapVal.IsETL`), and single-formula
  semantic consequence relations `EntailsFDE`, `EntailsNFL`, and `EntailsETL`.
- **Routley star semantics (`RoutleyModel`, `RoutleyModel.forces`)**: Routley interpretations
  $\langle W, g, \ast, v \rangle$ with an involutive world-shift operator $\ast$ across arbitrary
  world universes `W : Type v`, together with universal (`EntailsRoutleyForall`), pointed
  (`EntailsRoutleyPoint`), and existential (`EntailsRoutleyExists`) consequence relations.
- **Equivalence and separation**: universe-polymorphic equivalences establishing
  `EntailsRoutleyForall ↔ EntailsETL`, `EntailsRoutleyPoint ↔ EntailsFDE`, and
  `EntailsRoutleyExists ↔ EntailsNFL` (`routley_iff_belnapDunn`), proved directly via the
  world-pair valuation `RoutleyModel.worldVal` and the lifted two-world Routley model
  `twoWorldRoutleyModel` on `ULift.{v} Bool`, together with consequence inclusions from `FDE` and
  pairwise separation witnesses.

## Main declarations

- `Papers.arxiv_2501_00501.FDE.FDEFormula`: inductive syntax of $\mathcal{L}_{\mathbf{FDE}}$
  formulas.
- `Papers.arxiv_2501_00501.FDE.BelnapVal`, `Papers.arxiv_2501_00501.FDE.BelnapVal.neg`,
  `Papers.arxiv_2501_00501.FDE.BelnapVal.or`, `Papers.arxiv_2501_00501.FDE.BelnapVal.and`,
  `Papers.arxiv_2501_00501.FDE.FDEFormula.evalBD`: Belnap–Dunn four-valued truth tables and
  homomorphic valuation.
- `Papers.arxiv_2501_00501.FDE.BelnapVal.IsFDE`, `Papers.arxiv_2501_00501.FDE.BelnapVal.IsNFL`,
  `Papers.arxiv_2501_00501.FDE.BelnapVal.IsETL`,
  `Papers.arxiv_2501_00501.FDE.BelnapVal.IsNonFalsified`: designated and non-falsified value
  predicates.
- `Papers.arxiv_2501_00501.FDE.EntailsFDE`, `Papers.arxiv_2501_00501.FDE.EntailsNFL`,
  `Papers.arxiv_2501_00501.FDE.EntailsETL`: four-valued semantic consequence relations.
- `Papers.arxiv_2501_00501.FDE.RoutleyModel`, `Papers.arxiv_2501_00501.FDE.RoutleyModel.forces`:
  Routley star models and forcing.
- `Papers.arxiv_2501_00501.FDE.EntailsRoutleyForall`,
  `Papers.arxiv_2501_00501.FDE.EntailsRoutleyPoint`,
  `Papers.arxiv_2501_00501.FDE.EntailsRoutleyExists`: universal, pointed, and existential Routley
  consequence relations.
- `Papers.arxiv_2501_00501.FDE.RoutleyModel.worldVal`,
  `Papers.arxiv_2501_00501.FDE.twoWorldRoutleyModel`,
  `Papers.arxiv_2501_00501.FDE.RoutleyModel.evalBD_worldVal_iff`: world-pair valuation and
  two-world Routley model correspondence.
- `Papers.arxiv_2501_00501.FDE.entailsRoutleyForall_iff_entailsETL`,
  `Papers.arxiv_2501_00501.FDE.entailsRoutleyPoint_iff_entailsFDE`,
  `Papers.arxiv_2501_00501.FDE.entailsRoutleyExists_iff_entailsNFL`,
  `Papers.arxiv_2501_00501.FDE.routley_iff_belnapDunn`: main semantic equivalence theorem.
- `Papers.arxiv_2501_00501.FDE.entailsETL_of_entailsFDE`,
  `Papers.arxiv_2501_00501.FDE.entailsNFL_of_entailsFDE`,
  `Papers.arxiv_2501_00501.FDE.entailsFDE_ne_entailsETL`,
  `Papers.arxiv_2501_00501.FDE.entailsFDE_ne_entailsNFL`,
  `Papers.arxiv_2501_00501.FDE.entailsETL_ne_entailsNFL`: consequence inclusions and pairwise
  separation witnesses.

## Source correspondence

- `final_paper21_.tex` (`arXiv:2501.00501v1`, Section 5.5,
  lines 714–788):
  - Language $\mathcal{L}_{\mathbf{FDE}}$ (line 719): `FDEFormula`.
  - Definition 22 (`\label{def:four-valuedFDE}`, lines 721–751): `BelnapVal`,
    `BelnapVal.neg`, `BelnapVal.or`, `BelnapVal.and`, `FDEFormula.evalBD`, `BelnapVal.IsFDE`,
    `BelnapVal.IsNFL`, `BelnapVal.IsETL`, `EntailsFDE`, `EntailsNFL`, `EntailsETL`.
  - Definition 23 (Routley interpretations, lines 755–765): `RoutleyModel`, `RoutleyModel.forces`.
  - Definition 24 (three Routley consequence relations, lines 768–777): `EntailsRoutleyForall`,
    `EntailsRoutleyPoint`, `EntailsRoutleyExists`.
  - Theorem 3 (characterization theorem, lines 781–788): `entailsRoutleyForall_iff_entailsETL`,
    `entailsRoutleyPoint_iff_entailsFDE`, `entailsRoutleyExists_iff_entailsNFL`,
    `routley_iff_belnapDunn`. Note: whereas the source proof outline invokes external Hilbert
    calculi for the right-to-left directions of items (i) and (iii), the formalization proves all
    three equivalences directly and unconditionally via `RoutleyModel.worldVal` and
    `twoWorldRoutleyModel`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00501.FDE

/-! ### Language $\mathcal{L}_{\mathbf{FDE}}$ -/

/-- Formulas of the propositional language $\mathcal{L}_{\mathbf{FDE}}$ over atomic variable
type `α`, generated by variables, negation, conjunction, and disjunction. -/
inductive FDEFormula.{u} (α : Type u) : Type u
  /-- Atomic propositional variable. -/
  | var : α → FDEFormula α
  /-- Propositional negation $\sim A$. -/
  | neg : FDEFormula α → FDEFormula α
  /-- Propositional conjunction $A \land B$. -/
  | and : FDEFormula α → FDEFormula α → FDEFormula α
  /-- Propositional disjunction $A \lor B$. -/
  | or : FDEFormula α → FDEFormula α → FDEFormula α
  deriving DecidableEq, Repr

/-! ### Belnap–Dunn four-valued semantics -/

/-- The four Belnap–Dunn truth values: `t` (true only), `b` (both true and false), `n` (neither
true nor false), and `f` (false only). -/
inductive BelnapVal : Type
  /-- True and not false ($\mathbf{t}$). -/
  | t
  /-- Both true and false ($\mathbf{b}$). -/
  | b
  /-- Neither true nor false ($\mathbf{n}$). -/
  | n
  /-- False and not true ($\mathbf{f}$). -/
  | f
  deriving DecidableEq, Repr

namespace BelnapVal

/-- Belnap–Dunn negation truth function on `BelnapVal`. -/
def neg : BelnapVal → BelnapVal
  | .t => .f
  | .b => .b
  | .n => .n
  | .f => .t

/-- Definitional expansion of `BelnapVal.neg`. -/
theorem neg_def (x : BelnapVal) :
    x.neg = match x with | .t => .f | .b => .b | .n => .n | .f => .t := by
  cases x <;> rfl

/-- Negation of `BelnapVal.t` is `BelnapVal.f`. -/
@[simp, grind =] theorem neg_t : BelnapVal.t.neg = .f := rfl

/-- Negation of `BelnapVal.b` is `BelnapVal.b`. -/
@[simp, grind =] theorem neg_b : BelnapVal.b.neg = .b := rfl

/-- Negation of `BelnapVal.n` is `BelnapVal.n`. -/
@[simp, grind =] theorem neg_n : BelnapVal.n.neg = .n := rfl

/-- Negation of `BelnapVal.f` is `BelnapVal.t`. -/
@[simp, grind =] theorem neg_f : BelnapVal.f.neg = .t := rfl

/-- Belnap–Dunn negation is involutive. -/
@[simp, grind =] theorem neg_neg (x : BelnapVal) : x.neg.neg = x := by cases x <;> rfl

/-- Belnap–Dunn disjunction truth function on `BelnapVal`. -/
def or : BelnapVal → BelnapVal → BelnapVal
  | .t, _ => .t
  | .b, .t => .t
  | .b, .b => .b
  | .b, .n => .t
  | .b, .f => .b
  | .n, .t => .t
  | .n, .b => .t
  | .n, .n => .n
  | .n, .f => .n
  | .f, x => x

/-- Definitional expansion of `BelnapVal.or`. -/
theorem or_def (x y : BelnapVal) :
    x.or y = match x, y with
      | .t, _ => .t | .b, .t => .t | .b, .b => .b | .b, .n => .t | .b, .f => .b
      | .n, .t => .t | .n, .b => .t | .n, .n => .n | .n, .f => .n | .f, y => y := by
  cases x <;> cases y <;> rfl

/-- `BelnapVal.t` is a left absorbing element for `BelnapVal.or`. -/
@[simp, grind =] theorem or_t_left (x : BelnapVal) : BelnapVal.t.or x = .t := rfl

/-- `BelnapVal.t` is a right absorbing element for `BelnapVal.or`. -/
@[simp, grind =] theorem or_t_right (x : BelnapVal) : x.or .t = .t := by cases x <;> rfl

/-- `BelnapVal.f` is a left identity for `BelnapVal.or`. -/
@[simp, grind =] theorem or_f_left (x : BelnapVal) : BelnapVal.f.or x = x := rfl

/-- `BelnapVal.f` is a right identity for `BelnapVal.or`. -/
@[simp, grind =] theorem or_f_right (x : BelnapVal) : x.or .f = x := by cases x <;> rfl

/-- `BelnapVal.or` is idempotent. -/
@[simp, grind =] theorem or_self (x : BelnapVal) : x.or x = x := by cases x <;> rfl

/-- `BelnapVal.or` is commutative. -/
theorem or_comm (x y : BelnapVal) : x.or y = y.or x := by cases x <;> cases y <;> rfl

/-- `BelnapVal.or` is associative. -/
theorem or_assoc (x y z : BelnapVal) : (x.or y).or z = x.or (y.or z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Belnap–Dunn conjunction truth function on `BelnapVal`. -/
def and : BelnapVal → BelnapVal → BelnapVal
  | .t, x => x
  | .b, .t => .b
  | .b, .b => .b
  | .b, .n => .f
  | .b, .f => .f
  | .n, .t => .n
  | .n, .b => .f
  | .n, .n => .n
  | .n, .f => .f
  | .f, _ => .f

/-- Definitional expansion of `BelnapVal.and`. -/
theorem and_def (x y : BelnapVal) :
    x.and y = match x, y with
      | .t, y => y | .b, .t => .b | .b, .b => .b | .b, .n => .f | .b, .f => .f
      | .n, .t => .n | .n, .b => .f | .n, .n => .n | .n, .f => .f | .f, _ => .f := by
  cases x <;> cases y <;> rfl

/-- `BelnapVal.t` is a left identity for `BelnapVal.and`. -/
@[simp, grind =] theorem and_t_left (x : BelnapVal) : BelnapVal.t.and x = x := rfl

/-- `BelnapVal.t` is a right identity for `BelnapVal.and`. -/
@[simp, grind =] theorem and_t_right (x : BelnapVal) : x.and .t = x := by cases x <;> rfl

/-- `BelnapVal.f` is a left absorbing element for `BelnapVal.and`. -/
@[simp, grind =] theorem and_f_left (x : BelnapVal) : BelnapVal.f.and x = .f := rfl

/-- `BelnapVal.f` is a right absorbing element for `BelnapVal.and`. -/
@[simp, grind =] theorem and_f_right (x : BelnapVal) : x.and .f = .f := by cases x <;> rfl

/-- `BelnapVal.and` is idempotent. -/
@[simp, grind =] theorem and_self (x : BelnapVal) : x.and x = x := by cases x <;> rfl

/-- `BelnapVal.and` is commutative. -/
theorem and_comm (x y : BelnapVal) : x.and y = y.and x := by cases x <;> cases y <;> rfl

/-- `BelnapVal.and` is associative. -/
theorem and_assoc (x y z : BelnapVal) : (x.and y).and z = x.and (y.and z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-- De Morgan law relating `BelnapVal.neg` and `BelnapVal.and`. -/
@[simp, grind =] theorem neg_and (x y : BelnapVal) : (x.and y).neg = x.neg.or y.neg := by
  cases x <;> cases y <;> rfl

/-- De Morgan law relating `BelnapVal.neg` and `BelnapVal.or`. -/
@[simp, grind =] theorem neg_or (x y : BelnapVal) : (x.or y).neg = x.neg.and y.neg := by
  cases x <;> cases y <;> rfl

/-- Designated value predicate for $\mathbf{FDE}$: `t` or `b`. -/
def IsFDE (x : BelnapVal) : Prop := x = .t ∨ x = .b

/-- Definitional expansion of `BelnapVal.IsFDE`. -/
theorem isFDE_def (x : BelnapVal) : x.IsFDE = (x = .t ∨ x = .b) := rfl

/-- Characterization of `BelnapVal.IsFDE`. -/
@[simp, grind =] theorem isFDE_iff (x : BelnapVal) : x.IsFDE ↔ x = .t ∨ x = .b := Iff.rfl

/-- Designated value predicate for $\mathbf{NFL}$: `t`, `b`, or `n` (equivalently, non-`f`). -/
def IsNFL (x : BelnapVal) : Prop := x = .t ∨ x = .b ∨ x = .n

/-- Definitional expansion of `BelnapVal.IsNFL`. -/
theorem isNFL_def (x : BelnapVal) : x.IsNFL = (x = .t ∨ x = .b ∨ x = .n) := rfl

/-- Explicit disjunction characterization of `BelnapVal.IsNFL`. -/
theorem isNFL_iff (x : BelnapVal) : x.IsNFL ↔ x = .t ∨ x = .b ∨ x = .n := Iff.rfl

/-- `BelnapVal.IsNFL` holds if and only if the value is not `BelnapVal.f`. -/
@[simp, grind =] theorem isNFL_iff_ne_f (x : BelnapVal) : x.IsNFL ↔ x ≠ .f := by
  cases x <;> simp [isNFL_iff]

/-- Designated value predicate for $\mathbf{ETL}$: exact truth `t`. -/
def IsETL (x : BelnapVal) : Prop := x = .t

/-- Definitional expansion of `BelnapVal.IsETL`. -/
theorem isETL_def (x : BelnapVal) : x.IsETL = (x = .t) := rfl

/-- Characterization of `BelnapVal.IsETL`. -/
@[simp, grind =] theorem isETL_iff (x : BelnapVal) : x.IsETL ↔ x = .t := Iff.rfl

/-- Non-falsified predicate on `BelnapVal`: `t` or `n` (truth at the Routley star world). -/
def IsNonFalsified (x : BelnapVal) : Prop := x = .t ∨ x = .n

/-- Definitional expansion of `BelnapVal.IsNonFalsified`. -/
theorem isNonFalsified_def (x : BelnapVal) : x.IsNonFalsified = (x = .t ∨ x = .n) := rfl

/-- Characterization of `BelnapVal.IsNonFalsified`. -/
@[simp, grind =] theorem isNonFalsified_iff (x : BelnapVal) :
    x.IsNonFalsified ↔ x = .t ∨ x = .n := Iff.rfl

/-- Exact truth `IsETL` is the conjunction of `IsFDE` and `IsNonFalsified`. -/
theorem isETL_iff_isFDE_and_isNonFalsified (x : BelnapVal) :
    x.IsETL ↔ x.IsFDE ∧ x.IsNonFalsified := by cases x <;> simp

/-- Non-falsity `IsNFL` is the disjunction of `IsFDE` and `IsNonFalsified`. -/
theorem isNFL_iff_isFDE_or_isNonFalsified (x : BelnapVal) :
    x.IsNFL ↔ x.IsFDE ∨ x.IsNonFalsified := by cases x <;> simp

/-- `x.neg` satisfies `IsFDE` iff `x` fails `IsNonFalsified`. -/
theorem isFDE_neg_iff (x : BelnapVal) : x.neg.IsFDE ↔ ¬ x.IsNonFalsified := by cases x <;> simp

/-- `x.neg` satisfies `IsNonFalsified` iff `x` fails `IsFDE`. -/
theorem isNonFalsified_neg_iff (x : BelnapVal) : x.neg.IsNonFalsified ↔ ¬ x.IsFDE := by
  cases x <;> simp

/-- `x.and y` satisfies `IsFDE` iff both `x` and `y` satisfy `IsFDE`. -/
theorem isFDE_and_iff (x y : BelnapVal) : (x.and y).IsFDE ↔ x.IsFDE ∧ y.IsFDE := by
  cases x <;> cases y <;> simp [and]

/-- `x.and y` satisfies `IsNonFalsified` iff both `x` and `y` satisfy `IsNonFalsified`. -/
theorem isNonFalsified_and_iff (x y : BelnapVal) :
    (x.and y).IsNonFalsified ↔ x.IsNonFalsified ∧ y.IsNonFalsified := by
  cases x <;> cases y <;> simp [and]

/-- `x.or y` satisfies `IsFDE` iff `x` or `y` satisfies `IsFDE`. -/
theorem isFDE_or_iff (x y : BelnapVal) : (x.or y).IsFDE ↔ x.IsFDE ∨ y.IsFDE := by
  cases x <;> cases y <;> simp [or]

/-- `x.or y` satisfies `IsNonFalsified` iff `x` or `y` satisfies `IsNonFalsified`. -/
theorem isNonFalsified_or_iff (x y : BelnapVal) :
    (x.or y).IsNonFalsified ↔ x.IsNonFalsified ∨ y.IsNonFalsified := by
  cases x <;> cases y <;> simp [or]

/-- Constructs a `BelnapVal` from `(isTrue, isNonFalsified)` Boolean components. -/
def ofPair : Bool → Bool → BelnapVal
  | true, true => .t
  | true, false => .b
  | false, true => .n
  | false, false => .f

/-- Definitional expansion of `BelnapVal.ofPair`. -/
theorem ofPair_def (a b : Bool) :
    ofPair a b = match a, b with
      | true, true => .t | true, false => .b | false, true => .n | false, false => .f := by
  cases a <;> cases b <;> rfl

/-- Boolean indicator of `BelnapVal.IsFDE` (`true` on `t` and `b`). -/
def toTrueBool : BelnapVal → Bool
  | .t => true
  | .b => true
  | .n => false
  | .f => false

/-- Definitional expansion of `BelnapVal.toTrueBool`. -/
theorem toTrueBool_def (x : BelnapVal) :
    x.toTrueBool = match x with | .t => true | .b => true | .n => false | .f => false := by
  cases x <;> rfl

/-- Boolean indicator of `BelnapVal.IsNonFalsified` (`true` on `t` and `n`). -/
def toNonFalsifiedBool : BelnapVal → Bool
  | .t => true
  | .b => false
  | .n => true
  | .f => false

/-- Definitional expansion of `BelnapVal.toNonFalsifiedBool`. -/
theorem toNonFalsifiedBool_def (x : BelnapVal) :
    x.toNonFalsifiedBool =
      match x with | .t => true | .b => false | .n => true | .f => false := by
  cases x <;> rfl

/-- Reconstructing a `BelnapVal` from its two Boolean components yields the original value. -/
@[simp, grind =] theorem ofPair_toTrueBool_toNonFalsifiedBool (x : BelnapVal) :
    ofPair x.toTrueBool x.toNonFalsifiedBool = x := by cases x <;> rfl

/-- First projection of `BelnapVal.ofPair`. -/
@[simp, grind =] theorem toTrueBool_ofPair (a b : Bool) : (ofPair a b).toTrueBool = a := by
  cases a <;> cases b <;> rfl

/-- Second projection of `BelnapVal.ofPair`. -/
@[simp, grind =] theorem toNonFalsifiedBool_ofPair (a b : Bool) :
    (ofPair a b).toNonFalsifiedBool = b := by cases a <;> cases b <;> rfl

/-- Negation on `BelnapVal.ofPair` swaps and negates the two Boolean components. -/
@[simp, grind =] theorem ofPair_neg (a b : Bool) : (ofPair a b).neg = ofPair (!b) (!a) := by
  cases a <;> cases b <;> rfl

/-- Conjunction on `BelnapVal.ofPair` acts componentwise by Boolean conjunction. -/
@[simp, grind =] theorem ofPair_and (a₁ b₁ a₂ b₂ : Bool) :
    (ofPair a₁ b₁).and (ofPair a₂ b₂) = ofPair (a₁ && a₂) (b₁ && b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

/-- Disjunction on `BelnapVal.ofPair` acts componentwise by Boolean disjunction. -/
@[simp, grind =] theorem ofPair_or (a₁ b₁ a₂ b₂ : Bool) :
    (ofPair a₁ b₁).or (ofPair a₂ b₂) = ofPair (a₁ || a₂) (b₁ || b₂) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> rfl

/-- `BelnapVal.ofPair a b` satisfies `IsFDE` iff `a = true`. -/
theorem isFDE_ofPair (a b : Bool) : (ofPair a b).IsFDE ↔ a = true := by
  cases a <;> cases b <;> simp [ofPair]

/-- `BelnapVal.ofPair a b` satisfies `IsNonFalsified` iff `b = true`. -/
theorem isNonFalsified_ofPair (a b : Bool) : (ofPair a b).IsNonFalsified ↔ b = true := by
  cases a <;> cases b <;> simp [ofPair]

/-- `x.toTrueBool = true` iff `x.IsFDE`. -/
theorem toTrueBool_eq_true_iff (x : BelnapVal) : x.toTrueBool = true ↔ x.IsFDE := by
  cases x <;> simp [toTrueBool]

/-- `x.toNonFalsifiedBool = true` iff `x.IsNonFalsified`. -/
theorem toNonFalsifiedBool_eq_true_iff (x : BelnapVal) :
    x.toNonFalsifiedBool = true ↔ x.IsNonFalsified := by cases x <;> simp [toNonFalsifiedBool]

end BelnapVal

namespace FDEFormula

/-- Homomorphic extension of a Belnap–Dunn atomic valuation `v : α → BelnapVal` to
`FDEFormula α`. -/
def evalBD.{u} {α : Type u} (v : α → BelnapVal) : FDEFormula α → BelnapVal
  | .var p => v p
  | .neg A => (A.evalBD v).neg
  | .and A B => (A.evalBD v).and (B.evalBD v)
  | .or A B => (A.evalBD v).or (B.evalBD v)

/-- Structural match expansion of `FDEFormula.evalBD`. -/
theorem evalBD_def.{u} {α : Type u} (v : α → BelnapVal) (A : FDEFormula α) :
    A.evalBD v = match A with
      | .var p => v p
      | .neg B => (B.evalBD v).neg
      | .and B C => (B.evalBD v).and (C.evalBD v)
      | .or B C => (B.evalBD v).or (C.evalBD v) := by
  cases A <;> rfl

/-- Evaluation of an atomic variable formula under `FDEFormula.evalBD`. -/
@[simp, grind =] theorem evalBD_var.{u} {α : Type u} (v : α → BelnapVal) (p : α) :
    (FDEFormula.var p).evalBD v = v p := rfl

/-- Evaluation of a negated formula under `FDEFormula.evalBD`. -/
@[simp, grind =] theorem evalBD_neg.{u} {α : Type u} (v : α → BelnapVal) (A : FDEFormula α) :
    A.neg.evalBD v = (A.evalBD v).neg := rfl

/-- Evaluation of a conjunction under `FDEFormula.evalBD`. -/
@[simp, grind =] theorem evalBD_and.{u} {α : Type u} (v : α → BelnapVal) (A B : FDEFormula α) :
    (A.and B).evalBD v = (A.evalBD v).and (B.evalBD v) := rfl

/-- Evaluation of a disjunction under `FDEFormula.evalBD`. -/
@[simp, grind =] theorem evalBD_or.{u} {α : Type u} (v : α → BelnapVal) (A B : FDEFormula α) :
    (A.or B).evalBD v = (A.evalBD v).or (B.evalBD v) := rfl

end FDEFormula

/-- Semantic consequence relation for $\mathbf{FDE}$: preservation of `{t, b}` across all
four-valued Belnap–Dunn valuations. -/
def EntailsFDE.{u} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ v : α → BelnapVal, (A.evalBD v).IsFDE → (B.evalBD v).IsFDE

/-- Definitional expansion of `EntailsFDE`. -/
theorem entailsFDE_def.{u} {α : Type u} (A B : FDEFormula α) :
    EntailsFDE A B = (∀ v : α → BelnapVal, (A.evalBD v).IsFDE → (B.evalBD v).IsFDE) := rfl

/-- Characterization of `EntailsFDE`. -/
@[simp, grind =] theorem entailsFDE_iff.{u} {α : Type u} {A B : FDEFormula α} :
    EntailsFDE A B ↔ ∀ v : α → BelnapVal, (A.evalBD v).IsFDE → (B.evalBD v).IsFDE := Iff.rfl

/-- Semantic consequence relation for $\mathbf{NFL}$: preservation of `{t, b, n}` across all
four-valued Belnap–Dunn valuations. -/
def EntailsNFL.{u} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ v : α → BelnapVal, (A.evalBD v).IsNFL → (B.evalBD v).IsNFL

/-- Definitional expansion of `EntailsNFL`. -/
theorem entailsNFL_def.{u} {α : Type u} (A B : FDEFormula α) :
    EntailsNFL A B = (∀ v : α → BelnapVal, (A.evalBD v).IsNFL → (B.evalBD v).IsNFL) := rfl

/-- Characterization of `EntailsNFL`. -/
@[simp, grind =] theorem entailsNFL_iff.{u} {α : Type u} {A B : FDEFormula α} :
    EntailsNFL A B ↔ ∀ v : α → BelnapVal, (A.evalBD v).IsNFL → (B.evalBD v).IsNFL := Iff.rfl

/-- Semantic consequence relation for $\mathbf{ETL}$: preservation of `{t}` across all
four-valued Belnap–Dunn valuations. -/
def EntailsETL.{u} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ v : α → BelnapVal, (A.evalBD v).IsETL → (B.evalBD v).IsETL

/-- Definitional expansion of `EntailsETL`. -/
theorem entailsETL_def.{u} {α : Type u} (A B : FDEFormula α) :
    EntailsETL A B = (∀ v : α → BelnapVal, (A.evalBD v).IsETL → (B.evalBD v).IsETL) := rfl

/-- Characterization of `EntailsETL`. -/
@[simp, grind =] theorem entailsETL_iff.{u} {α : Type u} {A B : FDEFormula α} :
    EntailsETL A B ↔ ∀ v : α → BelnapVal, (A.evalBD v).IsETL → (B.evalBD v).IsETL := Iff.rfl

/-! ### Routley star semantics -/

/-- A Routley interpretation $\langle W, g, \ast, v \rangle$ for $\mathcal{L}_{\mathbf{FDE}}$
with world set `W : Type v`, base world `g : W`, involutive star operator `star : W → W`, and
Boolean atomic valuation `val : W → α → Bool`. -/
structure RoutleyModel.{u, v} (α : Type u) : Type (max u (v + 1)) where
  /-- Set of worlds $W$. -/
  W : Type v
  /-- Designated base world $g \in W$. -/
  g : W
  /-- Routley star involution $\ast : W \to W$. -/
  star : W → W
  /-- Involutivity law $w^{\ast\ast} = w$ for all $w \in W$. -/
  star_star : ∀ w : W, star (star w) = w
  /-- Boolean atomic valuation $v : W \times \mathsf{Prop} \to \{0, 1\}$. -/
  val : W → α → Bool

namespace RoutleyModel

/-- Double application of `M.star` returns the original world. -/
@[simp, grind =] theorem star_involutive.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) : M.star (M.star w) = w :=
  M.star_star w

/-- Routley forcing relation $I(w, A) = 1$ extending `M.val` to `FDEFormula α`. -/
def forces.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) : M.W → FDEFormula α → Prop
  | w, .var p => M.val w p = true
  | w, .neg A => ¬ M.forces (M.star w) A
  | w, .and A B => M.forces w A ∧ M.forces w B
  | w, .or A B => M.forces w A ∨ M.forces w B

/-- Structural match expansion of `RoutleyModel.forces`. -/
theorem forces_def.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W)
    (A : FDEFormula α) :
    M.forces w A = match A with
      | .var p => M.val w p = true
      | .neg B => ¬ M.forces (M.star w) B
      | .and B C => M.forces w B ∧ M.forces w C
      | .or B C => M.forces w B ∨ M.forces w C := by
  cases A <;> rfl

/-- Forcing clause for propositional variables. -/
@[simp, grind =] theorem forces_var.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (p : α) : M.forces w (.var p) ↔ M.val w p = true := Iff.rfl

/-- Forcing clause for negation: `w` forces `~A` iff `w*` does not force `A`. -/
@[simp, grind =] theorem forces_neg.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (A : FDEFormula α) : M.forces w A.neg ↔ ¬ M.forces (M.star w) A := Iff.rfl

/-- Forcing clause for conjunction. -/
@[simp, grind =] theorem forces_and.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (A B : FDEFormula α) :
    M.forces w (A.and B) ↔ M.forces w A ∧ M.forces w B := Iff.rfl

/-- Forcing clause for disjunction. -/
@[simp, grind =] theorem forces_or.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (A B : FDEFormula α) :
    M.forces w (A.or B) ↔ M.forces w A ∨ M.forces w B := Iff.rfl

private theorem forces_withBase_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w₀ w : M.W) (A : FDEFormula α) :
    ({ W := M.W, g := w₀, star := M.star, star_star := M.star_star,
        val := M.val } : RoutleyModel.{u, v} α).forces w A ↔ M.forces w A := by
  induction A generalizing w with
  | var p => rfl
  | neg A ih => simp [ih]
  | and A B ihA ihB => simp [ihA, ihB]
  | or A B ihA ihB => simp [ihA, ihB]

end RoutleyModel

/-- Universal Routley consequence relation $\models_{\ast, \forall}$ over `RoutleyModel.{u, v}`:
if every world of `M` forces `A`, then every world of `M` forces `B`. -/
def EntailsRoutleyForall.{u, v} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ M : RoutleyModel.{u, v} α, (∀ w : M.W, M.forces w A) → ∀ w : M.W, M.forces w B

/-- Definitional expansion of `EntailsRoutleyForall`. -/
theorem entailsRoutleyForall_def.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyForall.{u, v} A B =
      (∀ M : RoutleyModel.{u, v} α, (∀ w : M.W, M.forces w A) → ∀ w : M.W, M.forces w B) := rfl

/-- Characterization of `EntailsRoutleyForall`. -/
@[simp, grind =] theorem entailsRoutleyForall_iff.{u, v} {α : Type u} {A B : FDEFormula α} :
    EntailsRoutleyForall.{u, v} A B ↔
      ∀ M : RoutleyModel.{u, v} α, (∀ w : M.W, M.forces w A) → ∀ w : M.W, M.forces w B :=
  Iff.rfl

/-- Pointed Routley consequence relation $\models_{\ast, g}$ over `RoutleyModel.{u, v}`:
if the base world `M.g` forces `A`, then `M.g` forces `B`. -/
def EntailsRoutleyPoint.{u, v} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ M : RoutleyModel.{u, v} α, M.forces M.g A → M.forces M.g B

/-- Definitional expansion of `EntailsRoutleyPoint`. -/
theorem entailsRoutleyPoint_def.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyPoint.{u, v} A B =
      (∀ M : RoutleyModel.{u, v} α, M.forces M.g A → M.forces M.g B) := rfl

/-- Characterization of `EntailsRoutleyPoint`. -/
@[simp, grind =] theorem entailsRoutleyPoint_iff.{u, v} {α : Type u} {A B : FDEFormula α} :
    EntailsRoutleyPoint.{u, v} A B ↔
      ∀ M : RoutleyModel.{u, v} α, M.forces M.g A → M.forces M.g B := Iff.rfl

/-- Existential (discussive) Routley consequence relation $\models_{\ast, \exists}$ over
`RoutleyModel.{u, v}`: if some world of `M` forces `A`, then some world of `M` forces `B`. -/
def EntailsRoutleyExists.{u, v} {α : Type u} (A B : FDEFormula α) : Prop :=
  ∀ M : RoutleyModel.{u, v} α, (∃ w : M.W, M.forces w A) → ∃ w : M.W, M.forces w B

/-- Definitional expansion of `EntailsRoutleyExists`. -/
theorem entailsRoutleyExists_def.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyExists.{u, v} A B =
      (∀ M : RoutleyModel.{u, v} α, (∃ w : M.W, M.forces w A) → ∃ w : M.W, M.forces w B) := rfl

/-- Characterization of `EntailsRoutleyExists`. -/
@[simp, grind =] theorem entailsRoutleyExists_iff.{u, v} {α : Type u} {A B : FDEFormula α} :
    EntailsRoutleyExists.{u, v} A B ↔
      ∀ M : RoutleyModel.{u, v} α, (∃ w : M.W, M.forces w A) → ∃ w : M.W, M.forces w B :=
  Iff.rfl

/-! ### World-pair valuation, two-world Routley model, and equivalence theorem -/

namespace RoutleyModel

/-- Four-valued Belnap–Dunn valuation induced at world `w` of a Routley model `M` by pairing the
atomic truth flags at `w` and `M.star w`. -/
def worldVal.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W) : α → BelnapVal :=
  fun p ↦ BelnapVal.ofPair (M.val w p) (M.val (M.star w) p)

/-- Definitional expansion of `RoutleyModel.worldVal`. -/
theorem worldVal_def.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W) :
    M.worldVal w = fun p ↦ BelnapVal.ofPair (M.val w p) (M.val (M.star w) p) := rfl

/-- Pointwise evaluation of `RoutleyModel.worldVal`. -/
@[simp, grind =] theorem worldVal_apply.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (p : α) :
    M.worldVal w p = BelnapVal.ofPair (M.val w p) (M.val (M.star w) p) := rfl

/-- Simultaneous characterization of `FDEFormula.evalBD` under `M.worldVal w` in terms of forcing
at `w` and at `M.star w`. -/
theorem evalBD_worldVal_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W)
    (A : FDEFormula α) :
    ((A.evalBD (M.worldVal w)).IsFDE ↔ M.forces w A) ∧
      ((A.evalBD (M.worldVal w)).IsNonFalsified ↔ M.forces (M.star w) A) := by
  induction A with
  | var p =>
    rw [FDEFormula.evalBD_var, worldVal_apply, BelnapVal.isFDE_ofPair,
      BelnapVal.isNonFalsified_ofPair, forces_var, forces_var]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | neg A ih =>
    let ⟨ih₁, ih₂⟩ := ih
    constructor
    · rw [FDEFormula.evalBD_neg, BelnapVal.isFDE_neg_iff, ih₂, forces_neg]
    · rw [FDEFormula.evalBD_neg, BelnapVal.isNonFalsified_neg_iff, ih₁, forces_neg,
        star_involutive]
  | and A B ihA ihB =>
    let ⟨ihA₁, ihA₂⟩ := ihA
    let ⟨ihB₁, ihB₂⟩ := ihB
    constructor
    · rw [FDEFormula.evalBD_and, BelnapVal.isFDE_and_iff, ihA₁, ihB₁, forces_and]
    · rw [FDEFormula.evalBD_and, BelnapVal.isNonFalsified_and_iff, ihA₂, ihB₂, forces_and]
  | or A B ihA ihB =>
    let ⟨ihA₁, ihA₂⟩ := ihA
    let ⟨ihB₁, ihB₂⟩ := ihB
    constructor
    · rw [FDEFormula.evalBD_or, BelnapVal.isFDE_or_iff, ihA₁, ihB₁, forces_or]
    · rw [FDEFormula.evalBD_or, BelnapVal.isNonFalsified_or_iff, ihA₂, ihB₂, forces_or]

/-- `A.evalBD (M.worldVal w)` is `FDE`-designated iff `M` forces `A` at `w`. -/
theorem isFDE_evalBD_worldVal_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W)
    (A : FDEFormula α) : (A.evalBD (M.worldVal w)).IsFDE ↔ M.forces w A :=
  (M.evalBD_worldVal_iff w A).1

/-- `A.evalBD (M.worldVal w)` is non-falsified iff `M` forces `A` at `M.star w`. -/
theorem isNonFalsified_evalBD_worldVal_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α)
    (w : M.W) (A : FDEFormula α) :
    (A.evalBD (M.worldVal w)).IsNonFalsified ↔ M.forces (M.star w) A :=
  (M.evalBD_worldVal_iff w A).2

/-- `A.evalBD (M.worldVal w)` is `ETL`-designated iff `M` forces `A` at both `w` and `M.star w`.
-/
theorem isETL_evalBD_worldVal_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W)
    (A : FDEFormula α) :
    (A.evalBD (M.worldVal w)).IsETL ↔ M.forces w A ∧ M.forces (M.star w) A := by
  rw [BelnapVal.isETL_iff_isFDE_and_isNonFalsified, M.isFDE_evalBD_worldVal_iff,
    M.isNonFalsified_evalBD_worldVal_iff]

/-- `A.evalBD (M.worldVal w)` is `NFL`-designated iff `M` forces `A` at `w` or `M.star w`. -/
theorem isNFL_evalBD_worldVal_iff.{u, v} {α : Type u} (M : RoutleyModel.{u, v} α) (w : M.W)
    (A : FDEFormula α) :
    (A.evalBD (M.worldVal w)).IsNFL ↔ M.forces w A ∨ M.forces (M.star w) A := by
  rw [BelnapVal.isNFL_iff_isFDE_or_isNonFalsified, M.isFDE_evalBD_worldVal_iff,
    M.isNonFalsified_evalBD_worldVal_iff]

end RoutleyModel

/-- Two-world Routley model on `ULift.{v} Bool` associated with a four-valued Belnap–Dunn
valuation `valBD : α → BelnapVal`. World `ULift.up false` is the base world `g` representing
truth, and `ULift.up true` is its star image `g*` representing non-falsity. -/
def twoWorldRoutleyModel.{u, v} {α : Type u} (valBD : α → BelnapVal) :
    RoutleyModel.{u, v} α where
  W := ULift.{v} Bool
  g := ULift.up false
  star w := ULift.up (!w.down)
  star_star w := by cases w; simp
  val w p := cond w.down (valBD p).toNonFalsifiedBool (valBD p).toTrueBool

/-- Base world of `twoWorldRoutleyModel` is `ULift.up false`. -/
theorem twoWorldRoutleyModel_g.{u, v} {α : Type u} (valBD : α → BelnapVal) :
    (twoWorldRoutleyModel.{u, v} valBD).g = ULift.up false := rfl

/-- Star operator of `twoWorldRoutleyModel` flips the lifted Boolean coordinate. -/
@[simp, grind =] theorem twoWorldRoutleyModel_star.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (w : (twoWorldRoutleyModel.{u, v} valBD).W) :
    (twoWorldRoutleyModel.{u, v} valBD).star w = ULift.up (!w.down) := rfl

/-- Atomic valuation of `twoWorldRoutleyModel` at world `w` and variable `p`. -/
@[simp, grind =] theorem twoWorldRoutleyModel_val.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (w : (twoWorldRoutleyModel.{u, v} valBD).W) (p : α) :
    (twoWorldRoutleyModel.{u, v} valBD).val w p =
      cond w.down (valBD p).toNonFalsifiedBool (valBD p).toTrueBool := rfl

/-- In `twoWorldRoutleyModel`, the star image of the base world `g` is distinct from `g`. -/
theorem twoWorldRoutleyModel_star_g_ne_g.{u, v} {α : Type u} (valBD : α → BelnapVal) :
    (twoWorldRoutleyModel.{u, v} valBD).star (twoWorldRoutleyModel.{u, v} valBD).g ≠
      (twoWorldRoutleyModel.{u, v} valBD).g := by
  intro h
  exact Bool.noConfusion (congrArg ULift.down h)

/-- The induced world-pair valuation at the base world of `twoWorldRoutleyModel valBD` recovers
`valBD`. -/
theorem twoWorldRoutleyModel_worldVal_g.{u, v} {α : Type u}
    (valBD : α → BelnapVal) :
    (twoWorldRoutleyModel.{u, v} valBD).worldVal (ULift.up false) = valBD := by
  funext p
  exact BelnapVal.ofPair_toTrueBool_toNonFalsifiedBool (valBD p)

/-- Forcing at the base world `ULift.up false` of `twoWorldRoutleyModel valBD` agrees with
`BelnapVal.IsFDE`. -/
theorem twoWorldRoutleyModel_forces_false.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (A : FDEFormula α) :
    (twoWorldRoutleyModel.{u, v} valBD).forces (ULift.up false) A ↔ (A.evalBD valBD).IsFDE := by
  have h := (twoWorldRoutleyModel.{u, v} valBD).isFDE_evalBD_worldVal_iff (ULift.up false) A
  rw [twoWorldRoutleyModel_worldVal_g] at h
  exact h.symm

/-- Forcing at the star world `ULift.up true` of `twoWorldRoutleyModel valBD` agrees with
`BelnapVal.IsNonFalsified`. -/
theorem twoWorldRoutleyModel_forces_true.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (A : FDEFormula α) :
    (twoWorldRoutleyModel.{u, v} valBD).forces (ULift.up true) A ↔
      (A.evalBD valBD).IsNonFalsified := by
  have h :=
    (twoWorldRoutleyModel.{u, v} valBD).isNonFalsified_evalBD_worldVal_iff (ULift.up false) A
  have hs : (twoWorldRoutleyModel.{u, v} valBD).star (ULift.up false) = ULift.up true := rfl
  rw [hs, twoWorldRoutleyModel_worldVal_g] at h
  exact h.symm

/-- Universal forcing across `twoWorldRoutleyModel valBD` agrees with `BelnapVal.IsETL`. -/
theorem twoWorldRoutleyModel_forall_forces_iff.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (A : FDEFormula α) :
    (∀ w : (twoWorldRoutleyModel.{u, v} valBD).W,
      (twoWorldRoutleyModel.{u, v} valBD).forces w A) ↔ (A.evalBD valBD).IsETL := by
  rw [BelnapVal.isETL_iff_isFDE_and_isNonFalsified,
    ← twoWorldRoutleyModel_forces_false.{u, v} valBD A,
    ← twoWorldRoutleyModel_forces_true.{u, v} valBD A]
  constructor
  · exact fun hw ↦ ⟨hw (ULift.up false), hw (ULift.up true)⟩
  · intro ⟨hf, ht⟩ w
    cases w with | up b => cases b <;> assumption

/-- Existential forcing across `twoWorldRoutleyModel valBD` agrees with `BelnapVal.IsNFL`. -/
theorem twoWorldRoutleyModel_exists_forces_iff.{u, v} {α : Type u} (valBD : α → BelnapVal)
    (A : FDEFormula α) :
    (∃ w : (twoWorldRoutleyModel.{u, v} valBD).W,
      (twoWorldRoutleyModel.{u, v} valBD).forces w A) ↔ (A.evalBD valBD).IsNFL := by
  rw [BelnapVal.isNFL_iff_isFDE_or_isNonFalsified,
    ← twoWorldRoutleyModel_forces_false.{u, v} valBD A,
    ← twoWorldRoutleyModel_forces_true.{u, v} valBD A]
  constructor
  · intro ⟨w, hw⟩
    cases w with | up b => cases b <;> first | exact Or.inl hw | exact Or.inr hw
  · intro h
    cases h with
    | inl hf => exact ⟨ULift.up false, hf⟩
    | inr ht => exact ⟨ULift.up true, ht⟩

/-- Universal Routley consequence `EntailsRoutleyForall` coincides with $\mathbf{ETL}$
consequence `EntailsETL` across arbitrary world universes. -/
theorem entailsRoutleyForall_iff_entailsETL.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyForall.{u, v} A B ↔ EntailsETL A B := by
  constructor
  · intro h valBD hA
    have hM := h (twoWorldRoutleyModel.{u, v} valBD)
      ((twoWorldRoutleyModel_forall_forces_iff.{u, v} valBD A).mpr hA)
    exact (twoWorldRoutleyModel_forall_forces_iff.{u, v} valBD B).mp hM
  · intro h M hw w
    have hA : (A.evalBD (M.worldVal w)).IsETL :=
      (M.isETL_evalBD_worldVal_iff w A).mpr ⟨hw w, hw (M.star w)⟩
    exact ((M.isETL_evalBD_worldVal_iff w B).mp (h (M.worldVal w) hA)).1

/-- Pointed Routley consequence `EntailsRoutleyPoint` coincides with $\mathbf{FDE}$ consequence
`EntailsFDE` across arbitrary world universes. -/
theorem entailsRoutleyPoint_iff_entailsFDE.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyPoint.{u, v} A B ↔ EntailsFDE A B := by
  constructor
  · intro h valBD hA
    have hM := h (twoWorldRoutleyModel.{u, v} valBD)
      ((twoWorldRoutleyModel_forces_false.{u, v} valBD A).mpr hA)
    exact (twoWorldRoutleyModel_forces_false.{u, v} valBD B).mp hM
  · intro h M hg
    have hA : (A.evalBD (M.worldVal M.g)).IsFDE :=
      (M.isFDE_evalBD_worldVal_iff M.g A).mpr hg
    exact (M.isFDE_evalBD_worldVal_iff M.g B).mp (h (M.worldVal M.g) hA)

/-- Existential Routley consequence `EntailsRoutleyExists` coincides with $\mathbf{NFL}$
consequence `EntailsNFL` across arbitrary world universes. -/
theorem entailsRoutleyExists_iff_entailsNFL.{u, v} {α : Type u} (A B : FDEFormula α) :
    EntailsRoutleyExists.{u, v} A B ↔ EntailsNFL A B := by
  constructor
  · intro h valBD hA
    have hM := h (twoWorldRoutleyModel.{u, v} valBD)
      ((twoWorldRoutleyModel_exists_forces_iff.{u, v} valBD A).mpr hA)
    exact (twoWorldRoutleyModel_exists_forces_iff.{u, v} valBD B).mp hM
  · intro h M ⟨w, hw⟩
    have hA : (A.evalBD (M.worldVal w)).IsNFL :=
      (M.isNFL_evalBD_worldVal_iff w A).mpr (Or.inl hw)
    cases (M.isNFL_evalBD_worldVal_iff w B).mp (h (M.worldVal w) hA) with
    | inl hBw => exact ⟨w, hBw⟩
    | inr hBs => exact ⟨M.star w, hBs⟩

/-- Combined Routley characterization of $\mathbf{ETL}$, $\mathbf{FDE}$, and $\mathbf{NFL}$. -/
theorem routley_iff_belnapDunn.{u, v} {α : Type u} (A B : FDEFormula α) :
    (EntailsRoutleyForall.{u, v} A B ↔ EntailsETL A B) ∧
      (EntailsRoutleyPoint.{u, v} A B ↔ EntailsFDE A B) ∧
      (EntailsRoutleyExists.{u, v} A B ↔ EntailsNFL A B) :=
  ⟨entailsRoutleyForall_iff_entailsETL A B,
    entailsRoutleyPoint_iff_entailsFDE A B,
    entailsRoutleyExists_iff_entailsNFL A B⟩

/-! ### Consequence inclusions and pairwise separation witnesses -/

/-- Reflexivity of `EntailsFDE`. -/
theorem entailsFDE_refl.{u} {α : Type u} (A : FDEFormula α) : EntailsFDE A A := fun _ h ↦ h

/-- Transitivity of `EntailsFDE`. -/
theorem entailsFDE_trans.{u} {α : Type u} {A B C : FDEFormula α}
    (hAB : EntailsFDE A B) (hBC : EntailsFDE B C) : EntailsFDE A C :=
  fun v hA ↦ hBC v (hAB v hA)

/-- Reflexivity of `EntailsNFL`. -/
theorem entailsNFL_refl.{u} {α : Type u} (A : FDEFormula α) : EntailsNFL A A := fun _ h ↦ h

/-- Transitivity of `EntailsNFL`. -/
theorem entailsNFL_trans.{u} {α : Type u} {A B C : FDEFormula α}
    (hAB : EntailsNFL A B) (hBC : EntailsNFL B C) : EntailsNFL A C :=
  fun v hA ↦ hBC v (hAB v hA)

/-- Reflexivity of `EntailsETL`. -/
theorem entailsETL_refl.{u} {α : Type u} (A : FDEFormula α) : EntailsETL A A := fun _ h ↦ h

/-- Transitivity of `EntailsETL`. -/
theorem entailsETL_trans.{u} {α : Type u} {A B C : FDEFormula α}
    (hAB : EntailsETL A B) (hBC : EntailsETL B C) : EntailsETL A C :=
  fun v hA ↦ hBC v (hAB v hA)

/-- Every `EntailsRoutleyPoint` entailment implies `EntailsRoutleyForall`. -/
theorem entailsRoutleyForall_of_entailsRoutleyPoint.{u, v} {α : Type u} {A B : FDEFormula α}
    (h : EntailsRoutleyPoint.{u, v} A B) : EntailsRoutleyForall.{u, v} A B := by
  intro M hw w
  have hgA := (RoutleyModel.forces_withBase_iff M w w A).mpr (hw w)
  exact (RoutleyModel.forces_withBase_iff M w w B).mp
    (h ⟨M.W, w, M.star, M.star_star, M.val⟩ hgA)

/-- Every `EntailsRoutleyPoint` entailment implies `EntailsRoutleyExists`. -/
theorem entailsRoutleyExists_of_entailsRoutleyPoint.{u, v} {α : Type u} {A B : FDEFormula α}
    (h : EntailsRoutleyPoint.{u, v} A B) : EntailsRoutleyExists.{u, v} A B := by
  intro M ⟨w, hw⟩
  have hgA := (RoutleyModel.forces_withBase_iff M w w A).mpr hw
  exact ⟨w, (RoutleyModel.forces_withBase_iff M w w B).mp
    (h ⟨M.W, w, M.star, M.star_star, M.val⟩ hgA)⟩

/-- Every $\mathbf{FDE}$ entailment is also an $\mathbf{ETL}$ entailment. -/
theorem entailsETL_of_entailsFDE.{u} {α : Type u} {A B : FDEFormula α}
    (h : EntailsFDE A B) : EntailsETL A B :=
  (entailsRoutleyForall_iff_entailsETL.{u, 0} A B).mp
    (entailsRoutleyForall_of_entailsRoutleyPoint
      ((entailsRoutleyPoint_iff_entailsFDE.{u, 0} A B).mpr h))

/-- Every $\mathbf{FDE}$ entailment is also an $\mathbf{NFL}$ entailment. -/
theorem entailsNFL_of_entailsFDE.{u} {α : Type u} {A B : FDEFormula α}
    (h : EntailsFDE A B) : EntailsNFL A B :=
  (entailsRoutleyExists_iff_entailsNFL.{u, 0} A B).mp
    (entailsRoutleyExists_of_entailsRoutleyPoint
      ((entailsRoutleyPoint_iff_entailsFDE.{u, 0} A B).mpr h))

/-- Explosion holds in $\mathbf{ETL}$: $p \land {\sim} p \models_{\mathbf{ETL}} q$ for all
`p q : α`. -/
theorem entailsETL_and_neg_self.{u} {α : Type u} (p q : α) :
    EntailsETL (.and (.var p) (.neg (.var p))) (.var q) := by
  intro v h
  simp only [FDEFormula.evalBD_and, FDEFormula.evalBD_var, FDEFormula.evalBD_neg,
    BelnapVal.isETL_iff] at h
  cases hv : v p <;> simp [hv] at h

/-- Explosion fails in $\mathbf{FDE}$ whenever `p ≠ q`. -/
theorem not_entailsFDE_and_neg_self.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsFDE (.and (.var p) (.neg (.var p))) (.var q) := by
  classical
  intro h
  have hv := h (fun r ↦ if r = p then .b else .f) (by simp)
  simp [hpq.symm] at hv

/-- Explosion fails in $\mathbf{NFL}$ whenever `p ≠ q`. -/
theorem not_entailsNFL_and_neg_self.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsNFL (.and (.var p) (.neg (.var p))) (.var q) := by
  classical
  intro h
  have hv := h (fun r ↦ if r = p then .b else .f) (by simp)
  simp [hpq.symm] at hv

/-- Sharpness of `p ≠ q` in `not_entailsFDE_and_neg_self`:
$p \land {\sim} p \models_{\mathbf{FDE}} p$. -/
theorem entailsFDE_and_neg_self_fst.{u} {α : Type u} (p : α) :
    EntailsFDE (.and (.var p) (.neg (.var p))) (.var p) := by
  intro v h
  simp only [FDEFormula.evalBD_and, FDEFormula.evalBD_var, FDEFormula.evalBD_neg,
    BelnapVal.isFDE_and_iff] at h
  exact h.1

/-- Sharpness of `p ≠ q` in `not_entailsNFL_and_neg_self`:
$p \land {\sim} p \models_{\mathbf{NFL}} p$. -/
theorem entailsNFL_and_neg_self_fst.{u} {α : Type u} (p : α) :
    EntailsNFL (.and (.var p) (.neg (.var p))) (.var p) :=
  entailsNFL_of_entailsFDE (entailsFDE_and_neg_self_fst p)

/-- Excluded middle as conclusion in $\mathbf{NFL}$: $q \models_{\mathbf{NFL}} p \lor {\sim} p$. -/
theorem entailsNFL_or_neg_self.{u} {α : Type u} (q p : α) :
    EntailsNFL (.var q) (.or (.var p) (.neg (.var p))) := by
  intro v
  simp only [FDEFormula.evalBD_or, FDEFormula.evalBD_var, FDEFormula.evalBD_neg,
    BelnapVal.isNFL_iff_ne_f]
  cases v p <;> simp

/-- Excluded middle fails from an unrelated premise in $\mathbf{FDE}$ whenever `p ≠ q`. -/
theorem not_entailsFDE_or_neg_self.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsFDE (.var q) (.or (.var p) (.neg (.var p))) := by
  classical
  intro h
  have hv := h (fun r ↦ if r = q then .t else .n) (by simp)
  simp [hpq] at hv

/-- Excluded middle fails from an unrelated premise in $\mathbf{ETL}$ whenever `p ≠ q`. -/
theorem not_entailsETL_or_neg_self.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsETL (.var q) (.or (.var p) (.neg (.var p))) := by
  classical
  intro h
  have hv := h (fun r ↦ if r = q then .t else .n) (by simp)
  simp [hpq] at hv

/-- Sharpness of `p ≠ q` in `not_entailsFDE_or_neg_self`:
$p \models_{\mathbf{FDE}} p \lor {\sim} p$. -/
theorem entailsFDE_self_or_neg_self.{u} {α : Type u} (p : α) :
    EntailsFDE (.var p) (.or (.var p) (.neg (.var p))) := by
  intro v h
  simp only [FDEFormula.evalBD_or, FDEFormula.evalBD_var, FDEFormula.evalBD_neg,
    BelnapVal.isFDE_or_iff]
  exact Or.inl h

/-- Sharpness of `p ≠ q` in `not_entailsETL_or_neg_self`:
$p \models_{\mathbf{ETL}} p \lor {\sim} p$. -/
theorem entailsETL_self_or_neg_self.{u} {α : Type u} (p : α) :
    EntailsETL (.var p) (.or (.var p) (.neg (.var p))) :=
  entailsETL_of_entailsFDE (entailsFDE_self_or_neg_self p)

/-- `EntailsFDE` and `EntailsETL` are distinct whenever `α` has at least two elements. -/
theorem entailsFDE_ne_entailsETL.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    @EntailsFDE α ≠ @EntailsETL α := by
  intro h
  apply not_entailsFDE_and_neg_self hpq
  rw [h]
  exact entailsETL_and_neg_self p q

/-- `EntailsFDE` and `EntailsNFL` are distinct whenever `α` has at least two elements. -/
theorem entailsFDE_ne_entailsNFL.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    @EntailsFDE α ≠ @EntailsNFL α := by
  intro h
  apply not_entailsFDE_or_neg_self hpq
  rw [h]
  exact entailsNFL_or_neg_self q p

/-- `EntailsETL` and `EntailsNFL` are distinct whenever `α` has at least two elements. -/
theorem entailsETL_ne_entailsNFL.{u} {α : Type u} {p q : α} (hpq : p ≠ q) :
    @EntailsETL α ≠ @EntailsNFL α := by
  intro h
  apply not_entailsNFL_and_neg_self hpq
  rw [← h]
  exact entailsETL_and_neg_self p q

/-- Universal Routley consequence validates explosion:
$p \land {\sim} p \models_{\ast, \forall} q$. -/
theorem entailsRoutleyForall_and_neg_self.{u, v} {α : Type u} (p q : α) :
    EntailsRoutleyForall.{u, v} (.and (.var p) (.neg (.var p))) (.var q) :=
  (entailsRoutleyForall_iff_entailsETL.{u, v} _ _).mpr (entailsETL_and_neg_self p q)

/-- Pointed Routley consequence refutes explosion whenever `p ≠ q`. -/
theorem not_entailsRoutleyPoint_and_neg_self.{u, v} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsRoutleyPoint.{u, v} (.and (.var p) (.neg (.var p))) (.var q) := by
  rw [entailsRoutleyPoint_iff_entailsFDE]
  exact not_entailsFDE_and_neg_self hpq

/-- Existential Routley consequence validates excluded middle:
$q \models_{\ast, \exists} p \lor {\sim} p$. -/
theorem entailsRoutleyExists_or_neg_self.{u, v} {α : Type u} (q p : α) :
    EntailsRoutleyExists.{u, v} (.var q) (.or (.var p) (.neg (.var p))) :=
  (entailsRoutleyExists_iff_entailsNFL.{u, v} _ _).mpr (entailsNFL_or_neg_self q p)

/-- Pointed Routley consequence refutes excluded middle for distinct `p ≠ q`. -/
theorem not_entailsRoutleyPoint_or_neg_self.{u, v} {α : Type u} {p q : α} (hpq : p ≠ q) :
    ¬ EntailsRoutleyPoint.{u, v} (.var q) (.or (.var p) (.neg (.var p))) := by
  rw [entailsRoutleyPoint_iff_entailsFDE]
  exact not_entailsFDE_or_neg_self hpq

end Papers.arxiv_2501_00501.FDE
