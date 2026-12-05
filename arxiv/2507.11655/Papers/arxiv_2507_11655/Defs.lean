module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Supratik Chakraborty,
   Kuldeep S Meel, "Counting Answer Sets of Disjunctive Answer Set Programs", arXiv:2507.11655,
   https://arxiv.org/abs/2507.11655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Foundations.Data.List.SelectDistinct
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Image

/-!
# Core Definitions for Disjunctive Answer Set Counting (`sharpASP-SR`)

This module defines the propositional, answer set programming (ASP), Clark completion,
positive dependency graph, loop atom, justification, copy-operation, and surplus-formula
constructions from Sections 2–4 of Kabir, Chakraborty, and Meel,
*Counting Answer Sets of Disjunctive Answer Set Programs* (`arXiv:2507.11655`).

Propositional formulas reuse `Cslib.Logic.PL.Proposition` and `Cslib.Logic.PL.CNF` (including
`Cslib.Logic.PL.CNF.restrictBy` and `Cslib.Logic.PL.CNF.unitPropagateWithTrail`), and the
positive dependency graph reuses Mathlib's `Digraph`.

## Main definitions

* `unitPropagateUnder`: unit propagation of a partial assignment on a CNF formula, retaining
  forced unit clauses.
* `propVars`, `propVarsFinset`, `bigAnd`, `bigOr`, `cnfToProp`, `propModelCount`,
  `projectedModelCount`, `projectedModelSet`: variables, syntax combinators, exact and projected
  propositional model counting.
* `Rule`, `Program`, `Program.atoms`, `Program.IsModel`, `Program.reduct`, `Program.IsAnswerSet`,
  `Program.answerSets`: disjunctive ASP programs and Gelfond–Lifschitz semantics.
* `Program.clarkCompletion`: Clark completion `Comp(P)` (groups 1, 2, 3).
* `Program.depGraph`, `Program.IsLoop`, `Program.IsLoopAtom`, `Program.loopAtoms`,
  `Program.IsTight`: positive dependency graph `DG(P)`, loops, loop atoms `LA(P)`, and tightness.
* `Program.IsJustified`, `Program.IsNotJustified`, `Program.allAtomCheckCNF`,
  `Program.loopAtomCheckCNF`: model-theoretic justification and minimality-check CNFs.
* `CopyVar`, `Program.copyCNF`, `Program.copyCheckCNF`: the disjunctive copy operation `Copy(P)`
  and its unit-propagated justification formula.
* `SurplusVar`, `Program.phi1`, `Program.phi2`, `Program.projectionSet`: the overcount formula
  `φ₁`, surplus formula `φ₂`, and projection set `X`.
-/

public section

namespace Papers.arxiv_2507_11655

open Cslib.Logic.PL

/-! ### Propositional Formula Helpers, Unit Propagation, and Model Counting -/

section PropositionalHelpers

variable {V W : Type*}

/-- Unit propagation of a partial assignment `τ` on a CNF formula `φ`, retaining every unit clause
forced along the propagation trail alongside the unit-free residual clauses. -/
@[expose] def unitPropagateUnder [DecidableEq V] (φ : CNF V) (τ : V → Option Bool) : CNF V :=
  let res := (φ.restrictBy τ).unitPropagateWithTrail
  (res.1.map fun l => [l]) ++ res.2

/-- Unit propagation of an empty CNF formula is the empty formula. -/
@[simp] theorem unitPropagateUnder_nil [DecidableEq V] (τ : V → Option Bool) :
    unitPropagateUnder ([] : CNF V) τ = [] := rfl

/-- Semantic evaluation of `unitPropagateUnder φ τ` agrees with `φ.restrictBy τ` on every total
assignment `σ`. -/
theorem eval_unitPropagateUnder [DecidableEq V] (φ : CNF V) (τ : V → Option Bool) (σ : V → Bool) :
    (unitPropagateUnder φ τ).eval σ = (φ.restrictBy τ).eval σ := by
  rw [Bool.eq_iff_iff]
  simp only [unitPropagateUnder, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]
  exact CNF.eval_unitPropagate_iff (φ.restrictBy τ) σ

/-- Satisfiability of `unitPropagateUnder φ τ` is equivalent to the existence of a model of `φ`
extending the partial assignment `τ`. -/
theorem satisfiable_unitPropagateUnder_iff [DecidableEq V] (φ : CNF V) (τ : V → Option Bool) :
    (unitPropagateUnder φ τ).Satisfiable ↔
      ∃ σ : V → Bool, (∀ v b, τ v = some b → σ v = b) ∧ φ.eval σ = true := by
  have hsat : (unitPropagateUnder φ τ).Satisfiable ↔ (φ.restrictBy τ).Satisfiable := by
    constructor <;> rintro ⟨σ, hσ⟩ <;> exact ⟨σ, by simpa [eval_unitPropagateUnder] using hσ⟩
  exact hsat.trans (CNF.satisfiable_restrictBy_iff φ τ)

/-- Negation `¬φ := φ → ⊥` in `Proposition V`. -/
@[expose] def propNot (φ : Proposition V) : Proposition V :=
  Proposition.imp φ .falsum

/-- Truth constant `⊤ := ⊥ → ⊥` in `Proposition V`. -/
@[expose] def propTop : Proposition V :=
  Proposition.imp .falsum .falsum

/-- Finite conjunction of a list of propositional formulas. -/
@[expose] def bigAnd : List (Proposition V) → Proposition V
  | [] => propTop
  | φ :: rest => .and φ (bigAnd rest)

@[simp] theorem bigAnd_nil : bigAnd ([] : List (Proposition V)) = propTop := rfl

@[simp] theorem bigAnd_cons (φ : Proposition V) (rest : List (Proposition V)) :
    bigAnd (φ :: rest) = .and φ (bigAnd rest) := rfl

/-- Finite disjunction of a list of propositional formulas. -/
@[expose] def bigOr : List (Proposition V) → Proposition V
  | [] => .falsum
  | φ :: rest => .or φ (bigOr rest)

@[simp] theorem bigOr_nil : bigOr ([] : List (Proposition V)) = .falsum := rfl

@[simp] theorem bigOr_cons (φ : Proposition V) (rest : List (Proposition V)) :
    bigOr (φ :: rest) = .or φ (bigOr rest) := rfl

/-- Translate a CNF literal into a `Proposition`. -/
@[expose] def litToProp (l : Literal V) : Proposition V :=
  if l.2 then .atom l.1 else propNot (.atom l.1)

/-- Translate a CNF clause into a `Proposition`. -/
@[expose] def clauseToProp (c : Clause V) : Proposition V :=
  bigOr (c.map litToProp)

/-- Translate a CNF formula into a `Proposition`. -/
@[expose] def cnfToProp (φ : CNF V) : Proposition V :=
  bigAnd (φ.map clauseToProp)

/-- Rename every atom of a propositional formula along `f`. -/
@[expose] def propRelabel (f : V → W) : Proposition V → Proposition W
  | .atom x => .atom (f x)
  | .falsum => .falsum
  | .and a b => .and (propRelabel f a) (propRelabel f b)
  | .or a b => .or (propRelabel f a) (propRelabel f b)
  | .imp a b => .imp (propRelabel f a) (propRelabel f b)

@[simp] theorem propRelabel_atom (f : V → W) (x : V) :
    propRelabel f (.atom x) = .atom (f x) := rfl

@[simp] theorem propRelabel_falsum (f : V → W) :
    propRelabel f (.falsum : Proposition V) = .falsum := rfl

@[simp] theorem propRelabel_and (f : V → W) (a b : Proposition V) :
    propRelabel f (.and a b) = .and (propRelabel f a) (propRelabel f b) := rfl

@[simp] theorem propRelabel_or (f : V → W) (a b : Proposition V) :
    propRelabel f (.or a b) = .or (propRelabel f a) (propRelabel f b) := rfl

@[simp] theorem propRelabel_imp (f : V → W) (a b : Proposition V) :
    propRelabel f (.imp a b) = .imp (propRelabel f a) (propRelabel f b) := rfl

/-- List of all variable occurrences in a propositional formula. -/
@[expose] def propVars : Proposition V → List V
  | .atom x => [x]
  | .falsum => []
  | .and a b => propVars a ++ propVars b
  | .or a b => propVars a ++ propVars b
  | .imp a b => propVars a ++ propVars b

@[simp] theorem propVars_atom (x : V) : propVars (.atom x) = [x] := rfl

@[simp] theorem propVars_falsum : propVars (.falsum : Proposition V) = [] := rfl

@[simp] theorem propVars_and (a b : Proposition V) :
    propVars (.and a b) = propVars a ++ propVars b := rfl

@[simp] theorem propVars_or (a b : Proposition V) :
    propVars (.or a b) = propVars a ++ propVars b := rfl

@[simp] theorem propVars_imp (a b : Proposition V) :
    propVars (.imp a b) = propVars a ++ propVars b := rfl

/-- Finite set of distinct variables occurring in a propositional formula. -/
@[expose] def propVarsFinset [DecidableEq V] (φ : Proposition V) : Finset V :=
  (propVars φ).toFinset

/-- Membership in `propVarsFinset φ` coincides with membership in `propVars φ`. -/
theorem mem_propVarsFinset [DecidableEq V] {φ : Proposition V} {v : V} :
    v ∈ propVarsFinset φ ↔ v ∈ propVars φ :=
  List.mem_toFinset

@[simp] theorem eval_propNot (σ : V → Bool) (φ : Proposition V) :
    (propNot φ).eval σ = !(φ.eval σ) := by
  simp [propNot]

@[simp] theorem eval_propTop (σ : V → Bool) :
    (propTop : Proposition V).eval σ = true := by
  simp [propTop]

/-- Evaluating an empty conjunction yields `true`. -/
theorem eval_bigAnd_nil (σ : V → Bool) :
    (bigAnd ([] : List (Proposition V))).eval σ = true := by
  simp [bigAnd]

@[simp] theorem eval_bigAnd_cons (σ : V → Bool) (φ : Proposition V) (fs : List (Proposition V)) :
    (bigAnd (φ :: fs)).eval σ = (φ.eval σ && (bigAnd fs).eval σ) := rfl

/-- `bigAnd fs` evaluates to `true` iff every formula in `fs` evaluates to `true`. -/
theorem eval_bigAnd_eq_true_iff (σ : V → Bool) (fs : List (Proposition V)) :
    (bigAnd fs).eval σ = true ↔ ∀ φ ∈ fs, φ.eval σ = true := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

@[simp] theorem eval_bigOr_nil (σ : V → Bool) :
    (bigOr ([] : List (Proposition V))).eval σ = false := rfl

@[simp] theorem eval_bigOr_cons (σ : V → Bool) (φ : Proposition V) (fs : List (Proposition V)) :
    (bigOr (φ :: fs)).eval σ = (φ.eval σ || (bigOr fs).eval σ) := rfl

/-- `bigOr fs` evaluates to `true` iff some formula in `fs` evaluates to `true`. -/
theorem eval_bigOr_eq_true_iff (σ : V → Bool) (fs : List (Proposition V)) :
    (bigOr fs).eval σ = true ↔ ∃ φ ∈ fs, φ.eval σ = true := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

@[simp] theorem eval_litToProp (σ : V → Bool) (l : Literal V) :
    (litToProp l).eval σ = l.eval σ := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [litToProp, Literal.eval_mk]

@[simp] theorem eval_clauseToProp (σ : V → Bool) (c : Clause V) :
    (clauseToProp c).eval σ = c.eval σ := by
  induction c with
  | nil => simp [clauseToProp, Clause.eval_nil]
  | cons l rest ih =>
    simp only [clauseToProp, List.map_cons, eval_bigOr_cons, eval_litToProp, Clause.eval_cons]
    exact congrArg (l.eval σ || ·) ih

@[simp] theorem eval_cnfToProp (σ : V → Bool) (φ : CNF V) :
    (cnfToProp φ).eval σ = φ.eval σ := by
  induction φ with
  | nil => simp [cnfToProp, CNF.eval_nil]
  | cons c rest ih =>
    simp only [cnfToProp, List.map_cons, eval_bigAnd_cons, eval_clauseToProp, CNF.eval_cons]
    exact congrArg (c.eval σ && ·) ih

@[simp] theorem eval_propRelabel (f : V → W) (σ : W → Bool) (φ : Proposition V) :
    (propRelabel f φ).eval σ = φ.eval (σ ∘ f) := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and a b iha ihb => simp [propRelabel, iha, ihb]
  | or a b iha ihb => simp [propRelabel, iha, ihb]
  | imp a b iha ihb => simp [propRelabel, iha, ihb]

/-- Two valuations agreeing on all occurring variables of `φ` evaluate `φ` identically. -/
theorem eval_prop_congr {σ τ : V → Bool} {φ : Proposition V}
    (h : ∀ v ∈ propVars φ, σ v = τ v) : φ.eval σ = φ.eval τ := by
  induction φ with
  | atom x => exact h x List.mem_cons_self
  | falsum => rfl
  | and a b iha ihb =>
    simp only [Proposition.eval_and_bool]
    rw [iha fun v hv => h v (List.mem_append_left _ hv),
      ihb fun v hv => h v (List.mem_append_right _ hv)]
  | or a b iha ihb =>
    simp only [Proposition.eval_or_bool]
    rw [iha fun v hv => h v (List.mem_append_left _ hv),
      ihb fun v hv => h v (List.mem_append_right _ hv)]
  | imp a b iha ihb =>
    simp only [Proposition.eval_imp_bool]
    rw [iha fun v hv => h v (List.mem_append_left _ hv),
      ihb fun v hv => h v (List.mem_append_right _ hv)]

@[simp] theorem propVars_propNot (φ : Proposition V) :
    propVars (propNot φ) = propVars φ := by
  simp [propNot, propVars]

@[simp] theorem propVars_propTop :
    propVars (propTop : Proposition V) = [] := rfl

/-- Membership in `propVars (bigAnd fs)` holds iff the variable occurs in some conjunct. -/
theorem mem_propVars_bigAnd {fs : List (Proposition V)} {v : V} :
    v ∈ propVars (bigAnd fs) ↔ ∃ φ ∈ fs, v ∈ propVars φ := by
  induction fs with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

/-- Membership in `propVars (bigOr fs)` holds iff the variable occurs in some disjunct. -/
theorem mem_propVars_bigOr {fs : List (Proposition V)} {v : V} :
    v ∈ propVars (bigOr fs) ↔ ∃ φ ∈ fs, v ∈ propVars φ := by
  induction fs with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

/-- `propVars (litToProp l)` consists solely of `l.1`. -/
theorem mem_propVars_litToProp {l : Literal V} {v : V} :
    v ∈ propVars (litToProp l) ↔ v = l.1 := by
  rcases l with ⟨x, b⟩
  cases b <;> simp [litToProp, propVars]

/-- The occurring variables of `cnfToProp φ` are exactly `φ.vars`. -/
theorem mem_propVars_cnfToProp {φ : CNF V} {v : V} :
    v ∈ propVars (cnfToProp φ) ↔ v ∈ φ.vars := by
  simp only [cnfToProp, mem_propVars_bigAnd, List.mem_map, exists_exists_and_eq_and,
    clauseToProp, mem_propVars_bigOr, mem_propVars_litToProp, CNF.mem_vars]
  constructor
  · rintro ⟨c, hc, ⟨x, b⟩, hxb, rfl⟩
    exact ⟨c, hc, b, hxb⟩
  · rintro ⟨c, hc, b, hxb⟩
    exact ⟨c, hc, (v, b), hxb, rfl⟩

/-- `propVars (propRelabel f φ)` is `(propVars φ).map f`. -/
theorem propVars_propRelabel (f : V → W) (φ : Proposition V) :
    propVars (propRelabel f φ) = (propVars φ).map f := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and a b iha ihb => simp [propRelabel, propVars, iha, ihb]
  | or a b iha ihb => simp [propRelabel, propVars, iha, ihb]
  | imp a b iha ihb => simp [propRelabel, propVars, iha, ihb]

/-- Characteristic Boolean assignment `τ_M` of an interpretation `M`. -/
@[expose] def tauOf [DecidableEq V] (M : Finset V) (x : V) : Bool :=
  decide (x ∈ M)

@[simp] theorem tauOf_eq_true_iff [DecidableEq V] (M : Finset V) (x : V) :
    tauOf M x = true ↔ x ∈ M := by
  simp [tauOf]

@[simp] theorem tauOf_eq_false_iff [DecidableEq V] (M : Finset V) (x : V) :
    tauOf M x = false ↔ x ∉ M := by
  simp [tauOf]

/-- The finite set of satisfying assignments of `φ` over `declared`, represented by their positive
sets `M = τ⁺ ⊆ declared`. -/
@[expose] def propModelsOn [DecidableEq V] (φ : Proposition V) (declared : Finset V) :
    Finset (Finset V) :=
  declared.powerset.filter fun M => φ.eval (tauOf M) = true

/-- Number of satisfying assignments of `φ` over `declared`. -/
@[expose] def propModelCountOn [DecidableEq V] (φ : Proposition V) (declared : Finset V) : ℕ :=
  (propModelsOn φ declared).card

/-- Number of satisfying assignments of `φ` over its occurring variables (`#φ`). -/
@[expose] def propModelCount [DecidableEq V] (φ : Proposition V) : ℕ :=
  propModelCountOn φ (propVarsFinset φ)

/-- The set of projected models of `φ` over `declared \ X` (disregarding assignments to `X`),
represented by their positive sets `M \ X ⊆ declared \ X`. -/
@[expose] def projectedModelSetOn [DecidableEq V] (φ : Proposition V) (declared X : Finset V) :
    Finset (Finset V) :=
  (propModelsOn φ declared).image fun M => M \ X

/-- The projected model set of `φ` over `Var(φ) \ X`. -/
@[expose] def projectedModelSet [DecidableEq V] (φ : Proposition V) (X : Finset V) :
    Finset (Finset V) :=
  projectedModelSetOn φ (propVarsFinset φ) X

/-- Projected model count `#∃ X φ` over `declared`. -/
@[expose] def projectedModelCountOn [DecidableEq V] (φ : Proposition V) (declared X : Finset V) :
    ℕ :=
  (projectedModelSetOn φ declared X).card

/-- Projected model count `#∃ X φ` over `Var(φ)` disregarding variables in `X`. -/
@[expose] def projectedModelCount [DecidableEq V] (φ : Proposition V) (X : Finset V) : ℕ :=
  (projectedModelSet φ X).card

/-- When `X = ∅`, projected model counting coincides with exact model counting. -/
theorem projectedModelCountOn_empty [DecidableEq V] (φ : Proposition V) (declared : Finset V) :
    projectedModelCountOn φ declared ∅ = propModelCountOn φ declared := by
  simp [projectedModelCountOn, projectedModelSetOn, propModelCountOn]

/-- A subset `N ⊆ declared \ X` lies in `projectedModelSetOn φ declared X` iff it extends to a
model of `φ` (when all occurring variables of `φ` lie in `declared`). -/
theorem mem_projectedModelSetOn_iff [DecidableEq V] {φ : Proposition V} {declared X N : Finset V}
    (hvars : propVarsFinset φ ⊆ declared) :
    N ∈ projectedModelSetOn φ declared X ↔
      N ⊆ declared \ X ∧ ∃ σ : V → Bool,
        (∀ v ∈ declared \ X, σ v = tauOf N v) ∧ φ.eval σ = true := by
  simp only [projectedModelSetOn, Finset.mem_image, propModelsOn, Finset.mem_filter,
    Finset.mem_powerset]
  constructor
  · rintro ⟨M, ⟨hMsub, hMeval⟩, rfl⟩
    refine ⟨Finset.sdiff_subset_sdiff hMsub Finset.Subset.rfl, tauOf M, ?_, hMeval⟩
    intro v hv
    have hvX : v ∉ X := (Finset.mem_sdiff.mp hv).2
    simp [tauOf, Finset.mem_sdiff, hvX]
  · rintro ⟨hNsub, σ, hσN, hσeval⟩
    let M : Finset V := declared.filter fun v => σ v = true
    have hMsub : M ⊆ declared := Finset.filter_subset _ _
    have hMsdiff : M \ X = N := by
      ext v
      simp only [Finset.mem_sdiff, M, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hvD, hσv⟩, hvX⟩
        have hEq := hσN v (Finset.mem_sdiff.mpr ⟨hvD, hvX⟩)
        rw [hσv] at hEq
        exact (tauOf_eq_true_iff N v).mp hEq.symm
      · intro hvN
        have hvDX := hNsub hvN
        have ⟨hvD, hvX⟩ := Finset.mem_sdiff.mp hvDX
        have hEq := hσN v hvDX
        exact ⟨⟨hvD, by simpa [tauOf, hvN] using hEq⟩, hvX⟩
    have hMeval : φ.eval (tauOf M) = true := by
      have hcongr : φ.eval (tauOf M) = φ.eval σ := by
        apply eval_prop_congr
        intro v hv
        have hvD : v ∈ declared := hvars (List.mem_toFinset.mpr hv)
        cases hσv : σ v <;> simp [M, tauOf, hvD, hσv]
      exact hcongr.trans hσeval
    exact ⟨M, ⟨hMsub, hMeval⟩, hMsdiff⟩

/-- Membership characterization of `propModelsOn φ declared`. -/
theorem mem_propModelsOn [DecidableEq V] {φ : Proposition V} {declared M : Finset V} :
    M ∈ propModelsOn φ declared ↔ M ⊆ declared ∧ φ.eval (tauOf M) = true := by
  simp [propModelsOn]

/-- `propModelCount φ` equals the cardinality of `propModelsOn φ (propVarsFinset φ)`. -/
theorem propModelCount_eq_card [DecidableEq V] (φ : Proposition V) :
    propModelCount φ = (propModelsOn φ (propVarsFinset φ)).card := rfl

/-- `propModelCountOn φ declared` equals the cardinality of `propModelsOn φ declared`. -/
theorem propModelCountOn_eq_card [DecidableEq V] (φ : Proposition V) (declared : Finset V) :
    propModelCountOn φ declared = (propModelsOn φ declared).card := rfl

/-- `projectedModelCount φ X` equals the cardinality of `projectedModelSet φ X`. -/
theorem projectedModelCount_eq_card [DecidableEq V] (φ : Proposition V) (X : Finset V) :
    projectedModelCount φ X = (projectedModelSet φ X).card := rfl

/-- Projecting away the empty variable set returns `propModelsOn φ (propVarsFinset φ)`. -/
theorem projectedModelSet_empty [DecidableEq V] (φ : Proposition V) :
    projectedModelSet φ ∅ = propModelsOn φ (propVarsFinset φ) := by
  simp [projectedModelSet, projectedModelSetOn]

/-- Membership characterization for `projectedModelSet φ X`. -/
theorem mem_projectedModelSet_iff [DecidableEq V] (φ : Proposition V) (X N : Finset V) :
    N ∈ projectedModelSet φ X ↔
      N ⊆ propVarsFinset φ \ X ∧ ∃ σ : V → Bool,
        (∀ v ∈ propVarsFinset φ \ X, σ v = tauOf N v) ∧ φ.eval σ = true :=
  mem_projectedModelSetOn_iff Finset.Subset.rfl

/-- Exact model counting over `declared` agrees with counting Boolean assignments
`σ : declared → Bool` satisfying `φ` (extended by `false` outside `declared`). -/
theorem propModelCountOn_eq_card_assignments [DecidableEq V] (φ : Proposition V)
    (declared : Finset V) :
    propModelCountOn φ declared =
      (Finset.univ.filter fun σ : declared → Bool =>
        φ.eval (fun v => if h : v ∈ declared then σ ⟨v, h⟩ else false) = true).card := by
  refine Finset.card_bij (fun M _ => fun v : declared => decide (v.1 ∈ M))
    (fun M hM => ?_) (fun M₁ h₁ M₂ h₂ h => ?_) (fun σ hσ => ?_)
  · simp only [propModelsOn, Finset.mem_filter, Finset.mem_powerset] at hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hEq : (fun v => if h : v ∈ declared then decide (v ∈ M) else false) = tauOf M := by
      funext v
      by_cases hv : v ∈ declared
      · simp [hv, tauOf]
      · have hvM : v ∉ M := fun hmem => hv (hM.1 hmem)
        simp [hv, hvM, tauOf]
    rw [hEq]
    exact hM.2
  · simp only [propModelsOn, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
    ext v
    by_cases hv : v ∈ declared
    · have hfv := congrFun h ⟨v, hv⟩
      simpa using hfv
    · exact ⟨fun hm => absurd (h₁.1 hm) hv, fun hm => absurd (h₂.1 hm) hv⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let M : Finset V := declared.filter fun v => if h : v ∈ declared then σ ⟨v, h⟩ = true else false
    refine ⟨M, ?_, ?_⟩
    · simp only [propModelsOn, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      have hEq : tauOf M = fun v => if h : v ∈ declared then σ ⟨v, h⟩ else false := by
        funext v
        by_cases hv : v ∈ declared
        · cases hσv : σ ⟨v, hv⟩ <;> simp [M, tauOf, hv, hσv]
        · simp [M, tauOf, hv]
      rw [hEq]
      exact hσ
    · funext ⟨v, hv⟩
      cases hσv : σ ⟨v, hv⟩ <;> simp [M, hv, hσv]

end PropositionalHelpers

/-! ### Disjunctive Answer Set Programs and Gelfond–Lifschitz Semantics -/

section ASP

variable {V : Type*}

/-- A disjunctive ASP rule
`a₁ ∨ … ∨ a_k ← b₁, …, b_m, not c₁, …, not c_n` (Section 2, Eq. (1)). -/
@[ext] structure Rule (V : Type*) where
  /-- Head atoms `Head(r) = {a₁, …, a_k}`. -/
  head : List V
  /-- Positive body atoms `Body(r)⁺ = {b₁, …, b_m}`. -/
  posBody : List V
  /-- Negative body atoms `Body(r)⁻ = {c₁, …, c_n}`. -/
  negBody : List V
  deriving DecidableEq, Repr

/-- All atom occurrences appearing in a rule `r`. -/
@[expose] def Rule.atoms (r : Rule V) : List V :=
  r.head ++ r.posBody ++ r.negBody

/-- An interpretation `M` satisfies rule `r` (`M ⊨ r`) iff
`(Head(r) ∪ Body(r)⁻) ∩ M ≠ ∅` or `Body(r)⁺ \ M ≠ ∅`. -/
@[expose] def Rule.Satisfies (M : Finset V) (r : Rule V) : Prop :=
  (∃ a ∈ r.head, a ∈ M) ∨ (∃ c ∈ r.negBody, c ∈ M) ∨ (∃ b ∈ r.posBody, b ∉ M)

/-- Implication form of rule satisfaction: if `Body(r)⁺ ⊆ M` and `Body(r)⁻ ∩ M = ∅`, then
`Head(r) ∩ M ≠ ∅`. -/
theorem Rule.satisfies_iff_imp (M : Finset V) (r : Rule V) :
    r.Satisfies M ↔
      ((∀ b ∈ r.posBody, b ∈ M) → (∀ c ∈ r.negBody, c ∉ M) → ∃ a ∈ r.head, a ∈ M) := by
  classical
  simp only [Rule.Satisfies]
  constructor
  · rintro (h | ⟨c, hc, hcM⟩ | ⟨b, hb, hbM⟩) hpos hneg
    · exact h
    · exact absurd hcM (hneg c hc)
    · exact absurd (hpos b hb) hbM
  · intro h
    by_cases hpos : ∀ b ∈ r.posBody, b ∈ M
    · by_cases hneg : ∀ c ∈ r.negBody, c ∉ M
      · exact Or.inl (h hpos hneg)
      · push Not at hneg
        exact Or.inr (Or.inl hneg)
    · push Not at hpos
      exact Or.inr (Or.inr hpos)

/-- A disjunctive answer set program `P` given by its finite list of rules. -/
@[ext] structure Program (V : Type*) where
  /-- The rules of the program `P`. -/
  rules : List (Rule V)
  deriving DecidableEq, Repr

namespace Program

/-- All atom occurrences across all rules of `P`. -/
@[expose] def rawAtoms (P : Program V) : List V :=
  P.rules.flatMap Rule.atoms

/-- Duplicate-free list of atoms `at(P)` in order of first occurrence. -/
@[expose] def atomList [DecidableEq V] (P : Program V) : List V :=
  Cslib.Complexity.selectDistinct P.rawAtoms (List.replicate P.rawAtoms.length true)

/-- The finite set of atoms `at(P)` occurring in `P`. -/
@[expose] def atoms [DecidableEq V] (P : Program V) : Finset V :=
  P.atomList.toFinset

/-- Membership in `P.atomList` coincides with occurring in some rule of `P`. -/
theorem mem_atomList [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.atomList ↔ ∃ r ∈ P.rules, x ∈ r.head ∨ x ∈ r.posBody ∨ x ∈ r.negBody := by
  simp only [atomList, Cslib.Complexity.mem_selectDistinct_replicate, rawAtoms, List.mem_flatMap,
    Rule.atoms, List.mem_append, or_assoc]

/-- `P.atomList` has no duplicate entries. -/
theorem nodup_atomList [DecidableEq V] (P : Program V) : P.atomList.Nodup :=
  Cslib.Complexity.nodup_selectDistinct _ _

/-- Membership in `P.atoms` coincides with occurring in some rule of `P`. -/
theorem mem_atoms [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.atoms ↔ ∃ r ∈ P.rules, x ∈ r.head ∨ x ∈ r.posBody ∨ x ∈ r.negBody := by
  rw [atoms, List.mem_toFinset, mem_atomList]

/-- A program is disjunctive if some rule has at least two distinct head atoms. -/
@[expose] def IsDisjunctive [DecidableEq V] (P : Program V) : Prop :=
  ∃ r ∈ P.rules, 2 ≤ r.head.toFinset.card

/-- A program is normal if every rule has at most one distinct head atom. -/
@[expose] def IsNormal [DecidableEq V] (P : Program V) : Prop :=
  ∀ r ∈ P.rules, r.head.toFinset.card ≤ 1

/-- An interpretation `M` is a model of `P` (`M ⊨ P`) iff `M` satisfies every rule in `P`. -/
@[expose] def IsModel (P : Program V) (M : Finset V) : Prop :=
  ∀ r ∈ P.rules, r.Satisfies M

/-- The Gelfond–Lifschitz reduct `P^M = { Head(r) ← Body(r)⁺ | r ∈ P, Body(r)⁻ ∩ M = ∅ }`. -/
@[expose] def reduct [DecidableEq V] (P : Program V) (M : Finset V) : Program V :=
  ⟨(P.rules.filter fun r => r.negBody.all fun c => decide (c ∉ M)).map
    fun r => ⟨r.head, r.posBody, []⟩⟩

/-- Semantic characterization of models of the Gelfond–Lifschitz reduct `P^M`. -/
theorem isModel_reduct_iff [DecidableEq V] (P : Program V) (M M' : Finset V) :
    (P.reduct M).IsModel M' ↔
      ∀ r ∈ P.rules, (∀ c ∈ r.negBody, c ∉ M) → (∀ b ∈ r.posBody, b ∈ M') →
        ∃ a ∈ r.head, a ∈ M' := by
  simp only [IsModel, reduct, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq, Rule.satisfies_iff_imp]
  constructor
  · intro h r hr hneg hpos
    exact h ⟨r.head, r.posBody, []⟩ ⟨r, ⟨hr, hneg⟩, rfl⟩ hpos fun _ hc => absurd hc List.not_mem_nil
  · rintro h _ ⟨r, ⟨hr, hneg⟩, rfl⟩ hpos _
    exact h r hr hneg hpos

/-- Every model of `P` models its own Gelfond–Lifschitz reduct `P^M`. -/
theorem isModel_reduct_self [DecidableEq V] {P : Program V} {M : Finset V} (hM : P.IsModel M) :
    (P.reduct M).IsModel M := by
  rw [isModel_reduct_iff]
  intro r hr hneg hpos
  exact (Rule.satisfies_iff_imp M r).mp (hM r hr) hpos hneg

/-- An interpretation `M ⊆ at(P)` is an answer set of `P` iff `M ⊨ P` and no proper subset
`M' ⊂ M` satisfies the Gelfond–Lifschitz reduct `P^M`. -/
@[expose] def IsAnswerSet [DecidableEq V] (P : Program V) (M : Finset V) : Prop :=
  M ⊆ P.atoms ∧ P.IsModel M ∧ ∀ M' : Finset V, M' ⊂ M → ¬ (P.reduct M).IsModel M'

/-- The finite set `AS(P)` of all answer sets of `P`. -/
@[expose] noncomputable def answerSets [DecidableEq V] (P : Program V) : Finset (Finset V) := by
  classical
  exact P.atoms.powerset.filter P.IsAnswerSet

/-- Membership in `P.answerSets` is equivalent to `P.IsAnswerSet M`. -/
theorem mem_answerSets [DecidableEq V] {P : Program V} {M : Finset V} :
    M ∈ P.answerSets ↔ P.IsAnswerSet M := by
  classical
  simp only [answerSets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-! ### Clark Completion (`Comp(P)`) -/

/-- Conjunction of the body literals of rule `r`. -/
@[expose] def ruleBodyProp (r : Rule V) : Proposition V :=
  bigAnd (r.posBody.map .atom ++ r.negBody.map fun c => propNot (.atom c))

/-- Disjunction of the head atoms of rule `r`. -/
@[expose] def ruleHeadProp (r : Rule V) : Proposition V :=
  bigOr (r.head.map .atom)

/-- Group 1 clauses of Clark completion: `¬a` for every atom `a ∈ at(P)` appearing in no rule head.
-/
@[expose] def clarkGroup1 [DecidableEq V] (P : Program V) : List (Proposition V) :=
  (P.atomList.filter fun a => !(P.rules.any fun r => decide (a ∈ r.head))).map
    fun a => propNot (.atom a)

/-- Group 2 implications of Clark completion: `Body(r) → Head(r)` for every rule `r ∈ P`. -/
@[expose] def clarkGroup2 (P : Program V) : List (Proposition V) :=
  P.rules.map fun r => .imp (ruleBodyProp r) (ruleHeadProp r)

/-- Group 3 implications of Clark completion: for every `a ∈ at(P)` occurring in some rule head,
`a → ⋁_{r : a ∈ Head(r)} (Body(r) ∧ ⋀_{x ∈ Head(r) \ {a}} ¬x)`. -/
@[expose] def clarkGroup3 [DecidableEq V] (P : Program V) : List (Proposition V) :=
  (P.atomList.filter fun a => P.rules.any fun r => decide (a ∈ r.head)).map fun a =>
    .imp (.atom a) <|
      bigOr <|
        (P.rules.filter fun r => decide (a ∈ r.head)).map fun r =>
          .and (ruleBodyProp r)
            (bigAnd ((r.head.filter fun x => decide (x ≠ a)).map fun x => propNot (.atom x)))

/-- The Clark completion `Comp(P)` of a disjunctive logic program `P` (Section 2, groups 1–3). -/
@[expose] def clarkCompletion [DecidableEq V] (P : Program V) : Proposition V :=
  .and (bigAnd P.clarkGroup1) (.and (bigAnd P.clarkGroup2) (bigAnd P.clarkGroup3))

/-- Evaluation of `ruleBodyProp r` under `σ`. -/
theorem eval_ruleBodyProp_eq_true_iff (σ : V → Bool) (r : Rule V) :
    (ruleBodyProp r).eval σ = true ↔
      (∀ b ∈ r.posBody, σ b = true) ∧ (∀ c ∈ r.negBody, σ c = false) := by
  simp only [ruleBodyProp, eval_bigAnd_eq_true_iff, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨fun b hb => ?_, fun c hc => ?_⟩
    · simpa using h (.atom b) (Or.inl ⟨b, hb, rfl⟩)
    · simpa using h (propNot (.atom c)) (Or.inr ⟨c, hc, rfl⟩)
  · rintro ⟨hpos, hneg⟩ φ (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩)
    · simpa using hpos b hb
    · simpa using hneg c hc

/-- Evaluation of `ruleHeadProp r` under `σ`. -/
theorem eval_ruleHeadProp_eq_true_iff (σ : V → Bool) (r : Rule V) :
    (ruleHeadProp r).eval σ = true ↔ ∃ a ∈ r.head, σ a = true := by
  simp [ruleHeadProp, eval_bigOr_eq_true_iff]

/-- Group 2 of Clark completion holds under `τ_M` iff `M` is a model of `P`. -/
theorem eval_clarkGroup2_tauOf_iff [DecidableEq V] (P : Program V) (M : Finset V) :
    (bigAnd P.clarkGroup2).eval (tauOf M) = true ↔ P.IsModel M := by
  simp only [clarkGroup2, eval_bigAnd_eq_true_iff, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Proposition.eval_imp_bool, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, IsModel, Rule.satisfies_iff_imp]
  constructor
  · intro h r hr hpos hneg
    have himp := h r hr
    rcases himp with hbf | hh
    · exfalso
      apply hbf
      rw [eval_ruleBodyProp_eq_true_iff]
      exact ⟨fun b hb => (tauOf_eq_true_iff M b).mpr (hpos b hb),
        fun c hc => (tauOf_eq_false_iff M c).mpr (hneg c hc)⟩
    · rw [eval_ruleHeadProp_eq_true_iff] at hh
      rcases hh with ⟨a, ha, haM⟩
      exact ⟨a, ha, (tauOf_eq_true_iff M a).mp haM⟩
  · intro h r hr
    by_cases hbody : (ruleBodyProp r).eval (tauOf M) = true
    · right
      rw [eval_ruleBodyProp_eq_true_iff] at hbody
      obtain ⟨a, ha, haM⟩ := h r hr
        (fun b hb => (tauOf_eq_true_iff M b).mp (hbody.1 b hb))
        (fun c hc => (tauOf_eq_false_iff M c).mp (hbody.2 c hc))
      rw [eval_ruleHeadProp_eq_true_iff]
      exact ⟨a, ha, (tauOf_eq_true_iff M a).mpr haM⟩
    · exact Or.inl hbody

/-- Exact semantic characterization of `τ_M ⊨ Comp(P)` for `M ⊆ at(P)`. -/
theorem eval_clarkCompletion_tauOf_iff [DecidableEq V] (P : Program V) {M : Finset V}
    (hsub : M ⊆ P.atoms) :
    P.clarkCompletion.eval (tauOf M) = true ↔
      P.IsModel M ∧
        ∀ a ∈ M, ∃ r ∈ P.rules, a ∈ r.head ∧
          (∀ b ∈ r.posBody, b ∈ M) ∧ (∀ c ∈ r.negBody, c ∉ M) ∧
          (∀ x ∈ r.head, x ≠ a → x ∉ M) := by
  simp only [clarkCompletion, Proposition.eval_and_bool, Bool.and_eq_true,
    eval_clarkGroup2_tauOf_iff]
  constructor
  · rintro ⟨hg1, hmod, hg3⟩
    refine ⟨hmod, fun a haM => ?_⟩
    have haAt : a ∈ P.atomList := List.mem_toFinset.mp (hsub haM)
    have hhead : ∃ r ∈ P.rules, a ∈ r.head := by
      by_contra hno
      have hmem1 : propNot (.atom a) ∈ P.clarkGroup1 := by
        simp only [clarkGroup1, List.mem_map, List.mem_filter, Bool.not_eq_true',
          List.any_eq_false, decide_eq_true_eq]
        exact ⟨a, ⟨haAt, fun r hr => fun h => hno ⟨r, hr, h⟩⟩, rfl⟩
      have hfalse := (eval_bigAnd_eq_true_iff (tauOf M) P.clarkGroup1).mp hg1 _ hmem1
      simp [tauOf, haM] at hfalse
    have hmem3 :
        Proposition.imp (.atom a)
          (bigOr ((P.rules.filter fun r => decide (a ∈ r.head)).map fun r =>
            .and (ruleBodyProp r)
              (bigAnd ((r.head.filter fun x => decide (x ≠ a)).map fun x =>
                propNot (.atom x))))) ∈ P.clarkGroup3 := by
      simp only [clarkGroup3, List.mem_map, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
      exact ⟨a, ⟨haAt, hhead⟩, rfl⟩
    have himp := (eval_bigAnd_eq_true_iff (tauOf M) P.clarkGroup3).mp hg3 _ hmem3
    simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool,
      (tauOf_eq_true_iff M a).mpr haM, Bool.not_true, Bool.false_or,
      eval_bigOr_eq_true_iff, List.mem_map, List.mem_filter, decide_eq_true_eq] at himp
    obtain ⟨_, ⟨r, ⟨hr, har⟩, rfl⟩, hrEval⟩ := himp
    simp only [Proposition.eval_and_bool, Bool.and_eq_true, eval_ruleBodyProp_eq_true_iff,
      eval_bigAnd_eq_true_iff, List.mem_map, List.mem_filter, decide_eq_true_eq] at hrEval
    refine ⟨r, hr, har,
      fun b hb => (tauOf_eq_true_iff M b).mp (hrEval.1.1 b hb),
      fun c hc => (tauOf_eq_false_iff M c).mp (hrEval.1.2 c hc),
      fun x hxr hxa => ?_⟩
    have hx := hrEval.2 (propNot (.atom x)) ⟨x, ⟨hxr, hxa⟩, rfl⟩
    simpa [tauOf] using hx
  · rintro ⟨hmod, hsup⟩
    refine ⟨?_, hmod, ?_⟩
    · rw [eval_bigAnd_eq_true_iff]
      intro φ hφ
      simp only [clarkGroup1, List.mem_map, List.mem_filter, Bool.not_eq_true',
        List.any_eq_false, decide_eq_true_eq] at hφ
      obtain ⟨a, ⟨_, hno⟩, rfl⟩ := hφ
      simp only [eval_propNot, Proposition.eval_atom_bool, Bool.not_eq_true', tauOf_eq_false_iff]
      intro haM
      obtain ⟨r, hr, har, -⟩ := hsup a haM
      exact hno r hr har
    · rw [eval_bigAnd_eq_true_iff]
      intro φ hφ
      simp only [clarkGroup3, List.mem_map, List.mem_filter, List.any_eq_true,
        decide_eq_true_eq] at hφ
      obtain ⟨a, ⟨_, _⟩, rfl⟩ := hφ
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.or_eq_true,
        Bool.not_eq_true', tauOf_eq_false_iff]
      by_cases haM : a ∈ M
      · right
        obtain ⟨r, hr, har, hpos, hneg, hoth⟩ := hsup a haM
        rw [eval_bigOr_eq_true_iff]
        refine ⟨_, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true har⟩, rfl⟩, ?_⟩
        simp only [Proposition.eval_and_bool, Bool.and_eq_true, eval_ruleBodyProp_eq_true_iff,
          eval_bigAnd_eq_true_iff, List.mem_map, List.mem_filter, decide_eq_true_eq]
        refine ⟨⟨fun b hb => (tauOf_eq_true_iff M b).mpr (hpos b hb),
          fun c hc => (tauOf_eq_false_iff M c).mpr (hneg c hc)⟩, ?_⟩
        rintro _ ⟨x, ⟨hxr, hxa⟩, rfl⟩
        simp [tauOf, hoth x hxr hxa]
      · exact Or.inl haM

/-- Every model of `Comp(P)` is a model of `P`. -/
theorem isModel_of_eval_clarkCompletion [DecidableEq V] {P : Program V} {M : Finset V}
    (hcomp : P.clarkCompletion.eval (tauOf M) = true) : P.IsModel M := by
  simp only [clarkCompletion, Proposition.eval_and_bool, Bool.and_eq_true,
    eval_clarkGroup2_tauOf_iff] at hcomp
  exact hcomp.2.1

/-- The set of variables occurring in `Comp(P)` is exactly `at(P)`. -/
theorem propVarsFinset_clarkCompletion [DecidableEq V] (P : Program V) :
    propVarsFinset P.clarkCompletion = P.atoms := by
  ext a
  simp only [propVarsFinset, List.mem_toFinset, clarkCompletion, propVars, List.mem_append,
    mem_propVars_bigAnd, atoms]
  constructor
  · rintro (⟨φ, hφ, ha⟩ | ⟨φ, hφ, ha⟩ | ⟨φ, hφ, ha⟩)
    · simp only [clarkGroup1, List.mem_map, List.mem_filter] at hφ
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hφ
      simp only [propVars_propNot, propVars, List.mem_singleton] at ha
      exact ha ▸ hx
    · simp only [clarkGroup2, List.mem_map] at hφ
      obtain ⟨r, hr, rfl⟩ := hφ
      simp only [propVars, List.mem_append, ruleBodyProp, ruleHeadProp, mem_propVars_bigAnd,
        mem_propVars_bigOr, List.mem_map] at ha
      rw [mem_atomList]
      rcases ha with ⟨_, (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩), hmem⟩ | ⟨_, ⟨h, hh, rfl⟩, hmem⟩
      · simp only [propVars, List.mem_singleton] at hmem
        exact ⟨r, hr, Or.inr (Or.inl (hmem ▸ hb))⟩
      · simp only [propVars_propNot, propVars, List.mem_singleton] at hmem
        exact ⟨r, hr, Or.inr (Or.inr (hmem ▸ hc))⟩
      · simp only [propVars, List.mem_singleton] at hmem
        exact ⟨r, hr, Or.inl (hmem ▸ hh)⟩
    · simp only [clarkGroup3, List.mem_map, List.mem_filter] at hφ
      obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hφ
      simp only [propVars, List.mem_append, List.mem_singleton, mem_propVars_bigOr,
        List.mem_map, List.mem_filter] at ha
      rcases ha with rfl | ⟨_, ⟨r, ⟨hr, _⟩, rfl⟩, ha⟩
      · exact hx
      · simp only [propVars, List.mem_append, ruleBodyProp, mem_propVars_bigAnd,
          List.mem_map, List.mem_filter] at ha
        rw [mem_atomList]
        rcases ha with ⟨_, (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩), hmem⟩ | ⟨_, ⟨h, ⟨hh, _⟩, rfl⟩, hmem⟩
        · simp only [propVars, List.mem_singleton] at hmem
          exact ⟨r, hr, Or.inr (Or.inl (hmem ▸ hb))⟩
        · simp only [propVars_propNot, propVars, List.mem_singleton] at hmem
          exact ⟨r, hr, Or.inr (Or.inr (hmem ▸ hc))⟩
        · simp only [propVars_propNot, propVars, List.mem_singleton] at hmem
          exact ⟨r, hr, Or.inl (hmem ▸ hh)⟩
  · intro ha
    by_cases hhead : P.rules.any (fun r => decide (a ∈ r.head)) = true
    · right; right
      refine ⟨Proposition.imp (.atom a)
        (bigOr ((P.rules.filter fun r => decide (a ∈ r.head)).map fun r =>
          .and (ruleBodyProp r)
            (bigAnd ((r.head.filter fun x => decide (x ≠ a)).map fun x => propNot (.atom x))))),
        ?_, by simp [propVars]⟩
      simp only [clarkGroup3, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨ha, hhead⟩, rfl⟩
    · left
      refine ⟨propNot (.atom a), ?_, by simp [propVars]⟩
      simp only [clarkGroup1, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨ha, by simp [hhead]⟩, rfl⟩

/-! ### Positive Dependency Graph (`DG(P)`), Loops, Loop Atoms (`LA(P)`), and Tightness -/

/-- The positive dependency graph `DG(P)` of `P`: there is a directed edge `y → x` iff some rule
`r ∈ P` has `y ∈ Head(r)` and `x ∈ Body(r)⁺` (Section 2). -/
@[expose] def depGraph (P : Program V) : Digraph V where
  Adj y x := ∃ r ∈ P.rules, y ∈ r.head ∧ x ∈ r.posBody

/-- A set of atoms `L ⊆ at(P)` is a loop in `P` iff `L` is nonempty and between any two atoms
`x, y ∈ L` there is a nonempty directed path in `DG(P)` staying within `L`. -/
@[expose] def IsLoop [DecidableEq V] (P : Program V) (L : Finset V) : Prop :=
  L.Nonempty ∧ L ⊆ P.atoms ∧
    ∀ x ∈ L, ∀ y ∈ L, Relation.TransGen (fun u v => u ∈ L ∧ v ∈ L ∧ P.depGraph.Adj u v) x y

/-- An atom `x` is a loop atom of `P` (`x ∈ LA(P)`) iff `x` belongs to some loop of `P`. -/
@[expose] def IsLoopAtom [DecidableEq V] (P : Program V) (x : V) : Prop :=
  ∃ L : Finset V, P.IsLoop L ∧ x ∈ L

/-- A program `P` is tight iff it has no loop. -/
@[expose] def IsTight [DecidableEq V] (P : Program V) : Prop :=
  ∀ L : Finset V, ¬ P.IsLoop L

/-- Boolean adjacency predicate for `DG(P)`. -/
@[expose] def adjBool [DecidableEq V] (P : Program V) (y x : V) : Bool :=
  P.rules.any fun r => decide (y ∈ r.head) && decide (x ∈ r.posBody)

/-- `P.adjBool y x = true` iff `P.depGraph.Adj y x`. -/
theorem adjBool_eq_true_iff [DecidableEq V] (P : Program V) (y x : V) :
    P.adjBool y x = true ↔ P.depGraph.Adj y x := by
  simp [adjBool, depGraph]

/-- Initial 1-step reachability bitvector from `start` along `vs`. -/
@[expose] def initReached [DecidableEq V] (P : Program V) (vs : List V) (start : V) : List Bool :=
  vs.map fun y => P.adjBool start y

@[simp] theorem length_initReached [DecidableEq V] (P : Program V) (vs : List V) (start : V) :
    (P.initReached vs start).length = vs.length := by
  simp [initReached]

/-- Indexing into `P.initReached vs start` reads single-step adjacency in `DG(P)`. -/
theorem getElem_initReached [DecidableEq V] (P : Program V) (vs : List V) (start : V)
    (j : ℕ) (hj : j < vs.length) :
    (P.initReached vs start)[j]'(by rw [length_initReached]; exact hj) = P.adjBool start vs[j] := by
  simp [initReached]

/-- Single transitive-closure relaxation step on a reachability bitvector indexed by `vs`. -/
@[expose] def stepReached [DecidableEq V] (P : Program V) (vs : List V) (reached : List Bool) :
    List Bool :=
  (vs.zip reached).map fun q =>
    q.2 || ((vs.zip reached).any fun p => p.2 && P.adjBool p.1 q.1)

/-- One relaxation step preserves the length of a reachability bitvector of length `vs.length`. -/
theorem length_stepReached [DecidableEq V] (P : Program V) (vs : List V)
    (reached : List Bool) (hlen : reached.length = vs.length) :
    (P.stepReached vs reached).length = vs.length := by
  simp [stepReached, hlen]

/-- Indexing into `P.stepReached vs reached` at position `j`. -/
theorem getElem_stepReached_eq_true_iff [DecidableEq V] (P : Program V) (vs : List V)
    (reached : List Bool) (hlen : reached.length = vs.length) (j : ℕ) (hj : j < vs.length) :
    (P.stepReached vs reached)[j]'(by rw [length_stepReached P vs reached hlen]; exact hj) = true ↔
      reached[j]'(by omega) = true ∨
        ∃ (i : ℕ) (hi : i < vs.length),
          reached[i]'(by omega) = true ∧ P.depGraph.Adj vs[i] vs[j] := by
  simp only [stepReached, List.getElem_map, List.getElem_zip, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, adjBool_eq_true_iff]
  constructor
  · rintro (hprev | ⟨⟨w, bw⟩, hwmem, hbw, hadj⟩)
    · exact Or.inl hprev
    · right
      rw [List.mem_iff_getElem] at hwmem
      obtain ⟨i, hi, heq⟩ := hwmem
      have hi' : i < vs.length := by
        rw [List.length_zip, hlen, min_self] at hi
        exact hi
      simp only [List.getElem_zip, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨i, hi', hbw, hadj⟩
  · rintro (hprev | ⟨i, hi, hri, hadj⟩)
    · exact Or.inl hprev
    · right
      have hiz : i < (vs.zip reached).length := by simp [hlen, hi]
      exact ⟨(vs.zip reached)[i], List.getElem_mem hiz, by simp [hri], by simp [hadj]⟩

/-- Iterated reachability bitvector from `start` after `vs.length` relaxation steps. -/
@[expose] def reachAfter [DecidableEq V] (P : Program V) (vs : List V) (start : V) : List Bool :=
  vs.foldl (fun acc _ => P.stepReached vs acc) (P.initReached vs start)

/-- Computable Boolean decision procedure for loop-atom membership `x ∈ LA(P)`. -/
@[expose] def isLoopAtomBool [DecidableEq V] (P : Program V) (x : V) : Bool :=
  let vs := P.atomList
  (vs.zip (P.reachAfter vs x)).any fun p => decide (p.1 = x) && p.2

/-- Characterization of `P.isLoopAtomBool x = true` via the zipped reachability list. -/
theorem isLoopAtomBool_eq_true_iff_zip [DecidableEq V] (P : Program V) (x : V) :
    P.isLoopAtomBool x = true ↔
      ∃ p ∈ P.atomList.zip (P.reachAfter P.atomList x), p.1 = x ∧ p.2 = true := by
  simp [isLoopAtomBool]

/-- Duplicate-free list of loop atoms of `P`. -/
@[expose] def loopAtomList [DecidableEq V] (P : Program V) : List V :=
  P.atomList.filter P.isLoopAtomBool

/-- Membership in `P.loopAtomList` via `P.atomList` and `P.isLoopAtomBool`. -/
theorem mem_loopAtomList_iff_filter [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.loopAtomList ↔ x ∈ P.atomList ∧ P.isLoopAtomBool x = true := by
  simp [loopAtomList]

/-- `P.loopAtomList` has no duplicate entries. -/
theorem nodup_loopAtomList [DecidableEq V] (P : Program V) : P.loopAtomList.Nodup :=
  P.nodup_atomList.filter _

/-- The finite set `LA(P)` of all loop atoms of `P`. -/
@[expose] def loopAtoms [DecidableEq V] (P : Program V) : Finset V :=
  P.loopAtomList.toFinset

/-- Membership in `P.loopAtoms` coincides with membership in `P.loopAtomList`. -/
theorem mem_loopAtoms_iff_mem_loopAtomList [DecidableEq V] {P : Program V} {x : V} :
    x ∈ P.loopAtoms ↔ x ∈ P.loopAtomList :=
  List.mem_toFinset

/-- Every loop atom belongs to `at(P)`. -/
theorem loopAtoms_subset_atoms [DecidableEq V] (P : Program V) : P.loopAtoms ⊆ P.atoms := by
  intro x hx
  exact List.mem_toFinset.mpr (mem_loopAtomList_iff_filter.mp (List.mem_toFinset.mp hx)).1

/-! ### Justification and Minimality-Check CNFs (Section 3.1) -/

/-- An atom `x ∈ M` is justified in `M` iff every submodel `M' ⊆ M` of the reduct `P^M` contains
`x` (Section 3.1). -/
@[expose] def IsJustified [DecidableEq V] (P : Program V) (M : Finset V) (x : V) : Prop :=
  x ∈ M ∧ ∀ M' : Finset V, M' ⊆ M → (P.reduct M).IsModel M' → x ∈ M'

/-- An atom `x ∈ M` is not justified in `M` iff there exists a proper subset `M' ⊂ M` satisfying
`P^M` with `x ∉ M'` (Section 3.1). -/
@[expose] def IsNotJustified [DecidableEq V] (P : Program V) (M : Finset V) (x : V) : Prop :=
  x ∈ M ∧ ∃ M' : Finset V, M' ⊂ M ∧ (P.reduct M).IsModel M' ∧ x ∉ M'

/-- For `x ∈ M`, `IsNotJustified` is the negation of `IsJustified`. -/
theorem isNotJustified_iff_not_isJustified [DecidableEq V] {P : Program V} {M : Finset V} {x : V}
    (hx : x ∈ M) : P.IsNotJustified M x ↔ ¬ P.IsJustified M x := by
  simp only [IsNotJustified, IsJustified, hx, true_and, not_forall]
  constructor
  · rintro ⟨M', hss, hmod, hx'⟩
    exact ⟨M', hss.subset, hmod, hx'⟩
  · rintro ⟨M', hsub, hmod, hx'⟩
    refine ⟨M', Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hx' (heq ▸ hx)⟩, hmod, hx'⟩

/-- `M ⊆ at(P)` is an answer set of `P` iff `M ⊨ P` and every atom in `M` is justified in `M`. -/
theorem isAnswerSet_iff_forall_isJustified [DecidableEq V] {P : Program V} {M : Finset V} :
    P.IsAnswerSet M ↔ M ⊆ P.atoms ∧ P.IsModel M ∧ ∀ x ∈ M, P.IsJustified M x := by
  simp only [IsAnswerSet, IsJustified]
  constructor
  · rintro ⟨hsub, hmod, hmin⟩
    refine ⟨hsub, hmod, fun x hx => ⟨hx, fun M' hM'sub hM'mod => ?_⟩⟩
    by_contra hx'
    exact hmin M' (Finset.ssubset_iff_subset_ne.mpr ⟨hM'sub, fun heq => hx' (heq ▸ hx)⟩) hM'mod
  · rintro ⟨hsub, hmod, hjust⟩
    refine ⟨hsub, hmod, fun M' hss hM'mod => ?_⟩
    obtain ⟨x, hxM, hxM'⟩ := Finset.exists_of_ssubset hss
    exact hxM' ((hjust x hxM).2 M' hss.subset hM'mod)

/-- CNF encoding of the Gelfond–Lifschitz reduct `P^M` as implication clauses
`⋁_{b ∈ Body(r)⁺} ¬b ∨ ⋁_{a ∈ Head(r)} a`. -/
@[expose] def reductCNF [DecidableEq V] (P : Program V) (M : Finset V) : CNF V :=
  (P.reduct M).rules.map fun r =>
    (r.posBody.map fun b => (b, false)) ++ (r.head.map fun a => (a, true))

/-- Evaluating `P.reductCNF M` under `σ` agrees with `P^M` satisfaction of the induced subset of
`at(P)`. -/
theorem eval_reductCNF_iff [DecidableEq V] (P : Program V) (M : Finset V) (σ : V → Bool) :
    (P.reductCNF M).eval σ = true ↔
      (P.reduct M).IsModel (P.atoms.filter fun v => σ v = true) := by
  rw [isModel_reduct_iff]
  simp only [reductCNF, CNF.eval_map_eq_true_iff, Clause.eval_eq_true_iff, List.mem_append,
    List.mem_map]
  constructor
  · intro h r hr hneg hpos
    have hmem : (⟨r.head, r.posBody, []⟩ : Rule V) ∈ (P.reduct M).rules := by
      simp only [reduct, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
      exact ⟨r, ⟨hr, hneg⟩, rfl⟩
    obtain ⟨l, (⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩), hl⟩ := h _ hmem
    · exfalso
      have hbt := (Finset.mem_filter.mp (hpos b hb)).2
      simp [hbt] at hl
    · exact ⟨a, ha, Finset.mem_filter.mpr ⟨mem_atoms.mpr ⟨r, hr, Or.inl ha⟩, hl⟩⟩
  · intro h r' hmem
    simp only [reduct, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hmem
    obtain ⟨r, ⟨hr, hneg⟩, rfl⟩ := hmem
    by_cases hpos : ∀ b ∈ r.posBody, σ b = true
    · obtain ⟨a, ha, haM⟩ := h r hr hneg fun b hb =>
        Finset.mem_filter.mpr ⟨mem_atoms.mpr ⟨r, hr, Or.inr (Or.inl hb)⟩, hpos b hb⟩
      exact ⟨(a, true), Or.inr ⟨a, ha, rfl⟩, (Finset.mem_filter.mp haM).2⟩
    · push Not at hpos
      obtain ⟨b, hb, hbf⟩ := hpos
      exact ⟨(b, false), Or.inl ⟨b, hb, rfl⟩, Bool.eq_false_iff.mpr hbf⟩

/-- The all-atom justification check formula (Proposition 1):
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋁_{x ∈ τ_M⁺} ¬x`. -/
@[expose] def allAtomCheckCNF [DecidableEq V] (P : Program V) (M : Finset V) : CNF V :=
  P.reductCNF M ++
    ((P.atomList.filter fun x => decide (x ∉ M)).map fun x => [(x, false)]) ++
    [(P.atomList.filter fun x => decide (x ∈ M)).map fun x => (x, false)]

/-- Semantic evaluation of `P.allAtomCheckCNF M`. -/
theorem eval_allAtomCheckCNF_eq_true_iff [DecidableEq V] (P : Program V) (M : Finset V)
    (σ : V → Bool) :
    (P.allAtomCheckCNF M).eval σ = true ↔
      (P.reduct M).IsModel (P.atoms.filter fun v => σ v = true) ∧
      (∀ x ∈ P.atomList, x ∉ M → σ x = false) ∧
      (∃ x ∈ P.atomList, x ∈ M ∧ σ x = false) := by
  simp only [allAtomCheckCNF, CNF.eval_append, Bool.and_eq_true, eval_reductCNF_iff,
    CNF.eval_map_eq_true_iff, List.mem_filter, decide_eq_true_eq, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff, CNF.eval_cons, CNF.eval_nil,
    Bool.and_true, Clause.eval_eq_true_iff, List.mem_map, and_imp, and_assoc]
  constructor
  · rintro ⟨hmod, hneg, _, ⟨x, hxAt, hxM, rfl⟩, hxf⟩
    exact ⟨hmod, hneg, x, hxAt, hxM, hxf⟩
  · rintro ⟨hmod, hneg, x, hxAt, hxM, hxf⟩
    exact ⟨hmod, hneg, (x, false), ⟨x, hxAt, hxM, rfl⟩, hxf⟩

/-- The loop-atom justification check formula (Proposition 2, Lemma 1):
`P^M ∧ ⋀_{x ∈ τ_M⁻} ¬x ∧ ⋀_{x ∈ τ_M⁺ \ LA(P)} x ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x`. -/
@[expose] def loopAtomCheckCNF [DecidableEq V] (P : Program V) (M : Finset V) : CNF V :=
  P.reductCNF M ++
    ((P.atomList.filter fun x => decide (x ∉ M)).map fun x => [(x, false)]) ++
    ((P.atomList.filter fun x => decide (x ∈ M) && !P.isLoopAtomBool x).map fun x => [(x, true)]) ++
    [(P.atomList.filter fun x => decide (x ∈ M) && P.isLoopAtomBool x).map fun x => (x, false)]

/-- Semantic evaluation of `P.loopAtomCheckCNF M`. -/
theorem eval_loopAtomCheckCNF_eq_true_iff [DecidableEq V] (P : Program V) (M : Finset V)
    (σ : V → Bool) :
    (P.loopAtomCheckCNF M).eval σ = true ↔
      (P.reduct M).IsModel (P.atoms.filter fun v => σ v = true) ∧
      (∀ x ∈ P.atomList, x ∉ M → σ x = false) ∧
      (∀ x ∈ P.atomList, x ∈ M → P.isLoopAtomBool x = false → σ x = true) ∧
      (∃ x ∈ P.atomList, x ∈ M ∧ P.isLoopAtomBool x = true ∧ σ x = false) := by
  simp only [loopAtomCheckCNF, CNF.eval_append, Bool.and_eq_true, eval_reductCNF_iff,
    CNF.eval_map_eq_true_iff, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Clause.eval_cons, Clause.eval_nil, Bool.or_false,
    Literal.eval_eq_true_iff, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Clause.eval_eq_true_iff, List.mem_map, and_imp, and_assoc]
  constructor
  · rintro ⟨hmod, hneg, hnonloop, _, ⟨x, hxAt, hxM, hxLA, rfl⟩, hxf⟩
    exact ⟨hmod, hneg, hnonloop, x, hxAt, hxM, hxLA, hxf⟩
  · rintro ⟨hmod, hneg, hnonloop, x, hxAt, hxM, hxLA, hxf⟩
    exact ⟨hmod, hneg, hnonloop, (x, false), ⟨x, hxAt, hxM, hxLA, rfl⟩, hxf⟩

/-! ### Disjunctive Copy Operation (`Copy(P)`) and Surplus Formula (`φ₁`, `φ₂`) -/

/-- Variable space for the copy operation `Copy(P)`: original atoms `x` and fresh copy atoms
`x'`. -/
inductive CopyVar (V : Type*) where
  /-- An original program atom `x ∈ at(P)`. -/
  | orig (x : V)
  /-- The fresh copy variable `x'` of a loop atom `x ∈ LA(P)`. -/
  | copy (x : V)
  deriving DecidableEq, Repr

/-- The variable substitution `ψ(x)` from Section 3.2: `x'` if `x ∈ LA(P)` and `x` otherwise. -/
@[expose] def psiVar [DecidableEq V] (P : Program V) (x : V) : CopyVar V :=
  if x ∈ P.loopAtomList then .copy x else .orig x

@[simp] theorem psiVar_of_mem [DecidableEq V] {P : Program V} {x : V} (hx : x ∈ P.loopAtomList) :
    P.psiVar x = .copy x := by
  simp [psiVar, hx]

@[simp] theorem psiVar_of_notMem [DecidableEq V] {P : Program V} {x : V}
    (hx : x ∉ P.loopAtomList) : P.psiVar x = .orig x := by
  simp [psiVar, hx]

/-- Type 1 implications of `Copy(P)`: `x' → x` for each loop atom `x ∈ LA(P)`. -/
@[expose] def copyType1 [DecidableEq V] (P : Program V) : CNF (CopyVar V) :=
  P.loopAtomList.map fun x => [(.copy x, false), (.orig x, true)]

/-- Type 2 implications of `Copy(P)`: for each rule `r ∈ P` with `Head(r) ∩ LA(P) ≠ ∅`,
`⋀_{b ∈ Body(r)⁺} ψ(b) ∧ ⋀_{c ∈ Body(r)⁻} ¬c → ⋁_{a ∈ Head(r)} ψ(a)`. -/
@[expose] def copyType2 [DecidableEq V] (P : Program V) : CNF (CopyVar V) :=
  (P.rules.filter fun r => r.head.any fun a => decide (a ∈ P.loopAtomList)).map fun r =>
    (r.posBody.map fun b => (P.psiVar b, false)) ++
      (r.negBody.map fun c => (.orig c, true)) ++
      (r.head.map fun a => (P.psiVar a, true))

/-- The copy formula `Copy(P)` (Section 3.2, types 1 and 2). -/
@[expose] def copyCNF [DecidableEq V] (P : Program V) : CNF (CopyVar V) :=
  P.copyType1 ++ P.copyType2

/-- When `P.loopAtomList = []`, `P.copyCNF` is empty. -/
theorem copyCNF_eq_nil_of_loopAtomList_nil [DecidableEq V] {P : Program V}
    (h : P.loopAtomList = []) : P.copyCNF = [] := by
  simp [copyCNF, copyType1, copyType2, h]

/-- Every variable occurring in `P.copyCNF` is either `.orig x` with `x ∈ P.atoms` or `.copy x`
with `x ∈ P.loopAtoms`. -/
theorem mem_vars_copyCNF [DecidableEq V] {P : Program V} {v : CopyVar V}
    (hv : v ∈ P.copyCNF.vars) :
    (∃ x ∈ P.atoms, v = .orig x) ∨ (∃ x ∈ P.loopAtoms, v = .copy x) := by
  rw [CNF.mem_vars] at hv
  obtain ⟨c, hc, b, hvb⟩ := hv
  simp only [copyCNF, List.mem_append] at hc
  rcases hc with hc1 | hc2
  · simp only [copyType1, List.mem_map] at hc1
    obtain ⟨x, hx, rfl⟩ := hc1
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hvb
    rcases hvb with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    · exact Or.inl ⟨x, P.loopAtoms_subset_atoms (List.mem_toFinset.mpr hx), rfl⟩
  · simp only [copyType2, List.mem_map, List.mem_filter] at hc2
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hc2
    simp only [List.mem_append, List.mem_map, Prod.mk.injEq] at hvb
    rcases hvb with (⟨b', hb', rfl, _⟩ | ⟨c', hc', rfl, _⟩) | ⟨a', ha', rfl, _⟩
    · simp only [psiVar]
      split_ifs with hloop
      · exact Or.inr ⟨b', List.mem_toFinset.mpr hloop, rfl⟩
      · exact Or.inl ⟨b', mem_atoms.mpr ⟨r, hr, Or.inr (Or.inl hb')⟩, rfl⟩
    · exact Or.inl ⟨c', mem_atoms.mpr ⟨r, hr, Or.inr (Or.inr hc')⟩, rfl⟩
    · simp only [psiVar]
      split_ifs with hloop
      · exact Or.inr ⟨a', List.mem_toFinset.mpr hloop, rfl⟩
      · exact Or.inl ⟨a', mem_atoms.mpr ⟨r, hr, Or.inl ha'⟩, rfl⟩

/-- Semantic evaluation of `P.copyCNF` split into Type 1 and Type 2 clauses. -/
theorem eval_copyCNF_eq_true_iff [DecidableEq V] (P : Program V) (σ : CopyVar V → Bool) :
    P.copyCNF.eval σ = true ↔
      (∀ x ∈ P.loopAtomList, σ (.copy x) = true → σ (.orig x) = true) ∧
      (∀ r ∈ P.rules, (∃ a ∈ r.head, a ∈ P.loopAtomList) →
        (∀ b ∈ r.posBody, σ (P.psiVar b) = true) →
        (∀ c ∈ r.negBody, σ (.orig c) = false) →
        ∃ a ∈ r.head, σ (P.psiVar a) = true) := by
  simp only [copyCNF, CNF.eval_append, Bool.and_eq_true, copyType1, copyType2,
    CNF.eval_map_eq_true_iff, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ht1, ht2⟩
    refine ⟨fun x hx hxTrue => ?_, fun r hr hhead hpos hneg => ?_⟩
    · have hcl := ht1 x hx
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
        Literal.eval_eq_true_iff, hxTrue, Bool.true_eq_false, false_or] at hcl
      exact hcl
    · have hcl := ht2 r ⟨hr, hhead⟩
      rw [Clause.eval_eq_true_iff] at hcl
      obtain ⟨l, hl, hlTrue⟩ := hcl
      simp only [List.mem_append, List.mem_map] at hl
      rcases hl with (⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨a, ha, rfl⟩
      · exfalso
        have hbt := hpos b hb
        rw [hbt] at hlTrue
        exact Bool.noConfusion hlTrue
      · exfalso
        have hcf := hneg c hc
        rw [hcf] at hlTrue
        exact Bool.noConfusion hlTrue
      · exact ⟨a, ha, hlTrue⟩
  · rintro ⟨ht1, ht2⟩
    constructor
    · intro x hx
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_true,
        Literal.eval_eq_true_iff]
      cases hxc : σ (.copy x)
      · exact Or.inl rfl
      · exact Or.inr (ht1 x hx hxc)
    · rintro r ⟨hr, hhead⟩
      rw [Clause.eval_eq_true_iff]
      by_cases hneg : ∀ c ∈ r.negBody, σ (.orig c) = false
      · by_cases hpos : ∀ b ∈ r.posBody, σ (P.psiVar b) = true
        · obtain ⟨a, ha, haTrue⟩ := ht2 r hr hhead hpos hneg
          exact ⟨(P.psiVar a, true), List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩),
            haTrue⟩
        · push Not at hpos
          obtain ⟨b, hb, hbFalse⟩ := hpos
          exact ⟨(P.psiVar b, false),
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)),
            Bool.eq_false_iff.mpr hbFalse⟩
      · push Not at hneg
        obtain ⟨c, hc, hcTrue⟩ := hneg
        exact ⟨(.orig c, true),
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)),
          Bool.eq_true_of_not_eq_false hcTrue⟩

/-- The partial assignment `τ_M` on `CopyVar V`, assigning original atoms in `at(P)` according
to `M` and leaving copy variables unassigned. -/
@[expose] def tauPartial [DecidableEq V] (P : Program V) (M : Finset V) : CopyVar V → Option Bool
  | .orig x => if x ∈ P.atoms then some (tauOf M x) else none
  | .copy _ => none

@[simp] theorem tauPartial_orig_of_mem [DecidableEq V] {P : Program V} {M : Finset V} {x : V}
    (hx : x ∈ P.atoms) : P.tauPartial M (.orig x) = some (tauOf M x) := by
  simp [tauPartial, hx]

@[simp] theorem tauPartial_orig_of_notMem [DecidableEq V] {P : Program V} {M : Finset V} {x : V}
    (hx : x ∉ P.atoms) : P.tauPartial M (.orig x) = none := by
  simp [tauPartial, hx]

@[simp] theorem tauPartial_copy [DecidableEq V] (P : Program V) (M : Finset V) (x : V) :
    P.tauPartial M (.copy x) = none := rfl

/-- Characterization of when `P.tauPartial M v = some b`. -/
theorem tauPartial_eq_some_iff [DecidableEq V] (P : Program V) (M : Finset V) (v : CopyVar V)
    (b : Bool) :
    P.tauPartial M v = some b ↔ ∃ x ∈ P.atoms, v = .orig x ∧ tauOf M x = b := by
  cases v with
  | orig x =>
    by_cases hx : x ∈ P.atoms
    · simp [tauPartial, hx]
    · simp [tauPartial, hx]
  | copy x => simp [tauPartial]

/-- The unit-propagated copy check formula (Lemmas 2 and 3):
`Copy(P)|_{τ_M} ∧ ⋁_{x ∈ τ_M⁺ ∩ LA(P)} ¬x'`. -/
@[expose] def copyCheckCNF [DecidableEq V] (P : Program V) (M : Finset V) : CNF (CopyVar V) :=
  unitPropagateUnder P.copyCNF (P.tauPartial M) ++
    [(P.loopAtomList.filter fun x => decide (x ∈ M)).map fun x => (.copy x, false)]

/-- Semantic evaluation of `P.copyCheckCNF M`. -/
theorem eval_copyCheckCNF_eq_true_iff [DecidableEq V] (P : Program V) (M : Finset V)
    (σ : CopyVar V → Bool) :
    (P.copyCheckCNF M).eval σ = true ↔
      (P.copyCNF.restrictBy (P.tauPartial M)).eval σ = true ∧
      ∃ x ∈ P.loopAtomList, x ∈ M ∧ σ (.copy x) = false := by
  simp only [copyCheckCNF, CNF.eval_append, Bool.and_eq_true, eval_unitPropagateUnder,
    CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hres, _, ⟨x, ⟨hxLA, hxM⟩, rfl⟩, hxf⟩
    exact ⟨hres, x, hxLA, hxM, hxf⟩
  · rintro ⟨hres, x, hxLA, hxM, hxf⟩
    exact ⟨hres, (.copy x, false), ⟨x, ⟨hxLA, hxM⟩, rfl⟩, hxf⟩

/-- Variable space for the surplus formula `φ₂`: original atoms `at(P)` plus two fresh copies
`x'` (`CV'`) and `x⋆` (`CV⋆`) for loop atoms. -/
inductive SurplusVar (V : Type*) where
  /-- An original program atom `x ∈ at(P)`. -/
  | orig (x : V)
  /-- First copy variable `x' ∈ CV'`. -/
  | copyPrime (x : V)
  /-- Second copy variable `x⋆ ∈ CV⋆`. -/
  | copyStar (x : V)
  deriving DecidableEq, Repr

/-- Embed `CopyVar V` into `SurplusVar V` using the first copy variables `x'`. -/
@[expose] def CopyVar.toPrime : CopyVar V → SurplusVar V
  | .orig x => .orig x
  | .copy x => .copyPrime x

@[simp] theorem CopyVar.toPrime_orig (x : V) : CopyVar.toPrime (.orig x) = .orig x := rfl

@[simp] theorem CopyVar.toPrime_copy (x : V) : CopyVar.toPrime (.copy x) = .copyPrime x := rfl

/-- Embed `CopyVar V` into `SurplusVar V` using the second copy variables `x⋆`. -/
@[expose] def CopyVar.toStar : CopyVar V → SurplusVar V
  | .orig x => .orig x
  | .copy x => .copyStar x

@[simp] theorem CopyVar.toStar_orig (x : V) : CopyVar.toStar (.orig x) = .orig x := rfl

@[simp] theorem CopyVar.toStar_copy (x : V) : CopyVar.toStar (.copy x) = .copyStar x := rfl

/-- Overcount formula `φ₁ = Comp(P)` (Section 4, Eq. (2)). -/
@[expose] def phi1 [DecidableEq V] (P : Program V) : Proposition V :=
  P.clarkCompletion

@[simp] theorem eval_phi1 [DecidableEq V] (P : Program V) (σ : V → Bool) :
    P.phi1.eval σ = P.clarkCompletion.eval σ := rfl

@[simp] theorem propVarsFinset_phi1 [DecidableEq V] (P : Program V) :
    propVarsFinset P.phi1 = P.atoms :=
  propVarsFinset_clarkCompletion P

/-- Overcount formula `φ₁` lifted into `SurplusVar V` via `SurplusVar.orig`. -/
@[expose] def phi1Lifted [DecidableEq V] (P : Program V) : Proposition (SurplusVar V) :=
  propRelabel SurplusVar.orig P.clarkCompletion

@[simp] theorem eval_phi1Lifted [DecidableEq V] (P : Program V) (σ : SurplusVar V → Bool) :
    P.phi1Lifted.eval σ = P.clarkCompletion.eval (σ ∘ SurplusVar.orig) :=
  eval_propRelabel SurplusVar.orig σ P.clarkCompletion

/-- The occurring variables of `φ₁` lifted into `SurplusVar V` are `at(P)` under `.orig`. -/
theorem propVarsFinset_phi1Lifted [DecidableEq V] (P : Program V) :
    propVarsFinset P.phi1Lifted = P.atoms.image SurplusVar.orig := by
  ext v
  simp only [phi1Lifted, propVarsFinset, List.mem_toFinset, propVars_propRelabel, List.mem_map,
    Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, propVarsFinset_clarkCompletion P ▸ List.mem_toFinset.mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ propVarsFinset P.clarkCompletion := propVarsFinset_clarkCompletion P ▸ hx
    exact ⟨x, List.mem_toFinset.mp hx', rfl⟩

/-- Surplus formula `φ₂(at(P), CV', CV⋆)` (Section 4, Eq. (3)):
`Comp(P) ∧ Copy'(P) ∧ Copy⋆(P) ∧ ⋀_{x ∈ LA(P)} (x' → x⋆) ∧ ⋁_{x ∈ LA(P)} (¬x' ∧ x⋆)`. -/
@[expose] def phi2 [DecidableEq V] (P : Program V) : Proposition (SurplusVar V) :=
  let compOrig := propRelabel SurplusVar.orig P.clarkCompletion
  let copyPrime := cnfToProp (P.copyCNF.relabel CopyVar.toPrime)
  let copyStar := cnfToProp (P.copyCNF.relabel CopyVar.toStar)
  let mono := bigAnd (P.loopAtomList.map fun x =>
    .imp (.atom (.copyPrime x)) (.atom (.copyStar x)))
  let strict := bigOr (P.loopAtomList.map fun x =>
    .and (propNot (.atom (.copyPrime x))) (.atom (.copyStar x)))
  .and compOrig (.and copyPrime (.and copyStar (.and mono strict)))

/-- List of projection variables `X = CV' ∪ CV⋆` for `φ₂`. -/
@[expose] def projectionList [DecidableEq V] (P : Program V) : List (SurplusVar V) :=
  P.loopAtomList.map SurplusVar.copyPrime ++ P.loopAtomList.map SurplusVar.copyStar

/-- Finite set of projection variables `X = CV' ∪ CV⋆` for `φ₂`. -/
@[expose] def projectionSet [DecidableEq V] (P : Program V) : Finset (SurplusVar V) :=
  P.projectionList.toFinset

/-- Membership characterization of `P.projectionSet = CV' ∪ CV⋆`. -/
theorem mem_projectionSet_iff [DecidableEq V] {P : Program V} {v : SurplusVar V} :
    v ∈ P.projectionSet ↔
      (∃ x ∈ P.loopAtoms, v = .copyPrime x) ∨ (∃ x ∈ P.loopAtoms, v = .copyStar x) := by
  simp only [projectionSet, projectionList, List.mem_toFinset, List.mem_append, List.mem_map,
    loopAtoms, eq_comm]

/-- The occurring variables of `φ₂` are `at(P)` (under `.orig`) together with `X = CV' ∪ CV⋆`. -/
theorem propVarsFinset_phi2 [DecidableEq V] (P : Program V) :
    propVarsFinset P.phi2 = P.atoms.image SurplusVar.orig ∪ P.projectionSet := by
  ext v
  simp only [phi2, propVarsFinset, List.mem_toFinset, propVars, List.mem_append,
    propVars_propRelabel, List.mem_map, mem_propVars_cnfToProp, CNF.vars_relabel,
    mem_propVars_bigAnd, mem_propVars_bigOr, Finset.mem_union, Finset.mem_image,
    mem_projectionSet_iff]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, hv⟩ |
      ⟨_, ⟨x, hx, rfl⟩, hv⟩)
    · exact Or.inl ⟨x, propVarsFinset_clarkCompletion P ▸ List.mem_toFinset.mpr hx, rfl⟩
    · rcases mem_vars_copyCNF hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · rcases mem_vars_copyCNF hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · simp only [propVars, List.mem_append, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
    · simp only [propVars, propVars_propNot, List.mem_append, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inr (Or.inl ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, List.mem_toFinset.mpr hx, rfl⟩)
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · left
      have hx' : x ∈ propVarsFinset P.clarkCompletion := propVarsFinset_clarkCompletion P ▸ hx
      exact ⟨x, List.mem_toFinset.mp hx', rfl⟩
    · right; right; right; left
      refine ⟨Proposition.imp (.atom (.copyPrime x)) (.atom (.copyStar x)),
        ⟨x, List.mem_toFinset.mp hx, rfl⟩, by simp [propVars]⟩
    · right; right; right; left
      refine ⟨Proposition.imp (.atom (.copyPrime x)) (.atom (.copyStar x)),
        ⟨x, List.mem_toFinset.mp hx, rfl⟩, by simp [propVars]⟩

/-- Semantic evaluation of `P.phi2` into its five defining conjuncts (Eq. (3)). -/
theorem eval_phi2_eq_true_iff [DecidableEq V] (P : Program V) (σ : SurplusVar V → Bool) :
    P.phi2.eval σ = true ↔
      P.clarkCompletion.eval (σ ∘ SurplusVar.orig) = true ∧
      P.copyCNF.eval (σ ∘ CopyVar.toPrime) = true ∧
      P.copyCNF.eval (σ ∘ CopyVar.toStar) = true ∧
      (∀ x ∈ P.loopAtomList, σ (.copyPrime x) = true → σ (.copyStar x) = true) ∧
      (∃ x ∈ P.loopAtomList, σ (.copyPrime x) = false ∧ σ (.copyStar x) = true) := by
  simp only [phi2, Proposition.eval_and_bool, Bool.and_eq_true, eval_propRelabel, eval_cnfToProp,
    CNF.eval_relabel, eval_bigAnd_eq_true_iff, eval_bigOr_eq_true_iff, List.mem_map]
  constructor
  · rintro ⟨hcomp, hcp, hcs, hmono, _, ⟨x₀, hx₀, rfl⟩, hstrict⟩
    simp only [Proposition.eval_and_bool, Bool.and_eq_true, eval_propNot, Bool.not_eq_true',
      Proposition.eval_atom_bool] at hstrict
    refine ⟨hcomp, hcp, hcs, fun x hx hxpt => ?_, x₀, hx₀, hstrict.1, hstrict.2⟩
    have hm := hmono _ ⟨x, hx, rfl⟩
    simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.or_eq_true,
      Bool.not_eq_true', hxpt, Bool.true_eq_false, false_or] at hm
    exact hm
  · rintro ⟨hcomp, hcp, hcs, hmono, x₀, hx₀, hx₀f, hx₀t⟩
    refine ⟨hcomp, hcp, hcs, ?_, .and (propNot (.atom (.copyPrime x₀))) (.atom (.copyStar x₀)),
      ⟨x₀, hx₀, rfl⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.or_eq_true,
        Bool.not_eq_true']
      cases hxp : σ (.copyPrime x)
      · exact Or.inl rfl
      · exact Or.inr (hmono x hx hxp)
    · simp [hx₀f, hx₀t]

end Program

end ASP

end Papers.arxiv_2507_11655
