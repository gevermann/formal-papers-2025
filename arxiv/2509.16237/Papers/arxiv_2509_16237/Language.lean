module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Krahl, Matthias Güdemann, Stefan
   Wallentowitz, "parSAT: Parallel Solving of Floating-Point Satisfiability", arXiv:2509.16237,
   https://arxiv.org/abs/2509.16237, DOI: https://doi.org/10.4204/EPTCS.427.8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2509_16237.Distance

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# The `L_{FP-SMT}` Language, CNF Conversion `F_{CD}`, and Objective Function `G`

Formalizes the quantifier-free floating-point SMT language `L_{FP-SMT}` (`main.tex:263-275`),
its De Morgan negation-elimination and conjunctive normal form translation `F_{CD}`
(Equation 1, `eq:f-cnf`, `main.tex:277-287`) using canonical `Cslib.Logic.PL.CNF`, the
mathematical objective function `G` (Equation 2, `eq:f-opt`, `main.tex:289-297`), the three
XSat/parSAT equivalence requirements **R(1)**, **R(2)**, **R(3)** (`main.tex:253-261`,
`main.tex:360-364`), and multi-assertion conjunction (`main.tex:445-451`) of
Krahl–Güdemann–Wallentowitz (`arXiv:2509.16237`).

## Main definitions

* `ArithOp`, `BoolExpr`, `FPExpr`: mutually inductive syntax of `L_{FP-SMT}` including
  constants, variables, arithmetic `{+, -, *, /}`, arbitrary-arity interpreted functions `fun`,
  and `ite(π, e₁, e₂)`.
* `evalBool`, `evalFP`, `Satisfies`, `IsSatisfiable`: exact IEEE-754 RNE semantics.
* `CompAtom`, `toCNF`: De Morgan + CNF transformation `F_{CD}` into `Cslib.Logic.PL.CNF`.
* `litObjective`, `clauseObjective`, `cnfObjective`, `objective`, `multiAssertObjective`:
  the objective function `G(x) = ∑ᵢ ∏ⱼ d(⋈ᵢ,ⱼ,ₙ, eᵢ,ⱼ, e'ᵢ,ⱼ)`.

## Main results

* `eval_toCNF`: exact semantic preservation of `F_{CD}` (Equation 1).
* `objective_nonneg` (**R(1)**), `satisfies_of_objective_eq_zero` (**R(2)**),
  `objective_eq_zero_of_satisfies` (**R(3)**), `objective_eq_zero_iff`,
  `exists_root_iff_isSatisfiable`: complete proof of Requirements **R(1)**–**R(3)**.
* `nan_assignment_root_preserved`: NaN-valued satisfying assignments yield `G(x) = 0`.
* `multiAssertObjective_nonneg`, `multiAssertObjective_eq_zero_iff`: multi-assertion
  conjunction (`main.tex:445-451`).
-/

public section

namespace Papers.arxiv_2509_16237

open IEEE754
open Cslib.Logic.PL

universe u v

/-- Binary floating-point arithmetic operators `⊗ ∈ {+, -, *, /}` of `L_{FP-SMT}`
(`main.tex:272`). -/
inductive ArithOp
  /-- IEEE-754 RNE addition `+`. -/
  | add
  /-- IEEE-754 RNE subtraction `-`. -/
  | sub
  /-- IEEE-754 RNE multiplication `*`. -/
  | mul
  /-- IEEE-754 RNE division `/`. -/
  | div
deriving DecidableEq, Repr

/-- Evaluate a binary floating-point arithmetic operator under IEEE-754 RNE semantics. -/
def evalArith {eb sb : ℕ} (op : ArithOp) (a b : IEEE754 eb sb) : IEEE754 eb sb :=
  match op with
  | .add => fpAdd a b
  | .sub => fpSub a b
  | .mul => fpMul a b
  | .div => fpDiv a b

mutual
  /-- Boolean constraints `π := ¬π' | π₁ ∧ π₂ | π₁ ∨ π₂ | e₁ ⋈ e₂` of `L_{FP-SMT}`
  (`main.tex:269`). -/
  inductive BoolExpr (eb sb : ℕ) (Var : Type u) (FunSym : Type v) (arity : FunSym → ℕ) :
      Type (max u v)
    /-- Boolean negation `¬π'`. -/
    | not : BoolExpr eb sb Var FunSym arity → BoolExpr eb sb Var FunSym arity
    /-- Boolean conjunction `π₁ ∧ π₂`. -/
    | and : BoolExpr eb sb Var FunSym arity → BoolExpr eb sb Var FunSym arity →
        BoolExpr eb sb Var FunSym arity
    /-- Boolean disjunction `π₁ ∨ π₂`. -/
    | or : BoolExpr eb sb Var FunSym arity → BoolExpr eb sb Var FunSym arity →
        BoolExpr eb sb Var FunSym arity
    /-- Atomic floating-point comparison `e₁ ⋈ e₂`. -/
    | comp : CompOp → FPExpr eb sb Var FunSym arity → FPExpr eb sb Var FunSym arity →
        BoolExpr eb sb Var FunSym arity

  /-- Floating-point expressions `e := c | v | e₁ ⊗ e₂ | fun(e₁, ..., eₙ) | ite(π, e₁, e₂)`
  of `L_{FP-SMT}` (`main.tex:270`). -/
  inductive FPExpr (eb sb : ℕ) (Var : Type u) (FunSym : Type v) (arity : FunSym → ℕ) :
      Type (max u v)
    /-- Floating-point constant `c`. -/
    | const : IEEE754 eb sb → FPExpr eb sb Var FunSym arity
    /-- Floating-point variable `v`. -/
    | var : Var → FPExpr eb sb Var FunSym arity
    /-- Binary arithmetic operation `e₁ ⊗ e₂`. -/
    | binOp : ArithOp → FPExpr eb sb Var FunSym arity → FPExpr eb sb Var FunSym arity →
        FPExpr eb sb Var FunSym arity
    /-- User-defined interpreted floating-point function `fun(e₁, ..., eₙ)`. -/
    | app : (f : FunSym) → (Fin (arity f) → FPExpr eb sb Var FunSym arity) →
        FPExpr eb sb Var FunSym arity
    /-- Conditional `ite(π, e₁, e₂)` returning `e₁` if `π` holds and `e₂` otherwise. -/
    | ite : BoolExpr eb sb Var FunSym arity → FPExpr eb sb Var FunSym arity →
        FPExpr eb sb Var FunSym arity → FPExpr eb sb Var FunSym arity
end

section Semantics

variable {eb sb : ℕ} {Var : Type u} {FunSym : Type v} {arity : FunSym → ℕ}

mutual
  /-- Evaluate a Boolean constraint `π` of `L_{FP-SMT}` under function interpretation `interp`
  and variable assignment `env`. -/
  def evalBool (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
      (env : Var → IEEE754 eb sb) : BoolExpr eb sb Var FunSym arity → Bool
    | .not φ => !(evalBool interp env φ)
    | .and φ ψ => evalBool interp env φ && evalBool interp env ψ
    | .or φ ψ => evalBool interp env φ || evalBool interp env ψ
    | .comp op e₁ e₂ => evalComp op (evalFP interp env e₁) (evalFP interp env e₂)

  /-- Evaluate a floating-point expression `e` of `L_{FP-SMT}` under function interpretation
  `interp` and variable assignment `env`. -/
  def evalFP (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
      (env : Var → IEEE754 eb sb) : FPExpr eb sb Var FunSym arity → IEEE754 eb sb
    | .const c => c
    | .var v => env v
    | .binOp op e₁ e₂ => evalArith op (evalFP interp env e₁) (evalFP interp env e₂)
    | .app f args => interp f (fun i ↦ evalFP interp env (args i))
    | .ite cond t f =>
      if evalBool interp env cond then evalFP interp env t else evalFP interp env f
end

/-- Equation lemma for `evalBool` on `.not`. -/
@[simp]
theorem evalBool_not (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ : BoolExpr eb sb Var FunSym arity) :
    evalBool interp env (.not φ) = !(evalBool interp env φ) := by rfl

/-- Equation lemma for `evalBool` on `.and`. -/
@[simp]
theorem evalBool_and (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ ψ : BoolExpr eb sb Var FunSym arity) :
    evalBool interp env (.and φ ψ) = (evalBool interp env φ && evalBool interp env ψ) := by rfl

/-- Equation lemma for `evalBool` on `.or`. -/
@[simp]
theorem evalBool_or (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ ψ : BoolExpr eb sb Var FunSym arity) :
    evalBool interp env (.or φ ψ) = (evalBool interp env φ || evalBool interp env ψ) := by rfl

/-- Equation lemma for `evalBool` on `.comp`. -/
@[simp]
theorem evalBool_comp (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (op : CompOp) (e₁ e₂ : FPExpr eb sb Var FunSym arity) :
    evalBool interp env (.comp op e₁ e₂) =
      evalComp op (evalFP interp env e₁) (evalFP interp env e₂) := by rfl

/-- Equation lemma for `evalFP` on `.const`. -/
@[simp]
theorem evalFP_const (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (c : IEEE754 eb sb) :
    evalFP interp env (.const c) = c := by rfl

/-- Equation lemma for `evalFP` on `.var`. -/
@[simp]
theorem evalFP_var (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (v : Var) :
    evalFP interp env (.var v) = env v := by rfl

/-- Equation lemma for `evalFP` on `.binOp`. -/
@[simp]
theorem evalFP_binOp (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (op : ArithOp) (e₁ e₂ : FPExpr eb sb Var FunSym arity) :
    evalFP interp env (.binOp op e₁ e₂) =
      evalArith op (evalFP interp env e₁) (evalFP interp env e₂) := by rfl

/-- Equation lemma for `evalFP` on `.app`. -/
@[simp]
theorem evalFP_app (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (f : FunSym)
    (args : Fin (arity f) → FPExpr eb sb Var FunSym arity) :
    evalFP interp env (.app f args) =
      interp f (fun i ↦ evalFP interp env (args i)) := by rfl

/-- Equation lemma for `evalFP` on `.ite`. -/
@[simp]
theorem evalFP_ite (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (cond : BoolExpr eb sb Var FunSym arity)
    (t f : FPExpr eb sb Var FunSym arity) :
    evalFP interp env (.ite cond t f) =
      if evalBool interp env cond then evalFP interp env t else evalFP interp env f := by rfl

/-- Satisfaction relation `x ⊨ F` (`main.tex:254-255`). -/
def Satisfies (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) : Prop :=
  evalBool interp env F = true

/-- Satisfiability of an `L_{FP-SMT}` formula `F` (`∃ x ∈ FP^n, x ⊨ F`). -/
def IsSatisfiable (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) : Prop :=
  ∃ env : Var → IEEE754 eb sb, Satisfies interp F env

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    Satisfies interp F env ↔ evalBool interp env F = true := by rfl

/-- Characterization of `IsSatisfiable`. -/
theorem isSatisfiable_iff
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) :
    IsSatisfiable interp F ↔ ∃ env : Var → IEEE754 eb sb, Satisfies interp F env := by rfl

/-! ### De Morgan negation elimination and CNF `F_{CD}` (Equation 1, `main.tex:277-287`) -/

/-- An atomic floating-point comparison `e₁ ⋈ e₂` serving as the propositional atom in
`Cslib.Logic.PL.CNF`. -/
@[ext]
structure CompAtom (eb sb : ℕ) (Var : Type u) (FunSym : Type v) (arity : FunSym → ℕ) where
  /-- Comparison operator `⋈`. -/
  op : CompOp
  /-- Left-hand floating-point expression `e₁`. -/
  lhs : FPExpr eb sb Var FunSym arity
  /-- Right-hand floating-point expression `e₂`. -/
  rhs : FPExpr eb sb Var FunSym arity

/-- Evaluate an atomic comparison `e₁ ⋈ e₂` under `(interp, env)`. -/
def evalAtom (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (a : CompAtom eb sb Var FunSym arity) : Bool :=
  evalComp a.op (evalFP interp env a.lhs) (evalFP interp env a.rhs)

/-- Distributive disjunction of two CNF formulas: `(⋀ᵢ cᵢ) ∨ (⋀ⱼ dⱼ) ≡ ⋀ᵢ,ⱼ (cᵢ ∨ dⱼ)`. -/
def cnfOr {V : Type*} (φ ψ : CNF V) : CNF V :=
  φ.flatMap fun c₁ ↦ ψ.map fun c₂ ↦ c₁ ++ c₂

/-- Distributivity semantics of `cnfOr` on `Cslib.Logic.PL.CNF`. -/
theorem eval_cnfOr {V : Type*} (σ : V → Bool) (φ ψ : CNF V) :
    (cnfOr φ ψ).eval σ = (φ.eval σ || ψ.eval σ) := by
  apply Bool.eq_iff_iff.mpr
  unfold cnfOr
  rw [CNF.eval_flatMap_eq_true_iff, Bool.or_eq_true, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h
    by_cases hφ : ∀ c₁ ∈ φ, c₁.eval σ = true
    · exact Or.inl hφ
    · right
      push Not at hφ
      obtain ⟨c₁, hc₁, hFalse⟩ := hφ
      intro c₂ hc₂
      have hPair := (CNF.eval_map_eq_true_iff σ ψ (fun c₂ ↦ c₁ ++ c₂)).mp (h c₁ hc₁) c₂ hc₂
      rw [Clause.eval_eq_true_iff] at hPair ⊢
      obtain ⟨l, hlMem, hlEq⟩ := hPair
      rcases List.mem_append.mp hlMem with hl1 | hl2
      · exfalso
        exact hFalse ((Clause.eval_eq_true_iff σ c₁).mpr ⟨l, hl1, hlEq⟩)
      · exact ⟨l, hl2, hlEq⟩
  · rintro (hφ | hψ) c₁ hc₁
    · rw [CNF.eval_map_eq_true_iff]
      intro c₂ _
      obtain ⟨l, hlMem, hlEq⟩ := (Clause.eval_eq_true_iff σ c₁).mp (hφ c₁ hc₁)
      exact (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨l, List.mem_append_left c₂ hlMem, hlEq⟩
    · rw [CNF.eval_map_eq_true_iff]
      intro c₂ hc₂
      obtain ⟨l, hlMem, hlEq⟩ := (Clause.eval_eq_true_iff σ c₂).mp (hψ c₂ hc₂)
      exact (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨l, List.mem_append_right c₁ hlMem, hlEq⟩

/-- Polarity-tracked De Morgan negation elimination and CNF conversion:
`pol = true` encodes `F` (`n = 0`), `pol = false` encodes `¬F` (`n = 1`). -/
def toCNFWithPolarity :
    Bool → BoolExpr eb sb Var FunSym arity → CNF (CompAtom eb sb Var FunSym arity)
  | pol, .not φ => toCNFWithPolarity (!pol) φ
  | true, .and φ ψ => toCNFWithPolarity true φ ++ toCNFWithPolarity true ψ
  | false, .and φ ψ => cnfOr (toCNFWithPolarity false φ) (toCNFWithPolarity false ψ)
  | true, .or φ ψ => cnfOr (toCNFWithPolarity true φ) (toCNFWithPolarity true ψ)
  | false, .or φ ψ => toCNFWithPolarity false φ ++ toCNFWithPolarity false ψ
  | pol, .comp op e₁ e₂ => [[(⟨op, e₁, e₂⟩, pol)]]

/-- The parSAT CNF conversion `F_{CD}` (Equation 1, `eq:f-cnf`, `main.tex:277-287`), pushing
all negations down via De Morgan's law to tagged literals `(e₁ ⋈ e₂, pol)` in
`Cslib.Logic.PL.CNF`. -/
def toCNF (F : BoolExpr eb sb Var FunSym arity) : CNF (CompAtom eb sb Var FunSym arity) :=
  toCNFWithPolarity true F

/-- Polarity-generalized semantic equivalence of `toCNFWithPolarity`. -/
theorem eval_toCNFWithPolarity
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (pol : Bool) :
    ∀ F : BoolExpr eb sb Var FunSym arity,
      (toCNFWithPolarity pol F).eval (evalAtom interp env) =
        if pol then evalBool interp env F else !(evalBool interp env F)
  | .not φ => by
    unfold toCNFWithPolarity
    rw [eval_toCNFWithPolarity interp env (!pol) φ, evalBool_not]
    cases pol <;> simp
  | .and φ ψ => by
    cases pol
    · unfold toCNFWithPolarity
      rw [eval_cnfOr, eval_toCNFWithPolarity interp env false φ,
          eval_toCNFWithPolarity interp env false ψ, evalBool_and]
      simp [Bool.not_and]
    · unfold toCNFWithPolarity
      rw [CNF.eval_append, eval_toCNFWithPolarity interp env true φ,
          eval_toCNFWithPolarity interp env true ψ, evalBool_and]
      simp
  | .or φ ψ => by
    cases pol
    · unfold toCNFWithPolarity
      rw [CNF.eval_append, eval_toCNFWithPolarity interp env false φ,
          eval_toCNFWithPolarity interp env false ψ, evalBool_or]
      simp [Bool.not_or]
    · unfold toCNFWithPolarity
      rw [eval_cnfOr, eval_toCNFWithPolarity interp env true φ,
          eval_toCNFWithPolarity interp env true ψ, evalBool_or]
      simp
  | .comp op e₁ e₂ => by
    unfold toCNFWithPolarity
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, Bool.or_false, Bool.and_true, evalBool_comp]
    unfold evalAtom
    cases pol <;> cases evalComp op (evalFP interp env e₁) (evalFP interp env e₂) <;> rfl

/-- **Equation (1)** (`eq:f-cnf`, `main.tex:277-287`): `F_{CD}` is semantically equivalent to `F`
for every variable assignment `env` (including NaN and `±∞`). -/
theorem eval_toCNF
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (F : BoolExpr eb sb Var FunSym arity) :
    (toCNF F).eval (evalAtom interp env) = evalBool interp env F := by
  simpa [toCNF] using eval_toCNFWithPolarity interp env true F

/-- `toCNF` distributes conjunction into CNF list concatenation. -/
theorem toCNF_and (F₁ F₂ : BoolExpr eb sb Var FunSym arity) :
    toCNF (.and F₁ F₂) = toCNF F₁ ++ toCNF F₂ := by rfl

/-- `toCNF` distributes disjunction via `cnfOr`. -/
theorem toCNF_or (F₁ F₂ : BoolExpr eb sb Var FunSym arity) :
    toCNF (.or F₁ F₂) = cnfOr (toCNF F₁) (toCNF F₂) := by rfl

/-- `toCNF` on an atomic comparison produces a single unit clause with positive polarity. -/
theorem toCNF_comp (op : CompOp) (e₁ e₂ : FPExpr eb sb Var FunSym arity) :
    toCNF (.comp op e₁ e₂) = [[(⟨op, e₁, e₂⟩, true)]] := by rfl

/-- Equation lemma for `cnfOr` on single-clause CNFs. -/
theorem cnfOr_singleton {V : Type*} (c₁ c₂ : Clause V) :
    cnfOr [c₁] [c₂] = [c₁ ++ c₂] := by rfl

/-- Equation lemma for `evalAtom`. -/
theorem evalAtom_eq (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (a : CompAtom eb sb Var FunSym arity) :
    evalAtom interp env a = evalComp a.op (evalFP interp env a.lhs) (evalFP interp env a.rhs) := by
  rfl

/-- Equation lemma for `evalArith`. -/
@[simp]
theorem evalArith_add (a b : IEEE754 eb sb) : evalArith .add a b = fpAdd a b := by rfl

/-- Equation lemma for `evalArith` on `.mul`. -/
@[simp]
theorem evalArith_mul (a b : IEEE754 eb sb) : evalArith .mul a b = fpMul a b := by rfl

/-! ### Objective function `G(x)` and Requirements R(1), R(2), R(3) (`main.tex:253-261, 289-364`) -/

/-- Literal objective value `d(⋈ₙ, e₁, e₂)` for a `Cslib.Logic.PL.Literal (CompAtom ...)`:
polarity `true` corresponds to `n = 0` (`negated = false`), and `false` to `n = 1`
(`negated = true`). -/
def litObjective (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (l : Literal (CompAtom eb sb Var FunSym arity)) : ℝ :=
  compDist l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs)

/-- Clause objective value `∏_{j ∈ J} d(⋈_{i,j,n}, e_{i,j}, e'_{i,j})`. -/
def clauseObjective (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (c : Clause (CompAtom eb sb Var FunSym arity)) : ℝ :=
  (c.map (litObjective interp env)).prod

/-- CNF objective value `∑_{i ∈ I} ∏_{j ∈ J} d(⋈_{i,j,n}, e_{i,j}, e'_{i,j})` (Equation 2). -/
def cnfObjective (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ : CNF (CompAtom eb sb Var FunSym arity)) : ℝ :=
  (φ.map (clauseObjective interp env)).sum

/-- The parSAT mathematical objective function `G(x)` deduced from `F_{CD}(x)`
(Equation 2, `eq:f-opt`, `main.tex:289-297`). -/
def objective (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) : ℝ :=
  cnfObjective interp env (toCNF F)

/-- `litObjective` is non-negative. -/
theorem litObjective_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (l : Literal (CompAtom eb sb Var FunSym arity)) :
    0 ≤ litObjective interp env l :=
  compDist_nonneg _ _ _ _

/-- `litObjective` is zero iff the propositional literal evaluates to `true`. -/
theorem litObjective_eq_zero_iff (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (l : Literal (CompAtom eb sb Var FunSym arity)) :
    litObjective interp env l = 0 ↔ Literal.eval (evalAtom interp env) l = true := by
  unfold litObjective
  rw [compDist_eq_zero_iff heb, Literal.eval_eq_true_iff, evalLit_eq_if, evalAtom_eq]
  cases l.2 <;> simp

private theorem list_prod_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact mul_nonneg (h x (List.mem_cons_self ..)) (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem list_prod_eq_zero_iff {l : List ℝ} : l.prod = 0 ↔ (0 : ℝ) ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, mul_eq_zero, ih, List.mem_cons, eq_comm (a := (0 : ℝ)) (b := x)]

private theorem list_sum_eq_zero_iff_of_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    have hSumNonneg : 0 ≤ xs.sum := List.sum_nonneg hxs
    rw [List.sum_cons]
    constructor
    · intro h0 y hy
      have hx0 : x = 0 := by linarith
      have hxs0 : xs.sum = 0 := by linarith
      rcases List.mem_cons.mp hy with rfl | hyTail
      · exact hx0
      · exact (ih hxs).mp hxs0 y hyTail
    · intro hAll
      have hx0 : x = 0 := hAll x (List.mem_cons_self ..)
      have hxs0 : xs.sum = 0 := (ih hxs).mpr fun y hy ↦ hAll y (List.mem_cons_of_mem x hy)
      rw [hx0, hxs0, add_zero]

/-- `clauseObjective` on the empty clause equals `1`. -/
@[simp]
theorem clauseObjective_nil
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) :
    clauseObjective interp env [] = 1 := by rfl

/-- `clauseObjective` on `l :: c` multiplies `litObjective l` and `clauseObjective c`. -/
@[simp]
theorem clauseObjective_cons
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (l : Literal (CompAtom eb sb Var FunSym arity))
    (c : Clause (CompAtom eb sb Var FunSym arity)) :
    clauseObjective interp env (l :: c) =
      litObjective interp env l * clauseObjective interp env c := by
  unfold clauseObjective
  simp

/-- `litObjective` equals `compDist` on the literal's operator, polarity, and evaluated operands. -/
theorem litObjective_eq_compDist
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (l : Literal (CompAtom eb sb Var FunSym arity)) :
    litObjective interp env l =
      compDist l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs) := by rfl

/-- `cnfObjective` on the empty CNF equals `0`. -/
@[simp]
theorem cnfObjective_nil
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) :
    cnfObjective interp env [] = 0 := by rfl

/-- `cnfObjective` on `c :: φ` adds `clauseObjective c` and `cnfObjective φ`. -/
@[simp]
theorem cnfObjective_cons
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (c : Clause (CompAtom eb sb Var FunSym arity))
    (φ : CNF (CompAtom eb sb Var FunSym arity)) :
    cnfObjective interp env (c :: φ) =
      clauseObjective interp env c + cnfObjective interp env φ := by
  unfold cnfObjective
  simp

/-- `objective interp F env` equals `cnfObjective interp env (toCNF F)`. -/
theorem objective_eq_cnfObjective
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    objective interp F env = cnfObjective interp env (toCNF F) := by rfl

/-- `clauseObjective` is non-negative. -/
theorem clauseObjective_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (c : Clause (CompAtom eb sb Var FunSym arity)) :
    0 ≤ clauseObjective interp env c := by
  unfold clauseObjective
  exact list_prod_nonneg fun x hx ↦ by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    exact litObjective_nonneg interp env l

/-- `clauseObjective` is zero iff the clause evaluates to `true`. -/
theorem clauseObjective_eq_zero_iff (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (c : Clause (CompAtom eb sb Var FunSym arity)) :
    clauseObjective interp env c = 0 ↔ Clause.eval (evalAtom interp env) c = true := by
  unfold clauseObjective
  rw [list_prod_eq_zero_iff, List.mem_map, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hlMem, hlZero⟩
    have hEval := (litObjective_eq_zero_iff heb interp env l).mp hlZero
    exact ⟨l, hlMem, (Literal.eval_eq_true_iff _ l).mp hEval⟩
  · rintro ⟨l, hlMem, hlEval⟩
    refine ⟨l, hlMem, (litObjective_eq_zero_iff heb interp env l).mpr ?_⟩
    exact (Literal.eval_eq_true_iff _ l).mpr hlEval

/-- `cnfObjective` is non-negative. -/
theorem cnfObjective_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ : CNF (CompAtom eb sb Var FunSym arity)) :
    0 ≤ cnfObjective interp env φ := by
  unfold cnfObjective
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact clauseObjective_nonneg interp env c

/-- `cnfObjective` is zero iff the CNF formula evaluates to `true`. -/
theorem cnfObjective_eq_zero_iff (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (env : Var → IEEE754 eb sb) (φ : CNF (CompAtom eb sb Var FunSym arity)) :
    cnfObjective interp env φ = 0 ↔ CNF.eval (evalAtom interp env) φ = true := by
  unfold cnfObjective
  rw [list_sum_eq_zero_iff_of_nonneg (fun x hx ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    exact clauseObjective_nonneg interp env c)]
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    exact (clauseObjective_eq_zero_iff heb interp env c).mp
      (h (clauseObjective interp env c) (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (clauseObjective_eq_zero_iff heb interp env c).mpr (h c hc)

/-- **Requirement R(1)** (`main.tex:253`, `main.tex:360`): the objective function `G(x)` is
non-negative for every formula `F ∈ L_{FP-SMT}` and every assignment `x ∈ FP^n`. -/
theorem objective_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    0 ≤ objective interp F env :=
  cnfObjective_nonneg interp env (toCNF F)

/-- **Requirement R(2)** (`main.tex:254`, `main.tex:360`): every root of `G(x)` is a satisfying
assignment of `F` (`G(x) = 0 → x ⊨ F`). -/
theorem satisfies_of_objective_eq_zero (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb)
    (hZero : objective interp F env = 0) :
    Satisfies interp F env := by
  unfold Satisfies
  rw [← eval_toCNF interp env F]
  exact (cnfObjective_eq_zero_iff heb interp env (toCNF F)).mp hZero

/-- **Requirement R(3)** (`main.tex:255`, `main.tex:360`): every satisfying assignment of `F` is a
root of `G(x)` (`x ⊨ F → G(x) = 0`). -/
theorem objective_eq_zero_of_satisfies (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb)
    (hSat : Satisfies interp F env) :
    objective interp F env = 0 := by
  unfold objective
  rw [cnfObjective_eq_zero_iff heb interp env (toCNF F), eval_toCNF]
  exact hSat

/-- Combined **R(2) ∧ R(3)** (`main.tex:254-255`, `main.tex:360`): `G(x) = 0 ↔ x ⊨ F`. -/
theorem objective_eq_zero_iff (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    objective interp F env = 0 ↔ Satisfies interp F env :=
  ⟨satisfies_of_objective_eq_zero heb interp F env,
   objective_eq_zero_of_satisfies heb interp F env⟩

/-- Equisatisfiability (`main.tex:148-149`, `main.tex:249-261`): `G` has a zero global minimum
iff `F` is satisfiable. -/
theorem exists_root_iff_isSatisfiable (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F : BoolExpr eb sb Var FunSym arity) :
    (∃ env : Var → IEEE754 eb sb, objective interp F env = 0) ↔ IsSatisfiable interp F := by
  unfold IsSatisfiable
  exact exists_congr fun env ↦ objective_eq_zero_iff heb interp F env

/-- Evaluating `objective` on an atomic comparison `e₁ ⋈ e₂` equals `compDist op false`. -/
theorem objective_comp
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (op : CompOp) (e₁ e₂ : FPExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    objective interp (.comp op e₁ e₂) env =
      compDist op false (evalFP interp env e₁) (evalFP interp env e₂) := by
  unfold objective cnfObjective clauseObjective litObjective
  rw [toCNF_comp]
  simp

/-- Evaluating `objective` on a conjunction `F₁ ∧ F₂` equals the sum of objectives. -/
theorem objective_and_eq_add
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (F₁ F₂ : BoolExpr eb sb Var FunSym arity) (env : Var → IEEE754 eb sb) :
    objective interp (.and F₁ F₂) env =
      objective interp F₁ env + objective interp F₂ env := by
  unfold objective cnfObjective
  rw [toCNF_and, List.map_append, List.sum_append]

/-! ### Multi-assertion conjunction (`main.tex:445-451`) -/

/-- Overall objective function `G(x) = ∑_{a=1}^I G_a(x)` combining multiple SMT `assert`
statements in conjunction (`main.tex:447-451`). -/
def multiAssertObjective (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (Fs : List (BoolExpr eb sb Var FunSym arity)) (env : Var → IEEE754 eb sb) : ℝ :=
  (Fs.map fun F ↦ objective interp F env).sum

/-- Multi-assertion **R(1)**: `∑_a G_a(x) ≥ 0`. -/
theorem multiAssertObjective_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (Fs : List (BoolExpr eb sb Var FunSym arity)) (env : Var → IEEE754 eb sb) :
    0 ≤ multiAssertObjective interp Fs env := by
  unfold multiAssertObjective
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hx
    exact objective_nonneg interp F env

/-- Multi-assertion **R(2) ∧ R(3)** (`main.tex:447-451`): `∑_a G_a(x) = 0` iff `x` satisfies
every assertion `F ∈ Fs`. -/
theorem multiAssertObjective_eq_zero_iff (heb : 1 ≤ eb)
    (interp : ∀ f : FunSym, (Fin (arity f) → IEEE754 eb sb) → IEEE754 eb sb)
    (Fs : List (BoolExpr eb sb Var FunSym arity)) (env : Var → IEEE754 eb sb) :
    multiAssertObjective interp Fs env = 0 ↔ ∀ F ∈ Fs, Satisfies interp F env := by
  unfold multiAssertObjective
  rw [list_sum_eq_zero_iff_of_nonneg (fun x hx ↦ by
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hx
    exact objective_nonneg interp F env)]
  constructor
  · intro h F hF
    exact (objective_eq_zero_iff heb interp F env).mp
      (h (objective interp F env) (List.mem_map.mpr ⟨F, hF, rfl⟩))
  · intro h x hx
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
    exact (objective_eq_zero_iff heb interp F env).mpr (h F hF)

/-! ### NaN-containing satisfying assignments (`main.tex:362-364`) -/

/-- Empty function interpretation for formulas without user-defined function symbols. -/
def emptyInterp {eb sb : ℕ} :
    ∀ f : Empty, (Fin (Empty.elim f) → IEEE754 eb sb) → IEEE754 eb sb :=
  fun f ↦ Empty.elim f

/-- Because negated comparisons carry explicit NaN guards (`main.tex:362-364`), an assignment
containing `qNaN` that satisfies `¬(x₀ < x₁)` produces an exact zero root `G(x) = 0`. -/
theorem nan_assignment_root_preserved :
    let F : BoolExpr 11 53 (Fin 2) Empty Empty.elim :=
      .not (.comp .lt (.var 0) (.var 1))
    let env : Fin 2 → Float64 := fun i ↦ if i = 0 then posZero else qNaN
    Satisfies emptyInterp F env ∧ objective emptyInterp F env = 0 := by
  have hNaN : (qNaN : Float64).isNaN = true := isNaN_qNaN (by omega)
  have hLt : fpLt (posZero : Float64) qNaN = false := fpLt_eq_false_of_isNaN (Or.inr hNaN)
  have hSat : Satisfies emptyInterp
      (.not (.comp .lt (.var (0 : Fin 2)) (.var (1 : Fin 2))) :
        BoolExpr 11 53 (Fin 2) Empty Empty.elim)
      (fun i ↦ if i = 0 then posZero else qNaN) := by
    rw [satisfies_iff]
    simp [hLt]
  exact ⟨hSat, objective_eq_zero_of_satisfies (by omega) _ _ _ hSat⟩

end Semantics

end Papers.arxiv_2509_16237
