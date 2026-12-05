module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purbita Jana, Prateek, "Continuous Algebra:
   Algebraic Semantics for Continuous Propositional Logic", arXiv:2501.13114,
   https://arxiv.org/abs/2501.13114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_13114/README.md.
-/

public import Papers.arxiv_2501_13114.ContinuousAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Propositional Logic and Its Lindenbaum–Tarski Continuous Algebra

This module formalizes the syntax, `[0, 1]`-valued semantics, Hilbert-style axiomatization,
syntactic metatheorems, and Lindenbaum–Tarski continuous algebra of Continuous Propositional Logic
(CPL) alongside its Łukasiewicz fragment under standard Lean axioms:

1. **Languages `CPLFormula` ($\mathscr{L}$) and `LukFormula` ($\mathscr{L}'$)**: propositional
   formulas freely generated over an arbitrary variable index type `I` by truncated subtraction
   `tsub` ($\mathbin{\dot{-}}$), negation `neg` ($\neg$), and—for CPL—halving `half`
   ($\tfrac{1}{2}$), equipped with variable renaming, simultaneous substitution, and canonical
   inclusion `LukFormula.toCPLFormula`.
2. **Truth assignments, models, and semantic consequence (`⊨`, `⊨'`)**: unique recursive extension
   of any variable assignment `v₀ : I → Set.Icc (0 : ℝ) 1` to `CPLFormula.eval` and
   `LukFormula.eval`, modelhood (`v ⊨ Γ` when every formula in `Γ` evaluates to `0`), semantic
   entailment (`Γ ⊨ α`), tautologies, and agreement with algebraic evaluation in the dual
   continuous algebra `UnitIntervalDual` (`[1, 0]`).
3. **Hilbert-style deductive systems (`⊢`, `⊢'`) and soundness**: axiom schemata A1–A6 for CPL (and
   A1–A4 for Łukasiewicz logic), finite deduction sequences under reversed modus ponens (`α_i` from
   `α_k` and `α_j = α_i ∸ α_k`), equivalence with inductive Hilbert derivability, substitution of
   CPL formulas into Łukasiewicz deductions, and soundness with respect to both arbitrary
   continuous algebras and `[0, 1]` truth assignments.
4. **Syntactic metatheorems**: all nine foundational theorems of CPL derived purely syntactically
   from A1–A4 and reversed modus ponens.
5. **Lindenbaum–Tarski continuous algebra `CPLLindenbaum I`**: syntactic inter-provability
   `CPLFormula.provEquiv`, well-definedness of quotient operations `[α] ⊕ [β] = [α ∸ ¬β]`,
   `¬[α] = [¬α]`, `⊥ = [¬(γ ∸ γ)]`, and `κ [α] = [½α]`, the `ContinuousAlgebra (CPLLindenbaum I)`
   instance, characterization of provable formulas via `[α] = ¬⊥`, consistency/nontriviality, and
   the universal homomorphism `CPLLindenbaum.lift` into any continuous algebra.

## Main declarations

- `Papers.arxiv_2501_13114.CPLFormula`, `Papers.arxiv_2501_13114.LukFormula`,
  `Papers.arxiv_2501_13114.LukFormula.toCPLFormula`,
  `Papers.arxiv_2501_13114.LukFormula.substCPL`.
- `Papers.arxiv_2501_13114.CPLFormula.eval`, `Papers.arxiv_2501_13114.CPLFormula.eval_unique`,
  `Papers.arxiv_2501_13114.LukFormula.eval`, `Papers.arxiv_2501_13114.LukFormula.eval_unique`.
- `Papers.arxiv_2501_13114.CPLFormula.IsModel`,
  `Papers.arxiv_2501_13114.CPLFormula.SemEntails`,
  `Papers.arxiv_2501_13114.CPLFormula.IsTautology`,
  `Papers.arxiv_2501_13114.LukFormula.IsModel`,
  `Papers.arxiv_2501_13114.LukFormula.SemEntails`,
  `Papers.arxiv_2501_13114.LukFormula.IsTautology`.
- `Papers.arxiv_2501_13114.CPLFormula.evalAlg`,
  `Papers.arxiv_2501_13114.CPLFormula.evalDual`,
  `Papers.arxiv_2501_13114.CPLFormula.val_eval_tsub_neg`,
  `Papers.arxiv_2501_13114.CPLFormula.ofDualContinuous_evalDual_unitInterval`.
- `Papers.arxiv_2501_13114.CPLFormula.IsAxiom`,
  `Papers.arxiv_2501_13114.CPLFormula.IsDeduction`,
  `Papers.arxiv_2501_13114.CPLFormula.Provable`,
  `Papers.arxiv_2501_13114.CPLFormula.Derivable`,
  `Papers.arxiv_2501_13114.CPLFormula.Provable.semEntails`,
  `Papers.arxiv_2501_13114.LukFormula.IsAxiom`,
  `Papers.arxiv_2501_13114.LukFormula.IsDeduction`,
  `Papers.arxiv_2501_13114.LukFormula.Provable`.
- `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_swap`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_self`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_suffix`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_neg_neg_left`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_neg_neg`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_neg_comm`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_tsub_neg_neg_right`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_neg_neg_tsub`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_neg_tsub_neg`.
- `Papers.arxiv_2501_13114.CPLFormula.provEquiv`,
  `Papers.arxiv_2501_13114.cPLLindenbaumSetoid`,
  `Papers.arxiv_2501_13114.CPLLindenbaum`,
  `Papers.arxiv_2501_13114.instContinuousAlgebraCPLLindenbaum`,
  `Papers.arxiv_2501_13114.CPLFormula.provable_empty_iff_mk_eq_mvOne`,
  `Papers.arxiv_2501_13114.CPLLindenbaum.lift`,
  `Papers.arxiv_2501_13114.CPLLindenbaum.homEquiv`.

## Source correspondence

Corresponds to Subsection 2.1 (lines 233–398) of
`Continuous_algebra_1.tex`:
- Languages $\mathscr{L}$ and $\mathscr{L}'$ (lines 234–235): `CPLFormula`, `LukFormula`,
  `LukFormula.toCPLFormula`.
- Truth assignments, models, and semantic consequence $\vDash, \vDash'$ (lines 236–245):
  `CPLFormula.eval`, `CPLFormula.eval_unique`, `CPLFormula.IsModel`, `CPLFormula.SemEntails`,
  `CPLFormula.IsTautology`, `LukFormula.eval`, `LukFormula.eval_unique`, `LukFormula.IsModel`,
  `LukFormula.SemEntails`, `LukFormula.IsTautology`.
- Axiom schemata `\label{A1}`–`\label{A6}`, formal deductions, and $\vdash, \vdash'$ (lines
  246–271): `CPLFormula.IsAxiom`, `CPLFormula.IsDeduction`, `CPLFormula.Provable`,
  `LukFormula.IsAxiom`, `LukFormula.IsDeduction`, `LukFormula.Provable`.
- Proposition 2.3 (`\label{p2.4}`, `\label{2.4.1}`–`\label{2.4.9}`, lines 272–286):
  `CPLFormula.provable_tsub_swap` through `CPLFormula.provable_neg_tsub_neg`.
- Equivalence relation $\equiv$ and quotient $\mathscr{L}/\!\equiv$ (lines 288–303):
  `CPLFormula.provEquiv`, `cPLLindenbaumSetoid`, `CPLLindenbaum`.
- Theorem 2.2 and substitution claims (lines 304–387): `LukFormula.IsDeduction.map_substCPL`,
  `LukFormula.Provable.substCPL`, `CPLFormula.provEquiv.tsub`, `CPLFormula.provEquiv.neg`,
  `CPLFormula.provEquiv.half`, `CPLFormula.provEquiv_neg_tsub_self`,
  `CPLFormula.provEquiv_half_tsub_neg_neg_half`, `instContinuousAlgebraCPLLindenbaum`,
  `CPLLindenbaum.mk_c8_eq_mvOne`.
- Remark on `[1, 0]` truth values (line 388): `CPLFormula.val_eval_tsub_neg`,
  `CPLFormula.ofDualContinuous_evalDual_unitInterval`.
- Proposition 2.4 (lines 389–398): `CPLFormula.provable_empty_iff_mk_eq_mvOne`,
  `CPLFormula.provable_empty_iff_mk_eq_mvNeg_mvZero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_13114

/-! ### Section 1: Propositional Languages `CPLFormula` and `LukFormula` -/

/-- Well-formed formulas of Continuous Propositional Logic (CPL) over a variable index type `I`,
freely generated by propositional variables `var i`, truncated subtraction `tsub α β`
($\alpha \mathbin{\dot{-}} \beta$), negation `neg α` ($\neg\alpha$), and halving `half α`
($\tfrac{1}{2}\alpha$). -/
inductive CPLFormula (I : Type*) where
  /-- Propositional variable $P_i$. -/
  | var (i : I) : CPLFormula I
  /-- Binary connective $\alpha \mathbin{\dot{-}} \beta$. -/
  | tsub (α β : CPLFormula I) : CPLFormula I
  /-- Negation connective $\neg\alpha$. -/
  | neg (α : CPLFormula I) : CPLFormula I
  /-- Halving connective $\tfrac{1}{2}\alpha$. -/
  | half (α : CPLFormula I) : CPLFormula I
  deriving DecidableEq

/-- Well-formed formulas of Łukasiewicz propositional logic over a variable index type `I`, freely
generated by propositional variables `var i`, truncated subtraction `tsub α β`
($\alpha \mathbin{\dot{-}} \beta$), and negation `neg α` ($\neg\alpha$). -/
inductive LukFormula (I : Type*) where
  /-- Propositional variable $P_i$. -/
  | var (i : I) : LukFormula I
  /-- Binary connective $\alpha \mathbin{\dot{-}} \beta$. -/
  | tsub (α β : LukFormula I) : LukFormula I
  /-- Negation connective $\neg\alpha$. -/
  | neg (α : LukFormula I) : LukFormula I
  deriving DecidableEq

namespace CPLFormula

section Syntax

variable {I J K : Type*}

/-- Leftmost propositional variable occurring in a `CPLFormula`, witnessing that any inhabited
formula space has a nonempty variable index type. -/
def firstVar : CPLFormula I → I
  | .var i => i
  | .tsub α _ => α.firstVar
  | .neg α => α.firstVar
  | .half α => α.firstVar

/-- Every CPL formula over `I` witnesses `Nonempty I`. -/
theorem nonempty_index (α : CPLFormula I) : Nonempty I := ⟨α.firstVar⟩

/-- Rename propositional variables along `f : I → J`. -/
def map (f : I → J) : CPLFormula I → CPLFormula J
  | .var i => .var (f i)
  | .tsub α β => .tsub (α.map f) (β.map f)
  | .neg α => .neg (α.map f)
  | .half α => .half (α.map f)

@[simp, grind =] theorem map_var (f : I → J) (i : I) : (var i).map f = var (f i) := rfl
@[simp, grind =] theorem map_tsub (f : I → J) (α β : CPLFormula I) :
    (tsub α β).map f = tsub (α.map f) (β.map f) := rfl
@[simp, grind =] theorem map_neg (f : I → J) (α : CPLFormula I) :
    (neg α).map f = neg (α.map f) := rfl
@[simp, grind =] theorem map_half (f : I → J) (α : CPLFormula I) :
    (half α).map f = half (α.map f) := rfl

@[simp, grind =] theorem map_id (α : CPLFormula I) : α.map _root_.id = α := by
  induction α <;> simp_all

theorem map_map (g : J → K) (f : I → J) (α : CPLFormula I) :
    (α.map f).map g = α.map (g ∘ f) := by
  induction α <;> simp_all

/-- Simultaneous substitution of CPL formulas `σ : I → CPLFormula J` for propositional variables. -/
def bind (σ : I → CPLFormula J) : CPLFormula I → CPLFormula J
  | .var i => σ i
  | .tsub α β => .tsub (α.bind σ) (β.bind σ)
  | .neg α => .neg (α.bind σ)
  | .half α => .half (α.bind σ)

@[simp, grind =] theorem bind_var (σ : I → CPLFormula J) (i : I) : (var i).bind σ = σ i := rfl
@[simp, grind =] theorem bind_tsub (σ : I → CPLFormula J) (α β : CPLFormula I) :
    (tsub α β).bind σ = tsub (α.bind σ) (β.bind σ) := rfl
@[simp, grind =] theorem bind_neg (σ : I → CPLFormula J) (α : CPLFormula I) :
    (neg α).bind σ = neg (α.bind σ) := rfl
@[simp, grind =] theorem bind_half (σ : I → CPLFormula J) (α : CPLFormula I) :
    (half α).bind σ = half (α.bind σ) := rfl
@[simp, grind =] theorem bind_pure (α : CPLFormula I) : α.bind var = α := by
  induction α <;> simp_all

theorem bind_bind (τ : J → CPLFormula K) (σ : I → CPLFormula J) (α : CPLFormula I) :
    (α.bind σ).bind τ = α.bind (fun i ↦ (σ i).bind τ) := by induction α <;> simp_all

theorem map_eq_bind (f : I → J) (α : CPLFormula I) :
    α.map f = α.bind (fun i ↦ var (f i)) := by induction α <;> simp_all

end Syntax
end CPLFormula

namespace LukFormula
section Syntax
variable {I J : Type*}

/-- Canonical syntactic inclusion $\mathscr{L}' \hookrightarrow \mathscr{L}$ viewing a halving-free
Łukasiewicz formula as a CPL formula. -/
def toCPLFormula : LukFormula I → CPLFormula I
  | .var i => .var i
  | .tsub α β => .tsub α.toCPLFormula β.toCPLFormula
  | .neg α => .neg α.toCPLFormula

@[simp, grind =] theorem toCPLFormula_var (i : I) : (var i).toCPLFormula = .var i := rfl
@[simp, grind =] theorem toCPLFormula_tsub (α β : LukFormula I) :
    (tsub α β).toCPLFormula = .tsub α.toCPLFormula β.toCPLFormula := rfl
@[simp, grind =] theorem toCPLFormula_neg (α : LukFormula I) :
    (neg α).toCPLFormula = .neg α.toCPLFormula := rfl

/-- The syntactic inclusion `LukFormula.toCPLFormula` is injective. -/
theorem toCPLFormula_injective : Function.Injective (toCPLFormula (I := I)) := by
  intro α β h
  induction α generalizing β with
  | var i =>
    cases β <;> simp only [toCPLFormula, CPLFormula.var.injEq, reduceCtorEq] at h
    exact congrArg var h
  | tsub α₁ α₂ ih₁ ih₂ =>
    cases β with
    | tsub β₁ β₂ =>
      simp only [toCPLFormula, CPLFormula.tsub.injEq] at h
      exact congrArg₂ tsub (ih₁ h.1) (ih₂ h.2)
    | _ => simp only [toCPLFormula, reduceCtorEq] at h
  | neg α ih =>
    cases β with
    | neg β =>
      simp only [toCPLFormula, CPLFormula.neg.injEq] at h
      exact congrArg neg (ih h)
    | _ => simp only [toCPLFormula, reduceCtorEq] at h

/-- Substitute arbitrary CPL formulas `σ : I → CPLFormula J` for the variables of a Łukasiewicz
formula `α : LukFormula I`. -/
def substCPL (σ : I → CPLFormula J) : LukFormula I → CPLFormula J
  | .var i => σ i
  | .tsub α β => .tsub (α.substCPL σ) (β.substCPL σ)
  | .neg α => .neg (α.substCPL σ)

@[simp, grind =] theorem substCPL_var (σ : I → CPLFormula J) (i : I) :
    (var i).substCPL σ = σ i := rfl
@[simp, grind =] theorem substCPL_tsub (σ : I → CPLFormula J) (α β : LukFormula I) :
    (tsub α β).substCPL σ = .tsub (α.substCPL σ) (β.substCPL σ) := rfl
@[simp, grind =] theorem substCPL_neg (σ : I → CPLFormula J) (α : LukFormula I) :
    (neg α).substCPL σ = .neg (α.substCPL σ) := rfl

theorem substCPL_eq_bind_toCPLFormula (σ : I → CPLFormula J) (α : LukFormula I) :
    α.substCPL σ = α.toCPLFormula.bind σ := by induction α <;> simp_all

@[simp, grind =] theorem substCPL_var_eq_toCPLFormula (α : LukFormula I) :
    α.substCPL CPLFormula.var = α.toCPLFormula := by induction α <;> simp_all

end Syntax
end LukFormula

/-! ### Section 2: Truth Assignments, Models, Semantic Consequence, and `[1, 0]` Evaluation -/

namespace CPLFormula
section Semantics
variable {I J : Type*}

/-- Truth assignment $v : \mathscr{L} \to [0, 1]$ induced recursively by a variable valuation
$v_0 : I \to [0, 1]$. -/
noncomputable def eval (v₀ : I → Set.Icc (0 : ℝ) 1) : CPLFormula I → Set.Icc (0 : ℝ) 1
  | .var i => v₀ i
  | .tsub α β =>
    ⟨max 0 ((α.eval v₀).1 - (β.eval v₀).1), le_max_left 0 _,
      max_le zero_le_one (by linarith [(α.eval v₀).2.2, (β.eval v₀).2.1])⟩
  | .neg α => ⟨1 - (α.eval v₀).1, by linarith [(α.eval v₀).2.2], by linarith [(α.eval v₀).2.1]⟩
  | .half α => ⟨(α.eval v₀).1 / 2, by linarith [(α.eval v₀).2.1], by linarith [(α.eval v₀).2.2]⟩

@[simp, grind =] theorem eval_var (v₀ : I → Set.Icc (0 : ℝ) 1) (i : I) :
    (var i).eval v₀ = v₀ i := rfl
@[simp, grind =] theorem val_eval_tsub (v₀ : I → Set.Icc (0 : ℝ) 1) (α β : CPLFormula I) :
    ((tsub α β).eval v₀).1 = max 0 ((α.eval v₀).1 - (β.eval v₀).1) := rfl
@[simp, grind =] theorem val_eval_neg (v₀ : I → Set.Icc (0 : ℝ) 1) (α : CPLFormula I) :
    ((neg α).eval v₀).1 = 1 - (α.eval v₀).1 := rfl
@[simp, grind =] theorem val_eval_half (v₀ : I → Set.Icc (0 : ℝ) 1) (α : CPLFormula I) :
    ((half α).eval v₀).1 = (α.eval v₀).1 / 2 := rfl

/-- Uniqueness of the truth assignment $v : \mathscr{L} \to [0, 1]$ extending $v_0 : I \to [0, 1]$
and satisfying the recursive clauses for $\mathbin{\dot{-}}$, $\neg$, and $\tfrac{1}{2}$. -/
theorem eval_unique (v₀ : I → Set.Icc (0 : ℝ) 1) (v : CPLFormula I → Set.Icc (0 : ℝ) 1)
    (hvar : ∀ i : I, v (.var i) = v₀ i)
    (htsub : ∀ α β : CPLFormula I, (v (.tsub α β)).1 = max 0 ((v α).1 - (v β).1))
    (hneg : ∀ α : CPLFormula I, (v (.neg α)).1 = 1 - (v α).1)
    (hhalf : ∀ α : CPLFormula I, (v (.half α)).1 = (v α).1 / 2) : v = eval v₀ := by
  funext α
  induction α with
  | var i => exact hvar i
  | tsub α β ihα ihβ => apply Subtype.ext; rw [htsub, ihα, ihβ, val_eval_tsub]
  | neg α ih => apply Subtype.ext; rw [hneg, ih, val_eval_neg]
  | half α ih => apply Subtype.ext; rw [hhalf, ih, val_eval_half]

@[simp, grind =] theorem eval_map (v₀ : J → Set.Icc (0 : ℝ) 1) (f : I → J) (α : CPLFormula I) :
    (α.map f).eval v₀ = α.eval (v₀ ∘ f) := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => apply Subtype.ext; simp [ih₁, ih₂]
  | neg _ ih => apply Subtype.ext; simp [ih]
  | half _ ih => apply Subtype.ext; simp [ih]

@[simp, grind =] theorem eval_bind (v₀ : J → Set.Icc (0 : ℝ) 1) (σ : I → CPLFormula J)
    (α : CPLFormula I) : (α.bind σ).eval v₀ = α.eval (fun i ↦ (σ i).eval v₀) := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => apply Subtype.ext; simp [ih₁, ih₂]
  | neg _ ih => apply Subtype.ext; simp [ih]
  | half _ ih => apply Subtype.ext; simp [ih]

/-- Under any `[0, 1]` truth assignment, $v(\alpha \mathbin{\dot{-}} \neg\beta) =
\max\{0, v(\alpha) + v(\beta) - 1\}$, matching the binary operation of `[1, 0]`
(`UnitIntervalDual`). -/
theorem val_eval_tsub_neg (v₀ : I → Set.Icc (0 : ℝ) 1) (α β : CPLFormula I) :
    ((α.tsub β.neg).eval v₀).1 = max 0 ((α.eval v₀).1 + (β.eval v₀).1 - 1) := by
  rw [val_eval_tsub, val_eval_neg]; congr 1; ring

/-- A variable assignment `v₀` is a *model* of `Γ ⊆ CPLFormula I` (`v ⊨ Γ`) if every formula in `Γ`
evaluates to `0`. -/
def IsModel (v₀ : I → Set.Icc (0 : ℝ) 1) (Γ : Set (CPLFormula I)) : Prop :=
  ∀ α ∈ Γ, (α.eval v₀).1 = 0

theorem isModel_def (v₀ : I → Set.Icc (0 : ℝ) 1) (Γ : Set (CPLFormula I)) :
    IsModel v₀ Γ = (∀ α ∈ Γ, (α.eval v₀).1 = 0) := rfl
@[simp, grind =] theorem isModel_iff {v₀ : I → Set.Icc (0 : ℝ) 1} {Γ : Set (CPLFormula I)} :
    IsModel v₀ Γ ↔ ∀ α ∈ Γ, (α.eval v₀).1 = 0 := Iff.rfl

theorem isModel_iff_eval_eq_mvZero {v₀ : I → Set.Icc (0 : ℝ) 1} {Γ : Set (CPLFormula I)} :
    IsModel v₀ Γ ↔ ∀ α ∈ Γ, α.eval v₀ = MVAlgebra.mvZero := by
  refine ⟨fun h α hα ↦ Subtype.ext ((h α hα).trans coe_mvZero_icc.symm), fun h α hα ↦ ?_⟩
  rw [h α hα, coe_mvZero_icc]

@[grind =] theorem isModel_empty (v₀ : I → Set.Icc (0 : ℝ) 1) :
    IsModel v₀ (∅ : Set (CPLFormula I)) := fun _ h ↦ False.elim h
@[grind =] theorem isModel_singleton {v₀ : I → Set.Icc (0 : ℝ) 1} {α : CPLFormula I} :
    IsModel v₀ ({α} : Set (CPLFormula I)) ↔ (α.eval v₀).1 = 0 :=
  ⟨fun h ↦ h α rfl, fun h _ hβ ↦ hβ ▸ h⟩

/-- Semantic consequence `Γ ⊨ α` in CPL: every model of `Γ` evaluates `α` to `0`. -/
def SemEntails (Γ : Set (CPLFormula I)) (α : CPLFormula I) : Prop :=
  ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0

theorem semEntails_def (Γ : Set (CPLFormula I)) (α : CPLFormula I) :
    SemEntails Γ α = (∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0) := rfl
@[simp, grind =] theorem semEntails_iff {Γ : Set (CPLFormula I)} {α : CPLFormula I} :
    SemEntails Γ α ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0 := Iff.rfl

/-- `Γ ⊨ α` holds if and only if every model of `Γ` is a model of `{α}`. -/
theorem semEntails_iff_forall_isModel_singleton {Γ : Set (CPLFormula I)} {α : CPLFormula I} :
    SemEntails Γ α ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → IsModel v₀ {α} := by
  simp only [semEntails_iff, isModel_singleton]

/-- A CPL formula `α` is a *tautology* (`⊨ α`) if `∅ ⊨ α`, i.e., `(α.eval v₀).1 = 0` for all
assignments `v₀`. -/
def IsTautology (α : CPLFormula I) : Prop := SemEntails ∅ α

theorem isTautology_def (α : CPLFormula I) : IsTautology α = SemEntails ∅ α := rfl

@[simp, grind =] theorem isTautology_iff {α : CPLFormula I} :
    α.IsTautology ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, (α.eval v₀).1 = 0 :=
  ⟨fun h v₀ ↦ h v₀ (isModel_empty v₀), fun h v₀ _ ↦ h v₀⟩

/-- Algebraic evaluation of a CPL formula in any `ContinuousAlgebra A`, interpreting
$\alpha \mathbin{\dot{-}} \beta$ as $x \oplus \neg y$, $\neg\alpha$ as $\neg x$, and
$\tfrac{1}{2}\alpha$ as $\kappa x$. -/
def evalAlg {A : Type*} [ContinuousAlgebra A] (v : I → A) : CPLFormula I → A
  | .var i => v i
  | .tsub α β => MVAlgebra.mvAdd (α.evalAlg v) (MVAlgebra.mvNeg (β.evalAlg v))
  | .neg α => MVAlgebra.mvNeg (α.evalAlg v)
  | .half α => ContinuousAlgebra.kappa (α.evalAlg v)

@[simp, grind =] theorem evalAlg_var {A : Type*} [ContinuousAlgebra A] (v : I → A) (i : I) :
    (var i).evalAlg v = v i := rfl
@[simp, grind =] theorem evalAlg_tsub {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α β : CPLFormula I) :
    (tsub α β).evalAlg v = MVAlgebra.mvAdd (α.evalAlg v) (MVAlgebra.mvNeg (β.evalAlg v)) := rfl
@[simp, grind =] theorem evalAlg_neg {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α : CPLFormula I) :
    (neg α).evalAlg v = MVAlgebra.mvNeg (α.evalAlg v) := rfl
@[simp, grind =] theorem evalAlg_half {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α : CPLFormula I) :
    (half α).evalAlg v = ContinuousAlgebra.kappa (α.evalAlg v) := rfl

@[simp, grind =] theorem evalAlg_map {A : Type*} [ContinuousAlgebra A] (v : J → A) (f : I → J)
    (α : CPLFormula I) :
    (α.map f).evalAlg v = α.evalAlg (v ∘ f) := by
  induction α <;> simp_all

@[simp, grind =] theorem evalAlg_bind {A : Type*} [ContinuousAlgebra A] (v : J → A)
    (σ : I → CPLFormula J) (α : CPLFormula I) :
    (α.bind σ).evalAlg v = α.evalAlg (fun i ↦ (σ i).evalAlg v) := by
  induction α <;> simp_all

/-- Every MV-algebra homomorphism between continuous algebras commutes with `CPLFormula.evalAlg`. -/
theorem map_evalAlg {A B : Type*} [ContinuousAlgebra A] [ContinuousAlgebra B] (f : MVHom A B)
    (v : I → A) (α : CPLFormula I) :
    f (α.evalAlg v) = α.evalAlg (fun i ↦ f (v i)) := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => rw [evalAlg_tsub, f.map_mvAdd, f.map_mvNeg, ih₁, ih₂, evalAlg_tsub]
  | neg _ ih => rw [evalAlg_neg, f.map_mvNeg, ih, evalAlg_neg]
  | half _ ih => rw [evalAlg_half, mvHom_map_kappa, ih, evalAlg_half]

/-- Canonical algebraic evaluation of a CPL formula in the dual continuous algebra
`DualContinuous A` of any continuous algebra `A`. -/
def evalDual {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A) :
    CPLFormula I → DualContinuous A :=
  evalAlg v

@[simp, grind =] theorem evalDual_var {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A)
    (i : I) : (var i).evalDual v = v i := rfl
@[simp, grind =] theorem evalDual_tsub {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A)
    (α β : CPLFormula I) :
    (tsub α β).evalDual v = MVAlgebra.mvAdd (α.evalDual v) (MVAlgebra.mvNeg (β.evalDual v)) := rfl
@[simp, grind =] theorem evalDual_neg {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A)
    (α : CPLFormula I) : (neg α).evalDual v = MVAlgebra.mvNeg (α.evalDual v) := rfl
@[simp, grind =] theorem evalDual_half {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A)
    (α : CPLFormula I) : (half α).evalDual v = ContinuousAlgebra.kappa (α.evalDual v) := rfl

/-- `CPLFormula.evalDual` coincides definitionally with `CPLFormula.evalAlg` on
`DualContinuous A`. -/
theorem evalDual_eq_evalAlg {A : Type*} [ContinuousAlgebra A] (v : I → DualContinuous A)
    (α : CPLFormula I) : α.evalDual v = α.evalAlg v := rfl

/-- The negation isomorphism `dualContinuousNegEquiv A : A ≃ DualContinuous A` intertwines
`CPLFormula.evalAlg` on `A` with `CPLFormula.evalDual` on `DualContinuous A`. -/
theorem dualContinuousNegEquiv_evalAlg {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α : CPLFormula I) :
    dualContinuousNegEquiv A (α.evalAlg v) =
      α.evalDual (fun i ↦ dualContinuousNegEquiv A (v i)) := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ =>
    rw [evalAlg_tsub, dualContinuousNegEquiv_mvAdd, dualContinuousNegEquiv_mvNeg, ih₁, ih₂,
      evalDual_tsub]
  | neg _ ih => rw [evalAlg_neg, dualContinuousNegEquiv_mvNeg, ih, evalDual_neg]
  | half _ ih => rw [evalAlg_half, dualContinuousNegEquiv_kappa, ih, evalDual_half]

/-- Algebraic evaluation `evalDual` in `UnitIntervalDual` (`[1, 0]`) agrees identically with the
recursive truth assignment `CPLFormula.eval` on `Set.Icc (0 : ℝ) 1`. -/
theorem ofDualContinuous_evalDual_unitInterval (v₀ : I → Set.Icc (0 : ℝ) 1) (α : CPLFormula I) :
    ofDualContinuous (α.evalDual (fun i ↦ toDualContinuous (v₀ i))) = α.eval v₀ := by
  induction α with
  | var _ => rfl
  | tsub α β ihα ihβ =>
    apply Subtype.ext
    rw [evalDual_tsub, val_mvAdd_unitIntervalDual, val_mvNeg_unitIntervalDual, ihα, ihβ,
      val_eval_tsub]
    congr 1; ring
  | neg α ih => apply Subtype.ext; rw [evalDual_neg, val_mvNeg_unitIntervalDual, ih, val_eval_neg]
  | half α ih =>
    apply Subtype.ext; rw [evalDual_half, val_kappa_unitIntervalDual, ih, val_eval_half]

/-- A CPL formula evaluates to `0` under `v₀` if and only if its `UnitIntervalDual` evaluation
equals `MVAlgebra.mvOne` (whose underlying value in `[1, 0]` is `0`). -/
theorem eval_eq_zero_iff_evalDual_eq_mvOne (v₀ : I → Set.Icc (0 : ℝ) 1) (α : CPLFormula I) :
    (α.eval v₀).1 = 0 ↔
      α.evalDual (fun i ↦ toDualContinuous (v₀ i)) = (MVAlgebra.mvOne : UnitIntervalDual) := by
  rw [← ofDualContinuous_evalDual_unitInterval, ← ofDualContinuous.injective.eq_iff,
    Subtype.ext_iff, val_mvOne_unitIntervalDual]

/-- For any assignment `u : I → Set.Icc (0 : ℝ) 1` in `[0, 1]`, the truth value of `α` under
`i ↦ 1 - u i` equals `1 - (α.evalAlg u).1`. -/
theorem val_eval_mvNeg_eq_one_sub_evalAlg (u : I → Set.Icc (0 : ℝ) 1) (α : CPLFormula I) :
    (α.eval (fun i ↦ MVAlgebra.mvNeg (u i))).1 = 1 - (α.evalAlg u).1 := by
  have h1 : (fun i ↦ toDualContinuous (MVAlgebra.mvNeg (u i))) =
      (fun i ↦ unitIntervalDualEquiv (u i)) := rfl
  rw [← ofDualContinuous_evalDual_unitInterval, h1]
  change (ofDualContinuous (α.evalDual (fun i ↦ dualContinuousNegEquiv _ (u i)))).1 = _
  rw [← dualContinuousNegEquiv_evalAlg, ofDualContinuous_dualContinuousNegEquiv, coe_mvNeg_icc]

/-- A CPL formula `α` is a tautology (`⊨ α`) if and only if `α.evalAlg u = MVAlgebra.mvOne` for
every valuation `u : I → Set.Icc (0 : ℝ) 1` into the standard continuous chain `[0, 1]`. -/
theorem isTautology_iff_forall_evalAlg_unitInterval_eq_mvOne (α : CPLFormula I) :
    α.IsTautology ↔ ∀ u : I → Set.Icc (0 : ℝ) 1, α.evalAlg u = MVAlgebra.mvOne := by
  rw [isTautology_iff]
  refine ⟨fun h u ↦ ?_, fun h v₀ ↦ ?_⟩
  · have hv := h (fun i ↦ MVAlgebra.mvNeg (u i))
    rw [val_eval_mvNeg_eq_one_sub_evalAlg] at hv
    apply Subtype.ext; rw [coe_mvOne_icc]; linarith
  · have hu := congrArg Subtype.val (h (fun i ↦ MVAlgebra.mvNeg (v₀ i)))
    rw [coe_mvOne_icc] at hu
    have hv := val_eval_mvNeg_eq_one_sub_evalAlg (fun i ↦ MVAlgebra.mvNeg (v₀ i)) α
    have hneg : (fun i ↦ MVAlgebra.mvNeg (MVAlgebra.mvNeg (v₀ i))) = v₀ :=
      funext fun i ↦ MVAlgebra.mvNeg_neg (v₀ i)
    rw [hneg, hu, sub_self] at hv
    exact hv

end Semantics
end CPLFormula

namespace LukFormula
section Semantics
variable {I : Type*}

/-- Truth assignment $v' : \mathscr{L}' \to [0, 1]$ induced recursively by $v_0 : I \to [0, 1]$. -/
noncomputable def eval (v₀ : I → Set.Icc (0 : ℝ) 1) : LukFormula I → Set.Icc (0 : ℝ) 1
  | .var i => v₀ i
  | .tsub α β =>
    ⟨max 0 ((α.eval v₀).1 - (β.eval v₀).1), le_max_left 0 _,
      max_le zero_le_one (by linarith [(α.eval v₀).2.2, (β.eval v₀).2.1])⟩
  | .neg α => ⟨1 - (α.eval v₀).1, by linarith [(α.eval v₀).2.2], by linarith [(α.eval v₀).2.1]⟩

@[simp, grind =] theorem eval_var (v₀ : I → Set.Icc (0 : ℝ) 1) (i : I) :
    (var i).eval v₀ = v₀ i := rfl
@[simp, grind =] theorem val_eval_tsub (v₀ : I → Set.Icc (0 : ℝ) 1) (α β : LukFormula I) :
    ((tsub α β).eval v₀).1 = max 0 ((α.eval v₀).1 - (β.eval v₀).1) := rfl
@[simp, grind =] theorem val_eval_neg (v₀ : I → Set.Icc (0 : ℝ) 1) (α : LukFormula I) :
    ((neg α).eval v₀).1 = 1 - (α.eval v₀).1 := rfl

/-- Uniqueness of the Łukasiewicz truth assignment $v' : \mathscr{L}' \to [0, 1]$ extending
$v_0 : I \to [0, 1]$. -/
theorem eval_unique (v₀ : I → Set.Icc (0 : ℝ) 1) (v' : LukFormula I → Set.Icc (0 : ℝ) 1)
    (hvar : ∀ i : I, v' (.var i) = v₀ i)
    (htsub : ∀ α β : LukFormula I, (v' (.tsub α β)).1 = max 0 ((v' α).1 - (v' β).1))
    (hneg : ∀ α : LukFormula I, (v' (.neg α)).1 = 1 - (v' α).1) : v' = eval v₀ := by
  funext α
  induction α with
  | var i => exact hvar i
  | tsub α β ihα ihβ => apply Subtype.ext; rw [htsub, ihα, ihβ, val_eval_tsub]
  | neg α ih => apply Subtype.ext; rw [hneg, ih, val_eval_neg]

@[simp, grind =] theorem eval_toCPLFormula (v₀ : I → Set.Icc (0 : ℝ) 1) (α : LukFormula I) :
    α.toCPLFormula.eval v₀ = α.eval v₀ := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => apply Subtype.ext; simp [ih₁, ih₂]
  | neg _ ih => apply Subtype.ext; simp [ih]

@[simp, grind =] theorem eval_substCPL {J : Type*} (v₀ : J → Set.Icc (0 : ℝ) 1)
    (σ : I → CPLFormula J) (α : LukFormula I) :
    (α.substCPL σ).eval v₀ = α.eval (fun i ↦ (σ i).eval v₀) := by
  rw [substCPL_eq_bind_toCPLFormula, CPLFormula.eval_bind, eval_toCPLFormula]

/-- Modelhood `v ⊨' Γ` for a set of Łukasiewicz formulas `Γ ⊆ LukFormula I`. -/
def IsModel (v₀ : I → Set.Icc (0 : ℝ) 1) (Γ : Set (LukFormula I)) : Prop :=
  ∀ α ∈ Γ, (α.eval v₀).1 = 0

theorem isModel_def (v₀ : I → Set.Icc (0 : ℝ) 1) (Γ : Set (LukFormula I)) :
    IsModel v₀ Γ = (∀ α ∈ Γ, (α.eval v₀).1 = 0) := rfl
@[simp, grind =] theorem isModel_iff {v₀ : I → Set.Icc (0 : ℝ) 1} {Γ : Set (LukFormula I)} :
    IsModel v₀ Γ ↔ ∀ α ∈ Γ, (α.eval v₀).1 = 0 := Iff.rfl

/-- Semantic consequence `Γ ⊨' α` in Łukasiewicz logic. -/
def SemEntails (Γ : Set (LukFormula I)) (α : LukFormula I) : Prop :=
  ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0

theorem semEntails_def (Γ : Set (LukFormula I)) (α : LukFormula I) :
    SemEntails Γ α = (∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0) := rfl
@[simp, grind =] theorem semEntails_iff {Γ : Set (LukFormula I)} {α : LukFormula I} :
    SemEntails Γ α ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → (α.eval v₀).1 = 0 := Iff.rfl

/-- `Γ ⊨' α` holds if and only if every model of `Γ` is a model of `{α}`. -/
theorem semEntails_iff_forall_isModel_singleton {Γ : Set (LukFormula I)} {α : LukFormula I} :
    SemEntails Γ α ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, IsModel v₀ Γ → IsModel v₀ {α} :=
  ⟨fun h v₀ hv _ hβ ↦ hβ ▸ h v₀ hv, fun h v₀ hv ↦ h v₀ hv α rfl⟩

/-- Tautology predicate `⊨' α` for Łukasiewicz formulas. -/
def IsTautology (α : LukFormula I) : Prop := SemEntails ∅ α

theorem isTautology_def (α : LukFormula I) : IsTautology α = SemEntails ∅ α := rfl
@[simp, grind =] theorem isTautology_iff {α : LukFormula I} :
    α.IsTautology ↔ ∀ v₀ : I → Set.Icc (0 : ℝ) 1, (α.eval v₀).1 = 0 :=
  ⟨fun h v₀ ↦ h v₀ fun _ hmem ↦ False.elim hmem, fun h v₀ _ ↦ h v₀⟩

/-- `CPLFormula.SemEntails` is conservative over `LukFormula.SemEntails` along `toCPLFormula`. -/
theorem semEntails_iff_toCPLFormula {Γ : Set (LukFormula I)} {α : LukFormula I} :
    SemEntails Γ α ↔ CPLFormula.SemEntails (toCPLFormula '' Γ) α.toCPLFormula := by
  simp only [semEntails_iff, CPLFormula.semEntails_iff, isModel_iff, CPLFormula.isModel_iff,
    Set.forall_mem_image, eval_toCPLFormula]

end Semantics
end LukFormula

/-! ### Section 3: Axiom Schemata A1–A6, Formal Deductions, and Syntactic Consequence -/

section GenericDeductionHelpers

private def isDedSeq {F : Type*} (isAx : F → Prop) (op : F → F → F) (Γ : Set F)
    (d : List F) : Prop :=
  ∀ i : Fin d.length,
    isAx d[i] ∨ d[i] ∈ Γ ∨
      ∃ (j k : Fin d.length), j.1 < i.1 ∧ k.1 < i.1 ∧ d[j] = op d[i] d[k]

private lemma isDedSeq_append {F : Type*} {isAx : F → Prop} {op : F → F → F} {Γ : Set F}
    {d₁ d₂ : List F} (h₁ : isDedSeq isAx op Γ d₁) (h₂ : isDedSeq isAx op Γ d₂) :
    isDedSeq isAx op Γ (d₁ ++ d₂) := by
  intro ⟨i, hi_tot⟩
  have hlen : (d₁ ++ d₂).length = d₁.length + d₂.length := List.length_append
  by_cases hi : i < d₁.length
  · simp only [Fin.getElem_fin, List.getElem_append_left hi]
    rcases h₁ ⟨i, hi⟩ with hax | hmem | ⟨⟨j, hj_len⟩, ⟨k, hk_len⟩, hj, hk, hmp⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl hmem)
    · refine Or.inr (Or.inr ⟨⟨j, hlen ▸ by omega⟩, ⟨k, hlen ▸ by omega⟩, hj, hk, ?_⟩)
      simp only [Fin.getElem_fin] at hmp ⊢
      rw [List.getElem_append_left hj_len, List.getElem_append_left hk_len, hmp]
  · have hge : d₁.length ≤ i := Nat.le_of_not_lt hi
    have hi₂ : i - d₁.length < d₂.length := by omega
    simp only [Fin.getElem_fin, List.getElem_append_right hge]
    rcases h₂ ⟨i - d₁.length, hi₂⟩ with hax | hmem | ⟨⟨j, hj_len⟩, ⟨k, hk_len⟩, hj, hk, hmp⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl hmem)
    · refine Or.inr (Or.inr ⟨⟨d₁.length + j, hlen ▸ by omega⟩, ⟨d₁.length + k, hlen ▸ by omega⟩,
        by dsimp only at hj ⊢; omega, by dsimp only at hk ⊢; omega, ?_⟩)
      simp only [Fin.getElem_fin] at hmp ⊢
      rw [List.getElem_append_right (Nat.le_add_right _ _),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simpa only [Nat.add_sub_cancel_left] using hmp

private lemma exists_isDedSeq_mp {F : Type*} {isAx : F → Prop} {op : F → F → F} {Γ : Set F}
    {φ ψ : F}
    (h₁ : ∃ (d : List F) (hd : d ≠ []), isDedSeq isAx op Γ d ∧ d.getLast hd = op φ ψ)
    (h₂ : ∃ (d : List F) (hd : d ≠ []), isDedSeq isAx op Γ d ∧ d.getLast hd = ψ) :
    ∃ (d : List F) (hd : d ≠ []), isDedSeq isAx op Γ d ∧ d.getLast hd = φ := by
  rcases h₁ with ⟨d₁, hd₁, hded₁, hlast₁⟩
  rcases h₂ with ⟨d₂, hd₂, hded₂, hlast₂⟩
  let d₁₂ := d₁ ++ d₂
  have hded₁₂ := isDedSeq_append hded₁ hded₂
  have hl₁ : 0 < d₁.length := List.length_pos_iff.mpr hd₁
  have hl₂ : 0 < d₂.length := List.length_pos_iff.mpr hd₂
  have hlen₁₂ : d₁₂.length = d₁.length + d₂.length := List.length_append
  have hne : d₁₂ ++ [φ] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  refine ⟨d₁₂ ++ [φ], hne, fun ⟨i, hi_tot⟩ ↦ ?_, by simp⟩
  have hlen_tot : (d₁₂ ++ [φ]).length = d₁₂.length + 1 := List.length_append
  by_cases hi : i < d₁₂.length
  · simp only [Fin.getElem_fin, List.getElem_append_left hi]
    rcases hded₁₂ ⟨i, hi⟩ with hax | hmem | ⟨⟨j, hj_len⟩, ⟨k, hk_len⟩, hj, hk, hmp⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl hmem)
    · refine Or.inr (Or.inr ⟨⟨j, hlen_tot ▸ Nat.lt_succ_of_lt hj_len⟩,
        ⟨k, hlen_tot ▸ Nat.lt_succ_of_lt hk_len⟩, hj, hk, ?_⟩)
      simp only [Fin.getElem_fin] at hmp ⊢
      rw [List.getElem_append_left hj_len, List.getElem_append_left hk_len, hmp]
  · have hi_eq : i = d₁₂.length := by omega
    subst hi_eq
    simp only [Fin.getElem_fin, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    have hj_lt : d₁.length - 1 < d₁₂.length := by omega
    have hk_lt : d₁.length + d₂.length - 1 < d₁₂.length := by omega
    refine Or.inr (Or.inr ⟨⟨d₁.length - 1, hlen_tot ▸ by omega⟩,
      ⟨d₁.length + d₂.length - 1, hlen_tot ▸ by omega⟩,
      by dsimp only; omega, by dsimp only; omega, ?_⟩)
    simp only [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt]
    have heq₁ : d₁₂[d₁.length - 1] = op φ ψ := by
      change (d₁ ++ d₂)[d₁.length - 1] = op φ ψ
      rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hd₁, hlast₁]
    have heq₂ : d₁₂[d₁.length + d₂.length - 1] = ψ := by
      change (d₁ ++ d₂)[d₁.length + d₂.length - 1] = ψ
      rw [List.getElem_append_right (by omega)]
      have hsub : d₁.length + d₂.length - 1 - d₁.length = d₂.length - 1 := by omega
      simp only [hsub, ← List.getLast_eq_getElem hd₂, hlast₂]
    rw [heq₁, heq₂]

private lemma rec_of_isDedSeq {F : Type*} {isAx : F → Prop} {op : F → F → F} {Γ : Set F}
    {P : F → Prop} (hAx : ∀ a, isAx a → P a) (hHyp : ∀ a ∈ Γ, P a)
    (hMp : ∀ a b, P (op a b) → P b → P a) {d : List F} (hd : d ≠ [])
    (hded : isDedSeq isAx op Γ d) : P (d.getLast hd) := by
  have hall : ∀ (m : ℕ) (hm : m < d.length), P d[m] := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases hded ⟨m, hm⟩ with hax | hmem | ⟨j, k, hj, hk, hmp⟩
      · exact hAx _ hax
      · exact hHyp _ hmem
      · have dj := ih j.1 hj j.2
        rw [show d[j.1] = d[j] from rfl, hmp] at dj
        exact hMp _ _ dj (ih k.1 hk k.2)
  have hpos : 0 < d.length := List.length_pos_iff.mpr hd
  simpa only [← List.getLast_eq_getElem hd] using
    hall (d.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)

end GenericDeductionHelpers

namespace CPLFormula
section ProofTheory
variable {I J : Type*}

/-- Instances of the six Hilbert axiom schemata A1–A6 of Continuous Propositional Logic. -/
inductive IsAxiom : CPLFormula I → Prop where
  /-- Schema A1: $(\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}} \alpha$. -/
  | ax1 (α β : CPLFormula I) : IsAxiom ((α.tsub β).tsub α)
  /-- Schema A2: $((\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}}
  (\alpha \mathbin{\dot{-}} \gamma)) \mathbin{\dot{-}} (\gamma \mathbin{\dot{-}} \beta)$. -/
  | ax2 (α β γ : CPLFormula I) : IsAxiom (((α.tsub β).tsub (α.tsub γ)).tsub (γ.tsub β))
  /-- Schema A3: $(\alpha \mathbin{\dot{-}} (\alpha \mathbin{\dot{-}} \beta)) \mathbin{\dot{-}}
  (\beta \mathbin{\dot{-}} (\beta \mathbin{\dot{-}} \alpha))$. -/
  | ax3 (α β : CPLFormula I) : IsAxiom ((α.tsub (α.tsub β)).tsub (β.tsub (β.tsub α)))
  /-- Schema A4: $(\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}}
  (\neg\beta \mathbin{\dot{-}} \neg\alpha)$. -/
  | ax4 (α β : CPLFormula I) : IsAxiom ((α.tsub β).tsub (β.neg.tsub α.neg))
  /-- Schema A5: $\tfrac{1}{2}\alpha \mathbin{\dot{-}}
  (\alpha \mathbin{\dot{-}} \tfrac{1}{2}\alpha)$. -/
  | ax5 (α : CPLFormula I) : IsAxiom (α.half.tsub (α.tsub α.half))
  /-- Schema A6: $(\alpha \mathbin{\dot{-}} \tfrac{1}{2}\alpha) \mathbin{\dot{-}}
  \tfrac{1}{2}\alpha$. -/
  | ax6 (α : CPLFormula I) : IsAxiom ((α.tsub α.half).tsub α.half)

/-- Simultaneous substitution preserves CPL axiom instances. -/
theorem IsAxiom.bind {α : CPLFormula I} (h : α.IsAxiom) (σ : I → CPLFormula J) :
    (α.bind σ).IsAxiom := by
  cases h with
  | ax1 a b => exact .ax1 (a.bind σ) (b.bind σ)
  | ax2 a b c => exact .ax2 (a.bind σ) (b.bind σ) (c.bind σ)
  | ax3 a b => exact .ax3 (a.bind σ) (b.bind σ)
  | ax4 a b => exact .ax4 (a.bind σ) (b.bind σ)
  | ax5 a => exact .ax5 (a.bind σ)
  | ax6 a => exact .ax6 (a.bind σ)

/-- Variable renaming preserves CPL axiom instances. -/
theorem IsAxiom.map {α : CPLFormula I} (h : α.IsAxiom) (f : I → J) :
    (α.map f).IsAxiom := by rw [map_eq_bind]; exact h.bind _

/-- A finite sequence `d : List (CPLFormula I)` is a *formal deduction* from `Γ` if every entry
`d[i]` is either an instance of A1–A6, an element of `Γ`, or obtained from earlier entries
`j, k < i` via reversed modus ponens `d[j] = d[i] ∸ d[k]`. -/
def IsDeduction (Γ : Set (CPLFormula I)) (d : List (CPLFormula I)) : Prop :=
  ∀ i : Fin d.length,
    d[i].IsAxiom ∨ d[i] ∈ Γ ∨
      ∃ (j k : Fin d.length), j.1 < i.1 ∧ k.1 < i.1 ∧ d[j] = tsub d[i] d[k]

theorem isDeduction_def (Γ : Set (CPLFormula I)) (d : List (CPLFormula I)) :
    IsDeduction Γ d =
      (∀ i : Fin d.length,
        d[i].IsAxiom ∨ d[i] ∈ Γ ∨
          ∃ (j k : Fin d.length), j.1 < i.1 ∧ k.1 < i.1 ∧ d[j] = tsub d[i] d[k]) := rfl

/-- Syntactic consequence `Γ ⊢ α` in CPL: there exists a non-empty formal deduction from `Γ` whose
last formula is `α`. -/
def Provable (Γ : Set (CPLFormula I)) (α : CPLFormula I) : Prop :=
  ∃ (d : List (CPLFormula I)) (hd : d ≠ []), IsDeduction Γ d ∧ d.getLast hd = α

theorem provable_def (Γ : Set (CPLFormula I)) (α : CPLFormula I) :
    Provable Γ α =
      (∃ (d : List (CPLFormula I)) (hd : d ≠ []), IsDeduction Γ d ∧ d.getLast hd = α) := rfl

/-- Equivalence of `CPLFormula.Provable` with finite indexed sequences `(α_i : i < n)`. -/
theorem provable_iff_exists_fin_seq (Γ : Set (CPLFormula I)) (α : CPLFormula I) :
    Provable Γ α ↔
      ∃ (n : ℕ) (hn : 0 < n) (seq : Fin n → CPLFormula I),
        (∀ i : Fin n,
          (seq i).IsAxiom ∨ seq i ∈ Γ ∨
            ∃ (j k : Fin n), j.1 < i.1 ∧ k.1 < i.1 ∧ seq j = tsub (seq i) (seq k)) ∧
        seq ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = α := by
  refine ⟨fun ⟨d, hd, hded, hlast⟩ ↦ ?_, fun ⟨n, hn, seq, hded, hlast⟩ ↦ ?_⟩
  · have hpos : 0 < d.length := List.length_pos_iff.mpr hd
    refine ⟨d.length, hpos, fun i ↦ d[i], hded, ?_⟩
    change d[d.length - 1] = α
    rwa [← List.getLast_eq_getElem hd]
  · let d := List.ofFn seq
    have hlen : d.length = n := List.length_ofFn
    have hd : d ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hn)
    refine ⟨d, hd, fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · let i' : Fin n := ⟨i, hlen ▸ hi⟩
      simp only [Fin.getElem_fin, List.getElem_ofFn, d]
      rcases hded i' with hax | hmem | ⟨⟨j, hj_n⟩, ⟨k, hk_n⟩, hj, hk, hmp⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl hmem)
      · exact Or.inr (Or.inr ⟨⟨j, hlen.symm ▸ hj_n⟩, ⟨k, hlen.symm ▸ hk_n⟩, hj, hk, hmp⟩)
    · simp only [List.getLast_eq_getElem hd, List.getElem_ofFn, d]
      convert hlast using 2
      exact Fin.ext (by simp)

/-- Inductive Hilbert derivability predicate for CPL, equivalent to `CPLFormula.Provable`. -/
inductive Derivable (Γ : Set (CPLFormula I)) : CPLFormula I → Prop where
  /-- Every instance of A1–A6 is derivable. -/
  | ax {α : CPLFormula I} : α.IsAxiom → Derivable Γ α
  /-- Every hypothesis in `Γ` is derivable. -/
  | hyp {α : CPLFormula I} : α ∈ Γ → Derivable Γ α
  /-- Reversed modus ponens: from `α ∸ β` and `β`, derive `α`. -/
  | mp {α β : CPLFormula I} : Derivable Γ (α.tsub β) → Derivable Γ β → Derivable Γ α

/-- Inductive Hilbert derivability coincides with existence of a finite formal deduction. -/
@[simp, grind =] theorem derivable_iff_provable {Γ : Set (CPLFormula I)} {α : CPLFormula I} :
    Derivable Γ α ↔ Provable Γ α := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd, hded, hlast⟩ ↦ ?_⟩
  · induction h with
    | @ax φ hax =>
      refine ⟨[φ], List.cons_ne_nil _ _, fun ⟨i, hi⟩ ↦ ?_, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact Or.inl hax
    | @hyp φ hmem =>
      refine ⟨[φ], List.cons_ne_nil _ _, fun ⟨i, hi⟩ ↦ ?_, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact Or.inr (Or.inl hmem)
    | mp _ _ ih₁ ih₂ => exact exists_isDedSeq_mp ih₁ ih₂
  · exact hlast ▸ rec_of_isDedSeq (fun _ ↦ Derivable.ax) (fun _ ↦ Derivable.hyp)
      (fun _ _ ↦ Derivable.mp) hd hded

theorem Provable.ax {Γ : Set (CPLFormula I)} {α : CPLFormula I} (h : α.IsAxiom) :
    Provable Γ α := derivable_iff_provable.mp (.ax h)
theorem Provable.hyp {Γ : Set (CPLFormula I)} {α : CPLFormula I} (h : α ∈ Γ) :
    Provable Γ α := derivable_iff_provable.mp (.hyp h)
theorem Provable.mp {Γ : Set (CPLFormula I)} {α β : CPLFormula I}
    (h₁ : Provable Γ (α.tsub β)) (h₂ : Provable Γ β) : Provable Γ α :=
  derivable_iff_provable.mp (.mp (derivable_iff_provable.mpr h₁) (derivable_iff_provable.mpr h₂))

theorem Provable.mono {Γ Δ : Set (CPLFormula I)} {α : CPLFormula I} (hsub : Γ ⊆ Δ)
    (h : Provable Γ α) : Provable Δ α := by
  rw [← derivable_iff_provable] at h ⊢
  induction h with
  | ax hax => exact .ax hax
  | hyp hmem => exact .hyp (hsub hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem Provable.weaken_empty {Γ : Set (CPLFormula I)} {α : CPLFormula I}
    (h : Provable ∅ α) : Provable Γ α := h.mono (Set.empty_subset Γ)

theorem Provable.cut {Γ Δ : Set (CPLFormula I)} {α : CPLFormula I}
    (h : Provable Γ α) (hΓ : ∀ φ ∈ Γ, Provable Δ φ) : Provable Δ α := by
  rw [← derivable_iff_provable] at h ⊢
  induction h with
  | ax hax => exact .ax hax
  | hyp hmem => exact derivable_iff_provable.mpr (hΓ _ hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

theorem Provable.bind {Γ : Set (CPLFormula I)} {α : CPLFormula I}
    (h : Provable Γ α) (σ : I → CPLFormula J) :
    Provable ((fun φ ↦ φ.bind σ) '' Γ) (α.bind σ) := by
  rw [← derivable_iff_provable] at h ⊢
  induction h with
  | ax hax => exact .ax (hax.bind σ)
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every CPL axiom schema A1–A6 evaluates to `MVAlgebra.mvOne` in every `ContinuousAlgebra`. -/
theorem IsAxiom.evalAlg_eq_mvOne {A : Type*} [ContinuousAlgebra A] {α : CPLFormula I}
    (h : α.IsAxiom) (v : I → A) : α.evalAlg v = MVAlgebra.mvOne := by
  let wA : WajsbergAlgebra A := MVAlgebra.toWajsbergAlgebra A
  have hw (x y : A) : MVAlgebra.mvAdd y (MVAlgebra.mvNeg x) =
      @WajsbergAlgebra.wImp A wA x y := by
    change MVAlgebra.mvAdd y (MVAlgebra.mvNeg x) = MVAlgebra.mvImp x y
    rw [MVAlgebra.mvImp_def, MVAlgebra.mvAdd_comm]
  cases h with
  | ax1 a b =>
    simp only [evalAlg_tsub, hw]
    exact @WajsbergAlgebra.wLe_wImp_right A wA (b.evalAlg v) (a.evalAlg v)
  | ax2 a b c =>
    simp only [evalAlg_tsub, hw]
    exact @WajsbergAlgebra.wImp_trans A wA (b.evalAlg v) (c.evalAlg v) (a.evalAlg v)
  | ax3 a b =>
    simp only [evalAlg_tsub, hw]
    rw [@WajsbergAlgebra.wImp_comm_sup A wA (a.evalAlg v) (b.evalAlg v)]
    exact @WajsbergAlgebra.wImp_self A wA _
  | ax4 a b =>
    simp only [evalAlg_tsub, evalAlg_neg, hw]
    exact @WajsbergAlgebra.wImp_wNeg A wA (a.evalAlg v) (b.evalAlg v)
  | ax5 a =>
    simp only [evalAlg_tsub, evalAlg_half]
    rw [← ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (a.evalAlg v)]
    exact mvAdd_mvNeg_self_eq_mvOne _
  | ax6 a =>
    simp only [evalAlg_tsub, evalAlg_half]
    rw [← ContinuousAlgebra.kappa_eq_mvAdd_mvNeg_kappa (a.evalAlg v)]
    exact mvAdd_mvNeg_self_eq_mvOne _

/-- Algebraic soundness of CPL: if `Γ ⊢ α` and `v : I → A` maps every hypothesis in `Γ` to
`MVAlgebra.mvOne` in a continuous algebra `A`, then `α.evalAlg v = MVAlgebra.mvOne`. -/
theorem Provable.evalAlg_eq_mvOne {A : Type*} [ContinuousAlgebra A] {Γ : Set (CPLFormula I)}
    {α : CPLFormula I} (h : Provable Γ α) (v : I → A)
    (hv : ∀ φ ∈ Γ, φ.evalAlg v = MVAlgebra.mvOne) : α.evalAlg v = MVAlgebra.mvOne := by
  rw [← derivable_iff_provable] at h
  induction h with
  | ax hax => exact hax.evalAlg_eq_mvOne v
  | hyp hmem => exact hv _ hmem
  | mp _ _ ih₁ ih₂ =>
    rw [evalAlg_tsub, ih₂, MVAlgebra.mvNeg_one, MVAlgebra.mvAdd_zero] at ih₁; exact ih₁

/-- Soundness of CPL with respect to `[0, 1]` truth assignments: if `Γ ⊢ α`, then `Γ ⊨ α`. -/
theorem Provable.semEntails {Γ : Set (CPLFormula I)} {α : CPLFormula I}
    (h : Provable Γ α) : SemEntails Γ α := by
  intro v₀ hv₀
  rw [eval_eq_zero_iff_evalDual_eq_mvOne, evalDual_eq_evalAlg]
  refine h.evalAlg_eq_mvOne (fun i : I ↦ (toDualContinuous (v₀ i) : UnitIntervalDual)) fun φ hφ ↦ ?_
  rw [← evalDual_eq_evalAlg, ← eval_eq_zero_iff_evalDual_eq_mvOne]
  exact hv₀ φ hφ

/-- Every theorem provable from `∅` in CPL is a tautology (`⊢ α → ⊨ α`). -/
theorem Provable.isTautology {α : CPLFormula I} (h : Provable ∅ α) : α.IsTautology :=
  h.semEntails

end ProofTheory
end CPLFormula

namespace LukFormula
section ProofTheory
variable {I J : Type*}

/-- Instances of the four Łukasiewicz axiom schemata A1–A4 (excluding A5 and A6). -/
inductive IsAxiom : LukFormula I → Prop where
  /-- Schema A1: $(\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}} \alpha$. -/
  | ax1 (α β : LukFormula I) : IsAxiom ((α.tsub β).tsub α)
  /-- Schema A2: $((\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}}
  (\alpha \mathbin{\dot{-}} \gamma)) \mathbin{\dot{-}} (\gamma \mathbin{\dot{-}} \beta)$. -/
  | ax2 (α β γ : LukFormula I) : IsAxiom (((α.tsub β).tsub (α.tsub γ)).tsub (γ.tsub β))
  /-- Schema A3: $(\alpha \mathbin{\dot{-}} (\alpha \mathbin{\dot{-}} \beta)) \mathbin{\dot{-}}
  (\beta \mathbin{\dot{-}} (\beta \mathbin{\dot{-}} \alpha))$. -/
  | ax3 (α β : LukFormula I) : IsAxiom ((α.tsub (α.tsub β)).tsub (β.tsub (β.tsub α)))
  /-- Schema A4: $(\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}}
  (\neg\beta \mathbin{\dot{-}} \neg\alpha)$. -/
  | ax4 (α β : LukFormula I) : IsAxiom ((α.tsub β).tsub (β.neg.tsub α.neg))

/-- Substituting CPL formulas into a Łukasiewicz axiom yields a CPL axiom. -/
theorem IsAxiom.substCPL {α : LukFormula I} (h : α.IsAxiom) (σ : I → CPLFormula J) :
    (α.substCPL σ).IsAxiom := by
  cases h with
  | ax1 a b => exact .ax1 (a.substCPL σ) (b.substCPL σ)
  | ax2 a b c => exact .ax2 (a.substCPL σ) (b.substCPL σ) (c.substCPL σ)
  | ax3 a b => exact .ax3 (a.substCPL σ) (b.substCPL σ)
  | ax4 a b => exact .ax4 (a.substCPL σ) (b.substCPL σ)

/-- Every Łukasiewicz axiom maps to a CPL axiom under `toCPLFormula`. -/
theorem IsAxiom.toCPLFormula {α : LukFormula I} (h : α.IsAxiom) :
    α.toCPLFormula.IsAxiom := by rw [← substCPL_var_eq_toCPLFormula]; exact h.substCPL _

/-- A finite sequence `d : List (LukFormula I)` is a Łukasiewicz formal deduction from `Γ` if every
entry is an instance of A1–A4, an element of `Γ`, or obtained via reversed modus ponens. -/
def IsDeduction (Γ : Set (LukFormula I)) (d : List (LukFormula I)) : Prop :=
  ∀ i : Fin d.length,
    d[i].IsAxiom ∨ d[i] ∈ Γ ∨
      ∃ (j k : Fin d.length), j.1 < i.1 ∧ k.1 < i.1 ∧ d[j] = tsub d[i] d[k]

/-- Syntactic consequence `Γ ⊢' α` in Łukasiewicz logic (formal deduction using only A1–A4). -/
def Provable (Γ : Set (LukFormula I)) (α : LukFormula I) : Prop :=
  ∃ (d : List (LukFormula I)) (hd : d ≠ []), IsDeduction Γ d ∧ d.getLast hd = α

/-- Inductive Hilbert derivability predicate for Łukasiewicz logic (`⊢'`). -/
inductive Derivable (Γ : Set (LukFormula I)) : LukFormula I → Prop where
  /-- Every instance of A1–A4 is derivable. -/
  | ax {α : LukFormula I} : α.IsAxiom → Derivable Γ α
  /-- Every hypothesis in `Γ` is derivable. -/
  | hyp {α : LukFormula I} : α ∈ Γ → Derivable Γ α
  /-- Reversed modus ponens: from `α ∸ β` and `β`, derive `α`. -/
  | mp {α β : LukFormula I} : Derivable Γ (α.tsub β) → Derivable Γ β → Derivable Γ α

/-- Inductive Hilbert derivability in Łukasiewicz logic coincides with existence of a finite formal
deduction using only A1–A4. -/
@[simp, grind =] theorem derivable_iff_provable {Γ : Set (LukFormula I)} {α : LukFormula I} :
    Derivable Γ α ↔ Provable Γ α := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd, hded, hlast⟩ ↦ ?_⟩
  · induction h with
    | @ax φ hax =>
      refine ⟨[φ], List.cons_ne_nil _ _, fun ⟨i, hi⟩ ↦ ?_, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact Or.inl hax
    | @hyp φ hmem =>
      refine ⟨[φ], List.cons_ne_nil _ _, fun ⟨i, hi⟩ ↦ ?_, rfl⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact Or.inr (Or.inl hmem)
    | mp _ _ ih₁ ih₂ => exact exists_isDedSeq_mp ih₁ ih₂
  · exact hlast ▸ rec_of_isDedSeq (fun _ ↦ Derivable.ax) (fun _ ↦ Derivable.hyp)
      (fun _ _ ↦ Derivable.mp) hd hded

/-- Substitution of CPL formulas `σ : I → CPLFormula J` into a Łukasiewicz deduction `d` from `T`
produces a CPL deduction from `Δ`, provided every `φ ∈ T` maps to a CPL axiom or an element of
`Δ`. -/
theorem IsDeduction.map_substCPL {T : Set (LukFormula I)} {d : List (LukFormula I)}
    (hd : IsDeduction T d) (σ : I → CPLFormula J) (Δ : Set (CPLFormula J))
    (hT : ∀ φ ∈ T, (φ.substCPL σ).IsAxiom ∨ φ.substCPL σ ∈ Δ) :
    CPLFormula.IsDeduction Δ (d.map (fun ψ ↦ ψ.substCPL σ)) := by
  intro ⟨i, hi_tot⟩
  have hlen : (d.map (fun ψ ↦ ψ.substCPL σ)).length = d.length := List.length_map _
  let i' : Fin d.length := ⟨i, hlen ▸ hi_tot⟩
  simp only [Fin.getElem_fin, List.getElem_map]
  rcases hd i' with hax | hmem | ⟨⟨j, hj_len⟩, ⟨k, hk_len⟩, hj, hk, hmp⟩
  · exact Or.inl (hax.substCPL σ)
  · rcases hT d[i] hmem with hax' | hmem'
    · exact Or.inl hax'
    · exact Or.inr (Or.inl hmem')
  · refine Or.inr (Or.inr ⟨⟨j, hlen.symm ▸ hj_len⟩, ⟨k, hlen.symm ▸ hk_len⟩, hj, hk, ?_⟩)
    simp only [Fin.getElem_fin] at hmp
    exact (congrArg (fun ψ : LukFormula I ↦ ψ.substCPL σ) hmp).trans (substCPL_tsub σ _ _)

/-- Substituting CPL formulas `σ : I → CPLFormula J` into a Łukasiewicz proof `T ⊢' α` yields
`Δ ⊢ α.substCPL σ` whenever every substituted hypothesis in `T` is provable from `Δ` in CPL. -/
theorem Provable.substCPL {T : Set (LukFormula I)} {α : LukFormula I}
    (h : Provable T α) (σ : I → CPLFormula J) {Δ : Set (CPLFormula J)}
    (hT : ∀ φ ∈ T, CPLFormula.Provable Δ (φ.substCPL σ)) :
    CPLFormula.Provable Δ (α.substCPL σ) := by
  rw [← derivable_iff_provable] at h
  induction h with
  | ax hax => exact .ax (hax.substCPL σ)
  | hyp hmem => exact hT _ hmem
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Every Łukasiewicz deduction `Γ ⊢' α` embeds into CPL as
`(toCPLFormula '' Γ) ⊢ α.toCPLFormula`. -/
theorem Provable.toCPLFormula {Γ : Set (LukFormula I)} {α : LukFormula I} (h : Provable Γ α) :
    CPLFormula.Provable (LukFormula.toCPLFormula '' Γ) α.toCPLFormula := by
  rw [← substCPL_var_eq_toCPLFormula]
  exact h.substCPL CPLFormula.var fun φ hφ ↦
    .hyp ⟨φ, hφ, (substCPL_var_eq_toCPLFormula φ).symm⟩

/-- Soundness of Łukasiewicz logic: if `Γ ⊢' α`, then `Γ ⊨' α`. -/
theorem Provable.semEntails {Γ : Set (LukFormula I)} {α : LukFormula I} (h : Provable Γ α) :
    SemEntails Γ α :=
  semEntails_iff_toCPLFormula.mpr h.toCPLFormula.semEntails

end ProofTheory

end LukFormula

/-! ### Section 4: Syntactic Metatheorems of Continuous Propositional Logic -/

namespace CPLFormula

section SyntacticCalculus

variable {I : Type*}

/-- Syntactic transitivity / reversed syllogism: from `Γ ⊢ α ∸ β` and `Γ ⊢ β ∸ γ`, derive
`Γ ⊢ α ∸ γ`. -/
theorem Provable.tsub_trans {Γ : Set (CPLFormula I)} {α β γ : CPLFormula I}
    (h₁ : Provable Γ (α.tsub β)) (h₂ : Provable Γ (β.tsub γ)) :
    Provable Γ (α.tsub γ) :=
  ((Provable.ax (.ax2 α γ β)).mp h₂).mp h₁

/-- Exchange of subtrahends in CPL:
$\vdash ((\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}} \gamma) \mathbin{\dot{-}}
((\alpha \mathbin{\dot{-}} \gamma) \mathbin{\dot{-}} \beta)$. -/
theorem provable_tsub_swap (α β γ : CPLFormula I) :
    Provable ∅ (((α.tsub β).tsub γ).tsub ((α.tsub γ).tsub β)) := by
  let q := α.tsub (α.tsub γ)
  have h1 : Provable ∅ ((γ.tsub (γ.tsub α)).tsub γ) := .ax (.ax1 γ (γ.tsub α))
  have h2 : Provable ∅ (q.tsub (γ.tsub (γ.tsub α))) := .ax (.ax3 α γ)
  have h3 : Provable ∅ (q.tsub γ) := h2.tsub_trans h1
  have h4 : Provable ∅ (((α.tsub β).tsub γ).tsub ((α.tsub β).tsub q)) :=
    (Provable.ax (.ax2 (α.tsub β) γ q)).mp h3
  have h5 : Provable ∅ (((α.tsub β).tsub q).tsub ((α.tsub γ).tsub β)) :=
    .ax (.ax2 α β (α.tsub γ))
  exact h4.tsub_trans h5

/-- Rule form of subtrahend exchange: from `Γ ⊢ (α ∸ γ) ∸ β`, derive `Γ ⊢ (α ∸ β) ∸ γ`. -/
theorem Provable.swap_tsub {Γ : Set (CPLFormula I)} {α β γ : CPLFormula I}
    (h : Provable Γ ((α.tsub γ).tsub β)) : Provable Γ ((α.tsub β).tsub γ) :=
  (provable_tsub_swap α β γ).weaken_empty.mp h

/-- Syntactic self-subtraction law: $\vdash \alpha \mathbin{\dot{-}} \alpha$. -/
theorem provable_tsub_self (α : CPLFormula I) : Provable ∅ (α.tsub α) := by
  have h1 : Provable ∅ (((α.tsub ((α.tsub α).tsub α)).tsub α)) :=
    .ax (.ax1 α ((α.tsub α).tsub α))
  exact h1.swap_tsub.mp (.ax (.ax1 α α))

/-- Suffixing / left-monotonicity of truncated subtraction:
$\vdash ((\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}} (\gamma \mathbin{\dot{-}} \beta))
\mathbin{\dot{-}} (\alpha \mathbin{\dot{-}} \gamma)$. -/
theorem provable_tsub_suffix (α β γ : CPLFormula I) :
    Provable ∅ (((α.tsub β).tsub (γ.tsub β)).tsub (α.tsub γ)) :=
  (Provable.ax (.ax2 α β γ)).swap_tsub

/-- Double-negation weakening:
$\vdash (\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}} \neg\neg\alpha$. -/
theorem provable_tsub_neg_neg_left (α β : CPLFormula I) :
    Provable ∅ ((α.tsub β).tsub α.neg.neg) :=
  (Provable.ax (.ax4 α β)).tsub_trans
    ((Provable.ax (.ax4 β.neg α.neg)).tsub_trans (.ax (.ax1 α.neg.neg β.neg.neg)))

/-- Half of double-negation elimination: $\vdash \alpha \mathbin{\dot{-}} \neg\neg\alpha$. -/
theorem provable_tsub_neg_neg (α : CPLFormula I) : Provable ∅ (α.tsub α.neg.neg) :=
  (provable_tsub_neg_neg_left α (α.tsub α)).swap_tsub.mp (provable_tsub_self α)

/-- Contrapositive exchange with left negation:
$\vdash (\neg\alpha \mathbin{\dot{-}} \beta) \mathbin{\dot{-}}
(\neg\beta \mathbin{\dot{-}} \alpha)$. -/
theorem provable_tsub_neg_comm (α β : CPLFormula I) :
    Provable ∅ ((α.neg.tsub β).tsub (β.neg.tsub α)) := by
  have h1 : Provable ∅ ((β.neg.tsub α.neg.neg).tsub (β.neg.tsub α)) :=
    (Provable.ax (.ax2 β.neg α.neg.neg α)).mp (provable_tsub_neg_neg α)
  exact (Provable.ax (.ax4 α.neg β)).tsub_trans h1

/-- Contrapositive exchange with double negation:
$\vdash (\neg\alpha \mathbin{\dot{-}} \neg\beta) \mathbin{\dot{-}}
(\neg\neg\beta \mathbin{\dot{-}} \alpha)$. -/
theorem provable_tsub_neg_neg_right (α β : CPLFormula I) :
    Provable ∅ ((α.neg.tsub β.neg).tsub (β.neg.neg.tsub α)) :=
  provable_tsub_neg_comm α β.neg

/-- Converse double-negation introduction: $\vdash \neg\neg\alpha \mathbin{\dot{-}} \alpha$. -/
theorem provable_neg_neg_tsub (α : CPLFormula I) : Provable ∅ (α.neg.neg.tsub α) :=
  (provable_tsub_neg_comm α.neg α).mp (provable_tsub_self α.neg)

/-- Converse contraposition law:
$\vdash (\neg\alpha \mathbin{\dot{-}} \neg\beta) \mathbin{\dot{-}}
(\beta \mathbin{\dot{-}} \alpha)$. -/
theorem provable_neg_tsub_neg (α β : CPLFormula I) :
    Provable ∅ ((α.neg.tsub β.neg).tsub (β.tsub α)) := by
  have h1 : Provable ∅ ((β.neg.neg.tsub α).tsub (β.tsub α)) :=
    (provable_tsub_suffix β.neg.neg α β).mp (provable_neg_neg_tsub β)
  exact (provable_tsub_neg_neg_right α β).tsub_trans h1

end SyntacticCalculus

/-! ### Section 5: Syntactic Equivalence `provEquiv`, Lindenbaum–Tarski Algebra, and Lift -/

section ProvEquiv
variable {I : Type*}

/-- Syntactic inter-provability relation $\alpha \equiv \beta$ on `CPLFormula I`, defined by
$\vdash \alpha \mathbin{\dot{-}} \beta$ and $\vdash \beta \mathbin{\dot{-}} \alpha$. -/
def provEquiv (α β : CPLFormula I) : Prop :=
  Provable ∅ (α.tsub β) ∧ Provable ∅ (β.tsub α)

theorem provEquiv_def (α β : CPLFormula I) :
    α.provEquiv β = (Provable ∅ (α.tsub β) ∧ Provable ∅ (β.tsub α)) := rfl
@[simp, grind =] theorem provEquiv_iff {α β : CPLFormula I} :
    α.provEquiv β ↔ Provable ∅ (α.tsub β) ∧ Provable ∅ (β.tsub α) := Iff.rfl

theorem provEquiv_refl (α : CPLFormula I) : α.provEquiv α :=
  ⟨provable_tsub_self α, provable_tsub_self α⟩
theorem provEquiv.symm {α β : CPLFormula I} (h : α.provEquiv β) : β.provEquiv α := ⟨h.2, h.1⟩
theorem provEquiv.trans {α β γ : CPLFormula I} (h₁ : α.provEquiv β) (h₂ : β.provEquiv γ) :
    α.provEquiv γ := ⟨h₁.1.tsub_trans h₂.1, h₂.2.tsub_trans h₁.2⟩

/-- Negation respects syntactic equivalence:
$\alpha \equiv \beta \implies \neg\alpha \equiv \neg\beta$. -/
theorem provEquiv.neg {α β : CPLFormula I} (h : α.provEquiv β) : α.neg.provEquiv β.neg :=
  ⟨(provable_neg_tsub_neg α β).mp h.2, (provable_neg_tsub_neg β α).mp h.1⟩

/-- Truncated subtraction respects syntactic equivalence in both arguments. -/
theorem provEquiv.tsub {α α' β β' : CPLFormula I} (hα : α.provEquiv α') (hβ : β.provEquiv β') :
    (α.tsub β).provEquiv (α'.tsub β') := by
  have dir {u u' v v' : CPLFormula I} (hu : Provable ∅ (u.tsub u'))
      (hv : Provable ∅ (v'.tsub v)) : Provable ∅ ((u.tsub v).tsub (u'.tsub v')) :=
    ((Provable.ax (.ax2 u v v')).mp hv).tsub_trans ((provable_tsub_suffix u v' u').mp hu)
  exact ⟨dir hα.1 hβ.2, dir hα.2 hβ.1⟩

/-- Explicit deduction of $(\alpha' \mathbin{\dot{-}} \neg\beta') \mathbin{\dot{-}}
(\alpha \mathbin{\dot{-}} \neg\beta)$ from $\{\alpha' \mathbin{\dot{-}} \alpha,
\beta' \mathbin{\dot{-}} \beta\}$. -/
theorem provable_tsub_neg_of_hyps (α α' β β' : CPLFormula I) :
    Provable {α'.tsub α, β'.tsub β} ((α'.tsub β'.neg).tsub (α.tsub β.neg)) := by
  let Γ : Set (CPLFormula I) := {α'.tsub α, β'.tsub β}
  have h4 : Provable Γ ((α'.tsub β.neg).tsub (α.tsub β.neg)) :=
    (provable_tsub_suffix α' β.neg α).weaken_empty.mp (.hyp (Set.mem_insert _ _))
  have h6 : Provable Γ (β.neg.tsub β'.neg) :=
    (provable_neg_tsub_neg β β').weaken_empty.mp (.hyp (Set.mem_insert_of_mem _ rfl))
  exact ((Provable.ax (.ax2 α' β'.neg β.neg)).mp h6).tsub_trans h4

/-- Syntactic double-negation equivalence $\neg\neg\alpha \equiv \alpha$. -/
theorem provEquiv_neg_neg (α : CPLFormula I) : α.neg.neg.provEquiv α :=
  ⟨provable_neg_neg_tsub α, provable_tsub_neg_neg α⟩

/-- All self-subtractions $\alpha \mathbin{\dot{-}} \alpha$ and $\beta \mathbin{\dot{-}} \beta$ are
syntactically equivalent. -/
theorem provEquiv_tsub_self (α β : CPLFormula I) : (α.tsub α).provEquiv (β.tsub β) :=
  ⟨(Provable.ax (.ax1 (α.tsub α) (β.tsub β))).mp (provable_tsub_self α),
   (Provable.ax (.ax1 (β.tsub β) (α.tsub α))).mp (provable_tsub_self β)⟩

/-- All negated self-subtractions $\neg(\alpha \mathbin{\dot{-}} \alpha)$ are syntactically
equivalent, establishing representative-independence of $\bot$. -/
theorem provEquiv_neg_tsub_self (α β : CPLFormula I) :
    (α.tsub α).neg.provEquiv (β.tsub β).neg := (provEquiv_tsub_self α β).neg

/-- Syntactic fixed-point equivalence $\tfrac{1}{2}\alpha \equiv
\alpha \mathbin{\dot{-}} \neg\neg\tfrac{1}{2}\alpha$ for the halving connective. -/
theorem provEquiv_half_tsub_neg_neg_half (α : CPLFormula I) :
    α.half.provEquiv (α.tsub α.half.neg.neg) :=
  provEquiv.trans ⟨Provable.ax (.ax5 α), Provable.ax (.ax6 α)⟩
    ((provEquiv_refl α).tsub (provEquiv_neg_neg α.half).symm)

/-- Syntactic equivalence is preserved by algebraic evaluation in any `ContinuousAlgebra`. -/
theorem provEquiv.evalAlg_eq {A : Type*} [ContinuousAlgebra A] {α β : CPLFormula I}
    (h : α.provEquiv β) (v : I → A) : α.evalAlg v = β.evalAlg v := by
  have h1 := h.1.evalAlg_eq_mvOne v (fun _ hm ↦ False.elim hm)
  have h2 := h.2.evalAlg_eq_mvOne v (fun _ hm ↦ False.elim hm)
  rw [evalAlg_tsub, MVAlgebra.mvAdd_comm, ← mvLe_iff_mvAdd_mvNeg_eq_mvOne] at h1 h2
  exact MVAlgebra.mvLe_antisymm h2 h1

end ProvEquiv
end CPLFormula

/-- Setoid on `CPLFormula I` defined by syntactic inter-provability `CPLFormula.provEquiv`. -/
@[instance_reducible]
def cPLLindenbaumSetoid (I : Type*) : Setoid (CPLFormula I) where
  r := CPLFormula.provEquiv
  iseqv := ⟨CPLFormula.provEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Lindenbaum–Tarski quotient algebra $\mathcal{C} = \mathscr{L}/\!\equiv$ of Continuous
Propositional Logic over propositional variables `I`. -/
def CPLLindenbaum (I : Type*) : Type _ :=
  Quotient (cPLLindenbaumSetoid I)

namespace CPLLindenbaum
section MVStructure
variable {I : Type*}

/-- Canonical quotient map $\alpha \mapsto [\alpha]$ from `CPLFormula I` onto `CPLLindenbaum I`. -/
def mk (α : CPLFormula I) : CPLLindenbaum I :=
  Quotient.mk (cPLLindenbaumSetoid I) α

theorem mk_surjective : Function.Surjective (mk (I := I)) := Quotient.mk_surjective

@[simp, grind =] theorem mk_eq_mk_iff {α β : CPLFormula I} :
    mk α = mk β ↔ α.provEquiv β := Quotient.eq

private theorem provable_iff_provEquiv_tsub_self (α γ : CPLFormula I) :
    CPLFormula.Provable ∅ α ↔ α.provEquiv (γ.tsub γ) := by
  refine ⟨fun hα ↦ ⟨(CPLFormula.Provable.ax (.ax1 α (γ.tsub γ))).mp hα,
      (CPLFormula.Provable.ax (.ax1 (γ.tsub γ) α)).mp (CPLFormula.provable_tsub_self γ)⟩,
    fun ⟨h₁, _⟩ ↦ h₁.mp (CPLFormula.provable_tsub_self γ)⟩

/-- Wajsberg implication-negation algebra structure on `CPLLindenbaum I` (for `[Nonempty I]`)
induced by reversed truncated subtraction `[α] →_W [β] := [β ∸ α]`. -/
@[instance_reducible]
noncomputable def toWajsbergAlgebra [Nonempty I] : WajsbergAlgebra (CPLLindenbaum I) where
  wImp := Quotient.map₂ (fun α β : CPLFormula I ↦ β.tsub α)
    fun _ _ h₁ _ _ h₂ ↦ CPLFormula.provEquiv.tsub h₂ h₁
  wNeg := Quotient.map CPLFormula.neg fun _ _ h ↦ CPLFormula.provEquiv.neg h
  wOne := mk ((CPLFormula.var (Classical.arbitrary I)).tsub
    (CPLFormula.var (Classical.arbitrary I)))
  one_wImp x := by
    rcases mk_surjective x with ⟨α, rfl⟩
    let γ₀ := CPLFormula.var (Classical.arbitrary I)
    refine Quotient.sound ⟨.ax (.ax1 α (γ₀.tsub γ₀)), ?_⟩
    have h1 : CPLFormula.Provable ∅
        (((γ₀.tsub γ₀).tsub ((γ₀.tsub γ₀).tsub α)).tsub (γ₀.tsub γ₀)) :=
      .ax (.ax1 (γ₀.tsub γ₀) ((γ₀.tsub γ₀).tsub α))
    have h2 : CPLFormula.Provable ∅ ((α.tsub (α.tsub (γ₀.tsub γ₀))).tsub (γ₀.tsub γ₀)) :=
      (CPLFormula.Provable.ax (.ax3 α (γ₀.tsub γ₀))).tsub_trans h1
    exact h2.mp (CPLFormula.provable_tsub_self γ₀)
  wImp_trans x y z := by
    rcases mk_surjective x with ⟨α, rfl⟩
    rcases mk_surjective y with ⟨β, rfl⟩
    rcases mk_surjective z with ⟨γ, rfl⟩
    exact Quotient.sound ((provable_iff_provEquiv_tsub_self _ _).mp (.ax (.ax2 γ α β)))
  wImp_comm_sup x y := by
    rcases mk_surjective x with ⟨α, rfl⟩
    rcases mk_surjective y with ⟨β, rfl⟩
    exact Quotient.sound (by dsimp only; exact ⟨.ax (.ax3 β α), .ax (.ax3 α β)⟩)
  wImp_wNeg x y := by
    rcases mk_surjective x with ⟨α, rfl⟩
    rcases mk_surjective y with ⟨β, rfl⟩
    exact Quotient.sound ((provable_iff_provEquiv_tsub_self _ _).mp (.ax (.ax4 α β)))

private lemma quotient_tsub_neg_eq_wajsberg_mvAdd [Nonempty I] (u v : CPLLindenbaum I) :
    Quotient.map₂ (fun α β : CPLFormula I ↦ α.tsub β.neg)
      (fun _ _ h₁ _ _ h₂ ↦ CPLFormula.provEquiv.tsub h₁ (CPLFormula.provEquiv.neg h₂)) u v =
      @MVAlgebra.mvAdd _ (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra) u v := by
  rcases mk_surjective u with ⟨α, rfl⟩
  rcases mk_surjective v with ⟨β, rfl⟩
  exact @MVAlgebra.mvAdd_comm _ (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra) (mk β) (mk α)

/-- Underlying `MVAlgebra` structure on `CPLLindenbaum I` (for `[Nonempty I]`) with operations
`[α] ⊕ [β] = [α ∸ ¬β]`, `¬[α] = [¬α]`, and `⊥ = [¬(γ₀ ∸ γ₀)]`. -/
noncomputable instance instMVAlgebra [Nonempty I] : MVAlgebra (CPLLindenbaum I) where
  mvAdd := Quotient.map₂ (fun α β : CPLFormula I ↦ α.tsub β.neg)
    fun _ _ h₁ _ _ h₂ ↦ CPLFormula.provEquiv.tsub h₁ (CPLFormula.provEquiv.neg h₂)
  mvNeg := Quotient.map CPLFormula.neg fun _ _ h ↦ CPLFormula.provEquiv.neg h
  mvZero := (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra).mvZero
  mvAdd_assoc x y z := by
    simp only [quotient_tsub_neg_eq_wajsberg_mvAdd]
    exact @MVAlgebra.mvAdd_assoc _ (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra) x y z
  mvAdd_comm x y := by
    simp only [quotient_tsub_neg_eq_wajsberg_mvAdd]
    exact @MVAlgebra.mvAdd_comm _ (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra) x y
  mvAdd_zero x := by
    rw [quotient_tsub_neg_eq_wajsberg_mvAdd]
    exact @MVAlgebra.mvAdd_zero _ (@WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra) x
  mvNeg_neg x := by
    rcases mk_surjective x with ⟨α, rfl⟩
    exact Quotient.sound (CPLFormula.provEquiv_neg_neg α)
  mvAdd_neg_zero x := by
    let m₀ : MVAlgebra (CPLLindenbaum I) := @WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra
    change Quotient.map₂ _ _ x (m₀.mvNeg m₀.mvZero) = m₀.mvNeg m₀.mvZero
    rw [quotient_tsub_neg_eq_wajsberg_mvAdd]
    exact @MVAlgebra.mvAdd_neg_zero _ m₀ x
  lukasiewicz x y := by
    let m₀ : MVAlgebra (CPLLindenbaum I) := @WajsbergAlgebra.toMVAlgebra _ toWajsbergAlgebra
    change Quotient.map₂ _ _ (m₀.mvNeg (Quotient.map₂ _ _ (m₀.mvNeg x) y)) y =
      Quotient.map₂ _ _ (m₀.mvNeg (Quotient.map₂ _ _ (m₀.mvNeg y) x)) x
    simp only [quotient_tsub_neg_eq_wajsberg_mvAdd]
    exact @MVAlgebra.lukasiewicz _ m₀ x y

@[simp, grind =] theorem mvAdd_mk [Nonempty I] (α β : CPLFormula I) :
    MVAlgebra.mvAdd (mk α) (mk β) = mk (α.tsub β.neg) := rfl
@[simp, grind =] theorem mvNeg_mk [Nonempty I] (α : CPLFormula I) :
    MVAlgebra.mvNeg (mk α) = mk α.neg := rfl

/-- In `CPLLindenbaum I`, the bottom constant `⊥` (`MVAlgebra.mvZero`) equals `[¬(γ ∸ γ)]` for
every formula `γ : CPLFormula I`, independent of the choice of `γ`. -/
theorem mvZero_eq_mk_neg_tsub_self [Nonempty I] (γ : CPLFormula I) :
    (MVAlgebra.mvZero : CPLLindenbaum I) = mk (γ.tsub γ).neg :=
  Quotient.sound (CPLFormula.provEquiv_neg_tsub_self _ γ)

/-- In `CPLLindenbaum I`, `¬⊥` (`MVAlgebra.mvOne`) equals `[¬¬(γ ∸ γ)]` for every `γ`. -/
theorem mvOne_eq_mk_neg_neg_tsub_self [Nonempty I] (γ : CPLFormula I) :
    (MVAlgebra.mvOne : CPLLindenbaum I) = mk (γ.tsub γ).neg.neg := by
  rw [MVAlgebra.mvOne_def, mvZero_eq_mk_neg_tsub_self γ, mvNeg_mk]

/-- In `CPLLindenbaum I`, `¬⊥` (`MVAlgebra.mvOne`) equals `[γ ∸ γ]` for every `γ`. -/
theorem mvOne_eq_mk_tsub_self [Nonempty I] (γ : CPLFormula I) :
    (MVAlgebra.mvOne : CPLLindenbaum I) = mk (γ.tsub γ) :=
  (mvOne_eq_mk_neg_neg_tsub_self γ).trans
    (Quotient.sound (CPLFormula.provEquiv_neg_neg (γ.tsub γ)))

/-- In `CPLLindenbaum I`, `[α] ⊕ ¬[β] = [α ∸ β]`. -/
theorem mvAdd_mvNeg_mk [Nonempty I] (α β : CPLFormula I) :
    MVAlgebra.mvAdd (mk α) (MVAlgebra.mvNeg (mk β)) = mk (α.tsub β) := by
  rw [mvNeg_mk, mvAdd_mk]
  exact Quotient.sound ((CPLFormula.provEquiv_refl α).tsub (CPLFormula.provEquiv_neg_neg β))

end MVStructure
end CPLLindenbaum

/-- Halving respects syntactic equivalence: $\alpha \equiv \beta \implies
\tfrac{1}{2}\alpha \equiv \tfrac{1}{2}\beta$. -/
theorem CPLFormula.provEquiv.half {I : Type*} {α β : CPLFormula I} (h : α.provEquiv β) :
    α.half.provEquiv β.half := by
  let _ : Nonempty I := α.nonempty_index
  have hc7 (φ : CPLFormula I) :
      CPLLindenbaum.mk φ.half =
        MVAlgebra.mvAdd (CPLLindenbaum.mk φ) (MVAlgebra.mvNeg (CPLLindenbaum.mk φ.half)) :=
    Quotient.sound (CPLFormula.provEquiv_half_tsub_neg_neg_half φ)
  have heq : CPLLindenbaum.mk α = CPLLindenbaum.mk β := Quotient.sound h
  have hβ : CPLLindenbaum.mk β.half =
      MVAlgebra.mvAdd (CPLLindenbaum.mk α) (MVAlgebra.mvNeg (CPLLindenbaum.mk β.half)) := by
    rw [heq]; exact hc7 β
  exact CPLLindenbaum.mk_eq_mk_iff.mp (c7_unique (hc7 α) hβ)

namespace CPLLindenbaum
section ContinuousAlgebraStructure
variable {I : Type*}

/-- Lindenbaum–Tarski `ContinuousAlgebra` structure on $\mathcal{C} = \mathscr{L}/\!\equiv$ (for
`[Nonempty I]`), equipping `CPLLindenbaum I` with $\kappa [\alpha] := [\tfrac{1}{2}\alpha]$. -/
noncomputable instance instContinuousAlgebraCPLLindenbaum [Nonempty I] :
    ContinuousAlgebra (CPLLindenbaum I) :=
  ContinuousAlgebra.ofC7
    (Quotient.map CPLFormula.half fun _ _ h ↦ CPLFormula.provEquiv.half h)
    (fun x ↦ by
      rcases mk_surjective x with ⟨α, rfl⟩
      exact Quotient.sound (CPLFormula.provEquiv_half_tsub_neg_neg_half α))

@[simp, grind =] theorem kappa_mk [Nonempty I] (α : CPLFormula I) :
    ContinuousAlgebra.kappa (mk α) = mk α.half := rfl

/-- Explicit subadditivity identity `[ (¬½α ∸ ¬½β) ∸ ¬¬(¬α ∸ ¬β) ] = ¬⊥` in `CPLLindenbaum I`. -/
theorem mk_c8_eq_mvOne [Nonempty I] (α β : CPLFormula I) :
    mk ((α.half.neg.tsub β.half.neg).tsub (α.neg.tsub β.neg).neg.neg) = MVAlgebra.mvOne := by
  simpa only [mvAdd_mk, mvNeg_mk, kappa_mk] using
    ContinuousAlgebra.mvAdd_mvImp_kappa_mvSub_eq_mvOne (mk α) (mk β)

end ContinuousAlgebraStructure
end CPLLindenbaum

/-- Characterization of theoremhood in CPL via the Lindenbaum–Tarski algebra:
$\vdash \alpha \iff [\alpha] = \neg\bot$ (`MVAlgebra.mvOne`). -/
theorem CPLFormula.provable_empty_iff_mk_eq_mvOne {I : Type*} [Nonempty I] (α : CPLFormula I) :
    CPLFormula.Provable ∅ α ↔ CPLLindenbaum.mk α = MVAlgebra.mvOne := by
  let γ₀ := CPLFormula.var (Classical.arbitrary I)
  rw [CPLLindenbaum.mvOne_eq_mk_tsub_self γ₀, CPLLindenbaum.mk_eq_mk_iff]
  exact ⟨fun hα ↦ ⟨(CPLFormula.Provable.ax (.ax1 α (γ₀.tsub γ₀))).mp hα,
      (CPLFormula.Provable.ax (.ax1 (γ₀.tsub γ₀) α)).mp (CPLFormula.provable_tsub_self γ₀)⟩,
    fun ⟨h₁, _⟩ ↦ h₁.mp (CPLFormula.provable_tsub_self γ₀)⟩

/-- Equivalent formulation $\vdash \alpha \iff [\alpha] = \neg\bot$ written explicitly in terms of
`MVAlgebra.mvNeg MVAlgebra.mvZero`. -/
theorem CPLFormula.provable_empty_iff_mk_eq_mvNeg_mvZero {I : Type*} [Nonempty I]
    (α : CPLFormula I) :
    CPLFormula.Provable ∅ α ↔ CPLLindenbaum.mk α = MVAlgebra.mvNeg MVAlgebra.mvZero := by
  rw [← MVAlgebra.mvOne_def]
  exact CPLFormula.provable_empty_iff_mk_eq_mvOne α

/-- Syntactic provability of the subadditivity schema
$\vdash (\neg\tfrac{1}{2}\alpha \mathbin{\dot{-}} \neg\tfrac{1}{2}\beta) \mathbin{\dot{-}}
\neg\neg(\neg\alpha \mathbin{\dot{-}} \neg\beta)$ in CPL. -/
theorem CPLFormula.provable_c8 {I : Type*} (α β : CPLFormula I) :
    CPLFormula.Provable ∅ ((α.half.neg.tsub β.half.neg).tsub (α.neg.tsub β.neg).neg.neg) := by
  let _ : Nonempty I := α.nonempty_index
  exact (CPLFormula.provable_empty_iff_mk_eq_mvOne _).mpr (CPLLindenbaum.mk_c8_eq_mvOne α β)

namespace CPLLindenbaum
section UniversalProperty
variable {I : Type*} [Nonempty I]

/-- Evaluating a formula `α` algebraically in `CPLLindenbaum I` on the variable classes
`i ↦ [.var i]` recovers its equivalence class `[α]`. -/
@[simp, grind =] theorem evalAlg_mk_var (α : CPLFormula I) :
    α.evalAlg (fun i ↦ mk (.var i)) = mk α := by
  induction α with
  | var _ => rfl
  | tsub _ _ ih₁ ih₂ => rw [CPLFormula.evalAlg_tsub, ih₁, ih₂, mvAdd_mvNeg_mk]
  | neg _ ih => rw [CPLFormula.evalAlg_neg, ih, mvNeg_mk]
  | half _ ih => rw [CPLFormula.evalAlg_half, ih, kappa_mk]

/-- Universal continuous-algebra homomorphism `CPLLindenbaum I → A` induced by a valuation
`v : I → A` into any `ContinuousAlgebra A` (automatically preserving `kappa` via
`mvHom_map_kappa`). -/
noncomputable def lift {A : Type*} [ContinuousAlgebra A] (v : I → A) :
    MVHom (CPLLindenbaum I) A where
  toFun := Quotient.lift (fun α : CPLFormula I ↦ α.evalAlg v)
    fun _ _ h ↦ CPLFormula.provEquiv.evalAlg_eq h v
  map_mvZero' := by
    let γ₀ := CPLFormula.var (Classical.arbitrary I)
    rw [mvZero_eq_mk_neg_tsub_self γ₀]
    change ((γ₀.tsub γ₀).neg).evalAlg v = MVAlgebra.mvZero
    rw [CPLFormula.evalAlg_neg, CPLFormula.evalAlg_tsub, mvAdd_mvNeg_self_eq_mvOne,
      MVAlgebra.mvNeg_one]
  map_mvNeg' x := by rcases mk_surjective x with ⟨α, rfl⟩; rfl
  map_mvAdd' x y := by
    rcases mk_surjective x with ⟨α, rfl⟩
    rcases mk_surjective y with ⟨β, rfl⟩
    change (α.tsub β.neg).evalAlg v = MVAlgebra.mvAdd (α.evalAlg v) (β.evalAlg v)
    rw [CPLFormula.evalAlg_tsub, CPLFormula.evalAlg_neg, MVAlgebra.mvNeg_neg]

@[simp, grind =] theorem lift_mk {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α : CPLFormula I) : lift v (mk α) = α.evalAlg v := rfl
theorem lift_var {A : Type*} [ContinuousAlgebra A] (v : I → A) (i : I) :
    lift v (mk (.var i)) = v i := rfl

/-- Two homomorphisms out of `CPLLindenbaum I` into a continuous algebra `A` coincide if they agree
on all propositional variable classes `[.var i]`. -/
theorem hom_ext {A : Type*} [ContinuousAlgebra A] {f g : MVHom (CPLLindenbaum I) A}
    (h : ∀ i : I, f (mk (.var i)) = g (mk (.var i))) : f = g := by
  ext x; rcases mk_surjective x with ⟨α, rfl⟩
  rw [← evalAlg_mk_var α, CPLFormula.map_evalAlg f, CPLFormula.map_evalAlg g]
  congr 1; exact funext h

/-- Universal property of the Lindenbaum–Tarski algebra `CPLLindenbaum I`: continuous-algebra
homomorphisms `CPLLindenbaum I → A` correspond bijectively to valuations `I → A`. -/
noncomputable def homEquiv (A : Type*) [ContinuousAlgebra A] :
    (I → A) ≃ MVHom (CPLLindenbaum I) A where
  toFun := lift
  invFun f i := f (mk (.var i))
  left_inv _ := funext fun _ ↦ rfl
  right_inv _ := hom_ext fun _ ↦ rfl

@[simp, grind =] theorem homEquiv_apply {A : Type*} [ContinuousAlgebra A] (v : I → A)
    (α : CPLFormula I) : homEquiv A v (mk α) = α.evalAlg v := rfl
@[simp, grind =] theorem homEquiv_symm_apply {A : Type*} [ContinuousAlgebra A]
    (f : MVHom (CPLLindenbaum I) A) (i : I) : (homEquiv A).symm f i = f (mk (.var i)) := rfl

/-- For `[Nonempty I]`, `CPLLindenbaum I` is a nontrivial continuous algebra (`⊥ ≠ ¬⊥`). -/
instance instNontrivial : Nontrivial (CPLLindenbaum I) := by
  refine ⟨⟨MVAlgebra.mvZero, MVAlgebra.mvOne, fun h ↦ ?_⟩⟩
  let f : MVHom (CPLLindenbaum I) (Set.Icc (0 : ℝ) 1) := lift (fun _ ↦ MVAlgebra.mvZero)
  have hf := congrArg (fun x : Set.Icc (0 : ℝ) 1 ↦ x.1) (congrArg f h)
  rw [f.map_mvZero, f.map_mvOne, coe_mvZero_icc, coe_mvOne_icc] at hf
  exact zero_ne_one hf

end UniversalProperty

/-- No propositional variable `P_i` is provable from `∅` in CPL. -/
theorem not_provable_var {I : Type*} (i : I) : ¬ CPLFormula.Provable ∅ (CPLFormula.var i) := by
  intro h
  have h1 := h.isTautology (fun _ ↦ MVAlgebra.mvOne) (CPLFormula.isModel_empty _)
  rw [CPLFormula.eval_var, coe_mvOne_icc] at h1
  exact one_ne_zero h1

end CPLLindenbaum
end Papers.arxiv_2501_13114
