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

public import Papers.arxiv_2509_16237.Language

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# IEEE-754 `Float64`-Valued Objective Function, Soundness, and Overflow Analysis

Analyzes direct IEEE-754 double-precision (`Float64`) evaluation of Equation (2)
(`main.tex:289-297`, `main.tex:440-466`) in Krahl–Güdemann–Wallentowitz (`arXiv:2509.16237`):

* **Unconditional soundness (R(2))**: Even when `G(x)` is evaluated using IEEE-754 `double`
  addition and multiplication without overflow protection, `G_FP(x) == 0` still implies `x ⊨ F`
  (`satisfies_of_objectiveFP_eq_zero`), because every nonzero literal distance is `≥ 1` and can
  never underflow to `0`.
* **IEEE-754 `(+∞) * 0 = NaN` overflow discrepancy**: Without short-circuiting on `0.0`, a
  satisfied clause with 17 large false literals (`+0.0 == -∞`) followed by a true literal
  (`+0.0 == +0.0`) overflows the left-to-right `Float64` product to `+∞` and multiplies
  `(+∞) * 0.0 = NaN`, falsifying both **R(1)** (`G_FP(x) ≥ 0`) and **R(3)**
  (`x ⊨ F → G_FP(x) == 0`) (`objectiveFP_overflow_counterexample`).
* **Exact short-circuit repair**: Checking for a zero literal in each clause before multiplying
  (`objectiveFPShortCircuit`) restores **R(1)**, **R(2)**, and **R(3)** unconditionally in
  IEEE-754 `Float64` arithmetic.

## Main definitions

* `litObjectiveFP`, `clauseObjectiveFP`, `cnfObjectiveFP`, `objectiveFP`: direct left-to-right
  IEEE-754 `Float64` evaluation of Equation (2).
* `clauseObjectiveFPShortCircuit`, `cnfObjectiveFPShortCircuit`, `objectiveFPShortCircuit`:
  overflow-safe short-circuiting `Float64` evaluation.
* `overflowCounterexampleFormula`: explicit 18-literal disjunction witnessing `(+∞) * 0 = NaN`.

## Main results

* `satisfies_of_objectiveFP_eq_zero`: unconditional **R(2)** soundness in `Float64`.
* `objectiveFPShortCircuit_nonneg`, `objectiveFPShortCircuit_eq_zero_iff`: unconditional
  **R(1)**, **R(2)**, and **R(3)** for short-circuiting `Float64` evaluation.
* `objectiveFP_overflow_counterexample`: concrete counterexample to unshort-circuited
  `Float64` **R(1)** and **R(3)**.
-/

public section

namespace Papers.arxiv_2509_16237

open IEEE754
open Cslib.Logic.PL

universe u v

section Float64Objective

variable {Var : Type u} {FunSym : Type v} {arity : FunSym → ℕ}

/-- Literal distance in `Float64` (`compDistFP`). -/
def litObjectiveFP (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (l : Literal (CompAtom 11 53 Var FunSym arity)) : Float64 :=
  compDistFP l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs)

/-- Left-to-right IEEE-754 `Float64` clause product `∏_{j ∈ J} d_FP(...)`. -/
def clauseObjectiveFP (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (c : Clause (CompAtom 11 53 Var FunSym arity)) : Float64 :=
  c.foldl (fun acc l ↦ fpMul acc (litObjectiveFP interp env l)) one

/-- Left-to-right IEEE-754 `Float64` CNF sum `∑_{i ∈ I} ∏_{j ∈ J} d_FP(...)`. -/
def cnfObjectiveFP (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (φ : CNF (CompAtom 11 53 Var FunSym arity)) : Float64 :=
  φ.foldl (fun acc c ↦ fpAdd acc (clauseObjectiveFP interp env c)) posZero

/-- Direct `Float64`-valued objective function `G_FP(x)` for `F ∈ L_{FP-SMT}`
(`main.tex:289-297`, `main.tex:440-466`). -/
def objectiveFP (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (F : BoolExpr 11 53 Var FunSym arity) (env : Var → Float64) : Float64 :=
  cnfObjectiveFP interp env (toCNF F)

/-- Short-circuiting `Float64` clause evaluation: returns `+0.0` immediately when any literal
has distance zero, otherwise computes the `Float64` product of nonzero (`≥ 1`) distances. -/
def clauseObjectiveFPShortCircuit (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (c : Clause (CompAtom 11 53 Var FunSym arity)) : Float64 :=
  if c.any (fun l ↦ (litObjectiveFP interp env l).isZero) then posZero
  else clauseObjectiveFP interp env c

/-- Short-circuiting `Float64` CNF objective sum. -/
def cnfObjectiveFPShortCircuit (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (φ : CNF (CompAtom 11 53 Var FunSym arity)) : Float64 :=
  φ.foldl (fun acc c ↦ fpAdd acc (clauseObjectiveFPShortCircuit interp env c)) posZero

/-- Short-circuiting `Float64` objective function repairing `(+∞) * 0 = NaN` overflow. -/
def objectiveFPShortCircuit (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (F : BoolExpr 11 53 Var FunSym arity) (env : Var → Float64) : Float64 :=
  cnfObjectiveFPShortCircuit interp env (toCNF F)

/-! ### Invariants for `Float64` folding -/

private def IsValidAcc (f : Float64) : Prop :=
  f.isNaN = true ∨ IsNonnegTerm f

private def IsNonZeroAcc (f : Float64) : Prop :=
  f.isNaN = true ∨ IsGeOne f

private theorem isGeOne_one64' : IsGeOne (one : Float64) :=
  isGeOne_one (by omega)

private theorem fpMul_isValidAcc {a b : Float64}
    (ha : IsValidAcc a) (hb : IsNonnegTerm b) : IsValidAcc (fpMul a b) := by
  rw [isNonnegTerm_iff] at hb
  rcases ha with haN | haT
  · exact Or.inl (fpMul_isNaN_left (by omega) haN)
  · rw [isNonnegTerm_iff] at haT
    rcases haT with haZ | ha1
    · rcases hb with hbZ | hb1
      · right; rw [isNonnegTerm_iff]; left
        have hfa := isFinite_of_isZero (by omega) haZ
        have hfb := isFinite_of_isZero (by omega) hbZ
        rw [fpMul_of_isFinite hfa hfb, (toRat_eq_zero_iff a).mpr haZ, zero_mul, roundRNE_zero]
        exact isZero_zero _
      · rw [isGeOne_iff] at hb1
        rcases hb1 with rfl | ⟨hfb, _⟩
        · exact Or.inl (fpMul_isNaN_of_isZero_posInf (by omega) haZ)
        · right; rw [isNonnegTerm_iff]; left
          have hfa := isFinite_of_isZero (by omega) haZ
          rw [fpMul_of_isFinite hfa hfb, (toRat_eq_zero_iff a).mpr haZ, zero_mul, roundRNE_zero]
          exact isZero_zero _
    · rcases hb with hbZ | hb1
      · rw [isGeOne_iff] at ha1
        rcases ha1 with rfl | ⟨hfa, _⟩
        · exact Or.inl (fpMul_isNaN_of_posInf_isZero (by omega) hbZ)
        · right; rw [isNonnegTerm_iff]; left
          have hfb := isFinite_of_isZero (by omega) hbZ
          rw [fpMul_of_isFinite hfa hfb, (toRat_eq_zero_iff b).mpr hbZ, mul_zero, roundRNE_zero]
          exact isZero_zero _
      · right; rw [isNonnegTerm_iff]; right
        exact fpMul_isGeOne (by omega) (by omega) ha1 hb1

private theorem fpAdd_isValidAcc {a b : Float64}
    (ha : IsValidAcc a) (hb : IsValidAcc b) : IsValidAcc (fpAdd a b) := by
  rcases ha with haN | haT
  · exact Or.inl (fpAdd_isNaN_left (by omega) haN)
  · rcases hb with hbN | hbT
    · exact Or.inl (fpAdd_isNaN_right (by omega) hbN)
    · rw [isNonnegTerm_iff] at haT
      rcases haT with haZ | ha1
      · rw [isNonnegTerm_iff] at hbT
        rcases hbT with hbZ | hb1
        · exact Or.inr ((isNonnegTerm_iff _).mpr
            (Or.inl (fpAdd_isZero_of_isZero (by omega) haZ hbZ)))
        · exact Or.inr ((isNonnegTerm_iff _).mpr
            (Or.inr (fpAdd_isGeOne_right (by omega) (by omega)
              ((isNonnegTerm_iff _).mpr (Or.inl haZ)) hb1)))
      · exact Or.inr ((isNonnegTerm_iff _).mpr (Or.inr
          (fpAdd_isGeOne_left (by omega) (by omega) ha1 hbT)))

private theorem fpAdd_isNonZeroAcc_left {a b : Float64}
    (ha : IsNonZeroAcc a) (hb : IsValidAcc b) : IsNonZeroAcc (fpAdd a b) := by
  rcases ha with haN | ha1
  · exact Or.inl (fpAdd_isNaN_left (by omega) haN)
  · rcases hb with hbN | hbT
    · exact Or.inl (fpAdd_isNaN_right (by omega) hbN)
    · exact Or.inr (fpAdd_isGeOne_left (by omega) (by omega) ha1 hbT)

private theorem fpAdd_isNonZeroAcc_right {a b : Float64}
    (ha : IsValidAcc a) (hb : IsNonZeroAcc b) : IsNonZeroAcc (fpAdd a b) := by
  rcases hb with hbN | hb1
  · exact Or.inl (fpAdd_isNaN_right (by omega) hbN)
  · rcases ha with haN | haT
    · exact Or.inl (fpAdd_isNaN_left (by omega) haN)
    · exact Or.inr (fpAdd_isGeOne_right (by omega) (by omega) haT hb1)

private theorem not_fpEq_posZero_of_isNonZeroAcc {f : Float64} (h : IsNonZeroAcc f) :
    fpEq f posZero = false := by
  rcases h with hN | h1
  · exact fpEq_eq_false_of_isNaN (Or.inl hN)
  · exact not_fpEq_posZero_of_isGeOne (by omega) h1

private theorem litObjectiveFP_spec
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (l : Literal (CompAtom 11 53 Var FunSym arity)) :
    (Literal.eval (evalAtom interp env) l = true → litObjectiveFP interp env l = posZero) ∧
    (Literal.eval (evalAtom interp env) l = false → IsGeOne (litObjectiveFP interp env l)) := by
  have hEq : evalLit l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs) =
      Literal.eval (evalAtom interp env) l := by
    apply Bool.eq_iff_iff.mpr
    rw [Literal.eval_eq_true_iff, evalLit_eq_if, evalAtom_eq]
    cases l.2 <;> simp
  unfold litObjectiveFP
  rw [← hEq]
  exact compDistFP_spec l.1.op (!l.2) (evalFP interp env l.1.lhs) (evalFP interp env l.1.rhs)

private theorem clauseObjectiveFP_isValidAcc
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (c : Clause (CompAtom 11 53 Var FunSym arity)) :
    IsValidAcc (clauseObjectiveFP interp env c) := by
  have hFold : ∀ (l : List (Literal (CompAtom 11 53 Var FunSym arity))) (acc : Float64),
      IsValidAcc acc →
      IsValidAcc (l.foldl (fun a lit ↦ fpMul a (litObjectiveFP interp env lit)) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      exact ih _ (fpMul_isValidAcc h (compDistFP_isNonnegTerm _ _ _ _))
  exact hFold c one (Or.inr ((isNonnegTerm_iff _).mpr (Or.inr isGeOne_one64')))

/-- If a clause evaluates to `false`, its `Float64` product satisfies `IsGeOne` (never underflows
to zero and never becomes NaN). -/
theorem clauseObjectiveFP_isGeOne_of_eval_false
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (c : Clause (CompAtom 11 53 Var FunSym arity))
    (hFalse : c.eval (evalAtom interp env) = false) :
    IsGeOne (clauseObjectiveFP interp env c) := by
  have hAllFalse : ∀ l ∈ c, Literal.eval (evalAtom interp env) l = false := by
    intro l hl
    cases h : Literal.eval (evalAtom interp env) l
    · rfl
    · exfalso
      have hTrue : c.eval (evalAtom interp env) = true :=
        (Clause.eval_eq_true_iff _ c).mpr ⟨l, hl, (Literal.eval_eq_true_iff _ l).mp h⟩
      simp [hFalse] at hTrue
  have hFold : ∀ (l : List (Literal (CompAtom 11 53 Var FunSym arity))) (acc : Float64),
      IsGeOne acc → (∀ x ∈ l, Literal.eval (evalAtom interp env) x = false) →
      IsGeOne (l.foldl (fun a lit ↦ fpMul a (litObjectiveFP interp env lit)) acc) := by
    intro l
    induction l with
    | nil => intro acc hAcc _; exact hAcc
    | cons x xs ih =>
      intro acc hAcc hF
      have hx1 : IsGeOne (litObjectiveFP interp env x) :=
        (litObjectiveFP_spec interp env x).2 (hF x (List.mem_cons_self ..))
      exact ih _ (fpMul_isGeOne (by omega) (by omega) hAcc hx1)
        fun y hy ↦ hF y (List.mem_cons_of_mem x hy)
  exact hFold c one isGeOne_one64' hAllFalse

/-- **Unconditional IEEE-754 R(2) soundness**: even when Equation (2) is evaluated directly in
IEEE-754 `Float64` arithmetic without overflow protection, `G_FP(x) == +0.0` implies `x ⊨ F`. -/
theorem satisfies_of_objectiveFP_eq_zero
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (F : BoolExpr 11 53 Var FunSym arity) (env : Var → Float64)
    (hZero : fpEq (objectiveFP interp F env) posZero = true) :
    Satisfies interp F env := by
  rw [satisfies_iff, ← eval_toCNF interp env F]
  cases hEval : (toCNF F).eval (evalAtom interp env)
  · exfalso
    have hExFalse : ∃ c ∈ toCNF F, c.eval (evalAtom interp env) = false := by
      by_contra hAll
      push Not at hAll
      have hTrue : (toCNF F).eval (evalAtom interp env) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        cases hce : c.eval (evalAtom interp env)
        · exact absurd hce (hAll c hc)
        · rfl
      simp [hEval] at hTrue
    have hFoldNonZero : ∀ (φ : CNF (CompAtom 11 53 Var FunSym arity)) (acc : Float64),
        IsValidAcc acc →
        (IsNonZeroAcc acc ∨ ∃ c ∈ φ, c.eval (evalAtom interp env) = false) →
        IsNonZeroAcc (φ.foldl (fun a c ↦ fpAdd a (clauseObjectiveFP interp env c)) acc) := by
      intro φ
      induction φ with
      | nil =>
        intro acc _ h
        rcases h with hNZ | ⟨_, hc, _⟩
        · exact hNZ
        · cases hc
      | cons c cs ih =>
        intro acc hAcc hDisj
        have hcValid := clauseObjectiveFP_isValidAcc interp env c
        have hNextValid := fpAdd_isValidAcc hAcc hcValid
        rcases hDisj with hNZ | ⟨c', hcMem, hcFalse⟩
        · exact ih _ hNextValid (Or.inl (fpAdd_isNonZeroAcc_left hNZ hcValid))
        · rcases List.mem_cons.mp hcMem with rfl | hcTail
          · have hc1 := clauseObjectiveFP_isGeOne_of_eval_false interp env c' hcFalse
            exact ih _ hNextValid (Or.inl (fpAdd_isNonZeroAcc_right hAcc (Or.inr hc1)))
          · exact ih _ hNextValid (Or.inr ⟨c', hcTail, hcFalse⟩)
    have hNZ := hFoldNonZero (toCNF F) posZero (Or.inr isNonnegTerm_posZero) (Or.inr hExFalse)
    have hNe := not_fpEq_posZero_of_isNonZeroAcc hNZ
    unfold objectiveFP cnfObjectiveFP at hZero
    simp [hNe] at hZero
  · rfl

/-! ### Exact short-circuit repair in IEEE-754 `Float64` -/

private theorem clauseObjectiveFPShortCircuit_spec
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (c : Clause (CompAtom 11 53 Var FunSym arity)) :
    (c.eval (evalAtom interp env) = true →
      clauseObjectiveFPShortCircuit interp env c = posZero) ∧
    (c.eval (evalAtom interp env) = false →
      IsGeOne (clauseObjectiveFPShortCircuit interp env c)) := by
  have hAnyIff : c.any (fun l ↦ (litObjectiveFP interp env l).isZero) = true ↔
      c.eval (evalAtom interp env) = true := by
    rw [List.any_eq_true, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hlMem, hlZero⟩
      cases hLit : Literal.eval (evalAtom interp env) l
      · exfalso
        have h1 := (litObjectiveFP_spec interp env l).2 hLit
        have hNZ := not_isZero_of_isGeOne (by omega) h1
        simp [hNZ] at hlZero
      · exact ⟨l, hlMem, (Literal.eval_eq_true_iff _ l).mp hLit⟩
    · rintro ⟨l, hlMem, hlEq⟩
      have hLit : Literal.eval (evalAtom interp env) l = true :=
        (Literal.eval_eq_true_iff _ l).mpr hlEq
      refine ⟨l, hlMem, ?_⟩
      rw [(litObjectiveFP_spec interp env l).1 hLit]
      exact isZero_posZero
  unfold clauseObjectiveFPShortCircuit
  constructor
  · intro hT
    rw [hAnyIff.mpr hT]
    simp
  · intro hF
    have hAnyF : c.any (fun l ↦ (litObjectiveFP interp env l).isZero) = false := by
      rw [Bool.eq_false_iff, ne_eq, hAnyIff]
      simp [hF]
    rw [hAnyF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact clauseObjectiveFP_isGeOne_of_eval_false interp env c hF

private theorem cnfObjectiveFPShortCircuit_spec
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (env : Var → Float64) (φ : CNF (CompAtom 11 53 Var FunSym arity)) :
    (φ.eval (evalAtom interp env) = true →
      (cnfObjectiveFPShortCircuit interp env φ).isZero = true) ∧
    (φ.eval (evalAtom interp env) = false →
      IsGeOne (cnfObjectiveFPShortCircuit interp env φ)) := by
  have hFold : ∀ (ψ : CNF (CompAtom 11 53 Var FunSym arity)) (acc : Float64),
      IsNonnegTerm acc →
      ((acc.isZero = true ∧ ψ.eval (evalAtom interp env) = true) →
        (ψ.foldl (fun a c ↦ fpAdd a (clauseObjectiveFPShortCircuit interp env c)) acc).isZero =
          true) ∧
      ((IsGeOne acc ∨ ψ.eval (evalAtom interp env) = false) →
        IsGeOne (ψ.foldl (fun a c ↦
          fpAdd a (clauseObjectiveFPShortCircuit interp env c)) acc)) := by
    intro ψ
    induction ψ with
    | nil =>
      intro acc _
      refine ⟨fun ⟨hZ, _⟩ ↦ hZ, fun h ↦ ?_⟩
      rcases h with h1 | hF
      · exact h1
      · simp [CNF.eval_nil] at hF
    | cons c cs ih =>
      intro acc hAcc
      have hcSpec := clauseObjectiveFPShortCircuit_spec interp env c
      have hcTerm : IsNonnegTerm (clauseObjectiveFPShortCircuit interp env c) := by
        rw [isNonnegTerm_iff]
        cases hcE : c.eval (evalAtom interp env)
        · exact Or.inr (hcSpec.2 hcE)
        · left; rw [hcSpec.1 hcE]; exact isZero_posZero
      have hNextTerm : IsNonnegTerm (fpAdd acc (clauseObjectiveFPShortCircuit interp env c)) := by
        rw [isNonnegTerm_iff] at hAcc ⊢
        rcases hAcc with haZ | ha1
        · rw [isNonnegTerm_iff] at hcTerm
          rcases hcTerm with hcZ | hc1
          · exact Or.inl (fpAdd_isZero_of_isZero (by omega) haZ hcZ)
          · exact Or.inr (fpAdd_isGeOne_right (by omega) (by omega)
              ((isNonnegTerm_iff _).mpr (Or.inl haZ)) hc1)
        · exact Or.inr (fpAdd_isGeOne_left (by omega) (by omega) ha1 hcTerm)
      have hIH := ih _ hNextTerm
      constructor
      · rintro ⟨haZ, hConsT⟩
        rw [CNF.eval_cons, Bool.and_eq_true] at hConsT
        have hcZ : (clauseObjectiveFPShortCircuit interp env c).isZero = true := by
          rw [hcSpec.1 hConsT.1]; exact isZero_posZero
        exact hIH.1 ⟨fpAdd_isZero_of_isZero (by omega) haZ hcZ, hConsT.2⟩
      · intro hDisj
        rcases hDisj with ha1 | hConsF
        · exact hIH.2 (Or.inl (fpAdd_isGeOne_left (by omega) (by omega) ha1 hcTerm))
        · rw [CNF.eval_cons, Bool.and_eq_false_iff] at hConsF
          rcases hConsF with hcF | hcsF
          · exact hIH.2 (Or.inl (fpAdd_isGeOne_right (by omega) (by omega) hAcc (hcSpec.2 hcF)))
          · exact hIH.2 (Or.inr hcsF)
  have hBase := hFold φ posZero isNonnegTerm_posZero
  exact ⟨fun hT ↦ hBase.1 ⟨isZero_posZero, hT⟩, fun hF ↦ hBase.2 (Or.inr hF)⟩

/-- **Short-circuit R(1) in `Float64`**: `objectiveFPShortCircuit` is always non-negative and
never NaN. -/
theorem objectiveFPShortCircuit_nonneg
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (F : BoolExpr 11 53 Var FunSym arity) (env : Var → Float64) :
    fpGe (objectiveFPShortCircuit interp F env) posZero = true ∧
    (objectiveFPShortCircuit interp F env).isNaN = false := by
  have hSpec := cnfObjectiveFPShortCircuit_spec interp env (toCNF F)
  have hTerm : IsNonnegTerm (objectiveFPShortCircuit interp F env) := by
    rw [isNonnegTerm_iff]
    cases hE : (toCNF F).eval (evalAtom interp env)
    · exact Or.inr (hSpec.2 hE)
    · exact Or.inl (hSpec.1 hE)
  exact ⟨fpGe_posZero_of_isNonnegTerm (by omega) hTerm, not_isNaN_of_isNonnegTerm hTerm⟩

/-- **Short-circuit R(2) ∧ R(3) in `Float64`**: `objectiveFPShortCircuit F env == +0.0` iff
`env ⊨ F`. -/
theorem objectiveFPShortCircuit_eq_zero_iff
    (interp : ∀ f : FunSym, (Fin (arity f) → Float64) → Float64)
    (F : BoolExpr 11 53 Var FunSym arity) (env : Var → Float64) :
    fpEq (objectiveFPShortCircuit interp F env) posZero = true ↔ Satisfies interp F env := by
  have hSpec := cnfObjectiveFPShortCircuit_spec interp env (toCNF F)
  unfold objectiveFPShortCircuit
  rw [satisfies_iff, ← eval_toCNF interp env F]
  cases hE : (toCNF F).eval (evalAtom interp env)
  · simp [not_fpEq_posZero_of_isGeOne (by omega) (hSpec.2 hE)]
  · have hZ := hSpec.1 hE
    have hEq : fpEq (cnfObjectiveFPShortCircuit interp env (toCNF F)) posZero = true := by
      rw [fpEq_iff_toEReal (by omega)]
      refine ⟨isNaN_eq_false_of_isZero hZ, isNaN_posZero, ?_⟩
      rw [toEReal_posZero (by omega), toEReal_of_isFinite (isFinite_of_isZero (by omega) hZ),
        (toRat_eq_zero_iff _).mpr hZ]
      simp
    simp [hEq]

end Float64Objective

/-! ### Overflow-to-NaN counterexample for unshort-circuited `Float64` evaluation -/

private abbrev FalseAtom64 : BoolExpr 11 53 Empty Empty Empty.elim :=
  .comp .eq (.const posZero) (.const negInf)

private abbrev TrueAtom64 : BoolExpr 11 53 Empty Empty Empty.elim :=
  .comp .eq (.const posZero) (.const posZero)

/-- Build `n` left-associated disjunctions of `FalseAtom64`, followed by `TrueAtom64`. -/
private def repeatOrFalse : ℕ → BoolExpr 11 53 Empty Empty Empty.elim
  | 0 => FalseAtom64
  | n + 1 => .or (repeatOrFalse n) FalseAtom64

/-- Explicit 18-literal disjunction `(0.0 == -∞) ∨ ⋯ ∨ (0.0 == -∞) ∨ (0.0 == 0.0)`
(17 false literals followed by 1 true literal) demonstrating `(+∞) * 0.0 = NaN` overflow in
unshort-circuited IEEE-754 `Float64` evaluation of Equation (2) (`main.tex:293-297`). -/
def overflowCounterexampleFormula : BoolExpr 11 53 Empty Empty Empty.elim :=
  .or (repeatOrFalse 16) TrueAtom64

private theorem toCNF_repeatOrFalse (n : ℕ) :
    toCNF (repeatOrFalse n) =
      [List.replicate (n + 1) (⟨.eq, .const posZero, .const negInf⟩, true)] := by
  induction n with
  | zero =>
    unfold repeatOrFalse FalseAtom64
    rw [toCNF_comp]
    rfl
  | succ k ih =>
    unfold repeatOrFalse
    rw [toCNF_or, ih]
    unfold FalseAtom64
    rw [toCNF_comp, cnfOr_singleton]
    simp [List.replicate_succ']

private theorem toCNF_overflowCounterexample :
    toCNF overflowCounterexampleFormula =
      [List.replicate 17 (⟨.eq, .const posZero, .const negInf⟩, true) ++
        [(⟨.eq, .const posZero, .const posZero⟩, true)]] := by
  unfold overflowCounterexampleFormula
  rw [toCNF_or, toCNF_repeatOrFalse 16]
  unfold TrueAtom64
  rw [toCNF_comp, cnfOr_singleton]

private theorem thetaFP_posZero_negInf_ge :
    thetaFP (posZero : Float64) negInf = posInf ∨
      ((thetaFP (posZero : Float64) negInf).isFinite = true ∧
        (2 : ℚ) ^ (63 : ℕ) ≤ (thetaFP (posZero : Float64) negInf).toRat) := by
  have hNeq : fpEq (posZero : Float64) negInf = false := by
    rw [Bool.eq_false_iff, ne_eq, fpEq_iff_toEReal (by omega)]
    intro ⟨_, _, hER⟩
    rw [toEReal_posZero (by omega), toEReal_negInf] at hER
    exact EReal.zero_ne_bot hER
  have hThetaGe : (2 : ℕ) ^ 63 ≤ thetaNat (posZero : Float64) negInf := by
    rw [thetaNat_of_not_isNaN_not_fpEq isNaN_posZero isNaN_negInf hNeq, toBitsNat_posZero,
      Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
    exact toBitsNat_negInf_ge (eb := 11) (sb := 53)
  have hQ : (2 : ℚ) ^ (63 : ℕ) ≤ (thetaNat (posZero : Float64) negInf : ℚ) := by
    exact_mod_cast hThetaGe
  rw [thetaFP_eq_roundRNE]
  exact roundRNE_ge_two_pow (eb := 11) (sb := 53) (by omega) (by omega) false hQ

private theorem foldl_falseLit_ge_two_pow (k : ℕ) :
    let lit : Literal (CompAtom 11 53 Empty Empty Empty.elim) :=
      (⟨.eq, .const posZero, .const negInf⟩, true)
    let res := (List.replicate k lit).foldl
      (fun acc l ↦ fpMul acc (litObjectiveFP emptyInterp Empty.elim l)) one
    res = posInf ∨ (res.isFinite = true ∧ (2 : ℚ) ^ (63 * k) ≤ res.toRat) := by
  induction k with
  | zero =>
    right
    refine ⟨isFinite_one (by omega), ?_⟩
    simp [toRat_one (eb := 11) (sb := 53) (by omega)]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hStep : litObjectiveFP emptyInterp Empty.elim
        (⟨.eq, .const posZero, .const negInf⟩, true) = thetaFP posZero negInf := by
      unfold litObjectiveFP
      simp only [Bool.not_true, evalFP_const]
      exact compDistFP_eq_false posZero negInf
    rw [hStep]
    have hMul := fpMul_ge_two_pow (eb := 11) (sb := 53) (by omega) (by omega)
      ih thetaFP_posZero_negInf_ge
    rwa [show 63 * m + 63 = 63 * (m + 1) by omega] at hMul

/-- **Counterexample to unshort-circuited `Float64` R(1) and R(3)** (`main.tex:293-297`,
`main.tex:360-361`): `overflowCounterexampleFormula` is satisfied, has exact real objective `0`,
and has short-circuiting `Float64` objective `0`, yet direct left-to-right `Float64` evaluation
overflows to `(+∞) * 0.0 = NaN`, falsifying both `G_FP(x) ≥ 0` (**R(1)**) and `G_FP(x) == 0`
(**R(3)**). -/
theorem objectiveFP_overflow_counterexample :
    Satisfies emptyInterp overflowCounterexampleFormula Empty.elim ∧
    objective emptyInterp overflowCounterexampleFormula Empty.elim = 0 ∧
    fpEq (objectiveFPShortCircuit emptyInterp overflowCounterexampleFormula Empty.elim) posZero =
      true ∧
    (objectiveFP emptyInterp overflowCounterexampleFormula Empty.elim).isNaN = true ∧
    fpGe (objectiveFP emptyInterp overflowCounterexampleFormula Empty.elim) posZero = false ∧
    fpEq (objectiveFP emptyInterp overflowCounterexampleFormula Empty.elim) posZero = false := by
  have hSat : Satisfies emptyInterp overflowCounterexampleFormula Empty.elim := by
    rw [satisfies_iff]
    unfold overflowCounterexampleFormula TrueAtom64
    rw [evalBool_or, evalBool_comp, evalFP_const, evalComp_eq,
      fpEq_refl_of_not_isNaN isNaN_posZero, Bool.or_true]
  have hExactZero : objective emptyInterp overflowCounterexampleFormula Empty.elim = 0 :=
    objective_eq_zero_of_satisfies (by omega) _ _ _ hSat
  have hShortZero :
      fpEq (objectiveFPShortCircuit emptyInterp overflowCounterexampleFormula Empty.elim) posZero =
        true :=
    (objectiveFPShortCircuit_eq_zero_iff _ _ _).mpr hSat
  let falseLit : Literal (CompAtom 11 53 Empty Empty Empty.elim) :=
    (⟨.eq, .const posZero, .const negInf⟩, true)
  have h17Inf :
      (List.replicate 17 falseLit).foldl
        (fun acc l ↦ fpMul acc (litObjectiveFP emptyInterp Empty.elim l)) one = posInf := by
    rcases foldl_falseLit_ge_two_pow 17 with hInf | ⟨hFin, hGe⟩
    · exact hInf
    · exfalso
      have hLt := magRat_lt_two_pow_emax_succ (eb := 11) (sb := 53) (by omega) hFin
      set acc17 := (List.replicate 17 falseLit).foldl
          (fun acc l ↦ fpMul acc (litObjectiveFP emptyInterp Empty.elim l)) one
      have hSignF : acc17.sign = false :=
        sign_eq_false_of_toRat_pos (lt_of_lt_of_le (by positivity) hGe)
      have hRatEqMag : acc17.toRat = acc17.magRat := by
        rw [toRat_eq_if, hSignF]; simp
      rw [hRatEqMag] at hGe
      have hEmax11 : emax 11 + 1 = (1024 : ℕ) := by
        rw [emax_eq, bias_eq]; norm_num
      have hPowLe : (2 : ℚ) ^ (emax 11 + 1) ≤ (2 : ℚ) ^ (63 * 17) := by
        rw [hEmax11, zpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact not_lt.mpr (le_trans hPowLe hGe) hLt
  have hObjNaN :
      (objectiveFP emptyInterp overflowCounterexampleFormula Empty.elim).isNaN = true := by
    unfold objectiveFP cnfObjectiveFP
    rw [toCNF_overflowCounterexample]
    simp only [List.foldl_cons, List.foldl_nil]
    apply fpAdd_isNaN_right (by omega)
    unfold clauseObjectiveFP
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h17Inf]
    have hTrueLit : litObjectiveFP emptyInterp Empty.elim
        (⟨.eq, .const posZero, .const posZero⟩, true) = posZero := by
      exact (litObjectiveFP_spec emptyInterp Empty.elim
        (⟨.eq, .const posZero, .const posZero⟩, true)).1 (by
          rw [Literal.eval_eq_true_iff, evalAtom_eq, evalFP_const]
          dsimp only
          rw [evalComp_eq]
          exact fpEq_refl_of_not_isNaN isNaN_posZero)
    rw [hTrueLit, fpMul_posInf_posZero (by omega)]
    exact isNaN_qNaN (by omega)
  exact ⟨hSat, hExactZero, hShortZero, hObjNaN,
    fpGe_eq_false_of_isNaN (Or.inl hObjNaN), fpEq_eq_false_of_isNaN (Or.inl hObjNaN)⟩

end Papers.arxiv_2509_16237
