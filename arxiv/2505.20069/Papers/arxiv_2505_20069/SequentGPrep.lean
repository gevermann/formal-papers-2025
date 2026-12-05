module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20069.SequentGSim
public import Papers.arxiv_2505_20069.SequentGUnfold
public import Papers.arxiv_2505_20069.QRAT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prenex QBF Translation, Quantifier-Free Encoding, and Universal Elimination

This module provides prenex QBF constructors (`litToQBF`, `clauseToQBF`, `cnfToQBF`,
`prenexToQBF`, `qbfToProp`, `dualPrenex`), quantifier-free Definition 8 equivalence
(`qbfExtEnc_qf_iff`), right-to-left universal strategy elimination (`elim_strategyConj`), and
renaming/variable-collection helpers used by `SequentGTrue.lean` to prove Theorem 4.

## Main definitions

- `Papers.arxiv_2505_20069.litToQBF`, `Papers.arxiv_2505_20069.clauseToQBF`,
  `Papers.arxiv_2505_20069.cnfToQBF`, `Papers.arxiv_2505_20069.prenexToQBF`,
  `Papers.arxiv_2505_20069.qbfToProp`, `Papers.arxiv_2505_20069.dualPrenex`.

## Main results

- `Papers.arxiv_2505_20069.qbfExtEnc_qf_iff`: quantifier-free `QBFExtEnc` equivalence.
- `Papers.arxiv_2505_20069.elim_strategyConj`: right-to-left universal strategy elimination.
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Prenex QBF Constructors, Dual Prefix, and Quantifier-Free Translation -/

/-- Convert a literal to a `Cslib.Logic.PL.QBF`. -/
@[expose] def litToQBF (l : Literal V) : QBF V :=
  if l.2 then .var l.1 else .not (.var l.1)

/-- Convert a clause to a `Cslib.Logic.PL.QBF` disjunction. -/
@[expose] def clauseToQBF : Clause V → QBF V
  | [] => .bot
  | l :: rest => .or (litToQBF l) (clauseToQBF rest)

/-- Convert a CNF formula to a `Cslib.Logic.PL.QBF` conjunction. -/
@[expose] def cnfToQBF : CNF V → QBF V
  | [] => .top
  | C :: rest => .and (clauseToQBF C) (cnfToQBF rest)

/-- Prefix a `QBF` with a list of quantifiers `(true, x)` for `∃ x` and `(false, x)` for `∀ x`. -/
@[expose] def prenexToQBF : List (Bool × V) → QBF V → QBF V
  | [], A => A
  | (true, x) :: rest, A => .ex x (prenexToQBF rest A)
  | (false, x) :: rest, A => .all x (prenexToQBF rest A)

/-- Convert a quantifier-free `QBF` to a `Cslib.Logic.PL.Proposition` (matching `clauseToProp` and
`propConj` on CNF formulas). -/
@[expose] def qbfToProp : QBF V → Proposition V
  | .var v => .atom v
  | .top => Proposition.verum
  | .bot => .falsum
  | .not A => Proposition.neg (qbfToProp A)
  | .and A B => .and (qbfToProp A) (qbfToProp B)
  | .or A B => .or (qbfToProp A) (qbfToProp B)
  | .ex _ A => qbfToProp A
  | .all _ A => qbfToProp A

/-- Flip every quantifier in a binder list (`∀ ↔ ∃`). -/
@[expose] def dualBinders (bs : List (Bool × V)) : List (Bool × V) :=
  bs.map (fun p => (!p.1, p.2))

/-- Dual prenex prefix `Π̄`: flips `∀ ↔ ∃` on every binder. -/
@[expose] def dualPrenex (P : PrenexPrefix V) : PrenexPrefix V where
  binders := dualBinders P.binders
  nodup := by
    have h : (dualBinders P.binders).map Prod.snd = P.binders.map Prod.snd := by
      simp [dualBinders, Function.comp_def]
    rw [h]; exact P.nodup

theorem litToQBF_true (v : V) : litToQBF (v, true) = .var v := rfl
theorem litToQBF_false (v : V) : litToQBF (v, false) = .not (.var v) := rfl
theorem litToQBF_eq_ite (l : Literal V) :
    litToQBF l = if l.2 then .var l.1 else .not (.var l.1) := rfl

@[simp] theorem clauseToQBF_nil : clauseToQBF ([] : Clause V) = .bot := rfl
@[simp] theorem clauseToQBF_cons (l : Literal V) (rest : Clause V) :
    clauseToQBF (l :: rest) = .or (litToQBF l) (clauseToQBF rest) := rfl

@[simp] theorem cnfToQBF_nil : cnfToQBF ([] : CNF V) = .top := rfl
@[simp] theorem cnfToQBF_cons (C : Clause V) (rest : CNF V) :
    cnfToQBF (C :: rest) = .and (clauseToQBF C) (cnfToQBF rest) := rfl

@[simp] theorem prenexToQBF_nil (A : QBF V) : prenexToQBF [] A = A := rfl
@[simp] theorem prenexToQBF_cons_true (x : V) (rest : List (Bool × V)) (A : QBF V) :
    prenexToQBF ((true, x) :: rest) A = .ex x (prenexToQBF rest A) := rfl
@[simp] theorem prenexToQBF_cons_false (x : V) (rest : List (Bool × V)) (A : QBF V) :
    prenexToQBF ((false, x) :: rest) A = .all x (prenexToQBF rest A) := rfl

theorem dualBinders_eq_map (bs : List (Bool × V)) :
    dualBinders bs = bs.map (fun p => (!p.1, p.2)) := rfl

@[simp] theorem dualPrenex_binders (P : PrenexPrefix V) :
    (dualPrenex P).binders = dualBinders P.binders := rfl

theorem qbfToProp_litToQBF (l : Literal V) : qbfToProp (litToQBF l) = litToProp l := by
  rcases l with ⟨v, b⟩; cases b <;> simp [litToQBF, qbfToProp, litToProp_false, litToProp_true]

theorem qbfToProp_clauseToQBF (C : Clause V) : qbfToProp (clauseToQBF C) = clauseToProp C := by
  induction C with
  | nil => simp [qbfToProp, clauseToProp_nil]
  | cons l rest ih => simp [qbfToProp, qbfToProp_litToQBF, clauseToProp_cons, ih]

theorem qbfToProp_cnfToQBF (φ : CNF V) :
    qbfToProp (cnfToQBF φ) = propConj (φ.map clauseToProp) := by
  induction φ with
  | nil => simp [qbfToProp, propConj_nil]
  | cons C rest ih =>
    simp [qbfToProp, propConj_cons, qbfToProp_clauseToQBF, ih]

theorem qbfBoundVars_clauseToQBF [DecidableEq V] (C : Clause V) :
    qbfBoundVars (clauseToQBF C) = ∅ := by
  induction C with
  | nil => rfl
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    cases b <;> simp [litToQBF, ih]

theorem qbfBoundVars_cnfToQBF [DecidableEq V] (φ : CNF V) :
    qbfBoundVars (cnfToQBF φ) = ∅ := by
  induction φ with
  | nil => rfl
  | cons C rest ih => simp [qbfBoundVars_clauseToQBF, ih]

theorem qbfFreeVars_clauseToQBF [DecidableEq V] (C : Clause V) :
    (clauseToQBF C).freeVars = (C.map Prod.fst).toFinset := by
  induction C with
  | nil => simp
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    cases b <;> simp [litToQBF, QBF.freeVars_or, QBF.freeVars_not,
      QBF.freeVars_var, ih]

theorem qbfFreeVars_cnfToQBF_subset [DecidableEq V] {S : Finset V} (φ : CNF V)
    (hV : ∀ C ∈ φ, ∀ l ∈ C, l.1 ∈ S) : (cnfToQBF φ).freeVars ⊆ S := by
  induction φ with
  | nil => simp
  | cons C rest ih =>
    intro v hv
    simp only [cnfToQBF, QBF.freeVars_and, Finset.mem_union] at hv
    rcases hv with hC | hr
    · rw [qbfFreeVars_clauseToQBF, List.mem_toFinset, List.mem_map] at hC
      obtain ⟨l, hl, rfl⟩ := hC
      exact hV C List.mem_cons_self l hl
    · exact ih (fun D hD => hV D (List.mem_cons_of_mem _ hD)) hr

theorem propVars_qbfToProp_eq [DecidableEq V] {A : QBF V} (hqf : qbfBoundVars A = ∅) :
    propVars (qbfToProp A) = A.freeVars := by
  induction A with
  | var v => simp [qbfToProp]
  | top => simp [qbfToProp, Proposition.verum]
  | bot => simp [qbfToProp]
  | not A ih => simp [qbfToProp, Proposition.neg, ih hqf]
  | and A B ihA ihB =>
    simp only [qbfBoundVars_and, Finset.union_eq_empty] at hqf
    simp [qbfToProp, ihA hqf.1, ihB hqf.2]
  | or A B ihA ihB =>
    simp only [qbfBoundVars_or, Finset.union_eq_empty] at hqf
    simp [qbfToProp, ihA hqf.1, ihB hqf.2]
  | ex _ _ _ | all _ _ _ => simp at hqf

theorem propSize_qbfToProp_le (A : QBF V) : propSize (qbfToProp A) ≤ 3 * A.size := by
  induction A with
  | var _ => simp [qbfToProp, QBF.size]
  | top => simp [qbfToProp, QBF.size, Proposition.verum]
  | bot => simp [qbfToProp, QBF.size]
  | not A ih => simp [qbfToProp, QBF.size, Proposition.neg]; omega
  | and A B ihA ihB | or A B ihA ihB => simp [qbfToProp, QBF.size]; omega
  | ex _ A ih | all _ A ih => simp [qbfToProp, QBF.size]; omega

theorem qbfSize_prenexToQBF (bs : List (Bool × V)) (A : QBF V) :
    (prenexToQBF bs A).size = bs.length + A.size := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    cases q <;> simp [QBF.size, ih] <;> omega

theorem qbfSize_clauseToQBF_le (C : Clause V) : (clauseToQBF C).size ≤ 3 * C.length + 1 := by
  induction C with
  | nil => simp [QBF.size]
  | cons l rest ih =>
    rcases l with ⟨v, b⟩
    cases b <;> simp [litToQBF, QBF.size] <;> omega

theorem qbfSize_cnfToQBF_le (φ : CNF V) : (cnfToQBF φ).size ≤ 4 * cnfSize φ + 1 := by
  induction φ with
  | nil => simp [QBF.size]
  | cons C rest ih =>
    have := qbfSize_clauseToQBF_le C
    simp only [cnfToQBF, QBF.size, cnfSize_eq_sum, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem qbfFreeVars_prenexToQBF [DecidableEq V] (bs : List (Bool × V)) (A : QBF V) :
    (prenexToQBF bs A).freeVars = A.freeVars \ (bs.map Prod.snd).toFinset := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    cases q <;>
      simp only [prenexToQBF, QBF.freeVars_all, QBF.freeVars_ex, ih, List.map_cons,
        List.toFinset_cons] <;>
      ext w <;> simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] <;> tauto

theorem qbfBoundVars_prenexToQBF [DecidableEq V] (bs : List (Bool × V)) (A : QBF V) :
    qbfBoundVars (prenexToQBF bs A) = (bs.map Prod.snd).toFinset ∪ qbfBoundVars A := by
  induction bs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    cases q <;>
      simp only [prenexToQBF_cons_false, prenexToQBF_cons_true, qbfBoundVars_all, qbfBoundVars_ex,
        ih, List.map_cons, List.toFinset_cons] <;>
      ext w <;> simp

theorem qbf_eval_dualPrenex [DecidableEq V] (bs : List (Bool × V)) (A : QBF V) (σ : V → Bool) :
    (prenexToQBF (dualBinders bs) (.not A)).eval σ = !(prenexToQBF bs A).eval σ := by
  induction bs generalizing σ with
  | nil => simp [dualBinders, QBF.eval_not]
  | cons p rest ih =>
    rcases p with ⟨q, x⟩
    cases q
    · rw [dualBinders, List.map_cons]
      simp only [Bool.not_false, prenexToQBF, QBF.eval_ex, QBF.eval_all]
      rw [← dualBinders, ih, ih]
      cases (prenexToQBF rest A).eval (Function.update σ x false) <;>
        cases (prenexToQBF rest A).eval (Function.update σ x true) <;> rfl
    · rw [dualBinders, List.map_cons]
      simp only [Bool.not_true, prenexToQBF, QBF.eval_all, QBF.eval_ex]
      rw [← dualBinders, ih, ih]
      cases (prenexToQBF rest A).eval (Function.update σ x false) <;>
        cases (prenexToQBF rest A).eval (Function.update σ x true) <;> rfl

theorem qbf_eval_qbfToProp [DecidableEq V] {A : QBF V} (hqf : qbfBoundVars A = ∅) (σ : V → Bool) :
    (qbfToProp A).eval σ = A.eval σ := by
  induction A with
  | var _ => rfl
  | top => simp [qbfToProp, Proposition.verum]
  | bot => rfl
  | not A ih => simp [qbfToProp, Proposition.neg, ih hqf]
  | and A B ihA ihB =>
    simp only [qbfBoundVars_and, Finset.union_eq_empty] at hqf
    simp [qbfToProp, ihA hqf.1, ihB hqf.2]
  | or A B ihA ihB =>
    simp only [qbfBoundVars_or, Finset.union_eq_empty] at hqf
    simp [qbfToProp, ihA hqf.1, ihB hqf.2]
  | ex _ _ _ | all _ _ _ => simp at hqf

/-! ### 2. Propositional Helpers, Quantifier-Free Encoding Equivalence, and Universal Elimination -/

private def vec5P {W : Type*} (A B C D E : Proposition W) : Fin 5 → Proposition W
  | ⟨0, _⟩ => A | ⟨1, _⟩ => B | ⟨2, _⟩ => C | ⟨3, _⟩ => D | ⟨4, _⟩ => E

private theorem frege_taut5P (S : Proposition (Fin 5)) (hS : IsTautology S) :
    ∃ n B : ℕ, ∀ {W : Type*} (Γ : List (Proposition W))
      (A B' C D E : Proposition W) (M : ℕ),
      propSize A ≤ M → propSize B' ≤ M → propSize C ≤ M →
      propSize D ≤ M → propSize E ≤ M → 1 ≤ M →
      FregeBounded Γ (S.subst (vec5P A B' C D E)) n (M * B) := by
  obtain ⟨n, B, h⟩ := FregeBounded.of_schema S hS
  refine ⟨n, B, fun Γ A B' C D E M hA hB hC hD hE hM => h Γ (vec5P A B' C D E) M
    (fun i => match i with
      | ⟨0, _⟩ => hA | ⟨1, _⟩ => hB | ⟨2, _⟩ => hC | ⟨3, _⟩ => hD | ⟨4, _⟩ => hE) hM⟩

private theorem sch_qf_var : IsTautology (propIff (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp [eval_propIff]

private theorem sch_qf_bot :
    IsTautology (Proposition.imp (.imp Proposition.verum (propIff (.atom (0 : Fin 1)) .falsum))
      (propIff (.atom 0) .falsum)) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_falsum_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_qf_top :
    IsTautology (Proposition.imp
      (.imp Proposition.verum (propIff (.atom (0 : Fin 1)) Proposition.verum))
      (propIff (.atom 0) Proposition.verum)) := by
  intro σ; simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

private theorem sch_qf_not :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp Proposition.verum
          (propIff (.atom 2) (.and (Proposition.neg (.atom 0)) Proposition.verum)))
        (propIff (.atom 2) (Proposition.neg (.atom 1))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_qf_and :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 5)) (.atom 1))
      (.imp (propIff (.atom 2) (.atom 3))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.and (.atom 0) (.and (.atom 2) Proposition.verum))))
          (propIff (.atom 4) (.and (.atom 1) (.atom 3)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_and_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

private theorem sch_qf_or :
    IsTautology (Proposition.imp (propIff (.atom (0 : Fin 5)) (.atom 1))
      (.imp (propIff (.atom 2) (.atom 3))
        (.imp (.imp Proposition.verum
            (propIff (.atom 4) (.or (.atom 0) (.or (.atom 2) .falsum))))
          (propIff (.atom 4) (.or (.atom 1) (.atom 3)))))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_or_bool,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl

theorem sch_unit_neg_of_or_bot :
    IsTautology (Proposition.imp (.or (Proposition.neg (.atom (0 : Fin 1))) .falsum)
      (.imp Proposition.verum (Proposition.neg (.atom 0)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_or_bool, Proposition.eval_falsum_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> rfl

theorem sch_aunfold_chain :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 4)) (.atom 1))
      (.imp (.imp (.and (.atom 1) (.atom 2)) (.atom 3))
        (.imp (.and (.atom 2) (.atom 0)) (.atom 3)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl

theorem sch_eunfold_chain :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (.atom 1))
      (.imp (.imp (.atom 1) (.atom 2)) (.imp (.atom 0) (.atom 2)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

theorem sch_close_with_matrix :
    IsTautology (Proposition.imp (.imp (.atom (0 : Fin 3)) (Proposition.neg (.atom 1)))
      (.imp (propIff (.atom 1) (.atom 2))
        (.imp (.atom 2) (.imp (.atom 0) .falsum)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, eval_propIff, Proposition.eval_falsum_bool,
    Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl

private theorem sch_elim_univ_step :
    IsTautology (Proposition.imp
      (.imp (.and (propIff Proposition.verum (Proposition.neg (.atom (0 : Fin 2)))) (.atom 1))
        .falsum)
      (.imp (.imp (.and (propIff .falsum (Proposition.neg (.atom 0))) (.atom 1)) .falsum)
        (.imp (.atom 1) .falsum))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, eval_propIff,
    Proposition.eval_falsum_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem sch_verum_imp_bot :
    IsTautology (V := Fin 1) (Proposition.imp (.imp Proposition.verum .falsum) .falsum) := by
  intro σ; simp

theorem sch_verum_t : IsTautology (Proposition.imp (.atom (0 : Fin 1)) (.atom 0)) := by
  intro σ; simp

theorem sch_and_intro_t :
    IsTautology (Proposition.imp (.atom (0 : Fin 2))
      (.imp (.atom 1) (.and (.atom 0) (.atom 1)))) := by
  intro σ
  simp only [Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool]
  cases σ 0 <;> cases σ 1 <;> rfl

private theorem indExtOrFormula_nil_t (c : ℕ) :
    indExtOrFormula [] c [] = .imp Proposition.verum (propIff (.atom c) .falsum) := by
  simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_nil]

private theorem indExtAndFormula_nil_t (c : ℕ) :
    indExtAndFormula [] c [] = .imp Proposition.verum (propIff (.atom c) Proposition.verum) := by
  simp [indExtAndFormula_eq_imp, propConj_nil]

private theorem indExtAndFormula_not_t (c a : ℕ) :
    indExtAndFormula [] c [(a, false)] =
      .imp Proposition.verum
        (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)) := by
  simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_false]

private theorem indExtAndFormula_pair_t (c a b : ℕ) :
    indExtAndFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum
        (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))) := by
  simp [indExtAndFormula_eq_imp, propConj_nil, propConj_cons, litToProp_true]

private theorem indExtOrFormula_pair_t (c a b : ℕ) :
    indExtOrFormula [] c [(a, true), (b, true)] =
      .imp Proposition.verum
        (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))) := by
  simp [indExtOrFormula_eq_imp, propConj_nil, propDisj_cons, propDisj_nil, litToProp_true]

/-- For any quantifier-free QBF `A` encoded by `e` in `(pfx1, L₁)`, `IndExtFrege + ∀red` derives
`e ↔ qbfToProp A` in `O(A.size)` steps and `O(A.size)` formula size. -/
theorem qbfExtEnc_qf_iff :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      {A : QBF ℕ} {e : ℕ},
      qbfBoundVars A = ∅ →
      QBFExtEnc pfx1 L₁ A e →
      A.freeVars ⊆ pfx1.allVars →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * A.size) (B * A.size) ∧
        propIff (.atom e) (qbfToProp A) ∈ L₂ := by
  obtain ⟨nV, BV, hV⟩ := frege_taut1 _ sch_qf_var
  obtain ⟨nB, BB, hB⟩ := frege_taut1 _ sch_qf_bot
  obtain ⟨nT, BT, hT⟩ := frege_taut1 _ sch_qf_top
  obtain ⟨nN, BN, hN⟩ := frege_taut3 _ sch_qf_not
  obtain ⟨nA, BA, hA⟩ := frege_taut5P _ sch_qf_and
  obtain ⟨nO, BO, hO⟩ := frege_taut5P _ sch_qf_or
  let k := nV + nB + nT + nN + nA + nO + 16
  let B := 32 * (BV + BB + BT + BN + BA + BO + 16)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁ A e} hqf henc hfv => ?_⟩
  have hiff_vars : ∀ (G : QBF ℕ) (g : ℕ), qbfBoundVars G = ∅ → G.freeVars ⊆ pfx1.allVars →
      g ∈ pfx1.allVars → propVars (propIff (.atom g) (qbfToProp G)) ⊆ pfx1.allVars :=
    fun G g hqg hGf hg w hw => by
      simp only [propIff_eq_and_imp, propVars_and, propVars_imp, propVars_atom,
        propVars_qbfToProp_eq hqg,
        Finset.mem_union, Finset.mem_singleton] at hw
      rcases hw with (rfl | h) | (h | rfl)
      · exact hg
      · exact hGf h
      · exact hGf h
      · exact hg
  suffices ∀ (Lcur : List (Proposition ℕ)), L₁ ⊆ Lcur →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 Lcur pfx1 L₂ (k * A.size) (B * A.size) ∧
        propIff (.atom e) (qbfToProp A) ∈ L₂ from this L₁ (fun _ h => h)
  induction henc with
  | var u hu =>
    intro Lcur _
    have hF := hV [] (.atom u)
    change FregeBounded [] (propIff (.atom u) (.atom u)) _ _ at hF
    obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := Lcur) (by simp) (by simp) (hiff_vars (.var u) u rfl hfv hu) hF
    exact ⟨L₂, hg.mono (by simp [QBF.size, k]; omega) (by simp [QBF.size, B]; omega), hm⟩
  | bot c hc _ hdef =>
    intro Lcur hLsub
    have hF0 := hB [indExtOrFormula [] c []] (.atom c)
    change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom c) .falsum))
      (propIff (.atom c) .falsum)) _ _ at hF0
    rw [← indExtOrFormula_nil_t c] at hF0
    have hF := hF0.mp (FregeBounded.hyp List.mem_cons_self)
    have hdv : propVars (indExtOrFormula [] c []) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtOrFormula_subset [] c [] hw
      simp only [List.map_nil, List.toFinset_nil, Finset.union_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at this
      exact this ▸ Finset.mem_union_right _ hc
    obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := Lcur) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLsub hdef)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdv)
      (hiff_vars .bot c rfl hfv (Finset.mem_union_right _ hc)) hF
    refine ⟨L₂, hg.mono (by simp [QBF.size, k]; omega) ?_, hm⟩
    have hsz : propSize (indExtOrFormula [] c []) ≤ 20 :=
      (propSize_indExtOrFormula_le [] c []).trans (by simp)
    simp only [QBF.size, propSize_atom, propSize_propIff, propSize_falsum, one_mul, mul_one]
    dsimp only [B]; omega
  | top c hc _ hdef =>
    intro Lcur hLsub
    have hF0 := hT [indExtAndFormula [] c []] (.atom c)
    change FregeBounded _ (.imp (.imp Proposition.verum (propIff (.atom c) Proposition.verum))
      (propIff (.atom c) Proposition.verum)) _ _ at hF0
    rw [← indExtAndFormula_nil_t c] at hF0
    have hF := hF0.mp (FregeBounded.hyp List.mem_cons_self)
    have hdv : propVars (indExtAndFormula [] c []) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [] hw
      simp only [List.map_nil, List.toFinset_nil, Finset.union_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at this
      exact this ▸ Finset.mem_union_right _ hc
    obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := Lcur) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hLsub hdef)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hdv)
      (hiff_vars .top c rfl hfv (Finset.mem_union_right _ hc)) hF
    refine ⟨L₂, hg.mono (by simp [QBF.size, k]; omega) ?_, hm⟩
    have hsz : propSize (indExtAndFormula [] c []) ≤ 20 :=
      (propSize_indExtAndFormula_le [] c []).trans (by simp)
    simp only [QBF.size, propSize_atom, propSize_propIff, propSize_bot, propSize_imp, one_mul,
      mul_one]
    dsimp only [B]; omega
  | @not A a c hAe hc _ hdef ih =>
    intro Lcur hLsub
    have hfvA : A.freeVars ⊆ pfx1.allVars := by simpa [QBF.freeVars_not] using hfv
    obtain ⟨La, hga, hma⟩ := ih hqf hfvA Lcur hLsub
    let Γ := [propIff (.atom a) (qbfToProp A), indExtAndFormula [] c [(a, false)]]
    have hF0 := hN Γ (.atom a) (qbfToProp A) (.atom c)
    change FregeBounded Γ (.imp (propIff (.atom a) (qbfToProp A))
      (.imp (.imp Proposition.verum
          (propIff (.atom c) (.and (Proposition.neg (.atom a)) Proposition.verum)))
        (propIff (.atom c) (Proposition.neg (qbfToProp A))))) _ _ at hF0
    rw [← indExtAndFormula_not_t c a] at hF0
    have hF := (hF0.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    have hdv : propVars (indExtAndFormula [] c [(a, false)]) ⊆ pfx1.allVars := fun w hw => by
      have := propVars_indExtAndFormula_subset [] c [(a, false)] hw
      simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
        Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
      rcases this with rfl | rfl
      · exact Finset.mem_union_right _ hc
      · exact hAe.var_in_allVars
    obtain ⟨L₂, hg2, hm2⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := La)
      (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                      · exact hma
                      · rw [List.mem_singleton.1 hδ]; exact hga.subset (hLsub hdef))
      (fun δ hδ => by rcases List.mem_cons.1 hδ with rfl | hδ
                      · exact hiff_vars A a hqf hfvA hAe.var_in_allVars
                      · rw [List.mem_singleton.1 hδ]; exact hdv)
      (hiff_vars (.not A) c hqf hfv (Finset.mem_union_right _ hc)) hF
    refine ⟨L₂, (hga.trans hg2).mono ?_ ?_, hm2⟩
    · simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega
    · have hA1 : 1 ≤ A.size := qbfSize_pos_g A
      have hszA := propSize_qbfToProp_le A
      have hszd : propSize (indExtAndFormula [] c [(a, false)]) ≤ 30 :=
        (propSize_indExtAndFormula_le [] c [(a, false)]).trans (by simp)
      have hBN_le : max 1 (max (propSize (qbfToProp A)) 1) * BN ≤ B * (A.size + 1) := by
        calc _ ≤ (3 * (A.size + 1)) * BN := Nat.mul_le_mul_right BN (by omega)
          _ = (3 * BN) * (A.size + 1) := by ring
          _ ≤ B * (A.size + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      have h32 : 32 * (A.size + 1) ≤ B * (A.size + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      simp only [QBF.size, propSize_atom, propSize_propIff, propSize_imp, propSize_bot]
      refine max_le (Nat.mul_le_mul_left B (by omega))
        (max_le (max_le (max_le (max_le hBN_le (by omega)) (by omega)) (by omega)) (by omega))
  | @and A₁ A₂ a b c hA₁ hA₂ hc _ hdef ih1 ih2 =>
    intro Lcur hLsub
    simp only [qbfBoundVars_and, Finset.union_eq_empty] at hqf
    simp only [QBF.freeVars_and, Finset.union_subset_iff] at hfv
    obtain ⟨L₂, hg1, hm1⟩ := ih1 hqf.1 hfv.1 Lcur hLsub
    obtain ⟨L₃, hg2, hm2⟩ := ih2 hqf.2 hfv.2 L₂ (List.Subset.trans hLsub hg1.subset)
    let Γ := [propIff (.atom a) (qbfToProp A₁), propIff (.atom b) (qbfToProp A₂),
      indExtAndFormula [] c [(a, true), (b, true)]]
    have hsz1 := propSize_qbfToProp_le A₁
    have hsz2 := propSize_qbfToProp_le A₂
    have h1 : 1 ≤ A₁.size := qbfSize_pos_g A₁
    have h2 : 1 ≤ A₂.size := qbfSize_pos_g A₂
    set M := 3 * (A₁.size + A₂.size + 1)
    have hF0 := hA Γ (.atom a) (qbfToProp A₁) (.atom b) (qbfToProp A₂) (.atom c) M
      (by simp [M]; omega) (by dsimp only [M]; omega) (by simp [M]; omega)
      (by dsimp only [M]; omega) (by simp [M]; omega) (by dsimp only [M]; omega)
    change FregeBounded Γ (.imp (propIff (.atom a) (qbfToProp A₁))
      (.imp (propIff (.atom b) (qbfToProp A₂))
        (.imp (.imp Proposition.verum
            (propIff (.atom c) (.and (.atom a) (.and (.atom b) Proposition.verum))))
          (propIff (.atom c) (.and (qbfToProp A₁) (qbfToProp A₂)))))) _ _ at hF0
    rw [← indExtAndFormula_pair_t c a b] at hF0
    have hF := ((hF0.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hdv : propVars (indExtAndFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars :=
      fun w hw => by
        have := propVars_indExtAndFormula_subset [] c [(a, true), (b, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl
        · exact Finset.mem_union_right _ hc
        · exact hA₁.var_in_allVars
        · exact hA₂.var_in_allVars
    obtain ⟨L₄, hg3, hm3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := L₃)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hg2.subset hm1
        · exact hm2
        · exact (hg1.trans hg2).subset (hLsub hdef))
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hiff_vars A₁ a hqf.1 hfv.1 hA₁.var_in_allVars
        · exact hiff_vars A₂ b hqf.2 hfv.2 hA₂.var_in_allVars
        · exact hdv)
      (hiff_vars (.and A₁ A₂) c (by simp [hqf.1, hqf.2])
        (by simp [QBF.freeVars_and, hfv.1, hfv.2]) (Finset.mem_union_right _ hc)) hF
    refine ⟨L₄, ((hg1.trans hg2).trans hg3).mono ?_ ?_, hm3⟩
    · simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega
    · have hszd : propSize (indExtAndFormula [] c [(a, true), (b, true)]) ≤ 40 :=
        (propSize_indExtAndFormula_le [] c [(a, true), (b, true)]).trans (by simp)
      have hBA_le : M * BA ≤ B * (A₁.size + A₂.size + 1) := by
        calc M * BA = (3 * BA) * (A₁.size + A₂.size + 1) := by dsimp only [M]; ring
          _ ≤ B * (A₁.size + A₂.size + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      have h32 : 32 * (A₁.size + A₂.size + 1) ≤ B * (A₁.size + A₂.size + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      simp only [QBF.size, propSize_atom, propSize_propIff, propSize_and, propSize_imp]
      refine max_le (max_le (Nat.mul_le_mul_left B (by omega))
        (Nat.mul_le_mul_left B (by omega)))
        (max_le (max_le (max_le (max_le (max_le (max_le hBA_le (by omega)) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega))
  | @or A₁ A₂ a b c hA₁ hA₂ hc _ hdef ih1 ih2 =>
    intro Lcur hLsub
    simp only [qbfBoundVars_or, Finset.union_eq_empty] at hqf
    simp only [QBF.freeVars_or, Finset.union_subset_iff] at hfv
    obtain ⟨L₂, hg1, hm1⟩ := ih1 hqf.1 hfv.1 Lcur hLsub
    obtain ⟨L₃, hg2, hm2⟩ := ih2 hqf.2 hfv.2 L₂ (List.Subset.trans hLsub hg1.subset)
    let Γ := [propIff (.atom a) (qbfToProp A₁), propIff (.atom b) (qbfToProp A₂),
      indExtOrFormula [] c [(a, true), (b, true)]]
    have hsz1 := propSize_qbfToProp_le A₁
    have hsz2 := propSize_qbfToProp_le A₂
    have h1 : 1 ≤ A₁.size := qbfSize_pos_g A₁
    have h2 : 1 ≤ A₂.size := qbfSize_pos_g A₂
    set M := 3 * (A₁.size + A₂.size + 1)
    have hF0 := hO Γ (.atom a) (qbfToProp A₁) (.atom b) (qbfToProp A₂) (.atom c) M
      (by simp [M]; omega) (by dsimp only [M]; omega) (by simp [M]; omega)
      (by dsimp only [M]; omega) (by simp [M]; omega) (by dsimp only [M]; omega)
    change FregeBounded Γ (.imp (propIff (.atom a) (qbfToProp A₁))
      (.imp (propIff (.atom b) (qbfToProp A₂))
        (.imp (.imp Proposition.verum
            (propIff (.atom c) (.or (.atom a) (.or (.atom b) .falsum))))
          (propIff (.atom c) (.or (qbfToProp A₁) (qbfToProp A₂)))))) _ _ at hF0
    rw [← indExtOrFormula_pair_t c a b] at hF0
    have hF := ((hF0.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hdv : propVars (indExtOrFormula [] c [(a, true), (b, true)]) ⊆ pfx1.allVars :=
      fun w hw => by
        have := propVars_indExtOrFormula_subset [] c [(a, true), (b, true)] hw
        simp only [List.map_nil, List.toFinset_nil, List.map_cons, List.toFinset_cons,
          Finset.mem_insert, Finset.mem_union, Finset.notMem_empty, or_false, false_or] at this
        rcases this with rfl | rfl | rfl
        · exact Finset.mem_union_right _ hc
        · exact hA₁.var_in_allVars
        · exact hA₂.var_in_allVars
    obtain ⟨L₄, hg3, hm3⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := L₃)
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hg2.subset hm1
        · exact hm2
        · exact (hg1.trans hg2).subset (hLsub hdef))
      (fun δ hδ => by
        simp only [Γ, List.mem_cons, List.not_mem_nil, or_false] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact hiff_vars A₁ a hqf.1 hfv.1 hA₁.var_in_allVars
        · exact hiff_vars A₂ b hqf.2 hfv.2 hA₂.var_in_allVars
        · exact hdv)
      (hiff_vars (.or A₁ A₂) c (by simp [hqf.1, hqf.2])
        (by simp [QBF.freeVars_or, hfv.1, hfv.2]) (Finset.mem_union_right _ hc)) hF
    refine ⟨L₄, ((hg1.trans hg2).trans hg3).mono ?_ ?_, hm3⟩
    · simp only [QBF.size, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega
    · have hszd : propSize (indExtOrFormula [] c [(a, true), (b, true)]) ≤ 40 :=
        (propSize_indExtOrFormula_le [] c [(a, true), (b, true)]).trans (by simp)
      have hBO_le : M * BO ≤ B * (A₁.size + A₂.size + 1) := by
        calc M * BO = (3 * BO) * (A₁.size + A₂.size + 1) := by dsimp only [M]; ring
          _ ≤ B * (A₁.size + A₂.size + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      have h32 : 32 * (A₁.size + A₂.size + 1) ≤ B * (A₁.size + A₂.size + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      simp only [QBF.size, propSize_atom, propSize_propIff, propSize_or, propSize_imp]
      refine max_le (max_le (Nat.mul_le_mul_left B (by omega))
        (Nat.mul_le_mul_left B (by omega)))
        (max_le (max_le (max_le (max_le (max_le (max_le hBO_le (by omega)) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega))
  | all _ _ _ _ _ _ _ _ _ _ _ => simp at hqf
  | ex _ _ _ _ _ _ _ _ _ _ _ => simp at hqf

/-- Conjunction of universal-strategy equivalences `⋀_{(u, su) ∈ doneU} (u ↔ ¬su)`. -/
@[expose] def strategyConj : List (ℕ × ℕ) → Proposition ℕ
  | [] => Proposition.verum
  | (u, su) :: rest => .and (propIff (.atom u) (Proposition.neg (.atom su))) (strategyConj rest)

@[simp] theorem strategyConj_nil : strategyConj [] = Proposition.verum := rfl

@[simp] theorem strategyConj_cons (u su : ℕ) (rest : List (ℕ × ℕ)) :
    strategyConj ((u, su) :: rest) =
      .and (propIff (.atom u) (Proposition.neg (.atom su))) (strategyConj rest) := rfl

theorem propSize_strategyConj_le (ds : List (ℕ × ℕ)) :
    propSize (strategyConj ds) ≤ 15 * ds.length + 3 := by
  induction ds with
  | nil => simp [Proposition.verum]
  | cons p rest ih =>
    rcases p with ⟨u, su⟩
    simp only [strategyConj, propSize_and, propSize_propIff, propSize_atom, propSize_imp,
      propSize_bot, List.length_cons]
    omega

theorem propVars_strategyConj_subset (ds : List (ℕ × ℕ)) :
    propVars (strategyConj ds) ⊆ (ds.map Prod.fst).toFinset ∪ (ds.map Prod.snd).toFinset := by
  induction ds with
  | nil => simp [Proposition.verum]
  | cons p rest ih =>
    rcases p with ⟨u, su⟩
    intro w hw
    simp only [strategyConj, propVars_and, propIff_eq_and_imp, propVars_imp, propVars_atom,
      propVars_bot,
      Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
    rcases hw with ((rfl | rfl) | (rfl | rfl)) | hr
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · rcases Finset.mem_union.1 (ih hr) with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)

private theorem propSubstVar_strategyConj_cons {u su : ℕ} {rest : List (ℕ × ℕ)} {b : Bool}
    (hne : su ≠ u) (hrest : u ∉ propVars (strategyConj rest)) :
    propSubstVar u (boolToProp b) (.imp (strategyConj ((u, su) :: rest)) .falsum) =
      .imp (.and (propIff (boolToProp b) (Proposition.neg (.atom su))) (strategyConj rest))
        .falsum := by
  have h1 : propSubstVar u (boolToProp b) (strategyConj rest) = strategyConj rest :=
    propSubstVar_of_not_mem hrest
  simp only [strategyConj, propIff_eq_and_imp, propSubstVar_imp, propSubstVar_and, propSubstVar_bot,
    propSubstVar_atom, propSubstVar_falsum, ↓reduceIte, hne, h1]

/-- Ordered dependency invariant for `doneU`: each `(u, su)` has `u ∈ univVars`, `su ∈ existVars`,
`u` distinct from later universals in `rest`, and `u ∉ deps su` nor `deps q.2` for `q ∈ rest`. -/
@[expose] def StrategyOrdered (pfx : DQBFPrefix ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (u, su) :: rest =>
    u ∈ pfx.univVars ∧ su ∈ pfx.existVars ∧ u ∉ pfx.deps su ∧
    (∀ q ∈ rest, q.1 ≠ u ∧ u ∉ pfx.deps q.2) ∧
    StrategyOrdered pfx rest

/-- Eliminate all universal strategy equivalences from `strategyConj ds → ⊥` via right-to-left
`addForallRed true` + `addForallRed false` in `O(ds.length + 1)` steps and size. -/
theorem elim_strategyConj :
    ∃ k B : ℕ, ∀ {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
      (ds : List (ℕ × ℕ)),
      StrategyOrdered pfx1 ds →
      Proposition.imp (strategyConj ds) .falsum ∈ L₁ →
      ∃ L₂, IndExtGrows pfx0 φ pfx1 L₁ pfx1 L₂ (k * (ds.length + 1)) (B * (ds.length + 1)) ∧
        .falsum ∈ L₂ := by
  obtain ⟨nS, BS, hS⟩ := frege_taut2 _ sch_elim_univ_step
  obtain ⟨nV, BV, hV⟩ := frege_taut1 _ sch_verum_imp_bot
  let k := nS + nV + 8
  let B := 64 * (BS + BV + 16)
  refine ⟨k, B, fun {pfx0 pfx1 φ L₁} ds ho hmem => ?_⟩
  have hvars : ∀ (es : List (ℕ × ℕ)), StrategyOrdered pfx1 es →
      propVars (strategyConj es) ⊆ pfx1.allVars := by
    intro es hes
    induction es with
    | nil => simp [Proposition.verum]
    | cons p rest ih =>
      rcases p with ⟨u, su⟩
      obtain ⟨huU, hsuE, _, _, hr⟩ := hes
      intro w hw
      simp only [strategyConj, propVars_and, propIff_eq_and_imp, propVars_imp, propVars_atom,
        propVars_bot,
        Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hw
      rcases hw with ((rfl | rfl) | (rfl | rfl)) | hrest
      · exact Finset.mem_union_left _ huU
      · exact Finset.mem_union_right _ hsuE
      · exact Finset.mem_union_right _ hsuE
      · exact Finset.mem_union_left _ huU
      · exact ih hr hrest
  induction ds generalizing L₁ with
  | nil =>
    have hF0 := hV (W := ℕ) [.imp Proposition.verum .falsum] .falsum
    change FregeBounded _ (.imp (.imp Proposition.verum .falsum) .falsum) _ _ at hF0
    have hF := hF0.mp (FregeBounded.hyp List.mem_cons_self)
    obtain ⟨L₂, hg, hm⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ) (pfx1 := pfx1)
      (L₁ := L₁) (fun δ hδ => by rw [List.mem_singleton.1 hδ]; exact hmem)
      (fun δ hδ => by rw [List.mem_singleton.1 hδ]; simp [Proposition.verum])
      (by simp) hF
    refine ⟨L₂, hg.mono (by simp [k]; omega) ?_, hm⟩
    simp only [List.length_nil, Nat.zero_add, mul_one, propSize_falsum, propSize_bot, propSize_imp]
    dsimp only [B]; omega
  | cons p rest ih =>
    rcases p with ⟨u, su⟩
    obtain ⟨huU, hsuE, hu_nd_su, hrest_nd, ho_rest⟩ := ho
    have hsu_ne_u : su ≠ u := fun h => Finset.disjoint_left.1 pfx1.disjoint huU (h ▸ hsuE)
    have hrest_ex : ∀ q ∈ rest, q.2 ∈ pfx1.existVars := by
      clear hmem ih hrest_nd
      induction rest with
      | nil => intro _ h; simp at h
      | cons r rs ihr =>
        rcases r with ⟨ru, rsu⟩
        obtain ⟨_, hrsuE, _, _, hrs⟩ := ho_rest
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hrsuE
        · exact ihr hrs q hq
    have hu_not_rest : u ∉ propVars (strategyConj rest) := fun h => by
      rcases Finset.mem_union.1 (propVars_strategyConj_subset rest h) with h1 | h2
      · obtain ⟨q, hq, hqu⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
        exact (hrest_nd q hq).1 hqu
      · obtain ⟨q, hq, hqu⟩ := List.mem_map.1 (List.mem_toFinset.1 h2)
        exact Finset.disjoint_left.1 pfx1.disjoint huU (hqu ▸ hrest_ex q hq)
    have hcur_v : propVars (.imp (strategyConj ((u, su) :: rest)) .falsum) ⊆ pfx1.allVars := by
      intro w hw
      simp only [propVars_imp, propVars_falsum, Finset.union_empty] at hw
      exact hvars ((u, su) :: rest) ⟨huU, hsuE, hu_nd_su, hrest_nd, ho_rest⟩ hw
    have hnodep : ∀ x ∈ propVars (.imp (strategyConj ((u, su) :: rest)) .falsum),
        x ∈ pfx1.existVars → u ∉ pfx1.deps x := by
      intro x hx hxE
      simp only [propVars_imp, propVars_falsum, Finset.union_empty] at hx
      rcases Finset.mem_union.1 (propVars_strategyConj_subset ((u, su) :: rest) hx) with h1 | h2
      · simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
          List.mem_map] at h1
        rcases h1 with rfl | ⟨q, hq, rfl⟩
        · exact absurd hxE (Finset.disjoint_left.1 pfx1.disjoint huU)
        · have hqU : q.1 ∈ pfx1.univVars := by
            clear hmem ih hrest_nd hcur_v hx hxE hrest_ex hu_not_rest
            induction rest with
            | nil => simp at hq
            | cons r rs ihr =>
              rcases r with ⟨ru, rsu⟩
              obtain ⟨hruU, _, _, _, hrs⟩ := ho_rest
              rcases List.mem_cons.1 hq with rfl | hq
              · exact hruU
              · exact ihr hrs hq
          exact absurd hxE (Finset.disjoint_left.1 pfx1.disjoint hqU)
      · simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
          List.mem_map] at h2
        rcases h2 with rfl | ⟨q, hq, rfl⟩
        · exact hu_nd_su
        · exact (hrest_nd q hq).2
    set fT := Proposition.imp
      (.and (propIff Proposition.verum (Proposition.neg (.atom su))) (strategyConj rest)) .falsum
    set fF := Proposition.imp
      (.and (propIff .falsum (Proposition.neg (.atom su))) (strategyConj rest)) .falsum
    have hgT := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := φ) true hmem huU hcur_v hnodep
    rw [propSubstVar_strategyConj_cons hsu_ne_u hu_not_rest, boolToProp_true] at hgT
    have hgF := IndExtGrows.addForallRed (pfx0 := pfx0) (φ := φ) false
      (List.mem_cons_of_mem fT hmem) huU hcur_v hnodep
    rw [propSubstVar_strategyConj_cons hsu_ne_u hu_not_rest, boolToProp_false] at hgF
    have hStep0 := hS [fT, fF] (.atom su) (strategyConj rest)
    change FregeBounded [fT,
      fF] (.imp fT (.imp fF (.imp (strategyConj rest) .falsum))) _ _ at hStep0
    have hStep := (hStep0.mp (FregeBounded.hyp List.mem_cons_self)).mp
      (FregeBounded.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    have hrest_v : propVars (.imp (strategyConj rest) .falsum) ⊆ pfx1.allVars := by
      intro w hw; simp only [propVars_imp, propVars_falsum, Finset.union_empty] at hw
      exact hvars rest ho_rest hw
    have hfT_v : propVars fT ⊆ pfx1.allVars := fun w hw => by
      simp only [fT, propVars_imp, propVars_and, propIff_eq_and_imp, propVars_atom, propVars_bot,
        propVars_falsum, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
        false_or] at hw
      rcases hw with ((rfl | rfl) | h)
      · exact Finset.mem_union_right _ hsuE
      · exact Finset.mem_union_right _ hsuE
      · exact hvars rest ho_rest h
    have hfF_v : propVars fF ⊆ pfx1.allVars := fun w hw => by
      simp only [fF, propVars_imp, propVars_and, propIff_eq_and_imp, propVars_atom, propVars_bot,
        propVars_falsum, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
        false_or] at hw
      rcases hw with ((rfl | rfl) | h)
      · exact Finset.mem_union_right _ hsuE
      · exact Finset.mem_union_right _ hsuE
      · exact hvars rest ho_rest h
    obtain ⟨Lmid, hgM, hmid⟩ := IndExtGrows.of_fregeBounded (pfx0 := pfx0) (φ := φ)
      (pfx1 := pfx1) (L₁ := fF :: fT :: L₁)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.1 hδ]; exact List.mem_cons_self)
      (fun δ hδ => by
        rcases List.mem_cons.1 hδ with rfl | hδ
        · exact hfT_v
        · rw [List.mem_singleton.1 hδ]; exact hfF_v)
      hrest_v hStep
    obtain ⟨L₂, hgRest, hbot⟩ := ih ho_rest hmid
    refine ⟨L₂, (((hgT.trans hgF).trans hgM).trans hgRest).mono ?_ ?_, hbot⟩
    · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; dsimp only [k]; omega
    · have hszC := propSize_strategyConj_le ((u, su) :: rest)
      have hszR := propSize_strategyConj_le rest
      have hszR_le : max 1 (propSize (strategyConj rest)) * BS ≤ B * (rest.length + 1 + 1) := by
        calc _ ≤ (15 * (rest.length + 1 + 1)) * BS := Nat.mul_le_mul_right BS (by omega)
          _ = (15 * BS) * (rest.length + 1 + 1) := by ring
          _ ≤ B * (rest.length + 1 + 1) := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      have h64 : 64 * (rest.length + 1 + 1) ≤ B * (rest.length + 1 + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
      simp only [List.length_cons, fT, fF, propSize_imp, propSize_and, propSize_propIff,
        propSize_atom, propSize_bot, propSize_falsum] at hszC ⊢
      refine max_le (max_le (max_le (by omega) (by omega))
        (max_le (max_le (max_le (max_le hszR_le (by omega)) (by omega)) (by omega)) (by omega)))
        (Nat.mul_le_mul_left B (by omega))

/-! ### 3. Prefix Unfolding and Theorem 4 (False QBFs) -/

/-- Add a list `us` of universal variables (all outside `pfx1.allVars`) via `addWeakenUniv`,
skipping any already added duplicates. -/
theorem addWeakenUnivList {pfx0 pfx1 : DQBFPrefix ℕ} {φ L₁ : List (Proposition ℕ)}
    (us : List ℕ) (hφ : VarsInPrefix pfx0 φ) (hL₁ : VarsInPrefix pfx1 L₁)
    (hext0 : pfx0.Extends pfx1) (hfresh : ∀ u ∈ us, u ∉ pfx1.allVars) :
    ∃ pfx2,
      IndExtGrows pfx0 φ pfx1 L₁ pfx2 L₁ us.length 0 ∧
      (∀ u ∈ us, u ∈ pfx2.univVars) ∧
      pfx2.existVars = pfx1.existVars ∧
      (∀ x ∈ pfx1.existVars, pfx2.deps x = pfx1.deps x) ∧
      pfx2.univVars ⊆ pfx1.univVars ∪ us.toFinset := by
  induction us with
  | nil =>
    exact ⟨pfx1, IndExtGrows.refl, by simp, rfl, fun _ _ => rfl, by simp⟩
  | cons u rest ih =>
    obtain ⟨pfxM, hgM, hrestU, hEM, hDM, hUM⟩ := ih fun w hw => hfresh w (List.mem_cons_of_mem _ hw)
    by_cases hu : u ∈ pfxM.allVars
    · have huU : u ∈ pfxM.univVars := by
        rcases Finset.mem_union.1 hu with hU | hE
        · exact hU
        · rw [hEM] at hE; exact absurd (Finset.mem_union_right _ hE) (hfresh u List.mem_cons_self)
      refine ⟨pfxM, hgM.mono (by simp) le_rfl, fun w hw => ?_, hEM, hDM,
        hUM.trans (Finset.union_subset_union_right (by simp))⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact huU
      · exact hrestU w hw
    · have hg1 := IndExtGrows.addWeakenUniv (pfx0 := pfx0) (φ := φ) (pfx1 := pfxM) (L₁ := L₁)
        hφ (hgM.varsInPrefix hL₁) (hext0.trans hgM.1) hu
      refine ⟨pfxM.addUniv u _, (hgM.trans hg1).mono (by simp) (by simp), fun w hw => ?_,
        hEM, hDM, fun w hw => ?_⟩
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hrestU w hw)
      · simp only [DQBFPrefix.addUniv_univVars, Finset.mem_insert] at hw
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
        rcases hw with rfl | hw
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_union.1 (hUM hw) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)

/-- List of all variable occurrences (free and bound) in a `QBF`. -/
@[expose] def qbfVarsList : QBF ℕ → List ℕ
  | .var v => [v]
  | .top | .bot => []
  | .not A => qbfVarsList A
  | .and A B | .or A B => qbfVarsList A ++ qbfVarsList B
  | .ex x A | .all x A => x :: qbfVarsList A

theorem qbfVarsList_length_le (A : QBF ℕ) : (qbfVarsList A).length ≤ A.size := by
  induction A with
  | var _ | top | bot => simp [qbfVarsList, QBF.size]
  | not A ih => simp [qbfVarsList, QBF.size]; omega
  | and A B ihA ihB | or A B ihA ihB =>
    simp only [qbfVarsList, List.length_append, QBF.size]; omega
  | ex _ A ih | all _ A ih => simp [qbfVarsList, QBF.size]; omega

theorem mem_qbfVarsList_of_free {A : QBF ℕ} {v : ℕ} (hv : v ∈ A.freeVars) :
    v ∈ qbfVarsList A := by
  induction A with
  | var w => simp only [QBF.freeVars_var, Finset.mem_singleton] at hv; simp [qbfVarsList, hv]
  | top | bot => simp at hv
  | not A ih => exact ih (by simpa [QBF.freeVars_not] using hv)
  | and A B ihA ihB =>
    simp only [QBF.freeVars_and, Finset.mem_union] at hv
    simp only [qbfVarsList, List.mem_append]
    exact hv.elim (fun h => Or.inl (ihA h)) (fun h => Or.inr (ihB h))
  | or A B ihA ihB =>
    simp only [QBF.freeVars_or, Finset.mem_union] at hv
    simp only [qbfVarsList, List.mem_append]
    exact hv.elim (fun h => Or.inl (ihA h)) (fun h => Or.inr (ihB h))
  | ex x A ih =>
    simp only [QBF.freeVars_ex, Finset.mem_erase] at hv
    exact List.mem_cons_of_mem _ (ih hv.2)
  | all x A ih =>
    simp only [QBF.freeVars_all, Finset.mem_erase] at hv
    exact List.mem_cons_of_mem _ (ih hv.2)

theorem mem_qbfVarsList_of_bound {A : QBF ℕ} {v : ℕ} (hv : v ∈ qbfBoundVars A) :
    v ∈ qbfVarsList A := by
  induction A with
  | var _ | top | bot => simp at hv
  | not A ih => exact ih (by simpa using hv)
  | and A B ihA ihB | or A B ihA ihB =>
    simp only [qbfBoundVars_and, qbfBoundVars_or, Finset.mem_union] at hv
    simp only [qbfVarsList, List.mem_append]
    exact hv.elim (fun h => Or.inl (ihA h)) (fun h => Or.inr (ihB h))
  | ex x A ih | all x A ih =>
    simp only [qbfBoundVars_ex, qbfBoundVars_all, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hv)

/-- Flat list of all variables (free or bound) occurring in a **G** sequent. -/
@[expose] def gSequentVarsList (s : GSequent ℕ) : List ℕ :=
  s.1.flatMap qbfVarsList ++ s.2.flatMap qbfVarsList

theorem gSequentVarsList_length_le (s : GSequent ℕ) :
    (gSequentVarsList s).length ≤ gSequentSize s := by
  have hflat : ∀ xs : List (QBF ℕ), (xs.flatMap qbfVarsList).length ≤ (xs.map QBF.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      have := qbfVarsList_length_le A; omega
  simp only [gSequentVarsList, List.length_append, gSequentSize_eq_sum]
  have := hflat s.1; have := hflat s.2; omega

/-- Flat list of all variables occurring anywhere in a **G** derivation. -/
@[expose] def gProofVarsList (π : List (GSequent ℕ)) : List ℕ :=
  π.flatMap gSequentVarsList

theorem gProofVarsList_length_le (π : List (GSequent ℕ)) :
    (gProofVarsList π).length ≤ gProofSize π := by
  induction π with
  | nil => simp [gProofVarsList, gProofSize_eq_sum]
  | cons s rest ih =>
    simp only [gProofVarsList, List.flatMap_cons, List.length_append, gProofSize_eq_sum,
      List.map_cons,
      List.sum_cons] at ih ⊢
    have := gSequentVarsList_length_le s; omega

theorem qbfRename_eq_of_agree {f g : ℕ → ℕ} {Q : QBF ℕ}
    (hf : ∀ v ∈ Q.freeVars, f v = g v) (hb : ∀ v ∈ qbfBoundVars Q, f v = g v) :
    qbfRename f Q = qbfRename g Q := by
  induction Q with
  | var v => simp [hf v (by simp)]
  | top | bot => rfl
  | not A ih =>
    simp only [qbfRename_not]
    congr 1; exact ih (by simpa using hf) (by simpa using hb)
  | and A B ihA ihB =>
    simp only [qbfRename_and]
    congr 1
    · exact ihA (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
    · exact ihB (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
  | or A B ihA ihB =>
    simp only [qbfRename_or]
    congr 1
    · exact ihA (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
    · exact ihB (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
  | ex x A ih =>
    simp only [qbfRename_ex]
    have hx : f x = g x := hb x (by simp)
    rw [hx]; congr 1
    refine ih (fun v hv => ?_) (fun v hv => hb v (by simp [hv]))
    by_cases hvx : v = x
    · exact hvx ▸ hx
    · exact hf v (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hvx, hv⟩)
  | all x A ih =>
    simp only [qbfRename_all]
    have hx : f x = g x := hb x (by simp)
    rw [hx]; congr 1
    refine ih (fun v hv => ?_) (fun v hv => hb v (by simp [hv]))
    by_cases hvx : v = x
    · exact hvx ▸ hx
    · exact hf v (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hvx, hv⟩)

theorem qbfRename_id_eq {f : ℕ → ℕ} {Q : QBF ℕ}
    (hf : ∀ v ∈ Q.freeVars, f v = v) (hb : ∀ v ∈ qbfBoundVars Q, f v = v) :
    qbfRename f Q = Q := by
  have hid : ∀ R : QBF ℕ, qbfRename id R = R := fun R => by
    induction R with
    | var _ | top | bot => rfl
    | not _ ih => simp [ih]
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [ih1, ih2]
    | ex _ _ ih | all _ _ ih => simp [ih]
  rw [qbfRename_eq_of_agree (g := id) hf hb, hid]

theorem qbfSubst_rename_step {x : ℕ} {f₁ f₂ : ℕ → ℕ} {Q : QBF ℕ}
    (hf : ∀ v ∈ Q.freeVars, v ≠ x → f₂ v = f₁ v ∧ f₂ v ≠ x)
    (hfx : f₂ x = x)
    (hb : ∀ v ∈ qbfBoundVars Q, f₂ v = f₁ v ∧ f₂ v ≠ x) :
    qbfSubst x (.var (f₁ x)) (qbfRename f₂ Q) = qbfRename f₁ Q := by
  induction Q with
  | var v =>
    simp only [qbfRename_var, qbfSubst_var]
    by_cases hvx : v = x
    · subst hvx; simp [hfx]
    · obtain ⟨h1, h2⟩ := hf v (by simp) hvx
      simp only [h2, ↓reduceIte]; rw [h1]
  | top | bot => rfl
  | not A ih =>
    simp only [qbfRename_not, qbfSubst_not]
    congr 1; exact ih (by simpa using hf) (by simpa using hb)
  | and A B ihA ihB =>
    simp only [qbfRename_and, qbfSubst_and]
    congr 1
    · exact ihA (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
    · exact ihB (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
  | or A B ihA ihB =>
    simp only [qbfRename_or, qbfSubst_or]
    congr 1
    · exact ihA (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
    · exact ihB (fun v hv => hf v (by simp [hv])) (fun v hv => hb v (by simp [hv]))
  | ex y A ih =>
    obtain ⟨hy1, hy2⟩ := hb y (by simp)
    simp only [qbfRename_ex, qbfSubst_ex, hy2, ↓reduceIte]
    rw [hy1]
    congr 1
    refine ih (fun v hv hvx => ?_) (fun v hv => hb v (by simp [hv]))
    by_cases hvy : v = y
    · exact hvy ▸ ⟨hy1, hy2⟩
    · exact hf v (by rw [QBF.freeVars_ex]; exact Finset.mem_erase.2 ⟨hvy, hv⟩) hvx
  | all y A ih =>
    obtain ⟨hy1, hy2⟩ := hb y (by simp)
    simp only [qbfRename_all, qbfSubst_all, hy2, ↓reduceIte]
    rw [hy1]
    congr 1
    refine ih (fun v hv hvx => ?_) (fun v hv => hb v (by simp [hv]))
    by_cases hvy : v = y
    · exact hvy ▸ ⟨hy1, hy2⟩
    · exact hf v (by rw [QBF.freeVars_all]; exact Finset.mem_erase.2 ⟨hvy, hv⟩) hvx


end Papers.arxiv_2505_20069
