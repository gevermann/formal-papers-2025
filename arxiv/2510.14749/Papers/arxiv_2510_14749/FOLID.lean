module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.Subst
public import Mathlib.ModelTheory.Semantics
import TauCeti.ModelTheory.Term.Substitution

/-!
# First-Order Logic with Inductive Definitions (`FOL_ID`)

This module formalizes Section 2.1 (`main.tex:255-321`) of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* Signatures with function, ordinary predicate, and inductive predicate symbols (`FOLIDSignature`),
  reusing Mathlib's `FirstOrder.Language.Term` for terms and `FirstOrder.Language.Term.realize` for
  term evaluation.
* Locally nameless `BoundedFormula` and `Formula` implementing the exact 9-constructor grammar of
  Definition 1 (`main.tex:266-282`), where syntactic equality IS `α`-equivalence.
* Capture-avoiding substitution, quantifier instantiation, variable abstraction, free variables,
  sequents (`Sequent`), and inductive definition sets (`Production`, `IndDefSet`, Definition 2,
  `main.tex:297-303`).
* Standard-model semantics (`StdModel`, finite-stage least fixed point `IndPredStage` /
  `IndPredInterp`, `BoundedFormula.Realize`, `Sequent.Valid`, `main.tex:316-321`) together with the
  least-fixed-point characterization and minimal-rank extraction used in Theorem 1 (Soundness).

## Main definitions

* `FOLIDSignature`: function, ordinary predicate, and inductive predicate signature.
* `BoundedFormula` / `Formula` / `Sequent`: syntax of `FOL_ID`.
* `Production` / `IndDefSet`: inductive predicate production rules.
* `StdModel` / `IndPredStage` / `IndPredInterp` / `Sequent.Valid`: standard-model semantics.

## Main results

* `BoundedFormula.subst_id`, `BoundedFormula.subst_comp`, `BoundedFormula.subst_congr`.
* `BoundedFormula.instantiate_subst`, `BoundedFormula.instantiate_abstractVar`.
* `indPredInterp_iff_step`, `indPredInterp_least`: least-fixed-point characterization.
* `BoundedFormula.realize_subst`, `BoundedFormula.realize_instantiate`.
-/

public section

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term Structure)

universe u v w z z' m

/-! ### Signatures and Atoms -/

/-- A first-order signature for `FOL_ID` with function symbols, ordinary predicates, and inductive
predicates (`main.tex:257-264`). -/
structure FOLIDSignature where
  /-- Function symbols indexed by arity (nullary symbols are constants). -/
  Func : ℕ → Type u
  /-- Ordinary predicate symbols. -/
  OrdPred : Type v
  /-- Arity of each ordinary predicate symbol. -/
  ordArity : OrdPred → ℕ
  /-- Inductive predicate symbols. -/
  IndPred : Type w
  /-- Arity of each inductive predicate symbol. -/
  indArity : IndPred → ℕ

namespace FOLIDSignature

/-- The Mathlib first-order language carrying the function symbols of `S`. -/
@[expose]
def funcLang (S : FOLIDSignature.{u, v, w}) : Language.{u, 0} where
  Functions := S.Func
  Relations _ := PEmpty

end FOLIDSignature

/-- An ordinary predicate atom `Q(t⃗)` over variables `α`. -/
@[ext]
structure OrdAtom (S : FOLIDSignature.{u, v, w}) (α : Type z) where
  /-- Ordinary predicate symbol `Q`. -/
  pred : S.OrdPred
  /-- Argument terms matching `S.ordArity pred`. -/
  args : Fin (S.ordArity pred) → S.funcLang.Term α

/-- An inductive predicate atom `P(t⃗)` over variables `α`. -/
@[ext]
structure IndAtom (S : FOLIDSignature.{u, v, w}) (α : Type z) where
  /-- Inductive predicate symbol `P`. -/
  pred : S.IndPred
  /-- Argument terms matching `S.indArity pred`. -/
  args : Fin (S.indArity pred) → S.funcLang.Term α

/-! ### Bound-Term Helpers (Locally Nameless) -/

section BoundTerms

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Free variables occurring in a `BoundTerm` (`Term (Var ⊕ Fin n)`). -/
def boundTermFV [DecidableEq Var] {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n)) : Finset Var :=
  t.varFinsetLeft

@[simp]
theorem boundTermFV_var_inl [DecidableEq Var] {n : ℕ} (x : Var) :
    boundTermFV (S := S) (n := n) (.var (.inl x)) = {x} := by
  simp [boundTermFV, Term.varFinsetLeft]

@[simp]
theorem boundTermFV_var_inr [DecidableEq Var] {n : ℕ} (i : Fin n) :
    boundTermFV (S := S) (Var := Var) (.var (.inr i)) = ∅ := by
  simp [boundTermFV, Term.varFinsetLeft]

@[simp]
theorem boundTermFV_func [DecidableEq Var] {n l : ℕ} (f : S.funcLang.Functions l)
    (ts : Fin l → S.funcLang.Term (Var ⊕ Fin n)) :
    boundTermFV (S := S) (Term.func f ts) = Finset.univ.biUnion fun i => boundTermFV (ts i) := by
  simp [boundTermFV, Term.varFinsetLeft]

theorem boundTermFV_relabel_inl [DecidableEq Var] {n : ℕ} (t : S.funcLang.Term Var) :
    boundTermFV (S := S) (n := n) (t.relabel Sum.inl) = t.varFinset := by
  induction t with
  | var x => simp [Term.relabel, Term.varFinset]
  | func f ts ih =>
    ext x
    simp only [Term.relabel, Term.varFinset, boundTermFV_func, Finset.mem_biUnion,
      Finset.mem_univ, true_and, ih]

/-- Apply a free-variable substitution `θ` to a `BoundTerm`, preserving all bound variables. -/
@[expose]
def substBoundTerm {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n)) (θ : Subst S.funcLang Var) :
    S.funcLang.Term (Var ⊕ Fin n) :=
  t.subst (Sum.elim (fun x => (θ x).relabel Sum.inl) (fun i => .var (.inr i)))

theorem substBoundTerm_id {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n)) :
    substBoundTerm t Subst.id = t := by
  unfold substBoundTerm
  have h : Sum.elim (fun x : Var => (Subst.id (L := S.funcLang) x).relabel Sum.inl)
      (fun i : Fin n => Term.var (L := S.funcLang) (.inr i)) = Term.var := by
    funext v
    cases v with
    | inl x => simp [Subst.id_apply, Term.relabel]
    | inr i => rfl
  rw [h, Term.subst_var]

theorem substBoundTerm_comp {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n))
    (θ₁ θ₂ : Subst S.funcLang Var) :
    substBoundTerm (substBoundTerm t θ₁) θ₂ = substBoundTerm t (θ₁.comp θ₂) := by
  unfold substBoundTerm
  rw [Term.subst_subst]
  congr 1
  funext v
  cases v with
  | inr i => rfl
  | inl x =>
    simp only [Sum.elim_inl, Subst.comp_apply]
    induction (θ₁ x) with
    | var y => rfl
    | func f ts ih =>
      simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
      funext i; exact ih i

theorem substBoundTerm_congr [DecidableEq Var] {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n))
    {θ₁ θ₂ : Subst S.funcLang Var} (h : ∀ x ∈ boundTermFV t, θ₁ x = θ₂ x) :
    substBoundTerm t θ₁ = substBoundTerm t θ₂ := by
  induction t with
  | var v =>
    cases v with
    | inl x =>
      unfold substBoundTerm; simp only [Term.subst, Sum.elim_inl]
      rw [h x (by simp)]
    | inr i => rfl
  | func f ts ih =>
    unfold substBoundTerm; simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i
    exact ih i (fun x hx => h x (by
      simp only [boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩))

theorem substBoundTerm_relabel_inl {n : ℕ} (t : S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    substBoundTerm (n := n) (t.relabel Sum.inl) θ = (t.subst θ).relabel Sum.inl := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    unfold substBoundTerm at ih ⊢
    simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

theorem mem_boundTermFV_subst_iff [DecidableEq Var] {n : ℕ} (t : S.funcLang.Term (Var ⊕ Fin n))
    (θ : Subst S.funcLang Var) (x : Var) :
    x ∈ boundTermFV (substBoundTerm t θ) ↔ ∃ y ∈ boundTermFV t, x ∈ (θ y).varFinset := by
  induction t with
  | var v =>
    cases v with
    | inl y =>
      unfold substBoundTerm
      simp [boundTermFV_relabel_inl]
    | inr i =>
      unfold substBoundTerm; simp
  | func f ts ih =>
    unfold substBoundTerm at ih ⊢
    simp only [Term.subst, boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hx⟩
      rcases (ih i).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, ⟨i, hy⟩, hxy⟩
    · rintro ⟨y, ⟨i, hy⟩, hxy⟩
      exact ⟨i, (ih i).mpr ⟨y, hy, hxy⟩⟩

theorem mem_varFinset_subst_iff [DecidableEq Var] (t : S.funcLang.Term Var)
    (θ : Subst S.funcLang Var) (x : Var) :
    x ∈ (t.subst θ).varFinset ↔ ∃ y ∈ t.varFinset, x ∈ (θ y).varFinset := by
  have h := mem_boundTermFV_subst_iff (n := 0) (t.relabel Sum.inl) θ x
  rwa [substBoundTerm_relabel_inl, boundTermFV_relabel_inl, boundTermFV_relabel_inl] at h

/-- Instantiate bound variable `0 : Fin (n + 1)` with a free-variable term `t : Term Var`,
shifting inner bound variables `i.succ` down to `i`. -/
@[expose]
def instBoundTerm {n : ℕ} (u : S.funcLang.Term (Var ⊕ Fin (n + 1))) (t : S.funcLang.Term Var) :
    S.funcLang.Term (Var ⊕ Fin n) :=
  u.subst
    (Sum.elim (fun x => .var (.inl x)) (Fin.cases (t.relabel Sum.inl) (fun i => .var (.inr i))))

theorem instBoundTerm_subst {n : ℕ} (u : S.funcLang.Term (Var ⊕ Fin (n + 1)))
    (t : S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    substBoundTerm (instBoundTerm u t) θ = instBoundTerm (substBoundTerm u θ) (t.subst θ) := by
  unfold substBoundTerm instBoundTerm
  rw [Term.subst_subst, Term.subst_subst]
  congr 1
  funext v
  cases v with
  | inl x =>
    simp only [Sum.elim_inl, Term.subst]
    induction (θ x) with
    | var y => rfl
    | func f ts ih =>
      simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
      funext i; exact ih i
  | inr i =>
    refine Fin.cases ?_ ?_ i
    · simp only [Sum.elim_inr, Fin.cases_zero]
      exact substBoundTerm_relabel_inl t θ
    · intro j
      simp

theorem boundTermFV_inst_subset [DecidableEq Var] {n : ℕ}
    (u : S.funcLang.Term (Var ⊕ Fin (n + 1))) (t : S.funcLang.Term Var) :
    boundTermFV (instBoundTerm u t) ⊆ boundTermFV u ∪ t.varFinset := by
  induction u with
  | var v =>
    cases v with
    | inl x =>
      unfold instBoundTerm; simp
    | inr i =>
      refine Fin.cases ?_ ?_ i
      · unfold instBoundTerm
        simp [boundTermFV_relabel_inl]
      · intro j; unfold instBoundTerm; simp
  | func f ts ih =>
    unfold instBoundTerm at ih ⊢
    intro x hx
    simp only [Term.subst, boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hxi⟩
    rcases Finset.mem_union.mp (ih i hxi) with h₁ | h₂
    · exact Finset.mem_union_left _ (by
        simp only [boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, h₁⟩)
    · exact Finset.mem_union_right _ h₂

/-- Abstract a free variable `x` into bound variable `0 : Fin (n + 1)`, shifting existing bound
variables `i` to `i.succ`. -/
def absBoundTerm [DecidableEq Var] {n : ℕ} (x : Var) (u : S.funcLang.Term (Var ⊕ Fin n)) :
    S.funcLang.Term (Var ⊕ Fin (n + 1)) :=
  u.relabel (Sum.elim (fun y => if y = x then .inr 0 else .inl y) (fun i => .inr i.succ))

theorem instBoundTerm_absBoundTerm [DecidableEq Var] {n : ℕ} (x : Var)
    (u : S.funcLang.Term (Var ⊕ Fin n)) (t : S.funcLang.Term Var) :
    instBoundTerm (absBoundTerm x u) t = substBoundTerm u (Subst.single x t) := by
  induction u with
  | var v =>
    cases v with
    | inl y =>
      unfold instBoundTerm absBoundTerm substBoundTerm
      by_cases hy : y = x
      · subst hy; simp [Term.relabel, Subst.update_self]
      · simp [Term.relabel, hy, Subst.update_of_ne]
    | inr i =>
      unfold instBoundTerm absBoundTerm substBoundTerm
      simp [Term.relabel]
  | func f ts ih =>
    unfold instBoundTerm absBoundTerm substBoundTerm at ih ⊢
    simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

theorem boundTermFV_absBoundTerm [DecidableEq Var] {n : ℕ} (x : Var)
    (u : S.funcLang.Term (Var ⊕ Fin n)) :
    boundTermFV (absBoundTerm x u) = (boundTermFV u).erase x := by
  induction u with
  | var v =>
    cases v with
    | inl y =>
      unfold absBoundTerm
      by_cases hy : y = x
      · subst hy; simp [Term.relabel]
      · ext z
        simp only [Term.relabel, Sum.elim_inl, hy, ↓reduceIte, boundTermFV_var_inl,
          Finset.mem_erase, ne_eq, Finset.mem_singleton]
        exact ⟨fun h => ⟨h ▸ hy, h⟩, And.right⟩
    | inr i => unfold absBoundTerm; simp [Term.relabel]
  | func f ts ih =>
    unfold absBoundTerm at ih ⊢
    ext z
    simp only [Term.relabel, boundTermFV_func, Finset.mem_erase, Finset.mem_biUnion,
      Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨i, hzx, hi⟩; exact ⟨hzx, i, hi⟩
    · rintro ⟨hzx, i, hi⟩; exact ⟨i, hzx, hi⟩

/-- Term-level instantiation agrees with substituting a fresh variable `y ∉ boundTermFV u`. -/
theorem substBoundTerm_single_inst_var [DecidableEq Var] {n : ℕ}
    (u : S.funcLang.Term (Var ⊕ Fin (n + 1)))
    {y : Var} (hy : y ∉ boundTermFV u) (t : S.funcLang.Term Var) :
    substBoundTerm (instBoundTerm u (.var y)) (Subst.single y t) = instBoundTerm u t := by
  rw [instBoundTerm_subst]
  have hid : substBoundTerm u (Subst.single y t) = u := by
    rw [substBoundTerm_congr u (θ₂ := Subst.id), substBoundTerm_id]
    intro x hx
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    rw [Subst.update_of_ne _ hne, Subst.id_apply]
  rw [hid]
  simp [Subst.update_self]

/-- Unfold a `BoundTerm (Var ⊕ Fin 0)` back to a `Term Var`. -/
def closeTerm (t : S.funcLang.Term (Var ⊕ Fin 0)) : S.funcLang.Term Var :=
  t.relabel (Sum.elim id Fin.elim0)

theorem closeTerm_relabel_inl (t : S.funcLang.Term Var) :
    closeTerm (S := S) (t.relabel Sum.inl) = t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    unfold closeTerm at ih ⊢
    simp only [Term.relabel, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

theorem relabel_inl_closeTerm (t : S.funcLang.Term (Var ⊕ Fin 0)) :
    (closeTerm t).relabel Sum.inl = t := by
  induction t with
  | var v => cases v with
    | inl x => rfl
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    unfold closeTerm at ih ⊢
    simp only [Term.relabel, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

theorem substBoundTerm_zero_eq (t : S.funcLang.Term (Var ⊕ Fin 0)) (θ : Subst S.funcLang Var) :
    closeTerm (substBoundTerm t θ) = (closeTerm t).subst θ := by
  have h := substBoundTerm_relabel_inl (n := 0) (closeTerm t) θ
  rw [relabel_inl_closeTerm] at h
  rw [h, closeTerm_relabel_inl]

theorem instBoundTerm_relabel_inl {n : ℕ} (t u : S.funcLang.Term Var) :
    instBoundTerm (S := S) (n := n) (t.relabel Sum.inl) u = t.relabel Sum.inl := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    unfold instBoundTerm at ih ⊢
    simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

theorem instBoundTerm_subst_indep [DecidableEq Var] {n : ℕ}
    (u : S.funcLang.Term (Var ⊕ Fin (n + 1))) {y : Var}
    (hy : y ∉ boundTermFV (instBoundTerm u (.var y)))
    (θ : Subst S.funcLang Var) (t₁ t₂ : S.funcLang.Term Var) :
    instBoundTerm (substBoundTerm u θ) t₁ = instBoundTerm (substBoundTerm u θ) t₂ := by
  induction u with
  | var v =>
    cases v with
    | inl x =>
      unfold substBoundTerm instBoundTerm
      simp only [Term.subst, Sum.elim_inl]
      induction (θ x) with
      | var _ => rfl
      | func f ts ih =>
        simp only [Term.relabel, Term.subst, Term.func.injEq, heq_eq_eq, true_and]
        funext i; exact ih i
    | inr i =>
      revert hy
      refine Fin.cases (fun hy => False.elim (hy (by simp [instBoundTerm, Term.relabel])))
        (fun _ _ => by simp [substBoundTerm, instBoundTerm]) i
  | func f ts ih =>
    unfold substBoundTerm instBoundTerm at ih ⊢
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i
    refine ih i fun hmem => hy ?_
    simp only [instBoundTerm, Term.subst, boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨i, hmem⟩

end BoundTerms

/-! ### `FOL_ID` Formulas and Sequents (Definition 1) -/

/-- Locally nameless `FOL_ID` formulas with `n` bound variables in scope (`main.tex:266-282`).
Syntactic equality `=` on `BoundedFormula` coincides exactly with `α`-equivalence `≡`. -/
inductive BoundedFormula (S : FOLIDSignature.{u, v, w}) (Var : Type z) : ℕ → Type (max u v w z)
  /-- Inductive predicate atom `P(t⃗)`. -/
  | indAtom {n : ℕ} (P : S.IndPred) (ts : Fin (S.indArity P) → S.funcLang.Term (Var ⊕ Fin n)) :
      BoundedFormula S Var n
  /-- Ordinary predicate atom `Q(u⃗)`. -/
  | ordAtom {n : ℕ} (Q : S.OrdPred) (us : Fin (S.ordArity Q) → S.funcLang.Term (Var ⊕ Fin n)) :
      BoundedFormula S Var n
  /-- Term equality `t = u`. -/
  | eq {n : ℕ} (t u : S.funcLang.Term (Var ⊕ Fin n)) : BoundedFormula S Var n
  /-- Negation `¬φ`. -/
  | not {n : ℕ} (φ : BoundedFormula S Var n) : BoundedFormula S Var n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : BoundedFormula S Var n) : BoundedFormula S Var n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : BoundedFormula S Var n) : BoundedFormula S Var n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : BoundedFormula S Var n) : BoundedFormula S Var n
  /-- Existential quantification `∃ x. φ`. -/
  | ex {n : ℕ} (φ : BoundedFormula S Var (n + 1)) : BoundedFormula S Var n
  /-- Universal quantification `∀ x. φ`. -/
  | all {n : ℕ} (φ : BoundedFormula S Var (n + 1)) : BoundedFormula S Var n

/-- Closed-in-bound-variables `FOL_ID` formulas (`n = 0`). -/
abbrev Formula (S : FOLIDSignature.{u, v, w}) (Var : Type z) := BoundedFormula S Var 0

namespace Formula

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Embed an inductive atom `P(t⃗)` as a `Formula`. -/
@[expose]
def ofIndAtom (a : IndAtom S Var) : Formula S Var :=
  .indAtom a.pred (fun i => (a.args i).relabel Sum.inl)

/-- Embed an ordinary atom `Q(u⃗)` as a `Formula`. -/
@[expose]
def ofOrdAtom (a : OrdAtom S Var) : Formula S Var :=
  .ordAtom a.pred (fun i => (a.args i).relabel Sum.inl)

/-- Equality formula `t = u` on free-variable terms. -/
@[expose]
def eqTerm (t u : S.funcLang.Term Var) : Formula S Var :=
  .eq (t.relabel Sum.inl) (u.relabel Sum.inl)

theorem ofIndAtom_injective : Function.Injective (ofIndAtom (S := S) (Var := Var)) := by
  intro a b h
  cases a with
  | mk p₁ a₁ =>
    cases b with
    | mk p₂ a₂ =>
      unfold ofIndAtom at h
      injection h with _ hP hts
      dsimp at hP hts
      subst hP
      congr 1
      have hts' : (fun i => (a₁ i).relabel Sum.inl) = (fun i => (a₂ i).relabel Sum.inl) :=
        eq_of_heq hts
      funext i
      have hi := congrFun hts' i
      have := congrArg closeTerm hi
      simpa [closeTerm_relabel_inl] using this

end Formula

namespace IndAtom

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Free variables of an inductive atom. -/
@[expose]
def fv [DecidableEq Var] (a : IndAtom S Var) : Finset Var :=
  Finset.univ.biUnion fun i => (a.args i).varFinset

/-- Apply a substitution to an inductive atom. -/
@[expose]
def subst (a : IndAtom S Var) (θ : Subst S.funcLang Var) : IndAtom S Var where
  pred := a.pred
  args i := (a.args i).subst θ

@[simp]
theorem subst_id (a : IndAtom S Var) : a.subst Subst.id = a := by
  cases a with
  | mk P args =>
    unfold subst
    congr 1
    funext i
    have hid : (Subst.id (L := S.funcLang) (Var := Var) : Var → S.funcLang.Term Var) = Term.var :=
      funext Subst.id_apply
    rw [hid]
    exact Term.subst_var (args i)

@[simp]
theorem subst_comp (a : IndAtom S Var) (θ₁ θ₂ : Subst S.funcLang Var) :
    (a.subst θ₁).subst θ₂ = a.subst (θ₁.comp θ₂) := by
  cases a; unfold subst; congr 1; funext i
  rw [Term.subst_subst]
  congr 1
  funext x
  exact (Subst.comp_apply θ₁ θ₂ x).symm

theorem mem_fv_iff [DecidableEq Var] (a : IndAtom S Var) (x : Var) :
    x ∈ a.fv ↔ ∃ i : Fin (S.indArity a.pred), x ∈ (a.args i).varFinset := by
  simp [fv]

@[simp]
theorem subst_pred (a : IndAtom S Var) (θ : Subst S.funcLang Var) :
    (a.subst θ).pred = a.pred := rfl

@[simp]
theorem subst_args (a : IndAtom S Var) (θ : Subst S.funcLang Var)
    (i : Fin (S.indArity a.pred)) : (a.subst θ).args i = (a.args i).subst θ := rfl

theorem subst_mk (P : S.IndPred) (args : Fin (S.indArity P) → S.funcLang.Term Var)
    (θ : Subst S.funcLang Var) :
    (⟨P, args⟩ : IndAtom S Var).subst θ = ⟨P, fun i => (args i).subst θ⟩ := rfl

theorem subst_congr [DecidableEq Var] (a : IndAtom S Var) {θ₁ θ₂ : Subst S.funcLang Var}
    (h : ∀ x ∈ a.fv, θ₁ x = θ₂ x) : a.subst θ₁ = a.subst θ₂ := by
  cases a; unfold subst; congr 1; funext i
  exact subst_congr_varFinset fun x hx => h x ((mem_fv_iff _ x).mpr ⟨i, hx⟩)

end IndAtom

namespace BoundedFormula

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Free variables `FV(φ)` of a `FOL_ID` formula. -/
@[expose]
def fv [DecidableEq Var] : ∀ {n : ℕ}, BoundedFormula S Var n → Finset Var
  | _, .indAtom _ ts => Finset.univ.biUnion fun i => boundTermFV (ts i)
  | _, .ordAtom _ us => Finset.univ.biUnion fun i => boundTermFV (us i)
  | _, .eq t u => boundTermFV t ∪ boundTermFV u
  | _, .not φ => φ.fv
  | _, .or φ ψ => φ.fv ∪ ψ.fv
  | _, .and φ ψ => φ.fv ∪ ψ.fv
  | _, .imp φ ψ => φ.fv ∪ ψ.fv
  | _, .ex φ => φ.fv
  | _, .all φ => φ.fv

/-- Capture-avoiding substitution `φ[θ]` on `FOL_ID` formulas. -/
@[expose]
def subst : ∀ {n : ℕ}, BoundedFormula S Var n → Subst S.funcLang Var → BoundedFormula S Var n
  | _, .indAtom P ts, θ => .indAtom P (fun i => substBoundTerm (ts i) θ)
  | _, .ordAtom Q us, θ => .ordAtom Q (fun i => substBoundTerm (us i) θ)
  | _, .eq t u, θ => .eq (substBoundTerm t θ) (substBoundTerm u θ)
  | _, .not φ, θ => .not (φ.subst θ)
  | _, .or φ ψ, θ => .or (φ.subst θ) (ψ.subst θ)
  | _, .and φ ψ, θ => .and (φ.subst θ) (ψ.subst θ)
  | _, .imp φ ψ, θ => .imp (φ.subst θ) (ψ.subst θ)
  | _, .ex φ, θ => .ex (φ.subst θ)
  | _, .all φ, θ => .all (φ.subst θ)

/-- Instantiate bound variable `0` in `φ` with free-variable term `t`. -/
@[expose]
def instantiate : ∀ {n : ℕ}, BoundedFormula S Var (n + 1) → S.funcLang.Term Var →
    BoundedFormula S Var n
  | _, .indAtom P ts, t => .indAtom P (fun i => instBoundTerm (ts i) t)
  | _, .ordAtom Q us, t => .ordAtom Q (fun i => instBoundTerm (us i) t)
  | _, .eq u₁ u₂, t => .eq (instBoundTerm u₁ t) (instBoundTerm u₂ t)
  | _, .not φ, t => .not (φ.instantiate t)
  | _, .or φ ψ, t => .or (φ.instantiate t) (ψ.instantiate t)
  | _, .and φ ψ, t => .and (φ.instantiate t) (ψ.instantiate t)
  | _, .imp φ ψ, t => .imp (φ.instantiate t) (ψ.instantiate t)
  | _, .ex φ, t => .ex (φ.instantiate t)
  | _, .all φ, t => .all (φ.instantiate t)

/-- Abstract free variable `x` into bound variable `0`. -/
def abstractVar [DecidableEq Var] :
    ∀ {n : ℕ}, Var → BoundedFormula S Var n → BoundedFormula S Var (n + 1)
  | _, x, .indAtom P ts => .indAtom P (fun i => absBoundTerm x (ts i))
  | _, x, .ordAtom Q us => .ordAtom Q (fun i => absBoundTerm x (us i))
  | _, x, .eq t u => .eq (absBoundTerm x t) (absBoundTerm x u)
  | _, x, .not φ => .not (abstractVar x φ)
  | _, x, .or φ ψ => .or (abstractVar x φ) (abstractVar x ψ)
  | _, x, .and φ ψ => .and (abstractVar x φ) (abstractVar x ψ)
  | _, x, .imp φ ψ => .imp (abstractVar x φ) (abstractVar x ψ)
  | _, x, .ex φ => .ex (abstractVar x φ)
  | _, x, .all φ => .all (abstractVar x φ)

@[simp]
theorem subst_not {n : ℕ} (φ : BoundedFormula S Var n) (θ : Subst S.funcLang Var) :
    (BoundedFormula.not φ).subst θ = .not (φ.subst θ) := rfl

@[simp]
theorem subst_or {n : ℕ} (φ ψ : BoundedFormula S Var n) (θ : Subst S.funcLang Var) :
    (BoundedFormula.or φ ψ).subst θ = .or (φ.subst θ) (ψ.subst θ) := rfl

@[simp]
theorem subst_and {n : ℕ} (φ ψ : BoundedFormula S Var n) (θ : Subst S.funcLang Var) :
    (BoundedFormula.and φ ψ).subst θ = .and (φ.subst θ) (ψ.subst θ) := rfl

@[simp]
theorem subst_imp {n : ℕ} (φ ψ : BoundedFormula S Var n) (θ : Subst S.funcLang Var) :
    (BoundedFormula.imp φ ψ).subst θ = .imp (φ.subst θ) (ψ.subst θ) := rfl

@[simp]
theorem subst_ex {n : ℕ} (φ : BoundedFormula S Var (n + 1)) (θ : Subst S.funcLang Var) :
    (BoundedFormula.ex φ).subst θ = .ex (φ.subst θ) := rfl

@[simp]
theorem subst_all {n : ℕ} (φ : BoundedFormula S Var (n + 1)) (θ : Subst S.funcLang Var) :
    (BoundedFormula.all φ).subst θ = .all (φ.subst θ) := rfl

@[simp]
theorem fv_ex [DecidableEq Var] {n : ℕ} (φ : BoundedFormula S Var (n + 1)) :
    (BoundedFormula.ex φ).fv = φ.fv := rfl

@[simp]
theorem fv_eq [DecidableEq Var] {n : ℕ} (t u : S.funcLang.Term (Var ⊕ Fin n)) :
    (BoundedFormula.eq (S := S) t u).fv = boundTermFV t ∪ boundTermFV u := rfl

@[simp]
theorem instantiate_eq {n : ℕ} (u₁ u₂ : S.funcLang.Term (Var ⊕ Fin (n + 1)))
    (t : S.funcLang.Term Var) :
    (BoundedFormula.eq (S := S) u₁ u₂).instantiate t =
      .eq (instBoundTerm u₁ t) (instBoundTerm u₂ t) := by
  simp [instantiate]

@[simp]
theorem subst_id {n : ℕ} (φ : BoundedFormula S Var n) : φ.subst Subst.id = φ := by
  induction φ <;> simp [subst, substBoundTerm_id, *]

@[simp]
theorem subst_comp {n : ℕ} (φ : BoundedFormula S Var n) (θ₁ θ₂ : Subst S.funcLang Var) :
    (φ.subst θ₁).subst θ₂ = φ.subst (θ₁.comp θ₂) := by
  induction φ <;> simp [subst, substBoundTerm_comp, *]

theorem subst_congr [DecidableEq Var] {n : ℕ} (φ : BoundedFormula S Var n)
    {θ₁ θ₂ : Subst S.funcLang Var}
    (h : ∀ x ∈ φ.fv, θ₁ x = θ₂ x) : φ.subst θ₁ = φ.subst θ₂ := by
  induction φ with
  | indAtom P ts =>
    simp only [subst, indAtom.injEq, heq_eq_eq, true_and]; funext i
    exact substBoundTerm_congr (ts i) fun x hx =>
      h x (by simp only [fv, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hx⟩)
  | ordAtom Q us =>
    simp only [subst, ordAtom.injEq, heq_eq_eq, true_and]; funext i
    exact substBoundTerm_congr (us i) fun x hx =>
      h x (by simp only [fv, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, hx⟩)
  | eq t u =>
    exact congrArg₂ BoundedFormula.eq
      (substBoundTerm_congr t fun x hx => h x (by simp [fv, hx]))
      (substBoundTerm_congr u fun x hx => h x (by simp [fv, hx]))
  | not _ ih => exact congrArg BoundedFormula.not (ih h)
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.or (ih₁ fun x hx => h x (by simp [fv, hx]))
      (ih₂ fun x hx => h x (by simp [fv, hx]))
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.and (ih₁ fun x hx => h x (by simp [fv, hx]))
      (ih₂ fun x hx => h x (by simp [fv, hx]))
  | imp _ _ ih₁ ih₂ =>
    exact congrArg₂ BoundedFormula.imp (ih₁ fun x hx => h x (by simp [fv, hx]))
      (ih₂ fun x hx => h x (by simp [fv, hx]))
  | ex _ ih => exact congrArg BoundedFormula.ex (ih h)
  | all _ ih => exact congrArg BoundedFormula.all (ih h)

private theorem exists_or_mem_iff {α : Type*} {P Q R : α → Prop} :
    ((∃ y, P y ∧ R y) ∨ (∃ y, Q y ∧ R y)) ↔ ∃ y, (P y ∨ Q y) ∧ R y :=
  ⟨by rintro (⟨y, h, r⟩ | ⟨y, h, r⟩); exacts [⟨y, Or.inl h, r⟩, ⟨y, Or.inr h, r⟩],
    by rintro ⟨y, h | h, r⟩; exacts [Or.inl ⟨y, h, r⟩, Or.inr ⟨y, h, r⟩]⟩

theorem mem_fv_subst_iff [DecidableEq Var] {n : ℕ} (φ : BoundedFormula S Var n)
    (θ : Subst S.funcLang Var) (x : Var) :
    x ∈ (φ.subst θ).fv ↔ ∃ y ∈ φ.fv, x ∈ (θ y).varFinset := by
  induction φ with
  | indAtom _ _ | ordAtom _ _ =>
    simp only [subst, fv, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_boundTermFV_subst_iff]
    exact ⟨fun ⟨i, y, hy, hxy⟩ => ⟨y, ⟨i, hy⟩, hxy⟩, fun ⟨y, ⟨i, hy⟩, hxy⟩ => ⟨i, y, hy, hxy⟩⟩
  | eq _ _ =>
    simp only [subst, fv, Finset.mem_union, mem_boundTermFV_subst_iff]; exact exists_or_mem_iff
  | not _ ih | ex _ ih | all _ ih => exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [subst, fv, Finset.mem_union, ih₁, ih₂]; exact exists_or_mem_iff

theorem instantiate_subst : ∀ {n : ℕ} (φ : BoundedFormula S Var (n + 1)) (t : S.funcLang.Term Var)
    (θ : Subst S.funcLang Var),
    (φ.instantiate t).subst θ = (φ.subst θ).instantiate (t.subst θ)
  | _, .indAtom .., _, _ | _, .ordAtom .., _, _ | _, .eq .., _, _ => by
      simp [instantiate, subst, instBoundTerm_subst]
  | _, .not φ, t, θ | _, .ex φ, t, θ | _, .all φ, t, θ => by
      simp [instantiate, subst, instantiate_subst φ t θ]
  | _, .or φ ψ, t, θ | _, .and φ ψ, t, θ | _, .imp φ ψ, t, θ => by
      simp [instantiate, subst, instantiate_subst φ t θ, instantiate_subst ψ t θ]

private theorem union_subset_union_of_subset [DecidableEq Var] {A B C D E : Finset Var}
    (h₁ : A ⊆ C ∪ E) (h₂ : B ⊆ D ∪ E) : A ∪ B ⊆ (C ∪ D) ∪ E :=
  Finset.union_subset (h₁.trans (Finset.union_subset_union_left Finset.subset_union_left))
    (h₂.trans (Finset.union_subset_union_left Finset.subset_union_right))

theorem fv_instantiate_subset [DecidableEq Var] :
    ∀ {n : ℕ} (φ : BoundedFormula S Var (n + 1)) (t : S.funcLang.Term Var),
    (φ.instantiate t).fv ⊆ φ.fv ∪ t.varFinset
  | _, .indAtom _ ts, t | _, .ordAtom _ ts, t => fun x hx => by
    simp only [instantiate, fv, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hxi⟩
    rcases Finset.mem_union.mp (boundTermFV_inst_subset (ts i) t hxi) with h₁ | h₂
    · exact Finset.mem_union_left _
        (by simp only [fv, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h₁⟩)
    · exact Finset.mem_union_right _ h₂
  | _, .eq u₁ u₂, t => by
    simpa only [instantiate, fv] using
      union_subset_union_of_subset (boundTermFV_inst_subset u₁ t) (boundTermFV_inst_subset u₂ t)
  | _, .not φ, t | _, .ex φ, t | _, .all φ, t => by
    simpa only [instantiate, fv] using fv_instantiate_subset φ t
  | _, .or φ ψ, t | _, .and φ ψ, t | _, .imp φ ψ, t => by
    simpa only [instantiate, fv] using
      union_subset_union_of_subset (fv_instantiate_subset φ t) (fv_instantiate_subset ψ t)

theorem instantiate_abstractVar [DecidableEq Var] {n : ℕ} (x : Var) (φ : BoundedFormula S Var n)
    (t : S.funcLang.Term Var) :
    (abstractVar x φ).instantiate t = φ.subst (Subst.single x t) := by
  induction φ <;> simp [abstractVar, instantiate, subst, instBoundTerm_absBoundTerm, *]

theorem fv_abstractVar [DecidableEq Var] {n : ℕ} (x : Var) (φ : BoundedFormula S Var n) :
    (abstractVar x φ).fv = φ.fv.erase x := by
  induction φ with
  | indAtom _ _ | ordAtom _ _ => ext z; simp [abstractVar, fv, boundTermFV_absBoundTerm]
  | eq _ _ => ext z; simp [abstractVar, fv, boundTermFV_absBoundTerm]; tauto
  | not _ ih | ex _ ih | all _ ih => exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      ext z; simp [abstractVar, fv, ih₁, ih₂]; tauto

theorem subst_single_instantiate_var [DecidableEq Var] {n : ℕ} (φ : BoundedFormula S Var (n + 1))
    {y : Var} (hy : y ∉ φ.fv) (t : S.funcLang.Term Var) :
    (φ.instantiate (.var y)).subst (Subst.single y t) = φ.instantiate t := by
  rw [instantiate_subst]
  have hid : φ.subst (Subst.single y t) = φ := by
    rw [subst_congr φ (θ₂ := Subst.id), subst_id]
    intro x hx
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    rw [Subst.update_of_ne _ hne, Subst.id_apply]
  rw [hid]; simp [Subst.update_self]

theorem instantiate_subst_indep [DecidableEq Var] :
    ∀ {n : ℕ} (φ : BoundedFormula S Var (n + 1)) {y : Var},
      y ∉ (φ.instantiate (.var y)).fv →
      ∀ (θ : Subst S.funcLang Var) (t₁ t₂ : S.funcLang.Term Var),
        (φ.subst θ).instantiate t₁ = (φ.subst θ).instantiate t₂
  | _, .indAtom _ ts, y, hy, θ, t₁, t₂ => by
    simp only [subst, instantiate, indAtom.injEq, heq_eq_eq, true_and]; funext i
    exact instBoundTerm_subst_indep (ts i)
      (fun hm => hy (by simp only [instantiate, fv, Finset.mem_biUnion, Finset.mem_univ, true_and]
                        exact ⟨i, hm⟩))
      θ t₁ t₂
  | _, .ordAtom _ us, y, hy, θ, t₁, t₂ => by
    simp only [subst, instantiate, ordAtom.injEq, heq_eq_eq, true_and]; funext i
    exact instBoundTerm_subst_indep (us i)
      (fun hm => hy (by simp only [instantiate, fv, Finset.mem_biUnion, Finset.mem_univ, true_and]
                        exact ⟨i, hm⟩))
      θ t₁ t₂
  | _, .eq u₁ u₂, _, hy, θ, t₁, t₂ => by
    simp only [instantiate, fv, Finset.mem_union, not_or] at hy
    simp only [subst, instantiate, eq.injEq]
    exact ⟨instBoundTerm_subst_indep u₁ hy.1 θ t₁ t₂, instBoundTerm_subst_indep u₂ hy.2 θ t₁ t₂⟩
  | _, .not φ, _, hy, θ, t₁, t₂ => by
    simp only [subst, instantiate, not.injEq]
    exact instantiate_subst_indep φ (by simpa only [instantiate, fv] using hy) θ t₁ t₂
  | _, .or φ ψ, _, hy, θ, t₁, t₂ => by
    simp only [instantiate, fv, Finset.mem_union, not_or] at hy
    simp only [subst, instantiate, or.injEq]
    exact ⟨instantiate_subst_indep φ hy.1 θ t₁ t₂, instantiate_subst_indep ψ hy.2 θ t₁ t₂⟩
  | _, .and φ ψ, _, hy, θ, t₁, t₂ => by
    simp only [instantiate, fv, Finset.mem_union, not_or] at hy
    simp only [subst, instantiate, and.injEq]
    exact ⟨instantiate_subst_indep φ hy.1 θ t₁ t₂, instantiate_subst_indep ψ hy.2 θ t₁ t₂⟩
  | _, .imp φ ψ, _, hy, θ, t₁, t₂ => by
    simp only [instantiate, fv, Finset.mem_union, not_or] at hy
    simp only [subst, instantiate, imp.injEq]
    exact ⟨instantiate_subst_indep φ hy.1 θ t₁ t₂, instantiate_subst_indep ψ hy.2 θ t₁ t₂⟩
  | _, .ex φ, _, hy, θ, t₁, t₂ => by
    simp only [subst, instantiate, ex.injEq]
    exact instantiate_subst_indep φ (by simpa only [instantiate, fv] using hy) θ t₁ t₂
  | _, .all φ, _, hy, θ, t₁, t₂ => by
    simp only [subst, instantiate, all.injEq]
    exact instantiate_subst_indep φ (by simpa only [instantiate, fv] using hy) θ t₁ t₂

theorem ofIndAtom_subst (a : IndAtom S Var) (θ : Subst S.funcLang Var) :
    (Formula.ofIndAtom a).subst θ = Formula.ofIndAtom (a.subst θ) := by
  unfold Formula.ofIndAtom IndAtom.subst subst
  congr 1; funext i; exact substBoundTerm_relabel_inl _ _

theorem ofIndAtom_fv [DecidableEq Var] (a : IndAtom S Var) :
    (Formula.ofIndAtom a).fv = a.fv := by
  unfold Formula.ofIndAtom IndAtom.fv fv
  ext x; simp [boundTermFV_relabel_inl]

theorem ofOrdAtom_subst (a : OrdAtom S Var) (θ : Subst S.funcLang Var) :
    (Formula.ofOrdAtom a).subst θ =
      Formula.ofOrdAtom ⟨a.pred, fun i => (a.args i).subst θ⟩ := by
  unfold Formula.ofOrdAtom subst
  congr 1; funext i; exact substBoundTerm_relabel_inl _ _

theorem ofOrdAtom_fv [DecidableEq Var] (a : OrdAtom S Var) :
    (Formula.ofOrdAtom a).fv = Finset.univ.biUnion fun i => (a.args i).varFinset := by
  unfold Formula.ofOrdAtom fv
  ext x; simp [boundTermFV_relabel_inl]

theorem eqTerm_subst (t u : S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    (Formula.eqTerm t u).subst θ = Formula.eqTerm (t.subst θ) (u.subst θ) := by
  unfold Formula.eqTerm subst
  rw [substBoundTerm_relabel_inl, substBoundTerm_relabel_inl]

theorem eqTerm_fv [DecidableEq Var] (t u : S.funcLang.Term Var) :
    (Formula.eqTerm t u).fv = t.varFinset ∪ u.varFinset := by
  unfold Formula.eqTerm fv
  rw [boundTermFV_relabel_inl, boundTermFV_relabel_inl]

theorem eqTerm_eq_eq (t u : S.funcLang.Term Var) :
    Formula.eqTerm t u = .eq (t.relabel Sum.inl) (u.relabel Sum.inl) := rfl

end BoundedFormula

/-! ### Sequents (Definition 3) -/

/-- A sequent `Γ ⊢ Δ` of `FOL_ID` consisting of finite sets of antecedent and succedent formulas
(`main.tex:317-321`). -/
@[ext]
structure Sequent (S : FOLIDSignature.{u, v, w}) (Var : Type z) where
  /-- Antecedent finite set of formulas `Γ`. -/
  ant : Finset (Formula S Var)
  /-- Succedent finite set of formulas `Δ`. -/
  suc : Finset (Formula S Var)

namespace Sequent

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Free variables `FV(Γ ⊢ Δ)`. -/
def fv [DecidableEq Var] (e : Sequent S Var) : Finset Var :=
  (e.ant.biUnion BoundedFormula.fv) ∪ (e.suc.biUnion BoundedFormula.fv)

theorem mem_fv_iff [DecidableEq Var] (e : Sequent S Var) (x : Var) :
    x ∈ e.fv ↔ (∃ φ ∈ e.ant, x ∈ φ.fv) ∨ (∃ ψ ∈ e.suc, x ∈ ψ.fv) := by
  simp [fv]

/-- Substitution `e[θ] = (Γ[θ] ⊢ Δ[θ])`. -/
noncomputable def subst (e : Sequent S Var) (θ : Subst S.funcLang Var) : Sequent S Var := by
  classical exact ⟨e.ant.image (fun φ => φ.subst θ), e.suc.image (fun ψ => ψ.subst θ)⟩

theorem subst_ant (e : Sequent S Var) (θ : Subst S.funcLang Var) :
    (e.subst θ).ant = by classical exact e.ant.image (fun φ => φ.subst θ) := by
  rfl

theorem subst_suc (e : Sequent S Var) (θ : Subst S.funcLang Var) :
    (e.subst θ).suc = by classical exact e.suc.image (fun ψ => ψ.subst θ) := by
  rfl

theorem subst_id (e : Sequent S Var) : e.subst Subst.id = e := by
  classical
  ext φ <;> simp [subst]

theorem subst_comp (e : Sequent S Var) (θ₁ θ₂ : Subst S.funcLang Var) :
    (e.subst θ₁).subst θ₂ = e.subst (θ₁.comp θ₂) := by
  classical
  ext φ <;> simp [subst, Finset.image_image, Function.comp_def]

theorem subst_congr [DecidableEq Var] (e : Sequent S Var) {θ₁ θ₂ : Subst S.funcLang Var}
    (h : ∀ x ∈ e.fv, θ₁ x = θ₂ x) : e.subst θ₁ = e.subst θ₂ := by
  classical
  ext φ
  · simp only [subst, Finset.mem_image]
    constructor <;> rintro ⟨χ, hχ, rfl⟩ <;> refine ⟨χ, hχ, ?_⟩
    · exact BoundedFormula.subst_congr χ fun x hx =>
        (h x ((mem_fv_iff _ _).mpr (Or.inl ⟨χ, hχ, hx⟩))).symm
    · exact BoundedFormula.subst_congr χ fun x hx =>
        h x ((mem_fv_iff _ _).mpr (Or.inl ⟨χ, hχ, hx⟩))
  · simp only [subst, Finset.mem_image]
    constructor <;> rintro ⟨χ, hχ, rfl⟩ <;> refine ⟨χ, hχ, ?_⟩
    · exact BoundedFormula.subst_congr χ fun x hx =>
        (h x ((mem_fv_iff _ _).mpr (Or.inr ⟨χ, hχ, hx⟩))).symm
    · exact BoundedFormula.subst_congr χ fun x hx =>
        h x ((mem_fv_iff _ _).mpr (Or.inr ⟨χ, hχ, hx⟩))

theorem mem_fv_subst_iff [DecidableEq Var] (e : Sequent S Var) (θ : Subst S.funcLang Var)
    (x : Var) :
    x ∈ (e.subst θ).fv ↔ ∃ y ∈ e.fv, x ∈ (θ y).varFinset := by
  classical
  simp only [mem_fv_iff, subst, Finset.mem_image]
  constructor
  · rintro (⟨_, ⟨φ, hφ, rfl⟩, hx⟩ | ⟨_, ⟨ψ, hψ, rfl⟩, hx⟩)
    · rcases (BoundedFormula.mem_fv_subst_iff φ θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inl ⟨φ, hφ, hy⟩, hxy⟩
    · rcases (BoundedFormula.mem_fv_subst_iff ψ θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inr ⟨ψ, hψ, hy⟩, hxy⟩
  · rintro ⟨y, ⟨φ, hφ, hy⟩ | ⟨ψ, hψ, hy⟩, hxy⟩
    · exact Or.inl ⟨φ.subst θ, ⟨φ, hφ, rfl⟩,
        (BoundedFormula.mem_fv_subst_iff φ θ x).mpr ⟨y, hy, hxy⟩⟩
    · exact Or.inr ⟨ψ.subst θ, ⟨ψ, hψ, rfl⟩,
        (BoundedFormula.mem_fv_subst_iff ψ θ x).mpr ⟨y, hy, hxy⟩⟩

/-- Antecedent inductive atoms occurring in a sequent. -/
def antIndAtoms (e : Sequent S Var) : Set (IndAtom S Var) :=
  {a | Formula.ofIndAtom a ∈ e.ant}

theorem mem_antIndAtoms_iff (e : Sequent S Var) (a : IndAtom S Var) :
    a ∈ e.antIndAtoms ↔ Formula.ofIndAtom a ∈ e.ant := by
  rfl

theorem subst_antIndAtoms_mem {e : Sequent S Var} {a : IndAtom S Var}
    (ha : a ∈ e.antIndAtoms) (θ : Subst S.funcLang Var) :
    a.subst θ ∈ (e.subst θ).antIndAtoms := by
  classical
  rw [mem_antIndAtoms_iff] at ha ⊢
  rw [← BoundedFormula.ofIndAtom_subst]
  exact Finset.mem_image_of_mem _ ha

end Sequent

/-! ### Inductive Definition Sets (Definition 2) -/

/-- A single production rule for an inductive predicate (`main.tex:297-303`):
`Q₁(u⃗₁(x⃗)), …, Qₙ(u⃗ₙ(x⃗)), P₁(t⃗₁(x⃗)), …, Pₘ(t⃗ₘ(x⃗)) ⟹ P(t⃗(x⃗))`. -/
structure Production (S : FOLIDSignature.{u, v, w}) where
  /-- Number of parameter variables `x⃗` in the production. -/
  numVars : ℕ
  /-- Head inductive predicate symbol `P`. -/
  headPred : S.IndPred
  /-- Head argument terms `t⃗(x⃗)`. -/
  headArgs : Fin (S.indArity headPred) → S.funcLang.Term (Fin numVars)
  /-- Ordinary predicate premises `Q₁(u⃗₁(x⃗)), …, Qₙ(u⃗ₙ(x⃗))`. -/
  ordPrems : List (OrdAtom S (Fin numVars))
  /-- Inductive predicate premises `P₁(t⃗₁(x⃗)), …, Pₘ(t⃗ₘ(x⃗))`. -/
  indPrems : List (IndAtom S (Fin numVars))

/-- An inductive definition set `Φ` is a finite set of productions (`main.tex:298`). -/
abbrev IndDefSet (S : FOLIDSignature.{u, v, w}) := Finset (Production S)

namespace Production

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Instantiate a production's head argument terms with terms `us : Fin ρ.numVars → Term Var`. -/
def instHeadArgs (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    Fin (S.indArity ρ.headPred) → S.funcLang.Term Var :=
  fun i => (ρ.headArgs i).subst us

/-- Instantiate a production's ordinary premises with terms `us`. -/
def instOrdPrems (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    List (Formula S Var) :=
  ρ.ordPrems.map fun q => Formula.ofOrdAtom ⟨q.pred, fun i => (q.args i).subst us⟩

/-- Instantiate a production's inductive premises with terms `us` (as `IndAtom`s). -/
def instIndPremsAtoms (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    List (IndAtom S Var) :=
  ρ.indPrems.map fun p => ⟨p.pred, fun i => (p.args i).subst us⟩

/-- Instantiate a production's inductive premises with terms `us` (as `Formula`s). -/
def instIndPrems (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    List (Formula S Var) :=
  (ρ.instIndPremsAtoms us).map Formula.ofIndAtom

/-- The equality formulas `uᵢ = tᵢ(y⃗)` generated by a left unfolding `UL` case distinction. -/
def ulEqFormulas (ρ : Production S) (u : Fin (S.indArity ρ.headPred) → S.funcLang.Term Var)
    (ys : Fin ρ.numVars → Var) : List (Formula S Var) :=
  (List.finRange (S.indArity ρ.headPred)).map fun i =>
    Formula.eqTerm (u i) (ρ.instHeadArgs (fun k => .var (ys k)) i)

theorem instHeadArgs_subst (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (θ : Subst S.funcLang Var) (i : Fin (S.indArity ρ.headPred)) :
    (ρ.instHeadArgs us i).subst θ = ρ.instHeadArgs (fun k => (us k).subst θ) i := by
  unfold instHeadArgs; rw [Term.subst_subst]

theorem instOrdPrems_subst (ρ : Production S)
    (us : Fin ρ.numVars → S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    (ρ.instOrdPrems us).map (fun φ => φ.subst θ) =
      ρ.instOrdPrems (fun k => (us k).subst θ) := by
  unfold instOrdPrems
  rw [List.map_map]
  congr 1
  funext q
  simp only [Function.comp_apply, Formula.ofOrdAtom, BoundedFormula.subst,
    BoundedFormula.ordAtom.injEq, heq_eq_eq, true_and]
  funext i
  rw [substBoundTerm_relabel_inl, Term.subst_subst]

theorem instIndPremsAtoms_subst (ρ : Production S)
    (us : Fin ρ.numVars → S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    (ρ.instIndPremsAtoms us).map (fun a => a.subst θ) =
      ρ.instIndPremsAtoms (fun k => (us k).subst θ) := by
  unfold instIndPremsAtoms
  rw [List.map_map]
  congr 1
  funext p
  simp only [Function.comp_apply, IndAtom.subst, IndAtom.mk.injEq, heq_eq_eq, true_and]
  funext i
  rw [Term.subst_subst]

theorem instIndPrems_subst (ρ : Production S)
    (us : Fin ρ.numVars → S.funcLang.Term Var) (θ : Subst S.funcLang Var) :
    (ρ.instIndPrems us).map (fun φ => φ.subst θ) =
      ρ.instIndPrems (fun k => (us k).subst θ) := by
  unfold instIndPrems
  rw [List.map_map, ← instIndPremsAtoms_subst, List.map_map]
  congr 1
  funext a
  exact BoundedFormula.ofIndAtom_subst a θ

@[simp]
theorem instHeadArgs_apply (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : Fin (S.indArity ρ.headPred)) : ρ.instHeadArgs us i = (ρ.headArgs i).subst us := by
  rfl

@[simp]
theorem instOrdPrems_length (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    (ρ.instOrdPrems us).length = ρ.ordPrems.length := by
  simp [instOrdPrems]

@[simp]
theorem instIndPremsAtoms_length (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    (ρ.instIndPremsAtoms us).length = ρ.indPrems.length := by
  simp [instIndPremsAtoms]

@[simp]
theorem instIndPrems_length (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var) :
    (ρ.instIndPrems us).length = ρ.indPrems.length := by
  simp [instIndPrems, instIndPremsAtoms]

theorem instOrdPrems_getElem (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : ℕ) (hi : i < ρ.ordPrems.length) :
    (ρ.instOrdPrems us)[i]'(by simpa using hi) =
      Formula.ofOrdAtom ⟨(ρ.ordPrems[i]).pred, fun j => ((ρ.ordPrems[i]).args j).subst us⟩ := by
  simp [instOrdPrems]

theorem instIndPrems_getElem (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (i : ℕ) (hi : i < ρ.indPrems.length) :
    (ρ.instIndPrems us)[i]'(by simpa using hi) =
      Formula.ofIndAtom ⟨(ρ.indPrems[i]).pred, fun j => ((ρ.indPrems[i]).args j).subst us⟩ := by
  simp [instIndPrems, instIndPremsAtoms]

theorem mem_instOrdPrems_iff (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (φ : Formula S Var) :
    φ ∈ ρ.instOrdPrems us ↔
      ∃ q ∈ ρ.ordPrems, φ = Formula.ofOrdAtom ⟨q.pred, fun j => (q.args j).subst us⟩ := by
  simp [instOrdPrems, eq_comm]

theorem mem_instIndPremsAtoms_iff (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (a : IndAtom S Var) :
    a ∈ ρ.instIndPremsAtoms us ↔
      ∃ p ∈ ρ.indPrems, a = ⟨p.pred, fun j => (p.args j).subst us⟩ := by
  simp [instIndPremsAtoms, eq_comm]

theorem mem_instIndPrems_iff (ρ : Production S) (us : Fin ρ.numVars → S.funcLang.Term Var)
    (φ : Formula S Var) :
    φ ∈ ρ.instIndPrems us ↔ ∃ a ∈ ρ.instIndPremsAtoms us, φ = Formula.ofIndAtom a := by
  simp [instIndPrems, eq_comm]

theorem mem_ulEqFormulas_iff (ρ : Production S)
    (u : Fin (S.indArity ρ.headPred) → S.funcLang.Term Var)
    (ys : Fin ρ.numVars → Var) (φ : Formula S Var) :
    φ ∈ ρ.ulEqFormulas u ys ↔
      ∃ j : Fin (S.indArity ρ.headPred),
        φ = Formula.eqTerm (u j) (ρ.instHeadArgs (fun k => .var (ys k)) j) := by
  simp [ulEqFormulas, eq_comm]

end Production

/-! ### Standard Models and Semantics (`main.tex:316-321`) -/

/-- A first-order structure interpreting the function symbols and ordinary predicate symbols of `S`
(inductive predicates are interpreted canonically by their least fixed point in `Φ`). -/
structure StdModel (S : FOLIDSignature.{u, v, w}) where
  /-- Nonempty domain of discourse. -/
  Carrier : Type m
  /-- Nonemptiness of the domain. -/
  nonempty : Nonempty Carrier
  /-- Interpretation of function symbols. -/
  funcInterp : ∀ {n : ℕ}, S.Func n → (Fin n → Carrier) → Carrier
  /-- Interpretation of ordinary predicate symbols. -/
  ordInterp : ∀ (Q : S.OrdPred), (Fin (S.ordArity Q) → Carrier) → Prop

namespace StdModel

variable {S : FOLIDSignature.{u, v, w}}

/-- View a `StdModel` as a Mathlib `FirstOrder.Language.Structure` on `S.funcLang`. -/
@[instance_reducible]
def toStructure (M : StdModel.{u, v, w, m} S) : S.funcLang.Structure M.Carrier where
  funMap f := M.funcInterp f
  RelMap r := PEmpty.elim r

/-- Evaluate a `S.funcLang.Term α` under an assignment `v : α → M.Carrier`. -/
def evalTerm (M : StdModel.{u, v, w, m} S) {α : Type z} (v : α → M.Carrier)
    (t : S.funcLang.Term α) : M.Carrier :=
  @Term.realize S.funcLang M.Carrier M.toStructure α v t

@[simp]
theorem evalTerm_var (M : StdModel.{u, v, w, m} S) {α : Type z} (v : α → M.Carrier) (x : α) :
    M.evalTerm v (.var x) = v x := by
  simp [evalTerm, Term.realize]

@[simp]
theorem evalTerm_func (M : StdModel.{u, v, w, m} S) {α : Type z} (v : α → M.Carrier)
    {n : ℕ} (f : S.funcLang.Functions n) (ts : Fin n → S.funcLang.Term α) :
    M.evalTerm v (.func f ts) = M.funcInterp f (fun i => M.evalTerm v (ts i)) := by
  let : S.funcLang.Structure M.Carrier := M.toStructure
  unfold evalTerm
  simp only [Term.realize]
  rfl

theorem evalTerm_subst (M : StdModel.{u, v, w, m} S) {α : Type z} {β : Type z'}
    (v : β → M.Carrier) (σ : α → S.funcLang.Term β) (t : S.funcLang.Term α) :
    M.evalTerm v (t.subst σ) = M.evalTerm (fun x => M.evalTerm v (σ x)) t := by
  induction t with
  | var x => simp [Term.subst]
  | func f ts ih =>
    simp only [Term.subst, evalTerm_func]
    congr 1; funext i; exact ih i

theorem evalTerm_relabel (M : StdModel.{u, v, w, m} S) {α : Type z} {β : Type z'}
    (v : β → M.Carrier) (g : α → β) (t : S.funcLang.Term α) :
    M.evalTerm v (t.relabel g) = M.evalTerm (v ∘ g) t := by
  induction t with
  | var x => simp [Term.relabel]
  | func f ts ih =>
    simp only [Term.relabel, evalTerm_func]
    congr 1; funext i; exact ih i

theorem evalTerm_congr (M : StdModel.{u, v, w, m} S) {α : Type z} [DecidableEq α]
    {v₁ v₂ : α → M.Carrier} (t : S.funcLang.Term α) (h : ∀ x ∈ t.varFinset, v₁ x = v₂ x) :
    M.evalTerm v₁ t = M.evalTerm v₂ t := by
  induction t with
  | var x => exact h x (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [evalTerm_func]
    congr 1; funext i
    exact ih i (fun x hx => h x (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩))

/-- One-step monotone production operator `T_Φ` on families of inductive-predicate relations. -/
def prodStep (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (R : ∀ (P : S.IndPred), (Fin (S.indArity P) → M.Carrier) → Prop)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) : Prop :=
  ∃ ρ ∈ Φ, ∃ (hP : ρ.headPred = P) (vals : Fin ρ.numVars → M.Carrier),
    (∀ i : Fin (S.indArity P), M.evalTerm vals (ρ.headArgs (hP ▸ i)) = as i) ∧
    (∀ q ∈ ρ.ordPrems, M.ordInterp q.pred (fun i => M.evalTerm vals (q.args i))) ∧
    (∀ p ∈ ρ.indPrems, R p.pred (fun i => M.evalTerm vals (p.args i)))

theorem prodStep_mono (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    {R₁ R₂ : ∀ (P : S.IndPred), (Fin (S.indArity P) → M.Carrier) → Prop}
    (hsub : ∀ P as, R₁ P as → R₂ P as) {P : S.IndPred} {as : Fin (S.indArity P) → M.Carrier} :
    M.prodStep Φ R₁ P as → M.prodStep Φ R₂ P as := by
  rintro ⟨ρ, hρ, hP, vals, hhead, hord, hind⟩
  exact ⟨ρ, hρ, hP, vals, hhead, hord, fun p hp => hsub p.pred _ (hind p hp)⟩

/-- Finite-stage approximants `IndPredStage Φ M k` of the least fixed point of `Φ` in `M`.
Because every production has finitely many premises, the closure ordinal is `≤ ω`. -/
def IndPredStage (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S) :
    ℕ → ∀ (P : S.IndPred), (Fin (S.indArity P) → M.Carrier) → Prop
  | 0, _, _ => False
  | k + 1, P, as => M.prodStep Φ (IndPredStage Φ M k) P as

theorem indPredStage_mono (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) {P : S.IndPred} {as : Fin (S.indArity P) → M.Carrier} :
    M.IndPredStage Φ k₁ P as → M.IndPredStage Φ k₂ P as := by
  induction k₁ generalizing k₂ P with
  | zero => intro h; exact False.elim h
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      intro h
      exact M.prodStep_mono Φ (fun P' as' h' => ih (Nat.le_of_succ_le_succ hle) h') h

/-- Standard-model interpretation of inductive predicates: the least fixed point of `Φ` in `M`. -/
def IndPredInterp (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) : Prop :=
  ∃ k, M.IndPredStage Φ k P as

theorem indPredInterp_iff_exists_stage (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) :
    M.IndPredInterp Φ P as ↔ ∃ k, M.IndPredStage Φ k P as := by
  rfl

theorem indPredStage_zero (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) :
    ¬ M.IndPredStage Φ 0 P as := by
  intro h; exact h

theorem indPredStage_succ_iff (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (k : ℕ) (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) :
    M.IndPredStage Φ (k + 1) P as ↔ M.prodStep Φ (M.IndPredStage Φ k) P as := by
  rfl

theorem prodStep_iff (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (R : ∀ (P : S.IndPred), (Fin (S.indArity P) → M.Carrier) → Prop)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) :
    M.prodStep Φ R P as ↔
      ∃ ρ ∈ Φ, ∃ (hP : ρ.headPred = P) (vals : Fin ρ.numVars → M.Carrier),
        (∀ i : Fin (S.indArity P), M.evalTerm vals (ρ.headArgs (hP ▸ i)) = as i) ∧
        (∀ q ∈ ρ.ordPrems, M.ordInterp q.pred (fun i => M.evalTerm vals (q.args i))) ∧
        (∀ p ∈ ρ.indPrems, R p.pred (fun i => M.evalTerm vals (p.args i))) := by
  rfl

/-- Fixed-point equation: `IndPredInterp Φ M` is a fixed point of `prodStep Φ`. -/
theorem indPredInterp_iff_step (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (P : S.IndPred) (as : Fin (S.indArity P) → M.Carrier) :
    M.IndPredInterp Φ P as ↔ M.prodStep Φ (M.IndPredInterp Φ) P as := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact False.elim hk
    | succ k =>
      exact M.prodStep_mono Φ (fun P' as' h' => ⟨k, h'⟩) hk
  · rintro ⟨ρ, hρ, hP, vals, hhead, hord, hind⟩
    -- Since `ρ.indPrems` is a finite list, take the maximum stage across all inductive premises.
    have hmax : ∀ (l : List (IndAtom S (Fin ρ.numVars))),
        (∀ p ∈ l, M.IndPredInterp Φ p.pred (fun i => M.evalTerm vals (p.args i))) →
        ∃ K, ∀ p ∈ l, M.IndPredStage Φ K p.pred (fun i => M.evalTerm vals (p.args i)) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨0, fun _ h => by cases h⟩
      | cons p ps ih =>
        intro hall
        rcases hall p (List.mem_cons_self ..) with ⟨k₁, hk₁⟩
        rcases ih (fun q hq => hall q (List.mem_cons_of_mem p hq)) with ⟨K₂, hK₂⟩
        refine ⟨max k₁ K₂, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact M.indPredStage_mono Φ (le_max_left _ _) hk₁
        · exact M.indPredStage_mono Φ (le_max_right _ _) (hK₂ q hq')
    rcases hmax ρ.indPrems hind with ⟨K, hK⟩
    exact ⟨K + 1, ⟨ρ, hρ, hP, vals, hhead, hord, hK⟩⟩

/-- Minimality: `IndPredInterp Φ M` is contained in every pre-fixed point of `prodStep Φ`. -/
theorem indPredInterp_least (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    {R : ∀ (P : S.IndPred), (Fin (S.indArity P) → M.Carrier) → Prop}
    (hpre : ∀ P as, M.prodStep Φ R P as → R P as)
    {P : S.IndPred} {as : Fin (S.indArity P) → M.Carrier}
    (h : M.IndPredInterp Φ P as) : R P as := by
  rcases h with ⟨k, hk⟩
  induction k generalizing P with
  | zero => exact False.elim hk
  | succ k ih => exact hpre P as (M.prodStep_mono Φ (fun P' as' h' => ih h') hk)

/-- Minimal-rank extraction for Theorem 1 (Soundness): any true inductive atom has a smallest
positive stage `k + 1` witnessing it. -/
theorem exists_min_stage (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    {P : S.IndPred} {as : Fin (S.indArity P) → M.Carrier}
    (h : M.IndPredInterp Φ P as) :
    ∃ k, M.IndPredStage Φ (k + 1) P as ∧ ∀ k' ≤ k, ¬ M.IndPredStage Φ k' P as := by
  classical
  let n := Nat.find h
  have hn : M.IndPredStage Φ n P as := Nat.find_spec h
  cases hn0 : n with
  | zero => rw [hn0] at hn; exact False.elim hn
  | succ k =>
    refine ⟨k, hn0 ▸ hn, fun k' hk' => ?_⟩
    have hlt : k' < Nat.find h := by change k' < n; omega
    exact Nat.find_min h hlt

end StdModel

namespace BoundedFormula

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}

/-- Standard-model satisfaction `M, v, xs ⊨ φ` for `BoundedFormula S Var n`.
Bound variables are indexed by de Bruijn levels: outer binders sit at lower indices, and each
quantifier pushes its bound element via `Fin.snoc xs a` (at `Fin.last n`). -/
def Realize (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S) (v : Var → M.Carrier) :
    ∀ {n : ℕ}, (Fin n → M.Carrier) → BoundedFormula S Var n → Prop
  | _, xs, .indAtom P ts =>
      M.IndPredInterp Φ P (fun i => M.evalTerm (Sum.elim v xs) (ts i))
  | _, xs, .ordAtom Q us =>
      M.ordInterp Q (fun i => M.evalTerm (Sum.elim v xs) (us i))
  | _, xs, .eq t u =>
      M.evalTerm (Sum.elim v xs) t = M.evalTerm (Sum.elim v xs) u
  | _, xs, .not φ => ¬ φ.Realize Φ M v xs
  | _, xs, .or φ ψ => φ.Realize Φ M v xs ∨ ψ.Realize Φ M v xs
  | _, xs, .and φ ψ => φ.Realize Φ M v xs ∧ ψ.Realize Φ M v xs
  | _, xs, .imp φ ψ => φ.Realize Φ M v xs → ψ.Realize Φ M v xs
  | _, xs, .ex φ => ∃ a : M.Carrier, φ.Realize Φ M v (Fin.snoc xs a)
  | _, xs, .all φ => ∀ a : M.Carrier, φ.Realize Φ M v (Fin.snoc xs a)

private theorem fin_snoc_cons_comm {α : Type*} {n : ℕ} (a b : α) (xs : Fin n → α) :
    Fin.snoc (α := fun _ => α) (Fin.cons a xs) b =
      Fin.cons a (Fin.snoc (α := fun _ => α) xs b) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · have h0 : (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) := rfl
    rw [h0, Fin.snoc_castSucc]; rfl
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.cons_succ, Fin.snoc_last]
      have hl : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hl, Fin.snoc_last]
    · intro k
      rw [Fin.cons_succ, Fin.snoc_castSucc]
      have hc : (k.castSucc).succ = (k.succ).castSucc := rfl
      rw [hc, Fin.snoc_castSucc, Fin.cons_succ]

theorem realize_subst (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (v : Var → M.Carrier) {n : ℕ} (xs : Fin n → M.Carrier)
    (φ : BoundedFormula S Var n) (θ : Subst S.funcLang Var) :
    (φ.subst θ).Realize Φ M v xs ↔
      φ.Realize Φ M (fun x => M.evalTerm v (θ x)) xs := by
  have hterm : ∀ {k : ℕ} (ys : Fin k → M.Carrier) (t : S.funcLang.Term (Var ⊕ Fin k)),
      M.evalTerm (Sum.elim v ys) (substBoundTerm t θ) =
        M.evalTerm (Sum.elim (fun x => M.evalTerm v (θ x)) ys) t := by
    intro k ys t
    unfold substBoundTerm
    rw [M.evalTerm_subst]
    congr 1; funext w; cases w with
    | inl x => simp only [Sum.elim_inl, M.evalTerm_relabel]; rfl
    | inr i => simp
  induction φ <;> simp only [subst, Realize, *]

private theorem evalTerm_instBoundTerm (M : StdModel.{u, v, w, m} S) (v : Var → M.Carrier)
    {k : ℕ} (ys : Fin k → M.Carrier) (u : S.funcLang.Term (Var ⊕ Fin (k + 1)))
    (t : S.funcLang.Term Var) :
    M.evalTerm (Sum.elim v ys) (instBoundTerm u t) =
      M.evalTerm (Sum.elim v (Fin.cons (M.evalTerm v t) ys)) u := by
  unfold instBoundTerm
  rw [M.evalTerm_subst]
  congr 1; funext w; cases w with
  | inl x => simp
  | inr i =>
    refine Fin.cases ?_ ?_ i
    · simp only [Sum.elim_inr, Fin.cases_zero, Fin.cons_zero, M.evalTerm_relabel]; rfl
    · intro j; simp

theorem realize_instantiate (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    (v : Var → M.Carrier) :
    ∀ {n : ℕ} (xs : Fin n → M.Carrier) (φ : BoundedFormula S Var (n + 1))
      (t : S.funcLang.Term Var),
    (φ.instantiate t).Realize Φ M v xs ↔
      φ.Realize Φ M v (Fin.cons (M.evalTerm v t) xs)
  | _, xs, .indAtom .., _ | _, xs, .ordAtom .., _ | _, xs, .eq .., _ => by
      simp only [instantiate, Realize, evalTerm_instBoundTerm]
  | _, xs, .not φ, t => by simp only [instantiate, Realize, realize_instantiate Φ M v xs φ t]
  | _, xs, .or φ ψ, t | _, xs, .and φ ψ, t | _, xs, .imp φ ψ, t => by
      simp only [instantiate, Realize, realize_instantiate Φ M v xs φ t,
        realize_instantiate Φ M v xs ψ t]
  | _, xs, .ex φ, t => by
    simp only [instantiate, Realize]
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
    · rw [fin_snoc_cons_comm]
      exact (realize_instantiate Φ M v (Fin.snoc xs a) φ t).mp ha
    · rw [fin_snoc_cons_comm] at ha
      exact (realize_instantiate Φ M v (Fin.snoc xs a) φ t).mpr ha
  | _, xs, .all φ, t => by
    simp only [instantiate, Realize]
    constructor <;> intro h a
    · rw [fin_snoc_cons_comm]
      exact (realize_instantiate Φ M v (Fin.snoc xs a) φ t).mp (h a)
    · exact (realize_instantiate Φ M v (Fin.snoc xs a) φ t).mpr
        (by rw [← fin_snoc_cons_comm]; exact h a)

private theorem mem_boundTermFV_of_mem_varFinset [DecidableEq Var] {k : ℕ}
    (t : S.funcLang.Term (Var ⊕ Fin k)) {x : Var} (hx : Sum.inl x ∈ t.varFinset) :
    x ∈ boundTermFV t := by
  induction t with
  | var v =>
    cases v with
    | inl y =>
      simp only [Term.varFinset, Finset.mem_singleton, Sum.inl.injEq] at hx
      subst hx; simp
    | inr i => simp [Term.varFinset] at hx
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨i, hi⟩
    simp only [boundTermFV_func, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, ih i hi⟩

theorem realize_congr [DecidableEq Var] (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S)
    {v₁ v₂ : Var → M.Carrier} {n : ℕ} (xs : Fin n → M.Carrier)
    (φ : BoundedFormula S Var n) (h : ∀ x ∈ φ.fv, v₁ x = v₂ x) :
    φ.Realize Φ M v₁ xs ↔ φ.Realize Φ M v₂ xs := by
  have hterm : ∀ {k : ℕ} (ys : Fin k → M.Carrier) (t : S.funcLang.Term (Var ⊕ Fin k)),
      (∀ x ∈ boundTermFV t, v₁ x = v₂ x) →
      M.evalTerm (Sum.elim v₁ ys) t = M.evalTerm (Sum.elim v₂ ys) t := by
    intro k ys t ht
    apply M.evalTerm_congr
    intro w hw; cases w with
    | inl x => exact ht x (mem_boundTermFV_of_mem_varFinset t hw)
    | inr i => rfl
  have hvec : ∀ {k r : ℕ} (ys : Fin k → M.Carrier)
      (ts : Fin r → S.funcLang.Term (Var ⊕ Fin k)),
      (∀ x ∈ Finset.univ.biUnion fun i => boundTermFV (ts i), v₁ x = v₂ x) →
      (fun i => M.evalTerm (Sum.elim v₁ ys) (ts i)) =
        (fun i => M.evalTerm (Sum.elim v₂ ys) (ts i)) := fun ys ts hts =>
    funext fun i => hterm ys (ts i) fun x hx =>
      hts x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  have hL : ∀ {s₁ s₂ : Finset Var}, (∀ x ∈ s₁ ∪ s₂, v₁ x = v₂ x) → ∀ x ∈ s₁, v₁ x = v₂ x :=
    fun h x hx => h x (Finset.mem_union_left _ hx)
  have hR : ∀ {s₁ s₂ : Finset Var}, (∀ x ∈ s₁ ∪ s₂, v₁ x = v₂ x) → ∀ x ∈ s₂, v₁ x = v₂ x :=
    fun h x hx => h x (Finset.mem_union_right _ hx)
  induction φ with
  | indAtom _ ts => simp only [Realize, hvec xs ts h]
  | ordAtom _ ts => simp only [Realize, hvec xs ts h]
  | eq t u => simp only [Realize, hterm xs t (hL h), hterm xs u (hR h)]
  | not _ ih => simp only [Realize, ih xs h]
  | ex _ ih => simp only [Realize, ih _ h]
  | all _ ih => simp only [Realize, ih _ h]
  | or _ _ ih₁ ih₂ => simp only [Realize, ih₁ xs (hL h), ih₂ xs (hR h)]
  | and _ _ ih₁ ih₂ => simp only [Realize, ih₁ xs (hL h), ih₂ xs (hR h)]
  | imp _ _ ih₁ ih₂ => simp only [Realize, ih₁ xs (hL h), ih₂ xs (hR h)]

end BoundedFormula

namespace Formula

variable {S : FOLIDSignature.{u, v, w}} {Var : Type z}
variable (Φ : IndDefSet S) (M : StdModel.{u, v, w, m} S) (v : Var → M.Carrier)

/-- Satisfaction of a `Formula` (`n = 0`) in a standard model `M` under valuation `v`. -/
def Realize (φ : Formula S Var) : Prop :=
  BoundedFormula.Realize Φ M v Fin.elim0 φ

theorem realize_ofIndAtom (a : IndAtom S Var) :
    Realize Φ M v (Formula.ofIndAtom a) ↔
      M.IndPredInterp Φ a.pred (fun i => M.evalTerm v (a.args i)) := by
  have h : (fun i => M.evalTerm (Sum.elim v Fin.elim0) ((a.args i).relabel Sum.inl)) =
      fun i => M.evalTerm v (a.args i) := funext fun i => by rw [M.evalTerm_relabel]; rfl
  unfold Realize Formula.ofIndAtom BoundedFormula.Realize; rw [h]

theorem realize_ofOrdAtom (a : OrdAtom S Var) :
    Realize Φ M v (Formula.ofOrdAtom a) ↔
      M.ordInterp a.pred (fun i => M.evalTerm v (a.args i)) := by
  have h : (fun i => M.evalTerm (Sum.elim v Fin.elim0) ((a.args i).relabel Sum.inl)) =
      fun i => M.evalTerm v (a.args i) := funext fun i => by rw [M.evalTerm_relabel]; rfl
  unfold Realize Formula.ofOrdAtom BoundedFormula.Realize; rw [h]

theorem realize_eqTerm (t u : S.funcLang.Term Var) :
    Realize Φ M v (Formula.eqTerm t u) ↔ M.evalTerm v t = M.evalTerm v u := by
  unfold Realize Formula.eqTerm BoundedFormula.Realize
  rw [M.evalTerm_relabel, M.evalTerm_relabel]; rfl

theorem realize_not (φ : Formula S Var) : Realize Φ M v (.not φ) ↔ ¬ Realize Φ M v φ := Iff.rfl

theorem realize_or (φ ψ : Formula S Var) :
    Realize Φ M v (.or φ ψ) ↔ Realize Φ M v φ ∨ Realize Φ M v ψ := Iff.rfl

theorem realize_and (φ ψ : Formula S Var) :
    Realize Φ M v (.and φ ψ) ↔ Realize Φ M v φ ∧ Realize Φ M v ψ := Iff.rfl

theorem realize_imp (φ ψ : Formula S Var) :
    Realize Φ M v (.imp φ ψ) ↔ (Realize Φ M v φ → Realize Φ M v ψ) := Iff.rfl

theorem realize_subst (φ : Formula S Var) (θ : Subst S.funcLang Var) :
    Realize Φ M v (φ.subst θ) ↔ Realize Φ M (fun x => M.evalTerm v (θ x)) φ :=
  BoundedFormula.realize_subst Φ M v Fin.elim0 φ θ

theorem realize_instantiate (φ : BoundedFormula S Var 1) (t : S.funcLang.Term Var) :
    Realize Φ M v (φ.instantiate t) ↔ φ.Realize Φ M v (Fin.cons (M.evalTerm v t) Fin.elim0) :=
  BoundedFormula.realize_instantiate Φ M v Fin.elim0 φ t

theorem realize_congr [DecidableEq Var] {v₁ v₂ : Var → M.Carrier}
    (φ : Formula S Var) (h : ∀ x ∈ φ.fv, v₁ x = v₂ x) :
    Realize Φ M v₁ φ ↔ Realize Φ M v₂ φ :=
  BoundedFormula.realize_congr Φ M Fin.elim0 φ h

private theorem snoc_elim0_eq_cons (a : M.Carrier) :
    Fin.snoc (α := fun _ => M.Carrier) (Fin.elim0 : Fin 0 → M.Carrier) a =
      Fin.cons a Fin.elim0 :=
  funext fun i => Fin.cases rfl (fun j => j.elim0) i

theorem realize_ex_iff (φ : BoundedFormula S Var 1) :
    Realize Φ M v (.ex φ) ↔ ∃ a : M.Carrier, φ.Realize Φ M v (Fin.cons a Fin.elim0) := by
  simp only [Realize, BoundedFormula.Realize, snoc_elim0_eq_cons]

theorem realize_all_iff (φ : BoundedFormula S Var 1) :
    Realize Φ M v (.all φ) ↔ ∀ a : M.Carrier, φ.Realize Φ M v (Fin.cons a Fin.elim0) := by
  simp only [Realize, BoundedFormula.Realize, snoc_elim0_eq_cons]

end Formula

/-- Validity of a sequent `Γ ⊢ Δ` in all standard models of universe `m` (`main.tex:320`). -/
def Sequent.Valid {S : FOLIDSignature.{u, v, w}} {Var : Type z}
    (Φ : IndDefSet S) (e : Sequent S Var) : Prop :=
  ∀ (M : StdModel.{u, v, w, m} S) (v : Var → M.Carrier),
    (∀ φ ∈ e.ant, φ.Realize Φ M v) → ∃ ψ ∈ e.suc, ψ.Realize Φ M v

theorem Sequent.valid_iff {S : FOLIDSignature.{u, v, w}} {Var : Type z}
    (Φ : IndDefSet S) (e : Sequent S Var) :
    Sequent.Valid.{u, v, w, z, m} Φ e ↔
      ∀ (M : StdModel.{u, v, w, m} S) (v : Var → M.Carrier),
        (∀ φ ∈ e.ant, φ.Realize Φ M v) → ∃ ψ ∈ e.suc, ψ.Realize Φ M v := by
  rfl

end Papers.arxiv_2510_14749
