module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.LanguageMap

/-!
# First-Order Gödel Logic Syntax

This module defines the equality-free first-order syntax for Gödel logics over Mathlib's
`FirstOrder.Language` and `FirstOrder.Language.Term`, with primitive connectives
`⊥`, `∧`, `∨`, `⊃` and quantifiers `∀`, `∃` (Definition 1, `main.tex:531-542`, `arXiv:2512.05772`).

## Main definitions

* `GFormula`: first-order Gödel formulas with free variables in `α` and `n` de Bruijn bound
  variables, using Mathlib's `FirstOrder.Language.Term`.
* `GSentence`: closed first-order Gödel sentences (`GFormula L Empty 0`).
* `GFormula.IsQF`, `GFormula.IsAllFree`, `GFormula.IsPrenex`: syntactic fragments.
* `GFormula.IsBSValid`, `GFormula.IsBSSat`: the Bernays–Schönfinkel classes with respect to
  validity (`∀* ∃*`, Definition 10) and 1-satisfiability (`∃* ∀*`, Definition 7).
* `Polarity`, `QuantifierKind`, `IsStrongQuantifier`, `IsWeakQuantifier`: strong and weak
  quantifiers (Definition 8, `main.tex:825-827`).
* `stdLang`: canonical countable first-order language with countably many function and relation
  symbols of every arity.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v w u' v'

/-- First-order Gödel formulas over a language `L`, with free variables in `α` and `n` bound
variables indexed by `Fin n` (de Bruijn levels: inner binders append via `Fin.snoc`).
All connectives `⊥`, `∧`, `∨`, `⊃` and both quantifiers `∀`, `∃` are primitive because in
intermediate logics they are not classically interdefinable. -/
inductive GFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type (max u v w)
  /-- Falsum `⊥`. -/
  | bot {n : ℕ} : GFormula L α n
  /-- Atomic relational formula `R(t₁, …, t_k)`. -/
  | rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) : GFormula L α n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : GFormula L α n) : GFormula L α n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : GFormula L α n) : GFormula L α n
  /-- Implication `φ ⊃ ψ`. -/
  | imp {n : ℕ} (φ ψ : GFormula L α n) : GFormula L α n
  /-- Universal quantification `∀ x, φ`. -/
  | all {n : ℕ} (φ : GFormula L α (n + 1)) : GFormula L α n
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n : ℕ} (φ : GFormula L α (n + 1)) : GFormula L α n

/-- A closed first-order Gödel sentence over `L`. -/
abbrev GSentence (L : Language.{u, v}) : Type (max u v) := GFormula L Empty 0

namespace GFormula

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {α β : Type*}

/-- Negation `¬ φ := φ ⊃ ⊥`. -/
@[expose] def neg {n : ℕ} (φ : GFormula L α n) : GFormula L α n := φ.imp .bot

/-- Verum `⊤ := ⊥ ⊃ ⊥`. -/
@[expose] def top {n : ℕ} : GFormula L α n := GFormula.imp .bot .bot

/-- Biconditional `φ ↔ ψ := (φ ⊃ ψ) ∧ (ψ ⊃ φ)`. -/
@[expose] def iff {n : ℕ} (φ ψ : GFormula L α n) : GFormula L α n :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Finite disjunction of a list of formulas, defaulting to `⊥` on `[]`. -/
def bigOr {n : ℕ} : List (GFormula L α n) → GFormula L α n
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => φ.or (bigOr (ψ :: rest))

/-- Finite conjunction of a list of formulas, defaulting to `⊤` on `[]`. -/
def bigAnd {n : ℕ} : List (GFormula L α n) → GFormula L α n
  | [] => top
  | [φ] => φ
  | φ :: ψ :: rest => φ.and (bigAnd (ψ :: rest))

/-- Prefix `k` universal quantifiers around a formula with `n + k` bound variables. -/
def alls {n : ℕ} : ∀ k : ℕ, GFormula L α (n + k) → GFormula L α n
  | 0, φ => φ
  | k + 1, φ => alls k φ.all

/-- Prefix `k` existential quantifiers around a formula with `n + k` bound variables. -/
def exs {n : ℕ} : ∀ k : ℕ, GFormula L α (n + k) → GFormula L α n
  | 0, φ => φ
  | k + 1, φ => exs k φ.ex

@[simp] theorem bigOr_nil {n : ℕ} : bigOr ([] : List (GFormula L α n)) = .bot := by rfl
@[simp] theorem bigOr_singleton {n : ℕ} (φ : GFormula L α n) : bigOr [φ] = φ := by rfl
@[simp] theorem bigOr_cons_cons {n : ℕ} (φ ψ : GFormula L α n) (l : List (GFormula L α n)) :
    bigOr (φ :: ψ :: l) = φ.or (bigOr (ψ :: l)) := by rfl

@[simp] theorem bigAnd_nil {n : ℕ} : bigAnd ([] : List (GFormula L α n)) = top := by rfl
@[simp] theorem bigAnd_singleton {n : ℕ} (φ : GFormula L α n) : bigAnd [φ] = φ := by rfl
@[simp] theorem bigAnd_cons_cons {n : ℕ} (φ ψ : GFormula L α n) (l : List (GFormula L α n)) :
    bigAnd (φ :: ψ :: l) = φ.and (bigAnd (ψ :: l)) := by rfl

@[simp] theorem alls_zero {n : ℕ} (φ : GFormula L α n) : alls 0 φ = φ := by rfl
@[simp] theorem alls_succ {n k : ℕ} (φ : GFormula L α (n + (k + 1))) :
    alls (k + 1) φ = alls k φ.all := by rfl

@[simp] theorem exs_zero {n : ℕ} (φ : GFormula L α n) : exs 0 φ = φ := by rfl
@[simp] theorem exs_succ {n k : ℕ} (φ : GFormula L α (n + (k + 1))) :
    exs (k + 1) φ = exs k φ.ex := by rfl

/-! ### Term and formula transformations -/

/-- Translate a formula along a language homomorphism `f : L →ᴸ L'`. -/
def onLHom (f : L →ᴸ L') : ∀ {n : ℕ}, GFormula L α n → GFormula L' α n
  | _, .bot => .bot
  | _, .rel R ts => .rel (f.onRelation R) (fun i ↦ f.onTerm (ts i))
  | _, .and φ ψ => (onLHom f φ).and (onLHom f ψ)
  | _, .or φ ψ => (onLHom f φ).or (onLHom f ψ)
  | _, .imp φ ψ => (onLHom f φ).imp (onLHom f ψ)
  | _, .all φ => (onLHom f φ).all
  | _, .ex φ => (onLHom f φ).ex

@[simp] theorem onLHom_bot (f : L →ᴸ L') {n : ℕ} :
    onLHom f (.bot : GFormula L α n) = .bot := by rfl
@[simp] theorem onLHom_rel (f : L →ᴸ L') {n k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    onLHom f (.rel R ts) = .rel (f.onRelation R) (fun i ↦ f.onTerm (ts i)) := by rfl
@[simp] theorem onLHom_and (f : L →ᴸ L') {n : ℕ} (φ ψ : GFormula L α n) :
    onLHom f (φ.and ψ) = (onLHom f φ).and (onLHom f ψ) := by rfl
@[simp] theorem onLHom_or (f : L →ᴸ L') {n : ℕ} (φ ψ : GFormula L α n) :
    onLHom f (φ.or ψ) = (onLHom f φ).or (onLHom f ψ) := by rfl
@[simp] theorem onLHom_imp (f : L →ᴸ L') {n : ℕ} (φ ψ : GFormula L α n) :
    onLHom f (φ.imp ψ) = (onLHom f φ).imp (onLHom f ψ) := by rfl
@[simp] theorem onLHom_all (f : L →ᴸ L') {n : ℕ} (φ : GFormula L α (n + 1)) :
    onLHom f φ.all = (onLHom f φ).all := by rfl
@[simp] theorem onLHom_ex (f : L →ᴸ L') {n : ℕ} (φ : GFormula L α (n + 1)) :
    onLHom f φ.ex = (onLHom f φ).ex := by rfl
@[simp] theorem onLHom_neg (f : L →ᴸ L') {n : ℕ} (φ : GFormula L α n) :
    onLHom f φ.neg = (onLHom f φ).neg := by rfl
@[simp] theorem onLHom_top (f : L →ᴸ L') {n : ℕ} :
    onLHom f (top : GFormula L α n) = top := by rfl

theorem onLHom_comp {L'' : Language} (g : L' →ᴸ L'') (f : L →ᴸ L') :
    ∀ {n : ℕ} (φ : GFormula L α n), onLHom (g.comp f) φ = onLHom g (onLHom f φ)
  | _, .bot => rfl
  | _, .rel R ts => by
    simp only [onLHom_rel, LHom.comp_onRelation, LHom.comp_onTerm, Function.comp_apply]
  | _, .and φ ψ => by simp only [onLHom_and, onLHom_comp g f φ, onLHom_comp g f ψ]
  | _, .or φ ψ => by simp only [onLHom_or, onLHom_comp g f φ, onLHom_comp g f ψ]
  | _, .imp φ ψ => by simp only [onLHom_imp, onLHom_comp g f φ, onLHom_comp g f ψ]
  | _, .all φ => by simp only [onLHom_all, onLHom_comp g f φ]
  | _, .ex φ => by simp only [onLHom_ex, onLHom_comp g f φ]

theorem onLHom_id : ∀ {n : ℕ} (φ : GFormula L α n), onLHom (LHom.id L) φ = φ
  | _, .bot => rfl
  | _, .rel R ts => by simp only [onLHom_rel, LHom.id_onTerm]; rfl
  | _, .and φ ψ => by simp only [onLHom_and, onLHom_id φ, onLHom_id ψ]
  | _, .or φ ψ => by simp only [onLHom_or, onLHom_id φ, onLHom_id ψ]
  | _, .imp φ ψ => by simp only [onLHom_imp, onLHom_id φ, onLHom_id ψ]
  | _, .all φ => by simp only [onLHom_all, onLHom_id φ]
  | _, .ex φ => by simp only [onLHom_ex, onLHom_id φ]

/-- Lift a variable substitution `σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)` under one additional binder
(mapping `Fin.last n` to `Fin.last m` and shifting all other bound variables via `Fin.castSucc`). -/
def liftSubst {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    α ⊕ Fin (n + 1) → L.Term (β ⊕ Fin (m + 1))
  | .inl a => (σ (.inl a)).relabel (Sum.map id Fin.castSucc)
  | .inr i =>
    Fin.lastCases (.var (.inr (Fin.last m)))
      (fun j ↦ (σ (.inr j)).relabel (Sum.map id Fin.castSucc)) i

@[simp] theorem liftSubst_inl {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) (a : α) :
    liftSubst σ (.inl a) = (σ (.inl a)).relabel (Sum.map id Fin.castSucc) := by rfl

@[simp] theorem liftSubst_inr_last {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    liftSubst σ (.inr (Fin.last n)) = .var (.inr (Fin.last m)) := by
  simp [liftSubst]

@[simp] theorem liftSubst_inr_castSucc {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (j : Fin n) :
    liftSubst σ (.inr j.castSucc) = (σ (.inr j)).relabel (Sum.map id Fin.castSucc) := by
  simp [liftSubst]

/-- Simultaneous capture-avoiding substitution of terms for both free and bound variables. -/
def subst : ∀ {n m : ℕ}, (α ⊕ Fin n → L.Term (β ⊕ Fin m)) → GFormula L α n → GFormula L β m
  | _, _, _, .bot => .bot
  | _, _, σ, .rel R ts => .rel R (fun i ↦ (ts i).subst σ)
  | _, _, σ, .and φ ψ => (subst σ φ).and (subst σ ψ)
  | _, _, σ, .or φ ψ => (subst σ φ).or (subst σ ψ)
  | _, _, σ, .imp φ ψ => (subst σ φ).imp (subst σ ψ)
  | _, _, σ, .all φ => (subst (liftSubst σ) φ).all
  | _, _, σ, .ex φ => (subst (liftSubst σ) φ).ex

@[simp] theorem subst_bot {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)) :
    subst σ .bot = .bot := by rfl
@[simp] theorem subst_rel {n m k : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    subst σ (.rel R ts) = .rel R (fun i ↦ (ts i).subst σ) := by rfl
@[simp] theorem subst_and {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (φ ψ : GFormula L α n) : subst σ (φ.and ψ) = (subst σ φ).and (subst σ ψ) := by rfl
@[simp] theorem subst_or {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (φ ψ : GFormula L α n) : subst σ (φ.or ψ) = (subst σ φ).or (subst σ ψ) := by rfl
@[simp] theorem subst_imp {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (φ ψ : GFormula L α n) : subst σ (φ.imp ψ) = (subst σ φ).imp (subst σ ψ) := by rfl
@[simp] theorem subst_all {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (φ : GFormula L α (n + 1)) : subst σ φ.all = (subst (liftSubst σ) φ).all := by rfl
@[simp] theorem subst_ex {n m : ℕ} (σ : α ⊕ Fin n → L.Term (β ⊕ Fin m))
    (φ : GFormula L α (n + 1)) : subst σ φ.ex = (subst (liftSubst σ) φ).ex := by rfl

/-- Instantiate the outermost bound variable `Fin.last n` with a term `t`. -/
@[expose] def instLast {n : ℕ} (φ : GFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    GFormula L α n :=
  subst (fun x ↦ match x with
    | .inl a => .var (.inl a)
    | .inr i => Fin.lastCases t (fun j ↦ .var (.inr j)) i) φ

/-- Relabel free variables along `g : α → β`. -/
@[expose] def relabelFree {n : ℕ} (g : α → β) (φ : GFormula L α n) : GFormula L β n :=
  subst (fun x ↦ .var (Sum.map g id x)) φ

/-- Weaken a formula by introducing one unused bound variable at `Fin.last n`. -/
@[expose] def weakenLast {n : ℕ} (φ : GFormula L α n) : GFormula L α (n + 1) :=
  subst (fun x ↦ .var (Sum.map id Fin.castSucc x)) φ

/-- Cast the bound-variable count along an equality `h : n = m`. -/
def castBound {n m : ℕ} (h : n = m) (φ : GFormula L α n) : GFormula L α m :=
  h ▸ φ

@[simp] theorem castBound_rfl {n : ℕ} (φ : GFormula L α n) : castBound rfl φ = φ := by rfl

theorem castBound_castBound {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (φ : GFormula L α a) :
    castBound h₂ (castBound h₁ φ) = castBound (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

theorem castBound_all {a b : ℕ} (h : a = b) (φ : GFormula L α (a + 1)) :
    castBound h φ.all = (castBound (congrArg (· + 1) h) φ).all := by
  subst h; rfl

theorem castBound_ex {a b : ℕ} (h : a = b) (φ : GFormula L α (a + 1)) :
    castBound h φ.ex = (castBound (congrArg (· + 1) h) φ).ex := by
  subst h; rfl

theorem castBound_alls {a b k : ℕ} (h : a = b) (φ : GFormula L α (a + k)) :
    castBound h (alls k φ) = alls k (castBound (congrArg (· + k) h) φ) := by
  subst h; rfl

theorem castBound_exs {a b k : ℕ} (h : a = b) (φ : GFormula L α (a + k)) :
    castBound h (exs k φ) = exs k (castBound (congrArg (· + k) h) φ) := by
  subst h; rfl

theorem alls_all_eq {n : ℕ} : ∀ (k : ℕ) (φ : GFormula L α (n + 1 + k)),
    (alls k φ).all = alls (k + 1) (castBound (by omega) φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [alls_succ, alls_all_eq k φ.all, alls_succ, castBound_all (by omega : n + 1 + k = n + k + 1)]
    rfl

theorem exs_ex_eq {n : ℕ} : ∀ (k : ℕ) (φ : GFormula L α (n + 1 + k)),
    (exs k φ).ex = exs (k + 1) (castBound (by omega) φ)
  | 0, _ => rfl
  | k + 1, φ => by
    rw [exs_succ, exs_ex_eq k φ.ex, exs_succ, castBound_ex (by omega : n + 1 + k = n + k + 1)]
    rfl

/-! ### Syntactic fragments and Bernays–Schönfinkel classes -/

/-- A term is function-free if it uses no function symbols of positive arity
(only variables and 0-ary constant symbols). -/
def TermIsFuncFree {β : Type*} : L.Term β → Prop
  | .var _ => True
  | @Term.func _ _ 0 _ _ => True
  | @Term.func _ _ (_ + 1) _ _ => False

/-- A language is function-free if it has no function symbols of positive arity. -/
def LangIsFunctionFree (L : Language.{u, v}) : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsEmpty (L.Functions n)

/-- A language is monadic if it is function-free and has no relation symbols of arity `≥ 2`. -/
def LangIsMonadic (L : Language.{u, v}) : Prop :=
  LangIsFunctionFree L ∧ ∀ n : ℕ, 2 ≤ n → IsEmpty (L.Relations n)

/-- A formula is function-free if every term occurring in it is function-free. -/
def IsFuncFree : ∀ {n : ℕ}, GFormula L α n → Prop
  | _, .bot => True
  | _, .rel _ ts => ∀ i, TermIsFuncFree (ts i)
  | _, .and φ ψ => φ.IsFuncFree ∧ ψ.IsFuncFree
  | _, .or φ ψ => φ.IsFuncFree ∧ ψ.IsFuncFree
  | _, .imp φ ψ => φ.IsFuncFree ∧ ψ.IsFuncFree
  | _, .all φ => φ.IsFuncFree
  | _, .ex φ => φ.IsFuncFree

/-- A formula is monadic if it is function-free and every relation symbol occurring in it has
arity at most `1`. -/
def IsMonadic : ∀ {n : ℕ}, GFormula L α n → Prop
  | _, .bot => True
  | _, .rel (k := k) _ ts => k ≤ 1 ∧ ∀ i, TermIsFuncFree (ts i)
  | _, .and φ ψ => φ.IsMonadic ∧ ψ.IsMonadic
  | _, .or φ ψ => φ.IsMonadic ∧ ψ.IsMonadic
  | _, .imp φ ψ => φ.IsMonadic ∧ ψ.IsMonadic
  | _, .all φ => φ.IsMonadic
  | _, .ex φ => φ.IsMonadic

theorem termIsFuncFree_of_lang {β : Type*} (hL : LangIsFunctionFree L) :
    ∀ t : L.Term β, TermIsFuncFree t
  | .var _ => trivial
  | @Term.func _ _ 0 _ _ => trivial
  | @Term.func _ _ (n + 1) f _ => (hL (n + 1) (Nat.succ_le_succ (Nat.zero_le n))).false f

theorem isFuncFree_of_lang (hL : LangIsFunctionFree L) :
    ∀ {n : ℕ} (φ : GFormula L α n), φ.IsFuncFree
  | _, .bot => trivial
  | _, .rel _ ts => fun i ↦ termIsFuncFree_of_lang hL (ts i)
  | _, .and φ ψ => ⟨isFuncFree_of_lang hL φ, isFuncFree_of_lang hL ψ⟩
  | _, .or φ ψ => ⟨isFuncFree_of_lang hL φ, isFuncFree_of_lang hL ψ⟩
  | _, .imp φ ψ => ⟨isFuncFree_of_lang hL φ, isFuncFree_of_lang hL ψ⟩
  | _, .all φ => isFuncFree_of_lang hL φ
  | _, .ex φ => isFuncFree_of_lang hL φ

theorem isMonadic_of_lang (hL : LangIsMonadic L) :
    ∀ {n : ℕ} (φ : GFormula L α n), φ.IsMonadic
  | _, .bot => trivial
  | _, .rel (k := k) R ts =>
    ⟨by
      by_contra h
      have hk : 2 ≤ k := by omega
      exact (hL.2 k hk).false R,
     fun i ↦ termIsFuncFree_of_lang hL.1 (ts i)⟩
  | _, .and φ ψ => ⟨isMonadic_of_lang hL φ, isMonadic_of_lang hL ψ⟩
  | _, .or φ ψ => ⟨isMonadic_of_lang hL φ, isMonadic_of_lang hL ψ⟩
  | _, .imp φ ψ => ⟨isMonadic_of_lang hL φ, isMonadic_of_lang hL ψ⟩
  | _, .all φ => isMonadic_of_lang hL φ
  | _, .ex φ => isMonadic_of_lang hL φ

/-- Quantifier-free (propositional) formulas. -/
def IsQF : ∀ {n : ℕ}, GFormula L α n → Prop
  | _, .bot => True
  | _, .rel _ _ => True
  | _, .and φ ψ => φ.IsQF ∧ ψ.IsQF
  | _, .or φ ψ => φ.IsQF ∧ ψ.IsQF
  | _, .imp φ ψ => φ.IsQF ∧ ψ.IsQF
  | _, .all _ => False
  | _, .ex _ => False

@[simp] theorem isQF_bot {n : ℕ} : (GFormula.bot : GFormula L α n).IsQF := by trivial
@[simp] theorem isQF_rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (GFormula.rel R ts).IsQF := by trivial
theorem isQF_and_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.and ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl
theorem isQF_or_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.or ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl
theorem isQF_imp_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.imp ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl
@[simp] theorem not_isQF_all {n : ℕ} (φ : GFormula L α (n + 1)) : ¬φ.all.IsQF := by intro h; exact h
@[simp] theorem not_isQF_ex {n : ℕ} (φ : GFormula L α (n + 1)) : ¬φ.ex.IsQF := by intro h; exact h

/-- Existential (`∀`-free) formulas, built from atoms, `⊥`, `∧`, `∨`, `⊃`, and `∃`. -/
def IsAllFree : ∀ {n : ℕ}, GFormula L α n → Prop
  | _, .bot => True
  | _, .rel _ _ => True
  | _, .and φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .or φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .imp φ ψ => φ.IsAllFree ∧ ψ.IsAllFree
  | _, .all _ => False
  | _, .ex φ => φ.IsAllFree

@[simp] theorem isAllFree_bot {n : ℕ} : (GFormula.bot : GFormula L α n).IsAllFree := by trivial
@[simp] theorem isAllFree_rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (GFormula.rel R ts).IsAllFree := by trivial
theorem isAllFree_and_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.and ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
theorem isAllFree_or_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.or ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
theorem isAllFree_imp_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.imp ψ).IsAllFree ↔ φ.IsAllFree ∧ ψ.IsAllFree := Iff.rfl
@[simp] theorem not_isAllFree_all {n : ℕ} (φ : GFormula L α (n + 1)) :
    ¬φ.all.IsAllFree := by intro h; exact h
@[simp] theorem isAllFree_ex_iff {n : ℕ} {φ : GFormula L α (n + 1)} :
    φ.ex.IsAllFree ↔ φ.IsAllFree := Iff.rfl

@[simp] theorem termIsFuncFree_var {β : Type*} (a : β) :
    TermIsFuncFree (Term.var a : L.Term β) := by trivial
@[simp] theorem termIsFuncFree_const {β : Type*} (c : L.Constants) (ts : Fin 0 → L.Term β) :
    TermIsFuncFree (Term.func c ts : L.Term β) := by trivial
@[simp] theorem not_termIsFuncFree_func_succ {β : Type*} {n : ℕ} (f : L.Functions (n + 1))
    (ts : Fin (n + 1) → L.Term β) : ¬TermIsFuncFree (Term.func f ts) := by intro h; exact h

@[simp] theorem isFuncFree_bot {n : ℕ} : (GFormula.bot : GFormula L α n).IsFuncFree := by trivial
theorem isFuncFree_rel_iff {n k : ℕ} {R : L.Relations k} {ts : Fin k → L.Term (α ⊕ Fin n)} :
    (GFormula.rel R ts).IsFuncFree ↔ ∀ i, TermIsFuncFree (ts i) := Iff.rfl
theorem isFuncFree_and_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.and ψ).IsFuncFree ↔ φ.IsFuncFree ∧ ψ.IsFuncFree := Iff.rfl
theorem isFuncFree_or_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.or ψ).IsFuncFree ↔ φ.IsFuncFree ∧ ψ.IsFuncFree := Iff.rfl
theorem isFuncFree_imp_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.imp ψ).IsFuncFree ↔ φ.IsFuncFree ∧ ψ.IsFuncFree := Iff.rfl
@[simp] theorem isFuncFree_all_iff {n : ℕ} {φ : GFormula L α (n + 1)} :
    φ.all.IsFuncFree ↔ φ.IsFuncFree := Iff.rfl
@[simp] theorem isFuncFree_ex_iff {n : ℕ} {φ : GFormula L α (n + 1)} :
    φ.ex.IsFuncFree ↔ φ.IsFuncFree := Iff.rfl

@[simp] theorem isMonadic_bot {n : ℕ} : (GFormula.bot : GFormula L α n).IsMonadic := by trivial
theorem isMonadic_rel_iff {n k : ℕ} {R : L.Relations k} {ts : Fin k → L.Term (α ⊕ Fin n)} :
    (GFormula.rel R ts).IsMonadic ↔ k ≤ 1 ∧ ∀ i, TermIsFuncFree (ts i) := Iff.rfl
theorem isMonadic_and_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.and ψ).IsMonadic ↔ φ.IsMonadic ∧ ψ.IsMonadic := Iff.rfl
theorem isMonadic_or_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.or ψ).IsMonadic ↔ φ.IsMonadic ∧ ψ.IsMonadic := Iff.rfl
theorem isMonadic_imp_iff {n : ℕ} {φ ψ : GFormula L α n} :
    (φ.imp ψ).IsMonadic ↔ φ.IsMonadic ∧ ψ.IsMonadic := Iff.rfl
@[simp] theorem isMonadic_all_iff {n : ℕ} {φ : GFormula L α (n + 1)} :
    φ.all.IsMonadic ↔ φ.IsMonadic := Iff.rfl
@[simp] theorem isMonadic_ex_iff {n : ℕ} {φ : GFormula L α (n + 1)} :
    φ.ex.IsMonadic ↔ φ.IsMonadic := Iff.rfl

theorem isQF_castBound {a b : ℕ} (h : a = b) {φ : GFormula L α a} (hq : φ.IsQF) :
    (castBound h φ).IsQF := by
  subst h; exact hq

theorem isFuncFree_castBound {a b : ℕ} (h : a = b) {φ : GFormula L α a} (hf : φ.IsFuncFree) :
    (castBound h φ).IsFuncFree := by
  subst h; exact hf

/-- Purely existential prenex formulas `∃* ψ` with `ψ` quantifier-free. -/
inductive IsExPrenex : ∀ {n : ℕ}, GFormula L α n → Prop
  | of_isQF {n : ℕ} {φ : GFormula L α n} : φ.IsQF → IsExPrenex φ
  | ex {n : ℕ} {φ : GFormula L α (n + 1)} : IsExPrenex φ → IsExPrenex φ.ex

/-- Purely universal prenex formulas `∀* ψ` with `ψ` quantifier-free. -/
inductive IsAllPrenex : ∀ {n : ℕ}, GFormula L α n → Prop
  | of_isQF {n : ℕ} {φ : GFormula L α n} : φ.IsQF → IsAllPrenex φ
  | all {n : ℕ} {φ : GFormula L α (n + 1)} : IsAllPrenex φ → IsAllPrenex φ.all

/-- Prenex formulas: a quantifier prefix (`∀` and `∃`) followed by a quantifier-free matrix. -/
inductive IsPrenex : ∀ {n : ℕ}, GFormula L α n → Prop
  | of_isQF {n : ℕ} {φ : GFormula L α n} : φ.IsQF → IsPrenex φ
  | all {n : ℕ} {φ : GFormula L α (n + 1)} : IsPrenex φ → IsPrenex φ.all
  | ex {n : ℕ} {φ : GFormula L α (n + 1)} : IsPrenex φ → IsPrenex φ.ex

/-- `∀* ∃*` prenex prefix (matrix is quantifier-free). -/
inductive IsAllExPrenex : ∀ {n : ℕ}, GFormula L α n → Prop
  | of_ex {n : ℕ} {φ : GFormula L α n} : IsExPrenex φ → IsAllExPrenex φ
  | all {n : ℕ} {φ : GFormula L α (n + 1)} : IsAllExPrenex φ → IsAllExPrenex φ.all

/-- `∃* ∀*` prenex prefix (matrix is quantifier-free). -/
inductive IsExAllPrenex : ∀ {n : ℕ}, GFormula L α n → Prop
  | of_all {n : ℕ} {φ : GFormula L α n} : IsAllPrenex φ → IsExAllPrenex φ
  | ex {n : ℕ} {φ : GFormula L α (n + 1)} : IsExAllPrenex φ → IsExAllPrenex φ.ex

/-- Bernays–Schönfinkel class with respect to validity (Definition 10, `main.tex:968-982`):
function-free formulas of the form `∀ x̄, ∃ ȳ, ψ(x̄, ȳ)` with `ψ` quantifier-free. -/
def IsBSValid {n : ℕ} (φ : GFormula L α n) : Prop :=
  φ.IsAllExPrenex ∧ φ.IsFuncFree

theorem isBSValid_iff {n : ℕ} {φ : GFormula L α n} :
    φ.IsBSValid ↔ φ.IsAllExPrenex ∧ φ.IsFuncFree := by rfl

/-- Bernays–Schönfinkel class with respect to 1-satisfiability (Definition 7, `main.tex:784-798`):
function-free formulas of the form `∃ x̄, ∀ ȳ, ψ(x̄, ȳ)` with `ψ` quantifier-free. -/
def IsBSSat {n : ℕ} (φ : GFormula L α n) : Prop :=
  φ.IsExAllPrenex ∧ φ.IsFuncFree

theorem isBSSat_iff {n : ℕ} {φ : GFormula L α n} :
    φ.IsBSSat ↔ φ.IsExAllPrenex ∧ φ.IsFuncFree := by rfl

theorem IsQF.isAllFree {n : ℕ} {φ : GFormula L α n} : φ.IsQF → φ.IsAllFree := by
  induction φ with
  | bot => intro _; trivial
  | rel _ _ => intro _; trivial
  | and _ _ ih₁ ih₂ => rintro ⟨h₁, h₂⟩; exact ⟨ih₁ h₁, ih₂ h₂⟩
  | or _ _ ih₁ ih₂ => rintro ⟨h₁, h₂⟩; exact ⟨ih₁ h₁, ih₂ h₂⟩
  | imp _ _ ih₁ ih₂ => rintro ⟨h₁, h₂⟩; exact ⟨ih₁ h₁, ih₂ h₂⟩
  | all _ => intro h; exact False.elim h
  | ex _ => intro h; exact False.elim h

theorem IsExPrenex.isAllFree {n : ℕ} {φ : GFormula L α n} (h : φ.IsExPrenex) : φ.IsAllFree := by
  induction h with
  | of_isQF hq => exact hq.isAllFree
  | ex _ ih => exact ih

theorem IsExPrenex.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsExPrenex) : φ.IsPrenex := by
  induction h with
  | of_isQF hq => exact .of_isQF hq
  | ex _ ih => exact .ex ih

theorem IsAllPrenex.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsAllPrenex) : φ.IsPrenex := by
  induction h with
  | of_isQF hq => exact .of_isQF hq
  | all _ ih => exact .all ih

theorem IsAllExPrenex.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsAllExPrenex) :
    φ.IsPrenex := by
  induction h with
  | of_ex he => exact he.isPrenex
  | all _ ih => exact .all ih

theorem IsExAllPrenex.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsExAllPrenex) :
    φ.IsPrenex := by
  induction h with
  | of_all ha => exact ha.isPrenex
  | ex _ ih => exact .ex ih

theorem IsBSValid.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsBSValid) : φ.IsPrenex :=
  h.1.isPrenex

theorem IsBSSat.isPrenex {n : ℕ} {φ : GFormula L α n} (h : φ.IsBSSat) : φ.IsPrenex :=
  h.1.isPrenex

theorem isQF_subst {n m : ℕ} {σ : α ⊕ Fin n → L.Term (β ⊕ Fin m)} {φ : GFormula L α n}
    (h : φ.IsQF) : (subst σ φ).IsQF := by
  induction φ with
  | bot => trivial
  | rel _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

theorem isQF_onLHom (f : L →ᴸ L') {n : ℕ} {φ : GFormula L α n} (h : φ.IsQF) :
    (onLHom f φ).IsQF := by
  induction φ with
  | bot => trivial
  | rel _ _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ => exact False.elim h
  | ex _ => exact False.elim h

theorem isQF_bigOr {n : ℕ} {l : List (GFormula L α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (bigOr l).IsQF := by
  induction l with
  | nil => trivial
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ tail =>
      exact ⟨h φ (by simp), ih (fun χ hχ ↦ h χ (by simp [hχ]))⟩

theorem isQF_bigAnd {n : ℕ} {l : List (GFormula L α n)} (h : ∀ φ ∈ l, φ.IsQF) :
    (bigAnd l).IsQF := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons φ rest ih =>
    cases rest with
    | nil => exact h φ (by simp)
    | cons ψ tail =>
      exact ⟨h φ (by simp), ih (fun χ hχ ↦ h χ (by simp [hχ]))⟩

theorem isAllPrenex_alls {n : ℕ} :
    ∀ (k : ℕ) {φ : GFormula L α (n + k)}, φ.IsQF → (alls k φ).IsAllPrenex
  | 0, _, h => .of_isQF h
  | k + 1, φ, h => by
    simp only [alls_succ]
    have step : ∀ (j : ℕ) {ψ : GFormula L α (n + j)}, ψ.IsAllPrenex → (alls j ψ).IsAllPrenex := by
      intro j
      induction j with
      | zero => intro _ hψ; exact hψ
      | succ j ih => intro ψ hψ; exact ih (.all hψ)
    exact step k (.all (.of_isQF h))

theorem isExPrenex_exs {n : ℕ} :
    ∀ (k : ℕ) {φ : GFormula L α (n + k)}, φ.IsQF → (exs k φ).IsExPrenex
  | 0, _, h => .of_isQF h
  | k + 1, φ, h => by
    simp only [exs_succ]
    have step : ∀ (j : ℕ) {ψ : GFormula L α (n + j)}, ψ.IsExPrenex → (exs j ψ).IsExPrenex := by
      intro j
      induction j with
      | zero => intro _ hψ; exact hψ
      | succ j ih => intro ψ hψ; exact ih (.ex hψ)
    exact step k (.ex (.of_isQF h))

theorem isAllExPrenex_alls_exs {n k m : ℕ} {φ : GFormula L α ((n + k) + m)} (h : φ.IsQF) :
    (alls k (exs m φ)).IsAllExPrenex := by
  have hex : (exs m φ).IsExPrenex := isExPrenex_exs m h
  have step : ∀ (j : ℕ) {ψ : GFormula L α (n + j)}, ψ.IsAllExPrenex →
      (alls j ψ).IsAllExPrenex := by
    intro j
    induction j with
    | zero => intro _ hψ; exact hψ
    | succ j ih => intro ψ hψ; exact ih (.all hψ)
  exact step k (.of_ex hex)

theorem isExAllPrenex_exs_alls {n k m : ℕ} {φ : GFormula L α ((n + k) + m)} (h : φ.IsQF) :
    (exs k (alls m φ)).IsExAllPrenex := by
  have hall : (alls m φ).IsAllPrenex := isAllPrenex_alls m h
  have step : ∀ (j : ℕ) {ψ : GFormula L α (n + j)}, ψ.IsExAllPrenex →
      (exs j ψ).IsExAllPrenex := by
    intro j
    induction j with
    | zero => intro _ hψ; exact hψ
    | succ j ih => intro ψ hψ; exact ih (.ex hψ)
  exact step k (.of_all hall)

/-- Characterize `IsExPrenex` as an explicit `exs m ψ` block. -/
theorem isExPrenex_iff_exists {n : ℕ} {φ : GFormula L α n} :
    φ.IsExPrenex ↔ ∃ (m : ℕ) (ψ : GFormula L α (n + m)), ψ.IsQF ∧ φ = exs m ψ := by
  constructor
  · intro h
    induction h with
    | of_isQF hq => exact ⟨0, _, hq, rfl⟩
    | @ex n' φ' _ ih =>
      rcases ih with ⟨m, ψ, hq, rfl⟩
      exact ⟨m + 1, castBound (by omega) ψ, isQF_castBound (by omega) hq, exs_ex_eq m ψ⟩
  · rintro ⟨m, ψ, hq, rfl⟩
    exact isExPrenex_exs m hq

/-- Characterize `IsAllPrenex` as an explicit `alls m ψ` block. -/
theorem isAllPrenex_iff_exists {n : ℕ} {φ : GFormula L α n} :
    φ.IsAllPrenex ↔ ∃ (m : ℕ) (ψ : GFormula L α (n + m)), ψ.IsQF ∧ φ = alls m ψ := by
  constructor
  · intro h
    induction h with
    | of_isQF hq => exact ⟨0, _, hq, rfl⟩
    | @all n' φ' _ ih =>
      rcases ih with ⟨m, ψ, hq, rfl⟩
      exact ⟨m + 1, castBound (by omega) ψ, isQF_castBound (by omega) hq, alls_all_eq m ψ⟩
  · rintro ⟨m, ψ, hq, rfl⟩
    exact isAllPrenex_alls m hq

/-- Characterize `IsAllExPrenex` as an explicit `alls k (exs m ψ)` block. -/
theorem isAllExPrenex_iff_exists {n : ℕ} {φ : GFormula L α n} :
    φ.IsAllExPrenex ↔ ∃ (k m : ℕ) (ψ : GFormula L α ((n + k) + m)),
      ψ.IsQF ∧ φ = alls k (exs m ψ) := by
  constructor
  · intro h
    induction h with
    | of_ex he =>
      rcases isExPrenex_iff_exists.mp he with ⟨m, ψ, hq, rfl⟩
      exact ⟨0, m, ψ, hq, rfl⟩
    | @all n' φ' _ ih =>
      rcases ih with ⟨k, m, ψ, hq, rfl⟩
      refine ⟨k + 1, m, castBound (by omega) ψ, isQF_castBound (by omega) hq, ?_⟩
      rw [alls_all_eq k (exs m ψ), castBound_exs (by omega : n' + 1 + k = n' + (k + 1)) ψ]
  · rintro ⟨k, m, ψ, hq, rfl⟩
    exact isAllExPrenex_alls_exs hq

/-- Characterize `IsExAllPrenex` as an explicit `exs k (alls m ψ)` block. -/
theorem isExAllPrenex_iff_exists {n : ℕ} {φ : GFormula L α n} :
    φ.IsExAllPrenex ↔ ∃ (k m : ℕ) (ψ : GFormula L α ((n + k) + m)),
      ψ.IsQF ∧ φ = exs k (alls m ψ) := by
  constructor
  · intro h
    induction h with
    | of_all ha =>
      rcases isAllPrenex_iff_exists.mp ha with ⟨m, ψ, hq, rfl⟩
      exact ⟨0, m, ψ, hq, rfl⟩
    | @ex n' φ' _ ih =>
      rcases ih with ⟨k, m, ψ, hq, rfl⟩
      refine ⟨k + 1, m, castBound (by omega) ψ, isQF_castBound (by omega) hq, ?_⟩
      rw [exs_ex_eq k (alls m ψ), castBound_alls (by omega : n' + 1 + k = n' + (k + 1)) ψ]
  · rintro ⟨k, m, ψ, hq, rfl⟩
    exact isExAllPrenex_exs_alls hq

end GFormula

/-! ### Polarity, strong/weak quantifiers (Definition 8) and standard language -/

/-- Polarity of a subformula occurrence (positive or negative). -/
inductive Polarity : Type
  /-- Positive occurrence. -/
  | pos : Polarity
  /-- Negative occurrence. -/
  | neg : Polarity
  deriving DecidableEq, Repr

/-- Flip polarity when crossing the antecedent of an implication. -/
@[expose] def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp] theorem Polarity.flip_pos : Polarity.pos.flip = .neg := rfl
@[simp] theorem Polarity.flip_neg : Polarity.neg.flip = .pos := rfl

@[simp] theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Quantifier kind (`∀` or `∃`). -/
inductive QuantifierKind : Type
  /-- Universal quantifier `∀`. -/
  | univ : QuantifierKind
  /-- Existential quantifier `∃`. -/
  | exist : QuantifierKind
  deriving DecidableEq, Repr

/-- Strong quantifier (Definition 8, `main.tex:825-827`): a universal quantifier in a positive
position, or an existential quantifier in a negative position. -/
@[expose] def IsStrongQuantifier : Polarity → QuantifierKind → Prop
  | .pos, .univ => True
  | .neg, .exist => True
  | .pos, .exist => False
  | .neg, .univ => False

/-- Weak quantifier (Definition 8, `main.tex:825-827`): dual to strong quantifier (an existential
quantifier in a positive position, or a universal quantifier in a negative position). -/
@[expose] def IsWeakQuantifier (p : Polarity) (q : QuantifierKind) : Prop :=
  IsStrongQuantifier p.flip q

theorem isWeakQuantifier_iff_not_isStrongQuantifier (p : Polarity) (q : QuantifierKind) :
    IsWeakQuantifier p q ↔ ¬IsStrongQuantifier p q := by
  cases p <;> cases q <;> simp [IsWeakQuantifier, IsStrongQuantifier, Polarity.flip]

/-- The canonical countable first-order language `stdLang`, with countably many function symbols
and countably many relation symbols of every arity `n : ℕ`. -/
abbrev stdLang : Language.{0, 0} where
  Functions _ := ℕ
  Relations _ := ℕ

end Papers.arxiv_2512_05772
