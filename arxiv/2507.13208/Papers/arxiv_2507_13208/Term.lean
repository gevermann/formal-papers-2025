module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union

import Mathlib.Tactic

/-!
# Simple Types, Locally Nameless Lambda-Terms, and Capture-Avoiding Substitutions

This module establishes the foundational syntax, typing judgement, structural size, free-variable
support, binder opening/closing operations, and capture-avoiding free-variable substitutions for
simply-typed $\lambda$-terms over a base-type alphabet `B`, constant alphabet `F`, and free-variable
alphabet `V` using a locally nameless representation (de Bruijn indices for bound variables and
named atoms for free variables).

## Main declarations

- `SimpleType`, `SimpleType.target`, `SimpleType.argTypes`, `SimpleType.mkArrow`,
  `SimpleType.size`: simple types generated from base types via right-associative function arrows
  and spine decomposition.
- `Signature`: type assignment for constants `F` and free variables `V`.
- `Term`, `Term.apps`, `Term.lams`, `Term.size`, `Term.fv`, `Term.LocallyClosedAt`,
  `Term.LocallyClosed`: locally nameless simply-typed $\lambda$-terms, spine constructors,
  structural symbol-count size, free-variable finset, and bound-variable closure.
- `HasType`, `HasType.unique`, `HasType.locallyClosedAt`, `HasType.apps`, `HasType.lams`:
  inductive typing judgement and structural typing lemmas.
- `Term.openBVar`, `Term.closeVar`, `Subst`, `Term.subst`, `idSubst`, `compSubst`, `singleSubst`,
  `restrictSubst`, `IsWellTypedSubst`: binder opening/closing and capture-avoiding substitution
  algebra preserving typing and local closure.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 2 (`\label{sect:prelim}`, Term Language): `SimpleType`, `Signature`, `Term`,
  `Term.size`, `Term.fv`, `HasType`, `Subst`, `Term.subst`, `idSubst`, `compSubst`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_13208

/-! ### Simple Types -/

/-- Simple types generated from basic types `B` via right-associative arrow types `τ₁ ⟹ τ₂`. -/
inductive SimpleType (B : Type*) : Type _
  | base : B → SimpleType B
  | arrow : SimpleType B → SimpleType B → SimpleType B
  deriving DecidableEq, Repr

/-- Right-associative arrow notation for `SimpleType`. -/
scoped infixr:70 " ⟹ " => SimpleType.arrow

namespace SimpleType

variable {B : Type*}

/-- Structural size of a simple type. -/
def size : SimpleType B → ℕ
  | base _ => 1
  | arrow τ₁ τ₂ => 1 + size τ₁ + size τ₂

/-- Every simple type has positive structural size. -/
@[simp]
lemma size_pos (τ : SimpleType B) : 0 < τ.size := by
  cases τ <;> simp [size]

/-- The final basic target type of a simple type `τ₁ ⟹ ⋯ ⟹ τₙ ⟹ δ`. -/
def target : SimpleType B → B
  | base δ => δ
  | arrow _ τ₂ => target τ₂

/-- Target of a base type is the base type itself. -/
@[simp]
lemma target_base (δ : B) : (base δ).target = δ := rfl

/-- Target of an arrow type is the target of its codomain. -/
@[simp]
lemma target_arrow (τ₁ τ₂ : SimpleType B) : (τ₁ ⟹ τ₂).target = τ₂.target := rfl

/-- The list of argument types `[τ₁, …, τₙ]` of `τ₁ ⟹ ⋯ ⟹ τₙ ⟹ δ`. -/
def argTypes : SimpleType B → List (SimpleType B)
  | base _ => []
  | arrow τ₁ τ₂ => τ₁ :: argTypes τ₂

/-- Argument types of a base type is empty. -/
@[simp]
lemma argTypes_base (δ : B) : (base δ).argTypes = [] := rfl

/-- Argument types of an arrow type prepends the domain type. -/
@[simp]
lemma argTypes_arrow (τ₁ τ₂ : SimpleType B) : (τ₁ ⟹ τ₂).argTypes = τ₁ :: τ₂.argTypes := rfl

/-- Curried function type `τ₁ ⟹ ⋯ ⟹ τₙ ⟹ σ` built from an argument list `[τ₁, …, τₙ]`. -/
def mkArrow : List (SimpleType B) → SimpleType B → SimpleType B
  | [], σ => σ
  | τ :: τs, σ => τ ⟹ mkArrow τs σ

/-- Currying over an empty argument list returns the codomain unchanged. -/
@[simp]
lemma mkArrow_nil (σ : SimpleType B) : mkArrow [] σ = σ := rfl

/-- Currying over `τ :: τs` prepends an arrow `τ ⟹ ⋯`. -/
@[simp]
lemma mkArrow_cons (τ : SimpleType B) (τs : List (SimpleType B)) (σ : SimpleType B) :
    mkArrow (τ :: τs) σ = (τ ⟹ mkArrow τs σ) := rfl

/-- Currying distributes over list concatenation. -/
lemma mkArrow_append (τs₁ τs₂ : List (SimpleType B)) (σ : SimpleType B) :
    mkArrow (τs₁ ++ τs₂) σ = mkArrow τs₁ (mkArrow τs₂ σ) := by
  induction τs₁ with
  | nil => rfl
  | cons τ τs ih => simp [ih]

/-- Target of `mkArrow τs σ` equals the target of `σ`. -/
@[simp]
lemma target_mkArrow (τs : List (SimpleType B)) (σ : SimpleType B) :
    (mkArrow τs σ).target = σ.target := by
  induction τs with
  | nil => rfl
  | cons _ τs ih => simp [ih]

/-- Argument types of `mkArrow τs σ` is `τs ++ σ.argTypes`. -/
@[simp]
lemma argTypes_mkArrow (τs : List (SimpleType B)) (σ : SimpleType B) :
    (mkArrow τs σ).argTypes = τs ++ σ.argTypes := by
  induction τs with
  | nil => rfl
  | cons _ τs ih => simp [ih]

/-- Every simple type decomposes uniquely into `mkArrow τ.argTypes (base τ.target)`. -/
@[simp]
lemma mkArrow_argTypes_target (τ : SimpleType B) :
    mkArrow τ.argTypes (base τ.target) = τ := by
  induction τ with
  | base _ => rfl
  | arrow τ₁ τ₂ _ ih₂ => simp [ih₂]

/-- Two arrow types are equal iff their domains and codomains agree. -/
lemma arrow_inj {τ₁ τ₂ σ₁ σ₂ : SimpleType B} :
    (τ₁ ⟹ τ₂) = (σ₁ ⟹ σ₂) ↔ τ₁ = σ₁ ∧ τ₂ = σ₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

end SimpleType

/-! ### Typed Signatures and Locally Nameless Lambda-Terms -/

/-- Type assignment for constants `F` and free variables `V`. -/
structure Signature (B F V : Type*) where
  /-- Assigned simple type of each constant symbol. -/
  constType : F → SimpleType B
  /-- Assigned simple type of each free variable symbol. -/
  varType : V → SimpleType B

/-- Locally nameless simply-typed $\lambda$-terms over base types `B`, constants `F`, and free
variables `V`. Bound variables are represented by de Bruijn indices `bvar i`. -/
inductive Term (B F V : Type*) : Type _
  | bvar : ℕ → Term B F V
  | fvar : V → Term B F V
  | const : F → Term B F V
  | lam : SimpleType B → Term B F V → Term B F V
  | app : Term B F V → Term B F V → Term B F V
  deriving DecidableEq, Repr

namespace Term

variable {B F V : Type*}

/-- Iterated left-associated application `apps h [t₁, …, tₘ] = (⋯((h t₁) t₂)⋯ tₘ)`. -/
def apps (h : Term B F V) (ts : List (Term B F V)) : Term B F V :=
  ts.foldl Term.app h

/-- Applying zero arguments returns the head unchanged. -/
@[simp]
lemma apps_nil (h : Term B F V) : h.apps [] = h := rfl

/-- Applying `t :: ts` applies `t` first and then `ts`. -/
@[simp]
lemma apps_cons (h t : Term B F V) (ts : List (Term B F V)) :
    h.apps (t :: ts) = (Term.app h t).apps ts := rfl

/-- Spine application distributes over list concatenation. -/
lemma apps_append (h : Term B F V) (ts₁ ts₂ : List (Term B F V)) :
    h.apps (ts₁ ++ ts₂) = (h.apps ts₁).apps ts₂ := by
  simp [apps, List.foldl_append]

/-- Appending a single argument at the end of a spine application. -/
lemma apps_concat (h : Term B F V) (ts : List (Term B F V)) (t : Term B F V) :
    h.apps (ts ++ [t]) = Term.app (h.apps ts) t := by
  rw [apps_append]; rfl

/-- Iterated $\lambda$-abstraction `lams [τ₁, …, τₙ] body = λ τ₁. ⋯ λ τₙ. body`. -/
def lams : List (SimpleType B) → Term B F V → Term B F V
  | [], body => body
  | τ :: τs, body => Term.lam τ (lams τs body)

/-- Iterated abstraction over an empty binder list returns the body unchanged. -/
@[simp]
lemma lams_nil (body : Term B F V) : lams [] body = body := rfl

/-- Iterated abstraction over `τ :: τs` wraps `Term.lam τ`. -/
@[simp]
lemma lams_cons (τ : SimpleType B) (τs : List (SimpleType B)) (body : Term B F V) :
    lams (τ :: τs) body = Term.lam τ (lams τs body) := rfl

/-- Iterated abstraction distributes over binder list concatenation. -/
lemma lams_append (τs₁ τs₂ : List (SimpleType B)) (body : Term B F V) :
    lams (τs₁ ++ τs₂) body = lams τs₁ (lams τs₂ body) := by
  induction τs₁ with
  | nil => rfl
  | cons _ τs ih => simp [ih]

/-- Structural size of a $\lambda$-term: `size(x) = size(c) = 1`, `size(λ x. t) = 1 + size(t)`,
and `size(t₁ t₂) = size(t₁) + size(t₂)`. -/
def size : Term B F V → ℕ
  | bvar _ => 1
  | fvar _ => 1
  | const _ => 1
  | lam _ body => 1 + body.size
  | app t₁ t₂ => t₁.size + t₂.size

@[simp] lemma size_bvar (i : ℕ) : (bvar i : Term B F V).size = 1 := rfl
@[simp] lemma size_fvar (X : V) : (fvar X : Term B F V).size = 1 := rfl
@[simp] lemma size_const (c : F) : (const c : Term B F V).size = 1 := rfl
@[simp] lemma size_lam (τ : SimpleType B) (t : Term B F V) : (lam τ t).size = 1 + t.size := rfl
@[simp] lemma size_app (t₁ t₂ : Term B F V) : (app t₁ t₂).size = t₁.size + t₂.size := rfl

/-- Every term has positive structural size. -/
@[simp]
lemma size_pos (t : Term B F V) : 0 < t.size := by
  induction t with
  | bvar _ | fvar _ | const _ => simp
  | lam _ _ ih => simp [ih]
  | app _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _

/-- Size of a spine application `h.apps ts`. -/
@[simp]
lemma size_apps (h : Term B F V) (ts : List (Term B F V)) :
    (h.apps ts).size = h.size + (ts.map Term.size).sum := by
  induction ts generalizing h with
  | nil => simp
  | cons t ts ih => simp [ih, Nat.add_assoc]

/-- Size of an iterated abstraction `lams Γ body`. -/
@[simp]
lemma size_lams (Γ : List (SimpleType B)) (body : Term B F V) :
    (lams Γ body).size = Γ.length + body.size := by
  induction Γ with
  | nil => simp
  | cons _ Γ ih => simp only [lams_cons, size_lam, List.length_cons, ih]; omega

/-- Finite set of free variables occurring in a term. -/
def fv [DecidableEq V] : Term B F V → Finset V
  | bvar _ => ∅
  | fvar X => {X}
  | const _ => ∅
  | lam _ body => body.fv
  | app t₁ t₂ => t₁.fv ∪ t₂.fv

@[simp] lemma fv_bvar [DecidableEq V] (i : ℕ) : (bvar i : Term B F V).fv = ∅ := rfl
@[simp] lemma fv_fvar [DecidableEq V] (X : V) : (fvar X : Term B F V).fv = {X} := rfl
@[simp] lemma fv_const [DecidableEq V] (c : F) : (const c : Term B F V).fv = ∅ := rfl
@[simp] lemma fv_lam [DecidableEq V] (τ : SimpleType B) (t : Term B F V) :
    (lam τ t).fv = t.fv := rfl
@[simp] lemma fv_app [DecidableEq V] (t₁ t₂ : Term B F V) :
    (app t₁ t₂).fv = t₁.fv ∪ t₂.fv := rfl

/-- Free variables of an iterated abstraction coincide with those of its body. -/
@[simp]
lemma fv_lams [DecidableEq V] (Γ : List (SimpleType B)) (body : Term B F V) :
    (lams Γ body).fv = body.fv := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => simp [ih]

/-- Free variables of a spine application `h.apps ts`. -/
lemma fv_apps [DecidableEq V] (h : Term B F V) (ts : List (Term B F V)) :
    (h.apps ts).fv = h.fv ∪ ts.foldr (fun t acc ↦ t.fv ∪ acc) ∅ := by
  induction ts generalizing h with
  | nil => simp
  | cons t ts ih =>
    simp only [apps_cons, ih, fv_app, List.foldr_cons]
    ext X
    simp only [Finset.mem_union]
    tauto

/-- Bound-variable closure at binder depth `k`: all de Bruijn indices in `t` are `< k`. -/
def LocallyClosedAt : ℕ → Term B F V → Prop
  | k, bvar i => i < k
  | _, fvar _ => True
  | _, const _ => True
  | k, lam _ body => body.LocallyClosedAt (k + 1)
  | k, app t₁ t₂ => t₁.LocallyClosedAt k ∧ t₂.LocallyClosedAt k

/-- A term is locally closed if it contains no dangling bound variables (`LocallyClosedAt 0`). -/
def LocallyClosed (t : Term B F V) : Prop := t.LocallyClosedAt 0

@[simp] lemma locallyClosedAt_bvar (k i : ℕ) : (bvar i : Term B F V).LocallyClosedAt k ↔ i < k :=
  Iff.rfl
@[simp] lemma locallyClosedAt_fvar (k : ℕ) (X : V) : (fvar X : Term B F V).LocallyClosedAt k :=
  trivial
@[simp] lemma locallyClosedAt_const (k : ℕ) (c : F) : (const c : Term B F V).LocallyClosedAt k :=
  trivial
@[simp] lemma locallyClosedAt_lam (k : ℕ) (τ : SimpleType B) (t : Term B F V) :
    (lam τ t).LocallyClosedAt k ↔ t.LocallyClosedAt (k + 1) := Iff.rfl
@[simp] lemma locallyClosedAt_app (k : ℕ) (t₁ t₂ : Term B F V) :
    (app t₁ t₂).LocallyClosedAt k ↔ t₁.LocallyClosedAt k ∧ t₂.LocallyClosedAt k := Iff.rfl

/-- `LocallyClosedAt` is monotone in the binder depth `k`. -/
lemma LocallyClosedAt.mono {t : Term B F V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (ht : t.LocallyClosedAt k₁) : t.LocallyClosedAt k₂ := by
  induction t generalizing k₁ k₂ with
  | bvar i => exact lt_of_lt_of_le ht hk
  | fvar _ | const _ => trivial
  | lam _ body ih => exact ih (Nat.add_le_add_right hk 1) ht
  | app t₁ t₂ ih₁ ih₂ => exact ⟨ih₁ hk ht.1, ih₂ hk ht.2⟩

/-- Locally closed terms satisfy `LocallyClosedAt k` for every depth `k`. -/
lemma LocallyClosed.locallyClosedAt {t : Term B F V} (ht : t.LocallyClosed) (k : ℕ) :
    t.LocallyClosedAt k :=
  ht.mono (Nat.zero_le k)

/-! ### Typing Judgement -/

/-- Simple typing judgement `Γ ⊢ t : τ` in de Bruijn typing context `Γ` (where index `0` refers
to the innermost enclosing binder). -/
inductive HasType (sig : Signature B F V) :
    List (SimpleType B) → Term B F V → SimpleType B → Prop
  | bvar {Γ i τ} (h : Γ[i]? = some τ) : HasType sig Γ (Term.bvar i) τ
  | fvar {Γ X} : HasType sig Γ (Term.fvar X) (sig.varType X)
  | const {Γ c} : HasType sig Γ (Term.const c) (sig.constType c)
  | lam {Γ τ₁ τ₂ body} (h : HasType sig (τ₁ :: Γ) body τ₂) :
      HasType sig Γ (Term.lam τ₁ body) (τ₁ ⟹ τ₂)
  | app {Γ t₁ t₂ τ₁ τ₂} (h₁ : HasType sig Γ t₁ (τ₁ ⟹ τ₂)) (h₂ : HasType sig Γ t₂ τ₁) :
      HasType sig Γ (Term.app t₁ t₂) τ₂

/-- Uniqueness of types for a fixed context `Γ` and term `t`. -/
theorem HasType.unique {sig : Signature B F V} {Γ : List (SimpleType B)} {t : Term B F V}
    {τ₁ τ₂ : SimpleType B} (h₁ : HasType sig Γ t τ₁) (h₂ : HasType sig Γ t τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | bvar hi =>
    cases h₂ with
    | bvar hi' => rw [hi] at hi'; exact Option.some.inj hi'
  | fvar =>
    cases h₂; rfl
  | const =>
    cases h₂; rfl
  | lam _ ih =>
    cases h₂ with
    | lam hbody => rw [ih hbody]
  | app hfun _ ihfun _ =>
    cases h₂ with
    | app hfun' _ =>
      have heq := ihfun hfun'
      exact (SimpleType.arrow_inj.mp heq).2

/-- Every well-typed term in context `Γ` is locally closed at depth `Γ.length`. -/
theorem HasType.locallyClosedAt {sig : Signature B F V} {Γ : List (SimpleType B)} {t : Term B F V}
    {τ : SimpleType B} (h : HasType sig Γ t τ) : t.LocallyClosedAt Γ.length := by
  induction h with
  | @bvar Γ i τ hi =>
    simp only [locallyClosedAt_bvar]
    by_contra hlt
    rw [Nat.not_lt] at hlt
    rw [List.getElem?_eq_none hlt] at hi
    cases hi
  | fvar | const => trivial
  | lam _ ih => exact ih
  | app _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Every well-typed term in the empty context is locally closed. -/
theorem HasType.locallyClosed {sig : Signature B F V} {t : Term B F V} {τ : SimpleType B}
    (h : HasType sig [] t τ) : t.LocallyClosed :=
  h.locallyClosedAt

/-- Typing rule for spine applications `h.apps ts`. -/
theorem HasType.apps {sig : Signature B F V} {Γ : List (SimpleType B)} {h : Term B F V}
    {ts : List (Term B F V)} {τs : List (SimpleType B)} {τ : SimpleType B}
    (hh : HasType sig Γ h (SimpleType.mkArrow τs τ))
    (hts : List.Forall₂ (HasType sig Γ) ts τs) :
    HasType sig Γ (h.apps ts) τ := by
  induction hts generalizing h with
  | nil => exact hh
  | cons ht _ ih => exact ih (HasType.app hh ht)

/-- Typing rule for iterated abstractions `lams Δ body`. -/
theorem HasType.lams {sig : Signature B F V} {Γ Δ : List (SimpleType B)} {body : Term B F V}
    {τ : SimpleType B} (h : HasType sig (Δ.reverse ++ Γ) body τ) :
    HasType sig Γ (Term.lams Δ body) (SimpleType.mkArrow Δ τ) := by
  induction Δ generalizing Γ with
  | nil => exact h
  | cons σ Δ ih =>
    apply HasType.lam
    apply ih
    simpa [List.append_assoc] using h

/-- Context weakening on the right (`Γ ⊢ t : τ` implies `Γ ++ Δ ⊢ t : τ`). -/
theorem HasType.weaken {sig : Signature B F V} {Γ Δ : List (SimpleType B)} {t : Term B F V}
    {τ : SimpleType B} (h : HasType sig Γ t τ) : HasType sig (Γ ++ Δ) t τ := by
  induction h with
  | @bvar Γ i τ hi =>
    apply HasType.bvar
    have hlt : i < Γ.length := by
      by_contra hge
      rw [Nat.not_lt] at hge
      rw [List.getElem?_eq_none hge] at hi
      cases hi
    rw [List.getElem?_append_left hlt]
    exact hi
  | fvar => exact HasType.fvar
  | const => exact HasType.const
  | lam _ ih => exact HasType.lam ih
  | app _ _ ih₁ ih₂ => exact HasType.app ih₁ ih₂

/-! ### Opening and Closing Bound Variables -/

/-- Replace de Bruijn index `k` with `u` in `t`, shifting outer indices `i > k` down by `1`. -/
def openBVar (k : ℕ) (u : Term B F V) : Term B F V → Term B F V
  | bvar i => if i = k then u else if k < i then bvar (i - 1) else bvar i
  | fvar X => fvar X
  | const c => const c
  | lam τ body => lam τ (openBVar (k + 1) u body)
  | app t₁ t₂ => app (openBVar k u t₁) (openBVar k u t₂)

/-- `openBVar` distributes over spine applications. -/
@[simp]
lemma openBVar_apps (k : ℕ) (u h : Term B F V) (ts : List (Term B F V)) :
    openBVar k u (h.apps ts) = (openBVar k u h).apps (ts.map (openBVar k u)) := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih => simp [openBVar, ih]

/-- Abstract free variable `X` into de Bruijn index `k`. -/
def closeVar [DecidableEq V] (k : ℕ) (X : V) : Term B F V → Term B F V
  | bvar i => bvar i
  | fvar Y => if Y = X then bvar k else fvar Y
  | const c => const c
  | lam τ body => lam τ (closeVar (k + 1) X body)
  | app t₁ t₂ => app (closeVar k X t₁) (closeVar k X t₂)

/-- Opening at depth `k` is the identity on terms already locally closed at depth `k`. -/
lemma openBVar_lc {t u : Term B F V} {k : ℕ} (ht : t.LocallyClosedAt k) :
    openBVar k u t = t := by
  induction t generalizing k with
  | bvar i =>
    have hne : i ≠ k := Nat.ne_of_lt ht
    have hnotgt : ¬ k < i := Nat.not_lt_of_ge (Nat.le_of_lt ht)
    simp [openBVar, hne, hnotgt]
  | fvar _ | const _ => rfl
  | lam _ body ih => simp [openBVar, ih ht]
  | app t₁ t₂ ih₁ ih₂ => simp [openBVar, ih₁ ht.1, ih₂ ht.2]

/-- Opening a term closed at depth `k + 1` with a locally closed term is closed at depth `k`. -/
lemma locallyClosedAt_openBVar {t u : Term B F V} {k : ℕ} (hu : u.LocallyClosed)
    (ht : t.LocallyClosedAt (k + 1)) : (openBVar k u t).LocallyClosedAt k := by
  induction t generalizing k with
  | bvar i =>
    simp only [openBVar]
    split_ifs with h₁ h₂
    · exact hu.locallyClosedAt k
    · exact absurd (Nat.lt_succ_iff.mp ht) (Nat.not_le_of_gt h₂)
    · exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) h₁
  | fvar _ | const _ => trivial
  | lam _ body ih => exact ih ht
  | app t₁ t₂ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

/-- Opening a closed free variable `X` recovers the original locally closed term. -/
lemma openBVar_closeVar [DecidableEq V] {t : Term B F V} {k : ℕ} {X : V}
    (ht : t.LocallyClosedAt k) : openBVar k (fvar X) (closeVar k X t) = t := by
  induction t generalizing k with
  | bvar i =>
    have hne : i ≠ k := Nat.ne_of_lt ht
    have hnotgt : ¬ k < i := Nat.not_lt_of_ge (Nat.le_of_lt ht)
    simp [closeVar, openBVar, hne, hnotgt]
  | fvar Y =>
    simp only [closeVar]
    split_ifs with h
    · subst h; simp [openBVar]
    · simp [openBVar]
  | const _ => rfl
  | lam _ body ih => simp [closeVar, openBVar, ih ht]
  | app t₁ t₂ ih₁ ih₂ => simp [closeVar, openBVar, ih₁ ht.1, ih₂ ht.2]

/-- Closing a fresh free variable `X ∉ fv(t)` after opening with `fvar X` recovers `t`. -/
lemma closeVar_openBVar [DecidableEq V] {t : Term B F V} {k : ℕ} {X : V}
    (hX : X ∉ t.fv) (ht : t.LocallyClosedAt (k + 1)) :
    closeVar k X (openBVar k (fvar X) t) = t := by
  induction t generalizing k with
  | bvar i =>
    simp only [openBVar]
    split_ifs with h₁ h₂
    · subst h₁; simp [closeVar]
    · exact absurd (Nat.lt_succ_iff.mp ht) (Nat.not_le_of_gt h₂)
    · simp [closeVar]
  | fvar Y =>
    simp only [fv_fvar, Finset.mem_singleton] at hX
    simp [openBVar, closeVar, Ne.symm hX]
  | const _ => rfl
  | lam _ body ih => simp [openBVar, closeVar, ih hX ht]
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [fv_app, Finset.mem_union, not_or] at hX
    simp [openBVar, closeVar, ih₁ hX.1 ht.1, ih₂ hX.2 ht.2]

/-- Opening with a free variable preserves structural term size. -/
@[simp]
lemma size_openBVar_fvar (t : Term B F V) (k : ℕ) (X : V) :
    (openBVar k (fvar X) t).size = t.size := by
  induction t generalizing k with
  | bvar i =>
    simp only [openBVar]
    split_ifs <;> rfl
  | fvar _ | const _ => rfl
  | lam _ body ih => simp [openBVar, ih]
  | app t₁ t₂ ih₁ ih₂ => simp [openBVar, ih₁, ih₂]

/-- Substitution typing lemma for opening a bound variable at context split `Δ ++ τ₁ :: Γ`. -/
theorem hasType_openBVar {sig : Signature B F V} {Γ Δ : List (SimpleType B)}
    {t u : Term B F V} {τ₁ τ₂ : SimpleType B}
    (ht : HasType sig (Δ ++ τ₁ :: Γ) t τ₂) (hu : HasType sig [] u τ₁) :
    HasType sig (Δ ++ Γ) (openBVar Δ.length u t) τ₂ := by
  generalize hctx : Δ ++ τ₁ :: Γ = E at ht
  induction ht generalizing Δ with
  | @bvar E i τ hi =>
    subst hctx
    simp only [openBVar]
    by_cases hik : i = Δ.length
    · subst hik
      simp only [↓reduceIte]
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simpa using hu.weaken (Δ := Δ ++ Γ)
    · simp only [hik, ↓reduceIte]
      rcases lt_trichotomy i Δ.length with hlt | heq | hgt
      · have hnotgt : ¬ Δ.length < i := Nat.not_lt_of_ge (Nat.le_of_lt hlt)
        simp only [hnotgt, ↓reduceIte]
        apply HasType.bvar
        rw [List.getElem?_append_left hlt] at hi ⊢
        exact hi
      · exact absurd heq hik
      · simp only [hgt, ↓reduceIte]
        apply HasType.bvar
        have hge1 : Δ.length ≤ i := Nat.le_of_lt hgt
        have hpos : 1 ≤ i - Δ.length := Nat.sub_pos_of_lt hgt
        rw [List.getElem?_append_right hge1] at hi
        have hsub : i - Δ.length = (i - Δ.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hsub, List.getElem?_cons_succ] at hi
        rw [List.getElem?_append_right (Nat.le_sub_of_add_le (by omega))]
        have hidx : i - 1 - Δ.length = i - Δ.length - 1 := by omega
        rwa [hidx]
  | fvar => exact HasType.fvar
  | const => exact HasType.const
  | @lam _ τ₁' τ₂' body _ ih =>
    subst hctx
    apply HasType.lam
    exact ih (Δ := τ₁' :: Δ) rfl
  | app _ _ ih₁ ih₂ =>
    subst hctx
    exact HasType.app (ih₁ rfl) (ih₂ rfl)

/-! ### Capture-Avoiding Substitutions -/

/-- A substitution maps free variables `V` to terms. -/
abbrev Subst (B F V : Type*) := V → Term B F V

/-- The identity substitution `ε = {X ↦ X}`. -/
def idSubst : Subst B F V := Term.fvar

/-- Capture-avoiding application of substitution `σ` to term `t` (for locally closed image terms,
bound de Bruijn indices require no shifting). -/
def subst (σ : Subst B F V) : Term B F V → Term B F V
  | bvar i => bvar i
  | fvar X => σ X
  | const c => const c
  | lam τ body => lam τ (body.subst σ)
  | app t₁ t₂ => app (t₁.subst σ) (t₂.subst σ)

@[simp] lemma subst_bvar (σ : Subst B F V) (i : ℕ) :
    (bvar i : Term B F V).subst σ = bvar i := rfl
@[simp] lemma subst_fvar (σ : Subst B F V) (X : V) :
    (fvar X : Term B F V).subst σ = σ X := rfl
@[simp] lemma subst_const (σ : Subst B F V) (c : F) :
    (const c : Term B F V).subst σ = const c := rfl
@[simp] lemma subst_lam (σ : Subst B F V) (τ : SimpleType B) (t : Term B F V) :
    (lam τ t).subst σ = lam τ (t.subst σ) := rfl
@[simp] lemma subst_app (σ : Subst B F V) (t₁ t₂ : Term B F V) :
    (app t₁ t₂).subst σ = app (t₁.subst σ) (t₂.subst σ) := rfl

/-- Applying the identity substitution `idSubst` leaves every term unchanged. -/
@[simp]
lemma subst_id (t : Term B F V) : t.subst idSubst = t := by
  induction t with
  | bvar _ | fvar _ | const _ => rfl
  | lam _ body ih => simp [ih]
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Left-to-right composition `compSubst σ₁ σ₂` applying `σ₁` followed by `σ₂`. -/
def compSubst (σ₁ σ₂ : Subst B F V) : Subst B F V :=
  fun X ↦ (σ₁ X).subst σ₂

/-- Applying `compSubst σ₁ σ₂` equals applying `σ₁` and then `σ₂`. -/
lemma subst_comp (σ₁ σ₂ : Subst B F V) (t : Term B F V) :
    t.subst (compSubst σ₁ σ₂) = (t.subst σ₁).subst σ₂ := by
  induction t with
  | bvar _ | fvar _ | const _ => rfl
  | lam _ body ih => simp [ih]
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Substitution composition is associative. -/
lemma compSubst_assoc (σ₁ σ₂ σ₃ : Subst B F V) :
    compSubst (compSubst σ₁ σ₂) σ₃ = compSubst σ₁ (compSubst σ₂ σ₃) := by
  funext X
  dsimp [compSubst]
  exact (subst_comp σ₂ σ₃ (σ₁ X)).symm

/-- `idSubst` is a left identity for `compSubst`. -/
@[simp]
lemma idSubst_comp (σ : Subst B F V) : compSubst idSubst σ = σ := rfl

/-- `idSubst` is a right identity for `compSubst`. -/
@[simp]
lemma comp_idSubst (σ : Subst B F V) : compSubst σ idSubst = σ := by
  funext X
  exact subst_id (σ X)

/-- Substitution distributes over spine applications. -/
@[simp]
lemma subst_apps (σ : Subst B F V) (h : Term B F V) (ts : List (Term B F V)) :
    (h.apps ts).subst σ = (h.subst σ).apps (ts.map (Term.subst σ)) := by
  induction ts generalizing h with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Substitution distributes over iterated abstractions. -/
@[simp]
lemma subst_lams (σ : Subst B F V) (Γ : List (SimpleType B)) (body : Term B F V) :
    (lams Γ body).subst σ = lams Γ (body.subst σ) := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => simp [ih]

/-- Two substitutions agreeing on `fv(t)` produce identical results on `t`. -/
lemma subst_eq_of_eqOn_fv [DecidableEq V] {σ₁ σ₂ : Subst B F V} {t : Term B F V}
    (h : ∀ X ∈ t.fv, σ₁ X = σ₂ X) : t.subst σ₁ = t.subst σ₂ := by
  induction t with
  | bvar _ | const _ => rfl
  | fvar X => exact h X (Finset.mem_singleton_self X)
  | lam _ body ih => simp [ih h]
  | app t₁ t₂ ih₁ ih₂ =>
    simp only [fv_app, Finset.mem_union] at h
    simp [ih₁ fun X hX ↦ h X (Or.inl hX), ih₂ fun X hX ↦ h X (Or.inr hX)]

/-- Free variables of `t.subst σ` are contained in `⋃_{X ∈ fv(t)} fv(σ X)`. -/
lemma fv_subst_subset [DecidableEq V] (σ : Subst B F V) (t : Term B F V) :
    (t.subst σ).fv ⊆ Finset.biUnion t.fv (fun X ↦ (σ X).fv) := by
  induction t with
  | bvar _ | const _ => simp
  | fvar X => simp
  | lam _ body ih => exact ih
  | app t₁ t₂ ih₁ ih₂ =>
    intro Y hY
    simp only [subst_app, fv_app, Finset.mem_union] at hY
    simp only [fv_app, Finset.mem_biUnion, Finset.mem_union]
    rcases hY with hY | hY
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (ih₁ hY)
      exact ⟨X, Or.inl hX, hYX⟩
    · obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (ih₂ hY)
      exact ⟨X, Or.inr hX, hYX⟩

/-- Single-variable binding `{X ↦ t}`. -/
def singleSubst [DecidableEq V] (X : V) (t : Term B F V) : Subst B F V :=
  fun Y ↦ if Y = X then t else fvar Y

/-- Domain restriction `σ|_{V₀}` mapping variables outside `V₀` to themselves. -/
def restrictSubst [DecidableEq V] (V₀ : Finset V) (σ : Subst B F V) : Subst B F V :=
  fun X ↦ if X ∈ V₀ then σ X else fvar X

/-- A substitution `σ` is well-typed with respect to `sig` if `[] ⊢ σ(X) : sig.varType X` for all
variables `X`. -/
def IsWellTypedSubst (sig : Signature B F V) (σ : Subst B F V) : Prop :=
  ∀ X : V, HasType sig [] (σ X) (sig.varType X)

/-- The identity substitution is well-typed. -/
lemma isWellTypedSubst_id (sig : Signature B F V) : IsWellTypedSubst sig idSubst :=
  fun _ ↦ HasType.fvar

/-- Substitution preserves typing under any well-typed substitution. -/
theorem hasType_subst {sig : Signature B F V} {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ)
    {Γ : List (SimpleType B)} {t : Term B F V} {τ : SimpleType B}
    (ht : HasType sig Γ t τ) : HasType sig Γ (t.subst σ) τ := by
  induction ht with
  | bvar hi => exact HasType.bvar hi
  | fvar => exact (hσ _).weaken (Γ := [])
  | const => exact HasType.const
  | lam _ ih => exact HasType.lam ih
  | app _ _ ih₁ ih₂ => exact HasType.app ih₁ ih₂

/-- Composition of well-typed substitutions is well-typed. -/
lemma IsWellTypedSubst.comp {sig : Signature B F V} {σ₁ σ₂ : Subst B F V}
    (h₁ : IsWellTypedSubst sig σ₁) (h₂ : IsWellTypedSubst sig σ₂) :
    IsWellTypedSubst sig (compSubst σ₁ σ₂) :=
  fun X ↦ hasType_subst h₂ (h₁ X)

/-- Single-variable substitution `{X ↦ t}` is well-typed when `[] ⊢ t : sig.varType X`. -/
lemma IsWellTypedSubst.single [DecidableEq V] {sig : Signature B F V} {X : V} {t : Term B F V}
    (ht : HasType sig [] t (sig.varType X)) : IsWellTypedSubst sig (singleSubst X t) := by
  intro Y
  simp only [singleSubst]
  split_ifs with h
  · subst h; exact ht
  · exact HasType.fvar

/-- Domain restriction of a well-typed substitution is well-typed. -/
lemma IsWellTypedSubst.restrict [DecidableEq V] {sig : Signature B F V} {V₀ : Finset V}
    {σ : Subst B F V} (hσ : IsWellTypedSubst sig σ) :
    IsWellTypedSubst sig (restrictSubst V₀ σ) := by
  intro X
  simp only [restrictSubst]
  split_ifs
  · exact hσ X
  · exact HasType.fvar

/-- Local closure is preserved by substituting locally closed terms. -/
lemma locallyClosedAt_subst {σ : Subst B F V} (hσ : ∀ X, (σ X).LocallyClosed)
    {t : Term B F V} {k : ℕ} (ht : t.LocallyClosedAt k) :
    (t.subst σ).LocallyClosedAt k := by
  induction t generalizing k with
  | bvar i => exact ht
  | fvar X => exact (hσ X).locallyClosedAt k
  | const _ => trivial
  | lam _ body ih => exact ih ht
  | app t₁ t₂ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

/-- Substitution commutes with binder opening when all substituted terms are locally closed. -/
lemma subst_openBVar {σ : Subst B F V} (hσ : ∀ X, (σ X).LocallyClosed)
    (t u : Term B F V) (k : ℕ) :
    (openBVar k u t).subst σ = openBVar k (u.subst σ) (t.subst σ) := by
  induction t generalizing k with
  | bvar i =>
    simp only [subst_bvar, openBVar]
    split_ifs <;> rfl
  | fvar X =>
    exact (openBVar_lc ((hσ X).locallyClosedAt k)).symm
  | const _ => rfl
  | lam _ body ih => simp [openBVar, ih]
  | app t₁ t₂ ih₁ ih₂ => simp [openBVar, ih₁, ih₂]

/-- Finite active domain of a substitution `σ` within candidate support `V₀`. -/
noncomputable def substDom [DecidableEq V] (V₀ : Finset V) (σ : Subst B F V) : Finset V := by
  classical exact V₀.filter (fun X ↦ σ X ≠ fvar X)

/-- Active free variables of a substitution `σ` over support `V₀`: `dom(σ) ∪ fv(ran(σ))`. -/
noncomputable def substFv [DecidableEq V] (V₀ : Finset V) (σ : Subst B F V) : Finset V :=
  substDom V₀ σ ∪ Finset.biUnion (substDom V₀ σ) (fun X ↦ (σ X).fv)

end Term

end Papers.arxiv_2507_13208
