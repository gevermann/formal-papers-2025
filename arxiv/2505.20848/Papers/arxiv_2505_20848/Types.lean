module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Logics.LinearLogic.CLL.Basic

/-!
# CLASS Session Types, Duality, and Classical Linear Logic Correspondence

This module formalizes the session type system of CLASS from Luís Caires,
*Thread and Memory-Safe Programming with CLASS* (`arXiv:2505.20848`), including:

- linear session types (`close`, `wait`, `send`/`pair`, `recv`, labelled `choice` and `offer`),
- base linear value session types (`lint`, `lstring`),
- exponential replicated session types (`!A`, `?A`),
- affine and co-affine modalities (`affine`, `coaffine`),
- shared mutable reference-cell modalities (`state`, `usage`, and taken/locked `stateL`, `usageL`),
- inductive (`rec` / `μ`), co-inductive (`corec` / `ν`), and polymorphic (`∀`, `∃`) types.

## Main definitions

- `Papers.arxiv_2505_20848.BaseTy`: Linear base value types (`lint`, `lstring`).
- `Papers.arxiv_2505_20848.SessTy`: Session types of CLASS.
- `Papers.arxiv_2505_20848.SessTy.dual`: Involutive session type duality `~A`.
- `Papers.arxiv_2505_20848.SessTy.toCLL`: Translation of linear session types to
  `Cslib.Logic.CLL.Proposition`.
- Concrete session types from Sections 1.2–1.10 (`tmenuTy`, `dtmenuTy`, `listTy`, `aIntStreamTy`,
  `cIntStreamTy`, `mintTy`, `hoTy`, `contTy`, `bStateTy`, `barrierTy`, `llistTy`, `nodeTy`,
  `aNodeTy`, `iWalletTy`, `ansTy`, `enqITy`, `deqITy`, `aintTy`, `optTy`, `ptrTy`).

## Main results

- `Papers.arxiv_2505_20848.SessTy.dual_involutive`: Duality is an involution (`~(~A) = A`).
- `Papers.arxiv_2505_20848.SessTy.toCLL_dual`: The CLL translation commutes with duality.
- `Papers.arxiv_2505_20848.tmenuTy_dual`: `dtmenu` is the explicit dual of `tmenu` (§1.2).
- `Papers.arxiv_2505_20848.aIntStreamTy_unfold`: `CIntStream` is the one-step unfolding of
  `AIntStream` (§1.5).
-/

public section

namespace Papers.arxiv_2505_20848

open Cslib.Logic.CLL

/-- Linear base value types used in CLASS (`lint` for integers, `lstring` for strings). -/
inductive BaseTy : Type where
  /-- Linear integer type `lint`. -/
  | lint
  /-- Linear string type `lstring`. -/
  | lstring
deriving DecidableEq, Repr

/-- Session types of the CLASS language (`arXiv:2505.20848`, Sections 1.2–1.10). -/
inductive SessTy : Type where
  /-- Termination producer `close` (CLL `1`). -/
  | close
  /-- Termination consumer `wait` (CLL `⊥`). -/
  | wait
  /-- Base value producer (`lint`, `lstring`). -/
  | base (b : BaseTy)
  /-- Base value consumer (`~lint`, `~lstring`). -/
  | coBase (b : BaseTy)
  /-- Session output / linear pair `send A; B` / `pair A; B` (CLL `A ⊗ B`). -/
  | send (a b : SessTy)
  /-- Session input `recv A; B` (CLL `A ⅋ B`). -/
  | recv (a b : SessTy)
  /-- Internal labelled choice `choice of { | #l_i : A_i }` (CLL `⊕`). -/
  | choice (branches : List (String × SessTy))
  /-- External labelled offer `offer of { | #l_i : A_i }` (CLL `&`). -/
  | offer (branches : List (String × SessTy))
  /-- Replicated server `!A` (CLL `!A`). -/
  | bang (a : SessTy)
  /-- Replicated client `?A` (CLL `?A`). -/
  | quest (a : SessTy)
  /-- Affine (discardable) session `affine A` (`∧ A`). -/
  | affine (a : SessTy)
  /-- Co-affine session `coaffine A` (`∨ A`). -/
  | coaffine (a : SessTy)
  /-- Full reference cell `state A` (`S_● A`). -/
  | state (a : SessTy)
  /-- Reference cell usage handle `usage A` (`U_● A`). -/
  | usage (a : SessTy)
  /-- Empty / locked reference cell `statel A` (`S_∘ A`). -/
  | stateL (a : SessTy)
  /-- Locked reference cell handle awaiting `put`, `usagel A` (`U_∘ A`). -/
  | usageL (a : SessTy)
  /-- Type variable (de Bruijn index). -/
  | tvar (n : ℕ)
  /-- Dual of a type variable (so syntactic duality is involutive on open types). -/
  | tvarDual (n : ℕ)
  /-- Inductive recursive type `type rec` (`μ X. A`). -/
  | mu (body : SessTy)
  /-- Co-inductive recursive type `type corec` (`ν X. A`). -/
  | nu (body : SessTy)
  /-- Universal polymorphic session type `∀ X. A`. -/
  | forallT (body : SessTy)
  /-- Existential polymorphic session type `∃ X. A`. -/
  | existsT (body : SessTy)
deriving Repr

namespace SessTy

/-- Session type duality `~A` (`arXiv:2505.20848`, §1.2). -/
@[expose, simp] def dual : SessTy → SessTy
  | close => wait
  | wait => close
  | base b => coBase b
  | coBase b => base b
  | send a b => recv (dual a) (dual b)
  | recv a b => send (dual a) (dual b)
  | choice bs => offer (dualBranches bs)
  | offer bs => choice (dualBranches bs)
  | bang a => quest (dual a)
  | quest a => bang (dual a)
  | affine a => coaffine (dual a)
  | coaffine a => affine (dual a)
  | state a => usage (dual a)
  | usage a => state (dual a)
  | stateL a => usageL (dual a)
  | usageL a => stateL (dual a)
  | tvar n => tvarDual n
  | tvarDual n => tvar n
  | mu body => nu (dual body)
  | nu body => mu (dual body)
  | forallT body => existsT (dual body)
  | existsT body => forallT (dual body)
where
  /-- Pointwise duality on labeled choice/offer branches. -/
  dualBranches : List (String × SessTy) → List (String × SessTy)
    | [] => []
    | (lbl, ty) :: rest => (lbl, dual ty) :: dualBranches rest

private theorem dual_involutive_aux (a : SessTy) : a.dual.dual = a := by
  induction a using SessTy.rec
      (motive_2 := fun bs ↦ dual.dualBranches (dual.dualBranches bs) = bs)
      (motive_3 := fun p ↦ p.2.dual.dual = p.2) with
  | close | wait | base _ | coBase _ | tvar _ | tvarDual _ => rfl
  | send _ _ iha ihb | recv _ _ iha ihb => simp [dual, iha, ihb]
  | choice _ ihbs | offer _ ihbs => simp [dual, ihbs]
  | bang _ iha | quest _ iha | affine _ iha | coaffine _ iha
  | state _ iha | usage _ iha | stateL _ iha | usageL _ iha
  | mu _ iha | nu _ iha | forallT _ iha | existsT _ iha => simp [dual, iha]
  | nil => rfl
  | cons p rest ihp ihrest =>
    cases p
    simp [dual.dualBranches, ihp, ihrest]
  | mk _ _ ihty => exact ihty

/-- Pointwise branch duality equals `List.map`. -/
@[simp]
theorem dualBranches_eq_map (bs : List (String × SessTy)) :
    dual.dualBranches bs = bs.map (fun p ↦ (p.1, p.2.dual)) := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    cases p
    simp [dual.dualBranches, ih]

/-- Duality on CLASS session types is an involution: `~(~A) = A`. -/
@[simp]
theorem dual_involutive (a : SessTy) : a.dual.dual = a :=
  dual_involutive_aux a

/-- Duality is injective. -/
theorem dual_injective : Function.Injective dual :=
  Function.Involutive.injective dual_involutive

/-- Two session types have equal duals iff they are equal. -/
@[simp]
theorem dual_inj (a b : SessTy) : a.dual = b.dual ↔ a = b :=
  dual_injective.eq_iff

/-- No CLASS session type is self-dual. -/
theorem dual_ne_self (a : SessTy) : a.dual ≠ a := by
  cases a <;> simp [dual]

/-- A session type is disposable (storable in a CLASS reference cell, `main.tex:796, 941`)
when it is either an `affine` type or a `state` reference cell type. -/
inductive IsDisposable : SessTy → Prop where
  /-- Affine types are disposable. -/
  | affine (a : SessTy) : IsDisposable (.affine a)
  /-- Reference cell types are disposable when their payload is recursively disposable. -/
  | state {a : SessTy} : IsDisposable a → IsDisposable (.state a)

/-- Predicate selecting the pure propositional Classical Linear Logic (CLL) fragment of CLASS
session types (without affine, cell, recursive, or polymorphic extensions). -/
inductive IsLinearTy : SessTy → Prop where
  /-- `close` (`1`). -/
  | close : IsLinearTy .close
  /-- `wait` (`⊥`). -/
  | wait : IsLinearTy .wait
  /-- Base value producer. -/
  | base (b : BaseTy) : IsLinearTy (.base b)
  /-- Base value consumer. -/
  | coBase (b : BaseTy) : IsLinearTy (.coBase b)
  /-- Tensor `send`. -/
  | send {a b : SessTy} : IsLinearTy a → IsLinearTy b → IsLinearTy (.send a b)
  /-- Par `recv`. -/
  | recv {a b : SessTy} : IsLinearTy a → IsLinearTy b → IsLinearTy (.recv a b)
  /-- Internal choice `⊕`. -/
  | choice {bs : List (String × SessTy)} :
      (∀ p ∈ bs, IsLinearTy p.2) → IsLinearTy (.choice bs)
  /-- External offer `&`. -/
  | offer {bs : List (String × SessTy)} :
      (∀ p ∈ bs, IsLinearTy p.2) → IsLinearTy (.offer bs)
  /-- Exponential `!`. -/
  | bang {a : SessTy} : IsLinearTy a → IsLinearTy (.bang a)
  /-- Exponential `?`. -/
  | quest {a : SessTy} : IsLinearTy a → IsLinearTy (.quest a)

/-- Duality preserves the pure CLL fragment. -/
theorem IsLinearTy.dual {a : SessTy} (h : IsLinearTy a) : IsLinearTy a.dual := by
  induction h with
  | close => exact .wait
  | wait => exact .close
  | base b => exact .coBase b
  | coBase b => exact .base b
  | send _ _ iha ihb => exact .recv iha ihb
  | recv _ _ iha ihb => exact .send iha ihb
  | choice _ ih =>
    refine .offer ?_
    intro p hp
    rw [SessTy.dualBranches_eq_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ih q hq
  | offer _ ih =>
    refine .choice ?_
    intro p hp
    rw [SessTy.dualBranches_eq_map, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ih q hq
  | bang _ iha => exact .quest iha
  | quest _ iha => exact .bang iha

/-- Translation of CLASS session types into `Cslib.Logic.CLL.Proposition BaseTy`.
On the pure linear fragment (`IsLinearTy`), every connective maps directly to its Girard CLL
counterpart (`close ↦ 1`, `wait ↦ ⊥`, `send ↦ ⊗`, `recv ↦ ⅋`, `choice ↦ ⊕`, `offer ↦ &`,
`bang ↦ !`, `quest ↦ ʔ`). -/
def toCLL : SessTy → Proposition BaseTy
  | close => .one
  | wait => .bot
  | base b => .atom b
  | coBase b => .atomDual b
  | send a b => .tensor (toCLL a) (toCLL b)
  | recv a b => .parr (toCLL a) (toCLL b)
  | choice bs => foldChoice bs
  | offer bs => foldOffer bs
  | bang a => .bang (toCLL a)
  | quest a => .quest (toCLL a)
  | affine a => toCLL a
  | coaffine a => toCLL a
  | state a => toCLL a
  | usage a => toCLL a
  | stateL a => toCLL a
  | usageL a => toCLL a
  | tvar _ => .one
  | tvarDual _ => .bot
  | mu body => toCLL body
  | nu body => toCLL body
  | forallT body => toCLL body
  | existsT body => toCLL body
where
  /-- Right-associated CLL `⊕` fold matching binary `A ⊕ B` on two-branch choices. -/
  foldChoice : List (String × SessTy) → Proposition BaseTy
    | [] => .zero
    | [(_, a)] => toCLL a
    | (_, a) :: rest => .oplus (toCLL a) (foldChoice rest)
  /-- Right-associated CLL `&` fold matching binary `A & B` on two-branch offers. -/
  foldOffer : List (String × SessTy) → Proposition BaseTy
    | [] => .top
    | [(_, a)] => toCLL a
    | (_, a) :: rest => .with (toCLL a) (foldOffer rest)

@[simp]
theorem toCLL_close : toCLL .close = (1 : Proposition BaseTy) := by rfl

@[simp]
theorem toCLL_wait : toCLL .wait = (⊥ : Proposition BaseTy) := by rfl

@[simp]
theorem toCLL_base (b : BaseTy) : toCLL (.base b) = .atom b := by rfl

@[simp]
theorem toCLL_coBase (b : BaseTy) : toCLL (.coBase b) = .atomDual b := by rfl

@[simp]
theorem toCLL_send (a b : SessTy) : toCLL (.send a b) = .tensor (toCLL a) (toCLL b) := by rfl

@[simp]
theorem toCLL_recv (a b : SessTy) : toCLL (.recv a b) = .parr (toCLL a) (toCLL b) := by rfl

@[simp]
theorem toCLL_choice_pair (l₁ l₂ : String) (a b : SessTy) :
    toCLL (.choice [(l₁, a), (l₂, b)]) = .oplus (toCLL a) (toCLL b) := by rfl

@[simp]
theorem toCLL_offer_pair (l₁ l₂ : String) (a b : SessTy) :
    toCLL (.offer [(l₁, a), (l₂, b)]) = .with (toCLL a) (toCLL b) := by rfl

@[simp]
theorem toCLL_bang (a : SessTy) : toCLL (.bang a) = .bang (toCLL a) := by rfl

@[simp]
theorem toCLL_quest (a : SessTy) : toCLL (.quest a) = .quest (toCLL a) := by rfl

/-- Duality on linear CLASS session types commutes with `Cslib.Logic.CLL.Proposition.dual`. -/
theorem toCLL_dual {a : SessTy} (h : IsLinearTy a) :
    toCLL a.dual = (toCLL a).dual := by
  induction h with
  | close | wait | base _ | coBase _ => rfl
  | send _ _ iha ihb =>
    simp only [SessTy.dual, toCLL]
    rw [iha, ihb]
    rfl
  | recv _ _ iha ihb =>
    simp only [SessTy.dual, toCLL]
    rw [iha, ihb]
    rfl
  | choice hbs ih =>
    rename_i bs
    simp only [SessTy.dual, toCLL]
    induction bs with
    | nil => rfl
    | cons p rest ihrest =>
      cases p with
      | mk lbl ty =>
        cases rest with
        | nil =>
          simp only [SessTy.dual.dualBranches, toCLL.foldOffer, toCLL.foldChoice]
          exact ih (lbl, ty) (by simp)
        | cons q rest' =>
          change Proposition.with (toCLL ty.dual)
              (toCLL.foldOffer (SessTy.dual.dualBranches (q :: rest'))) =
            Proposition.with (toCLL ty).dual (toCLL.foldChoice (q :: rest')).dual
          rw [ih (lbl, ty) (by simp)]
          congr 1
          exact ihrest (fun r hr ↦ hbs r (by simp [hr])) (fun r hr ↦ ih r (by simp [hr]))
  | offer hbs ih =>
    rename_i bs
    simp only [SessTy.dual, toCLL]
    induction bs with
    | nil => rfl
    | cons p rest ihrest =>
      cases p with
      | mk lbl ty =>
        cases rest with
        | nil =>
          simp only [SessTy.dual.dualBranches, toCLL.foldOffer, toCLL.foldChoice]
          exact ih (lbl, ty) (by simp)
        | cons q rest' =>
          change Proposition.oplus (toCLL ty.dual)
              (toCLL.foldChoice (SessTy.dual.dualBranches (q :: rest'))) =
            Proposition.oplus (toCLL ty).dual (toCLL.foldOffer (q :: rest')).dual
          rw [ih (lbl, ty) (by simp)]
          congr 1
          exact ihrest (fun r hr ↦ hbs r (by simp [hr])) (fun r hr ↦ ih r (by simp [hr]))
  | bang _ iha =>
    simp only [SessTy.dual, toCLL]
    rw [iha]
    rfl
  | quest _ iha =>
    simp only [SessTy.dual, toCLL]
    rw [iha]
    rfl

/-- Shift free type variables with index `≥ cutoff` by `delta`. -/
@[expose] def shift (cutoff delta : ℕ) : SessTy → SessTy
  | close => close
  | wait => wait
  | base b => base b
  | coBase b => coBase b
  | send a b => send (shift cutoff delta a) (shift cutoff delta b)
  | recv a b => recv (shift cutoff delta a) (shift cutoff delta b)
  | choice bs => choice (shiftBranches cutoff delta bs)
  | offer bs => offer (shiftBranches cutoff delta bs)
  | bang a => bang (shift cutoff delta a)
  | quest a => quest (shift cutoff delta a)
  | affine a => affine (shift cutoff delta a)
  | coaffine a => coaffine (shift cutoff delta a)
  | state a => state (shift cutoff delta a)
  | usage a => usage (shift cutoff delta a)
  | stateL a => stateL (shift cutoff delta a)
  | usageL a => usageL (shift cutoff delta a)
  | tvar n => if n < cutoff then tvar n else tvar (n + delta)
  | tvarDual n => if n < cutoff then tvarDual n else tvarDual (n + delta)
  | mu body => mu (shift (cutoff + 1) delta body)
  | nu body => nu (shift (cutoff + 1) delta body)
  | forallT body => forallT (shift (cutoff + 1) delta body)
  | existsT body => existsT (shift (cutoff + 1) delta body)
where
  /-- Pointwise de Bruijn index shift on labeled choice/offer branches. -/
  shiftBranches (cutoff delta : ℕ) : List (String × SessTy) → List (String × SessTy)
    | [] => []
    | (lbl, ty) :: rest => (lbl, shift cutoff delta ty) :: shiftBranches cutoff delta rest

/-- Substitute `u` for type variable index `k` (and `u.dual` for `tvarDual k`). -/
@[expose] def substTy (k : ℕ) (u : SessTy) : SessTy → SessTy
  | close => close
  | wait => wait
  | base b => base b
  | coBase b => coBase b
  | send a b => send (substTy k u a) (substTy k u b)
  | recv a b => recv (substTy k u a) (substTy k u b)
  | choice bs => choice (substBranches k u bs)
  | offer bs => offer (substBranches k u bs)
  | bang a => bang (substTy k u a)
  | quest a => quest (substTy k u a)
  | affine a => affine (substTy k u a)
  | coaffine a => coaffine (substTy k u a)
  | state a => state (substTy k u a)
  | usage a => usage (substTy k u a)
  | stateL a => stateL (substTy k u a)
  | usageL a => usageL (substTy k u a)
  | tvar n =>
      if n = k then u else if n < k then tvar n else tvar (n - 1)
  | tvarDual n =>
      if n = k then u.dual else if n < k then tvarDual n else tvarDual (n - 1)
  | mu body => mu (substTy (k + 1) (shift 0 1 u) body)
  | nu body => nu (substTy (k + 1) (shift 0 1 u) body)
  | forallT body => forallT (substTy (k + 1) (shift 0 1 u) body)
  | existsT body => existsT (substTy (k + 1) (shift 0 1 u) body)
where
  /-- Pointwise type variable substitution on labeled choice/offer branches. -/
  substBranches (k : ℕ) (u : SessTy) : List (String × SessTy) → List (String × SessTy)
    | [] => []
    | (lbl, ty) :: rest => (lbl, substTy k u ty) :: substBranches k u rest

/-- One-step unfolding of an inductive type `μ X. body` into `body[μ X. body / X]`. -/
@[expose] def unfoldMu (body : SessTy) : SessTy :=
  substTy 0 (.mu body) body

/-- One-step unfolding of a co-inductive type `ν X. body` into `body[ν X. body / X]`. -/
@[expose] def unfoldNu (body : SessTy) : SessTy :=
  substTy 0 (.nu body) body

end SessTy

/-! ### Concrete CLASS Session Types from `arXiv:2505.20848` Sections 1.2–1.10 -/

/-- `lint`: linear integer session type (`main.tex:477`). -/
abbrev lintTy : SessTy := .base .lint

/-- `lstring`: linear string session type (`main.tex:1092`). -/
abbrev lstringTy : SessTy := .base .lstring

/-- `tmenu` (§1.2, `main.tex:485–491`): arithmetic server protocol offering `#Dup` and `#Add`. -/
@[expose] def tmenuTy : SessTy :=
  .offer [
    ("Dup", .recv lintTy.dual (.send lintTy .wait)),
    ("Add", .recv lintTy.dual (.recv lintTy.dual (.send lintTy .wait)))
  ]

/-- `dtmenu` (§1.2, `main.tex:496–502`): explicit dual client protocol for `tmenu`. -/
@[expose] def dtmenuTy : SessTy :=
  .choice [
    ("Dup", .send lintTy (.recv lintTy.dual .close)),
    ("Add", .send lintTy (.send lintTy (.recv lintTy.dual .close)))
  ]

/-- §1.2 (`main.tex:511–512`): `dtmenu` is the explicit dual of `tmenu`. -/
theorem tmenuTy_dual : tmenuTy.dual = dtmenuTy := rfl

/-- §1.2 (`main.tex:511–512`): `tmenu` is the explicit dual of `dtmenu`. -/
theorem dtmenuTy_dual : dtmenuTy.dual = tmenuTy := rfl

/-- `tmenu` belongs to the pure propositional Classical Linear Logic fragment. -/
theorem tmenuTy_isLinear : tmenuTy.IsLinearTy := by
  refine .offer ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .recv (.coBase .lint) (.send (.base .lint) .wait)
  · exact .recv (.coBase .lint) (.recv (.coBase .lint) (.send (.base .lint) .wait))

/-- `toCLL dtmenuTy` equals the CLL dual `(toCLL tmenuTy)⫠`. -/
theorem dtmenuTy_toCLL : dtmenuTy.toCLL = (tmenuTy.toCLL).dual := by
  rw [← tmenuTy_dual, SessTy.toCLL_dual tmenuTy_isLinear]

/-- `List(A)` (§1.4, `main.tex:615–619`): inductive linear list of sessions of type `A`. -/
@[expose] def listTy (a : SessTy) : SessTy :=
  .mu (.choice [
    ("Nil", .close),
    ("Cons", .send (SessTy.shift 0 1 a) (.tvar 0))
  ])

/-- Body of co-recursive integer stream `AIntStream` (§1.5, `main.tex:661–663`). -/
@[expose] def aIntStreamBody : SessTy :=
  .affine (.send (.bang lintTy) (.tvar 0))

/-- `AIntStream` (§1.5, `main.tex:661–663`): co-recursive affine stream of replicated integers. -/
@[expose] def aIntStreamTy : SessTy :=
  .nu aIntStreamBody

/-- `CIntStream` (§1.5, `main.tex:672–674`): one-step unfolding of `AIntStream`. -/
@[expose] def cIntStreamTy : SessTy :=
  .affine (.send (.bang lintTy) aIntStreamTy)

/-- §1.5 (`main.tex:655`): `CIntStream` is the one-step unfolding of `AIntStream`. -/
theorem aIntStreamTy_unfold : SessTy.unfoldNu aIntStreamBody = cIntStreamTy := rfl

/-- `Mint` (§1.6, `main.tex:803`): reference cell storing an affine integer. -/
abbrev mintTy : SessTy := .state (.affine lintTy)

/-- `HO` (§1.6, `main.tex:804`): higher-order hand-over protocol sending a `Mint` cell. -/
abbrev hoTy : SessTy := .send mintTy .wait

/-- `Cont` (§1.7, `main.tex:858`): affine thread continuation awaiting a `close` signal. -/
@[expose] def contTy : SessTy := .affine .wait

/-- `BState` (§1.7, `main.tex:859–860`): barrier state pairing remaining count and waiting list. -/
@[expose] def bStateTy : SessTy := .send (.bang lintTy) (.affine (listTy contTy))

/-- `Barrier` (§1.7, `main.tex:862`): shared reference cell holding an affine `BState`. -/
@[expose] def barrierTy : SessTy := .state (.affine bStateTy)

/-- `LList(A)` (§1.8, `main.tex:979–984`): mutable linked list of cells holding affine nodes. -/
@[expose] def llistTy (a : SessTy) : SessTy :=
  .mu (.state (.affine (.choice [
    ("Nil", .close),
    ("Next", .send (.affine (SessTy.shift 0 1 a)) (.tvar 0))
  ])))

/-- `Node(A)` (§1.8, `main.tex:980–984`): linked-list node unfolded against `LList(A)`. -/
@[expose] def nodeTy (a : SessTy) : SessTy :=
  .choice [
    ("Nil", .close),
    ("Next", .send (.affine a) (llistTy a))
  ]

/-- `ANode(A)` (§1.8, `main.tex:992–994`): affine linked-list node `affine Node(A)`. -/
@[expose] def aNodeTy (a : SessTy) : SessTy := .affine (nodeTy a)

/-- `IWallet(X)` (§1.9, `main.tex:1040–1054`): co-recursive digital-asset wallet interface. -/
@[expose] def iWalletTy (x : SessTy) : SessTy :=
  .nu (.offer [
    ("Count", .send (.bang lintTy) (.tvar 0)),
    ("Add", .recv (SessTy.shift 0 1 x).dual (.tvar 0)),
    ("Get", .choice [
      ("Some", .send (SessTy.shift 0 1 x) (.tvar 0)),
      ("None", .close)
    ])
  ])

/-- `Ans(X)` (§1.9, `main.tex:1049–1054`): response of `#Get` on `IWallet(X)`. -/
@[expose] def ansTy (x : SessTy) : SessTy :=
  .choice [
    ("Some", .send x (iWalletTy x)),
    ("None", .close)
  ]

/-- `Aint` (§1.10, `main.tex:1148–1149`): affine linear integer `affine lint`. -/
@[expose] def aintTy : SessTy := .affine lintTy

/-- `Opt(A)` (§1.10, `main.tex:1151–1156`): affine option session type. -/
@[expose] def optTy (a : SessTy) : SessTy :=
  .affine (.choice [("None", .close), ("Some", a)])

/-- `EnqI` (§1.10, `main.tex:1126–1130`): enqueue interface of the shared mutable queue. -/
@[expose] def enqITy : SessTy :=
  .nu (.offer [
    ("Enq", .recv aintTy.dual (.tvar 0)),
    ("Drop", .wait)
  ])

/-- `DeqI` (§1.10, `main.tex:1134–1138`): dequeue interface of the shared mutable queue. -/
@[expose] def deqITy : SessTy :=
  .nu (.offer [
    ("Deq", .send (optTy aintTy) (.tvar 0)),
    ("Drop", .wait)
  ])

/-- `Ptr` (§1.10, `main.tex:1175–1177`): cell holding a reference to a `Node(lint)` cell. -/
@[expose] def ptrTy : SessTy := .state (llistTy lintTy)

/-- Every cell payload in Sections 1.6–1.10 is disposable (`affine` or `state`). -/
theorem barrier_payload_disposable : SessTy.IsDisposable (.affine bStateTy) :=
  .affine bStateTy

/-- `Mint` cell payload is disposable. -/
theorem mint_payload_disposable : SessTy.IsDisposable (.affine lintTy) :=
  .affine lintTy

/-- `Ptr` cell payload (`state (affine Node(lint))`) is disposable after unfolding `LList`. -/
theorem ptr_payload_unfolded_disposable :
    SessTy.IsDisposable (.state (aNodeTy lintTy)) :=
  .state (.affine (nodeTy lintTy))

end Papers.arxiv_2505_20848
