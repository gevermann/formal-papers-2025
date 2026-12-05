module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Augusto Rizzi Salvadori, "$Δ$-Nets:
   Interaction-Based System for Optimal Parallel $λ$-Reduction", arXiv:2505.20314,
   https://arxiv.org/abs/2505.20314. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LcAt
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
public import Cslib.Foundations.Relation.Defs
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Data.Finset.Basic

import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence
import Cslib.Foundations.Relation.Confluence
import Mathlib.Tactic.Ring

/-!
# Substructure λ-Calculi and Perfect Confluence (`arXiv:2505.20314`)

This module formalizes the four $\lambda$-calculi $\Lambda_L, \Lambda_A, \Lambda_I, \Lambda_K$
($\Sigma = \{L, A, I, K\}$, Section 1 and Section 3 of `arXiv:2505.20314`) on top of
`Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.Term`, together with the abstract
one-step diamond property ("perfect confluence") and equal-length normalization theorem
(Section 1, `main.tex:337-339`).

## Main definitions

- `Calculus`: the four-element index set $\Sigma = \{L, A, I, K\}$.
- `countBVar`: counts occurrences of de Bruijn index `k` in a locally nameless term.
- `IsCalculusTerm`, `InLambda`, `LambdaTerm`: membership in $\Lambda_S$ for $S \in \Sigma$.
- `BetaNormal`, `BetaNormalizing`: $\beta$-normal forms and normalizability for `Term.FullBeta`.
- `PerfectConfluent`: irreflexive one-step diamond property (`main.tex:337`).

## Main results

- `inLambda_L_iff_A_and_I`, `inLambda_L_imp_A`, `inLambda_L_imp_I`, `inLambda_A_imp_K`,
  `inLambda_I_imp_K`: the Figure 1 erasure/sharing inclusion diamond (`main.tex:201-245`).
- `inLambda_of_fullBeta`, `inLambda_of_fullBeta_steps`: closure of $\Lambda_S$ under
  $\beta$-reduction for every $S \in \Sigma$ (`main.tex:857`).
- `confluent_fullBeta_on`, `churchRosser_fullBeta_on`: confluence and Church-Rosser of
  $\beta$-reduction on $\Lambda_S$.
- `terminating_fullBeta_affine`, `betaNormalizing_of_inLambda_A`,
  `betaNormalizing_of_inLambda_L`: strong normalization of $\Lambda_A$ and $\Lambda_L$.
- `omegaTerm_not_normalizable`: non-normalization of $(\lambda x.\, x\, x)(\lambda y.\, y\, y)$
  in $\Lambda_I \subseteq \Lambda_K$ (`main.tex:352`).
- `PerfectConfluent.to_confluent`, `PerfectConfluent.to_churchRosser`,
  `PerfectConfluent.uniform_normalization`: every normalizing sequence in a perfectly confluent
  relation reaches the same normal form in the exact same number of steps (`main.tex:338`).
-/

public section

namespace Papers.arxiv_2505_20314

open Cslib
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-- The four-element index set $\Sigma = \{L, A, I, K\}$ of substructure $\lambda$-calculi and
corresponding $\Delta$-Nets subsystems (`main.tex:460`). -/
inductive Calculus : Type
  /-- Linear calculus $\lambda L$ / $\Delta L$-Nets (every bound variable occurs once). -/
  | L
  /-- Affine calculus $\lambda A$ / $\Delta A$-Nets (every bound variable occurs at most once). -/
  | A
  /-- Relevant calculus $\lambda I$ / $\Delta I$-Nets (bound variables occur at least once). -/
  | I
  /-- Full calculus $\lambda K$ / $\Delta K$-Nets (bound variables occur arbitrarily often). -/
  | K
  deriving DecidableEq, Repr

/-- Opening at index `0` coincides with `Term.openRec 0`. -/
theorem term_open_eq_openRec {Var : Type u} (e u : Term Var) : e ^ u = e⟦0 ↝ u⟧ := rfl

/-- Opening a bound variable at index `k`. -/
theorem term_openRec_bvar {Var : Type u} (k i : ℕ) (u : Term Var) :
    (Term.bvar i : Term Var)⟦k ↝ u⟧ = if k = i then u else Term.bvar i := rfl

/-- Opening a free variable at index `k`. -/
theorem term_openRec_fvar {Var : Type u} (k : ℕ) (x : Var) (u : Term Var) :
    (Term.fvar x)⟦k ↝ u⟧ = Term.fvar x := rfl

/-- Opening an application at index `k`. -/
theorem term_openRec_app {Var : Type u} (k : ℕ) (l r u : Term Var) :
    (Term.app l r)⟦k ↝ u⟧ = Term.app (l⟦k ↝ u⟧) (r⟦k ↝ u⟧) := rfl

/-- Opening an abstraction at index `k`. -/
theorem term_openRec_abs {Var : Type u} (k : ℕ) (body u : Term Var) :
    (Term.abs body)⟦k ↝ u⟧ = Term.abs (body⟦k + 1 ↝ u⟧) := rfl

/-- Free variables of a bound variable. -/
theorem term_fv_bvar {Var : Type u} [DecidableEq Var] (i : ℕ) :
    (Term.bvar i : Term Var).fv = ∅ := rfl

/-- Free variables of a free variable. -/
theorem term_fv_fvar {Var : Type u} [DecidableEq Var] (x : Var) :
    (Term.fvar x).fv = {x} := rfl

/-- Free variables of an application. -/
theorem term_fv_app {Var : Type u} [DecidableEq Var] (l r : Term Var) :
    (Term.app l r).fv = l.fv ∪ r.fv := rfl

/-- Free variables of an abstraction. -/
theorem term_fv_abs {Var : Type u} [DecidableEq Var] (body : Term Var) :
    (Term.abs body).fv = body.fv := rfl

/-- Local closure at level `k` for a bound variable. -/
theorem term_lcAt_bvar {Var : Type u} (k i : ℕ) :
    Term.LcAt k (Term.bvar i : Term Var) = decide (i < k) := rfl

/-- Local closure at level `k` for a free variable. -/
theorem term_lcAt_fvar {Var : Type u} (k : ℕ) (x : Var) :
    Term.LcAt k (Term.fvar x) = true := rfl

/-- Local closure at level `k` for an application. -/
theorem term_lcAt_app {Var : Type u} (k : ℕ) (l r : Term Var) :
    Term.LcAt k (Term.app l r) = (Term.LcAt k l && Term.LcAt k r) := rfl

/-- Local closure at level `k` for an abstraction. -/
theorem term_lcAt_abs {Var : Type u} (k : ℕ) (body : Term Var) :
    Term.LcAt k (Term.abs body) = Term.LcAt (k + 1) body := rfl

/-- Multiplicity constraint on bound-variable occurrences for each calculus $S \in \Sigma$. -/
@[expose] def SatisfiesKind : Calculus → ℕ → Prop
  | .L, n => n = 1
  | .A, n => n ≤ 1
  | .I, n => 1 ≤ n
  | .K, _ => True

/-- Multiplicity constraint for $\lambda L$. -/
@[simp] theorem satisfiesKind_L (n : ℕ) : SatisfiesKind .L n ↔ n = 1 := Iff.rfl

/-- Multiplicity constraint for $\lambda A$. -/
@[simp] theorem satisfiesKind_A (n : ℕ) : SatisfiesKind .A n ↔ n ≤ 1 := Iff.rfl

/-- Multiplicity constraint for $\lambda I$. -/
@[simp] theorem satisfiesKind_I (n : ℕ) : SatisfiesKind .I n ↔ 1 ≤ n := Iff.rfl

/-- Multiplicity constraint for $\lambda K$. -/
@[simp] theorem satisfiesKind_K (n : ℕ) : SatisfiesKind .K n ↔ True := Iff.rfl

instance instDecidableSatisfiesKind (S : Calculus) (n : ℕ) : Decidable (SatisfiesKind S n) := by
  cases S <;> unfold SatisfiesKind <;> infer_instance

/-- Counts occurrences of de Bruijn bound-variable index `k` in a locally nameless term. -/
@[expose] def countBVar {Var : Type u} (k : ℕ) : Term Var → ℕ
  | .bvar i => if i = k then 1 else 0
  | .fvar _ => 0
  | .app l r => countBVar k l + countBVar k r
  | .abs body => countBVar (k + 1) body

@[simp] theorem countBVar_bvar {Var : Type u} (k i : ℕ) :
    countBVar k (Term.bvar i : Term Var) = if i = k then 1 else 0 := rfl

@[simp] theorem countBVar_fvar {Var : Type u} (k : ℕ) (x : Var) :
    countBVar k (Term.fvar x) = 0 := rfl

@[simp] theorem countBVar_app {Var : Type u} (k : ℕ) (l r : Term Var) :
    countBVar k (Term.app l r) = countBVar k l + countBVar k r := rfl

@[simp] theorem countBVar_abs {Var : Type u} (k : ℕ) (body : Term Var) :
    countBVar k (Term.abs body) = countBVar (k + 1) body := rfl

/-- Structural syntactic predicate asserting that every abstraction in `t` obeys the
bound-variable occurrence rule of calculus `S`. -/
@[expose] def IsCalculusTerm {Var : Type u} (S : Calculus) : Term Var → Prop
  | .bvar _ => True
  | .fvar _ => True
  | .app l r => IsCalculusTerm S l ∧ IsCalculusTerm S r
  | .abs body => SatisfiesKind S (countBVar 0 body) ∧ IsCalculusTerm S body

instance instDecidableIsCalculusTerm {Var : Type u} (S : Calculus) :
    (t : Term Var) → Decidable (IsCalculusTerm S t)
  | .bvar _ => isTrue trivial
  | .fvar _ => isTrue trivial
  | .app l r =>
    @instDecidableAnd _ _ (instDecidableIsCalculusTerm S l) (instDecidableIsCalculusTerm S r)
  | .abs body =>
    @instDecidableAnd _ _ (instDecidableSatisfiesKind S _) (instDecidableIsCalculusTerm S body)

@[simp] theorem isCalculusTerm_bvar {Var : Type u} (S : Calculus) (i : ℕ) :
    IsCalculusTerm S (Term.bvar i : Term Var) := trivial

@[simp] theorem isCalculusTerm_fvar {Var : Type u} (S : Calculus) (x : Var) :
    IsCalculusTerm S (Term.fvar x) := trivial

theorem isCalculusTerm_app_iff {Var : Type u} (S : Calculus) (l r : Term Var) :
    IsCalculusTerm S (Term.app l r) ↔ IsCalculusTerm S l ∧ IsCalculusTerm S r := Iff.rfl

theorem isCalculusTerm_abs_iff {Var : Type u} (S : Calculus) (body : Term Var) :
    IsCalculusTerm S (Term.abs body) ↔
      SatisfiesKind S (countBVar 0 body) ∧ IsCalculusTerm S body := Iff.rfl

/-- Membership of a locally nameless term in $\Lambda_S$: locally closed and obeying the
occurrence discipline of calculus `S`. -/
@[expose] def InLambda {Var : Type u} (S : Calculus) (t : Term Var) : Prop :=
  t.LC ∧ IsCalculusTerm S t

/-- Bundled element of the $\lambda S$-calculus $\Lambda_S$. -/
@[ext] structure LambdaTerm (S : Calculus) (Var : Type u) where
  /-- Underlying locally nameless $\lambda$-term. -/
  term : Term Var
  /-- Proof that `term` is locally closed. -/
  lc : term.LC
  /-- Proof that every abstraction in `term` obeys the occurrence discipline of `S`. -/
  kind : IsCalculusTerm S term

/-- Reconstruct `InLambda S` from a bundled `LambdaTerm`. -/
theorem LambdaTerm.inLambda {S : Calculus} {Var : Type u} (t : LambdaTerm S Var) :
    InLambda S t.term :=
  ⟨t.lc, t.kind⟩

/-- Construct a `LambdaTerm` from an `InLambda` proof. -/
@[expose] def LambdaTerm.ofInLambda {S : Calculus} {Var : Type u} {t : Term Var}
    (h : InLambda S t) : LambdaTerm S Var :=
  ⟨t, h.1, h.2⟩

/-- Underlying term of `LambdaTerm.ofInLambda`. -/
@[simp] theorem LambdaTerm.ofInLambda_term {S : Calculus} {Var : Type u} {t : Term Var}
    (h : InLambda S t) : (LambdaTerm.ofInLambda h).term = t := rfl

/-- Full $\beta$-normal form predicate on locally nameless terms. -/
@[expose] def BetaNormal {Var : Type u} (t : Term Var) : Prop :=
  Relation.Normal (Term.FullBeta (Var := Var)) t

/-- Full $\beta$-normalizability predicate on locally nameless terms. -/
@[expose] def BetaNormalizing {Var : Type u} (t : Term Var) : Prop :=
  Relation.Normalizable (Term.FullBeta (Var := Var)) t

/-- Syntactic size (node count) of a $\lambda$-term, used to prove termination of $\lambda A$
and $\lambda L$. -/
@[expose] def termSize {Var : Type u} : Term Var → ℕ
  | .bvar _ => 1
  | .fvar _ => 1
  | .app l r => termSize l + termSize r + 1
  | .abs body => termSize body + 1

theorem termSize_pos {Var : Type u} (t : Term Var) : 0 < termSize t := by
  cases t <;> simp [termSize]

/-- Decidable syntactic check for whether a term contains a $\beta$-redex `(abs _) _`. -/
@[expose] def hasRedex {Var : Type u} : Term Var → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .abs body => hasRedex body
  | .app (.abs _) _ => true
  | .app l r => hasRedex l || hasRedex r

/-- `hasRedex` on a bound variable. -/
@[simp] theorem hasRedex_bvar {Var : Type u} (i : ℕ) :
    hasRedex (Term.bvar i : Term Var) = false := rfl

/-- `hasRedex` on a free variable. -/
@[simp] theorem hasRedex_fvar {Var : Type u} (x : Var) :
    hasRedex (Term.fvar x) = false := rfl

/-- `hasRedex` on an abstraction. -/
@[simp] theorem hasRedex_abs {Var : Type u} (body : Term Var) :
    hasRedex (Term.abs body) = hasRedex body := rfl

/-- `hasRedex` on a $\beta$-redex application. -/
@[simp] theorem hasRedex_app_abs {Var : Type u} (body arg : Term Var) :
    hasRedex (Term.app (Term.abs body) arg) = true := rfl

/-- `hasRedex` on an application whose head is a bound variable. -/
@[simp] theorem hasRedex_app_bvar {Var : Type u} (i : ℕ) (arg : Term Var) :
    hasRedex (Term.app (Term.bvar i) arg) = hasRedex arg := rfl

/-- `hasRedex` on an application whose head is a free variable. -/
@[simp] theorem hasRedex_app_fvar {Var : Type u} (x : Var) (arg : Term Var) :
    hasRedex (Term.app (Term.fvar x) arg) = hasRedex arg := rfl

/-- `hasRedex` on an application whose head is an application. -/
@[simp] theorem hasRedex_app_app {Var : Type u} (l₁ l₂ arg : Term Var) :
    hasRedex (Term.app (Term.app l₁ l₂) arg) = (hasRedex (Term.app l₁ l₂) || hasRedex arg) := rfl

private theorem hasRedex_openRec_fvar {Var : Type u} (M : Term Var) (x : Var) (k : ℕ) :
    hasRedex (M⟦k ↝ Term.fvar x⟧) = hasRedex M := by
  induction M generalizing k with
  | bvar i =>
    simp only [Term.openRec_bvar]
    split_ifs <;> rfl
  | fvar _ => rfl
  | abs body ih => exact ih (k + 1)
  | app l r ihl ihr =>
    cases l with
    | bvar i =>
      simp only [Term.openRec_app, Term.openRec_bvar]
      split_ifs <;> simp [hasRedex, ihr k]
    | fvar _ => simp [Term.openRec_app, Term.openRec_fvar, hasRedex, ihr k]
    | abs _ => simp [Term.openRec_app, Term.openRec_abs, hasRedex]
    | app l₁ l₂ =>
      have hl := ihl k
      have hr := ihr k
      simp only [Term.openRec_app, hasRedex] at hl ⊢
      rw [hl, hr]

private theorem hasRedex_of_fullBeta {Var : Type u} [HasFresh Var] {M M' : Term Var}
    (hstep : M ⭢βᶠ M') : hasRedex M = true := by
  induction hstep with
  | base hb => cases hb; rfl
  | @appL Z _ _ _ _ ih =>
    cases Z <;> simp [hasRedex, ih]
  | @appR Z M _ _ _ ih =>
    cases M with
    | abs _ => rfl
    | bvar _ | fvar _ => simp [hasRedex] at ih
    | app _ _ => simp [hasRedex, ih]
  | @abs body _ L _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists L
    have h := ih x hx
    rw [term_open_eq_openRec, hasRedex_openRec_fvar] at h
    exact h

private theorem exists_fullBeta_of_hasRedex {Var : Type u} [HasFresh Var] {M : Term Var}
    (hlc : M.LC) (hr : hasRedex M = true) : ∃ M', M ⭢βᶠ M' := by
  classical
  induction hlc with
  | fvar _ => simp [hasRedex] at hr
  | @abs L body _ ih =>
    obtain ⟨x, hx⟩ := fresh_exists (L ∪ body.fv)
    simp only [Finset.mem_union, not_or] at hx
    have hrx : hasRedex (body ^ Term.fvar x) = true := by
      rw [term_open_eq_openRec, hasRedex_openRec_fvar]
      exact hr
    obtain ⟨body', hstep⟩ := ih x hx.1 hrx
    refine ⟨(body'⟦0 ↜ x⟧).abs, ?_⟩
    have hcl := Term.FullBeta.step_abs_close (x := x) hstep
    rw [term_open_eq_openRec, ← Term.open_close x body 0 hx.2] at hcl
    exact hcl
  | @app l r hlcl hlcr ihl ihr =>
    cases l with
    | abs body =>
      exact ⟨body ^ r, Term.Xi.base (Term.Beta.beta hlcl hlcr)⟩
    | bvar _ | fvar _ | app _ _ =>
      simp only [hasRedex, Bool.or_eq_true] at hr
      rcases hr with hrl | hrr
      · obtain ⟨l', hl'⟩ := ihl hrl
        exact ⟨Term.app l' r, Term.Xi.appR hlcr hl'⟩
      · obtain ⟨r', hr'⟩ := ihr hrr
        exact ⟨Term.app _ r', Term.Xi.appL hlcl hr'⟩

/-- A locally closed term is $\beta$-normal iff it contains no syntactic $\beta$-redex. -/
theorem betaNormal_iff_hasRedex_false {Var : Type u} [HasFresh Var] {M : Term Var}
    (hlc : M.LC) : BetaNormal M ↔ hasRedex M = false := by
  constructor
  · intro hn
    cases h : hasRedex M
    · rfl
    · obtain ⟨M', hstep⟩ := exists_fullBeta_of_hasRedex hlc h
      exact absurd ⟨M', hstep⟩ hn
  · intro h ⟨M', hstep⟩
    have ht := hasRedex_of_fullBeta hstep
    rw [h] at ht
    cases ht

section CalculusHierarchy

variable {Var : Type u}

/-- Every $\lambda L$-term is a $\lambda A$-term (`fig:calculi`). -/
theorem inLambda_L_imp_A {t : Term Var} (h : InLambda .L t) : InLambda .A t := by
  refine ⟨h.1, ?_⟩
  have hgo : ∀ u : Term Var, IsCalculusTerm .L u → IsCalculusTerm .A u := by
    intro u
    induction u with
    | bvar _ | fvar _ => intro _; trivial
    | app l r ihl ihr => exact fun ⟨hl, hr⟩ ↦ ⟨ihl hl, ihr hr⟩
    | abs b ih => exact fun ⟨hc, hb⟩ ↦ ⟨le_of_eq hc, ih hb⟩
  exact hgo t h.2

/-- Every $\lambda L$-term is a $\lambda I$-term (`fig:calculi`). -/
theorem inLambda_L_imp_I {t : Term Var} (h : InLambda .L t) : InLambda .I t := by
  refine ⟨h.1, ?_⟩
  have hgo : ∀ u : Term Var, IsCalculusTerm .L u → IsCalculusTerm .I u := by
    intro u
    induction u with
    | bvar _ | fvar _ => intro _; trivial
    | app l r ihl ihr => exact fun ⟨hl, hr⟩ ↦ ⟨ihl hl, ihr hr⟩
    | abs b ih => exact fun ⟨hc, hb⟩ ↦ ⟨le_of_eq hc.symm, ih hb⟩
  exact hgo t h.2

/-- Every $\lambda A$-term is a $\lambda K$-term (`fig:calculi`). -/
theorem inLambda_A_imp_K {t : Term Var} (h : InLambda .A t) : InLambda .K t := by
  refine ⟨h.1, ?_⟩
  have hgo : ∀ u : Term Var, IsCalculusTerm .K u := by
    intro u
    induction u with
    | bvar _ | fvar _ => trivial
    | app l r ihl ihr => exact ⟨ihl, ihr⟩
    | abs b ih => exact ⟨trivial, ih⟩
  exact hgo t

/-- Every $\lambda I$-term is a $\lambda K$-term (`fig:calculi`). -/
theorem inLambda_I_imp_K {t : Term Var} (h : InLambda .I t) : InLambda .K t := by
  refine ⟨h.1, ?_⟩
  have hgo : ∀ u : Term Var, IsCalculusTerm .K u := by
    intro u
    induction u with
    | bvar _ | fvar _ => trivial
    | app l r ihl ihr => exact ⟨ihl, ihr⟩
    | abs b ih => exact ⟨trivial, ih⟩
  exact hgo t

/-- Every $\lambda L$-term belongs to every calculus $\Lambda_S$ ($S \in \Sigma$). -/
theorem inLambda_L_imp {S : Calculus} {t : Term Var} (h : InLambda .L t) : InLambda S t := by
  cases S with
  | L => exact h
  | A => exact inLambda_L_imp_A h
  | I => exact inLambda_L_imp_I h
  | K => exact inLambda_A_imp_K (inLambda_L_imp_A h)

/-- The linear $\lambda$-calculus is the exact intersection of the affine and relevant calculi:
$\Lambda_L = \Lambda_A \cap \Lambda_I$ (`main.tex:193-201`, `fig:calculi`). -/
theorem inLambda_L_iff_A_and_I (t : Term Var) :
    InLambda .L t ↔ InLambda .A t ∧ InLambda .I t := by
  constructor
  · intro h; exact ⟨inLambda_L_imp_A h, inLambda_L_imp_I h⟩
  · rintro ⟨⟨hlc, hA⟩, ⟨hlc2, hI⟩⟩
    refine ⟨hlc, ?_⟩
    clear hlc hlc2
    induction t with
    | bvar _ | fvar _ => trivial
    | app l r ihl ihr => exact ⟨ihl hA.1 hI.1, ihr hA.2 hI.2⟩
    | abs b ih =>
      refine ⟨?_, ih hA.2 hI.2⟩
      have h1 : countBVar 0 b ≤ 1 := hA.1
      have h2 : 1 ≤ countBVar 0 b := hI.1
      change countBVar 0 b = 1
      omega

end CalculusHierarchy

section BetaClosure

variable {Var : Type u}

private theorem countBVar_eq_zero_of_lcAt {t : Term Var} {k m : ℕ}
    (hlc : Term.LcAt m t = true) (hkm : m ≤ k) : countBVar k t = 0 := by
  induction t generalizing k m with
  | bvar i =>
    simp only [term_lcAt_bvar, decide_eq_true_eq] at hlc
    simp only [countBVar_bvar]
    have hne : i ≠ k := by omega
    simp [hne]
  | fvar _ => rfl
  | app l r ihl ihr =>
    simp only [term_lcAt_app, Bool.and_eq_true] at hlc
    simp only [countBVar_app, ihl hlc.1 hkm, ihr hlc.2 hkm]
  | abs body ih =>
    simp only [term_lcAt_abs] at hlc
    exact ih hlc (by omega)

/-- A locally closed term contains no dangling bound variables at any de Bruijn index. -/
theorem countBVar_eq_zero_of_lc [HasFresh Var] {t : Term Var} (hlc : t.LC) (k : ℕ) :
    countBVar k t = 0 :=
  countBVar_eq_zero_of_lcAt ((Term.lcAt_iff_LC t).2 hlc) (Nat.zero_le k)

/-- Opening index `i` with a locally closed term `N` leaves `countBVar j` equal to
`countBVar j M` (for `j < i`) or `countBVar j M + countBVar i M * 0` (wait: `N` has no `bvar`s!).
In particular, opening index `i` with a locally closed term `N` leaves `countBVar j` unchanged
for every `j ≠ i`, and sets `countBVar i` to `0`. -/
theorem countBVar_openRec_of_lc [HasFresh Var] {M N : Term Var} (hN : N.LC) (i j : ℕ) :
    countBVar j (M⟦i ↝ N⟧) = if i = j then 0 else countBVar j M := by
  induction M generalizing i j with
  | bvar idx =>
    simp only [Term.openRec_bvar]
    by_cases h1 : i = idx
    · subst h1
      simp only [↓reduceIte, countBVar_eq_zero_of_lc hN]
      by_cases h2 : i = j
      · simp [h2]
      · simp [h2]
    · simp only [h1, ↓reduceIte, countBVar_bvar]
      by_cases h2 : i = j
      · subst h2
        have hne : idx ≠ i := fun h ↦ h1 h.symm
        simp [hne]
      · simp [h2]
  | fvar _ =>
    simp [Term.openRec_fvar]
  | app l r ihl ihr =>
    simp only [Term.openRec_app, countBVar_app, ihl, ihr]
    split_ifs <;> omega
  | abs body ih =>
    simp only [Term.openRec_abs, countBVar_abs]
    rw [ih (i + 1) (j + 1)]
    by_cases h : i = j
    · subst h; simp
    · have h' : i + 1 ≠ j + 1 := by omega
      simp [h]

/-- Closing `fvar x` to `bvar k` increases `countBVar k` by the number of occurrences of `fvar x`
and leaves `countBVar j` unchanged for `j ≠ k`. -/
private def countFVar [DecidableEq Var] (x : Var) : Term Var → ℕ
  | .bvar _ => 0
  | .fvar y => if x = y then 1 else 0
  | .app l r => countFVar x l + countFVar x r
  | .abs body => countFVar x body

private theorem countFVar_openRec_fvar [DecidableEq Var] {M : Term Var} {x : Var} {k : ℕ}
    (hx : x ∉ M.fv) :
    countFVar x (M⟦k ↝ Term.fvar x⟧) = countBVar k M := by
  induction M generalizing k with
  | bvar i =>
    simp only [Term.openRec_bvar, countBVar_bvar]
    by_cases h : k = i
    · subst h; simp [countFVar]
    · have h' : i ≠ k := fun heq ↦ h heq.symm
      simp [h, h', countFVar]
  | fvar y =>
    simp only [term_fv_fvar, Finset.mem_singleton] at hx
    have hxy : x ≠ y := hx
    simp [Term.openRec_fvar, countFVar, hxy]
  | app l r ihl ihr =>
    simp only [term_fv_app, Finset.mem_union, not_or] at hx
    simp only [Term.openRec_app, countFVar, countBVar_app, ihl hx.1, ihr hx.2]
  | abs body ih =>
    simp only [term_fv_abs] at hx
    simp only [Term.openRec_abs, countFVar, countBVar_abs, ih hx]

private theorem countFVar_openRec_of_lc [DecidableEq Var]
    {M N : Term Var} (x : Var) (k : ℕ) :
    countFVar x (M⟦k ↝ N⟧) = countFVar x M + countBVar k M * countFVar x N := by
  induction M generalizing k with
  | bvar i =>
    simp only [Term.openRec_bvar, countFVar, countBVar_bvar]
    by_cases h : k = i
    · subst h; simp
    · have h' : i ≠ k := fun heq ↦ h heq.symm
      simp [h, h', countFVar]
  | fvar y =>
    simp [Term.openRec_fvar]
  | app l r ihl ihr =>
    simp only [Term.openRec_app, countFVar, countBVar_app, ihl, ihr]
    ring
  | abs body ih =>
    simp only [Term.openRec_abs, countFVar, countBVar_abs, ih]

private theorem countBVar_openRec_fvar_ne {M : Term Var} {x : Var} {i j : ℕ} (hij : i ≠ j) :
    countBVar j (M⟦i ↝ Term.fvar x⟧) = countBVar j M := by
  induction M generalizing i j with
  | bvar idx =>
    simp only [Term.openRec_bvar]
    split_ifs with h1
    · subst h1; simp [hij]
    · rfl
  | fvar _ => simp [Term.openRec_fvar]
  | app l r ihl ihr =>
    simp only [Term.openRec_app, countBVar_app, ihl hij, ihr hij]
  | abs body ih =>
    simp only [Term.openRec_abs, countBVar_abs]
    exact ih (by omega)

/-- Opening a term with a locally closed term preserves `IsCalculusTerm S`. -/
theorem isCalculusTerm_openRec [HasFresh Var] {S : Calculus} {M N : Term Var}
    (hM : IsCalculusTerm S M) (hN : IsCalculusTerm S N) (hNlc : N.LC) (k : ℕ) :
    IsCalculusTerm S (M⟦k ↝ N⟧) := by
  induction M generalizing k with
  | bvar i =>
    simp only [Term.openRec_bvar]
    split_ifs
    · exact hN
    · trivial
  | fvar _ => trivial
  | app l r ihl ihr =>
    exact ⟨ihl hM.1 k, ihr hM.2 k⟩
  | abs body ih =>
    simp only [Term.openRec_abs, isCalculusTerm_abs_iff]
    refine ⟨?_, ih hM.2 (k + 1)⟩
    have hcnt := countBVar_openRec_of_lc (M := body) hNlc (k + 1) 0
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hne, ↓reduceIte] at hcnt
    rw [hcnt]
    exact hM.1

private theorem isCalculusTerm_of_openRec_fvar {S : Calculus} {M : Term Var} {x : Var} {k : ℕ}
    (h : IsCalculusTerm S (M⟦k ↝ Term.fvar x⟧)) : IsCalculusTerm S M := by
  induction M generalizing k with
  | bvar _ | fvar _ => trivial
  | app l r ihl ihr =>
    simp only [Term.openRec_app, isCalculusTerm_app_iff] at h
    exact ⟨ihl h.1, ihr h.2⟩
  | abs body ih =>
    simp only [Term.openRec_abs, isCalculusTerm_abs_iff] at h
    refine ⟨?_, ih h.2⟩
    have hcnt := countBVar_openRec_fvar_ne (M := body) (x := x) (i := k + 1) (j := 0)
      (Nat.succ_ne_zero k)
    rw [← hcnt]
    exact h.1

/-- Single-step full $\beta$-reduction preserves `countFVar x` according to calculus `S`:
linear preserves equality, affine does not increase, relevant does not decrease. -/
private theorem countFVar_fullBeta [DecidableEq Var] [HasFresh Var] {S : Calculus}
    {M M' : Term Var} (hM : IsCalculusTerm S M) (hstep : M ⭢βᶠ M') (x : Var) :
    (S = .L → countFVar x M' = countFVar x M) ∧
    (S = .A → countFVar x M' ≤ countFVar x M) ∧
    (S = .I → countFVar x M ≤ countFVar x M') := by
  induction hstep with
  | base hbeta =>
    cases hbeta with
    | @beta body arg hlcAbs hlcArg =>
      simp only [isCalculusTerm_app_iff, isCalculusTerm_abs_iff] at hM
      have hcnt : countFVar x (body ^ arg) =
          countFVar x body + countBVar 0 body * countFVar x arg :=
        countFVar_openRec_of_lc x 0
      have hsrc : countFVar x (Term.app body.abs arg) = countFVar x body + countFVar x arg := rfl
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        have hb : countBVar 0 body = 1 := hM.1.1
        rw [hcnt, hsrc, hb, one_mul]
      · rintro rfl
        have hb : countBVar 0 body ≤ 1 := hM.1.1
        rw [hcnt, hsrc]
        have hmul : countBVar 0 body * countFVar x arg ≤ countFVar x arg := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h0 | h1
          · simp [h0]
          · simp [h1]
        omega
      · rintro rfl
        have hb : 1 ≤ countBVar 0 body := hM.1.1
        rw [hcnt, hsrc]
        have hmul : countFVar x arg ≤ countBVar 0 body * countFVar x arg :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
  | appL _ hstep ih =>
    have ⟨hL, hA, hI⟩ := ih hM.2
    refine ⟨fun h ↦ by simp [countFVar, hL h], fun h ↦ by simp [countFVar]; have := hA h; omega,
      fun h ↦ by simp [countFVar]; have := hI h; omega⟩
  | appR _ hstep ih =>
    have ⟨hL, hA, hI⟩ := ih hM.1
    refine ⟨fun h ↦ by simp [countFVar, hL h], fun h ↦ by simp [countFVar]; have := hA h; omega,
      fun h ↦ by simp [countFVar]; have := hI h; omega⟩
  | @abs body body' L _ ih =>
    obtain ⟨y, hy⟩ := fresh_exists (L ∪ {x} ∪ body.fv ∪ body'.fv)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    obtain ⟨⟨⟨hyL, hyx⟩, hyb⟩, hyb'⟩ := hy
    have hopen : IsCalculusTerm S (body ^ Term.fvar y) :=
      isCalculusTerm_openRec hM.2 (by trivial) (Term.LC.fvar y) 0
    have ⟨hL, hA, hI⟩ := ih y hyL hopen
    have hne : x ≠ y := fun h ↦ hyx h.symm
    have hfy : countFVar x (Term.fvar y) = 0 := by simp [countFVar, hne]
    have hb1 : countFVar x (body ^ Term.fvar y) = countFVar x body := by
      rw [term_open_eq_openRec, countFVar_openRec_of_lc, hfy, mul_zero, add_zero]
    have hb2 : countFVar x (body' ^ Term.fvar y) = countFVar x body' := by
      rw [term_open_eq_openRec, countFVar_openRec_of_lc, hfy, mul_zero, add_zero]
    refine ⟨fun h ↦ by simpa [countFVar, hb1, hb2] using hL h,
      fun h ↦ by simpa [countFVar, hb1, hb2] using hA h,
      fun h ↦ by simpa [countFVar, hb1, hb2] using hI h⟩

/-- Every $\lambda S$-calculus ($S \in \{L, A, I, K\}$) is closed under single-step full
$\beta$-reduction (`main.tex:857`). -/
theorem inLambda_of_fullBeta [HasFresh Var] {S : Calculus}
    {M M' : Term Var} (hM : InLambda S M) (hstep : M ⭢βᶠ M') : InLambda S M' := by
  classical
  refine ⟨Term.FullBeta.step_lc_r hstep, ?_⟩
  have hkind : IsCalculusTerm S M := hM.2
  clear hM
  induction hstep with
  | base hbeta =>
    cases hbeta with
    | @beta body arg _ hlcArg =>
      exact isCalculusTerm_openRec hkind.1.2 hkind.2 hlcArg 0
  | appL _ _ ih => exact ⟨hkind.1, ih hkind.2⟩
  | appR _ _ ih => exact ⟨ih hkind.1, hkind.2⟩
  | @abs body body' L hsub ih =>
    obtain ⟨y, hy⟩ := fresh_exists (L ∪ body.fv ∪ body'.fv)
    simp only [Finset.mem_union, not_or] at hy
    obtain ⟨⟨hyL, hyb⟩, hyb'⟩ := hy
    have hopen : IsCalculusTerm S (body ^ Term.fvar y) :=
      isCalculusTerm_openRec hkind.2 (by trivial) (Term.LC.fvar y) 0
    have hopen' : IsCalculusTerm S (body' ^ Term.fvar y) := ih y hyL hopen
    have hbody' : IsCalculusTerm S body' := isCalculusTerm_of_openRec_fvar hopen'
    refine ⟨?_, hbody'⟩
    have ⟨hL, hA, hI⟩ := countFVar_fullBeta hopen (hsub y hyL) y
    have hc1 : countFVar y (body ^ Term.fvar y) = countBVar 0 body :=
      countFVar_openRec_fvar hyb
    have hc2 : countFVar y (body' ^ Term.fvar y) = countBVar 0 body' :=
      countFVar_openRec_fvar hyb'
    cases S with
    | L =>
      change countBVar 0 body' = 1
      have h1 : countBVar 0 body = 1 := hkind.1
      have h2 := hL rfl
      omega
    | A =>
      change countBVar 0 body' ≤ 1
      have h1 : countBVar 0 body ≤ 1 := hkind.1
      have h2 := hA rfl
      omega
    | I =>
      change 1 ≤ countBVar 0 body'
      have h1 : 1 ≤ countBVar 0 body := hkind.1
      have h2 := hI rfl
      omega
    | K => trivial

/-- Every $\lambda S$-calculus ($S \in \{L, A, I, K\}$) is closed under multi-step full
$\beta$-reduction (`main.tex:857`). -/
theorem inLambda_of_fullBeta_steps [HasFresh Var] {S : Calculus}
    {M M' : Term Var} (hM : InLambda S M) (hsteps : M ↠βᶠ M') : InLambda S M' := by
  induction hsteps with
  | refl => exact hM
  | tail _ hstep ih => exact inLambda_of_fullBeta ih hstep

/-- Full $\beta$-reduction restricted to `LambdaTerm S Var`. -/
def LambdaStep {S : Calculus} {Var : Type u} (t₁ t₂ : LambdaTerm S Var) : Prop :=
  t₁.term ⭢βᶠ t₂.term

/-- Full $\beta$-reduction on $\Lambda_S$ is confluent for every $S \in \Sigma$. -/
theorem confluent_lambdaStep [HasFresh Var] (S : Calculus) :
    Relation.Confluent (LambdaStep (S := S) (Var := Var)) := by
  classical
  have hlift : ∀ {a b : LambdaTerm S Var},
      Relation.ReflTransGen (LambdaStep (S := S)) a b → a.term ↠βᶠ b.term := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs
  have hdown : ∀ {a : LambdaTerm S Var} {u : Term Var},
      a.term ↠βᶠ u → ∃ b : LambdaTerm S Var, b.term = u ∧
        Relation.ReflTransGen (LambdaStep (S := S)) a b := by
    intro a u h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      have hy : InLambda S y := inLambda_of_fullBeta b.inLambda hxy
      exact ⟨LambdaTerm.ofInLambda hy, rfl, Relation.ReflTransGen.tail hab hxy⟩
  intro x y z hxy hxz
  obtain ⟨w, hyw, hzw⟩ := Term.confluent_fullBeta (hlift hxy) (hlift hxz)
  obtain ⟨wy, hwy_eq, hwy⟩ := hdown hyw
  obtain ⟨wz, hwz_eq, hwz⟩ := hdown hzw
  have heq : wy = wz := by
    ext; rw [hwy_eq, hwz_eq]
  subst heq
  exact ⟨wy, hwy, hwz⟩

/-- Full $\beta$-reduction on $\Lambda_S$ is Church-Rosser for every $S \in \Sigma$. -/
theorem churchRosser_lambdaStep [HasFresh Var] (S : Calculus) :
    Relation.ChurchRosser (LambdaStep (S := S) (Var := Var)) :=
  (Relation.confluent_iff_churchRosser).1 (confluent_lambdaStep S)

end BetaClosure

section AffineTermination

variable {Var : Type u}

private theorem termSize_openRec_le (M N : Term Var) (k : ℕ) :
    termSize (M⟦k ↝ N⟧) ≤ termSize M + countBVar k M * termSize N := by
  induction M generalizing k with
  | bvar i =>
    by_cases h : k = i
    · subst h; simp [Term.openRec_bvar, termSize]
    · have h' : i ≠ k := fun heq ↦ h heq.symm
      simp [Term.openRec_bvar, h, h', termSize]
  | fvar _ => simp [Term.openRec_fvar, termSize]
  | app l r ihl ihr =>
    simp only [Term.openRec_app, termSize, countBVar_app]
    have hl := ihl k; have hr := ihr k
    rw [Nat.add_mul]
    omega
  | abs body ih =>
    simp only [Term.openRec_abs, termSize, countBVar_abs]
    have hb := ih (k + 1)
    omega

private theorem termSize_openRec_fvar (M : Term Var) (x : Var) (k : ℕ) :
    termSize (M⟦k ↝ Term.fvar x⟧) = termSize M := by
  induction M generalizing k with
  | bvar i =>
    simp only [Term.openRec_bvar]
    split_ifs <;> rfl
  | fvar _ => rfl
  | app l r ihl ihr => simp [Term.openRec_app, termSize, ihl, ihr]
  | abs body ih => simp [Term.openRec_abs, termSize, ih]

/-- Every single full $\beta$-step on an affine $\lambda A$-term strictly decreases `termSize`. -/
theorem termSize_lt_of_fullBeta_affine [HasFresh Var] {M M' : Term Var}
    (hA : IsCalculusTerm .A M) (hstep : M ⭢βᶠ M') : termSize M' < termSize M := by
  induction hstep with
  | base hbeta =>
    cases hbeta with
    | @beta body arg _ _ =>
      have hcnt : countBVar 0 body ≤ 1 := hA.1.1
      have hle := termSize_openRec_le body arg 0
      have hmul : countBVar 0 body * termSize arg ≤ termSize arg := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcnt with h0 | h1
        · simp [h0]
        · simp [h1]
      change termSize (body⟦0 ↝ arg⟧) < termSize body + 1 + termSize arg + 1
      omega
  | appL _ _ ih =>
    have h := ih hA.2
    simp only [termSize]; omega
  | appR _ _ ih =>
    have h := ih hA.1
    simp only [termSize]; omega
  | @abs body body' L _ ih =>
    obtain ⟨y, hy⟩ := fresh_exists L
    have hopen : IsCalculusTerm .A (body ^ Term.fvar y) :=
      isCalculusTerm_openRec hA.2 (by trivial) (Term.LC.fvar y) 0
    have h := ih y hy hopen
    simp only [term_open_eq_openRec, termSize_openRec_fvar] at h
    simp only [termSize]; omega

/-- $\beta$-reduction on $\Lambda_A$ is strongly normalizing (terminating). -/
theorem terminating_lambdaStep_A [HasFresh Var] :
    Relation.Terminating (LambdaStep (S := .A) (Var := Var)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun t : LambdaTerm .A Var ↦ termSize t.term)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro a b hab
  exact termSize_lt_of_fullBeta_affine b.kind hab

/-- $\beta$-reduction on $\Lambda_L$ is strongly normalizing (terminating). -/
theorem terminating_lambdaStep_L [HasFresh Var] :
    Relation.Terminating (LambdaStep (S := .L) (Var := Var)) := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun t : LambdaTerm .L Var ↦ termSize t.term)) ?_
    (InvImage.wf _ wellFounded_lt)
  intro a b hab
  exact termSize_lt_of_fullBeta_affine (inLambda_L_imp_A b.inLambda).2 hab

/-- Every affine $\lambda A$-term is $\beta$-normalizing (reaches a unique $\beta$-normal form
in $\Lambda_A$). -/
theorem existsUnique_betaNormal_A [HasFresh Var] (t : LambdaTerm .A Var) :
    ∃! n : LambdaTerm .A Var, t.term ↠βᶠ n.term ∧ BetaNormal n.term := by
  classical
  have huniq := (Relation.Terminating.confluent_iff_forall_unique_normal
    (terminating_lambdaStep_A (Var := Var))).1 (confluent_lambdaStep .A) t
  obtain ⟨n, ⟨hsteps, hnorm⟩, honly⟩ := huniq
  have hlift : ∀ {a b : LambdaTerm .A Var},
      Relation.ReflTransGen (LambdaStep (S := .A)) a b → a.term ↠βᶠ b.term := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs
  have hdown : ∀ {a : LambdaTerm .A Var} {u : Term Var},
      a.term ↠βᶠ u → ∃ b : LambdaTerm .A Var, b.term = u ∧
        Relation.ReflTransGen (LambdaStep (S := .A)) a b := by
    intro a u h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      exact ⟨LambdaTerm.ofInLambda (inLambda_of_fullBeta b.inLambda hxy), rfl,
        Relation.ReflTransGen.tail hab hxy⟩
  have hbn : BetaNormal n.term := by
    rintro ⟨u, hstep⟩
    exact hnorm ⟨LambdaTerm.ofInLambda (inLambda_of_fullBeta n.inLambda hstep), hstep⟩
  refine ⟨n, ⟨hlift hsteps, hbn⟩, ?_⟩
  rintro m ⟨hm_steps, hm_norm⟩
  obtain ⟨m', hm'_eq, htm'⟩ := hdown hm_steps
  have hmeq : m' = m := by ext; exact hm'_eq
  subst hmeq
  exact honly m' ⟨htm', fun ⟨z, hz⟩ ↦ hm_norm ⟨z.term, hz⟩⟩

/-- Every linear $\lambda L$-term reaches a unique $\beta$-normal form in $\Lambda_L$. -/
theorem existsUnique_betaNormal_L [HasFresh Var] (t : LambdaTerm .L Var) :
    ∃! n : LambdaTerm .L Var, t.term ↠βᶠ n.term ∧ BetaNormal n.term := by
  classical
  have huniq := (Relation.Terminating.confluent_iff_forall_unique_normal
    (terminating_lambdaStep_L (Var := Var))).1 (confluent_lambdaStep .L) t
  obtain ⟨n, ⟨hsteps, hnorm⟩, honly⟩ := huniq
  have hlift : ∀ {a b : LambdaTerm .L Var},
      Relation.ReflTransGen (LambdaStep (S := .L)) a b → a.term ↠βᶠ b.term := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs
  have hdown : ∀ {a : LambdaTerm .L Var} {u : Term Var},
      a.term ↠βᶠ u → ∃ b : LambdaTerm .L Var, b.term = u ∧
        Relation.ReflTransGen (LambdaStep (S := .L)) a b := by
    intro a u h
    induction h with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b, rfl, hab⟩ := ih
      exact ⟨LambdaTerm.ofInLambda (inLambda_of_fullBeta b.inLambda hxy), rfl,
        Relation.ReflTransGen.tail hab hxy⟩
  have hbn : BetaNormal n.term := by
    rintro ⟨u, hstep⟩
    exact hnorm ⟨LambdaTerm.ofInLambda (inLambda_of_fullBeta n.inLambda hstep), hstep⟩
  refine ⟨n, ⟨hlift hsteps, hbn⟩, ?_⟩
  rintro m ⟨hm_steps, hm_norm⟩
  obtain ⟨m', hm'_eq, htm'⟩ := hdown hm_steps
  have hmeq : m' = m := by ext; exact hm'_eq
  subst hmeq
  exact honly m' ⟨htm', fun ⟨z, hz⟩ ↦ hm_norm ⟨z.term, hz⟩⟩

end AffineTermination

section CanonicalWitnessTerms

variable {Var : Type u}

/-- The identity term $\lambda x.\, x \in \Lambda_L$. -/
@[expose] def idTerm : Term Var := Term.abs (Term.bvar 0)

/-- The self-application term $\omega = \lambda x.\, x\, x \in \Lambda_I \setminus \Lambda_A$. -/
@[expose] def selfAppTerm : Term Var := Term.abs (Term.app (Term.bvar 0) (Term.bvar 0))

/-- The diverging term $\Omega = (\lambda x.\, x\, x)(\lambda y.\, y\, y) \in \Lambda_I$
(`main.tex:352, 361`). -/
@[expose] def omegaTerm : Term Var := Term.app selfAppTerm selfAppTerm

/-- The linear $\beta$-redex $(\lambda x.\, x)(\lambda y.\, y) \in \Lambda_L$. -/
@[expose] def linearRedexTerm : Term Var := Term.app idTerm idTerm

/-- The constant combinator $K = \lambda x.\, \lambda y.\, x \in \Lambda_A \setminus \Lambda_I$. -/
@[expose] def kCombTerm : Term Var := Term.abs (Term.abs (Term.bvar 1))

/-- The non-affine, non-relevant term $\lambda x.\, \lambda y.\, x\, x \in \Lambda_K \setminus
(\Lambda_A \cup \Lambda_I)$. -/
@[expose] def pureKTerm : Term Var := Term.abs (Term.abs (Term.app (Term.bvar 1) (Term.bvar 1)))

/-- Expansion of `idTerm`. -/
theorem idTerm_eq : (idTerm : Term Var) = Term.abs (Term.bvar 0) := rfl

/-- Expansion of `selfAppTerm`. -/
theorem selfAppTerm_eq :
    (selfAppTerm : Term Var) = Term.abs (Term.app (Term.bvar 0) (Term.bvar 0)) := rfl

/-- Expansion of `omegaTerm`. -/
theorem omegaTerm_eq : (omegaTerm : Term Var) = Term.app selfAppTerm selfAppTerm := rfl

/-- Expansion of `linearRedexTerm`. -/
theorem linearRedexTerm_eq : (linearRedexTerm : Term Var) = Term.app idTerm idTerm := rfl

theorem idTerm_inLambda_L [HasFresh Var] : InLambda .L (idTerm (Var := Var)) := by
  refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
  simp [idTerm, IsCalculusTerm, SatisfiesKind]

theorem linearRedexTerm_inLambda_L [HasFresh Var] :
    InLambda .L (linearRedexTerm (Var := Var)) := by
  refine ⟨Term.LC.app (idTerm_inLambda_L (Var := Var)).1 (idTerm_inLambda_L (Var := Var)).1, ?_⟩
  exact ⟨(idTerm_inLambda_L (Var := Var)).2, (idTerm_inLambda_L (Var := Var)).2⟩

theorem linearRedexTerm_beta_step [HasFresh Var] :
    (linearRedexTerm (Var := Var)) ⭢βᶠ idTerm := by
  have h : Term.Beta (Term.app (Term.abs (Term.bvar 0)) (idTerm (Var := Var)))
      ((Term.bvar 0) ^ (idTerm (Var := Var))) :=
    Term.Beta.beta (idTerm_inLambda_L (Var := Var)).1 (idTerm_inLambda_L (Var := Var)).1
  simpa [linearRedexTerm, idTerm, term_open_eq_openRec, Term.openRec_bvar] using Term.Xi.base h

theorem linearRedexTerm_not_betaNormal [HasFresh Var] :
    ¬ BetaNormal (linearRedexTerm (Var := Var)) :=
  fun h ↦ h ⟨idTerm, linearRedexTerm_beta_step⟩

theorem selfAppTerm_inLambda_I [HasFresh Var] : InLambda .I (selfAppTerm (Var := Var)) := by
  refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
  simp [selfAppTerm, IsCalculusTerm, SatisfiesKind]

theorem selfAppTerm_not_inLambda_A : ¬ InLambda .A (selfAppTerm (Var := Var)) := by
  intro h
  have hc : countBVar 0 (Term.app (Term.bvar 0 : Term Var) (Term.bvar 0)) ≤ 1 := h.2.1
  simp at hc

theorem kCombTerm_inLambda_A [HasFresh Var] : InLambda .A (kCombTerm (Var := Var)) := by
  refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
  simp [kCombTerm, IsCalculusTerm, SatisfiesKind]

theorem kCombTerm_not_inLambda_I : ¬ InLambda .I (kCombTerm (Var := Var)) := by
  intro h
  have hc : 1 ≤ countBVar 0 (Term.bvar 1 : Term Var) := h.2.2.1
  simp at hc

theorem pureKTerm_inLambda_K [HasFresh Var] : InLambda .K (pureKTerm (Var := Var)) := by
  refine ⟨(Term.lcAt_iff_LC _).1 rfl, ?_⟩
  simp [pureKTerm, IsCalculusTerm, SatisfiesKind]

theorem pureKTerm_not_inLambda_A : ¬ InLambda .A (pureKTerm (Var := Var)) := by
  intro h
  have hc : countBVar 0 (Term.abs (Term.app (Term.bvar 1 : Term Var) (Term.bvar 1))) ≤ 1 := h.2.1
  simp at hc

theorem pureKTerm_not_inLambda_I : ¬ InLambda .I (pureKTerm (Var := Var)) := by
  intro h
  have hc : 1 ≤ countBVar 0 (Term.app (Term.bvar 1 : Term Var) (Term.bvar 1)) := h.2.2.1
  simp at hc

theorem omegaTerm_inLambda_I [HasFresh Var] : InLambda .I (omegaTerm (Var := Var)) :=
  ⟨Term.LC.app (selfAppTerm_inLambda_I (Var := Var)).1 (selfAppTerm_inLambda_I (Var := Var)).1,
    ⟨(selfAppTerm_inLambda_I (Var := Var)).2, (selfAppTerm_inLambda_I (Var := Var)).2⟩⟩

/-- $\Omega = (\lambda x.\, x\, x)(\lambda y.\, y\, y)$ reduces to itself in one $\beta$-step. -/
theorem omegaTerm_step_self [HasFresh Var] : (omegaTerm (Var := Var)) ⭢βᶠ omegaTerm := by
  have h : Term.Beta (Term.app (selfAppTerm (Var := Var)) (selfAppTerm (Var := Var)))
      ((Term.app (Term.bvar 0) (Term.bvar 0)) ^ (selfAppTerm (Var := Var))) :=
    Term.Beta.beta (selfAppTerm_inLambda_I (Var := Var)).1 (selfAppTerm_inLambda_I (Var := Var)).1
  simpa [omegaTerm, selfAppTerm, term_open_eq_openRec, Term.openRec_app, Term.openRec_bvar] using
    Term.Xi.base h

private theorem fvar_not_fullBeta {x : Var} {u : Term Var} (h : (Term.fvar x) ⭢βᶠ u) : False := by
  cases h with
  | base hb => cases hb

private theorem selfAppTerm_normal [HasFresh Var] : BetaNormal (selfAppTerm (Var := Var)) := by
  rintro ⟨u, hstep⟩
  cases hstep with
  | base hb => cases hb
  | @abs _ body' L hsub =>
    obtain ⟨x, hx⟩ := fresh_exists L
    have hs : Term.app (Term.fvar x) (Term.fvar x) ⭢βᶠ (body' ^ Term.fvar x) := by
      simpa [term_open_eq_openRec, Term.openRec_app, Term.openRec_bvar] using hsub x hx
    generalize hrhs : (body' ^ Term.fvar x) = rhs at hs
    cases hs with
    | base hb => cases hb
    | appL _ hr => exact fvar_not_fullBeta hr
    | appR _ hl => exact fvar_not_fullBeta hl

private theorem omegaTerm_step_eq [HasFresh Var] {u : Term Var}
    (hstep : (omegaTerm (Var := Var)) ⭢βᶠ u) : u = omegaTerm := by
  cases hstep with
  | base hb =>
    cases hb
    rfl
  | appL _ hr => exact absurd ⟨_, hr⟩ selfAppTerm_normal
  | appR _ hl => exact absurd ⟨_, hl⟩ selfAppTerm_normal

private theorem omegaTerm_steps_eq [HasFresh Var] {u : Term Var}
    (hsteps : (omegaTerm (Var := Var)) ↠βᶠ u) : u = omegaTerm := by
  induction hsteps with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact omegaTerm_step_eq hstep

/-- $\Omega = (\lambda x.\, x\, x)(\lambda y.\, y\, y) \in \Lambda_I \subseteq \Lambda_K$
is non-normalizing (`main.tex:352`). -/
theorem omegaTerm_not_normalizable [HasFresh Var] :
    ¬ BetaNormalizing (omegaTerm (Var := Var)) := by
  rintro ⟨n, hsteps, hnorm⟩
  have heq : n = omegaTerm := omegaTerm_steps_eq hsteps
  subst heq
  exact hnorm ⟨omegaTerm, omegaTerm_step_self⟩

end CanonicalWitnessTerms

section PerfectConfluence

variable {α : Type*} {r : α → α → Prop}

/-- The one-step diamond property ("perfect confluence", `main.tex:337`): any two distinct
one-step reductions from `x` reconverge in a single step. -/
@[expose] def PerfectConfluent (r : α → α → Prop) : Prop :=
  ∀ ⦃x y z : α⦄, r x y → r x z → y = z ∨ ∃ w, r y w ∧ r z w

/-- Perfect confluence implies `Relation.StronglyConfluent`. -/
theorem PerfectConfluent.to_stronglyConfluent (h : PerfectConfluent r) :
    Relation.StronglyConfluent r := by
  intro x y z hxy hxz
  rcases h hxy hxz with rfl | ⟨w, hyw, hzw⟩
  · exact ⟨y, Relation.ReflGen.refl, Relation.ReflTransGen.refl⟩
  · exact ⟨w, Relation.ReflGen.single hyw, Relation.ReflTransGen.single hzw⟩

/-- Perfect confluence implies confluence (`Relation.Confluent`). -/
theorem PerfectConfluent.to_confluent (h : PerfectConfluent r) : Relation.Confluent r :=
  Relation.StronglyConfluent.to_confluent h.to_stronglyConfluent

/-- Perfect confluence implies the Church-Rosser property (`Relation.ChurchRosser`). -/
theorem PerfectConfluent.to_churchRosser (h : PerfectConfluent r) : Relation.ChurchRosser r :=
  (Relation.confluent_iff_churchRosser).1 h.to_confluent

/-- Step-preservation lemma for perfect confluence: if `x` reaches normal form `u` in `m` steps
and `r x y`, then `m = k + 1` and `y` reaches `u` in `k` steps. -/
theorem PerfectConfluent.step_towards_normal (hp : PerfectConfluent r) :
    ∀ {m : ℕ} {x u y : α}, Relation.RelatesInSteps r x u m → Relation.Normal r u → r x y →
      ∃ k, m = k + 1 ∧ Relation.RelatesInSteps r y u k := by
  intro m
  induction m with
  | zero =>
    intro x u y hxu hu hxy
    have hxeq : x = u := hxu.zero
    subst hxeq
    exact absurd ⟨y, hxy⟩ hu
  | succ k ih =>
    intro x u y hxu hu hxy
    obtain ⟨x₁, hxx₁, hx₁u⟩ := hxu.succ'
    rcases hp hxx₁ hxy with rfl | ⟨w, hx₁w, hyw⟩
    · exact ⟨k, rfl, hx₁u⟩
    · obtain ⟨k', hk', hwu⟩ := ih hx₁u hu hx₁w
      refine ⟨k, rfl, ?_⟩
      rw [hk']
      exact Relation.RelatesInSteps.head y w u k' hyw hwu

/-- Uniform step-count bound: if `x` reaches normal form `u` in `m` steps and `x` steps to `y`
in `k` steps, then `k ≤ m` and `y` reaches `u` in `m - k` steps. -/
theorem PerfectConfluent.relatesInSteps_towards_normal (hp : PerfectConfluent r)
    {x u y : α} {m k : ℕ} (hxu : Relation.RelatesInSteps r x u m)
    (hu : Relation.Normal r u) (hxy : Relation.RelatesInSteps r x y k) :
    k ≤ m ∧ Relation.RelatesInSteps r y u (m - k) := by
  induction hxy generalizing m with
  | refl => exact ⟨Nat.zero_le m, by simpa using hxu⟩
  | @tail a b n hab hbc ih =>
    obtain ⟨hle, hau⟩ := ih hxu
    obtain ⟨j, hj, hbu⟩ := hp.step_towards_normal hau hu hbc
    refine ⟨by omega, ?_⟩
    have hsub : m - (n + 1) = j := by omega
    rw [hsub]
    exact hbu

/-- Equal-length normalization (`main.tex:338`): in a perfectly confluent system, every
normalizing reduction sequence from `x` produces the same normal form in the exact same number
of steps. -/
theorem PerfectConfluent.uniform_normalization (hp : PerfectConfluent r)
    {x u v : α} {m n : ℕ} (hxu : Relation.RelatesInSteps r x u m)
    (hxv : Relation.RelatesInSteps r x v n) (hu : Relation.Normal r u)
    (hv : Relation.Normal r v) : u = v ∧ m = n := by
  obtain ⟨hnm, hvu⟩ := hp.relatesInSteps_towards_normal hxu hu hxv
  obtain ⟨hmn, huv⟩ := hp.relatesInSteps_towards_normal hxv hv hxu
  have hEq : m = n := le_antisymm hmn hnm
  rw [hEq, Nat.sub_self] at hvu
  exact ⟨hvu.zero.symm, hEq⟩

end PerfectConfluence

end Papers.arxiv_2505_20314
