module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# `ForNo`, its Operational Semantics, and Reversibility

This module formalizes Section 2 (`forno.tex`) and equation (3) of Section 4
(`fornoCorrect_possibileNuovaVersione.tex:25-28`) of Matteo Palazzo and Luca Roversi,
*"Towards a Characterization of Two-way Bijections in a Reversible Computational Model"*
(`arXiv:2506.03382`).

## Main definitions

- `Papers.arxiv_2506_03382.Stack`, `Store`, `State`, `State.IsSound`, `pushOp`, `popOp`:
  stacks of natural numbers, register stores, error-counter states, and mutually inverse stack
  `push`/`pop` operations.
- `Papers.arxiv_2506_03382.RawTerm`, `BodyList`: mutual BNF grammar $\mathcal{T}$ and $C$
  (`forno.tex:4-25`).
- `Papers.arxiv_2506_03382.RawTerm.IsSafe`, `RawTerm.IsTermGrammar`,
  `RawTerm.ProvisoReadOnlyLead`, `RawTerm.NormalRespects`, `RawTerm.IsForNo`: syntactic constraints
  defining `ForNo` (`forno.tex:39-42`).
- `Papers.arxiv_2506_03382.Eval`, `EvalLoop`, `eval`, `evalLoop`, `RawTerm.inv`: deductive
  big-step operational semantics (`Fig. 1`), equivalent total structural evaluator, and syntactic
  term inversion $-T$ (`Fig. 2`).

## Main results

- `Papers.arxiv_2506_03382.popOp_pushOp`, `pushOp_popOp`, `pop_zero_on_two_elements`,
  `pop_zero_on_one_element`: invertibility of `pushOp` and `popOp` and equations (1)–(2) of
  `forno.tex:137-140`.
- `Papers.arxiv_2506_03382.not_isForNo_exponentialRuledOutTerm`: equation (3) of
  `fornoCorrect_possibileNuovaVersione.tex:26` is excluded from `ForNo`.
- `Papers.arxiv_2506_03382.eval_iff`, `eval_readOnly`, `eval_frame`, `RawTerm.isForNo_inv_iff`,
  `reversibility_eval`, `eval_seq_inv`, `eval_inv_seq`: totality, determinism, read-only and frame
  invariance, syntactic closure of `ForNo` under $-(\cdot)$, and full operational reversibility of
  `ForNo` (`forno.tex:159-160`).
-/

public section

open Function

namespace Papers.arxiv_2506_03382

/-! ## 1. Stacks, Stores, States, and Reversible `push`/`pop` (`forno.tex:63-72, 125-148`) -/

/-- A stack in $\mathcal{S}$ is a finite list of natural numbers whose head is the stack top. -/
abbrev Stack : Type := List ℕ

/-- A store $\phi \in \Phi$ assigns a stack of natural numbers to every register in `Reg`. -/
abbrev Store (Reg : Type*) : Type _ := Reg → Stack

/-- The empty store $\varnothing$ mapping every register to `[]`. -/
@[expose]
def emptyStore {Reg : Type*} : Store Reg := fun _ ↦ []

@[simp]
theorem emptyStore_apply {Reg : Type*} (x : Reg) : (emptyStore : Store Reg) x = [] := by
  rfl

/-- An operational state $\omega = (\phi, c) \in \Omega$ pairs a store with an error counter
$c \in \mathbb{N}$. -/
abbrev State (Reg : Type*) : Type _ := Store Reg × ℕ

/-- A state $(\phi, c)$ is *sound* when its error counter is $0$ (`forno.tex:147`). -/
@[expose]
def State.IsSound {Reg : Type*} (ω : State Reg) : Prop :=
  ω.2 = 0

/-- Characterization of sound states via zero error counter. -/
theorem State.isSound_iff {Reg : Type*} {ω : State Reg} : ω.IsSound ↔ ω.2 = 0 := by
  rfl

@[simp]
theorem State.isSound_mk_zero {Reg : Type*} (φ : Store Reg) : State.IsSound (φ, 0) := by
  simp [State.IsSound]

/-- Reversible stack push $\mathrm{push}_n : \mathcal{S} \times \mathbb{N} \to \mathcal{S} \times
\mathbb{N}$. On sound states ($c = 0$) it pushes $n$ onto $s$; on error states ($c + 1$) it undoes
a failed $\mathrm{pop}_n$ when the top of $s$ is not $n$ and fixes $(n :: t, c + 1)$. -/
@[expose]
def pushOp (n : ℕ) : Stack × ℕ → Stack × ℕ
  | (s, 0) => (n :: s, 0)
  | (s, c + 1) => if s.head? = some n then (s, c + 1) else (s, c)

/-- Reversible stack pop $\mathrm{pop}_n : \mathcal{S} \times \mathbb{N} \to \mathcal{S} \times
\mathbb{N}$. On sound states ($c = 0$) it pops $n$ when $n$ is on top of $s$ and increments the
error counter to $1$ otherwise (`forno.tex:135-146`). -/
@[expose]
def popOp (n : ℕ) : Stack × ℕ → Stack × ℕ
  | (m :: s, 0) => if m = n then (s, 0) else (m :: s, 1)
  | ([], 0) => ([], 1)
  | (s, c + 1) => if s.head? = some n then (s, c + 1) else (s, c + 2)

@[simp]
theorem pushOp_zero (n : ℕ) (s : Stack) : pushOp n (s, 0) = (n :: s, 0) := by
  rfl

@[simp]
theorem popOp_cons_self_zero (n : ℕ) (s : Stack) : popOp n (n :: s, 0) = (s, 0) := by
  simp [popOp]

/-- On a sound state whose stack top `m` differs from `n`, `popOp n` increments the counter to `1`.
-/
theorem popOp_cons_ne_zero {n m : ℕ} (h : m ≠ n) (s : Stack) :
    popOp n (m :: s, 0) = (m :: s, 1) := by
  simp [popOp, h]

@[simp]
theorem popOp_nil_zero (n : ℕ) : popOp n ([], 0) = ([], 1) := by
  rfl

/-- Behavior of `pushOp n` on non-sound states (`c + 1`). -/
theorem pushOp_succ (n : ℕ) (s : Stack) (c : ℕ) :
    pushOp n (s, c + 1) = if s.head? = some n then (s, c + 1) else (s, c) :=
  rfl

/-- Behavior of `popOp n` on non-sound states (`c + 1`). -/
theorem popOp_succ (n : ℕ) (s : Stack) (c : ℕ) :
    popOp n (s, c + 1) = if s.head? = some n then (s, c + 1) else (s, c + 2) := by
  cases s <;> rfl

/-- `popOp n` is a left inverse of `pushOp n` on all of $\mathcal{S} \times \mathbb{N}$
(`forno.tex:133`, Footnote 2). -/
@[simp]
theorem popOp_pushOp (n : ℕ) (sc : Stack × ℕ) : popOp n (pushOp n sc) = sc := by
  rcases sc with ⟨s, _ | c⟩
  · simp [pushOp, popOp]
  · rcases s with _ | ⟨m, t⟩
    · cases c <;> simp [pushOp, popOp]
    · by_cases h : m = n
      · subst h
        simp [pushOp, popOp]
      · cases c <;> simp [pushOp, popOp, h]

/-- `pushOp n` is a left inverse of `popOp n` on all of $\mathcal{S} \times \mathbb{N}$
(`forno.tex:133`, Footnote 2). -/
@[simp]
theorem pushOp_popOp (n : ℕ) (sc : Stack × ℕ) : pushOp n (popOp n sc) = sc := by
  rcases sc with ⟨s, _ | c⟩
  · rcases s with _ | ⟨m, t⟩
    · simp [popOp, pushOp]
    · by_cases h : m = n
      · subst h
        simp [popOp, pushOp]
      · simp [popOp, pushOp, h]
  · rcases s with _ | ⟨m, t⟩
    · simp [popOp, pushOp]
    · by_cases h : m = n
      · subst h
        simp [popOp, pushOp]
      · simp [popOp, pushOp, h]

/-- Bundled bijection $(\mathcal{S} \times \mathbb{N}) \simeq (\mathcal{S} \times \mathbb{N})$
induced by `pushOp n` and `popOp n`. -/
def pushPopEquiv (n : ℕ) : (Stack × ℕ) ≃ (Stack × ℕ) where
  toFun := pushOp n
  invFun := popOp n
  left_inv := popOp_pushOp n
  right_inv := pushOp_popOp n

/-! ## 2. Mutual BNF Grammar of Raw Terms and `ForNo` (`forno.tex:4-42`) -/

universe u

mutual
  /-- Raw terms $\mathcal{T}$ of `ForNo` over a register type `Reg` (`forno.tex:4-25`). -/
  inductive RawTerm (Reg : Type u) : Type u
    | skip : RawTerm Reg
    | push (n : ℕ) (x : Reg) : RawTerm Reg
    | pop (n : ℕ) (x : Reg) : RawTerm Reg
    | seq (t₁ t₂ : RawTerm Reg) : RawTerm Reg
    | ifEq (x : Reg) (n : ℕ) (body : RawTerm Reg) : RawTerm Reg
    | normal (vars : List Reg) (body : RawTerm Reg) : RawTerm Reg
    | forLoop (x : Reg) (bodies : BodyList Reg) : RawTerm Reg
    | rofLoop (x : Reg) (bodies : BodyList Reg) : RawTerm Reg

  /-- Non-empty list of loop bodies $C ::= \{S\} \mid \{S\} C$ (`forno.tex:24`). -/
  inductive BodyList (Reg : Type u) : Type u
    | single (body : RawTerm Reg) : BodyList Reg
    | cons (body : RawTerm Reg) (rest : BodyList Reg) : BodyList Reg
end

/-- Right-associated sequential composition of a list of raw terms, defaulting `[]` to `skip`. -/
@[expose]
def seqList {Reg : Type*} : List (RawTerm Reg) → RawTerm Reg
  | [] => .skip
  | [t] => t
  | t :: ts => .seq t (seqList ts)

/-- Build a `BodyList` from a head term and a tail list of additional bodies. -/
@[expose]
def bodyListOf {Reg : Type*} (b₀ : RawTerm Reg) : List (RawTerm Reg) → BodyList Reg
  | [] => .single b₀
  | b₁ :: bs => .cons b₀ (bodyListOf b₁ bs)

/-- Select body $P_{\min(i, n)}$ from $[P_0, \dots, P_n]$ (`forno.tex:112, 154`), where the last
body acts as the default branch whenever $i > n$. -/
@[expose]
def BodyList.select {Reg : Type*} : BodyList Reg → ℕ → RawTerm Reg
  | .single b, _ => b
  | .cons b _, 0 => b
  | .cons _ rest, i + 1 => rest.select i

@[simp]
theorem BodyList.select_single {Reg : Type*} (b : RawTerm Reg) (i : ℕ) :
    (BodyList.single b).select i = b := by
  rfl

@[simp]
theorem BodyList.select_cons_zero {Reg : Type*} (b : RawTerm Reg) (rest : BodyList Reg) :
    (BodyList.cons b rest).select 0 = b := by
  rfl

@[simp]
theorem BodyList.select_cons_succ {Reg : Type*} (b : RawTerm Reg) (rest : BodyList Reg) (i : ℕ) :
    (BodyList.cons b rest).select (i + 1) = rest.select i := by
  rfl

/-- Lookup in `bodyListOf b₀ bs` agrees with `(b₀ :: bs)[i]` when `i < (b₀ :: bs).length`. -/
theorem bodyListOf_select_of_lt {Reg : Type*} (b₀ : RawTerm Reg) (bs : List (RawTerm Reg))
    {i : ℕ} (hi : i < (b₀ :: bs).length) :
    (bodyListOf b₀ bs).select i = (b₀ :: bs)[i] := by
  induction bs generalizing b₀ i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  | cons b₁ tl ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [bodyListOf, BodyList.select_cons_succ, List.getElem_cons_succ]
      exact ih b₁ (by simp at hi ⊢; omega)

/-- Lookup in `bodyListOf b₀ (bs ++ [d])` for `i ≥ (b₀ :: bs).length` selects the default body `d`.
-/
theorem bodyListOf_select_of_ge {Reg : Type*} (b₀ : RawTerm Reg) (bs : List (RawTerm Reg))
    (d : RawTerm Reg) {i : ℕ} (hi : (b₀ :: bs).length ≤ i) :
    (bodyListOf b₀ (bs ++ [d])).select i = d := by
  induction bs generalizing b₀ i with
  | nil =>
    cases i with
    | zero => simp at hi
    | succ _ => rfl
  | cons b₁ tl ih =>
    cases i with
    | zero => simp at hi
    | succ j =>
      simp only [List.cons_append, bodyListOf, BodyList.select_cons_succ]
      exact ih b₁ (by simp at hi ⊢; omega)

section TermSyntax

variable {Reg Reg' : Type*}

mutual
  /-- `t.writes x` holds iff an atomic `PUSH[n] x` or `POP[n] x` inside `t` writes register `x`
  (`forno.tex:32, 40`). -/
  @[expose]
  def RawTerm.writes : RawTerm Reg → Reg → Prop
    | .skip, _ => False
    | .push _ y, x => y = x
    | .pop _ y, x => y = x
    | .seq t₁ t₂, x => t₁.writes x ∨ t₂.writes x
    | .ifEq _ _ body, x => body.writes x
    | .normal _ body, x => body.writes x
    | .forLoop _ bodies, x => bodies.writes x
    | .rofLoop _ bodies, x => bodies.writes x

  /-- `bodies.writes x` holds iff some body in `bodies` writes register `x`. -/
  @[expose]
  def BodyList.writes : BodyList Reg → Reg → Prop
    | .single b, x => b.writes x
    | .cons b rest, x => b.writes x ∨ rest.writes x
end

mutual
  /-- `t.occurs x` holds iff register `x` appears anywhere syntactically in `t`. -/
  @[expose]
  def RawTerm.occurs : RawTerm Reg → Reg → Prop
    | .skip, _ => False
    | .push _ y, x => y = x
    | .pop _ y, x => y = x
    | .seq t₁ t₂, x => t₁.occurs x ∨ t₂.occurs x
    | .ifEq y _ body, x => y = x ∨ body.occurs x
    | .normal vars body, x => x ∈ vars ∨ body.occurs x
    | .forLoop y bodies, x => y = x ∨ bodies.occurs x
    | .rofLoop y bodies, x => y = x ∨ bodies.occurs x

  /-- `bodies.occurs x` holds iff register `x` appears in some body in `bodies`. -/
  @[expose]
  def BodyList.occurs : BodyList Reg → Reg → Prop
    | .single b, x => b.occurs x
    | .cons b rest, x => b.occurs x ∨ rest.occurs x
end

mutual
  /-- Safe terms $S$ (`forno.tex:18-24`): built from atomic terms, sequential composition, `IF`,
  and `FOR`/`ROF` iterations, with no nested `NORMAL` blocks. -/
  @[expose]
  def RawTerm.IsSafe : RawTerm Reg → Prop
    | .skip | .push _ _ | .pop _ _ => True
    | .seq t₁ t₂ => t₁.IsSafe ∧ t₂.IsSafe
    | .ifEq _ _ body => body.IsSafe
    | .normal _ _ => False
    | .forLoop _ bodies => bodies.IsSafe
    | .rofLoop _ bodies => bodies.IsSafe

  /-- Every body in `bodies` is a safe term $S$. -/
  @[expose]
  def BodyList.IsSafe : BodyList Reg → Prop
    | .single b => b.IsSafe
    | .cons b rest => b.IsSafe ∧ rest.IsSafe
end

/-- Top-level grammatical terms $T$ (`forno.tex:6-13`): built from atomic terms, sequential
composition, `IF`, and `NORMAL N {S}` where $N$ is non-empty and $S$ is a safe term. -/
@[expose]
def RawTerm.IsTermGrammar : RawTerm Reg → Prop
  | .skip | .push _ _ | .pop _ _ => True
  | .seq t₁ t₂ => t₁.IsTermGrammar ∧ t₂.IsTermGrammar
  | .ifEq _ _ body => body.IsTermGrammar
  | .normal vars body => vars ≠ [] ∧ body.IsSafe
  | .forLoop _ _ | .rofLoop _ _ => False

mutual
  /-- Proviso (i) (`forno.tex:40`): whenever `x` leads a selection (`IF`) or an iteration
  (`FOR`/`ROF`), `x` is read-only in all its bodies. -/
  @[expose]
  def RawTerm.ProvisoReadOnlyLead : RawTerm Reg → Prop
    | .skip | .push _ _ | .pop _ _ => True
    | .seq t₁ t₂ => t₁.ProvisoReadOnlyLead ∧ t₂.ProvisoReadOnlyLead
    | .ifEq x _ body => ¬ body.writes x ∧ body.ProvisoReadOnlyLead
    | .normal _ body => body.ProvisoReadOnlyLead
    | .forLoop x bodies => ¬ bodies.writes x ∧ bodies.ProvisoReadOnlyLead
    | .rofLoop x bodies => ¬ bodies.writes x ∧ bodies.ProvisoReadOnlyLead

  /-- Every body in `bodies` satisfies proviso (i). -/
  @[expose]
  def BodyList.ProvisoReadOnlyLead : BodyList Reg → Prop
    | .single b => b.ProvisoReadOnlyLead
    | .cons b rest => b.ProvisoReadOnlyLead ∧ rest.ProvisoReadOnlyLead
end

mutual
  /-- Every iteration (`FOR`/`ROF`) inside `t` is led by a register belonging to `allowed`. -/
  @[expose]
  def RawTerm.LeadsOnlyIn (allowed : List Reg) : RawTerm Reg → Prop
    | .skip | .push _ _ | .pop _ _ => True
    | .seq t₁ t₂ => t₁.LeadsOnlyIn allowed ∧ t₂.LeadsOnlyIn allowed
    | .ifEq _ _ body => body.LeadsOnlyIn allowed
    | .normal _ body => body.LeadsOnlyIn allowed
    | .forLoop x bodies => x ∈ allowed ∧ bodies.LeadsOnlyIn allowed
    | .rofLoop x bodies => x ∈ allowed ∧ bodies.LeadsOnlyIn allowed

  /-- Every iteration inside `bodies` is led by a register belonging to `allowed`. -/
  @[expose]
  def BodyList.LeadsOnlyIn (allowed : List Reg) : BodyList Reg → Prop
    | .single b => b.LeadsOnlyIn allowed
    | .cons b rest => b.LeadsOnlyIn allowed ∧ rest.LeadsOnlyIn allowed
end

/-- Proviso (ii) on a single `NORMAL vars {s}` block (`forno.tex:41`): registers in `vars` are
read-only in `s` and are the only registers leading iterations in `s`. -/
@[expose]
def RawTerm.NormalRespects (vars : List Reg) (s : RawTerm Reg) : Prop :=
  (∀ y ∈ vars, ¬ s.writes y) ∧ s.LeadsOnlyIn vars

mutual
  /-- Every `NORMAL vars {s}` block occurring in `t` satisfies `NormalRespects vars s`. -/
  @[expose]
  def RawTerm.AllNormalsRespect : RawTerm Reg → Prop
    | .skip | .push _ _ | .pop _ _ => True
    | .seq t₁ t₂ => t₁.AllNormalsRespect ∧ t₂.AllNormalsRespect
    | .ifEq _ _ body => body.AllNormalsRespect
    | .normal vars body => RawTerm.NormalRespects vars body ∧ body.AllNormalsRespect
    | .forLoop _ bodies => bodies.AllNormalsRespect
    | .rofLoop _ bodies => bodies.AllNormalsRespect

  /-- Every `NORMAL` block inside `bodies` satisfies `NormalRespects`. -/
  @[expose]
  def BodyList.AllNormalsRespect : BodyList Reg → Prop
    | .single b => b.AllNormalsRespect
    | .cons b rest => b.AllNormalsRespect ∧ rest.AllNormalsRespect
end

/-- Membership in `ForNo` (`forno.tex:39-42`): raw terms generated from $T$ satisfying provisos
(i) and (ii). -/
@[expose]
def RawTerm.IsForNo (t : RawTerm Reg) : Prop :=
  t.IsTermGrammar ∧ t.ProvisoReadOnlyLead ∧ t.AllNormalsRespect

/-- `SKIP` is in `ForNo`. -/
theorem RawTerm.IsForNo.skip : (RawTerm.skip : RawTerm Reg).IsForNo :=
  ⟨trivial, trivial, trivial⟩

/-- `PUSH[n] x` is in `ForNo`. -/
theorem RawTerm.IsForNo.push (n : ℕ) (x : Reg) : (RawTerm.push n x).IsForNo :=
  ⟨trivial, trivial, trivial⟩

/-- `POP[n] x` is in `ForNo`. -/
theorem RawTerm.IsForNo.pop (n : ℕ) (x : Reg) : (RawTerm.pop n x).IsForNo :=
  ⟨trivial, trivial, trivial⟩

/-- `ForNo` is closed under sequential composition. -/
theorem RawTerm.IsForNo.seq {t₁ t₂ : RawTerm Reg} (h₁ : t₁.IsForNo) (h₂ : t₂.IsForNo) :
    (t₁.seq t₂).IsForNo :=
  ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩, ⟨h₁.2.2, h₂.2.2⟩⟩

/-- `ForNo` is closed under `IF x = n {body}` when `x` is read-only in `body`. -/
theorem RawTerm.IsForNo.ifEq {x : Reg} {n : ℕ} {body : RawTerm Reg}
    (hro : ¬ body.writes x) (hb : body.IsForNo) :
    (RawTerm.ifEq x n body).IsForNo :=
  ⟨hb.1, ⟨hro, hb.2.1⟩, hb.2.2⟩

mutual
  /-- Every safe term contains no `NORMAL` blocks and therefore satisfies `AllNormalsRespect`. -/
  theorem RawTerm.isSafe_allNormalsRespect : (s : RawTerm Reg) → s.IsSafe → s.AllNormalsRespect
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq s₁ s₂, h =>
        ⟨RawTerm.isSafe_allNormalsRespect s₁ h.1, RawTerm.isSafe_allNormalsRespect s₂ h.2⟩
    | .ifEq _ _ b, h => RawTerm.isSafe_allNormalsRespect b h
    | .normal _ _, h => False.elim h
    | .forLoop _ bs, h => BodyList.isSafe_allNormalsRespect bs h
    | .rofLoop _ bs, h => BodyList.isSafe_allNormalsRespect bs h

  /-- Every safe `BodyList` satisfies `AllNormalsRespect`. -/
  theorem BodyList.isSafe_allNormalsRespect : (bs : BodyList Reg) → bs.IsSafe → bs.AllNormalsRespect
    | .single b, h => RawTerm.isSafe_allNormalsRespect b h
    | .cons b rest, h =>
        ⟨RawTerm.isSafe_allNormalsRespect b h.1, BodyList.isSafe_allNormalsRespect rest h.2⟩
end

/-- Constructor rule for `NORMAL vars {body}` in `ForNo`. -/
theorem RawTerm.IsForNo.normal {vars : List Reg} {body : RawTerm Reg}
    (hvars : vars ≠ []) (hsafe : body.IsSafe) (hro : body.ProvisoReadOnlyLead)
    (hnorm : RawTerm.NormalRespects vars body) :
    (RawTerm.normal vars body).IsForNo :=
  ⟨⟨hvars, hsafe⟩, hro, ⟨hnorm, RawTerm.isSafe_allNormalsRespect body hsafe⟩⟩

/-- `seqList` preserves `IsForNo` when every element is in `ForNo`. -/
theorem RawTerm.IsForNo.seqList {ts : List (RawTerm Reg)} (h : ∀ t ∈ ts, t.IsForNo) :
    (seqList ts).IsForNo := by
  induction ts with
  | nil => exact .skip
  | cons t tl ih =>
    cases tl with
    | nil => exact h t (.head _)
    | cons _ _ =>
      exact (h t (.head _)).seq (ih fun u hu ↦ h u (.tail _ hu))

mutual
  /-- Every written register syntactically occurs in `t`. -/
  theorem RawTerm.writes_imp_occurs : (t : RawTerm Reg) → {x : Reg} → t.writes x → t.occurs x
    | .skip, _, h => h
    | .push _ _, _, h => h
    | .pop _ _, _, h => h
    | .seq t₁ t₂, _, h => h.imp (RawTerm.writes_imp_occurs t₁) (RawTerm.writes_imp_occurs t₂)
    | .ifEq _ _ b, _, h => .inr (RawTerm.writes_imp_occurs b h)
    | .normal _ b, _, h => .inr (RawTerm.writes_imp_occurs b h)
    | .forLoop _ bs, _, h => .inr (BodyList.writes_imp_occurs bs h)
    | .rofLoop _ bs, _, h => .inr (BodyList.writes_imp_occurs bs h)

  /-- Every register written in `bodies` syntactically occurs in `bodies`. -/
  theorem BodyList.writes_imp_occurs :
      (bs : BodyList Reg) → {x : Reg} → bs.writes x → bs.occurs x
    | .single b, _, h => RawTerm.writes_imp_occurs b h
    | .cons b rest, _, h =>
        h.imp (RawTerm.writes_imp_occurs b) (BodyList.writes_imp_occurs rest)
end

/-- If `¬ bodies.writes x`, no selected body `(bodies.select i)` writes `x`. -/
theorem BodyList.not_writes_select :
    (bs : BodyList Reg) → {x : Reg} → ¬ bs.writes x → (i : ℕ) → ¬ (bs.select i).writes x
  | .single _, _, h, _ => h
  | .cons _ _, _, h, 0 => (not_or.mp h).1
  | .cons _ rest, _, h, j + 1 => BodyList.not_writes_select rest (not_or.mp h).2 j

/-- If `(bodies.select i).occurs x`, then `bodies.occurs x`. -/
theorem BodyList.occurs_select :
    (bs : BodyList Reg) → {x : Reg} → (i : ℕ) → (bs.select i).occurs x → bs.occurs x
  | .single _, _, _, h => h
  | .cons _ _, _, 0, h => .inl h
  | .cons _ rest, _, j + 1, h => .inr (BodyList.occurs_select rest j h)

/-- Every selected body of a `ProvisoReadOnlyLead` body list satisfies `ProvisoReadOnlyLead`. -/
theorem BodyList.provisoReadOnlyLead_select :
    (bs : BodyList Reg) → bs.ProvisoReadOnlyLead → (i : ℕ) →
      (bs.select i).ProvisoReadOnlyLead
  | .single _, h, _ => h
  | .cons _ _, h, 0 => h.1
  | .cons _ rest, h, j + 1 => BodyList.provisoReadOnlyLead_select rest h.2 j

mutual
  /-- Syntactic inverse $-T$ of a raw term $T$ (`Fig. 2`, `forno.tex:162-189`). -/
  @[expose]
  def RawTerm.inv : RawTerm Reg → RawTerm Reg
    | .skip => .skip
    | .push n x => .pop n x
    | .pop n x => .push n x
    | .seq q₀ q₁ => .seq q₁.inv q₀.inv
    | .ifEq x n q => .ifEq x n q.inv
    | .normal vars q => .normal vars q.inv
    | .forLoop x bodies => .rofLoop x bodies.inv
    | .rofLoop x bodies => .forLoop x bodies.inv

  /-- Pointwise syntactic inverse of a `BodyList`. -/
  @[expose]
  def BodyList.inv : BodyList Reg → BodyList Reg
    | .single b => .single b.inv
    | .cons b rest => .cons b.inv rest.inv
end

mutual
  /-- Term inversion is an involution: $-(-T) = T$. -/
  @[simp]
  theorem RawTerm.inv_inv : (t : RawTerm Reg) → t.inv.inv = t
    | .skip | .push _ _ | .pop _ _ => rfl
    | .seq t₁ t₂ => by simp [RawTerm.inv, RawTerm.inv_inv t₁, RawTerm.inv_inv t₂]
    | .ifEq _ _ b => by simp [RawTerm.inv, RawTerm.inv_inv b]
    | .normal _ b => by simp [RawTerm.inv, RawTerm.inv_inv b]
    | .forLoop _ bs => by simp [RawTerm.inv, BodyList.inv_inv bs]
    | .rofLoop _ bs => by simp [RawTerm.inv, BodyList.inv_inv bs]

  /-- Pointwise `BodyList` inversion is an involution. -/
  @[simp]
  theorem BodyList.inv_inv : (bs : BodyList Reg) → bs.inv.inv = bs
    | .single b => by simp [BodyList.inv, RawTerm.inv_inv b]
    | .cons b rest => by simp [BodyList.inv, RawTerm.inv_inv b, BodyList.inv_inv rest]
end

/-- `BodyList.select` commutes with `inv`. -/
theorem BodyList.select_inv :
    (bs : BodyList Reg) → (i : ℕ) → bs.inv.select i = (bs.select i).inv
  | .single _, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, j + 1 => BodyList.select_inv rest j

mutual
  @[simp]
  theorem RawTerm.writes_inv_iff : (t : RawTerm Reg) → (x : Reg) → (t.inv.writes x ↔ t.writes x)
    | .skip, _ | .push _ _, _ | .pop _ _, _ => Iff.rfl
    | .seq t₁ t₂, x => by
      simp [RawTerm.inv, RawTerm.writes, RawTerm.writes_inv_iff t₁ x,
        RawTerm.writes_inv_iff t₂ x, or_comm]
    | .ifEq _ _ b, x => RawTerm.writes_inv_iff b x
    | .normal _ b, x => RawTerm.writes_inv_iff b x
    | .forLoop _ bs, x => BodyList.writes_inv_iff bs x
    | .rofLoop _ bs, x => BodyList.writes_inv_iff bs x

  @[simp]
  theorem BodyList.writes_inv_iff :
      (bs : BodyList Reg) → (x : Reg) → (bs.inv.writes x ↔ bs.writes x)
    | .single b, x => RawTerm.writes_inv_iff b x
    | .cons b rest, x =>
        or_congr (RawTerm.writes_inv_iff b x) (BodyList.writes_inv_iff rest x)
end

mutual
  @[simp]
  theorem RawTerm.occurs_inv_iff : (t : RawTerm Reg) → (x : Reg) → (t.inv.occurs x ↔ t.occurs x)
    | .skip, _ | .push _ _, _ | .pop _ _, _ => Iff.rfl
    | .seq t₁ t₂, x => by
      simp [RawTerm.inv, RawTerm.occurs, RawTerm.occurs_inv_iff t₁ x,
        RawTerm.occurs_inv_iff t₂ x, or_comm]
    | .ifEq _ _ b, x => or_congr_right (RawTerm.occurs_inv_iff b x)
    | .normal _ b, x => or_congr_right (RawTerm.occurs_inv_iff b x)
    | .forLoop _ bs, x => or_congr_right (BodyList.occurs_inv_iff bs x)
    | .rofLoop _ bs, x => or_congr_right (BodyList.occurs_inv_iff bs x)

  @[simp]
  theorem BodyList.occurs_inv_iff :
      (bs : BodyList Reg) → (x : Reg) → (bs.inv.occurs x ↔ bs.occurs x)
    | .single b, x => RawTerm.occurs_inv_iff b x
    | .cons b rest, x =>
        or_congr (RawTerm.occurs_inv_iff b x) (BodyList.occurs_inv_iff rest x)
end

mutual
  @[simp]
  theorem RawTerm.isSafe_inv_iff : (t : RawTerm Reg) → (t.inv.IsSafe ↔ t.IsSafe)
    | .skip | .push _ _ | .pop _ _ | .normal _ _ => Iff.rfl
    | .seq t₁ t₂ => by
      simp [RawTerm.inv, RawTerm.IsSafe, RawTerm.isSafe_inv_iff t₁,
        RawTerm.isSafe_inv_iff t₂, and_comm]
    | .ifEq _ _ b => RawTerm.isSafe_inv_iff b
    | .forLoop _ bs => BodyList.isSafe_inv_iff bs
    | .rofLoop _ bs => BodyList.isSafe_inv_iff bs

  @[simp]
  theorem BodyList.isSafe_inv_iff : (bs : BodyList Reg) → (bs.inv.IsSafe ↔ bs.IsSafe)
    | .single b => RawTerm.isSafe_inv_iff b
    | .cons b rest => and_congr (RawTerm.isSafe_inv_iff b) (BodyList.isSafe_inv_iff rest)
end

@[simp]
theorem RawTerm.isTermGrammar_inv_iff :
    (t : RawTerm Reg) → (t.inv.IsTermGrammar ↔ t.IsTermGrammar)
  | .skip | .push _ _ | .pop _ _ | .forLoop _ _ | .rofLoop _ _ => Iff.rfl
  | .seq t₁ t₂ => by
    simp [RawTerm.inv, RawTerm.IsTermGrammar, RawTerm.isTermGrammar_inv_iff t₁,
      RawTerm.isTermGrammar_inv_iff t₂, and_comm]
  | .ifEq _ _ b => RawTerm.isTermGrammar_inv_iff b
  | .normal _ b => and_congr_right fun _ ↦ RawTerm.isSafe_inv_iff b

mutual
  @[simp]
  theorem RawTerm.provisoReadOnlyLead_inv_iff :
      (t : RawTerm Reg) → (t.inv.ProvisoReadOnlyLead ↔ t.ProvisoReadOnlyLead)
    | .skip | .push _ _ | .pop _ _ => Iff.rfl
    | .seq t₁ t₂ => by
      simp [RawTerm.inv, RawTerm.ProvisoReadOnlyLead, RawTerm.provisoReadOnlyLead_inv_iff t₁,
        RawTerm.provisoReadOnlyLead_inv_iff t₂, and_comm]
    | .ifEq x _ b =>
        and_congr (not_congr (RawTerm.writes_inv_iff b x)) (RawTerm.provisoReadOnlyLead_inv_iff b)
    | .normal _ b => RawTerm.provisoReadOnlyLead_inv_iff b
    | .forLoop x bs =>
        and_congr (not_congr (BodyList.writes_inv_iff bs x))
          (BodyList.provisoReadOnlyLead_inv_iff bs)
    | .rofLoop x bs =>
        and_congr (not_congr (BodyList.writes_inv_iff bs x))
          (BodyList.provisoReadOnlyLead_inv_iff bs)

  @[simp]
  theorem BodyList.provisoReadOnlyLead_inv_iff :
      (bs : BodyList Reg) → (bs.inv.ProvisoReadOnlyLead ↔ bs.ProvisoReadOnlyLead)
    | .single b => RawTerm.provisoReadOnlyLead_inv_iff b
    | .cons b rest =>
        and_congr (RawTerm.provisoReadOnlyLead_inv_iff b)
          (BodyList.provisoReadOnlyLead_inv_iff rest)
end

mutual
  @[simp]
  theorem RawTerm.leadsOnlyIn_inv_iff (allowed : List Reg) :
      (t : RawTerm Reg) → (t.inv.LeadsOnlyIn allowed ↔ t.LeadsOnlyIn allowed)
    | .skip | .push _ _ | .pop _ _ => Iff.rfl
    | .seq t₁ t₂ => by
      simp [RawTerm.inv, RawTerm.LeadsOnlyIn, RawTerm.leadsOnlyIn_inv_iff allowed t₁,
        RawTerm.leadsOnlyIn_inv_iff allowed t₂, and_comm]
    | .ifEq _ _ b => RawTerm.leadsOnlyIn_inv_iff allowed b
    | .normal _ b => RawTerm.leadsOnlyIn_inv_iff allowed b
    | .forLoop _ bs => and_congr_right fun _ ↦ BodyList.leadsOnlyIn_inv_iff allowed bs
    | .rofLoop _ bs => and_congr_right fun _ ↦ BodyList.leadsOnlyIn_inv_iff allowed bs

  @[simp]
  theorem BodyList.leadsOnlyIn_inv_iff (allowed : List Reg) :
      (bs : BodyList Reg) → (bs.inv.LeadsOnlyIn allowed ↔ bs.LeadsOnlyIn allowed)
    | .single b => RawTerm.leadsOnlyIn_inv_iff allowed b
    | .cons b rest =>
        and_congr (RawTerm.leadsOnlyIn_inv_iff allowed b)
          (BodyList.leadsOnlyIn_inv_iff allowed rest)
end

mutual
  @[simp]
  theorem RawTerm.allNormalsRespect_inv_iff :
      (t : RawTerm Reg) → (t.inv.AllNormalsRespect ↔ t.AllNormalsRespect)
    | .skip | .push _ _ | .pop _ _ => Iff.rfl
    | .seq t₁ t₂ => by
      simp [RawTerm.inv, RawTerm.AllNormalsRespect, RawTerm.allNormalsRespect_inv_iff t₁,
        RawTerm.allNormalsRespect_inv_iff t₂, and_comm]
    | .ifEq _ _ b => RawTerm.allNormalsRespect_inv_iff b
    | .normal _ b => by
      simp [RawTerm.inv, RawTerm.AllNormalsRespect, RawTerm.NormalRespects,
        RawTerm.allNormalsRespect_inv_iff b]
    | .forLoop _ bs => BodyList.allNormalsRespect_inv_iff bs
    | .rofLoop _ bs => BodyList.allNormalsRespect_inv_iff bs

  @[simp]
  theorem BodyList.allNormalsRespect_inv_iff :
      (bs : BodyList Reg) → (bs.inv.AllNormalsRespect ↔ bs.AllNormalsRespect)
    | .single b => RawTerm.allNormalsRespect_inv_iff b
    | .cons b rest =>
        and_congr (RawTerm.allNormalsRespect_inv_iff b)
          (BodyList.allNormalsRespect_inv_iff rest)
end

/-- `ForNo` is closed under syntactic inversion $-T$ (`forno.tex:19, 159-189`). -/
@[simp]
theorem RawTerm.isForNo_inv_iff (t : RawTerm Reg) : t.inv.IsForNo ↔ t.IsForNo := by
  simp [RawTerm.IsForNo]

mutual
  /-- Functorial renaming of registers in a raw term. -/
  @[expose]
  def RawTerm.mapRegs (f : Reg → Reg') : RawTerm Reg → RawTerm Reg'
    | .skip => .skip
    | .push n x => .push n (f x)
    | .pop n x => .pop n (f x)
    | .seq t₁ t₂ => .seq (t₁.mapRegs f) (t₂.mapRegs f)
    | .ifEq x n body => .ifEq (f x) n (body.mapRegs f)
    | .normal vars body => .normal (vars.map f) (body.mapRegs f)
    | .forLoop x bodies => .forLoop (f x) (bodies.mapRegs f)
    | .rofLoop x bodies => .rofLoop (f x) (bodies.mapRegs f)

  /-- Functorial renaming of registers in a `BodyList`. -/
  @[expose]
  def BodyList.mapRegs (f : Reg → Reg') : BodyList Reg → BodyList Reg'
    | .single b => .single (b.mapRegs f)
    | .cons b rest => .cons (b.mapRegs f) (rest.mapRegs f)
end

/-- `BodyList.select` commutes with `mapRegs`. -/
theorem BodyList.select_mapRegs (f : Reg → Reg') :
    (bs : BodyList Reg) → (i : ℕ) →
      (bs.mapRegs f).select i = (bs.select i).mapRegs f
  | .single _, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, j + 1 => BodyList.select_mapRegs f rest j

mutual
  theorem RawTerm.writes_mapRegs_iff {f : Reg → Reg'} (hf : Injective f) :
      (t : RawTerm Reg) → (x : Reg) → ((t.mapRegs f).writes (f x) ↔ t.writes x)
    | .skip, _ => Iff.rfl
    | .push _ _, _ | .pop _ _, _ => hf.eq_iff
    | .seq t₁ t₂, x =>
        or_congr (RawTerm.writes_mapRegs_iff hf t₁ x) (RawTerm.writes_mapRegs_iff hf t₂ x)
    | .ifEq _ _ b, x => RawTerm.writes_mapRegs_iff hf b x
    | .normal _ b, x => RawTerm.writes_mapRegs_iff hf b x
    | .forLoop _ bs, x => BodyList.writes_mapRegs_iff hf bs x
    | .rofLoop _ bs, x => BodyList.writes_mapRegs_iff hf bs x

  theorem BodyList.writes_mapRegs_iff {f : Reg → Reg'} (hf : Injective f) :
      (bs : BodyList Reg) → (x : Reg) → ((bs.mapRegs f).writes (f x) ↔ bs.writes x)
    | .single b, x => RawTerm.writes_mapRegs_iff hf b x
    | .cons b rest, x =>
        or_congr (RawTerm.writes_mapRegs_iff hf b x) (BodyList.writes_mapRegs_iff hf rest x)
end

mutual
  /-- If `z` is outside the image of `t.occurs` under `f`, `z` does not occur in `t.mapRegs f`. -/
  theorem RawTerm.not_occurs_mapRegs {f : Reg → Reg'} {z : Reg'} :
      (t : RawTerm Reg) → (∀ x, t.occurs x → f x ≠ z) → ¬ (t.mapRegs f).occurs z
    | .skip, _ => id
    | .push _ y, hz | .pop _ y, hz => hz y rfl
    | .seq t₁ t₂, hz =>
        not_or.mpr ⟨RawTerm.not_occurs_mapRegs t₁ (fun x hx ↦ hz x (.inl hx)),
          RawTerm.not_occurs_mapRegs t₂ (fun x hx ↦ hz x (.inr hx))⟩
    | .ifEq y _ b, hz =>
        not_or.mpr ⟨hz y (.inl rfl), RawTerm.not_occurs_mapRegs b (fun x hx ↦ hz x (.inr hx))⟩
    | .normal _ b, hz => by
      simp only [RawTerm.mapRegs, RawTerm.occurs, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun x hx ↦ hz x (.inl hx), RawTerm.not_occurs_mapRegs b (fun x hx ↦ hz x (.inr hx))⟩
    | .forLoop y bs, hz =>
        not_or.mpr ⟨hz y (.inl rfl),
          BodyList.not_occurs_mapRegs bs (fun x hx ↦ hz x (.inr hx))⟩
    | .rofLoop y bs, hz =>
        not_or.mpr ⟨hz y (.inl rfl),
          BodyList.not_occurs_mapRegs bs (fun x hx ↦ hz x (.inr hx))⟩

  /-- `BodyList` companion to `RawTerm.not_occurs_mapRegs`. -/
  theorem BodyList.not_occurs_mapRegs {f : Reg → Reg'} {z : Reg'} :
      (bs : BodyList Reg) → (∀ x, bs.occurs x → f x ≠ z) → ¬ (bs.mapRegs f).occurs z
    | .single b, hz => RawTerm.not_occurs_mapRegs b hz
    | .cons b rest, hz =>
        not_or.mpr ⟨RawTerm.not_occurs_mapRegs b (fun x hx ↦ hz x (.inl hx)),
          BodyList.not_occurs_mapRegs rest (fun x hx ↦ hz x (.inr hx))⟩
end

mutual
  theorem RawTerm.isSafe_mapRegs (f : Reg → Reg') :
      (t : RawTerm Reg) → t.IsSafe → (t.mapRegs f).IsSafe
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq t₁ t₂, h => ⟨RawTerm.isSafe_mapRegs f t₁ h.1, RawTerm.isSafe_mapRegs f t₂ h.2⟩
    | .ifEq _ _ b, h => RawTerm.isSafe_mapRegs f b h
    | .normal _ _, h => False.elim h
    | .forLoop _ bs, h => BodyList.isSafe_mapRegs f bs h
    | .rofLoop _ bs, h => BodyList.isSafe_mapRegs f bs h

  theorem BodyList.isSafe_mapRegs (f : Reg → Reg') :
      (bs : BodyList Reg) → bs.IsSafe → (bs.mapRegs f).IsSafe
    | .single b, h => RawTerm.isSafe_mapRegs f b h
    | .cons b rest, h =>
        ⟨RawTerm.isSafe_mapRegs f b h.1, BodyList.isSafe_mapRegs f rest h.2⟩
end

mutual
  theorem RawTerm.provisoReadOnlyLead_mapRegs {f : Reg → Reg'} (hf : Injective f) :
      (t : RawTerm Reg) → t.ProvisoReadOnlyLead → (t.mapRegs f).ProvisoReadOnlyLead
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq t₁ t₂, h =>
        ⟨RawTerm.provisoReadOnlyLead_mapRegs hf t₁ h.1,
          RawTerm.provisoReadOnlyLead_mapRegs hf t₂ h.2⟩
    | .ifEq x _ b, h =>
        ⟨mt (RawTerm.writes_mapRegs_iff hf b x).mp h.1,
          RawTerm.provisoReadOnlyLead_mapRegs hf b h.2⟩
    | .normal _ b, h => RawTerm.provisoReadOnlyLead_mapRegs hf b h
    | .forLoop x bs, h =>
        ⟨mt (BodyList.writes_mapRegs_iff hf bs x).mp h.1,
          BodyList.provisoReadOnlyLead_mapRegs hf bs h.2⟩
    | .rofLoop x bs, h =>
        ⟨mt (BodyList.writes_mapRegs_iff hf bs x).mp h.1,
          BodyList.provisoReadOnlyLead_mapRegs hf bs h.2⟩

  theorem BodyList.provisoReadOnlyLead_mapRegs {f : Reg → Reg'} (hf : Injective f) :
      (bs : BodyList Reg) → bs.ProvisoReadOnlyLead → (bs.mapRegs f).ProvisoReadOnlyLead
    | .single b, h => RawTerm.provisoReadOnlyLead_mapRegs hf b h
    | .cons b rest, h =>
        ⟨RawTerm.provisoReadOnlyLead_mapRegs hf b h.1,
          BodyList.provisoReadOnlyLead_mapRegs hf rest h.2⟩
end

mutual
  theorem RawTerm.leadsOnlyIn_mapRegs (f : Reg → Reg') (vars : List Reg) :
      (t : RawTerm Reg) → t.LeadsOnlyIn vars → (t.mapRegs f).LeadsOnlyIn (vars.map f)
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq t₁ t₂, h =>
        ⟨RawTerm.leadsOnlyIn_mapRegs f vars t₁ h.1, RawTerm.leadsOnlyIn_mapRegs f vars t₂ h.2⟩
    | .ifEq _ _ b, h => RawTerm.leadsOnlyIn_mapRegs f vars b h
    | .normal _ b, h => RawTerm.leadsOnlyIn_mapRegs f vars b h
    | .forLoop _ bs, h =>
        ⟨List.mem_map_of_mem h.1, BodyList.leadsOnlyIn_mapRegs f vars bs h.2⟩
    | .rofLoop _ bs, h =>
        ⟨List.mem_map_of_mem h.1, BodyList.leadsOnlyIn_mapRegs f vars bs h.2⟩

  theorem BodyList.leadsOnlyIn_mapRegs (f : Reg → Reg') (vars : List Reg) :
      (bs : BodyList Reg) → bs.LeadsOnlyIn vars → (bs.mapRegs f).LeadsOnlyIn (vars.map f)
    | .single b, h => RawTerm.leadsOnlyIn_mapRegs f vars b h
    | .cons b rest, h =>
        ⟨RawTerm.leadsOnlyIn_mapRegs f vars b h.1, BodyList.leadsOnlyIn_mapRegs f vars rest h.2⟩
end

mutual
  theorem RawTerm.allNormalsRespect_mapRegs {f : Reg → Reg'} (hf : Injective f) :
      (t : RawTerm Reg) → t.AllNormalsRespect → (t.mapRegs f).AllNormalsRespect
    | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
    | .seq t₁ t₂, h =>
        ⟨RawTerm.allNormalsRespect_mapRegs hf t₁ h.1, RawTerm.allNormalsRespect_mapRegs hf t₂ h.2⟩
    | .ifEq _ _ b, h => RawTerm.allNormalsRespect_mapRegs hf b h
    | .normal vars b, h => by
      refine ⟨⟨?_, RawTerm.leadsOnlyIn_mapRegs f vars b h.1.2⟩,
        RawTerm.allNormalsRespect_mapRegs hf b h.2⟩
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨y, hy, rfl⟩
      exact mt (RawTerm.writes_mapRegs_iff hf b y).mp (h.1.1 y hy)
    | .forLoop _ bs, h => BodyList.allNormalsRespect_mapRegs hf bs h
    | .rofLoop _ bs, h => BodyList.allNormalsRespect_mapRegs hf bs h

  theorem BodyList.allNormalsRespect_mapRegs {f : Reg → Reg'} (hf : Injective f) :
      (bs : BodyList Reg) → bs.AllNormalsRespect → (bs.mapRegs f).AllNormalsRespect
    | .single b, h => RawTerm.allNormalsRespect_mapRegs hf b h
    | .cons b rest, h =>
        ⟨RawTerm.allNormalsRespect_mapRegs hf b h.1,
          BodyList.allNormalsRespect_mapRegs hf rest h.2⟩
end

theorem RawTerm.isTermGrammar_mapRegs (f : Reg → Reg') :
    (u : RawTerm Reg) → u.IsTermGrammar → (u.mapRegs f).IsTermGrammar
  | .skip, _ | .push _ _, _ | .pop _ _, _ => trivial
  | .seq u₁ u₂, h => ⟨RawTerm.isTermGrammar_mapRegs f u₁ h.1,
    RawTerm.isTermGrammar_mapRegs f u₂ h.2⟩
  | .ifEq _ _ b, h => RawTerm.isTermGrammar_mapRegs f b h
  | .normal _ b, h => ⟨by simp [h.1], RawTerm.isSafe_mapRegs f b h.2⟩
  | .forLoop _ _, h | .rofLoop _ _, h => False.elim h

/-- Injective register renaming preserves `IsForNo`. -/
theorem RawTerm.IsForNo.mapRegs {f : Reg → Reg'} (hf : Injective f) {t : RawTerm Reg}
    (ht : t.IsForNo) :
    (t.mapRegs f).IsForNo :=
  ⟨RawTerm.isTermGrammar_mapRegs f t ht.1,
   RawTerm.provisoReadOnlyLead_mapRegs hf t ht.2.1,
   RawTerm.allNormalsRespect_mapRegs hf t ht.2.2⟩

end TermSyntax

/-! ### Ruled-Out Exponential Term (`fornoCorrect_possibileNuovaVersione.tex:25-28`, Eq. 3) -/

/-- The mutually self-reinforcing loop term
`NORMAL x, y, z { FOR z { FOR x { PUSH[1] y }; FOR y { PUSH[1] x } } }` from equation (3) of
`fornoCorrect_possibileNuovaVersione.tex:26`. -/
def exponentialRuledOutTerm : RawTerm (Fin 3) :=
  .normal [0, 1, 2]
    (.forLoop 2 (.single (.seq (.forLoop 0 (.single (.push 1 1)))
      (.forLoop 1 (.single (.push 1 0))))))

/-- Equation (3) (`fornoCorrect_possibileNuovaVersione.tex:26`) is excluded from `ForNo` because
the normal registers `0` (`x`) and `1` (`y`) are written inside the loop body. -/
theorem not_isForNo_exponentialRuledOutTerm : ¬ exponentialRuledOutTerm.IsForNo := by
  rintro ⟨_, _, ⟨hro, _⟩, _⟩
  exact hro 1 (by decide) (.inl rfl)

/-! ## 3. Big-Step Operational Semantics (`Fig. 1`, `forno.tex:45-120`) and Reversibility -/

section Semantics

variable {Reg : Type*} [DecidableEq Reg]

mutual
  /-- Deductive big-step operational semantics $\langle T, \omega \rangle \Downarrow \omega'$
  from Figure 1 (`forno.tex:45-120`). -/
  inductive Eval : RawTerm Reg → State Reg → State Reg → Prop
    | skip (ω : State Reg) :
        Eval .skip ω ω
    | seq {t u : RawTerm Reg} {ω ω' ω'' : State Reg} :
        Eval t ω ω' → Eval u ω' ω'' → Eval (.seq t u) ω ω''
    | pop {n : ℕ} {x : Reg} {φ : Store Reg} {c c' : ℕ} {s : Stack} :
        popOp n (φ x, c) = (s, c') →
        Eval (.pop n x) (φ, c) (Function.update φ x s, c')
    | push {n : ℕ} {x : Reg} {φ : Store Reg} {c c' : ℕ} {s : Stack} :
        pushOp n (φ x, c) = (s, c') →
        Eval (.push n x) (φ, c) (Function.update φ x s, c')
    | if_eq {x : Reg} {n : ℕ} {p : RawTerm Reg} {φ : Store Reg} {c : ℕ} {ω' : State Reg} :
        (φ x).head? = some n → Eval p (φ, c) ω' → Eval (.ifEq x n p) (φ, c) ω'
    | if_neq {x : Reg} {n : ℕ} {p : RawTerm Reg} {φ : Store Reg} {c : ℕ} :
        (φ x).head? ≠ some n → Eval (.ifEq x n p) (φ, c) (φ, c)
    | for_loop {x : Reg} {bodies : BodyList Reg} {ω ω' : State Reg} :
        EvalLoop (ω.1 x) bodies ω ω' → Eval (.forLoop x bodies) ω ω'
    | rof_loop {x : Reg} {bodies : BodyList Reg} {ω ω' : State Reg} :
        EvalLoop (ω.1 x).reverse bodies ω ω' → Eval (.rofLoop x bodies) ω ω'
    | normal {vars : List Reg} {t : RawTerm Reg} {ω ω' : State Reg} :
        Eval t ω ω' → Eval (.normal vars t) ω ω'

  /-- Deductive loop-unfolding judgment
  $\Lbag s, [P_0, \dots, P_n], \omega \Rbag \Downarrow \omega'$ from Figure 1 (`forno.tex:88-116`).
  -/
  inductive EvalLoop : Stack → BodyList Reg → State Reg → State Reg → Prop
    | base (bodies : BodyList Reg) (ω : State Reg) :
        EvalLoop [] bodies ω ω
    | step {i : ℕ} {t : Stack} {bodies : BodyList Reg} {ω ω'' ω' : State Reg} :
        Eval (bodies.select i) ω ω'' →
        EvalLoop t bodies ω'' ω' →
        EvalLoop (i :: t) bodies ω ω'
end

/-- Equation (1) (`forno.tex:137`): `POP[0] x` on `0 :: 1 :: []` pops `0` and stays sound. -/
theorem pop_zero_on_two_elements (φ : Store Reg) (x : Reg) :
    Eval (.pop 0 x) (Function.update φ x [0, 1], 0) (Function.update φ x [1], 0) := by
  have hpop : popOp 0 ((Function.update φ x [0, 1]) x, 0) = ([1], 0) := by simp
  simpa using Eval.pop hpop

/-- Equation (2) (`forno.tex:140`): `POP[0] x` on `1 :: []` preserves the stack and increments the
error counter to `1`. -/
theorem pop_zero_on_one_element (φ : Store Reg) (x : Reg) :
    Eval (.pop 0 x) (Function.update φ x [1], 0) (Function.update φ x [1], 1) := by
  have hpop : popOp 0 ((Function.update φ x [1]) x, 0) = ([1], 1) := by simp [popOp]
  simpa using Eval.pop hpop

mutual
  /-- Total evaluator for `RawTerm`, proved equivalent to `Eval` in `eval_iff`. -/
  def eval : RawTerm Reg → State Reg → State Reg
    | .skip, ω => ω
    | .push n x, (φ, c) =>
        let res := pushOp n (φ x, c)
        (Function.update φ x res.1, res.2)
    | .pop n x, (φ, c) =>
        let res := popOp n (φ x, c)
        (Function.update φ x res.1, res.2)
    | .seq t₁ t₂, ω => eval t₂ (eval t₁ ω)
    | .ifEq x n body, (φ, c) =>
        if (φ x).head? = some n then eval body (φ, c) else (φ, c)
    | .normal _ body, ω => eval body ω
    | .forLoop x bodies, ω => evalBodyAt bodies (ω.1 x) ω
    | .rofLoop x bodies, ω => evalBodyAt bodies (ω.1 x).reverse ω

  /-- Evaluate a single indexed body `bodies.select i` on `BodyList`. -/
  def evalSingleBody : BodyList Reg → ℕ → State Reg → State Reg
    | .single b, _, ω => eval b ω
    | .cons b _, 0, ω => eval b ω
    | .cons _ rest, i + 1, ω => evalSingleBody rest i ω

  /-- Unfold a `BodyList` over a driving stack `s : Stack`. -/
  def evalBodyAt (bodies : BodyList Reg) : Stack → State Reg → State Reg
    | [], ω => ω
    | i :: tl, ω => evalBodyAt bodies tl (evalSingleBody bodies i ω)
end

/-- `evalSingleBody` coincides with `eval (bodies.select i)`. -/
theorem evalSingleBody_eq :
    (bodies : BodyList Reg) → (i : ℕ) → (ω : State Reg) →
      evalSingleBody bodies i ω = eval (bodies.select i) ω
  | .single _, _, _ => by simp [evalSingleBody]
  | .cons _ _, 0, _ => by simp [evalSingleBody]
  | .cons _ rest, j + 1, ω => by
      rw [evalSingleBody, BodyList.select_cons_succ]
      exact evalSingleBody_eq rest j ω

/-- Loop-unfolding evaluator `evalLoop` expressed via `eval (bodies.select i)`. -/
def evalLoop (bodies : BodyList Reg) : Stack → State Reg → State Reg
  | [], ω => ω
  | i :: tl, ω => evalLoop bodies tl (eval (bodies.select i) ω)

theorem evalBodyAt_eq_evalLoop (bodies : BodyList Reg) (s : Stack) (ω : State Reg) :
    evalBodyAt bodies s ω = evalLoop bodies s ω := by
  induction s generalizing ω with
  | nil => simp [evalBodyAt, evalLoop]
  | cons i tl ih =>
    rw [evalBodyAt, evalLoop, evalSingleBody_eq]
    exact ih _

@[simp]
theorem evalLoop_nil (bodies : BodyList Reg) (ω : State Reg) :
    evalLoop bodies [] ω = ω := by
  rfl

@[simp]
theorem evalLoop_cons (bodies : BodyList Reg) (i : ℕ) (tl : Stack) (ω : State Reg) :
    evalLoop bodies (i :: tl) ω = evalLoop bodies tl (eval (bodies.select i) ω) := by
  rfl

theorem evalLoop_append (bodies : BodyList Reg) (s₁ s₂ : Stack) (ω : State Reg) :
    evalLoop bodies (s₁ ++ s₂) ω = evalLoop bodies s₂ (evalLoop bodies s₁ ω) := by
  induction s₁ generalizing ω with
  | nil => rfl
  | cons i tl ih => simp [ih]

@[simp]
theorem eval_skip (ω : State Reg) : eval (.skip : RawTerm Reg) ω = ω := by
  simp [eval]

@[simp]
theorem eval_push (n : ℕ) (x : Reg) (φ : Store Reg) (c : ℕ) :
    eval (.push n x) (φ, c) =
      (Function.update φ x (pushOp n (φ x, c)).1, (pushOp n (φ x, c)).2) := by
  simp [eval]

@[simp]
theorem eval_pop (n : ℕ) (x : Reg) (φ : Store Reg) (c : ℕ) :
    eval (.pop n x) (φ, c) =
      (Function.update φ x (popOp n (φ x, c)).1, (popOp n (φ x, c)).2) := by
  simp [eval]

@[simp]
theorem eval_seq (t₁ t₂ : RawTerm Reg) (ω : State Reg) :
    eval (.seq t₁ t₂) ω = eval t₂ (eval t₁ ω) := by
  simp [eval]

@[simp]
theorem eval_normal (vars : List Reg) (body : RawTerm Reg) (ω : State Reg) :
    eval (.normal vars body) ω = eval body ω := by
  simp [eval]

theorem eval_ifEq (x : Reg) (n : ℕ) (body : RawTerm Reg) (φ : Store Reg) (c : ℕ) :
    eval (.ifEq x n body) (φ, c) =
      if (φ x).head? = some n then eval body (φ, c) else (φ, c) := by
  simp [eval]

theorem eval_forLoop (x : Reg) (bodies : BodyList Reg) (ω : State Reg) :
    eval (.forLoop x bodies) ω = evalLoop bodies (ω.1 x) ω := by
  rw [eval]
  exact evalBodyAt_eq_evalLoop bodies (ω.1 x) ω

theorem eval_rofLoop (x : Reg) (bodies : BodyList Reg) (ω : State Reg) :
    eval (.rofLoop x bodies) ω = evalLoop bodies (ω.1 x).reverse ω := by
  rw [eval]
  exact evalBodyAt_eq_evalLoop bodies (ω.1 x).reverse ω

private theorem evalLoop_iff_of_select (bs : BodyList Reg)
    (hsel : ∀ (i : ℕ) (ω ω' : State Reg), Eval (bs.select i) ω ω' ↔ eval (bs.select i) ω = ω')
    (s : Stack) {ω ω' : State Reg} :
    EvalLoop s bs ω ω' ↔ evalLoop bs s ω = ω' := by
  induction s generalizing ω ω' with
  | nil =>
      exact ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .base bs _⟩
  | cons i tl ih =>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · cases h with
        | step h1 h2 =>
          rw [evalLoop_cons, (hsel i _ _).mp h1, ih.mp h2]
      · subst h
        exact .step ((hsel i _ _).mpr rfl) (ih.mpr rfl)

mutual
  /-- Equivalence between deductive big-step `Eval` (`Fig. 1`) and total `eval` for all raw terms.
  -/
  theorem eval_iff : (t : RawTerm Reg) → {ω ω' : State Reg} → (Eval t ω ω' ↔ eval t ω = ω')
    | .skip, _, _ =>
        ⟨fun h ↦ by cases h; simp,
         fun h ↦ by subst h; rw [eval_skip]; exact .skip _⟩
    | .push n x, (φ, c), _ =>
        ⟨fun h ↦ by cases h with | push hp => simp [hp],
         fun h ↦ by
           subst h
           rw [eval_push]
           exact .push (Prod.mk.eta (p := pushOp n (φ x, c)))⟩
    | .pop n x, (φ, c), _ =>
        ⟨fun h ↦ by cases h with | pop hp => simp [hp],
         fun h ↦ by
           subst h
           rw [eval_pop]
           exact .pop (Prod.mk.eta (p := popOp n (φ x, c)))⟩
    | .seq t₁ t₂, _, _ =>
        ⟨fun h ↦ by
            cases h with
            | seq h₁ h₂ => rw [eval_seq, (eval_iff t₁).mp h₁, (eval_iff t₂).mp h₂],
         fun h ↦ by
            subst h
            rw [eval_seq]
            exact .seq ((eval_iff t₁).mpr rfl) ((eval_iff t₂).mpr rfl)⟩
    | .ifEq x n b, (φ, c), _ =>
        ⟨fun h ↦ by
            cases h with
            | if_eq hh hb =>
              rw [eval_ifEq]
              split_ifs
              exact (eval_iff b).mp hb
            | if_neq hh =>
              rw [eval_ifEq]
              split_ifs with hc
              · exact False.elim (hh hc)
              · rfl,
         fun h ↦ by
            subst h
            rw [eval_ifEq]
            split_ifs with hh
            · exact .if_eq hh ((eval_iff b).mpr rfl)
            · exact .if_neq hh⟩
    | .normal _ b, _, _ =>
        ⟨fun h ↦ by cases h with | normal hb => simpa using (eval_iff b).mp hb,
         fun h ↦ by
           subst h
           rw [eval_normal]
           exact .normal ((eval_iff b).mpr rfl)⟩
    | .forLoop x bs, ω, _ =>
        ⟨fun h ↦ by
            cases h with
            | for_loop hl =>
              rw [eval_forLoop]
              exact (evalLoop_iff_of_select bs (eval_select_iff bs) (ω.1 x)).mp hl,
         fun h ↦ by
            subst h
            rw [eval_forLoop]
            exact .for_loop ((evalLoop_iff_of_select bs (eval_select_iff bs) (ω.1 x)).mpr rfl)⟩
    | .rofLoop x bs, ω, _ =>
        ⟨fun h ↦ by
            cases h with
            | rof_loop hl =>
              rw [eval_rofLoop]
              exact (evalLoop_iff_of_select bs (eval_select_iff bs) (ω.1 x).reverse).mp hl,
         fun h ↦ by
            subst h
            rw [eval_rofLoop]
            exact .rof_loop
              ((evalLoop_iff_of_select bs (eval_select_iff bs) (ω.1 x).reverse).mpr rfl)⟩

  /-- Structural helper for `eval_iff` on `BodyList.select`. -/
  theorem eval_select_iff :
      (bs : BodyList Reg) → (i : ℕ) → (ω ω' : State Reg) →
        (Eval (bs.select i) ω ω' ↔ eval (bs.select i) ω = ω')
    | .single b, _, _, _ => eval_iff b
    | .cons b _, 0, _, _ => eval_iff b
    | .cons _ rest, j + 1, ω, ω' => eval_select_iff rest j ω ω'
end

/-- Equivalence between deductive `EvalLoop` and total `evalLoop`. -/
theorem evalLoop_iff (bs : BodyList Reg) (s : Stack) {ω ω' : State Reg} :
    EvalLoop s bs ω ω' ↔ evalLoop bs s ω = ω' :=
  evalLoop_iff_of_select bs (eval_select_iff bs) s

private theorem evalLoop_readOnly_of_select (bs : BodyList Reg) {x : Reg}
    (hsel : ∀ (i : ℕ) (ω : State Reg), (eval (bs.select i) ω).1 x = ω.1 x)
    (s : Stack) (ω : State Reg) :
    (evalLoop bs s ω).1 x = ω.1 x := by
  induction s generalizing ω with
  | nil => rfl
  | cons i tl ih => rw [evalLoop_cons, ih, hsel i ω]

mutual
  /-- Read-only preservation: if `t` does not write `x`, `eval t` preserves the stack in `x`. -/
  theorem eval_readOnly :
      (t : RawTerm Reg) → {x : Reg} → ¬ t.writes x → (ω : State Reg) → (eval t ω).1 x = ω.1 x
    | .skip, _, _, _ => by simp
    | .push _ y, x, hro, (φ, c) => by
        have hyx : x ≠ y := Ne.symm hro
        simp [Function.update_of_ne hyx]
    | .pop _ y, x, hro, (φ, c) => by
        have hyx : x ≠ y := Ne.symm hro
        simp [Function.update_of_ne hyx]
    | .seq t₁ t₂, _, hro, ω => by
        rw [RawTerm.writes, not_or] at hro
        rw [eval_seq, eval_readOnly t₂ hro.2, eval_readOnly t₁ hro.1]
    | .ifEq _ _ b, _, hro, (φ, c) => by
        rw [eval_ifEq]
        split_ifs
        · exact eval_readOnly b hro (φ, c)
        · rfl
    | .normal _ b, _, hro, ω => by
        rw [eval_normal]
        exact eval_readOnly b hro ω
    | .forLoop y bs, _, hro, ω => by
        rw [eval_forLoop]
        exact evalLoop_readOnly_of_select bs (eval_select_readOnly bs hro) (ω.1 y) ω
    | .rofLoop y bs, _, hro, ω => by
        rw [eval_rofLoop]
        exact evalLoop_readOnly_of_select bs (eval_select_readOnly bs hro) (ω.1 y).reverse ω

  /-- Structural helper for `eval_readOnly` on `BodyList.select`. -/
  theorem eval_select_readOnly :
      (bs : BodyList Reg) → {x : Reg} → ¬ bs.writes x → (i : ℕ) → (ω : State Reg) →
        (eval (bs.select i) ω).1 x = ω.1 x
    | .single b, _, hro, _, ω => eval_readOnly b hro ω
    | .cons b _, _, hro, 0, ω => eval_readOnly b (not_or.mp hro).1 ω
    | .cons _ rest, _, hro, j + 1, ω => eval_select_readOnly rest (not_or.mp hro).2 j ω
end

/-- Read-only preservation across `evalLoop`. -/
theorem evalLoop_readOnly (bs : BodyList Reg) {x : Reg} (hro : ¬ bs.writes x)
    (s : Stack) (ω : State Reg) :
    (evalLoop bs s ω).1 x = ω.1 x :=
  evalLoop_readOnly_of_select bs (eval_select_readOnly bs hro) s ω

private theorem evalLoop_agree_on_of_select {S : Reg → Prop} (bs : BodyList Reg)
    (hsel : ∀ (i : ℕ) (φ₁ φ₂ : Store Reg) (c : ℕ), (∀ x, S x → φ₁ x = φ₂ x) →
      (eval (bs.select i) (φ₁, c)).2 = (eval (bs.select i) (φ₂, c)).2 ∧
        ∀ x, S x → (eval (bs.select i) (φ₁, c)).1 x = (eval (bs.select i) (φ₂, c)).1 x)
    (s : Stack) (φ₁ φ₂ : Store Reg) (c : ℕ) (h : ∀ x, S x → φ₁ x = φ₂ x) :
    (evalLoop bs s (φ₁, c)).2 = (evalLoop bs s (φ₂, c)).2 ∧
      ∀ x, S x → (evalLoop bs s (φ₁, c)).1 x = (evalLoop bs s (φ₂, c)).1 x := by
  induction s generalizing φ₁ φ₂ c with
  | nil => exact ⟨rfl, h⟩
  | cons i tl ih =>
      have hstep := hsel i φ₁ φ₂ c h
      rcases e1 : eval (bs.select i) (φ₁, c) with ⟨φ₁', c₁'⟩
      rcases e2 : eval (bs.select i) (φ₂, c) with ⟨φ₂', c₂'⟩
      rw [e1, e2] at hstep
      rcases hstep with ⟨rfl, hsteps⟩
      simpa [evalLoop_cons, e1, e2] using ih φ₁' φ₂' c₁' hsteps

mutual
  /-- Evaluating `t` on two stores agreeing on a superset `S` of `t.occurs` preserves counter
  equality and agreement on `S`. -/
  theorem eval_agree_on {S : Reg → Prop} :
      (t : RawTerm Reg) → (∀ x, t.occurs x → S x) →
        ∀ (φ₁ φ₂ : Store Reg) (c : ℕ), (∀ x, S x → φ₁ x = φ₂ x) →
          (eval t (φ₁, c)).2 = (eval t (φ₂, c)).2 ∧
            ∀ x, S x → (eval t (φ₁, c)).1 x = (eval t (φ₂, c)).1 x
    | .skip, _, _, _, _, h => by
        rw [eval_skip, eval_skip]
        exact ⟨rfl, h⟩
    | .push n y, hS, φ₁, φ₂, c, h => by
        have hy : φ₁ y = φ₂ y := h y (hS y rfl)
        rw [eval_push, eval_push, hy]
        refine ⟨rfl, fun x hx ↦ ?_⟩
        dsimp only
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [Function.update_of_ne hxy, h x hx]
    | .pop n y, hS, φ₁, φ₂, c, h => by
        have hy : φ₁ y = φ₂ y := h y (hS y rfl)
        rw [eval_pop, eval_pop, hy]
        refine ⟨rfl, fun x hx ↦ ?_⟩
        dsimp only
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [Function.update_of_ne hxy, h x hx]
    | .seq t₁ t₂, hS, φ₁, φ₂, c, h => by
        have h1 := eval_agree_on t₁ (fun x hx ↦ hS x (.inl hx)) φ₁ φ₂ c h
        rcases e1 : eval t₁ (φ₁, c) with ⟨φ₁', c₁'⟩
        rcases e2 : eval t₁ (φ₂, c) with ⟨φ₂', c₂'⟩
        rw [e1, e2] at h1
        rcases h1 with ⟨rfl, h1s⟩
        simpa [eval_seq, e1, e2] using
          eval_agree_on t₂ (fun x hx ↦ hS x (.inr hx)) φ₁' φ₂' c₁' h1s
    | .ifEq y n b, hS, φ₁, φ₂, c, h => by
        have hy : φ₁ y = φ₂ y := h y (hS y (.inl rfl))
        rw [eval_ifEq, eval_ifEq, hy]
        split_ifs
        · exact eval_agree_on b (fun x hx ↦ hS x (.inr hx)) φ₁ φ₂ c h
        · exact ⟨rfl, h⟩
    | .normal _ b, hS, φ₁, φ₂, c, h => by
        simp only [eval_normal]
        exact eval_agree_on b (fun x hx ↦ hS x (.inr hx)) φ₁ φ₂ c h
    | .forLoop y bs, hS, φ₁, φ₂, c, h => by
        rw [eval_forLoop, eval_forLoop]
        have hy : φ₁ y = φ₂ y := h y (hS y (.inl rfl))
        dsimp only at hy ⊢
        rw [hy]
        exact evalLoop_agree_on_of_select bs
          (eval_select_agree_on bs (fun x hx ↦ hS x (.inr hx))) (φ₂ y) φ₁ φ₂ c h
    | .rofLoop y bs, hS, φ₁, φ₂, c, h => by
        rw [eval_rofLoop, eval_rofLoop]
        have hy : φ₁ y = φ₂ y := h y (hS y (.inl rfl))
        dsimp only at hy ⊢
        rw [hy]
        exact evalLoop_agree_on_of_select bs
          (eval_select_agree_on bs (fun x hx ↦ hS x (.inr hx))) (φ₂ y).reverse φ₁ φ₂ c h

  /-- Structural helper for `eval_agree_on` on `BodyList.select`. -/
  theorem eval_select_agree_on {S : Reg → Prop} :
      (bs : BodyList Reg) → (∀ x, bs.occurs x → S x) → (i : ℕ) →
        ∀ (φ₁ φ₂ : Store Reg) (c : ℕ), (∀ x, S x → φ₁ x = φ₂ x) →
          (eval (bs.select i) (φ₁, c)).2 = (eval (bs.select i) (φ₂, c)).2 ∧
            ∀ x, S x → (eval (bs.select i) (φ₁, c)).1 x = (eval (bs.select i) (φ₂, c)).1 x
    | .single b, hS, _, φ₁, φ₂, c, h => eval_agree_on b hS φ₁ φ₂ c h
    | .cons b _, hS, 0, φ₁, φ₂, c, h =>
        eval_agree_on b (fun x hx ↦ hS x (.inl hx)) φ₁ φ₂ c h
    | .cons _ rest, hS, j + 1, φ₁, φ₂, c, h =>
        eval_select_agree_on rest (fun x hx ↦ hS x (.inr hx)) j φ₁ φ₂ c h
end

/-- Locality / frame invariance: `eval t` depends only on `t.occurs` and leaves all non-occurring
registers unchanged. -/
theorem eval_frame {t : RawTerm Reg} {φ₁ φ₂ : Store Reg} {c : ℕ}
    (hagree : ∀ x, t.occurs x → φ₁ x = φ₂ x) :
    (eval t (φ₁, c)).2 = (eval t (φ₂, c)).2 ∧
      (∀ x, t.occurs x → (eval t (φ₁, c)).1 x = (eval t (φ₂, c)).1 x) ∧
      (∀ x, ¬ t.occurs x → (eval t (φ₂, c)).1 x = φ₂ x) := by
  rcases eval_agree_on t (fun _ h ↦ h) φ₁ φ₂ c hagree with ⟨hc, hs⟩
  exact ⟨hc, hs, fun x hno ↦ eval_readOnly t (mt (RawTerm.writes_imp_occurs t) hno) (φ₂, c)⟩

private theorem evalLoop_mapRegs_equiv_of_select {Reg' : Type*} [DecidableEq Reg'] (π : Reg ≃ Reg')
    (bs : BodyList Reg)
    (hsel : ∀ (i : ℕ) (φ : Store Reg) (c : ℕ),
      eval ((bs.select i).mapRegs π) (φ ∘ π.symm, c) =
        ((eval (bs.select i) (φ, c)).1 ∘ π.symm, (eval (bs.select i) (φ, c)).2))
    (s : Stack) (φ : Store Reg) (c : ℕ) :
    evalLoop (bs.mapRegs π) s (φ ∘ π.symm, c) =
      ((evalLoop bs s (φ, c)).1 ∘ π.symm, (evalLoop bs s (φ, c)).2) := by
  induction s generalizing φ c with
  | nil => rfl
  | cons i tl ih =>
      rcases e1 : eval (bs.select i) (φ, c) with ⟨φ', c'⟩
      rw [evalLoop_cons, evalLoop_cons, bs.select_mapRegs, hsel i φ c, e1, ih φ' c']

mutual
  /-- Equivariance of `eval` under a register equivalence $\pi : \mathrm{Reg} \simeq
  \mathrm{Reg}'$. -/
  theorem eval_mapRegs_equiv {Reg' : Type*} [DecidableEq Reg'] (π : Reg ≃ Reg') :
      (t : RawTerm Reg) → (φ : Store Reg) → (c : ℕ) →
        eval (t.mapRegs π) (φ ∘ π.symm, c) =
          ((eval t (φ, c)).1 ∘ π.symm, (eval t (φ, c)).2)
    | .skip, _, _ => by simp [RawTerm.mapRegs]
    | .push n x, φ, c => by
        simp only [RawTerm.mapRegs, eval_push, Function.comp_apply, π.symm_apply_apply]
        congr 1
        funext z
        by_cases hzx : z = π x
        · subst hzx; simp
        · have hne : π.symm z ≠ x := fun h ↦ hzx (by rw [← h, π.apply_symm_apply])
          simp [Function.update_of_ne hzx, Function.update_of_ne hne]
    | .pop n x, φ, c => by
        simp only [RawTerm.mapRegs, eval_pop, Function.comp_apply, π.symm_apply_apply]
        congr 1
        funext z
        by_cases hzx : z = π x
        · subst hzx; simp
        · have hne : π.symm z ≠ x := fun h ↦ hzx (by rw [← h, π.apply_symm_apply])
          simp [Function.update_of_ne hzx, Function.update_of_ne hne]
    | .seq t₁ t₂, φ, c => by
        rcases e1 : eval t₁ (φ, c) with ⟨φ', c'⟩
        simp [RawTerm.mapRegs, eval_seq, eval_mapRegs_equiv π t₁ φ c, e1,
          eval_mapRegs_equiv π t₂ φ' c']
    | .ifEq x n b, φ, c => by
        simp only [RawTerm.mapRegs, eval_ifEq, Function.comp_apply, π.symm_apply_apply]
        split_ifs
        · exact eval_mapRegs_equiv π b φ c
        · rfl
    | .normal _ b, φ, c => by
        simp only [RawTerm.mapRegs, eval_normal]
        exact eval_mapRegs_equiv π b φ c
    | .forLoop x bs, φ, c => by
        simp only [RawTerm.mapRegs, eval_forLoop, Function.comp_apply, π.symm_apply_apply]
        exact evalLoop_mapRegs_equiv_of_select π bs
          (eval_select_mapRegs_equiv π bs) (φ x) φ c
    | .rofLoop x bs, φ, c => by
        simp only [RawTerm.mapRegs, eval_rofLoop, Function.comp_apply, π.symm_apply_apply]
        exact evalLoop_mapRegs_equiv_of_select π bs
          (eval_select_mapRegs_equiv π bs) (φ x).reverse φ c

  /-- Structural helper for `eval_mapRegs_equiv` on `BodyList.select`. -/
  theorem eval_select_mapRegs_equiv {Reg' : Type*} [DecidableEq Reg'] (π : Reg ≃ Reg') :
      (bs : BodyList Reg) → (i : ℕ) → (φ : Store Reg) → (c : ℕ) →
        eval ((bs.select i).mapRegs π) (φ ∘ π.symm, c) =
          ((eval (bs.select i) (φ, c)).1 ∘ π.symm, (eval (bs.select i) (φ, c)).2)
    | .single b, _, φ, c => eval_mapRegs_equiv π b φ c
    | .cons b _, 0, φ, c => eval_mapRegs_equiv π b φ c
    | .cons _ rest, j + 1, φ, c => eval_select_mapRegs_equiv π rest j φ c
end

private theorem evalLoop_inv_evalLoop_of_select (bs : BodyList Reg)
    (hsel : ∀ (i : ℕ) (ω : State Reg), eval (bs.select i).inv (eval (bs.select i) ω) = ω)
    (s : Stack) (ω : State Reg) :
    evalLoop bs.inv s.reverse (evalLoop bs s ω) = ω := by
  induction s generalizing ω with
  | nil => rfl
  | cons i tl ih =>
      rw [evalLoop_cons, List.reverse_cons, evalLoop_append, ih, evalLoop_cons, evalLoop_nil,
        bs.select_inv]
      exact hsel i ω

mutual
  /-- Core operational inversion theorem (`forno.tex:159-160`): for every raw term `t` satisfying
  proviso (i) (`ProvisoReadOnlyLead`), evaluating `-t` after `t` restores the exact initial state
  `ω`. -/
  theorem eval_inv_eval :
      (t : RawTerm Reg) → t.ProvisoReadOnlyLead → (ω : State Reg) →
        eval t.inv (eval t ω) = ω
    | .skip, _, _ => by simp [RawTerm.inv]
    | .push n x, _, (φ, c) => by
        simp only [RawTerm.inv, eval_push, eval_pop, Function.update_self, Prod.mk.eta,
          popOp_pushOp]
        ext y
        · by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update_of_ne hy]
        · rfl
    | .pop n x, _, (φ, c) => by
        simp only [RawTerm.inv, eval_pop, eval_push, Function.update_self, Prod.mk.eta,
          pushOp_popOp]
        ext y
        · by_cases hy : y = x
          · subst hy; simp
          · simp [Function.update_of_ne hy]
        · rfl
    | .seq t₁ t₂, hro, ω => by
        simp only [RawTerm.inv, eval_seq]
        rw [eval_inv_eval t₂ hro.2, eval_inv_eval t₁ hro.1]
    | .ifEq x n b, hro, (φ, c) => by
        simp only [RawTerm.inv]
        by_cases hh : (φ x).head? = some n
        · simp only [eval_ifEq, hh, ↓reduceIte]
          rcases e1 : eval b (φ, c) with ⟨φ', c'⟩
          have hx : φ' x = φ x := by
            have := eval_readOnly b hro.1 (φ, c)
            simpa [e1] using this
          simp only [eval_ifEq, hx, hh, ↓reduceIte]
          rw [← e1]
          exact eval_inv_eval b hro.2 (φ, c)
        · simp [eval_ifEq, hh]
    | .normal _ b, hro, ω => by
        simp only [RawTerm.inv, eval_normal]
        exact eval_inv_eval b hro ω
    | .forLoop x bs, hro, ω => by
        rw [RawTerm.inv, eval_forLoop, eval_rofLoop, evalLoop_readOnly bs hro.1 (ω.1 x) ω]
        exact evalLoop_inv_evalLoop_of_select bs (eval_select_inv_eval bs hro.2) (ω.1 x) ω
    | .rofLoop x bs, hro, ω => by
        rw [RawTerm.inv, eval_rofLoop, eval_forLoop,
          evalLoop_readOnly bs hro.1 (ω.1 x).reverse ω]
        simpa [List.reverse_reverse] using
          evalLoop_inv_evalLoop_of_select bs (eval_select_inv_eval bs hro.2) (ω.1 x).reverse ω

  /-- Structural helper for `eval_inv_eval` on `BodyList.select`. -/
  theorem eval_select_inv_eval :
      (bs : BodyList Reg) → bs.ProvisoReadOnlyLead → (i : ℕ) → (ω : State Reg) →
        eval (bs.select i).inv (eval (bs.select i) ω) = ω
    | .single b, hro, _, ω => eval_inv_eval b hro ω
    | .cons b _, hro, 0, ω => eval_inv_eval b hro.1 ω
    | .cons _ rest, hro, j + 1, ω => eval_select_inv_eval rest hro.2 j ω
end

/-- Evaluating `t` after `-t` also restores `ω`, by `inv_inv`. -/
theorem eval_eval_inv {t : RawTerm Reg} (hro : t.ProvisoReadOnlyLead) (ω : State Reg) :
    eval t (eval t.inv ω) = ω := by
  have h1 := eval_inv_eval t.inv ((RawTerm.provisoReadOnlyLead_inv_iff t).mpr hro) ω
  simpa [RawTerm.inv_inv] using h1

/-- **`ForNo` is reversible (`forno.tex:159-160`)**: for every `t ∈ ForNo`, composing `t` with
`-t` evaluates to the identity on all states. -/
theorem eval_seq_inv {t : RawTerm Reg} (ht : t.IsForNo) (ω : State Reg) :
    Eval (t.seq t.inv) ω ω := by
  rw [eval_iff, eval_seq]
  exact eval_inv_eval t ht.2.1 ω

/-- Composing `-t` with `t` evaluates to the identity on all states for every `t ∈ ForNo`. -/
theorem eval_inv_seq {t : RawTerm Reg} (ht : t.IsForNo) (ω : State Reg) :
    Eval (t.inv.seq t) ω ω := by
  rw [eval_iff, eval_seq]
  exact eval_eval_inv ht.2.1 ω

/-- Relational reversibility of `ForNo`: $\langle T, \omega \rangle \Downarrow \omega'$ iff
$\langle -T, \omega' \rangle \Downarrow \omega$. -/
theorem reversibility_eval {t : RawTerm Reg} (ht : t.IsForNo) {ω ω' : State Reg} :
    Eval t ω ω' ↔ Eval t.inv ω' ω := by
  rw [eval_iff, eval_iff]
  constructor
  · rintro rfl
    exact eval_inv_eval t ht.2.1 ω
  · rintro rfl
    exact eval_eval_inv ht.2.1 ω'

end Semantics

end Papers.arxiv_2506_03382
