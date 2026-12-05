module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.Complexity
public import Mathlib.Data.FinEnum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Binary and General-Alphabet Right-Infinite Nondeterministic Turing Machines

This module formalizes the single right-infinite binary-alphabet nondeterministic Turing machines
of Larrauri (`arXiv:2504.04639`, Appendix A, `main.tex:3190-3195, 3229-3259`), their immortality
and infinite-run predicates, the search problems `R_M` (`tmRunSearch`) and `R_M^1` (`tmRunSearch1`),
and the general-alphabet nondeterministic single-tape machine interface (`BigNTM`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Binary Right-Infinite Nondeterministic Turing Machines (`main.tex:3190-3195`) -/

/-- Head movement direction `{L, R}` of a binary right-infinite Turing machine (`main.tex:3191`). -/
inductive NTMDir where
  /-- Move left (clamping at tape cell `0`). -/
  | L
  /-- Move right. -/
  | R
  deriving DecidableEq

instance : Fintype NTMDir :=
  ⟨{.L, .R}, fun d => by cases d <;> simp⟩

instance : FinEnum NTMDir :=
  FinEnum.ofList [.L, .R] fun d => by cases d <;> simp

/-- Apply an `NTMDir` head movement to a nonnegative tape index. -/
@[expose] def NTMDir.apply : NTMDir → ℕ → ℕ
  | .L, i => i.pred
  | .R, i => i + 1

@[simp] theorem NTMDir.apply_L (i : ℕ) : NTMDir.L.apply i = i - 1 := Nat.pred_eq_sub_one
@[simp] theorem NTMDir.apply_R (i : ℕ) : NTMDir.R.apply i = i + 1 := rfl

/-- A finite nondeterministic Turing machine on a single right-infinite tape over the binary
alphabet `{0, 1, □}` (`Option Bool`, where `none = □`, `some false = 0`, `some true = 1`)
(`main.tex:3190-3191`). -/
structure BinNTM where
  /-- Finite state set `Q`. -/
  Q : Type
  /-- Finiteness of `Q`. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality on `Q`. -/
  [decEqQ : DecidableEq Q]
  /-- Initial state `q_0`. -/
  q0 : Q
  /-- Accepting state `q_+`. -/
  qAcc : Q
  /-- Rejecting state `q_-`. -/
  qRej : Q
  /-- Distinctness `q_+ ≠ q_-`. -/
  hAccNeRej : qAcc ≠ qRej
  /-- Nondeterministic transition relation `Δ ⊆ (Q × Ω) × (Q × Ω × {L, R})`. -/
  trans : Q → Option Bool → List (Q × Option Bool × NTMDir)

instance instFintypeBinNTMQ (M : BinNTM) : Fintype M.Q := M.fintypeQ

instance instDecidableEqBinNTMQ (M : BinNTM) : DecidableEq M.Q := M.decEqQ

/-- Transition tuple `(q, a, q', a', d)` of a `BinNTM`. -/
abbrev BinNTM.Trans (M : BinNTM) : Type :=
  M.Q × Option Bool × M.Q × Option Bool × NTMDir

/-- Canonical bitstring encoding of transitions of a fixed `BinNTM`. -/
noncomputable def BinNTM.encTrans (M : BinNTM) : M.Trans ↪ List Bool :=
  encFinite M.Trans

/-- Configuration `(tape, head, state)` of a `BinNTM`. -/
structure NTMCfg (M : BinNTM) where
  /-- Right-infinite binary tape (`none = □`). -/
  tape : ℕ → Option Bool
  /-- Head position (`0` = leftmost cell). -/
  head : ℕ
  /-- Control state. -/
  state : M.Q

/-- Initial tape of a `BinNTM` on binary input word `x : List Bool`. -/
@[expose] def ntmInitTape (x : List Bool) (i : ℕ) : Option Bool := x[i]?

@[simp] theorem ntmInitTape_nil (i : ℕ) : ntmInitTape [] i = none := rfl
@[simp] theorem ntmInitTape_cons_zero (b : Bool) (xs : List Bool) :
    ntmInitTape (b :: xs) 0 = some b := rfl
@[simp] theorem ntmInitTape_cons_succ (b : Bool) (xs : List Bool) (i : ℕ) :
    ntmInitTape (b :: xs) (i + 1) = ntmInitTape xs i := rfl

theorem ntmInitTape_of_lt (x : List Bool) {i : ℕ} (hi : i < x.length) :
    ntmInitTape x i = some x[i] := List.getElem?_eq_getElem hi

theorem ntmInitTape_of_ge (x : List Bool) {i : ℕ} (hi : x.length ≤ i) :
    ntmInitTape x i = none := List.getElem?_eq_none hi

theorem ntmInitTape_of_getElem?_some {x : List Bool} {i : ℕ} {b : Bool} (h : x[i]? = some b) :
    ntmInitTape x i = some b := h

theorem ntmInitTape_of_getElem?_none {x : List Bool} {i : ℕ} (h : x[i]? = none) :
    ntmInitTape x i = none := h

/-- Initial configuration of `M` on binary input word `x : List Bool`. -/
@[expose, simps] def BinNTM.initCfg (M : BinNTM) (x : List Bool) : NTMCfg M :=
  ⟨ntmInitTape x, 0, M.q0⟩

/-- Apply one transition `(q', a', d)` to a `BinNTM` configuration. -/
@[expose, simps] def BinNTM.stepCfg (M : BinNTM) (c : NTMCfg M) (q' : M.Q) (a' : Option Bool)
    (d : NTMDir) : NTMCfg M :=
  { tape := fun i => if i = c.head then a' else c.tape i
    head := d.apply c.head
    state := q' }

theorem BinNTM.stepCfg_L_eq_mk {M : BinNTM} {tp0 : ℕ → Option Bool} {hd0 : ℕ} {st0 : M.Q}
    {q' : M.Q} {a' : Option Bool} {tp : ℕ → Option Bool} {hd : ℕ} {st : M.Q}
    (htp : (fun i => if i = hd0 then a' else tp0 i) = tp)
    (hhd : hd0 - 1 = hd) (hst : q' = st) :
    M.stepCfg ⟨tp0, hd0, st0⟩ q' a' .L = ⟨tp, hd, st⟩ := by
  subst htp hhd hst; rfl

theorem BinNTM.stepCfg_R_eq_mk {M : BinNTM} {tp0 : ℕ → Option Bool} {hd0 : ℕ} {st0 : M.Q}
    {q' : M.Q} {a' : Option Bool} {tp : ℕ → Option Bool} {hd : ℕ} {st : M.Q}
    (htp : (fun i => if i = hd0 then a' else tp0 i) = tp)
    (hhd : hd0 + 1 = hd) (hst : q' = st) :
    M.stepCfg ⟨tp0, hd0, st0⟩ q' a' .R = ⟨tp, hd, st⟩ := by
  subst htp hhd hst; rfl

/-- End configuration reached after applying a list of transitions from `c`. -/
@[expose] def BinNTM.execCfg (M : BinNTM) : NTMCfg M → List M.Trans → NTMCfg M
  | c, [] => c
  | c, (_, _, q', a', d) :: rest => M.execCfg (M.stepCfg c q' a' d) rest

@[simp] theorem BinNTM.execCfg_nil (M : BinNTM) (c : NTMCfg M) : M.execCfg c [] = c := rfl
@[simp] theorem BinNTM.execCfg_cons (M : BinNTM) (c : NTMCfg M) (q : M.Q) (a : Option Bool)
    (q' : M.Q) (a' : Option Bool) (d : NTMDir) (rest : List M.Trans) :
    M.execCfg c ((q, a, q', a', d) :: rest) = M.execCfg (M.stepCfg c q' a' d) rest := rfl

/-- A list of transitions forms a valid run of `M` starting from configuration `c`. -/
@[expose] def BinNTM.ValidRunFrom (M : BinNTM) : NTMCfg M → List M.Trans → Prop
  | _, [] => True
  | c, (q, a, q', a', d) :: rest =>
    q = c.state ∧ a = c.tape c.head ∧ (q', a', d) ∈ M.trans q a ∧
      M.ValidRunFrom (M.stepCfg c q' a' d) rest

@[simp] theorem BinNTM.validRunFrom_nil (M : BinNTM) (c : NTMCfg M) :
    M.ValidRunFrom c [] = True := rfl

theorem BinNTM.validRunFrom_cons_iff (M : BinNTM) (c : NTMCfg M) (q : M.Q) (a : Option Bool)
    (q' : M.Q) (a' : Option Bool) (d : NTMDir) (rest : List M.Trans) :
    M.ValidRunFrom c ((q, a, q', a', d) :: rest) ↔
      q = c.state ∧ a = c.tape c.head ∧ (q', a', d) ∈ M.trans q a ∧
        M.ValidRunFrom (M.stepCfg c q' a' d) rest := Iff.rfl

/-- A list of transitions forms a valid run of `M` on input `x : List Bool`. -/
@[expose] def BinNTM.ValidRun (M : BinNTM) (x : List Bool) (deltas : List M.Trans) : Prop :=
  M.ValidRunFrom (M.initCfg x) deltas

theorem BinNTM.validRunFrom_append {M : BinNTM} {c : NTMCfg M} {l₁ l₂ : List M.Trans} :
    M.ValidRunFrom c (l₁ ++ l₂) ↔
      M.ValidRunFrom c l₁ ∧ M.ValidRunFrom (M.execCfg c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [BinNTM.ValidRunFrom, BinNTM.execCfg]
  | cons tr rest ih =>
    rcases tr with ⟨q, a, q', a', d⟩
    simp only [List.cons_append, BinNTM.ValidRunFrom, BinNTM.execCfg, ih, and_assoc]

theorem BinNTM.validRun_append {M : BinNTM} {x : List Bool} {l₁ l₂ : List M.Trans} :
    M.ValidRun x (l₁ ++ l₂) ↔
      M.ValidRun x l₁ ∧ M.ValidRunFrom (M.execCfg (M.initCfg x) l₁) l₂ :=
  M.validRunFrom_append

theorem BinNTM.execCfg_append {M : BinNTM} {c : NTMCfg M} {l₁ l₂ : List M.Trans} :
    M.execCfg c (l₁ ++ l₂) = M.execCfg (M.execCfg c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons tr rest ih =>
    rcases tr with ⟨q, a, q', a', d⟩
    exact ih

theorem BinNTM.validRunFrom_take {M : BinNTM} {c : NTMCfg M} {l : List M.Trans}
    (h : M.ValidRunFrom c l) (n : ℕ) : M.ValidRunFrom c (l.take n) := by
  have hEq : l = l.take n ++ l.drop n := (List.take_append_drop n l).symm
  rw [hEq, BinNTM.validRunFrom_append] at h
  exact h.1

/-- `M` has an infinite run starting from input `x : List Bool` (`main.tex:3191`). -/
@[expose] def BinNTM.HasInfiniteRun (M : BinNTM) (x : List Bool) : Prop :=
  ∃ δ : ℕ → M.Trans, ∀ n : ℕ, M.ValidRun x ((List.range n).map δ)

/-- `M` is *immortal* if it has an infinite run starting from every binary input word
(`main.tex:3191`). -/
@[expose] def BinNTM.Immortal (M : BinNTM) : Prop :=
  ∀ x : List Bool, M.HasInfiniteRun x

/-- `M` has an infinite run starting from the empty input (`main.tex:3231`). -/
@[expose] def BinNTM.HasInfiniteRunEmpty (M : BinNTM) : Prop :=
  M.HasInfiniteRun []

/-- The total search problem `R_M` (`main.tex:3229-3231`): given `(x, 1^n)`, output an `n`-step
valid run of `M` on input `x`. -/
@[expose] noncomputable def tmRunSearch (M : BinNTM) : PromiseSearchProblem (List Bool × ℕ) where
  Promise _ := True
  Sol p w := ∃ deltas : List M.Trans,
    deltas.length = p.2 ∧ M.ValidRun p.1 deltas ∧ w = encList M.encTrans deltas

/-- The tally search problem `R_M^1` (`main.tex:3231`): given `1^n`, output an `n`-step valid run
of `M` on the empty input. -/
@[expose] noncomputable def tmRunSearch1 (M : BinNTM) : PromiseSearchProblem ℕ where
  Promise _ := True
  Sol n w := ∃ deltas : List M.Trans,
    deltas.length = n ∧ M.ValidRun [] deltas ∧ w = encList M.encTrans deltas

/-! ### General-Alphabet Nondeterministic Single-Tape Machine (`BigNTM`) -/

/-- A right-infinite single-tape nondeterministic Turing machine over an arbitrary finite tape
alphabet `Sym` with head moves `{left, stay, right}`. -/
structure BigNTM where
  /-- Finite tape alphabet. -/
  Sym : Type
  /-- Finiteness of `Sym`. -/
  [fintypeSym : Fintype Sym]
  /-- Decidable equality on `Sym`. -/
  [decEqSym : DecidableEq Sym]
  /-- Finite state set. -/
  Q : Type
  /-- Finiteness of `Q`. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality on `Q`. -/
  [decEqQ : DecidableEq Q]
  /-- Blank tape symbol. -/
  blank : Sym
  /-- Embedding of binary input bits into `Sym`. -/
  ofBool : Bool → Sym
  /-- Initial state. -/
  q0 : Q
  /-- Nondeterministic transitions. -/
  trans : Q → Sym → List (Q × Sym × OneMove)

instance instFintypeBigNTMSym (B : BigNTM) : Fintype B.Sym := B.fintypeSym

instance instDecidableEqBigNTMSym (B : BigNTM) : DecidableEq B.Sym := B.decEqSym

instance instFintypeBigNTMQ (B : BigNTM) : Fintype B.Q := B.fintypeQ

instance instDecidableEqBigNTMQ (B : BigNTM) : DecidableEq B.Q := B.decEqQ

/-- Transition tuple `(q, a, q', a', mv)` of a `BigNTM`. -/
abbrev BigNTM.Trans (B : BigNTM) : Type :=
  B.Q × B.Sym × B.Q × B.Sym × OneMove

/-- Configuration of a `BigNTM`. -/
structure BigCfg (B : BigNTM) where
  /-- Right-infinite tape over `B.Sym`. -/
  tape : ℕ → B.Sym
  /-- Head position. -/
  head : ℕ
  /-- Control state. -/
  state : B.Q

/-- Initial tape of `B` on binary input `x : List Bool`. -/
@[expose] def BigNTM.initTape (B : BigNTM) (x : List Bool) (i : ℕ) : B.Sym :=
  match x[i]? with
  | none => B.blank
  | some b => B.ofBool b

@[simp] theorem BigNTM.initTape_nil (B : BigNTM) (i : ℕ) : B.initTape [] i = B.blank := rfl
@[simp] theorem BigNTM.initTape_cons_zero (B : BigNTM) (b : Bool) (xs : List Bool) :
    B.initTape (b :: xs) 0 = B.ofBool b := rfl
@[simp] theorem BigNTM.initTape_cons_succ (B : BigNTM) (b : Bool) (xs : List Bool) (i : ℕ) :
    B.initTape (b :: xs) (i + 1) = B.initTape xs i := rfl

theorem BigNTM.initTape_of_lt (B : BigNTM) (x : List Bool) {i : ℕ} (hi : i < x.length) :
    B.initTape x i = B.ofBool x[i] := by
  unfold BigNTM.initTape; rw [List.getElem?_eq_getElem hi]

theorem BigNTM.initTape_of_ge (B : BigNTM) (x : List Bool) {i : ℕ} (hi : x.length ≤ i) :
    B.initTape x i = B.blank := by
  unfold BigNTM.initTape; rw [List.getElem?_eq_none hi]

theorem BigNTM.initTape_of_getElem?_some (B : BigNTM) {x : List Bool} {i : ℕ} {b : Bool}
    (h : x[i]? = some b) : B.initTape x i = B.ofBool b := by
  unfold BigNTM.initTape; rw [h]

theorem BigNTM.initTape_of_getElem?_none (B : BigNTM) {x : List Bool} {i : ℕ}
    (h : x[i]? = none) : B.initTape x i = B.blank := by
  unfold BigNTM.initTape; rw [h]

/-- Initial configuration of `B` on binary input `x`. -/
@[expose, simps] def BigNTM.initCfg (B : BigNTM) (x : List Bool) : BigCfg B :=
  ⟨B.initTape x, 0, B.q0⟩

theorem BigNTM.initCfg_tape_eq (B : BigNTM) (x : List Bool) :
    (B.initCfg x).tape = B.initTape x := rfl

/-- Apply one `BigNTM` transition to a configuration. -/
@[expose, simps] def BigNTM.stepCfg (B : BigNTM) (c : BigCfg B) (q' : B.Q) (a' : B.Sym)
    (mv : OneMove) : BigCfg B :=
  { tape := fun i => if i = c.head then a' else c.tape i
    head := mv.apply c.head
    state := q' }

/-- End configuration reached after applying a list of `BigNTM` transitions. -/
@[expose] def BigNTM.execCfg (B : BigNTM) : BigCfg B → List B.Trans → BigCfg B
  | c, [] => c
  | c, (_, _, q', a', mv) :: rest => B.execCfg (B.stepCfg c q' a' mv) rest

@[simp] theorem BigNTM.execCfg_nil (B : BigNTM) (c : BigCfg B) : B.execCfg c [] = c := rfl
@[simp] theorem BigNTM.execCfg_cons (B : BigNTM) (c : BigCfg B) (q : B.Q) (a : B.Sym)
    (q' : B.Q) (a' : B.Sym) (mv : OneMove) (rest : List B.Trans) :
    B.execCfg c ((q, a, q', a', mv) :: rest) = B.execCfg (B.stepCfg c q' a' mv) rest := rfl

/-- Valid `BigNTM` run from configuration `c`. -/
@[expose] def BigNTM.ValidRunFrom (B : BigNTM) : BigCfg B → List B.Trans → Prop
  | _, [] => True
  | c, (q, a, q', a', mv) :: rest =>
    q = c.state ∧ a = c.tape c.head ∧ (q', a', mv) ∈ B.trans q a ∧
      B.ValidRunFrom (B.stepCfg c q' a' mv) rest

@[simp] theorem BigNTM.validRunFrom_nil (B : BigNTM) (c : BigCfg B) :
    B.ValidRunFrom c [] = True := rfl

/-- Valid `BigNTM` run on binary input `x`. -/
@[expose] def BigNTM.ValidRun (B : BigNTM) (x : List Bool) (deltas : List B.Trans) : Prop :=
  B.ValidRunFrom (B.initCfg x) deltas

theorem BigNTM.validRunFrom_append {B : BigNTM} {c : BigCfg B} {l₁ l₂ : List B.Trans} :
    B.ValidRunFrom c (l₁ ++ l₂) ↔
      B.ValidRunFrom c l₁ ∧ B.ValidRunFrom (B.execCfg c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [BigNTM.ValidRunFrom, BigNTM.execCfg]
  | cons tr rest ih =>
    rcases tr with ⟨q, a, q', a', mv⟩
    simp only [List.cons_append, BigNTM.ValidRunFrom, BigNTM.execCfg, ih, and_assoc]

theorem BigNTM.validRun_append {B : BigNTM} {x : List Bool} {l₁ l₂ : List B.Trans} :
    B.ValidRun x (l₁ ++ l₂) ↔
      B.ValidRun x l₁ ∧ B.ValidRunFrom (B.execCfg (B.initCfg x) l₁) l₂ :=
  B.validRunFrom_append

/-- Infinite run of a `BigNTM` on binary input `x`. -/
@[expose] def BigNTM.HasInfiniteRun (B : BigNTM) (x : List Bool) : Prop :=
  ∃ δ : ℕ → B.Trans, ∀ n : ℕ, B.ValidRun x ((List.range n).map δ)

/-- Immortality of a `BigNTM`. -/
@[expose] def BigNTM.Immortal (B : BigNTM) : Prop :=
  ∀ x : List Bool, B.HasInfiniteRun x

end Papers.arxiv_2504_04639
