module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Work-Tape Two-Way Classical Machines and Binary-Counter Compiler

This module defines two-way read-only input, single read-write classical work-tape deterministic
machines (`ClassicalMachine`), matching the classical substrate of Definition 1 (`def:qtm`), and
a verified compiler from finite-control four-counter programs (`CounterProg`) into
`ClassicalMachine` storing all four counters in LSB-first binary on a single work tape over a
fixed finite alphabet (`WorkCell`, 162 symbols).
-/

public section

namespace Papers.arxiv_2505_08462

/-! ### Tape Symbols, Moves, and Single-Work-Tape Classical Machines -/

/-- Input tape symbols `α ∪ {⊳, ⊲}` with distinct left and right endmarkers. -/
inductive TapeSym (α : Type) : Type where
  | leftEnd : TapeSym α
  | sym : α → TapeSym α
  | rightEnd : TapeSym α
  deriving DecidableEq, Repr

/-- Two-way head movement direction `{-1, 0, 1}`. -/
inductive Move : Type where
  | left : Move
  | stay : Move
  | right : Move
  deriving DecidableEq, Repr

/-- Apply a head movement on `ℕ` (saturating at 0). -/
@[expose] def Move.apply (p : ℕ) : Move → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- Read the input tape `⊳ w ⊲` at position `pos` (`0` is `⊳`, `1..|w|` are `w`, `|w|+1` is `⊲`). -/
@[expose] def readInput {α : Type} (w : List α) (pos : ℕ) : TapeSym α :=
  if pos = 0 then .leftEnd
  else match w[pos - 1]? with
    | some a => .sym a
    | none => .rightEnd

theorem readInput_zero {α : Type} (w : List α) : readInput w 0 = .leftEnd := rfl

theorem readInput_of_lt {α : Type} (w : List α) {i : ℕ} (hi : i < w.length) :
    readInput w (i + 1) = .sym w[i] := by
  simp [readInput, hi]

theorem readInput_end {α : Type} (w : List α) : readInput w (w.length + 1) = .rightEnd := by
  simp [readInput]

/-- A deterministic two-way read-only input, single two-way read-write work-tape machine. -/
structure ClassicalMachine (α K : Type) where
  /-- Finite set of classical states. -/
  S : Type
  /-- `Fintype` instance for `S`. -/
  [fintypeS : Fintype S]
  /-- `DecidableEq` instance for `S`. -/
  [decEqS : DecidableEq S]
  /-- Blank work-tape symbol. -/
  blank : K
  /-- Initial state. -/
  s₀ : S
  /-- Accepting halting state. -/
  sAcc : S
  /-- Rejecting halting state. -/
  sRej : S
  /-- Accept and reject states are distinct. -/
  hAccNeRej : sAcc ≠ sRej
  /-- Transition function on non-halting states: `(s', κ', dI, dC)`. -/
  δ : S → TapeSym α → K → S × K × Move × Move

instance {α K : Type} (M : ClassicalMachine α K) : Fintype M.S := M.fintypeS
instance {α K : Type} (M : ClassicalMachine α K) : DecidableEq M.S := M.decEqS

/-- Configuration of a `ClassicalMachine`. -/
@[ext] structure Cfg {α K : Type} (M : ClassicalMachine α K) where
  /-- Current finite-control state. -/
  s : M.S
  /-- Input tape head position (`0` = left endmarker, `1..|w|` = input symbols). -/
  posI : ℕ
  /-- Work tape head position (`0`-indexed). -/
  posC : ℕ
  /-- Work tape contents as a function from cell index to symbol. -/
  tapeC : ℕ → K

/-- Initial configuration on any input. -/
@[expose] def ClassicalMachine.initCfg {α K : Type} (M : ClassicalMachine α K) : Cfg M where
  s := M.s₀
  posI := 0
  posC := 0
  tapeC := fun _ => M.blank

/-- Single step of a `ClassicalMachine` (halting states remain fixed). -/
@[expose] def ClassicalMachine.step {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (c : Cfg M) : Cfg M :=
  if c.s = M.sAcc ∨ c.s = M.sRej then c
  else
    let (s', κ', dI, dC) := M.δ c.s (readInput w c.posI) (c.tapeC c.posC)
    { s := s'
      posI := dI.apply c.posI
      posC := dC.apply c.posC
      tapeC := Function.update c.tapeC c.posC κ' }

/-- Check that a step does not attempt to move any head off the tape boundaries. -/
@[expose] def ClassicalMachine.SafeStep {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (c : Cfg M) : Prop :=
  c.posI ≤ w.length + 1 ∧
  (c.s ≠ M.sAcc → c.s ≠ M.sRej →
    let (_, _, dI, dC) := M.δ c.s (readInput w c.posI) (c.tapeC c.posC)
    (c.posI = 0 → dI ≠ .left) ∧
    (c.posI = w.length + 1 → dI ≠ .right) ∧
    (c.posC = 0 → dC ≠ .left))

/-- Run `M` for `t` steps from configuration `c`. -/
@[expose] def ClassicalMachine.run {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (t : ℕ) (c : Cfg M) : Cfg M :=
  (M.step w)^[t] c

theorem ClassicalMachine.run_zero {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (c : Cfg M) : M.run w 0 c = c := rfl

theorem ClassicalMachine.run_succ {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (t : ℕ) (c : Cfg M) :
    M.run w (t + 1) c = M.run w t (M.step w c) :=
  Function.iterate_succ_apply _ _ _

theorem ClassicalMachine.run_add {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (t₁ t₂ : ℕ) (c : Cfg M) :
    M.run w (t₁ + t₂) c = M.run w t₂ (M.run w t₁ c) := by
  rw [run, run, run, add_comm, Function.iterate_add_apply]

theorem ClassicalMachine.step_of_halt {α K : Type} (M : ClassicalMachine α K)
    (w : List α) {c : Cfg M} (h : c.s = M.sAcc ∨ c.s = M.sRej) :
    M.step w c = c := by
  simp [ClassicalMachine.step, h]

theorem ClassicalMachine.run_of_halt {α K : Type} (M : ClassicalMachine α K)
    (w : List α) {c : Cfg M} (h : c.s = M.sAcc ∨ c.s = M.sRej) (t : ℕ) :
    M.run w t c = c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ, step_of_halt M w h, ih]

/-- Execution trace certificate: starting from `c₁`, `M` reaches `c₂` in `t` steps, staying
within work-tape cells `< B` and respecting all tape boundaries at every intermediate step. -/
@[expose] def ClassicalMachine.Reaches {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (c₁ c₂ : Cfg M) (t B : ℕ) : Prop :=
  M.run w t c₁ = c₂ ∧
  (∀ r ≤ t, (M.run w r c₁).posC < B) ∧
  (∀ r < t, M.SafeStep w (M.run w r c₁))

theorem ClassicalMachine.Reaches.refl {α K : Type} {M : ClassicalMachine α K}
    {w : List α} {c : Cfg M} {B : ℕ} (hB : c.posC < B) :
    M.Reaches w c c 0 B :=
  ⟨rfl,
   fun r hr => by
     obtain rfl : r = 0 := by omega
     exact hB,
   fun _ h => by omega⟩

theorem ClassicalMachine.Reaches.trans {α K : Type} {M : ClassicalMachine α K}
    {w : List α} {c₁ c₂ c₃ : Cfg M} {t₁ t₂ B₁ B₂ : ℕ}
    (h₁ : M.Reaches w c₁ c₂ t₁ B₁) (h₂ : M.Reaches w c₂ c₃ t₂ B₂) :
    M.Reaches w c₁ c₃ (t₁ + t₂) (max B₁ B₂) := by
  refine ⟨by rw [M.run_add, h₁.1, h₂.1], fun r hr => ?_, fun r hr => ?_⟩
  · rcases le_or_gt r t₁ with hrt | hrt
    · exact lt_of_lt_of_le (h₁.2.1 r hrt) (le_max_left _ _)
    · have : r = t₁ + (r - t₁) := by omega
      rw [this, M.run_add, h₁.1]
      exact lt_of_lt_of_le (h₂.2.1 (r - t₁) (by omega)) (le_max_right _ _)
  · rcases lt_or_ge r t₁ with hrt | hrt
    · exact h₁.2.2 r hrt
    · have : r = t₁ + (r - t₁) := by omega
      rw [this, M.run_add, h₁.1]
      exact h₂.2.2 (r - t₁) (by omega)

theorem ClassicalMachine.Reaches.mono_space {α K : Type} {M : ClassicalMachine α K}
    {w : List α} {c₁ c₂ : Cfg M} {t B B' : ℕ} (h : M.Reaches w c₁ c₂ t B) (hB : B ≤ B') :
    M.Reaches w c₁ c₂ t B' :=
  ⟨h.1, fun r hr => lt_of_lt_of_le (h.2.1 r hr) hB, h.2.2⟩

theorem ClassicalMachine.Reaches.step_left {α K : Type} {M : ClassicalMachine α K}
    {w : List α} {c₁ c₂ : Cfg M} {t B : ℕ}
    (hpos : c₁.posC < B) (hsafe : M.SafeStep w c₁)
    (hrest : M.Reaches w (M.step w c₁) c₂ t B) :
    M.Reaches w c₁ c₂ (t + 1) B := by
  refine ⟨by rw [M.run_succ, hrest.1], fun r hr => ?_, fun r hr => ?_⟩
  · cases r with
    | zero => exact hpos
    | succ r => rw [M.run_succ]; exact hrest.2.1 r (by omega)
  · cases r with
    | zero => exact hsafe
    | succ r => rw [M.run_succ]; exact hrest.2.2 r (by omega)

/-! ### Four-Counter Two-Way Abstract Programs -/

/-- Instruction set for a four-counter two-way input machine. -/
inductive CounterInstr (α L : Type) : Type where
  | moveI : Move → L → CounterInstr α L
  | branchI : (TapeSym α → L) → CounterInstr α L
  | inc : Fin 4 → L → CounterInstr α L
  | decBranch : Fin 4 → L → L → CounterInstr α L
  | copy : Fin 4 → Fin 4 → L → CounterInstr α L
  | clear : Fin 4 → L → CounterInstr α L
  | div2 : Fin 4 → L → CounterInstr α L
  | mul2 : Fin 4 → L → CounterInstr α L

/-- A finite-control four-counter program over input alphabet `α`. -/
structure CounterProg (α : Type) where
  /-- Finite set of program labels. -/
  L : Type
  /-- `Fintype` instance for `L`. -/
  [fintypeL : Fintype L]
  /-- `DecidableEq` instance for `L`. -/
  [decEqL : DecidableEq L]
  /-- Initial label. -/
  init : L
  /-- Accepting halting label. -/
  acc : L
  /-- Rejecting halting label. -/
  rej : L
  hAccNeRej : acc ≠ rej
  /-- Instruction assigned to each program label. -/
  code : L → CounterInstr α L

instance {α : Type} (P : CounterProg α) : Fintype P.L := P.fintypeL
instance {α : Type} (P : CounterProg α) : DecidableEq P.L := P.decEqL

/-- Abstract state of a `CounterProg`. -/
@[ext] structure CounterState (L : Type) where
  /-- Current program label. -/
  lbl : L
  /-- Input tape head position (`0` = left endmarker, `1..|w|` = input symbols). -/
  posI : ℕ
  /-- Values of the four nonnegative integer counter registers. -/
  regs : Fin 4 → ℕ

/-- Initial abstract state. -/
@[expose] def CounterProg.initState {α : Type} (P : CounterProg α) : CounterState P.L where
  lbl := P.init
  posI := 0
  regs := fun _ => 0

/-- One abstract step of `P`. -/
@[expose] def CounterProg.step {α : Type} (P : CounterProg α) (w : List α)
    (st : CounterState P.L) : CounterState P.L :=
  if st.lbl = P.acc ∨ st.lbl = P.rej then st
  else match P.code st.lbl with
    | .moveI d next => { st with lbl := next, posI := d.apply st.posI }
    | .branchI f => { st with lbl := f (readInput w st.posI) }
    | .inc r next => { st with lbl := next, regs := Function.update st.regs r (st.regs r + 1) }
    | .decBranch r onZero onPos =>
      if st.regs r = 0 then { st with lbl := onZero }
      else { st with lbl := onPos, regs := Function.update st.regs r (st.regs r - 1) }
    | .copy src dst next =>
      { st with lbl := next, regs := Function.update st.regs dst (st.regs src) }
    | .clear r next =>
      { st with lbl := next, regs := Function.update st.regs r 0 }
    | .div2 r next =>
      { st with lbl := next, regs := Function.update st.regs r (st.regs r / 2) }
    | .mul2 r next =>
      { st with lbl := next, regs := Function.update st.regs r (2 * st.regs r) }

/-- Abstract input-head boundary safety of one step. -/
@[expose] def CounterProg.SafeStep {α : Type} (P : CounterProg α) (w : List α)
    (st : CounterState P.L) : Prop :=
  st.posI ≤ w.length + 1 ∧
  (st.lbl ≠ P.acc → st.lbl ≠ P.rej →
    match P.code st.lbl with
    | .moveI d _ => (st.posI = 0 → d ≠ .left) ∧ (st.posI = w.length + 1 → d ≠ .right)
    | _ => True)

/-- Maximum binary bit-length across all four registers. -/
@[expose] def maxRegSize (regs : Fin 4 → ℕ) : ℕ :=
  max (max (regs 0).size (regs 1).size) (max (regs 2).size (regs 3).size)

theorem size_le_maxRegSize (regs : Fin 4 → ℕ) (r : Fin 4) :
    (regs r).size ≤ maxRegSize regs := by
  unfold maxRegSize
  match r with
  | ⟨0, _⟩ => exact le_trans (le_max_left _ _) (le_max_left _ _)
  | ⟨1, _⟩ => exact le_trans (le_max_right _ _) (le_max_left _ _)
  | ⟨2, _⟩ => exact le_trans (le_max_left _ _) (le_max_right _ _)
  | ⟨3, _⟩ => exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Abstract multi-step run with uniform register-size bound `S` and step count `T`. -/
@[expose] def CounterProg.Reaches {α : Type} (P : CounterProg α) (w : List α)
    (st₁ st₂ : CounterState P.L) (T S : ℕ) : Prop :=
  (P.step w)^[T] st₁ = st₂ ∧
  (∀ k ≤ T, maxRegSize ((P.step w)^[k] st₁).regs ≤ S) ∧
  (∀ k < T, P.SafeStep w ((P.step w)^[k] st₁))

theorem CounterProg.Reaches.refl {α : Type} {P : CounterProg α} {w : List α}
    {st : CounterState P.L} {S : ℕ} (hS : maxRegSize st.regs ≤ S) :
    P.Reaches w st st 0 S :=
  ⟨rfl,
   fun k hk => by
     obtain rfl : k = 0 := by omega
     exact hS,
   fun _ h => by omega⟩

theorem CounterProg.Reaches.trans {α : Type} {P : CounterProg α} {w : List α}
    {st₁ st₂ st₃ : CounterState P.L} {T₁ T₂ S₁ S₂ : ℕ}
    (h₁ : P.Reaches w st₁ st₂ T₁ S₁) (h₂ : P.Reaches w st₂ st₃ T₂ S₂) :
    P.Reaches w st₁ st₃ (T₁ + T₂) (max S₁ S₂) := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁.1, h₂.1], fun k hk => ?_, fun k hk => ?_⟩
  · rcases le_or_gt k T₁ with hkt | hkt
    · exact (h₁.2.1 k hkt).trans (le_max_left _ _)
    · have : k = T₁ + (k - T₁) := by omega
      rw [this, add_comm, Function.iterate_add_apply, h₁.1]
      exact (h₂.2.1 (k - T₁) (by omega)).trans (le_max_right _ _)
  · rcases lt_or_ge k T₁ with hkt | hkt
    · exact h₁.2.2 k hkt
    · have : k = T₁ + (k - T₁) := by omega
      rw [this, add_comm, Function.iterate_add_apply, h₁.1]
      exact h₂.2.2 (k - T₁) (by omega)

theorem CounterProg.Reaches.single {α : Type} {P : CounterProg α} {w : List α}
    {st : CounterState P.L} {S : ℕ} (hsafe : P.SafeStep w st)
    (hS0 : maxRegSize st.regs ≤ S) (hS1 : maxRegSize (P.step w st).regs ≤ S) :
    P.Reaches w st (P.step w st) 1 S :=
  ⟨rfl,
   fun k hk => by
     rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
     · exact hS0
     · exact hS1,
   fun k hk => by
     obtain rfl : k = 0 := by omega
     exact hsafe⟩

/-! ### Compiling `CounterProg` into a Single-Work-Tape `ClassicalMachine` -/

/-- Work-tape cell: left-endmarker flag `isStart` plus 4 optional binary tracks. -/
abbrev WorkCell : Type := Bool × (Fin 4 → Option Bool)

/-- Blank work-tape cell. -/
@[expose] def workBlank : WorkCell := (false, fun _ => none)

/-- Update track `r` of a work cell. -/
@[expose] def WorkCell.setTrack (c : WorkCell) (r : Fin 4) (v : Option Bool) : WorkCell :=
  (c.1, Function.update c.2 r v)

/-- Compiled states of a `CounterProg`. -/
inductive CompState (L : Type) : Type where
  | boot : CompState L
  | atLbl : L → CompState L
  | rewind : L → CompState L
  | incCarry : Fin 4 → L → CompState L
  | decBorrow : Fin 4 → L → CompState L
  | decPeek : Fin 4 → L → CompState L
  | decWriteNone : Fin 4 → L → CompState L
  | decWriteFalse : Fin 4 → L → CompState L
  | copyGo : Fin 4 → Fin 4 → L → CompState L
  | clearGo : Fin 4 → L → CompState L
  | div2Right : Fin 4 → L → CompState L
  | div2Left : Fin 4 → Option Bool → L → CompState L
  | mul2Shift : Fin 4 → Bool → L → CompState L
  deriving DecidableEq

/-- Equivalence exhibiting finiteness of `CompState L`. -/
def compStateEquiv (L : Type) :
    CompState L ≃
      Unit ⊕ L ⊕ L ⊕ (Fin 4 × L) ⊕ (Fin 4 × L) ⊕ (Fin 4 × L) ⊕ (Fin 4 × L) ⊕ (Fin 4 × L) ⊕
      (Fin 4 × Fin 4 × L) ⊕ (Fin 4 × L) ⊕ (Fin 4 × L) ⊕ (Fin 4 × Option Bool × L) ⊕
      (Fin 4 × Bool × L) where
  toFun
    | .boot => Sum.inl ()
    | .atLbl l => Sum.inr (Sum.inl l)
    | .rewind l => Sum.inr (Sum.inr (Sum.inl l))
    | .incCarry r l => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l))))
    | .decBorrow r l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l)))))
    | .decPeek r l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l))))))
    | .decWriteNone r l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l)))))))
    | .decWriteFalse r l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l))))))))
    | .copyGo s d l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl (s, d, l)))))))))
    | .clearGo r l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inl (r, l))))))))))
    | .div2Right r l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inl (r, l)))))))))))
    | .div2Left r c l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, c, l))))))))))))
    | .mul2Shift r b l =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, b, l))))))))))))
  invFun
    | Sum.inl () => .boot
    | Sum.inr (Sum.inl l) => .atLbl l
    | Sum.inr (Sum.inr (Sum.inl l)) => .rewind l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l)))) => .incCarry r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l))))) => .decBorrow r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l)))))) => .decPeek r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l))))))) =>
        .decWriteNone r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, l)))))))) =>
        .decWriteFalse r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inl (s, d, l))))))))) => .copyGo s d l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (r, l)))))))))) => .clearGo r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inl (r, l))))))))))) => .div2Right r l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, c, l)))))))))))) => .div2Left r c l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, b, l)))))))))))) => .mul2Shift r b l
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | l | l | ⟨r, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ |
      ⟨s, d, l⟩ | ⟨r, l⟩ | ⟨r, l⟩ | ⟨r, c, l⟩ | ⟨r, b, l⟩ <;> rfl

instance {L : Type} [Fintype L] : Fintype (CompState L) :=
  Fintype.ofEquiv _ (compStateEquiv L).symm

/-- Transition function of the compiled single-work-tape classical machine. -/
@[expose] def compileDelta {α : Type} (P : CounterProg α)
    (s : CompState P.L) (σ : TapeSym α) (κ : WorkCell) :
    CompState P.L × WorkCell × Move × Move :=
  match s with
  | .boot => (.atLbl P.init, (true, κ.2), .stay, .stay)
  | .atLbl l =>
    if l = P.acc ∨ l = P.rej then (.atLbl l, κ, .stay, .stay)
    else match P.code l with
      | .moveI d next => (.atLbl next, κ, d, .stay)
      | .branchI f => (.atLbl (f σ), κ, .stay, .stay)
      | .inc r next => (.incCarry r next, κ, .stay, .stay)
      | .decBranch r onZero onPos =>
        match κ.2 r with
        | none => (.atLbl onZero, κ, .stay, .stay)
        | some _ => (.decBorrow r onPos, κ, .stay, .stay)
      | .copy src dst next => (.copyGo src dst next, κ, .stay, .stay)
      | .clear r next => (.clearGo r next, κ, .stay, .stay)
      | .div2 r next => (.div2Right r next, κ, .stay, .stay)
      | .mul2 r next =>
        match κ.2 r with
        | none => (.atLbl next, κ, .stay, .stay)
        | some b => (.mul2Shift r b next, κ.setTrack r (some false), .stay, .right)
  | .rewind next =>
    if κ.1 then (.atLbl next, κ, .stay, .stay)
    else (.rewind next, κ, .stay, .left)
  | .incCarry r next =>
    match κ.2 r with
    | some true => (.incCarry r next, κ.setTrack r (some false), .stay, .right)
    | _ =>
      let κ' := κ.setTrack r (some true)
      if κ.1 then (.atLbl next, κ', .stay, .stay)
      else (.rewind next, κ', .stay, .left)
  | .decBorrow r next =>
    match κ.2 r with
    | some false => (.decBorrow r next, κ.setTrack r (some true), .stay, .right)
    | _ => (.decPeek r next, κ, .stay, .right)
  | .decPeek r next =>
    match κ.2 r with
    | none => (.decWriteNone r next, κ, .stay, .left)
    | some _ => (.decWriteFalse r next, κ, .stay, .left)
  | .decWriteNone r next =>
    let κ' := κ.setTrack r none
    if κ.1 then (.atLbl next, κ', .stay, .stay)
    else (.rewind next, κ', .stay, .left)
  | .decWriteFalse r next =>
    let κ' := κ.setTrack r (some false)
    if κ.1 then (.atLbl next, κ', .stay, .stay)
    else (.rewind next, κ', .stay, .left)
  | .copyGo src dst next =>
    match κ.2 src, κ.2 dst with
    | none, none =>
      if κ.1 then (.atLbl next, κ, .stay, .stay)
      else (.rewind next, κ, .stay, .left)
    | v, _ => (.copyGo src dst next, κ.setTrack dst v, .stay, .right)
  | .clearGo r next =>
    match κ.2 r with
    | none =>
      if κ.1 then (.atLbl next, κ, .stay, .stay)
      else (.rewind next, κ, .stay, .left)
    | some _ => (.clearGo r next, κ.setTrack r none, .stay, .right)
  | .div2Right r next =>
    match κ.2 r with
    | none =>
      if κ.1 then (.atLbl next, κ, .stay, .stay)
      else (.div2Left r none next, κ, .stay, .left)
    | some _ => (.div2Right r next, κ, .stay, .right)
  | .div2Left r carry next =>
    let old := κ.2 r
    let κ' := κ.setTrack r carry
    if κ.1 then (.atLbl next, κ', .stay, .stay)
    else (.div2Left r old next, κ', .stay, .left)
  | .mul2Shift r carry next =>
    match κ.2 r with
    | none => (.rewind next, κ.setTrack r (some carry), .stay, .left)
    | some b => (.mul2Shift r b next, κ.setTrack r (some carry), .stay, .right)

/-- Compile a four-counter program into a genuine single-work-tape `ClassicalMachine`. -/
@[expose] def CounterProg.compile {α : Type} (P : CounterProg α) :
    ClassicalMachine α WorkCell where
  S := CompState P.L
  blank := workBlank
  s₀ := .boot
  sAcc := .atLbl P.acc
  sRej := .atLbl P.rej
  hAccNeRej h := P.hAccNeRej (CompState.atLbl.inj h)
  δ := compileDelta P

/-- Canonical LSB-first tape encoding of four natural-number registers. -/
@[expose] def encTape (regs : Fin 4 → ℕ) : ℕ → WorkCell :=
  fun i => (decide (i = 0), fun r => (regs r).bits[i]?)

/-! ### Public Characterization Lemmas -/

theorem Move.apply_eq (p : ℕ) (d : Move) :
    d.apply p = match d with | .left => p - 1 | .stay => p | .right => p + 1 := by
  cases d <;> rfl

theorem readInput_eq {α : Type} (w : List α) (pos : ℕ) :
    readInput w pos =
      if pos = 0 then .leftEnd
      else match w[pos - 1]? with | some a => .sym a | none => .rightEnd :=
  rfl

theorem ClassicalMachine.initCfg_eq {α K : Type} (M : ClassicalMachine α K) :
    M.initCfg = { s := M.s₀, posI := 0, posC := 0, tapeC := fun _ => M.blank } :=
  rfl

theorem ClassicalMachine.step_eq {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (c : Cfg M) :
    M.step w c =
      if c.s = M.sAcc ∨ c.s = M.sRej then c
      else
        let (s', κ', dI, dC) := M.δ c.s (readInput w c.posI) (c.tapeC c.posC)
        { s := s', posI := dI.apply c.posI, posC := dC.apply c.posC,
          tapeC := Function.update c.tapeC c.posC κ' } :=
  rfl

theorem ClassicalMachine.run_eq {α K : Type} (M : ClassicalMachine α K)
    (w : List α) (t : ℕ) (c : Cfg M) :
    M.run w t c = (M.step w)^[t] c :=
  rfl

theorem CounterProg.step_eq {α : Type} (P : CounterProg α) (w : List α)
    (st : CounterState P.L) :
    P.step w st =
      if st.lbl = P.acc ∨ st.lbl = P.rej then st
      else match P.code st.lbl with
        | .moveI d next => { st with lbl := next, posI := d.apply st.posI }
        | .branchI f => { st with lbl := f (readInput w st.posI) }
        | .inc r next =>
            { st with lbl := next, regs := Function.update st.regs r (st.regs r + 1) }
        | .decBranch r onZero onPos =>
            if st.regs r = 0 then { st with lbl := onZero }
            else { st with lbl := onPos, regs := Function.update st.regs r (st.regs r - 1) }
        | .copy src dst next =>
            { st with lbl := next, regs := Function.update st.regs dst (st.regs src) }
        | .clear r next =>
            { st with lbl := next, regs := Function.update st.regs r 0 }
        | .div2 r next =>
            { st with lbl := next, regs := Function.update st.regs r (st.regs r / 2) }
        | .mul2 r next =>
            { st with lbl := next, regs := Function.update st.regs r (2 * st.regs r) } :=
  rfl

theorem maxRegSize_eq (regs : Fin 4 → ℕ) :
    maxRegSize regs =
      max (max (regs 0).size (regs 1).size) (max (regs 2).size (regs 3).size) :=
  rfl

theorem workBlank_eq : workBlank = (false, fun _ => none) := rfl

theorem WorkCell.setTrack_eq (c : WorkCell) (r : Fin 4) (v : Option Bool) :
    c.setTrack r v = (c.1, Function.update c.2 r v) :=
  rfl

theorem compileDelta_eq {α : Type} (P : CounterProg α)
    (s : CompState P.L) (σ : TapeSym α) (κ : WorkCell) :
    compileDelta P s σ κ =
      match s with
      | .boot => (.atLbl P.init, (true, κ.2), .stay, .stay)
      | .atLbl l =>
        if l = P.acc ∨ l = P.rej then (.atLbl l, κ, .stay, .stay)
        else match P.code l with
          | .moveI d next => (.atLbl next, κ, d, .stay)
          | .branchI f => (.atLbl (f σ), κ, .stay, .stay)
          | .inc r next => (.incCarry r next, κ, .stay, .stay)
          | .decBranch r onZero onPos =>
            match κ.2 r with
            | none => (.atLbl onZero, κ, .stay, .stay)
            | some _ => (.decBorrow r onPos, κ, .stay, .stay)
          | .copy src dst next => (.copyGo src dst next, κ, .stay, .stay)
          | .clear r next => (.clearGo r next, κ, .stay, .stay)
          | .div2 r next => (.div2Right r next, κ, .stay, .stay)
          | .mul2 r next =>
            match κ.2 r with
            | none => (.atLbl next, κ, .stay, .stay)
            | some b => (.mul2Shift r b next, κ.setTrack r (some false), .stay, .right)
      | .rewind next =>
        if κ.1 then (.atLbl next, κ, .stay, .stay)
        else (.rewind next, κ, .stay, .left)
      | .incCarry r next =>
        match κ.2 r with
        | some true => (.incCarry r next, κ.setTrack r (some false), .stay, .right)
        | _ =>
          let κ' := κ.setTrack r (some true)
          if κ.1 then (.atLbl next, κ', .stay, .stay)
          else (.rewind next, κ', .stay, .left)
      | .decBorrow r next =>
        match κ.2 r with
        | some false => (.decBorrow r next, κ.setTrack r (some true), .stay, .right)
        | _ => (.decPeek r next, κ, .stay, .right)
      | .decPeek r next =>
        match κ.2 r with
        | none => (.decWriteNone r next, κ, .stay, .left)
        | some _ => (.decWriteFalse r next, κ, .stay, .left)
      | .decWriteNone r next =>
        let κ' := κ.setTrack r none
        if κ.1 then (.atLbl next, κ', .stay, .stay)
        else (.rewind next, κ', .stay, .left)
      | .decWriteFalse r next =>
        let κ' := κ.setTrack r (some false)
        if κ.1 then (.atLbl next, κ', .stay, .stay)
        else (.rewind next, κ', .stay, .left)
      | .copyGo src dst next =>
        match κ.2 src, κ.2 dst with
        | none, none =>
          if κ.1 then (.atLbl next, κ, .stay, .stay)
          else (.rewind next, κ, .stay, .left)
        | v, _ => (.copyGo src dst next, κ.setTrack dst v, .stay, .right)
      | .clearGo r next =>
        match κ.2 r with
        | none =>
          if κ.1 then (.atLbl next, κ, .stay, .stay)
          else (.rewind next, κ, .stay, .left)
        | some _ => (.clearGo r next, κ.setTrack r none, .stay, .right)
      | .div2Right r next =>
        match κ.2 r with
        | none =>
          if κ.1 then (.atLbl next, κ, .stay, .stay)
          else (.div2Left r none next, κ, .stay, .left)
        | some _ => (.div2Right r next, κ, .stay, .right)
      | .div2Left r carry next =>
        let old := κ.2 r
        let κ' := κ.setTrack r carry
        if κ.1 then (.atLbl next, κ', .stay, .stay)
        else (.div2Left r old next, κ', .stay, .left)
      | .mul2Shift r carry next =>
        match κ.2 r with
        | none => (.rewind next, κ.setTrack r (some carry), .stay, .left)
        | some b => (.mul2Shift r b next, κ.setTrack r (some carry), .stay, .right) :=
  rfl

theorem CounterProg.compile_blank {α : Type} (P : CounterProg α) :
    P.compile.blank = workBlank := rfl

theorem CounterProg.compile_s₀ {α : Type} (P : CounterProg α) :
    P.compile.s₀ = .boot := rfl

theorem CounterProg.compile_sAcc {α : Type} (P : CounterProg α) :
    P.compile.sAcc = .atLbl P.acc := rfl

theorem CounterProg.compile_sRej {α : Type} (P : CounterProg α) :
    P.compile.sRej = .atLbl P.rej := rfl

theorem CounterProg.compile_δ {α : Type} (P : CounterProg α) :
    P.compile.δ = compileDelta P := rfl

theorem CounterProg.compile_initCfg_eq {α : Type} (P : CounterProg α) :
    P.compile.initCfg = { s := .boot, posI := 0, posC := 0, tapeC := fun _ => workBlank } :=
  rfl

theorem CounterProg.compile_step_eq {α : Type} (P : CounterProg α) (w : List α)
    (s : CompState P.L) (posI posC : ℕ) (tapeC : ℕ → WorkCell) :
    P.compile.step w ⟨s, posI, posC, tapeC⟩ =
      if s = .atLbl P.acc ∨ s = .atLbl P.rej then ⟨s, posI, posC, tapeC⟩
      else
        let (s', κ', dI, dC) := compileDelta P s (readInput w posI) (tapeC posC)
        { s := s', posI := dI.apply posI, posC := dC.apply posC,
          tapeC := Function.update tapeC posC κ' } :=
  rfl

theorem encTape_eq (regs : Fin 4 → ℕ) (i : ℕ) :
    encTape regs i = (decide (i = 0), fun r => (regs r).bits[i]?) :=
  rfl

end Papers.arxiv_2505_08462
