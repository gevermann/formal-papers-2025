module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Thibault, Joseph Lenormand, Catalin
   Hritcu, "Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation
   Proofs", arXiv:2503.19609, https://arxiv.org/abs/2503.19609. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Cslib.Foundations.Semantics.LTS.MapHom
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Papers.arxiv_2503_19609.EventsAndTrees
public import Papers.arxiv_2503_19609.Flattened
public import Papers.arxiv_2503_19609.ForwardSimulation
public import Papers.arxiv_2503_19609.TreeLevels

/-!
# Source Language (Level 5), Code Generation (Pass e), and Simulation Proof

Formalizes the compartmentalized imperative source language `CS` (Level 5), the code
generation pass `(e)` (`passE`), partial source programs and linking, and the weak forward
simulation proof from Level (4) to Level (5) (Sections 3.2, 4.2, and 5.2, Figure 2, and
Listing 8 `lst:invariant` of `arXiv:2503.19609`).

## Main definitions

- `Expr`, `Stmt`, `Cont`, `CSFrame`, `CSControl`, `CSState`, `SourceProg`, `PartialSourceProg`,
  `linkSource`, `CSStep`, `lts5`: syntax and deterministic small-step operational semantics of
  the stateful compartmentalized source language `CS` (with zero trace oracle in the state).
- `switchIncomingCalls`, `switchIncomingReturns`, `switchOutgoing`, `codegenComp`, `passE`:
  Pass `(e)` generating executable source code matching Figure 2 (`fig:ex-tree`).
- `MatchConcreteStacks`, `MatchMem`, `MatchSync`, `MatchStates`: Listing 8 (`lst:invariant`)
  simulation invariants relating Level (4) flattened states to Level (5) `CS` states.

## Main results

- `fwd_sim_init_e` (Lemma 3 for Pass e): initial Level (4) and Level (5) states are related.
- `fwd_sim_e` (Lemma 4 for Pass e): `MatchStates` is a `Cslib.LTS.IsSimulation` into
  `(lts5 (passE defaultProc p₄)).saturate.mapLabel StepLabel.event`.
- `correct_step_e` (Lemma 2 for Pass e): Pass `(e)` preserves visible trace production.
-/

public section

namespace Papers.arxiv_2503_19609

universe u v

/-! ### Private Per-Compartment Memory -/

/-- Private local memory slot `0`: current tree location `loc` (Listing 8, `lst:invariant`). -/
@[expose] def slotLoc : Nat := 0

/-- Private local memory slot `1`: flag `is_call` (`1` = incoming call, `0` = return handler). -/
@[expose] def slotIsCall : Nat := 1

/-- Private local memory slot `2`: saved return value `res` from a cross-compartment call. -/
@[expose] def slotRes : Nat := 2

/-- Per-compartment private memory mapping each `(comp, slot)` to an integer value. -/
abbrev Mem (CompId : Type u) := CompId → Nat → Int

/-- Initial private memory: `loc = 0`, `is_call = 1`, `res = 0` for every compartment. -/
@[expose] def initMem {CompId : Type u} : Mem CompId :=
  fun _ slot ↦ if slot = slotIsCall then 1 else 0

/-- Updates a single private memory slot of compartment `C`. -/
@[expose] def updateMem {CompId : Type u} [DecidableEq CompId]
    (mem : Mem CompId) (C : CompId) (slot : Nat) (v : Int) : Mem CompId :=
  fun c s ↦ if c = C ∧ s = slot then v else mem c s

/-- Reading the just-written slot of compartment `C` returns the written value. -/
@[simp]
theorem updateMem_same {CompId : Type u} [DecidableEq CompId]
    (mem : Mem CompId) (C : CompId) (slot : Nat) (v : Int) :
    updateMem mem C slot v C slot = v := by
  simp [updateMem]

/-- Reading a different slot of compartment `C` is unaffected by a write to `slot`. -/
theorem updateMem_of_ne_slot {CompId : Type u} [DecidableEq CompId]
    (mem : Mem CompId) (C : CompId) {slot s : Nat} (hne : s ≠ slot) (v : Int) :
    updateMem mem C slot v C s = mem C s := by
  simp [updateMem, hne]

/-- Compartment isolation: writing to compartment `C` never modifies any other compartment `C'`. -/
theorem updateMem_of_ne_comp {CompId : Type u} [DecidableEq CompId]
    (mem : Mem CompId) {C C' : CompId} (hne : C' ≠ C) (slot s : Nat) (v : Int) :
    updateMem mem C slot v C' s = mem C' s := by
  simp [updateMem, hne]

/-! ### Source Language Syntax and Operational Semantics (`CS`) -/

/-- Pure expressions evaluated inside a compartment's local memory and procedure argument. -/
inductive Expr where
  /-- Integer literal. -/
  | const (v : Int)
  /-- Procedure argument (`arg`). -/
  | arg
  /-- Load from local private memory slot. -/
  | load (slot : Nat)
  /-- Integer equality test (`1` if equal, `0` otherwise). -/
  | eq (e₁ e₂ : Expr)
  /-- Logical conjunction (`1` if both operands are nonzero, `0` otherwise). -/
  | and (e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Evaluates an expression against the active compartment's private memory and argument. -/
@[expose] def Expr.eval (localMem : Nat → Int) (argVal : Int) : Expr → Int
  | .const v => v
  | .arg => argVal
  | .load slot => localMem slot
  | .eq e₁ e₂ => if e₁.eval localMem argVal = e₂.eval localMem argVal then 1 else 0
  | .and e₁ e₂ =>
    if e₁.eval localMem argVal ≠ 0 ∧ e₂.eval localMem argVal ≠ 0 then 1 else 0

/-- Imperative statements of the compartmentalized source language `CS`. -/
inductive Stmt (CompId : Type u) (ProcId : Type v) where
  /-- No-op statement. -/
  | skip
  /-- Halt / exit (`E_exit` in Listing 8). -/
  | exit
  /-- Write `e` to local private memory slot `slot`. -/
  | store (slot : Nat) (e : Expr)
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : Stmt CompId ProcId)
  /-- Conditional branch on nonzero truthiness of `cond`. -/
  | ite (cond : Expr) (sThen sElse : Stmt CompId ProcId)
  /-- Procedure call storing its return value in `resSlot` (`res = C'(v)`). -/
  | callAssign (resSlot : Nat) (callee : CompId) (proc : ProcId) (argExpr : Expr)
  /-- Returning procedure call propagating the callee's return value (`return C'(v)`). -/
  | retCall (callee : CompId) (proc : ProcId) (argExpr : Expr)
  /-- Return integer value `e` from the current procedure. -/
  | ret (e : Expr)
  deriving Repr

/-- Intra-procedural evaluation continuation (`Kstop`, `Kseq`, `Kafter_call` in Listing 8). -/
inductive Cont (CompId : Type u) (ProcId : Type v) where
  /-- Top of the current procedure body. -/
  | kstop
  /-- Execute `s` after the current statement completes with `.skip`. -/
  | kseq (s : Stmt CompId ProcId) (k : Cont CompId ProcId)
  /-- Store incoming return value in `resSlot` and resume continuation `k`. -/
  | kafterCall (resSlot : Nat) (k : Cont CompId ProcId)
  deriving Repr

/-- Concrete call-stack frame (`CS.Frame` in Listing 8). -/
@[ext]
structure CSFrame (CompId : Type u) (ProcId : Type v) where
  /-- Caller compartment identifier. -/
  comp : CompId
  /-- Saved procedure argument of the caller. -/
  arg : Int
  /-- Continuation waiting for the callee to return. -/
  cont : Cont CompId ProcId
  deriving Repr

/-- Control mode of the `CS` machine: executing a statement or unwinding a return value. -/
inductive CSControl (CompId : Type u) (ProcId : Type v) where
  /-- Executing a statement. -/
  | exec (stmt : Stmt CompId ProcId)
  /-- Unwinding the call stack with return value `v`. -/
  | retVal (v : Int)
  deriving Repr

/-- Concrete state of the compartmentalized source language `CS` (Listing 8, `CS.state`;
contains no trace oracle). -/
@[ext]
structure CSState (CompId : Type u) (ProcId : Type v) where
  /-- Currently executing compartment. -/
  comp : CompId
  /-- Concrete call stack (including both internal and cross-compartment frames). -/
  stack : List (CSFrame CompId ProcId)
  /-- Per-compartment private memories. -/
  mem : Mem CompId
  /-- Active intra-procedural continuation. -/
  cont : Cont CompId ProcId
  /-- Current control mode (statement or return value). -/
  ctrl : CSControl CompId ProcId
  /-- Current procedure argument value. -/
  arg : Int

/-- Whole source program in `CS`: designated entry compartment/procedure and code per
`(compartment, procedure)`. -/
@[ext]
structure SourceProg (CompId : Type u) (ProcId : Type v) where
  /-- Initial entry compartment. -/
  mainComp : CompId
  /-- Default / entry procedure identifier (also used for internal return-dispatch calls). -/
  defaultProc : ProcId
  /-- Procedure body for each compartment and procedure identifier. -/
  code : CompId → ProcId → Stmt CompId ProcId

/-- Partial source program or source context: a partial map assigning code to a subset of
compartments (Section 2). -/
abbrev PartialSourceProg (CompId : Type u) (ProcId : Type v) :=
  CompId → Option (ProcId → Stmt CompId ProcId)

/-- Linking `P ∪ C` of a partial source program `P` and a partial source context `C` into a
whole `SourceProg` (Section 2). -/
@[expose] def linkSource {CompId : Type u} {ProcId : Type v} (mainComp : CompId)
    (defaultProc : ProcId) (P C : PartialSourceProg CompId ProcId) :
    SourceProg CompId ProcId where
  mainComp := mainComp
  defaultProc := defaultProc
  code c p :=
    match P c with
    | some f => f p
    | none =>
      match C c with
      | some f => f p
      | none => .exit

/-- Initial compartment of a linked source program. -/
@[simp]
theorem linkSource_mainComp {CompId : Type u} {ProcId : Type v} (mainComp : CompId)
    (defaultProc : ProcId) (P C : PartialSourceProg CompId ProcId) :
    (linkSource mainComp defaultProc P C).mainComp = mainComp := rfl

/-- Default procedure of a linked source program. -/
@[simp]
theorem linkSource_defaultProc {CompId : Type u} {ProcId : Type v} (mainComp : CompId)
    (defaultProc : ProcId) (P C : PartialSourceProg CompId ProcId) :
    (linkSource mainComp defaultProc P C).defaultProc = defaultProc := rfl

/-- Code lookup in `linkSource` when the partial program provides compartment `c`. -/
theorem linkSource_code_of_left {CompId : Type u} {ProcId : Type v} (mainComp : CompId)
    (defaultProc : ProcId) {P C : PartialSourceProg CompId ProcId} {c : CompId}
    {f : ProcId → Stmt CompId ProcId} (hP : P c = some f) (p : ProcId) :
    (linkSource mainComp defaultProc P C).code c p = f p := by
  simp [linkSource, hP]

/-- Code lookup in `linkSource` when the partial program omits `c` and the context provides it. -/
theorem linkSource_code_of_right {CompId : Type u} {ProcId : Type v} (mainComp : CompId)
    (defaultProc : ProcId) {P C : PartialSourceProg CompId ProcId} {c : CompId}
    {f : ProcId → Stmt CompId ProcId} (hP : P c = none) (hC : C c = some f) (p : ProcId) :
    (linkSource mainComp defaultProc P C).code c p = f p := by
  simp [linkSource, hP, hC]

/-- Standard initial state of a whole source program `prog` in `CS`. -/
@[expose] def initState5 {CompId : Type u} {ProcId : Type v}
    (prog : SourceProg CompId ProcId) : CSState CompId ProcId :=
  ⟨prog.mainComp, [], initMem, .kstop, .exec (prog.code prog.mainComp prog.defaultProc), 0⟩

/-- Small-step operational semantics of `CS` emitting `.tau` on all internal steps and
`.event (.call ...)` / `.event (.ret ...)` exclusively on cross-compartment calls and returns. -/
inductive CSStep {CompId : Type u} {ProcId : Type v} [DecidableEq CompId]
    (prog : SourceProg CompId ProcId) :
    CSState CompId ProcId → StepLabel CompId ProcId → CSState CompId ProcId → Prop where
  /-- Advance past `.skip` into the queued sequential continuation `kseq s k`. -/
  | stepSkipSeq {C st mem s k arg} :
    CSStep prog ⟨C, st, mem, .kseq s k, .exec .skip, arg⟩ .tau ⟨C, st, mem, k, .exec s, arg⟩
  /-- Write expression `e` to local slot `slot` of compartment `C`. -/
  | stepStore {C st mem k slot e arg} :
    CSStep prog ⟨C, st, mem, k, .exec (.store slot e), arg⟩ .tau
      ⟨C, st, updateMem mem C slot (e.eval (mem C) arg), k, .exec .skip, arg⟩
  /-- Push `s₂` onto the continuation stack and begin executing `s₁`. -/
  | stepSeq {C st mem k s₁ s₂ arg} :
    CSStep prog ⟨C, st, mem, k, .exec (.seq s₁ s₂), arg⟩ .tau
      ⟨C, st, mem, .kseq s₂ k, .exec s₁, arg⟩
  /-- Take the `then` branch when `cond` evaluates to a nonzero integer. -/
  | stepIteTrue {C st mem k cond s₁ s₂ arg} :
    cond.eval (mem C) arg ≠ 0 →
    CSStep prog ⟨C, st, mem, k, .exec (.ite cond s₁ s₂), arg⟩ .tau ⟨C, st, mem, k, .exec s₁, arg⟩
  /-- Take the `else` branch when `cond` evaluates to `0`. -/
  | stepIteFalse {C st mem k cond s₁ s₂ arg} :
    cond.eval (mem C) arg = 0 →
    CSStep prog ⟨C, st, mem, k, .exec (.ite cond s₁ s₂), arg⟩ .tau ⟨C, st, mem, k, .exec s₂, arg⟩
  /-- Internal `callAssign` within the same compartment (silent `τ` step). -/
  | stepCallAssignInt {C st mem k r p e arg} :
    CSStep prog ⟨C, st, mem, k, .exec (.callAssign r C p e), arg⟩ .tau
      ⟨C, ⟨C, arg, .kafterCall r k⟩ :: st, mem, .kstop, .exec (prog.code C p),
        e.eval (mem C) arg⟩
  /-- Cross-compartment `callAssign` to `callee ≠ C` (emits `Event.call`). -/
  | stepCallAssignExt {C callee st mem k r p e arg} :
    callee ≠ C →
    CSStep prog ⟨C, st, mem, k, .exec (.callAssign r callee p e), arg⟩
      (.event (.call C p (e.eval (mem C) arg) callee))
      ⟨callee, ⟨C, arg, .kafterCall r k⟩ :: st, mem, .kstop, .exec (prog.code callee p),
        e.eval (mem C) arg⟩
  /-- Internal returning call within the same compartment (silent `τ` step, pushes `Kstop`). -/
  | stepRetCallInt {C st mem k p e arg} :
    CSStep prog ⟨C, st, mem, k, .exec (.retCall C p e), arg⟩ .tau
      ⟨C, ⟨C, arg, .kstop⟩ :: st, mem, .kstop, .exec (prog.code C p), e.eval (mem C) arg⟩
  /-- Cross-compartment returning call to `callee ≠ C` (emits `Event.call`). -/
  | stepRetCallExt {C callee st mem k p e arg} :
    callee ≠ C →
    CSStep prog ⟨C, st, mem, k, .exec (.retCall callee p e), arg⟩
      (.event (.call C p (e.eval (mem C) arg) callee))
      ⟨callee, ⟨C, arg, .kstop⟩ :: st, mem, .kstop, .exec (prog.code callee p),
        e.eval (mem C) arg⟩
  /-- Evaluate a `ret e` statement and begin unwinding the call stack with its value. -/
  | stepRet {C st mem k e arg} :
    CSStep prog ⟨C, st, mem, k, .exec (.ret e), arg⟩ .tau
      ⟨C, st, mem, .kstop, .retVal (e.eval (mem C) arg), arg⟩
  /-- Internal return through a `Kstop` frame of the same compartment (silent `τ` step). -/
  | stepReturnKstopInt {C oldArg st mem v arg} :
    CSStep prog ⟨C, ⟨C, oldArg, .kstop⟩ :: st, mem, .kstop, .retVal v, arg⟩ .tau
      ⟨C, st, mem, .kstop, .retVal v, oldArg⟩
  /-- Cross-compartment return through a `Kstop` frame of `C' ≠ C` (emits `Event.ret`). -/
  | stepReturnKstopExt {C C' oldArg st mem v arg} :
    C' ≠ C →
    CSStep prog ⟨C, ⟨C', oldArg, .kstop⟩ :: st, mem, .kstop, .retVal v, arg⟩
      (.event (.ret C v C'))
      ⟨C', st, mem, .kstop, .retVal v, oldArg⟩
  /-- Internal return to a `kafterCall` frame of the same compartment (silent `τ` step). -/
  | stepReturnAfterCallInt {C oldArg r k st mem v arg} :
    CSStep prog ⟨C, ⟨C, oldArg, .kafterCall r k⟩ :: st, mem, .kstop, .retVal v, arg⟩ .tau
      ⟨C, st, updateMem mem C r v, k, .exec .skip, oldArg⟩
  /-- Cross-compartment return to a `kafterCall` frame of `C' ≠ C` (emits `Event.ret`). -/
  | stepReturnAfterCallExt {C C' oldArg r k st mem v arg} :
    C' ≠ C →
    CSStep prog ⟨C, ⟨C', oldArg, .kafterCall r k⟩ :: st, mem, .kstop, .retVal v, arg⟩
      (.event (.ret C v C'))
      ⟨C', st, updateMem mem C' r v, k, .exec .skip, oldArg⟩

/-- `Cslib.LTS` for the source language `CS` (Level 5). -/
@[expose] def lts5 {CompId : Type u} {ProcId : Type v} [DecidableEq CompId]
    (prog : SourceProg CompId ProcId) :
    Cslib.LTS (CSState CompId ProcId) (StepLabel CompId ProcId) where
  Tr := CSStep prog

/-! ### Code Generation (Pass e, Sections 3.2 and 4.2) -/

section Codegen

variable {CompId : Type u} {ProcId : Type v}

/-- Statement executed immediately after a cross-compartment call returns to `C`: sets
`is_call = 0` and performs an internal recursive returning call to `C.defaultProc(0)`
(Figure 2, lines 27–28). -/
@[expose] def afterExtCallStmt (C : CompId) (defaultProc : ProcId) : Stmt CompId ProcId :=
  .seq (.store slotIsCall (.const 0)) (.retCall C defaultProc (.const 0))

/-- Continuation pushed onto the concrete call stack during a cross-compartment call
(`Kafter_call` in Listing 8). -/
@[expose] def afterExtCallCont (C : CompId) (defaultProc : ProcId) : Cont CompId ProcId :=
  .kafterCall slotRes (.kseq (afterExtCallStmt C defaultProc) .kstop)

/-- Generates the incoming-call dispatch chain for procedure `p` (Figure 2, lines 5–7). -/
@[expose] def switchIncomingCalls [DecidableEq ProcId] (p : ProcId) :
    List (Rule CompId ProcId) → Stmt CompId ProcId
  | [] => .skip
  | (n, .inCall p' z, n') :: rest =>
    if p' = p then
      .ite (.and (.eq (.load slotLoc) (.const (Int.ofNat n))) (.eq .arg (.const z)))
        (.store slotLoc (.const (Int.ofNat n')))
        (switchIncomingCalls p rest)
    else
      switchIncomingCalls p rest
  | _ :: rest => switchIncomingCalls p rest

/-- Generates the incoming-return dispatch chain (Figure 2, lines 13–21). -/
@[expose] def switchIncomingReturns : List (Rule CompId ProcId) → Stmt CompId ProcId
  | [] => .skip
  | (n, .inRet z, n') :: rest =>
    .ite (.and (.eq (.load slotLoc) (.const (Int.ofNat n))) (.eq (.load slotRes) (.const z)))
      (.store slotLoc (.const (Int.ofNat n')))
      (switchIncomingReturns rest)
  | _ :: rest => switchIncomingReturns rest

/-- Generates the outgoing-event dispatch chain (`switch_outgoing` in Listing 8 and Figure 2,
lines 23–33). -/
@[expose] def switchOutgoing (C : CompId) (defaultProc : ProcId) :
    List (Rule CompId ProcId) → Stmt CompId ProcId
  | [] => .exit
  | (n, .outCall callee proc z, n') :: rest =>
    .ite (.eq (.load slotLoc) (.const (Int.ofNat n)))
      (.seq (.store slotIsCall (.const 1))
        (.seq (.store slotLoc (.const (Int.ofNat n')))
          (.seq (.callAssign slotRes callee proc (.const z))
            (afterExtCallStmt C defaultProc))))
      (switchOutgoing C defaultProc rest)
  | (n, .outRet z, n') :: rest =>
    .ite (.eq (.load slotLoc) (.const (Int.ofNat n)))
      (.seq (.store slotIsCall (.const 1))
        (.seq (.store slotLoc (.const (Int.ofNat n')))
          (.ret (.const z))))
      (switchOutgoing C defaultProc rest)
  | _ :: rest => switchOutgoing C defaultProc rest

/-- Generates the full procedure body for procedure `p` of compartment `C` from its flattened
rule list `es` (Figure 2, lines 1–33). -/
@[expose] def codegenComp [DecidableEq ProcId] (C : CompId) (defaultProc : ProcId)
    (es : List (Rule CompId ProcId)) (p : ProcId) : Stmt CompId ProcId :=
  .seq
    (.ite (.eq (.load slotIsCall) (.const 1))
      (switchIncomingCalls p es)
      (.seq (switchIncomingReturns es) (.store slotIsCall (.const 1))))
    (switchOutgoing C defaultProc es)

/-- **Pass (e) (`↑_{(e)}`)**: compiles a Level (4) flattened program into an executable
Level (5) `CS` source program. -/
@[expose] def passE [DecidableEq ProcId] (defaultProc : ProcId) (p : Prog4 CompId ProcId) :
    SourceProg CompId ProcId :=
  ⟨p.mainComp, defaultProc, fun C ↦ codegenComp C defaultProc (p.rules C)⟩

/-- Initial compartment of `passE`. -/
@[simp]
theorem passE_mainComp [DecidableEq ProcId] (defaultProc : ProcId) (p : Prog4 CompId ProcId) :
    (passE defaultProc p).mainComp = p.mainComp := rfl

/-- Default procedure of `passE`. -/
@[simp]
theorem passE_defaultProc [DecidableEq ProcId] (defaultProc : ProcId) (p : Prog4 CompId ProcId) :
    (passE defaultProc p).defaultProc = defaultProc := rfl

/-- Procedure body of `passE`. -/
@[simp]
theorem passE_code [DecidableEq ProcId] (defaultProc : ProcId) (p : Prog4 CompId ProcId)
    (C : CompId) (proc : ProcId) :
    (passE defaultProc p).code C proc = codegenComp C defaultProc (p.rules C) proc := rfl

end Codegen

/-! ### Simulation Invariants (Listing 8, `lst:invariant`) and Forward Simulation (Pass e) -/

section SimE

variable {CompId : Type u} {ProcId : Type v}

/-- **Listing 8 (`lst:invariant`, `match_concrete_stacks`)**: relates an abstract Level (4)
cross-compartment call stack `st` to a concrete `CS` call stack `cst`, allowing arbitrary
internal `Kstop` frames from recursive return-dispatch calls. -/
inductive MatchConcreteStacks (defaultProc : ProcId) :
    CompId → CallStack CompId ProcId → List (CSFrame CompId ProcId) → Prop where
  /-- Empty abstract stack matches the empty concrete stack. -/
  | nil (C : CompId) : MatchConcreteStacks defaultProc C [] []
  /-- An internal recursive call pushes `Frame C oldArg Kstop` without changing the abstract
  cross-compartment stack (`match_concrete_stacks_int`). -/
  | int {C : CompId} {st : CallStack CompId ProcId} {cst : List (CSFrame CompId ProcId)}
      {oldArg : Int} :
    MatchConcreteStacks defaultProc C st cst →
    MatchConcreteStacks defaultProc C st (⟨C, oldArg, .kstop⟩ :: cst)
  /-- A cross-compartment call from `C'` to `C` pushes `Frame C' oldArg (afterExtCallCont C')`
  matching `(C', proc, C)` on the abstract stack (`match_concrete_stacks_ext`). -/
  | ext {C C' : CompId} {proc : ProcId} {st : CallStack CompId ProcId}
      {cst : List (CSFrame CompId ProcId)} {oldArg : Int} :
    C ≠ C' →
    MatchConcreteStacks defaultProc C' st cst →
    MatchConcreteStacks defaultProc C ((C', proc, C) :: st)
      (⟨C', oldArg, afterExtCallCont C' defaultProc⟩ :: cst)

/-- **Listing 8 (`lst:invariant`, `match_mem`)**: relates the Level (4) location map `locs` to
the concrete `CS` private memory `mem` at synchronization points (`loc = locs C`,
`is_call = 1`). -/
def MatchMem (locs : CompId → Nat) (mem : Mem CompId) : Prop :=
  ∀ C, mem C slotLoc = Int.ofNat (locs C) ∧ mem C slotIsCall = 1

/-- **Listing 8 (`lst:invariant`, `match_states` at synchronization points)**: the concrete `CS`
state is positioned at `switchOutgoing` for `s₄.activeComp` with matching stack and memory. -/
structure MatchSync (p₄ : Prog4 CompId ProcId) (defaultProc : ProcId)
    (s₄ : State4 CompId ProcId) (s₅ : CSState CompId ProcId) : Prop where
  /-- Current executing compartment matches `s₄.activeComp`. -/
  comp_eq : s₅.comp = s₄.activeComp
  /-- Concrete stack matches abstract stack. -/
  matchStacks : MatchConcreteStacks defaultProc s₄.activeComp s₄.stack s₅.stack
  /-- Private memories agree with `s₄.locs` and have `is_call = 1`. -/
  mem : MatchMem s₄.locs s₅.mem
  /-- Current continuation is `Kstop`. -/
  cont_eq : s₅.cont = .kstop
  /-- Current statement is `switchOutgoing` for `s₄.activeComp`. -/
  ctrl_eq : s₅.ctrl = .exec (switchOutgoing s₄.activeComp defaultProc (p₄.rules s₄.activeComp))

/-- Simulation relation `~_{(e)}` between Level (4) and Level (5) states: `s₅` reaches a
synchronization point `MatchSync p₄ defaultProc s₄ s₅'` via zero or more silent `τ` steps. -/
def MatchStates [DecidableEq CompId] [DecidableEq ProcId]
    (p₄ : Prog4 CompId ProcId) (defaultProc : ProcId)
    (s₄ : State4 CompId ProcId) (s₅ : CSState CompId ProcId) : Prop :=
  ∃ s₅', (lts5 (passE defaultProc p₄)).τSTr s₅ s₅' ∧ MatchSync p₄ defaultProc s₄ s₅'

private theorem τSTr_step [DecidableEq CompId] {prog : SourceProg CompId ProcId}
    {s₁ s₂ : CSState CompId ProcId} (h : CSStep prog s₁ .tau s₂) :
    (lts5 prog).τSTr s₁ s₂ :=
  Relation.ReflTransGen.single h

private theorem τSTr_trans [DecidableEq CompId] {prog : SourceProg CompId ProcId}
    {s₁ s₂ s₃ : CSState CompId ProcId}
    (h₁ : (lts5 prog).τSTr s₁ s₂) (h₂ : (lts5 prog).τSTr s₂ s₃) :
    (lts5 prog).τSTr s₁ s₃ :=
  Relation.ReflTransGen.trans h₁ h₂

private theorem eval_eq_load_nat_false {localMem : Nat → Int} {argVal : Int} {n m : Nat}
    (hloc : localMem slotLoc = Int.ofNat n) (hne : m ≠ n) :
    (Expr.eq (.load slotLoc) (.const (Int.ofNat m))).eval localMem argVal = 0 := by
  simp only [Expr.eval, hloc, Int.ofNat_eq_natCast]
  have hneInt : (n : Int) ≠ (m : Int) := by omega
  simp [hneInt]

private theorem eval_and_load_nat_false {localMem : Nat → Int} {argVal : Int} {n m : Nat}
    {e₂ : Expr} (hloc : localMem slotLoc = Int.ofNat n) (hne : m ≠ n) :
    (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m))) e₂).eval localMem argVal = 0 := by
  rw [Expr.eval, eval_eq_load_nat_false hloc hne]
  simp

private theorem exec_switchIncomingCalls_hit [DecidableEq CompId] [DecidableEq ProcId]
    {prog : SourceProg CompId ProcId} {C : CompId} {st : List (CSFrame CompId ProcId)}
    {mem : Mem CompId} {k : Cont CompId ProcId} {p : ProcId} {n n' : Nat} {z : Int}
    {es : List (Rule CompId ProcId)}
    (huniq : UniquenessIn (incomingCalls es))
    (hmem : (n, .inCall p z, n') ∈ es)
    (hloc : mem C slotLoc = Int.ofNat n) :
    (lts5 prog).τSTr
      ⟨C, st, mem, k, .exec (switchIncomingCalls p es), z⟩
      ⟨C, st, updateMem mem C slotLoc (Int.ofNat n'), k, .exec .skip, z⟩ := by
  induction es with
  | nil => cases hmem
  | cons r rest ih =>
    have huniqRest : UniquenessIn (incomingCalls rest) := huniq.incomingCalls_tail
    rcases r with ⟨m, ev, m'⟩
    cases ev with
    | inCall p' z' =>
      simp only [switchIncomingCalls]
      by_cases hp : p' = p
      · subst hp
        simp only [ite_true]
        by_cases hkey : m = n ∧ z' = z
        · rcases hkey with ⟨rfl, rfl⟩
          have hm' : m' = n' :=
            huniq.apply (mem_incomingCalls_iff.mpr (.head _)) (mem_incomingCalls_iff.mpr hmem)
          subst hm'
          have hcond :
              (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m))) (.eq .arg (.const z'))).eval
                (mem C) z' ≠ 0 := by
            simp [Expr.eval, hloc]
          exact τSTr_trans (τSTr_step (.stepIteTrue hcond))
            (τSTr_step (by simpa [Expr.eval] using
              (CSStep.stepStore (prog := prog) (C := C) (st := st) (mem := mem) (k := k)
                (slot := slotLoc) (e := .const (Int.ofNat m')) (arg := z'))))
        · have hmemRest : (n, .inCall p' z, n') ∈ rest := by
            cases hmem with
            | head => exact absurd ⟨rfl, rfl⟩ hkey
            | tail _ hr => exact hr
          have hcond :
              (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m))) (.eq .arg (.const z'))).eval
                (mem C) z = 0 := by
            by_cases hm : m = n
            · subst hm
              have hzne : z ≠ z' := fun h ↦ hkey ⟨rfl, h.symm⟩
              simp [Expr.eval, hloc, hzne]
            · exact eval_and_load_nat_false hloc hm
          exact τSTr_trans (τSTr_step (.stepIteFalse hcond)) (ih huniqRest hmemRest)
      · simp only [hp, ite_false]
        have hmemRest : (n, .inCall p z, n') ∈ rest := by
          cases hmem with
          | head => exact absurd rfl hp
          | tail _ hr => exact hr
        exact ih huniqRest hmemRest
    | outCall _ _ _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | outRet _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | inRet _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr

private theorem exec_switchIncomingCalls_miss [DecidableEq CompId] [DecidableEq ProcId]
    {prog : SourceProg CompId ProcId} {C : CompId} {st : List (CSFrame CompId ProcId)}
    {mem : Mem CompId} {k : Cont CompId ProcId} {p : ProcId} {n : Nat} {arg : Int}
    {es : List (Rule CompId ProcId)}
    (hmiss : ∀ z n', (n, .inCall p z, n') ∉ es)
    (hloc : mem C slotLoc = Int.ofNat n) :
    (lts5 prog).τSTr
      ⟨C, st, mem, k, .exec (switchIncomingCalls p es), arg⟩
      ⟨C, st, mem, k, .exec .skip, arg⟩ := by
  induction es with
  | nil => exact .refl
  | cons r rest ih =>
    have hmissRest : ∀ z n', (n, .inCall p z, n') ∉ rest :=
      fun z n' h ↦ hmiss z n' (.tail _ h)
    rcases r with ⟨m, ev, m'⟩
    cases ev with
    | inCall p' z' =>
      simp only [switchIncomingCalls]
      by_cases hp : p' = p
      · subst hp
        simp only [ite_true]
        have hne : m ≠ n := by
          intro h; subst h
          exact hmiss z' m' (.head _)
        have hcond :
            (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m))) (.eq .arg (.const z'))).eval
              (mem C) arg = 0 :=
          eval_and_load_nat_false hloc hne
        exact τSTr_trans (τSTr_step (.stepIteFalse hcond)) (ih hmissRest)
      · simp only [hp, ite_false]
        exact ih hmissRest
    | outCall _ _ _ => exact ih hmissRest
    | outRet _ => exact ih hmissRest
    | inRet _ => exact ih hmissRest

private theorem exec_switchIncomingReturns_hit [DecidableEq CompId]
    {prog : SourceProg CompId ProcId} {C : CompId} {st : List (CSFrame CompId ProcId)}
    {mem : Mem CompId} {k : Cont CompId ProcId} {n n' : Nat} {z arg : Int}
    {es : List (Rule CompId ProcId)}
    (huniq : UniquenessIn (incomingReturns es))
    (hmem : (n, .inRet z, n') ∈ es)
    (hloc : mem C slotLoc = Int.ofNat n)
    (hres : mem C slotRes = z) :
    (lts5 prog).τSTr
      ⟨C, st, mem, k, .exec (switchIncomingReturns es), arg⟩
      ⟨C, st, updateMem mem C slotLoc (Int.ofNat n'), k, .exec .skip, arg⟩ := by
  induction es with
  | nil => cases hmem
  | cons r rest ih =>
    have huniqRest : UniquenessIn (incomingReturns rest) := huniq.incomingReturns_tail
    rcases r with ⟨m, ev, m'⟩
    cases ev with
    | inRet z' =>
      simp only [switchIncomingReturns]
      by_cases hkey : m = n ∧ z' = z
      · rcases hkey with ⟨rfl, rfl⟩
        have hm' : m' = n' :=
          huniq.apply (mem_incomingReturns_iff.mpr (.head _)) (mem_incomingReturns_iff.mpr hmem)
        subst hm'
        have hcond :
            (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m)))
              (.eq (.load slotRes) (.const z'))).eval (mem C) arg ≠ 0 := by
          simp [Expr.eval, hloc, hres]
        exact τSTr_trans (τSTr_step (.stepIteTrue hcond))
          (τSTr_step (by simpa [Expr.eval] using
            (CSStep.stepStore (prog := prog) (C := C) (st := st) (mem := mem) (k := k)
              (slot := slotLoc) (e := .const (Int.ofNat m')) (arg := arg))))
      · have hmemRest : (n, .inRet z, n') ∈ rest := by
          cases hmem with
          | head => exact absurd ⟨rfl, rfl⟩ hkey
          | tail _ hr => exact hr
        have hcond :
            (Expr.and (.eq (.load slotLoc) (.const (Int.ofNat m)))
              (.eq (.load slotRes) (.const z'))).eval (mem C) arg = 0 := by
          by_cases hm : m = n
          · subst hm
            have hzne : z ≠ z' := fun h ↦ hkey ⟨rfl, h.symm⟩
            simp [Expr.eval, hloc, hres, hzne]
          · exact eval_and_load_nat_false hloc hm
        exact τSTr_trans (τSTr_step (.stepIteFalse hcond)) (ih huniqRest hmemRest)
    | outCall _ _ _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | outRet _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | inCall _ _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr

private theorem exec_switchOutgoing_call [DecidableEq CompId]
    {prog : SourceProg CompId ProcId} {C callee : CompId} {defaultProc proc : ProcId}
    {st : List (CSFrame CompId ProcId)} {mem : Mem CompId} {n n' : Nat} {z arg : Int}
    {es : List (Rule CompId ProcId)}
    (huniq : UniquenessIn (outgoingEvents es))
    (hmem : (n, .outCall callee proc z, n') ∈ es)
    (hloc : mem C slotLoc = Int.ofNat n) :
    (lts5 prog).τSTr
      ⟨C, st, mem, .kstop, .exec (switchOutgoing C defaultProc es), arg⟩
      ⟨C, st, mem, .kstop,
        .exec (.seq (.store slotIsCall (.const 1))
          (.seq (.store slotLoc (.const (Int.ofNat n')))
            (.seq (.callAssign slotRes callee proc (.const z))
              (afterExtCallStmt C defaultProc)))), arg⟩ := by
  induction es with
  | nil => cases hmem
  | cons r rest ih =>
    have huniqRest : UniquenessIn (outgoingEvents rest) := huniq.outgoingEvents_tail
    rcases r with ⟨m, ev, m'⟩
    cases ev with
    | outCall callee' proc' z' =>
      simp only [switchOutgoing]
      by_cases hm : m = n
      · subst hm
        have hpair :
            (LocalEvent.outCall callee' proc' z', m') = (.outCall callee proc z, n') :=
          huniq.apply
            (mem_outgoingEvents_iff.mpr ⟨rfl, .head _⟩)
            (mem_outgoingEvents_iff.mpr ⟨rfl, hmem⟩)
        simp only [Prod.mk.injEq, LocalEvent.outCall.injEq] at hpair
        rcases hpair with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        have hcond : (Expr.eq (.load slotLoc) (.const (Int.ofNat m))).eval (mem C) arg ≠ 0 := by
          simp [Expr.eval, hloc]
        exact τSTr_step (.stepIteTrue hcond)
      · have hmemRest : (n, .outCall callee proc z, n') ∈ rest := by
          cases hmem with
          | head => exact absurd rfl hm
          | tail _ hr => exact hr
        exact τSTr_trans (τSTr_step (.stepIteFalse (eval_eq_load_nat_false hloc hm)))
          (ih huniqRest hmemRest)
    | outRet z' =>
      simp only [switchOutgoing]
      have hm : m ≠ n := by
        intro heq; subst heq
        have hpair :
            (LocalEvent.outRet z', m') = (.outCall callee proc z, n') :=
          huniq.apply
            (mem_outgoingEvents_iff.mpr ⟨rfl, .head _⟩)
            (mem_outgoingEvents_iff.mpr ⟨rfl, hmem⟩)
        cases hpair
      have hmemRest : (n, .outCall callee proc z, n') ∈ rest := by
        cases hmem with
        | tail _ hr => exact hr
      exact τSTr_trans (τSTr_step (.stepIteFalse (eval_eq_load_nat_false hloc hm)))
        (ih huniqRest hmemRest)
    | inCall _ _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | inRet _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr

private theorem exec_switchOutgoing_ret [DecidableEq CompId]
    {prog : SourceProg CompId ProcId} {C : CompId} {defaultProc : ProcId}
    {st : List (CSFrame CompId ProcId)} {mem : Mem CompId} {n n' : Nat} {z arg : Int}
    {es : List (Rule CompId ProcId)}
    (huniq : UniquenessIn (outgoingEvents es))
    (hmem : (n, .outRet z, n') ∈ es)
    (hloc : mem C slotLoc = Int.ofNat n) :
    (lts5 prog).τSTr
      ⟨C, st, mem, .kstop, .exec (switchOutgoing C defaultProc es), arg⟩
      ⟨C, st, mem, .kstop,
        .exec (.seq (.store slotIsCall (.const 1))
          (.seq (.store slotLoc (.const (Int.ofNat n')))
            (.ret (.const z)))), arg⟩ := by
  induction es with
  | nil => cases hmem
  | cons r rest ih =>
    have huniqRest : UniquenessIn (outgoingEvents rest) := huniq.outgoingEvents_tail
    rcases r with ⟨m, ev, m'⟩
    cases ev with
    | outRet z' =>
      simp only [switchOutgoing]
      by_cases hm : m = n
      · subst hm
        have hpair : (LocalEvent.outRet z', m') = (.outRet z, n') :=
          huniq.apply
            (mem_outgoingEvents_iff.mpr ⟨rfl, .head _⟩)
            (mem_outgoingEvents_iff.mpr ⟨rfl, hmem⟩)
        simp only [Prod.mk.injEq, LocalEvent.outRet.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        have hcond : (Expr.eq (.load slotLoc) (.const (Int.ofNat m))).eval (mem C) arg ≠ 0 := by
          simp [Expr.eval, hloc]
        exact τSTr_step (.stepIteTrue hcond)
      · have hmemRest : (n, .outRet z, n') ∈ rest := by
          cases hmem with
          | head => exact absurd rfl hm
          | tail _ hr => exact hr
        exact τSTr_trans (τSTr_step (.stepIteFalse (eval_eq_load_nat_false hloc hm)))
          (ih huniqRest hmemRest)
    | outCall callee' proc' z' =>
      simp only [switchOutgoing]
      have hm : m ≠ n := by
        intro heq; subst heq
        have hpair :
            (LocalEvent.outCall callee' proc' z', m') = (.outRet z, n') :=
          huniq.apply
            (mem_outgoingEvents_iff.mpr ⟨rfl, .head _⟩)
            (mem_outgoingEvents_iff.mpr ⟨rfl, hmem⟩)
        cases hpair
      have hmemRest : (n, .outRet z, n') ∈ rest := by
        cases hmem with
        | tail _ hr => exact hr
      exact τSTr_trans (τSTr_step (.stepIteFalse (eval_eq_load_nat_false hloc hm)))
        (ih huniqRest hmemRest)
    | inCall _ _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr
    | inRet _ =>
      cases hmem with
      | tail _ hr => exact ih huniqRest hr

private theorem unwind_internal_frames [DecidableEq CompId]
    {prog : SourceProg CompId ProcId} {defaultProc proc : ProcId}
    {C caller : CompId} {st' : CallStack CompId ProcId}
    {cst : List (CSFrame CompId ProcId)} {mem : Mem CompId} {v arg : Int}
    (hmst : MatchConcreteStacks defaultProc C ((caller, proc, C) :: st') cst) :
    ∃ (oldArg arg' : Int) (cstRest : List (CSFrame CompId ProcId)),
      C ≠ caller ∧
      MatchConcreteStacks defaultProc caller st' cstRest ∧
      (lts5 prog).τSTr
        ⟨C, cst, mem, .kstop, .retVal v, arg⟩
        ⟨C, ⟨caller, oldArg, afterExtCallCont caller defaultProc⟩ :: cstRest,
          mem, .kstop, .retVal v, arg'⟩ := by
  generalize hstEq : ((caller, proc, C) :: st') = stAll at hmst
  induction hmst generalizing arg with
  | nil => cases hstEq
  | @int C₀ st₀ cst₀ oldArg₀ hsub ih =>
    obtain ⟨oldArg, arg', cstRest, hne, hmatch, hsteps⟩ := ih hstEq (arg := oldArg₀)
    exact ⟨oldArg, arg', cstRest, hne, hmatch, τSTr_trans (τSTr_step .stepReturnKstopInt) hsteps⟩
  | @ext C₀ C' proc₀ st₀ cst₀ oldArg₀ hne hsub _ =>
    cases hstEq
    exact ⟨oldArg₀, arg, cst₀, hne, hsub, .refl⟩

/-- **Lemma 3 (`lemma:fwd-sim-ini`) for Pass (e)**: initial states of a well-formed Level (4)
program and its Level (5) compiled `CS` program are related by `MatchStates`. -/
theorem fwd_sim_init_e [DecidableEq CompId] [DecidableEq ProcId]
    {p₄ : Prog4 CompId ProcId} (hwf : WfProg4 p₄) (defaultProc : ProcId)
    (m : Trace CompId ProcId) :
    MatchStates p₄ defaultProc (initState4 p₄ m) (initState5 (passE defaultProc p₄)) := by
  let prog := passE defaultProc p₄
  refine ⟨⟨p₄.mainComp, [], initMem, .kstop,
    .exec (switchOutgoing p₄.mainComp defaultProc (p₄.rules p₄.mainComp)), 0⟩, ?_, ?_⟩
  · have hseq : (lts5 prog).τSTr (initState5 prog)
        ⟨p₄.mainComp, [], initMem,
          .kseq (switchOutgoing p₄.mainComp defaultProc (p₄.rules p₄.mainComp)) .kstop,
          .exec (.ite (.eq (.load slotIsCall) (.const 1))
            (switchIncomingCalls defaultProc (p₄.rules p₄.mainComp))
            (.seq (switchIncomingReturns (p₄.rules p₄.mainComp))
              (.store slotIsCall (.const 1)))), 0⟩ :=
      τSTr_step .stepSeq
    have hcond :
        (Expr.eq (.load slotIsCall) (.const 1)).eval (initMem p₄.mainComp) 0 ≠ 0 := by
      simp [Expr.eval, initMem, slotIsCall]
    have hmiss : (lts5 prog).τSTr
        ⟨p₄.mainComp, [], initMem,
          .kseq (switchOutgoing p₄.mainComp defaultProc (p₄.rules p₄.mainComp)) .kstop,
          .exec (switchIncomingCalls defaultProc (p₄.rules p₄.mainComp)), 0⟩
        ⟨p₄.mainComp, [], initMem,
          .kseq (switchOutgoing p₄.mainComp defaultProc (p₄.rules p₄.mainComp)) .kstop,
          .exec .skip, 0⟩ :=
      exec_switchIncomingCalls_miss (fun z n' ↦ hwf.noIncomingAtMainZero defaultProc z n')
        (by simp [initMem, slotLoc, slotIsCall])
    have hskip := τSTr_step (prog := prog)
      (CSStep.stepSkipSeq (C := p₄.mainComp) (st := []) (mem := initMem)
        (s := switchOutgoing p₄.mainComp defaultProc (p₄.rules p₄.mainComp))
        (k := .kstop) (arg := 0))
    exact τSTr_trans hseq (τSTr_trans (τSTr_step (.stepIteTrue hcond)) (τSTr_trans hmiss hskip))
  · exact
      { comp_eq := rfl
        matchStacks := .nil p₄.mainComp
        mem := fun C ↦ ⟨by rw [initState4_locs]; simp [initMem, slotLoc, slotIsCall],
          by simp [initMem, slotIsCall]⟩
        cont_eq := rfl
        ctrl_eq := rfl }

/-- **Lemma 4 (`lemma:fwd-sim`) for Pass (e)**: `MatchStates p₄ defaultProc` is a weak forward
simulation (`Cslib.LTS.IsSimulation`) from `lts4 p₄` to
`(lts5 (passE defaultProc p₄)).saturate.mapLabel StepLabel.event`. -/
theorem fwd_sim_e [DecidableEq CompId] [DecidableEq ProcId]
    {p₄ : Prog4 CompId ProcId} (hwf : WfProg4 p₄) (defaultProc : ProcId) :
    Cslib.LTS.IsSimulation (lts4 p₄)
      ((lts5 (passE defaultProc p₄)).saturate.mapLabel StepLabel.event)
      (MatchStates p₄ defaultProc) := by
  let prog := passE defaultProc p₄
  intro s₄ s₅ hrel e s₄' hstep
  obtain ⟨s₅a, hτLead, hsync⟩ := hrel
  cases s₅a with
  | mk comp₅ cst₅ mem₅ cont₅ ctrl₅ arg₅ =>
    have hcomp := hsync.comp_eq
    have hst := hsync.matchStacks
    have hmem := hsync.mem
    have hcont := hsync.cont_eq
    have hctrl := hsync.ctrl_eq
    simp only at hcomp hst hmem hcont hctrl
    cases hstep with
    | stepCall hne hr₁ hr₂ =>
      rename_i t c₁ c₂ proc z locs st n₁' n₂'
      simp only at hcomp hst hmem hctrl
      subst comp₅; subst cont₅; subst ctrl₅
      -- Step 1: Dispatch `switchOutgoing` to the matching outgoing call rule and update `c₁`.
      have hsw := exec_switchOutgoing_call (prog := prog) (defaultProc := defaultProc)
        (st := cst₅) (arg := arg₅) (hwf.uniqueOutgoing c₁) hr₁ (hmem c₁).1
      let mem₁ := updateMem mem₅ c₁ slotIsCall 1
      let mem₂ := updateMem mem₁ c₁ slotLoc (Int.ofNat n₁')
      have hmem₁Eq : mem₁ = mem₅ := by
        funext c s
        by_cases hcs : c = c₁ ∧ s = slotIsCall
        · rcases hcs with ⟨rfl, rfl⟩
          simp [mem₁, updateMem_same, (hmem c).2]
        · simp [mem₁, updateMem, hcs]
      have hpreCall : (lts5 prog).τSTr
          ⟨c₁, cst₅, mem₅, .kstop, .exec (switchOutgoing c₁ defaultProc (p₄.rules c₁)), arg₅⟩
          ⟨c₁, cst₅, mem₂, .kseq (afterExtCallStmt c₁ defaultProc) .kstop,
            .exec (.callAssign slotRes c₂ proc (.const z)), arg₅⟩ := by
        refine τSTr_trans hsw ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepStore (prog := prog) (C := c₁) (st := cst₅) (mem := mem₅)
            (k := .kseq (.seq (.store slotLoc (.const (Int.ofNat n₁')))
              (.seq (.callAssign slotRes c₂ proc (.const z)) (afterExtCallStmt c₁ defaultProc)))
              .kstop)
            (slot := slotIsCall) (e := .const 1) (arg := arg₅)))) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepStore (prog := prog) (C := c₁) (st := cst₅) (mem := mem₁)
            (k := .kseq (.seq (.callAssign slotRes c₂ proc (.const z))
              (afterExtCallStmt c₁ defaultProc)) .kstop)
            (slot := slotLoc) (e := .const (Int.ofNat n₁')) (arg := arg₅)))) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        exact τSTr_step .stepSeq
      -- Step 2: Visible cross-compartment call transition `Event.call c₁ proc z c₂`.
      have hvis : (lts5 prog).Tr
          ⟨c₁, cst₅, mem₂, .kseq (afterExtCallStmt c₁ defaultProc) .kstop,
            .exec (.callAssign slotRes c₂ proc (.const z)), arg₅⟩
          (.event (.call c₁ proc z c₂))
          ⟨c₂, ⟨c₁, arg₅, afterExtCallCont c₁ defaultProc⟩ :: cst₅, mem₂, .kstop,
            .exec (prog.code c₂ proc), z⟩ := by
        simpa [lts5, Expr.eval, afterExtCallCont] using
          (CSStep.stepCallAssignExt (prog := prog) (C := c₁) (callee := c₂) (st := cst₅)
            (mem := mem₂) (k := .kseq (afterExtCallStmt c₁ defaultProc) .kstop)
            (r := slotRes) (p := proc) (e := .const z) (arg := arg₅) (Ne.symm hne))
      -- Step 3: Inside `c₂.proc(z)`, run incoming-call dispatch to reach `switchOutgoing c₂`.
      let cst' := ⟨c₁, arg₅, afterExtCallCont c₁ defaultProc⟩ :: cst₅
      let mem₃ := updateMem mem₂ c₂ slotLoc (Int.ofNat n₂')
      have hmem₂_c₂ : mem₂ c₂ slotLoc = Int.ofNat (locs c₂) ∧ mem₂ c₂ slotIsCall = 1 := by
        have hne' : c₂ ≠ c₁ := Ne.symm hne
        simp only [mem₂, hmem₁Eq, updateMem_of_ne_comp _ hne']
        exact hmem c₂
      have hpostCall : (lts5 prog).τSTr
          ⟨c₂, cst', mem₂, .kstop, .exec (prog.code c₂ proc), z⟩
          ⟨c₂, cst', mem₃, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), z⟩ := by
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        have hcond : (Expr.eq (.load slotIsCall) (.const 1)).eval (mem₂ c₂) z ≠ 0 := by
          simp [Expr.eval, hmem₂_c₂.2]
        refine τSTr_trans (τSTr_step (.stepIteTrue hcond)) ?_
        refine τSTr_trans (exec_switchIncomingCalls_hit (prog := prog)
          (hwf.uniqueIncomingCalls c₂) hr₂ hmem₂_c₂.1) ?_
        exact τSTr_step .stepSkipSeq
      -- Step 4: Assemble saturated step and verify `MatchSync`.
      have hSTr : (lts5 prog).STr s₅ (.event (.call c₁ proc z c₂))
          ⟨c₂, cst', mem₃, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), z⟩ :=
        .tr (τSTr_trans hτLead hpreCall) hvis hpostCall
      have hmemMatch : MatchMem (updateComp (updateComp locs c₁ n₁') c₂ n₂') mem₃ := by
        intro C
        by_cases hC₂ : C = c₂
        · subst hC₂
          rw [updateComp_same]
          refine ⟨by simp [mem₃, updateMem_same], ?_⟩
          simp [mem₃, updateMem_of_ne_slot _ _ (by decide : slotIsCall ≠ slotLoc), hmem₂_c₂.2]
        · rw [updateComp_of_ne _ hC₂]
          simp only [mem₃, updateMem_of_ne_comp _ hC₂]
          by_cases hC₁ : C = c₁
          · subst hC₁
            rw [updateComp_same]
            refine ⟨by simp [mem₂, updateMem_same], ?_⟩
            simp [mem₂, updateMem_of_ne_slot _ _ (by decide : slotIsCall ≠ slotLoc),
              hmem₁Eq, (hmem C).2]
          · rw [updateComp_of_ne _ hC₁]
            simp only [mem₂, hmem₁Eq, updateMem_of_ne_comp _ hC₁]
            exact hmem C
      refine ⟨⟨c₂, cst', mem₃, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), z⟩,
        (Cslib.LTS.mapLabel_tr).mpr hSTr,
        ⟨_, .refl,
          { comp_eq := rfl
            matchStacks := .ext (Ne.symm hne) hst
            mem := hmemMatch
            cont_eq := rfl
            ctrl_eq := rfl }⟩⟩
    | stepRet hne hr₁ hr₂ =>
      rename_i t c₁ c₂ proc z locs st' n₁' n₂'
      simp only at hcomp hst hmem hctrl
      subst comp₅; subst cont₅; subst ctrl₅
      -- Step 1: Dispatch `switchOutgoing` to the matching outgoing return rule and unwind
      -- internal `Kstop` frames of `c₁`.
      have hsw := exec_switchOutgoing_ret (prog := prog) (defaultProc := defaultProc)
        (st := cst₅) (arg := arg₅) (hwf.uniqueOutgoing c₁) hr₁ (hmem c₁).1
      let mem₁ := updateMem mem₅ c₁ slotIsCall 1
      let mem₂ := updateMem mem₁ c₁ slotLoc (Int.ofNat n₁')
      have hmem₁Eq : mem₁ = mem₅ := by
        funext c s
        by_cases hcs : c = c₁ ∧ s = slotIsCall
        · rcases hcs with ⟨rfl, rfl⟩
          simp [mem₁, updateMem_same, (hmem c).2]
        · simp [mem₁, updateMem, hcs]
      have htoRetVal : (lts5 prog).τSTr
          ⟨c₁, cst₅, mem₅, .kstop, .exec (switchOutgoing c₁ defaultProc (p₄.rules c₁)), arg₅⟩
          ⟨c₁, cst₅, mem₂, .kstop, .retVal z, arg₅⟩ := by
        refine τSTr_trans hsw ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepStore (prog := prog) (C := c₁) (st := cst₅) (mem := mem₅)
            (k := .kseq (.seq (.store slotLoc (.const (Int.ofNat n₁'))) (.ret (.const z))) .kstop)
            (slot := slotIsCall) (e := .const 1) (arg := arg₅)))) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepStore (prog := prog) (C := c₁) (st := cst₅) (mem := mem₁)
            (k := .kseq (.ret (.const z)) .kstop)
            (slot := slotLoc) (e := .const (Int.ofNat n₁')) (arg := arg₅)))) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        exact τSTr_step (by simpa [Expr.eval, mem₂] using
          (CSStep.stepRet (prog := prog) (C := c₁) (st := cst₅) (mem := mem₂)
            (k := .kstop) (e := .const z) (arg := arg₅)))
      obtain ⟨oldArg, arg', cstRest, _, hstRest, hunwind⟩ :=
        unwind_internal_frames (prog := prog) (mem := mem₂) (v := z) (arg := arg₅) hst
      -- Step 2: Visible cross-compartment return transition `Event.ret c₁ z c₂`.
      let mem₃ := updateMem mem₂ c₂ slotRes z
      have hvis : (lts5 prog).Tr
          ⟨c₁, ⟨c₂, oldArg, afterExtCallCont c₂ defaultProc⟩ :: cstRest,
            mem₂, .kstop, .retVal z, arg'⟩
          (.event (.ret c₁ z c₂))
          ⟨c₂, cstRest, mem₃, .kseq (afterExtCallStmt c₂ defaultProc) .kstop,
            .exec .skip, oldArg⟩ :=
        .stepReturnAfterCallExt (Ne.symm hne)
      -- Step 3: Inside `c₂`, set `is_call = 0`, internally call `c₂.defaultProc(0)`, dispatch
      -- `switchIncomingReturns`, restore `is_call = 1`, and reach `switchOutgoing c₂`.
      let mem₄ := updateMem mem₃ c₂ slotIsCall 0
      let mem₅' := updateMem mem₄ c₂ slotLoc (Int.ofNat n₂')
      let mem₆ := updateMem mem₅' c₂ slotIsCall 1
      let cst' := ⟨c₂, oldArg, .kstop⟩ :: cstRest
      have hmem₄_loc : mem₄ c₂ slotLoc = Int.ofNat (locs c₂) := by
        have hne' : c₂ ≠ c₁ := Ne.symm hne
        simp [mem₄, mem₃, mem₂, hmem₁Eq,
          updateMem_of_ne_slot _ _ (by decide : slotLoc ≠ slotIsCall),
          updateMem_of_ne_slot _ _ (by decide : slotLoc ≠ slotRes),
          updateMem_of_ne_comp _ hne', (hmem c₂).1]
      have hmem₄_res : mem₄ c₂ slotRes = z := by
        simp [mem₄, mem₃, updateMem_of_ne_slot _ _ (by decide : slotRes ≠ slotIsCall),
          updateMem_same]
      have hpostRet : (lts5 prog).τSTr
          ⟨c₂, cstRest, mem₃, .kseq (afterExtCallStmt c₂ defaultProc) .kstop,
            .exec .skip, oldArg⟩
          ⟨c₂, cst', mem₆, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), 0⟩ := by
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepStore (prog := prog) (C := c₂) (st := cstRest) (mem := mem₃)
            (k := .kseq (.retCall c₂ defaultProc (.const 0)) .kstop)
            (slot := slotIsCall) (e := .const 0) (arg := oldArg)))) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval] using
          (CSStep.stepRetCallInt (prog := prog) (C := c₂) (st := cstRest) (mem := mem₄)
            (k := .kstop) (p := defaultProc) (e := .const 0) (arg := oldArg)))) ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        have hcond : (Expr.eq (.load slotIsCall) (.const 1)).eval (mem₄ c₂) 0 = 0 := by
          simp [Expr.eval, mem₄, updateMem_same]
        refine τSTr_trans (τSTr_step (.stepIteFalse hcond)) ?_
        refine τSTr_trans (τSTr_step .stepSeq) ?_
        refine τSTr_trans (exec_switchIncomingReturns_hit (prog := prog)
          (hwf.uniqueIncomingReturns c₂) hr₂ hmem₄_loc hmem₄_res) ?_
        refine τSTr_trans (τSTr_step .stepSkipSeq) ?_
        refine τSTr_trans (τSTr_step (by simpa [Expr.eval, mem₅', cst'] using
          (CSStep.stepStore (prog := prog) (C := c₂) (st := cst') (mem := mem₅')
            (k := .kseq (switchOutgoing c₂ defaultProc (p₄.rules c₂)) .kstop)
            (slot := slotIsCall) (e := .const 1) (arg := 0)))) ?_
        exact τSTr_step .stepSkipSeq
      -- Step 4: Assemble saturated step and verify `MatchSync`.
      have hSTr : (lts5 prog).STr s₅ (.event (.ret c₁ z c₂))
          ⟨c₂, cst', mem₆, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), 0⟩ :=
        .tr (τSTr_trans hτLead (τSTr_trans htoRetVal hunwind)) hvis hpostRet
      have hmemMatch : MatchMem (updateComp (updateComp locs c₁ n₁') c₂ n₂') mem₆ := by
        intro C
        by_cases hC₂ : C = c₂
        · subst hC₂
          rw [updateComp_same]
          refine ⟨?_, by simp [mem₆, updateMem_same]⟩
          simp [mem₆, mem₅', updateMem_of_ne_slot _ _ (by decide : slotLoc ≠ slotIsCall),
            updateMem_same]
        · rw [updateComp_of_ne _ hC₂]
          simp only [mem₆, mem₅', mem₄, mem₃, updateMem_of_ne_comp _ hC₂]
          by_cases hC₁ : C = c₁
          · subst hC₁
            rw [updateComp_same]
            refine ⟨by simp [mem₂, updateMem_same], ?_⟩
            simp [mem₂, updateMem_of_ne_slot _ _ (by decide : slotIsCall ≠ slotLoc),
              hmem₁Eq, (hmem C).2]
          · rw [updateComp_of_ne _ hC₁]
            simp only [mem₂, hmem₁Eq, updateMem_of_ne_comp _ hC₁]
            exact hmem C
      refine ⟨⟨c₂, cst', mem₆, .kstop, .exec (switchOutgoing c₂ defaultProc (p₄.rules c₂)), 0⟩,
        (Cslib.LTS.mapLabel_tr).mpr hSTr,
        ⟨_, .refl,
          { comp_eq := rfl
            matchStacks := .int hstRest
            mem := hmemMatch
            cont_eq := rfl
            ctrl_eq := rfl }⟩⟩

/-- **Lemma 2 (`lemma:correct-step`) for Pass (e)**: Pass `(e)` preserves trace production from
a well-formed Level (4) flattened program to the concrete Level (5) `CS` source program. -/
theorem correct_step_e [DecidableEq CompId] [DecidableEq ProcId]
    {p₄ : Prog4 CompId ProcId} (hwf : WfProg4 p₄) (defaultProc : ProcId)
    {m : Trace CompId ProcId}
    (h : ProducesTrace (lts4 p₄) (initState4 p₄ m) m) :
    ProducesVisibleTrace (lts5 (passE defaultProc p₄)) (initState5 (passE defaultProc p₄)) m :=
  correct_step_of_weak_fwd_sim (fwd_sim_init_e hwf defaultProc m) (fwd_sim_e hwf defaultProc) h

end SimE

end Papers.arxiv_2503_19609
