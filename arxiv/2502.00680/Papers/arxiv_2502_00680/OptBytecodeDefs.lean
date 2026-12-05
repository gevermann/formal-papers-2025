module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.BSSBytecodeDefs
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial-Real (`Option ℝ`) Stack+RAM Bytecode Definitions and Primitives

This module defines the 16-opcode (`4`-bit encoded) straight-line stack-and-RAM bytecode language
`OptOp` over partial real values (`Option ℝ`) supporting `optAdd`, `optMul`, `optDiv`, `optSg`,
`optMax`, `optCoalesce`, and random-access RAM slots, together with the fixed deterministic
oracle-free `RationalBSSMachine` continuation `emitOptEvalCont`, its state invariant `OptInv`,
and primitive quad-cell seek simulation (`emitSeekQuad_sim`).

## Main definitions

* `Papers.arxiv_2502_00680.OptOp`, `encodeOptOp`, `encodeOptOps`: 16-opcode partial-real bytecode.
* `Papers.arxiv_2502_00680.evalOptOps`: pure reference semantics returning `Option ℝ`.
* `Papers.arxiv_2502_00680.optMaxAddr`, `optWellFormed`: address bound and slot-init safety.
* `Papers.arxiv_2502_00680.emitOptEvalCont`: oracle-free deterministic BSS continuation.
* `Papers.arxiv_2502_00680.OptInv`: BSS evaluator invariant.

## Main results

* `Papers.arxiv_2502_00680.emitSeekQuad_sim`: quad-cell seek correctness.
* `Papers.arxiv_2502_00680.emitOptEvalCont_oracleFree`: oracle-freeness of `emitOptEvalCont`.
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

/-! ### 16-opcode partial-real stack+RAM bytecode and pure semantics -/

/-- Stack-and-RAM bytecode operations over partial reals `Option ℝ` (4-bit encoded, `0 .. 15`). -/
inductive OptOp where
  /-- Pop top value `x` and halt returning `x`. -/
  | halt
  /-- Push `some 0`. -/
  | pushZero
  /-- Map `v ↦ v + v` on top `Option ℝ`. -/
  | dblAdd0
  /-- Map `v ↦ v + v + 1` on top `Option ℝ`. -/
  | dblAdd1
  /-- Map `v ↦ -v` on top `Option ℝ`. -/
  | neg
  /-- Pop `b`, pop `a`, push `optAdd a b`. -/
  | optAdd
  /-- Pop `b`, pop `a`, push `optMul a b`. -/
  | optMul
  /-- Pop `b`, pop `a`, push `optDiv a b`. -/
  | optDiv
  /-- Replace top `x` with `optSg x`. -/
  | optSg
  /-- Pop `b`, pop `a`, push `optMax a b`. -/
  | optMax
  /-- Pop `b`, pop `a`, push `optCoalesce a b`. -/
  | optCoalesce
  /-- Reset RAM address register `addr := 0`. -/
  | addrZero
  /-- Double RAM address register `addr := 2 * addr`. -/
  | addrDbl0
  /-- Double-and-increment RAM address register `addr := 2 * addr + 1`. -/
  | addrDbl1
  /-- Push `slots addr` onto the stack. -/
  | loadSlot
  /-- Pop `x` and set `slots addr := x`. -/
  | storeSlot
  deriving DecidableEq, Repr

/-- Numeric opcode (`0 .. 15`) of an `OptOp`. -/
@[expose] def OptOp.code : OptOp → ℕ
  | .halt => 0
  | .pushZero => 1
  | .dblAdd0 => 2
  | .dblAdd1 => 3
  | .neg => 4
  | .optAdd => 5
  | .optMul => 6
  | .optDiv => 7
  | .optSg => 8
  | .optMax => 9
  | .optCoalesce => 10
  | .addrZero => 11
  | .addrDbl0 => 12
  | .addrDbl1 => 13
  | .loadSlot => 14
  | .storeSlot => 15

@[simp] theorem OptOp.code_halt : OptOp.halt.code = 0 := rfl
@[simp] theorem OptOp.code_pushZero : OptOp.pushZero.code = 1 := rfl
@[simp] theorem OptOp.code_dblAdd0 : OptOp.dblAdd0.code = 2 := rfl
@[simp] theorem OptOp.code_dblAdd1 : OptOp.dblAdd1.code = 3 := rfl
@[simp] theorem OptOp.code_neg : OptOp.neg.code = 4 := rfl
@[simp] theorem OptOp.code_optAdd : OptOp.optAdd.code = 5 := rfl
@[simp] theorem OptOp.code_optMul : OptOp.optMul.code = 6 := rfl
@[simp] theorem OptOp.code_optDiv : OptOp.optDiv.code = 7 := rfl
@[simp] theorem OptOp.code_optSg : OptOp.optSg.code = 8 := rfl
@[simp] theorem OptOp.code_optMax : OptOp.optMax.code = 9 := rfl
@[simp] theorem OptOp.code_optCoalesce : OptOp.optCoalesce.code = 10 := rfl
@[simp] theorem OptOp.code_addrZero : OptOp.addrZero.code = 11 := rfl
@[simp] theorem OptOp.code_addrDbl0 : OptOp.addrDbl0.code = 12 := rfl
@[simp] theorem OptOp.code_addrDbl1 : OptOp.addrDbl1.code = 13 := rfl
@[simp] theorem OptOp.code_loadSlot : OptOp.loadSlot.code = 14 := rfl
@[simp] theorem OptOp.code_storeSlot : OptOp.storeSlot.code = 15 := rfl

/-- Fixed 4-bit LSB-first encoding of an `OptOp`. -/
@[expose] def encodeOptOp (op : OptOp) : List Bool :=
  let c := op.code
  [c % 2 == 1, (c / 2) % 2 == 1, (c / 4) % 2 == 1, (c / 8) % 2 == 1]

/-- Encode a list of `OptOp`s as a flat bitstring of length `4 * ops.length`. -/
@[expose] def encodeOptOps (ops : List OptOp) : List Bool :=
  ops.flatMap encodeOptOp

@[simp] theorem encodeOptOps_nil : encodeOptOps [] = [] := rfl
@[simp] theorem encodeOptOps_cons (op : OptOp) (ops : List OptOp) :
    encodeOptOps (op :: ops) = encodeOptOp op ++ encodeOptOps ops := rfl
@[simp] theorem encodeOptOps_append (a b : List OptOp) :
    encodeOptOps (a ++ b) = encodeOptOps a ++ encodeOptOps b := List.flatMap_append

@[simp] theorem encodeOptOp_length (op : OptOp) : (encodeOptOp op).length = 4 := rfl

theorem encodeOptOps_length (ops : List OptOp) : (encodeOptOps ops).length = 4 * ops.length := by
  induction ops with
  | nil => simp
  | cons _ rest ih =>
    simp only [encodeOptOps_cons, List.length_append, encodeOptOp_length, List.length_cons] at ih ⊢
    omega

theorem encodeOptOp_val (op : OptOp) :
    (if (encodeOptOp op)[0] then (1 : ℝ) else 0) +
    2 * (if (encodeOptOp op)[1] then (1 : ℝ) else 0) +
    4 * (if (encodeOptOp op)[2] then (1 : ℝ) else 0) +
    8 * (if (encodeOptOp op)[3] then (1 : ℝ) else 0) = (op.code : ℝ) := by
  cases op <;> norm_num [encodeOptOp]

/-- Pure reference semantics of `OptOp` bytecode returning `Option ℝ`. -/
@[expose] noncomputable def evalOptOps :
    ℕ → (ℕ → Option ℝ) → List (Option ℝ) → List OptOp → Option ℝ
  | _, _, _, [] => none
  | addr, slots, stk, op :: rest =>
    match op with
    | .halt => match stk with
      | x :: _ => x
      | [] => none
    | .pushZero => evalOptOps addr slots (some 0 :: stk) rest
    | .dblAdd0 => match stk with
      | x :: s => evalOptOps addr slots (x.map (fun v => v + v) :: s) rest
      | [] => none
    | .dblAdd1 => match stk with
      | x :: s => evalOptOps addr slots (x.map (fun v => v + v + 1) :: s) rest
      | [] => none
    | .neg => match stk with
      | x :: s => evalOptOps addr slots (x.map (fun v => -v) :: s) rest
      | [] => none
    | .optAdd => match stk with
      | b :: a :: s => evalOptOps addr slots (optAdd a b :: s) rest
      | _ => none
    | .optMul => match stk with
      | b :: a :: s => evalOptOps addr slots (optMul a b :: s) rest
      | _ => none
    | .optDiv => match stk with
      | b :: a :: s => evalOptOps addr slots (optDiv a b :: s) rest
      | _ => none
    | .optSg => match stk with
      | x :: s => evalOptOps addr slots (optSg x :: s) rest
      | [] => none
    | .optMax => match stk with
      | b :: a :: s => evalOptOps addr slots (optMax a b :: s) rest
      | _ => none
    | .optCoalesce => match stk with
      | b :: a :: s => evalOptOps addr slots (optCoalesce a b :: s) rest
      | _ => none
    | .addrZero => evalOptOps 0 slots stk rest
    | .addrDbl0 => evalOptOps (2 * addr) slots stk rest
    | .addrDbl1 => evalOptOps (2 * addr + 1) slots stk rest
    | .loadSlot => evalOptOps addr slots (slots addr :: stk) rest
    | .storeSlot => match stk with
      | x :: s => evalOptOps addr (Function.update slots addr x) s rest
      | [] => none

@[simp] theorem evalOptOps_nil (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ)) :
    evalOptOps addr slots stk [] = none := rfl
@[simp] theorem evalOptOps_halt_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.halt :: rest) = x := rfl
@[simp] theorem evalOptOps_halt_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.halt :: rest) = none := rfl
@[simp] theorem evalOptOps_pushZero (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (.pushZero :: rest) =
      evalOptOps addr slots (some 0 :: stk) rest := rfl
@[simp] theorem evalOptOps_dblAdd0_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.dblAdd0 :: rest) =
      evalOptOps addr slots (x.map (fun v => v + v) :: s) rest := rfl
@[simp] theorem evalOptOps_dblAdd0_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.dblAdd0 :: rest) = none := rfl
@[simp] theorem evalOptOps_dblAdd1_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.dblAdd1 :: rest) =
      evalOptOps addr slots (x.map (fun v => v + v + 1) :: s) rest := rfl
@[simp] theorem evalOptOps_dblAdd1_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.dblAdd1 :: rest) = none := rfl
@[simp] theorem evalOptOps_neg_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.neg :: rest) =
      evalOptOps addr slots (x.map (fun v => -v) :: s) rest := rfl
@[simp] theorem evalOptOps_neg_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.neg :: rest) = none := rfl
@[simp] theorem evalOptOps_optAdd_cons (addr : ℕ) (slots : ℕ → Option ℝ) (b a : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (b :: a :: s) (.optAdd :: rest) =
      evalOptOps addr slots (optAdd a b :: s) rest := rfl
@[simp] theorem evalOptOps_optMul_cons (addr : ℕ) (slots : ℕ → Option ℝ) (b a : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (b :: a :: s) (.optMul :: rest) =
      evalOptOps addr slots (optMul a b :: s) rest := rfl
@[simp] theorem evalOptOps_optDiv_cons (addr : ℕ) (slots : ℕ → Option ℝ) (b a : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (b :: a :: s) (.optDiv :: rest) =
      evalOptOps addr slots (optDiv a b :: s) rest := rfl
@[simp] theorem evalOptOps_optSg_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.optSg :: rest) =
      evalOptOps addr slots (optSg x :: s) rest := rfl
@[simp] theorem evalOptOps_optSg_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.optSg :: rest) = none := rfl
@[simp] theorem evalOptOps_optMax_cons (addr : ℕ) (slots : ℕ → Option ℝ) (b a : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (b :: a :: s) (.optMax :: rest) =
      evalOptOps addr slots (optMax a b :: s) rest := rfl
@[simp] theorem evalOptOps_optCoalesce_cons (addr : ℕ) (slots : ℕ → Option ℝ) (b a : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (b :: a :: s) (.optCoalesce :: rest) =
      evalOptOps addr slots (optCoalesce a b :: s) rest := rfl
@[simp] theorem evalOptOps_addrZero (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (.addrZero :: rest) = evalOptOps 0 slots stk rest := rfl
@[simp] theorem evalOptOps_addrDbl0 (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (.addrDbl0 :: rest) = evalOptOps (2 * addr) slots stk rest := rfl
@[simp] theorem evalOptOps_addrDbl1 (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (.addrDbl1 :: rest) = evalOptOps (2 * addr + 1) slots stk rest := rfl
@[simp] theorem evalOptOps_loadSlot (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (.loadSlot :: rest) =
      evalOptOps addr slots (slots addr :: stk) rest := rfl
@[simp] theorem evalOptOps_storeSlot_cons (addr : ℕ) (slots : ℕ → Option ℝ) (x : Option ℝ)
    (s : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps addr slots (x :: s) (.storeSlot :: rest) =
      evalOptOps addr (Function.update slots addr x) s rest := rfl
@[simp] theorem evalOptOps_storeSlot_nil (addr : ℕ) (slots : ℕ → Option ℝ) (rest : List OptOp) :
    evalOptOps addr slots [] (.storeSlot :: rest) = none := rfl
@[simp] theorem evalOptOps_optAdd_lt2 (addr : ℕ) (slots : ℕ → Option ℝ) {stk : List (Option ℝ)}
    (h : stk.length < 2) (rest : List OptOp) :
    evalOptOps addr slots stk (.optAdd :: rest) = none := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalOptOps_optMul_lt2 (addr : ℕ) (slots : ℕ → Option ℝ) {stk : List (Option ℝ)}
    (h : stk.length < 2) (rest : List OptOp) :
    evalOptOps addr slots stk (.optMul :: rest) = none := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalOptOps_optDiv_lt2 (addr : ℕ) (slots : ℕ → Option ℝ) {stk : List (Option ℝ)}
    (h : stk.length < 2) (rest : List OptOp) :
    evalOptOps addr slots stk (.optDiv :: rest) = none := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalOptOps_optMax_lt2 (addr : ℕ) (slots : ℕ → Option ℝ) {stk : List (Option ℝ)}
    (h : stk.length < 2) (rest : List OptOp) :
    evalOptOps addr slots stk (.optMax :: rest) = none := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalOptOps_optCoalesce_lt2 (addr : ℕ) (slots : ℕ → Option ℝ) {stk : List (Option ℝ)}
    (h : stk.length < 2) (rest : List OptOp) :
    evalOptOps addr slots stk (.optCoalesce :: rest) = none := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h

/-- Maximum RAM address reached while executing `ops` from initial address `addr`. -/
@[expose] def optMaxAddr : ℕ → List OptOp → ℕ
  | addr, [] => addr
  | addr, op :: rest =>
    match op with
    | .addrZero => max addr (optMaxAddr 0 rest)
    | .addrDbl0 => max addr (optMaxAddr (2 * addr) rest)
    | .addrDbl1 => max addr (optMaxAddr (2 * addr + 1) rest)
    | _ => max addr (optMaxAddr addr rest)

@[simp] theorem optMaxAddr_nil (addr : ℕ) : optMaxAddr addr [] = addr := rfl
@[simp] theorem optMaxAddr_addrZero (addr : ℕ) (rest : List OptOp) :
    optMaxAddr addr (.addrZero :: rest) = max addr (optMaxAddr 0 rest) := rfl
@[simp] theorem optMaxAddr_addrDbl0 (addr : ℕ) (rest : List OptOp) :
    optMaxAddr addr (.addrDbl0 :: rest) = max addr (optMaxAddr (2 * addr) rest) := rfl
@[simp] theorem optMaxAddr_addrDbl1 (addr : ℕ) (rest : List OptOp) :
    optMaxAddr addr (.addrDbl1 :: rest) = max addr (optMaxAddr (2 * addr + 1) rest) := rfl
@[simp] theorem optMaxAddr_other (addr : ℕ) {op : OptOp}
    (h0 : op ≠ .addrZero) (h1 : op ≠ .addrDbl0) (h2 : op ≠ .addrDbl1) (rest : List OptOp) :
    optMaxAddr addr (op :: rest) = max addr (optMaxAddr addr rest) := by
  cases op <;> simp_all [optMaxAddr]

theorem le_optMaxAddr (addr : ℕ) (ops : List OptOp) : addr ≤ optMaxAddr addr ops := by
  cases ops with
  | nil => exact le_rfl
  | cons op rest => cases op <;> exact le_max_left _ _

/-- Slot-initialization safety: every `loadSlot` accesses an address already written by
`storeSlot` (or initially in `dom`). -/
@[expose] def optWellFormed : (ℕ → Prop) → ℕ → List OptOp → Prop
  | _, _, [] => True
  | dom, addr, op :: rest =>
    match op with
    | .halt => True
    | .addrZero => optWellFormed dom 0 rest
    | .addrDbl0 => optWellFormed dom (2 * addr) rest
    | .addrDbl1 => optWellFormed dom (2 * addr + 1) rest
    | .loadSlot => dom addr ∧ optWellFormed dom addr rest
    | .storeSlot => optWellFormed (fun a => a = addr ∨ dom a) addr rest
    | _ => optWellFormed dom addr rest

@[simp] theorem optWellFormed_nil (dom : ℕ → Prop) (addr : ℕ) : optWellFormed dom addr [] ↔ True :=
  Iff.rfl
@[simp] theorem optWellFormed_halt (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.halt :: rest) ↔ True := Iff.rfl
@[simp] theorem optWellFormed_addrZero (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.addrZero :: rest) ↔ optWellFormed dom 0 rest := Iff.rfl
@[simp] theorem optWellFormed_addrDbl0 (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.addrDbl0 :: rest) ↔ optWellFormed dom (2 * addr) rest := Iff.rfl
@[simp] theorem optWellFormed_addrDbl1 (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.addrDbl1 :: rest) ↔ optWellFormed dom (2 * addr + 1) rest := Iff.rfl
@[simp] theorem optWellFormed_loadSlot (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.loadSlot :: rest) ↔ dom addr ∧ optWellFormed dom addr rest := Iff.rfl
@[simp] theorem optWellFormed_storeSlot (dom : ℕ → Prop) (addr : ℕ) (rest : List OptOp) :
    optWellFormed dom addr (.storeSlot :: rest) ↔
      optWellFormed (fun a => a = addr ∨ dom a) addr rest := Iff.rfl
@[simp] theorem optWellFormed_other (dom : ℕ → Prop) (addr : ℕ) {op : OptOp}
    (h0 : op ≠ .halt) (h1 : op ≠ .addrZero) (h2 : op ≠ .addrDbl0) (h3 : op ≠ .addrDbl1)
    (h4 : op ≠ .loadSlot) (h5 : op ≠ .storeSlot) (rest : List OptOp) :
    optWellFormed dom addr (op :: rest) ↔ optWellFormed dom addr rest := by
  cases op <;> simp_all [optWellFormed]

/-! ### Tape layout, registers, and `Option ℝ` representation -/

/-- `Option ℝ` bytecode evaluator register holding the definedness flag of operand A. -/
abbrev optRFA (k : ℕ) : ℕ := 18 + 2 * k
/-- `Option ℝ` bytecode evaluator register holding the definedness flag of operand B. -/
abbrev optRFB (k : ℕ) : ℕ := 19 + 2 * k
/-- `Option ℝ` bytecode evaluator register holding the current memory slot address. -/
abbrev optRAddr (k : ℕ) : ℕ := 20 + 2 * k

/-- Representation of `x : Option ℝ` by `(flag, val)`: `none` iff `flag = 0`, `some r` iff
`flag = 1 ∧ val = r`. -/
@[expose] def optRepr (x : Option ℝ) (f v : ℝ) : Prop :=
  match x with
  | none => f = 0
  | some r => f = 1 ∧ v = r

@[simp] theorem optRepr_none (f v : ℝ) : optRepr none f v ↔ f = 0 := Iff.rfl
@[simp] theorem optRepr_some (r f v : ℝ) : optRepr (some r) f v ↔ f = 1 ∧ v = r := Iff.rfl

theorem optRepr_flag_zero_or_one {x : Option ℝ} {f v : ℝ} (h : optRepr x f v) :
    f = 0 ∨ f = 1 := by
  cases x with
  | none => exact Or.inl h
  | some _ => exact Or.inr h.1

/-- Interleaved quad tape cell `outCell n k (outLen + 4 * j + m)` (`m = 0` stack flag, `1` stack
val, `2` slot flag, `3` slot val). Strictly disjoint from `outCell n k i` (`i < outLen`). -/
@[expose] def quadCell (n k outLen j m : ℕ) : ℕ :=
  outCell n k (outLen + 4 * j + m)

theorem quadCell_le_outCell {n k outLen j m M : ℕ} (h : outLen + 4 * j + m ≤ M) :
    quadCell n k outLen j m ≤ outCell n k M :=
  outCell_mono h

theorem quadCell_ne_outCell {n k outLen j m i : ℕ} (hi : i < outLen) :
    quadCell n k outLen j m ≠ outCell n k i := by
  intro h; have := outCell_injective n k h; omega

theorem quadCell_inj {n k outLen j₁ j₂ m₁ m₂ : ℕ} (hm₁ : m₁ < 4) (hm₂ : m₂ < 4)
    (h : quadCell n k outLen j₁ m₁ = quadCell n k outLen j₂ m₂) : j₁ = j₂ ∧ m₁ = m₂ := by
  have := outCell_injective n k h; omega

/-- Seek head to `quadCell n k outLen (idxReg - subOff) modOff` (20 instructions, ends at
`base + 20`). -/
@[expose] def emitSeekQuad (base k idxReg subOff modOff : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp (subOff : ℚ) (base + 1),
    .sub (bcRTmpIdx k) idxReg simRTmp (base + 2),
    .const simRTmp 4 (base + 3),
    .mul (bcRTmpIdx k) simRTmp (bcRTmpIdx k) (base + 4),
    .const simRTmp (modOff : ℚ) (base + 5),
    .add (bcRTmpIdx k) (bcRTmpIdx k) simRTmp (base + 6),
    .add (bcRTmpIdx k) simROutLen (bcRTmpIdx k) (base + 7) ] ++
  emitOutAddr (base + 7) k (bcRTmpIdx k) (base + 12) ++
  emitSeek (base + 12) simRHead simRTgt simROne simRTmp (base + 20)

@[simp] theorem emitSeekQuad_length (base k idxReg subOff modOff : ℕ) :
    (emitSeekQuad base k idxReg subOff modOff).length = 20 := by
  simp [emitSeekQuad]

theorem emitSeekQuad_oracleFree (base k idxReg subOff modOff : ℕ) :
    BlockOracleFree (emitSeekQuad base k idxReg subOff modOff) := by
  refine blockOracleFree_append (blockOracleFree_append ?_ (emitOutAddr_oracleFree _ _ _ _))
    (emitSeek_oracleFree _ _ _ _ _ _)
  intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Correctness of `emitSeekQuad`: moves `head` to `quadCell n k outLen (idxVal - subOff) modOff`
in `≤ 12 * H + 15` steps while preserving all non-scratch registers. -/
theorem emitSeekQuad_sim {M : RationalBSSMachine} {base k n outLen idxVal subOff modOff H : ℕ}
    {idxReg : ℕ} (hBlk : CodeBlockAt M base (emitSeekQuad base k idxReg subOff modOff))
    (hIdxNeTmp : idxReg ≠ simRTmp) (_hIdxNeTmpIdx : idxReg ≠ bcRTmpIdx k)
    (hSub : subOff ≤ idxVal) (c : BSSConfig) (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrOne : c.regs simROne = 1) (hrHead : c.regs simRHead = (c.head : ℝ))
    (hrLen : c.regs simRLen = (n : ℝ)) (hrOut : c.regs simROutLen = (outLen : ℝ))
    (hrIdx : c.regs idxReg = (idxVal : ℝ))
    (hHd : c.head ≤ H) (hCell : quadCell n k outLen (idxVal - subOff) modOff ≤ H) :
    ∃ (steps : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 12 * H + 16 ∧
      regs' simRHead = (quadCell n k outLen (idxVal - subOff) modOff : ℝ) ∧
      (∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k → regs' r = c.regs r) ∧
      BSSSteps M.toReal ∅ steps c
        { c with
          pc := base + 20
          head := quadCell n k outLen (idxVal - subOff) modOff
          regs := regs' } := by
  have hPre := (hBlk.append_left).append_left
  have hOA : CodeBlockAt M (base + 7) (emitOutAddr (base + 7) k (bcRTmpIdx k) (base + 12)) := by
    simpa [List.length_cons, List.length_nil] using (hBlk.append_left).append_right
  have hSk : CodeBlockAt M (base + 12)
      (emitSeek (base + 12) simRHead simRTgt simROne simRTmp (base + 20)) := by
    simpa [List.length_append, List.length_cons, List.length_nil] using hBlk.append_right
  have step_at (j : ℕ) (hj : j < 7) := hPre.at_offset hj
  let c1 : BSSConfig :=
    { c with pc := base + 1, regs := Function.update c.regs simRTmp (subOff : ℝ) }
  let c2 : BSSConfig :=
    { c1 with
      pc := base + 2
      regs := Function.update c1.regs (bcRTmpIdx k) ((idxVal - subOff : ℕ) : ℝ) }
  let c3 : BSSConfig :=
    { c2 with pc := base + 3, regs := Function.update c2.regs simRTmp 4 }
  let c4 : BSSConfig :=
    { c3 with
      pc := base + 4
      regs := Function.update c3.regs (bcRTmpIdx k) ((4 * (idxVal - subOff) : ℕ) : ℝ) }
  let c5 : BSSConfig :=
    { c4 with pc := base + 5, regs := Function.update c4.regs simRTmp (modOff : ℝ) }
  let c6 : BSSConfig :=
    { c5 with
      pc := base + 6
      regs := Function.update c5.regs (bcRTmpIdx k) ((4 * (idxVal - subOff) + modOff : ℕ) : ℝ) }
  let c7 : BSSConfig :=
    { c6 with
      pc := base + 7
      regs := Function.update c6.regs (bcRTmpIdx k)
        ((outLen + 4 * (idxVal - subOff) + modOff : ℕ) : ℝ) }
  have h01 : BSSSteps M.toReal ∅ 1 c c1 := by
    have h0 := step_at 0 (by omega); simp only [Nat.add_zero, List.getElem_cons_zero,
      BSSInstr.map_const, Rat.cast_natCast] at h0
    exact BSSSteps.one_of_step (BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0))
  have h12 : BSSSteps M.toReal ∅ 1 c1 c2 := by
    have h1 := step_at 1 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_sub] at h1
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_sub (by exact hhalted) (by exact h1)]
    simp [c1, c2, Function.update_of_ne hIdxNeTmp, hrIdx, Nat.cast_sub hSub]
  have h23 : BSSSteps M.toReal ∅ 1 c2 c3 := by
    have h2 := step_at 2 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_const, Rat.cast_ofNat] at h2
    exact BSSSteps.one_of_step (BSSMachine.step_const (by exact hhalted) (by exact h2))
  have h34 : BSSSteps M.toReal ∅ 1 c3 c4 := by
    have h3 := step_at 3 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_mul] at h3
    have hne : bcRTmpIdx k ≠ simRTmp := by change 17 + 2 * k ≠ 9; omega
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_mul (by exact hhalted) (by exact h3)]
    simp [c1, c2, c3, c4, Function.update_of_ne hne, Nat.cast_mul]
  have h45 : BSSSteps M.toReal ∅ 1 c4 c5 := by
    have h4 := step_at 4 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_const, Rat.cast_natCast] at h4
    exact BSSSteps.one_of_step (BSSMachine.step_const (by exact hhalted) (by exact h4))
  have h56 : BSSSteps M.toReal ∅ 1 c5 c6 := by
    have h5 := step_at 5 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_add] at h5
    have hne : bcRTmpIdx k ≠ simRTmp := by change 17 + 2 * k ≠ 9; omega
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_add (by exact hhalted) (by exact h5)]
    simp [c1, c2, c3, c4, c5, c6, Function.update_of_ne hne, Nat.cast_add]
  have h67 : BSSSteps M.toReal ∅ 1 c6 c7 := by
    have h6 := step_at 6 (by omega); simp only [List.getElem_cons_succ, List.getElem_cons_zero,
      BSSInstr.map_add] at h6
    have hne1 : simROutLen ≠ bcRTmpIdx k := by change 5 ≠ 17 + 2 * k; omega
    refine BSSSteps.one_of_step ?_
    rw [BSSMachine.step_add (by exact hhalted) (by exact h6)]
    simp [c1, c2, c3, c4, c5, c6, c7, Function.update_of_ne hne1, hrOut, Nat.cast_add, add_assoc]
  have hc7Pres : ∀ r, r ≠ simRTmp → r ≠ bcRTmpIdx k → c7.regs r = c.regs r := by
    intro r h1 h2
    simp [c7, c6, c5, c4, c3, c2, c1, Function.update_of_ne h1, Function.update_of_ne h2]
  have hstPre : BSSSteps M.toReal ∅ 7 c c7 :=
    (((((h01.trans h12).trans h23).trans h34).trans h45).trans h56).trans h67
  obtain ⟨rgOA, hTgtOA, hPresOA, hstOA⟩ :=
    emitOutAddr_spec (A := ∅) hOA (by change 17 + 2 * k ≠ 9; omega) c7 n
      (outLen + 4 * (idxVal - subOff) + modOff) hhalted rfl
      (by rw [hc7Pres simRLen (by decide) (by change 3 ≠ 17 + 2 * k; omega)]; exact hrLen)
      (by simp [c7])
  let cOA : BSSConfig := { c7 with pc := base + 12, regs := rgOA }
  have hPresOA' : ∀ r, r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k → rgOA r = c.regs r := by
    intro r h1 h2 h3; rw [hPresOA r h1 h2, hc7Pres r h2 h3]
  obtain ⟨sSk, rgSk, hsSk, hHdSk, hPresSk, hstSk⟩ :=
    emitSeek_spec (A := ∅) hSk (by decide) (by decide) (by decide) (by decide) (by decide)
      cOA (quadCell n k outLen (idxVal - subOff) modOff) hhalted rfl
      (by dsimp only [cOA, c7, c6, c5, c4, c3, c2, c1]
          rw [hPresOA' simRHead (by decide) (by decide) (by change 2 ≠ 17 + 2 * k; omega)]
          exact hrHead)
      (by simpa [quadCell] using hTgtOA)
      (by dsimp only [cOA]
          rw [hPresOA' simROne (by decide) (by decide) (by change 1 ≠ 17 + 2 * k; omega)]
          exact hrOne)
  dsimp only [cOA, c7, c6, c5, c4, c3, c2, c1] at hsSk
  refine ⟨7 + 5 + sSk, rgSk, by omega, hHdSk, fun r h1 h2 h3 h4 => ?_,
    (hstPre.trans hstOA).trans hstSk⟩
  rw [hPresSk r h1 h3]; exact hPresOA' r h2 h3 h4

/-- State invariant for the `Option ℝ` bytecode evaluator, parameterized by initialized slot
domain `dom`. -/
@[expose] def OptInv (k n outLen : ℕ) (out : List Bool) (pos addr : ℕ)
    (dom : ℕ → Prop) (slots : ℕ → Option ℝ) (stk : List (Option ℝ)) (c : BSSConfig) : Prop :=
  c.halted = none ∧
  c.regs simRZero = 0 ∧
  c.regs simROne = 1 ∧
  c.regs simRHead = (c.head : ℝ) ∧
  c.regs simRLen = (n : ℝ) ∧
  c.regs simROutLen = (outLen : ℝ) ∧
  c.regs (bcRIdx k) = (pos : ℝ) ∧
  c.regs (bcRSp k) = (stk.length : ℝ) ∧
  c.regs (optRAddr k) = (addr : ℝ) ∧
  (∀ i < outLen, c.tape (outCell n k i) = if out.getD i false then 1 else 0) ∧
  (∀ j (hj : j < stk.length),
    optRepr (stk[stk.length - 1 - j]'(by omega))
      (c.tape (quadCell n k outLen j 0)) (c.tape (quadCell n k outLen j 1))) ∧
  (∀ a : ℕ, dom a → optRepr (slots a)
    (c.tape (quadCell n k outLen a 2)) (c.tape (quadCell n k outLen a 3)))

/-! ### Invariant and tape update helpers -/

theorem optInv_update {k n outLen pos pos' addr addr' : ℕ} {out : List Bool}
    {dom dom' : ℕ → Prop} {slots slots' : ℕ → Option ℝ} {stk stk' : List (Option ℝ)}
    {c : BSSConfig} (hInv : OptInv k n outLen out pos addr dom slots stk c)
    {pc' head' : ℕ} {rg' tp' : ℕ → ℝ}
    (h0 : rg' simRZero = c.regs simRZero) (h1 : rg' simROne = c.regs simROne)
    (hH : rg' simRHead = (head' : ℝ)) (hL : rg' simRLen = c.regs simRLen)
    (hO : rg' simROutLen = c.regs simROutLen) (hI : rg' (bcRIdx k) = (pos' : ℝ))
    (hS : rg' (bcRSp k) = (stk'.length : ℝ)) (hA : rg' (optRAddr k) = (addr' : ℝ))
    (hOut : ∀ i < outLen, tp' (outCell n k i) = if out.getD i false then 1 else 0)
    (hStk : ∀ j (hj : j < stk'.length),
      optRepr (stk'[stk'.length - 1 - j]'(by omega))
        (tp' (quadCell n k outLen j 0)) (tp' (quadCell n k outLen j 1)))
    (hSl : ∀ a : ℕ, dom' a → optRepr (slots' a)
      (tp' (quadCell n k outLen a 2)) (tp' (quadCell n k outLen a 3))) :
    OptInv k n outLen out pos' addr' dom' slots' stk'
      { c with pc := pc', head := head', regs := rg', tape := tp' } :=
  ⟨hInv.1, h0.trans hInv.2.1, h1.trans hInv.2.2.1, hH, hL.trans hInv.2.2.2.2.1,
    hO.trans hInv.2.2.2.2.2.1, hI, hS, hA, hOut, hStk, hSl⟩

theorem tpOut_update_quadCell {n k outLen j0 m0 : ℕ} {out : List Bool} {tp : ℕ → ℝ} {val : ℝ}
    (htpOut : ∀ i < outLen, tp (outCell n k i) = if out.getD i false then 1 else 0) :
    ∀ i < outLen,
      Function.update tp (quadCell n k outLen j0 m0) val (outCell n k i) =
        if out.getD i false then 1 else 0 := by
  intro i hi
  rw [Function.update_of_ne (quadCell_ne_outCell hi).symm]
  exact htpOut i hi

theorem tpSlots_update_stk {n k outLen j0 m0 : ℕ} (hm0 : m0 < 2) {dom : ℕ → Prop}
    {slots : ℕ → Option ℝ} {tp : ℕ → ℝ} {val : ℝ}
    (hSl : ∀ a, dom a →
      optRepr (slots a) (tp (quadCell n k outLen a 2)) (tp (quadCell n k outLen a 3))) :
    ∀ a, dom a →
      optRepr (slots a)
        (Function.update tp (quadCell n k outLen j0 m0) val (quadCell n k outLen a 2))
        (Function.update tp (quadCell n k outLen j0 m0) val (quadCell n k outLen a 3)) := by
  intro a ha
  have hne2 : quadCell n k outLen a 2 ≠ quadCell n k outLen j0 m0 := by
    intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
  have hne3 : quadCell n k outLen a 3 ≠ quadCell n k outLen j0 m0 := by
    intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
  rw [Function.update_of_ne hne2, Function.update_of_ne hne3]
  exact hSl a ha

theorem tpStk_update_slot {n k outLen a0 m0 : ℕ} (hm0 : m0 = 2 ∨ m0 = 3)
    {stk : List (Option ℝ)} {tp : ℕ → ℝ} {val : ℝ}
    (hStk : ∀ j (hj : j < stk.length),
      optRepr (stk[stk.length - 1 - j]'(by omega))
        (tp (quadCell n k outLen j 0)) (tp (quadCell n k outLen j 1))) :
    ∀ j (hj : j < stk.length),
      optRepr (stk[stk.length - 1 - j]'(by omega))
        (Function.update tp (quadCell n k outLen a0 m0) val (quadCell n k outLen j 0))
        (Function.update tp (quadCell n k outLen a0 m0) val (quadCell n k outLen j 1)) := by
  intro j hj
  have hne0 : quadCell n k outLen j 0 ≠ quadCell n k outLen a0 m0 := by
    intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
  have hne1 : quadCell n k outLen j 1 ≠ quadCell n k outLen a0 m0 := by
    intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
  rw [Function.update_of_ne hne0, Function.update_of_ne hne1]
  exact hStk j hj

theorem tpStk_optWrite {n k outLen : ℕ} {stk : List (Option ℝ)} {tp : ℕ → ℝ}
    {x : Option ℝ} {f v : ℝ} (hRepr : optRepr x f v)
    (hStk : ∀ j (hj : j < stk.length),
      optRepr (stk[stk.length - 1 - j]'(by omega))
        (tp (quadCell n k outLen j 0)) (tp (quadCell n k outLen j 1))) :
    let tp' := Function.update (Function.update tp (quadCell n k outLen stk.length 0) f)
      (quadCell n k outLen stk.length 1) v
    ∀ j (hj : j < (x :: stk).length),
      optRepr ((x :: stk)[(x :: stk).length - 1 - j]'(by omega))
        (tp' (quadCell n k outLen j 0)) (tp' (quadCell n k outLen j 1)) := by
  intro tp' j hj
  simp only [List.length_cons] at hj ⊢
  by_cases hjeq : j = stk.length
  · subst hjeq
    have hne : quadCell n k outLen stk.length 0 ≠ quadCell n k outLen stk.length 1 := by
      intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
    simp only [tp', Function.update_self, Function.update_of_ne hne,
      show stk.length + 1 - 1 - stk.length = 0 by omega, List.getElem_cons_zero]
    exact hRepr
  · have hne00 : quadCell n k outLen j 0 ≠ quadCell n k outLen stk.length 0 := by
      intro h; exact hjeq (quadCell_inj (by omega) (by omega) h).1
    have hne01 : quadCell n k outLen j 0 ≠ quadCell n k outLen stk.length 1 := by
      intro h; exact hjeq (quadCell_inj (by omega) (by omega) h).1
    have hne10 : quadCell n k outLen j 1 ≠ quadCell n k outLen stk.length 0 := by
      intro h; exact hjeq (quadCell_inj (by omega) (by omega) h).1
    have hne11 : quadCell n k outLen j 1 ≠ quadCell n k outLen stk.length 1 := by
      intro h; exact hjeq (quadCell_inj (by omega) (by omega) h).1
    simp only [tp', Function.update_of_ne hne01, Function.update_of_ne hne00,
      Function.update_of_ne hne11, Function.update_of_ne hne10,
      show stk.length + 1 - 1 - j = (stk.length - 1 - j) + 1 by omega, List.getElem_cons_succ]
    exact hStk j (by omega)

theorem tpSlots_optStore {n k outLen addr : ℕ} {dom : ℕ → Prop} {slots : ℕ → Option ℝ}
    {tp : ℕ → ℝ} {x : Option ℝ} {f v : ℝ} (hRepr : optRepr x f v)
    (hSl : ∀ a, dom a →
      optRepr (slots a) (tp (quadCell n k outLen a 2)) (tp (quadCell n k outLen a 3))) :
    let tp' := Function.update (Function.update tp (quadCell n k outLen addr 2) f)
      (quadCell n k outLen addr 3) v
    ∀ a, (a = addr ∨ dom a) →
      optRepr (Function.update slots addr x a)
        (tp' (quadCell n k outLen a 2)) (tp' (quadCell n k outLen a 3)) := by
  intro tp' a ha
  by_cases haeq : a = addr
  · subst haeq
    have hne : quadCell n k outLen a 2 ≠ quadCell n k outLen a 3 := by
      intro h; have := (quadCell_inj (by omega) (by omega) h).2; omega
    simp only [tp', Function.update_self, Function.update_of_ne hne]
    exact hRepr
  · have hda : dom a := ha.resolve_left haeq
    have hne22 : quadCell n k outLen a 2 ≠ quadCell n k outLen addr 2 := by
      intro h; exact haeq (quadCell_inj (by omega) (by omega) h).1
    have hne23 : quadCell n k outLen a 2 ≠ quadCell n k outLen addr 3 := by
      intro h; exact haeq (quadCell_inj (by omega) (by omega) h).1
    have hne32 : quadCell n k outLen a 3 ≠ quadCell n k outLen addr 2 := by
      intro h; exact haeq (quadCell_inj (by omega) (by omega) h).1
    have hne33 : quadCell n k outLen a 3 ≠ quadCell n k outLen addr 3 := by
      intro h; exact haeq (quadCell_inj (by omega) (by omega) h).1
    simp only [tp', Function.update_of_ne haeq, Function.update_of_ne hne23,
      Function.update_of_ne hne22, Function.update_of_ne hne33, Function.update_of_ne hne32]
    exact hSl a hda

/-! ### Modular blocks of `emitOptEvalCont` -/

/-- Push `(fReg, vReg)` onto the `Option ℝ` stack (43 instructions, ends at `fetchPC`). -/
@[expose] def emitOptPush (base k fReg vReg fetchPC : ℕ) : List (BSSInstr ℚ) :=
  emitSeekQuad base k (bcRSp k) 0 0 ++
  [ .store fReg (base + 21) ] ++
  emitSeekQuad (base + 21) k (bcRSp k) 0 1 ++
  [ .store vReg (base + 42),
    .add (bcRSp k) (bcRSp k) simROne fetchPC ]

@[simp] theorem emitOptPush_length (base k fReg vReg fetchPC : ℕ) :
    (emitOptPush base k fReg vReg fetchPC).length = 43 := by
  simp [emitOptPush]

theorem emitOptPush_oracleFree (base k fReg vReg fetchPC : ℕ) :
    BlockOracleFree (emitOptPush base k fReg vReg fetchPC) := by
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (emitSeekQuad_oracleFree _ _ _ _ _) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial

/-- Generic unary stack-top modifier: checks `sp ≥ 1`, loads top `(optRFA, bcRA)`, runs `body`
(length `L`, entering `base + 44` and exiting `base + 44 + L`), stores back `(optRFA, bcRA)`,
jumps to `fetchPC`. Total length `86 + L`. -/
@[expose] def emitOptUnary (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ)) :
    List (BSSInstr ℚ) :=
  let L := body.length
  [ .sub simRTmp (bcRSp k) simROne (base + 1),
    .branchGe simRTmp (base + 2) rejectPC ] ++
  emitSeekQuad (base + 2) k (bcRSp k) 1 0 ++
  [ .load (optRFA k) (base + 23) ] ++
  emitSeekQuad (base + 23) k (bcRSp k) 1 1 ++
  [ .load (bcRA k) (base + 44) ] ++
  body ++
  emitSeekQuad (base + 44 + L) k (bcRSp k) 1 0 ++
  [ .store (optRFA k) (base + 65 + L) ] ++
  emitSeekQuad (base + 65 + L) k (bcRSp k) 1 1 ++
  [ .store (bcRA k) fetchPC ]

@[simp] theorem emitOptUnary_length (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ)) :
    (emitOptUnary base k fetchPC rejectPC body).length = 86 + body.length := by
  simp [emitOptUnary]; omega

theorem CodeBlockAt.emitOptUnary_body {M : RationalBSSMachine} {base k fetchPC rejectPC : ℕ}
    {body : List (BSSInstr ℚ)}
    (hB : CodeBlockAt M base (emitOptUnary base k fetchPC rejectPC body)) :
    CodeBlockAt M (base + 44) body := by
  have h1 := ((((hB.append_left).append_left).append_left).append_left).append_right
  simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using h1

theorem emitOptUnary_oracleFree (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ))
    (hBody : BlockOracleFree body) :
    BlockOracleFree (emitOptUnary base k fetchPC rejectPC body) := by
  unfold emitOptUnary
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
      (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append ?_
        (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
      hBody) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial

/-- Generic binary stack op: checks `sp ≥ 2`, loads top `b` into `(optRFB, bcRB)`, loads second `a`
into `(optRFA, bcRA)`, runs `body` (length `L`, entering `base + 87`, exiting `base + 87 + L`),
stores `(optRFA, bcRA)` at `sp - 2`, decrements `sp`, jumps to `fetchPC`. Length `130 + L`. -/
@[expose] def emitOptBinary (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ)) :
    List (BSSInstr ℚ) :=
  let L := body.length
  [ .const simRTmp 2 (base + 1),
    .sub simRTmp (bcRSp k) simRTmp (base + 2),
    .branchGe simRTmp (base + 3) rejectPC ] ++
  emitSeekQuad (base + 3) k (bcRSp k) 1 0 ++
  [ .load (optRFB k) (base + 24) ] ++
  emitSeekQuad (base + 24) k (bcRSp k) 1 1 ++
  [ .load (bcRB k) (base + 45) ] ++
  emitSeekQuad (base + 45) k (bcRSp k) 2 0 ++
  [ .load (optRFA k) (base + 66) ] ++
  emitSeekQuad (base + 66) k (bcRSp k) 2 1 ++
  [ .load (bcRA k) (base + 87) ] ++
  body ++
  emitSeekQuad (base + 87 + L) k (bcRSp k) 2 0 ++
  [ .store (optRFA k) (base + 108 + L) ] ++
  emitSeekQuad (base + 108 + L) k (bcRSp k) 2 1 ++
  [ .store (bcRA k) (base + 129 + L),
    .sub (bcRSp k) (bcRSp k) simROne fetchPC ]

@[simp] theorem emitOptBinary_length (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ)) :
    (emitOptBinary base k fetchPC rejectPC body).length = 130 + body.length := by
  simp [emitOptBinary]; omega

theorem CodeBlockAt.emitOptBinary_body {M : RationalBSSMachine} {base k fetchPC rejectPC : ℕ}
    {body : List (BSSInstr ℚ)}
    (hB : CodeBlockAt M base (emitOptBinary base k fetchPC rejectPC body)) :
    CodeBlockAt M (base + 87) body := by
  have h1 := ((((hB.append_left).append_left).append_left).append_left).append_right
  simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using h1

theorem emitOptBinary_oracleFree (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ))
    (hBody : BlockOracleFree body) :
    BlockOracleFree (emitOptBinary base k fetchPC rejectPC body) := by
  unfold emitOptBinary
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
      (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
        (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
          (blockOracleFree_append ?_ (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
          (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
        (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) hBody)
      (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial

/-- `optMul` core body (22 instructions, entering `p`, exiting `p + 22`). -/
@[expose] def bodyOptMul (p k : ℕ) : List (BSSInstr ℚ) :=
  let checkA0 := p + 2
  let checkFB := p + 7
  let checkB0 := p + 9
  let doMul := p + 14
  let retZero := p + 17
  let done := p + 22
  [ .sub simRTmp (optRFA k) simROne (p + 1),
    .branchGe simRTmp checkA0 checkFB ] ++
  emitEqTest checkA0 (bcRA k) simRZero simRTmp 0 retZero checkFB ++
  [ .sub simRTmp (optRFB k) simROne (p + 8),
    .branchGe simRTmp checkB0 doMul ] ++
  emitEqTest checkB0 (bcRB k) simRZero simRTmp 0 retZero doMul ++
  [ .mul (optRFA k) (optRFA k) (optRFB k) (p + 15),
    .mul (bcRA k) (bcRA k) (bcRB k) (p + 16),
    .copy simRTmp simRZero done,
    .const (optRFA k) 1 (p + 18),
    .const (bcRA k) 0 (p + 19),
    .copy simRTmp simRZero (p + 20),
    .copy simRTmp simRZero (p + 21),
    .copy simRTmp simRZero done ]

@[simp] theorem bodyOptMul_length (p k : ℕ) : (bodyOptMul p k).length = 22 := by
  simp [bodyOptMul]

theorem bodyOptMul_oracleFree (p k : ℕ) : BlockOracleFree (bodyOptMul p k) := by
  unfold bodyOptMul
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append ?_ (emitEqTest_oracleFree _ _ _ _ _ _ _)) ?_)
    (emitEqTest_oracleFree _ _ _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

/-- `optDiv` core body (28 instructions, entering `p`, exiting `p + 28`). -/
@[expose] def bodyOptDiv (p k : ℕ) : List (BSSInstr ℚ) :=
  let checkB0 := p + 2
  let checkFA := p + 7
  let checkA0 := p + 9
  let checkFB2 := p + 14
  let doDiv := p + 16
  let retZero := p + 19
  let retNone := p + 23
  let done := p + 28
  [ .sub simRTmp (optRFB k) simROne (p + 1),
    .branchGe simRTmp checkB0 checkFA ] ++
  emitEqTest checkB0 (bcRB k) simRZero simRTmp 0 retNone checkFA ++
  [ .sub simRTmp (optRFA k) simROne (p + 8),
    .branchGe simRTmp checkA0 retNone ] ++
  emitEqTest checkA0 (bcRA k) simRZero simRTmp 0 retZero checkFB2 ++
  [ .sub simRTmp (optRFB k) simROne (p + 15),
    .branchGe simRTmp doDiv retNone,
    .const (optRFA k) 1 (p + 17),
    .div (bcRA k) (bcRA k) (bcRB k) (p + 18),
    .copy simRTmp simRZero done,
    .const (optRFA k) 1 (p + 20),
    .const (bcRA k) 0 (p + 21),
    .copy simRTmp simRZero (p + 22),
    .copy simRTmp simRZero done,
    .const (optRFA k) 0 (p + 24),
    .const (bcRA k) 0 (p + 25),
    .copy simRTmp simRZero (p + 26),
    .copy simRTmp simRZero (p + 27),
    .copy simRTmp simRZero done ]

@[simp] theorem bodyOptDiv_length (p k : ℕ) : (bodyOptDiv p k).length = 28 := by
  simp [bodyOptDiv]

theorem bodyOptDiv_oracleFree (p k : ℕ) : BlockOracleFree (bodyOptDiv p k) := by
  unfold bodyOptDiv
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append ?_ (emitEqTest_oracleFree _ _ _ _ _ _ _)) ?_)
    (emitEqTest_oracleFree _ _ _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> trivial

/-- `optSg` core body (4 instructions, entering `p`, exiting `p + 4`). -/
@[expose] def bodyOptSg (p k : ℕ) : List (BSSInstr ℚ) :=
  [ .branchGe (bcRA k) (p + 1) (p + 2),
    .const (bcRA k) 1 (p + 4),
    .const (bcRA k) 0 (p + 3),
    .copy simRTmp simRZero (p + 4) ]

@[simp] theorem bodyOptSg_length (p k : ℕ) : (bodyOptSg p k).length = 4 := rfl

theorem CodeBlockAt.bodyOptSg_instrs {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptSg p k)) :
    M.toReal.code[p]? = some (.branchGe (bcRA k) (p + 1) (p + 2)) ∧
    M.toReal.code[p + 1]? = some (.const (bcRA k) 1 (p + 4)) ∧
    M.toReal.code[p + 2]? = some (.const (bcRA k) 0 (p + 3)) ∧
    M.toReal.code[p + 3]? = some (.copy simRTmp simRZero (p + 4)) :=
  ⟨by simpa [bodyOptSg] using hBlk.at_offset (j := 0) (by simp),
   by simpa [bodyOptSg] using hBlk.at_offset (j := 1) (by simp),
   by simpa [bodyOptSg] using hBlk.at_offset (j := 2) (by simp),
   by simpa [bodyOptSg] using hBlk.at_offset (j := 3) (by simp)⟩

/-- `optMax` core body (5 instructions, entering `p`, exiting `p + 5`). -/
@[expose] def bodyOptMax (p k : ℕ) : List (BSSInstr ℚ) :=
  [ .mul (optRFA k) (optRFA k) (optRFB k) (p + 1),
    .sub simRTmp (bcRA k) (bcRB k) (p + 2),
    .branchGe simRTmp (p + 5) (p + 3),
    .copy (bcRA k) (bcRB k) (p + 4),
    .copy simRTmp simRZero (p + 5) ]

@[simp] theorem bodyOptMax_length (p k : ℕ) : (bodyOptMax p k).length = 5 := rfl

theorem CodeBlockAt.bodyOptMax_instrs {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptMax p k)) :
    M.toReal.code[p]? = some (.mul (optRFA k) (optRFA k) (optRFB k) (p + 1)) ∧
    M.toReal.code[p + 1]? = some (.sub simRTmp (bcRA k) (bcRB k) (p + 2)) ∧
    M.toReal.code[p + 2]? = some (.branchGe simRTmp (p + 5) (p + 3)) ∧
    M.toReal.code[p + 3]? = some (.copy (bcRA k) (bcRB k) (p + 4)) ∧
    M.toReal.code[p + 4]? = some (.copy simRTmp simRZero (p + 5)) :=
  ⟨by simpa [bodyOptMax] using hBlk.at_offset (j := 0) (by simp),
   by simpa [bodyOptMax] using hBlk.at_offset (j := 1) (by simp),
   by simpa [bodyOptMax] using hBlk.at_offset (j := 2) (by simp),
   by simpa [bodyOptMax] using hBlk.at_offset (j := 3) (by simp),
   by simpa [bodyOptMax] using hBlk.at_offset (j := 4) (by simp)⟩

/-- `optCoalesce` core body (5 instructions, entering `p`, exiting `p + 5`). -/
@[expose] def bodyOptCoalesce (p k : ℕ) : List (BSSInstr ℚ) :=
  [ .sub simRTmp (optRFA k) simROne (p + 1),
    .branchGe simRTmp (p + 5) (p + 2),
    .copy (optRFA k) (optRFB k) (p + 3),
    .copy (bcRA k) (bcRB k) (p + 4),
    .copy simRTmp simRZero (p + 5) ]

@[simp] theorem bodyOptCoalesce_length (p k : ℕ) : (bodyOptCoalesce p k).length = 5 := rfl

theorem CodeBlockAt.bodyOptCoalesce_instrs {M : RationalBSSMachine} {p k : ℕ}
    (hBlk : CodeBlockAt M p (bodyOptCoalesce p k)) :
    M.toReal.code[p]? = some (.sub simRTmp (optRFA k) simROne (p + 1)) ∧
    M.toReal.code[p + 1]? = some (.branchGe simRTmp (p + 5) (p + 2)) ∧
    M.toReal.code[p + 2]? = some (.copy (optRFA k) (optRFB k) (p + 3)) ∧
    M.toReal.code[p + 3]? = some (.copy (bcRA k) (bcRB k) (p + 4)) ∧
    M.toReal.code[p + 4]? = some (.copy simRTmp simRZero (p + 5)) :=
  ⟨by simpa [bodyOptCoalesce] using hBlk.at_offset (j := 0) (by simp),
   by simpa [bodyOptCoalesce] using hBlk.at_offset (j := 1) (by simp),
   by simpa [bodyOptCoalesce] using hBlk.at_offset (j := 2) (by simp),
   by simpa [bodyOptCoalesce] using hBlk.at_offset (j := 3) (by simp),
   by simpa [bodyOptCoalesce] using hBlk.at_offset (j := 4) (by simp)⟩

/-- Handler PC for each `OptOp` inside `emitOptEvalCont base k boolMode`. -/
@[expose] def optTargetPC (base : ℕ) : OptOp → ℕ
  | .halt => base + 168
  | .pushZero => base + 224
  | .dblAdd0 => base + 267
  | .dblAdd1 => base + 354
  | .neg => base + 442
  | .optAdd => base + 529
  | .optMul => base + 661
  | .optDiv => base + 813
  | .optSg => base + 971
  | .optMax => base + 1061
  | .optCoalesce => base + 1196
  | .addrZero => base + 1331
  | .addrDbl0 => base + 1332
  | .addrDbl1 => base + 1333
  | .loadSlot => base + 1335
  | .storeSlot => base + 1420

@[simp] theorem optTargetPC_halt (base : ℕ) : optTargetPC base .halt = base + 168 := rfl
@[simp] theorem optTargetPC_pushZero (base : ℕ) : optTargetPC base .pushZero = base + 224 := rfl
@[simp] theorem optTargetPC_dblAdd0 (base : ℕ) : optTargetPC base .dblAdd0 = base + 267 := rfl
@[simp] theorem optTargetPC_dblAdd1 (base : ℕ) : optTargetPC base .dblAdd1 = base + 354 := rfl
@[simp] theorem optTargetPC_neg (base : ℕ) : optTargetPC base .neg = base + 442 := rfl
@[simp] theorem optTargetPC_optAdd (base : ℕ) : optTargetPC base .optAdd = base + 529 := rfl
@[simp] theorem optTargetPC_optMul (base : ℕ) : optTargetPC base .optMul = base + 661 := rfl
@[simp] theorem optTargetPC_optDiv (base : ℕ) : optTargetPC base .optDiv = base + 813 := rfl
@[simp] theorem optTargetPC_optSg (base : ℕ) : optTargetPC base .optSg = base + 971 := rfl
@[simp] theorem optTargetPC_optMax (base : ℕ) : optTargetPC base .optMax = base + 1061 := rfl
@[simp] theorem optTargetPC_optCoalesce (base : ℕ) :
    optTargetPC base .optCoalesce = base + 1196 := rfl
@[simp] theorem optTargetPC_addrZero (base : ℕ) : optTargetPC base .addrZero = base + 1331 := rfl
@[simp] theorem optTargetPC_addrDbl0 (base : ℕ) : optTargetPC base .addrDbl0 = base + 1332 := rfl
@[simp] theorem optTargetPC_addrDbl1 (base : ℕ) : optTargetPC base .addrDbl1 = base + 1333 := rfl
@[simp] theorem optTargetPC_loadSlot (base : ℕ) : optTargetPC base .loadSlot = base + 1335 := rfl
@[simp] theorem optTargetPC_storeSlot (base : ℕ) : optTargetPC base .storeSlot = base + 1420 := rfl

/-- Fetch block at `base + 3` (length 84, exits to `base + 87` or rejects at `base + 167`). -/
@[expose] def emitOptFetchBlock (base k : ℕ) : List (BSSInstr ℚ) :=
  let fetchPC := base + 3
  let dispPC := base + 87
  let rejPC := base + 167
  [ .const simRTmp 4 (fetchPC + 1),
    .add simRTmp (bcRIdx k) simRTmp (fetchPC + 2),
    .sub simRTmp simROutLen simRTmp (fetchPC + 3),
    .branchGe simRTmp (fetchPC + 4) rejPC ] ++
  emitReadOutBit (fetchPC + 4) k 0 ++
  [ .copy (bcROp k) simRTmp2 (fetchPC + 22) ] ++
  emitReadOutBit (fetchPC + 22) k 1 ++
  [ .const simRTmp 2 (fetchPC + 40),
    .mul simRTmp2 simRTmp simRTmp2 (fetchPC + 41),
    .add (bcROp k) (bcROp k) simRTmp2 (fetchPC + 42) ] ++
  emitReadOutBit (fetchPC + 42) k 2 ++
  [ .const simRTmp 4 (fetchPC + 60),
    .mul simRTmp2 simRTmp simRTmp2 (fetchPC + 61),
    .add (bcROp k) (bcROp k) simRTmp2 (fetchPC + 62) ] ++
  emitReadOutBit (fetchPC + 62) k 3 ++
  [ .const simRTmp 8 (fetchPC + 80),
    .mul simRTmp2 simRTmp simRTmp2 (fetchPC + 81),
    .add (bcROp k) (bcROp k) simRTmp2 (fetchPC + 82),
    .const simRTmp 4 (fetchPC + 83),
    .add (bcRIdx k) (bcRIdx k) simRTmp dispPC ]

@[simp] theorem emitOptFetchBlock_length (base k : ℕ) : (emitOptFetchBlock base k).length = 84 := by
  simp [emitOptFetchBlock]

theorem emitOptFetchBlock_oracleFree (base k : ℕ) :
    BlockOracleFree (emitOptFetchBlock base k) := by
  unfold emitOptFetchBlock
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
      (blockOracleFree_append (blockOracleFree_append ?_ (emitReadOutBit_oracleFree _ _ _)) ?_)
      (emitReadOutBit_oracleFree _ _ _)) ?_) (emitReadOutBit_oracleFree _ _ _)) ?_)
    (emitReadOutBit_oracleFree _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial

/-- Dispatch block at `base + 87` (length 80 = 16 * 5). -/
@[expose] def emitOptDispBlock (base k : ℕ) : List (BSSInstr ℚ) :=
  let dispPC := base + 87
  let rejPC := base + 167
  emitEqTest (dispPC + 0) (bcROp k) simRZero simRTmp 0 (base + 168) (dispPC + 5) ++
  emitEqTest (dispPC + 5) (bcROp k) simRZero simRTmp 1 (base + 224) (dispPC + 10) ++
  emitEqTest (dispPC + 10) (bcROp k) simRZero simRTmp 2 (base + 267) (dispPC + 15) ++
  emitEqTest (dispPC + 15) (bcROp k) simRZero simRTmp 3 (base + 354) (dispPC + 20) ++
  emitEqTest (dispPC + 20) (bcROp k) simRZero simRTmp 4 (base + 442) (dispPC + 25) ++
  emitEqTest (dispPC + 25) (bcROp k) simRZero simRTmp 5 (base + 529) (dispPC + 30) ++
  emitEqTest (dispPC + 30) (bcROp k) simRZero simRTmp 6 (base + 661) (dispPC + 35) ++
  emitEqTest (dispPC + 35) (bcROp k) simRZero simRTmp 7 (base + 813) (dispPC + 40) ++
  emitEqTest (dispPC + 40) (bcROp k) simRZero simRTmp 8 (base + 971) (dispPC + 45) ++
  emitEqTest (dispPC + 45) (bcROp k) simRZero simRTmp 9 (base + 1061) (dispPC + 50) ++
  emitEqTest (dispPC + 50) (bcROp k) simRZero simRTmp 10 (base + 1196) (dispPC + 55) ++
  emitEqTest (dispPC + 55) (bcROp k) simRZero simRTmp 11 (base + 1331) (dispPC + 60) ++
  emitEqTest (dispPC + 60) (bcROp k) simRZero simRTmp 12 (base + 1332) (dispPC + 65) ++
  emitEqTest (dispPC + 65) (bcROp k) simRZero simRTmp 13 (base + 1333) (dispPC + 70) ++
  emitEqTest (dispPC + 70) (bcROp k) simRZero simRTmp 14 (base + 1335) (dispPC + 75) ++
  emitEqTest (dispPC + 75) (bcROp k) simRZero simRTmp 15 (base + 1420) rejPC

@[simp] theorem emitOptDispBlock_length (base k : ℕ) : (emitOptDispBlock base k).length = 80 := by
  simp [emitOptDispBlock]

theorem CodeBlockAt.emitOptDispBlock_parts {M : RationalBSSMachine} {base k : ℕ}
    (hB : CodeBlockAt M (base + 87) (emitOptDispBlock base k)) :
    let d := base + 87
    let op := bcROp k
    CodeBlockAt M (d + 0) (emitEqTest (d + 0) op simRZero simRTmp 0 (base + 168) (d + 5)) ∧
    CodeBlockAt M (d + 5) (emitEqTest (d + 5) op simRZero simRTmp 1 (base + 224) (d + 10)) ∧
    CodeBlockAt M (d + 10) (emitEqTest (d + 10) op simRZero simRTmp 2 (base + 267) (d + 15)) ∧
    CodeBlockAt M (d + 15) (emitEqTest (d + 15) op simRZero simRTmp 3 (base + 354) (d + 20)) ∧
    CodeBlockAt M (d + 20) (emitEqTest (d + 20) op simRZero simRTmp 4 (base + 442) (d + 25)) ∧
    CodeBlockAt M (d + 25) (emitEqTest (d + 25) op simRZero simRTmp 5 (base + 529) (d + 30)) ∧
    CodeBlockAt M (d + 30) (emitEqTest (d + 30) op simRZero simRTmp 6 (base + 661) (d + 35)) ∧
    CodeBlockAt M (d + 35) (emitEqTest (d + 35) op simRZero simRTmp 7 (base + 813) (d + 40)) ∧
    CodeBlockAt M (d + 40) (emitEqTest (d + 40) op simRZero simRTmp 8 (base + 971) (d + 45)) ∧
    CodeBlockAt M (d + 45) (emitEqTest (d + 45) op simRZero simRTmp 9 (base + 1061) (d + 50)) ∧
    CodeBlockAt M (d + 50) (emitEqTest (d + 50) op simRZero simRTmp 10 (base + 1196) (d + 55)) ∧
    CodeBlockAt M (d + 55) (emitEqTest (d + 55) op simRZero simRTmp 11 (base + 1331) (d + 60)) ∧
    CodeBlockAt M (d + 60) (emitEqTest (d + 60) op simRZero simRTmp 12 (base + 1332) (d + 65)) ∧
    CodeBlockAt M (d + 65) (emitEqTest (d + 65) op simRZero simRTmp 13 (base + 1333) (d + 70)) ∧
    CodeBlockAt M (d + 70) (emitEqTest (d + 70) op simRZero simRTmp 14 (base + 1335) (d + 75)) ∧
    CodeBlockAt M (d + 75) (emitEqTest (d + 75) op simRZero simRTmp 15 (base + 1420)
      (base + 167)) := by
  unfold emitOptDispBlock at hB
  let h14 := hB.append_left; let h13 := h14.append_left; let h12 := h13.append_left
  let h11 := h12.append_left; let h10 := h11.append_left; let h9 := h10.append_left
  let h8 := h9.append_left; let h7 := h8.append_left; let h6 := h7.append_left
  let h5 := h6.append_left; let h4 := h5.append_left; let h3 := h4.append_left
  let h2 := h3.append_left; let h1 := h2.append_left
  refine ⟨h1.append_left,
    by simpa [Nat.add_assoc] using h1.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h2.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h3.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h4.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h5.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h6.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h7.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h8.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h9.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h10.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h11.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h12.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h13.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h14.append_right,
    by simpa [List.length_append, Nat.add_assoc] using hB.append_right⟩

theorem emitOptDispBlock_oracleFree (base k : ℕ) :
    BlockOracleFree (emitOptDispBlock base k) := by
  unfold emitOptDispBlock
  repeat' apply blockOracleFree_append
  all_goals exact emitEqTest_oracleFree _ _ _ _ _ _ _

/-- Halt handler at `base + 168` (length 56). -/
@[expose] def emitOptHaltBlock (base k : ℕ) (boolMode : Bool) : List (BSSInstr ℚ) :=
  let p0 := base + 168
  let rejPC := base + 167
  let b0Tail : List (BSSInstr ℚ) :=
    if boolMode then
      [ .sub simRTmp (optRFA k) simROne (p0 + 45),
        .branchGe simRTmp (p0 + 46) rejPC ] ++
      emitEqTest (p0 + 46) (bcRA k) simRZero simRTmp 1 (p0 + 51) rejPC ++
      [ .accept, .reject, .reject, .reject, .reject ]
    else
      [ .sub simRTmp (optRFA k) simROne (p0 + 45),
        .branchGe simRTmp (p0 + 46) rejPC,
        .copy 0 (bcRA k) (p0 + 47),
        .accept, .reject, .reject, .reject, .reject, .reject, .reject, .reject, .reject ]
  [ .sub simRTmp (bcRSp k) simROne (p0 + 1),
    .branchGe simRTmp (p0 + 2) rejPC ] ++
  emitSeekQuad (p0 + 2) k (bcRSp k) 1 0 ++
  [ .load (optRFA k) (p0 + 23) ] ++
  emitSeekQuad (p0 + 23) k (bcRSp k) 1 1 ++
  [ .load (bcRA k) (p0 + 44) ] ++
  b0Tail

@[simp] theorem emitOptHaltBlock_length (base k : ℕ) (boolMode : Bool) :
    (emitOptHaltBlock base k boolMode).length = 56 := by
  cases boolMode <;> simp [emitOptHaltBlock]

theorem emitOptHaltBlock_oracleFree (base k : ℕ) (boolMode : Bool) :
    BlockOracleFree (emitOptHaltBlock base k boolMode) := by
  unfold emitOptHaltBlock
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append ?_ (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
    (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · cases boolMode
    · intro i hi; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        trivial
    · refine blockOracleFree_append (blockOracleFree_append ?_
        (emitEqTest_oracleFree _ _ _ _ _ _ _)) ?_
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> trivial
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial

/-- `loadSlot` handler at `base + 1335` (length 85). -/
@[expose] def emitOptLoadSlot (base k : ℕ) : List (BSSInstr ℚ) :=
  let fetchPC := base + 3
  let p14 := base + 1335
  emitSeekQuad p14 k (optRAddr k) 0 2 ++
  [ .load (optRFA k) (p14 + 21) ] ++
  emitSeekQuad (p14 + 21) k (optRAddr k) 0 3 ++
  [ .load (bcRA k) (p14 + 42) ] ++
  emitOptPush (p14 + 42) k (optRFA k) (bcRA k) fetchPC

@[simp] theorem emitOptLoadSlot_length (base k : ℕ) : (emitOptLoadSlot base k).length = 85 := by
  simp [emitOptLoadSlot]

theorem emitOptLoadSlot_oracleFree (base k : ℕ) : BlockOracleFree (emitOptLoadSlot base k) := by
  unfold emitOptLoadSlot
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (emitSeekQuad_oracleFree _ _ _ _ _) ?_)
    (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitOptPush_oracleFree _ _ _ _ _)
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial

/-- `storeSlot` handler at `base + 1420` (length 87). -/
@[expose] def emitOptStoreSlot (base k : ℕ) : List (BSSInstr ℚ) :=
  let fetchPC := base + 3
  let rejPC := base + 167
  let p15 := base + 1420
  [ .sub simRTmp (bcRSp k) simROne (p15 + 1),
    .branchGe simRTmp (p15 + 2) rejPC ] ++
  emitSeekQuad (p15 + 2) k (bcRSp k) 1 0 ++
  [ .load (optRFA k) (p15 + 23) ] ++
  emitSeekQuad (p15 + 23) k (bcRSp k) 1 1 ++
  [ .load (bcRA k) (p15 + 44) ] ++
  emitSeekQuad (p15 + 44) k (optRAddr k) 0 2 ++
  [ .store (optRFA k) (p15 + 65) ] ++
  emitSeekQuad (p15 + 65) k (optRAddr k) 0 3 ++
  [ .store (bcRA k) (p15 + 86),
    .sub (bcRSp k) (bcRSp k) simROne fetchPC ]

@[simp] theorem emitOptStoreSlot_length (base k : ℕ) : (emitOptStoreSlot base k).length = 87 := by
  simp [emitOptStoreSlot]

theorem emitOptStoreSlot_oracleFree (base k : ℕ) : BlockOracleFree (emitOptStoreSlot base k) := by
  unfold emitOptStoreSlot
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
      (blockOracleFree_append (blockOracleFree_append ?_ (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
      (emitSeekQuad_oracleFree _ _ _ _ _)) ?_) (emitSeekQuad_oracleFree _ _ _ _ _)) ?_)
    (emitSeekQuad_oracleFree _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial

/-- Complete oracle-free deterministic BSS continuation for `OptOp` bytecode.
When `boolMode = false`, halting on `some v` sets `regs 0 := v` and accepts (`none` rejects);
when `boolMode = true`, halting accepts iff the top value is `some 1` and rejects otherwise. -/
@[expose] def emitOptEvalCont (base k : ℕ) (boolMode : Bool) : List (BSSInstr ℚ) :=
  let fetchPC := base + 3
  let rejPC := base + 167
  [ .const (bcRIdx k) 0 (base + 1),
    .const (bcRSp k) 0 (base + 2),
    .const (optRAddr k) 0 fetchPC ] ++
  emitOptFetchBlock base k ++
  emitOptDispBlock base k ++
  [ .reject ] ++
  emitOptHaltBlock base k boolMode ++
  emitOptPush (base + 224) k simROne simRZero fetchPC ++
  emitOptUnary (base + 267) k fetchPC rejPC
    [ .add (bcRA k) (bcRA k) (bcRA k) (base + 267 + 45) ] ++
  emitOptUnary (base + 354) k fetchPC rejPC
    [ .add (bcRA k) (bcRA k) (bcRA k) (base + 354 + 45),
      .add (bcRA k) (bcRA k) simROne (base + 354 + 46) ] ++
  emitOptUnary (base + 442) k fetchPC rejPC
    [ .sub (bcRA k) simRZero (bcRA k) (base + 442 + 45) ] ++
  emitOptBinary (base + 529) k fetchPC rejPC
    [ .mul (optRFA k) (optRFA k) (optRFB k) (base + 529 + 88),
      .add (bcRA k) (bcRA k) (bcRB k) (base + 529 + 89) ] ++
  emitOptBinary (base + 661) k fetchPC rejPC (bodyOptMul (base + 661 + 87) k) ++
  emitOptBinary (base + 813) k fetchPC rejPC (bodyOptDiv (base + 813 + 87) k) ++
  emitOptUnary (base + 971) k fetchPC rejPC (bodyOptSg (base + 971 + 44) k) ++
  emitOptBinary (base + 1061) k fetchPC rejPC (bodyOptMax (base + 1061 + 87) k) ++
  emitOptBinary (base + 1196) k fetchPC rejPC (bodyOptCoalesce (base + 1196 + 87) k) ++
  [ .const (optRAddr k) 0 fetchPC ] ++
  [ .add (optRAddr k) (optRAddr k) (optRAddr k) fetchPC ] ++
  [ .add (optRAddr k) (optRAddr k) (optRAddr k) (base + 1334),
    .add (optRAddr k) (optRAddr k) simROne fetchPC ] ++
  emitOptLoadSlot base k ++
  emitOptStoreSlot base k

/-- `emitOptEvalCont` contains zero oracle instructions. -/
theorem emitOptEvalCont_oracleFree (base k : ℕ) (boolMode : Bool) :
    BlockOracleFree (emitOptEvalCont base k boolMode) := by
  unfold emitOptEvalCont
  refine blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
      (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
        (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
          (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
            (blockOracleFree_append (blockOracleFree_append (blockOracleFree_append
              (blockOracleFree_append ?_ (emitOptFetchBlock_oracleFree base k))
              (emitOptDispBlock_oracleFree base k)) ?_)
            (emitOptHaltBlock_oracleFree base k boolMode))
            (emitOptPush_oracleFree _ _ _ _ _)) ?_) ?_) ?_) ?_)
        (emitOptBinary_oracleFree _ _ _ _ _ (bodyOptMul_oracleFree _ _)))
        (emitOptBinary_oracleFree _ _ _ _ _ (bodyOptDiv_oracleFree _ _))) ?_) ?_) ?_)
      ?_) ?_) ?_) (emitOptLoadSlot_oracleFree base k)) (emitOptStoreSlot_oracleFree base k)
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · refine emitOptUnary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · refine emitOptUnary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · refine emitOptUnary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · refine emitOptBinary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · refine emitOptUnary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [bodyOptSg, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> trivial
  · refine emitOptBinary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [bodyOptMax, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial
  · refine emitOptBinary_oracleFree _ _ _ _ _ fun i hi => ?_
    simp only [bodyOptCoalesce, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial

/-- Decompose `CodeBlockAt M base (emitOptEvalCont base k boolMode)` into all 20 sub-blocks. -/
theorem CodeBlockAt.emitOptEvalCont_parts {M : RationalBSSMachine} {base k : ℕ} {boolMode : Bool}
    (hBlk : CodeBlockAt M base (emitOptEvalCont base k boolMode)) :
    CodeBlockAt M base
      [ .const (bcRIdx k) 0 (base + 1), .const (bcRSp k) 0 (base + 2),
        .const (optRAddr k) 0 (base + 3) ] ∧
    CodeBlockAt M (base + 3) (emitOptFetchBlock base k) ∧
    CodeBlockAt M (base + 87) (emitOptDispBlock base k) ∧
    M.toReal.code[base + 167]? = some .reject ∧
    CodeBlockAt M (base + 168) (emitOptHaltBlock base k boolMode) ∧
    CodeBlockAt M (base + 224) (emitOptPush (base + 224) k simROne simRZero (base + 3)) ∧
    CodeBlockAt M (base + 267)
      (emitOptUnary (base + 267) k (base + 3) (base + 167)
        [ .add (bcRA k) (bcRA k) (bcRA k) (base + 267 + 45) ]) ∧
    CodeBlockAt M (base + 354)
      (emitOptUnary (base + 354) k (base + 3) (base + 167)
        [ .add (bcRA k) (bcRA k) (bcRA k) (base + 354 + 45),
          .add (bcRA k) (bcRA k) simROne (base + 354 + 46) ]) ∧
    CodeBlockAt M (base + 442)
      (emitOptUnary (base + 442) k (base + 3) (base + 167)
        [ .sub (bcRA k) simRZero (bcRA k) (base + 442 + 45) ]) ∧
    CodeBlockAt M (base + 529)
      (emitOptBinary (base + 529) k (base + 3) (base + 167)
        [ .mul (optRFA k) (optRFA k) (optRFB k) (base + 529 + 88),
          .add (bcRA k) (bcRA k) (bcRB k) (base + 529 + 89) ]) ∧
    CodeBlockAt M (base + 661)
      (emitOptBinary (base + 661) k (base + 3) (base + 167) (bodyOptMul (base + 661 + 87) k)) ∧
    CodeBlockAt M (base + 813)
      (emitOptBinary (base + 813) k (base + 3) (base + 167) (bodyOptDiv (base + 813 + 87) k)) ∧
    CodeBlockAt M (base + 971)
      (emitOptUnary (base + 971) k (base + 3) (base + 167) (bodyOptSg (base + 971 + 44) k)) ∧
    CodeBlockAt M (base + 1061)
      (emitOptBinary (base + 1061) k (base + 3) (base + 167)
        (bodyOptMax (base + 1061 + 87) k)) ∧
    CodeBlockAt M (base + 1196)
      (emitOptBinary (base + 1196) k (base + 3) (base + 167)
        (bodyOptCoalesce (base + 1196 + 87) k)) ∧
    M.toReal.code[base + 1331]? = some (.const (optRAddr k) 0 (base + 3)) ∧
    M.toReal.code[base + 1332]? = some (.add (optRAddr k) (optRAddr k) (optRAddr k) (base + 3)) ∧
    M.toReal.code[base + 1333]? = some (.add (optRAddr k) (optRAddr k) (optRAddr k) (base + 1334)) ∧
    M.toReal.code[base + 1334]? = some (.add (optRAddr k) (optRAddr k) simROne (base + 3)) ∧
    CodeBlockAt M (base + 1335) (emitOptLoadSlot base k) ∧
    CodeBlockAt M (base + 1420) (emitOptStoreSlot base k) := by
  unfold emitOptEvalCont at hBlk
  let h19 := hBlk.append_left; let h18 := h19.append_left; let h17 := h18.append_left
  let h16 := h17.append_left; let h15 := h16.append_left; let h14 := h15.append_left
  let h13 := h14.append_left; let h12 := h13.append_left; let h11 := h12.append_left
  let h10 := h11.append_left; let h9 := h10.append_left; let h8 := h9.append_left
  let h7 := h8.append_left; let h6 := h7.append_left; let h5 := h6.append_left
  let h4 := h5.append_left; let h3 := h4.append_left; let h2 := h3.append_left
  refine ⟨h2.append_left,
    by simpa [Nat.add_assoc] using h2.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h3.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h4.append_right.at_offset (j := 0) (by simp),
    by simpa [List.length_append, Nat.add_assoc] using h5.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h6.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h7.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h8.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h9.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h10.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h11.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h12.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h13.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h14.append_right,
    by simpa [List.length_append, Nat.add_assoc] using h15.append_right,
    by simpa [List.length_append, Nat.add_assoc] using
      h16.append_right.at_offset (j := 0) (by simp),
    by simpa [List.length_append, Nat.add_assoc] using
      h17.append_right.at_offset (j := 0) (by simp),
    by simpa [List.length_append, Nat.add_assoc] using
      h18.append_right.at_offset (j := 0) (by simp),
    by simpa [List.length_append, Nat.add_assoc] using
      h18.append_right.at_offset (j := 1) (by simp),
    by simpa [List.length_append, Nat.add_assoc] using h19.append_right,
    by simpa [List.length_append, Nat.add_assoc] using hBlk.append_right⟩

end Papers.arxiv_2502_00680
