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

public import Papers.arxiv_2502_00680.BSSTMSim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RPN Bytecode Definitions and Primitives for Rational BSS Machines

This module defines the 14-opcode stack-based reverse-Polish bytecode language (`BytecodeOp`) over
real numbers with witness-tape indexing and optional oracle queries (`checkIntWit`), its pure
semantics (`evalBytecodeOps`), the rational BSS continuation `emitBytecodeEvalCont`, oracle-freeness
when `allowOracle = false`, and the primitive tape-access simulation lemmas (`emitReadOutBit_sim`,
`emitSeekStack_sim`).

## Main definitions

* `Papers.arxiv_2502_00680.BytecodeOp`, `Papers.arxiv_2502_00680.encodeBytecode`
* `Papers.arxiv_2502_00680.evalBytecodeOps`
* `Papers.arxiv_2502_00680.emitBytecodeEvalCont`
* `Papers.arxiv_2502_00680.BCInv`

## Main results

* `Papers.arxiv_2502_00680.emitBytecodeEvalCont_oracleFree`
* `Papers.arxiv_2502_00680.emitReadOutBit_sim`
* `Papers.arxiv_2502_00680.emitSeekStack_sim`
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM

/-! ### 14-opcode real RPN bytecode and pure semantics -/

/-- Stack-based real RPN bytecode operations (4-bit encoded, `0 .. 13`). -/
inductive BytecodeOp where
  /-- Halt and accept. -/
  | accept
  /-- Halt and reject. -/
  | reject
  /-- Push `0` onto the real value stack. -/
  | pushZero
  /-- Replace top of stack `v` with `2 * v`. -/
  | dblAdd0
  /-- Replace top of stack `v` with `2 * v + 1`. -/
  | dblAdd1
  /-- Replace top of stack `v` with `-v`. -/
  | neg
  /-- Pop `b`, pop `a`, push `a + b`. -/
  | add
  /-- Pop `b`, pop `a`, push `a * b`. -/
  | mul
  /-- Pop `b`, pop `a`, push `a / b` (reject if `b = 0`). -/
  | div
  /-- Reset witness variable index `vIdx := 0`. -/
  | varReset
  /-- Increment witness variable index `vIdx := vIdx + 1`. -/
  | varInc
  /-- Push `wit vIdx` onto the real value stack. -/
  | pushWit
  /-- Pop `v`, reject if `v ≠ 0`. -/
  | checkZero
  /-- When `allowOracle = true`, query `[wit vIdx] ∈ A` and reject if false; else reject. -/
  | checkIntWit
  deriving DecidableEq, Repr

/-- Numeric opcode (`0 .. 13`) of a `BytecodeOp`. -/
@[expose] def BytecodeOp.code : BytecodeOp → ℕ
  | .accept => 0
  | .reject => 1
  | .pushZero => 2
  | .dblAdd0 => 3
  | .dblAdd1 => 4
  | .neg => 5
  | .add => 6
  | .mul => 7
  | .div => 8
  | .varReset => 9
  | .varInc => 10
  | .pushWit => 11
  | .checkZero => 12
  | .checkIntWit => 13

/-- Fixed 4-bit LSB-first encoding of a `BytecodeOp`. -/
@[expose] def encodeBytecodeOp (op : BytecodeOp) : List Bool :=
  let c := op.code
  [c % 2 == 1, (c / 2) % 2 == 1, (c / 4) % 2 == 1, (c / 8) % 2 == 1]

/-- Encode a bytecode program as a flat bitstring of length `4 * ops.length`. -/
@[expose] def encodeBytecode (ops : List BytecodeOp) : List Bool :=
  ops.flatMap encodeBytecodeOp

@[simp] theorem encodeBytecode_nil : encodeBytecode [] = [] := rfl
@[simp] theorem encodeBytecode_cons (op : BytecodeOp) (ops : List BytecodeOp) :
    encodeBytecode (op :: ops) = encodeBytecodeOp op ++ encodeBytecode ops := rfl
@[simp] theorem encodeBytecode_append (a b : List BytecodeOp) :
    encodeBytecode (a ++ b) = encodeBytecode a ++ encodeBytecode b := List.flatMap_append

@[simp] theorem encodeBytecodeOp_length (op : BytecodeOp) : (encodeBytecodeOp op).length = 4 := rfl

theorem encodeBytecode_length (ops : List BytecodeOp) :
    (encodeBytecode ops).length = 4 * ops.length := by
  induction ops with
  | nil => simp
  | cons op rest ih =>
    simp only [encodeBytecode_cons, List.length_append, encodeBytecodeOp_length,
      List.length_cons] at ih ⊢
    omega

theorem encodeBytecodeOp_val (op : BytecodeOp) :
    (if (encodeBytecodeOp op)[0] then (1 : ℝ) else 0) +
    2 * (if (encodeBytecodeOp op)[1] then (1 : ℝ) else 0) +
    4 * (if (encodeBytecodeOp op)[2] then (1 : ℝ) else 0) +
    8 * (if (encodeBytecodeOp op)[3] then (1 : ℝ) else 0) = (op.code : ℝ) := by
  cases op <;> norm_num [encodeBytecodeOp, BytecodeOp.code]

/-- Pure reference semantics of `BytecodeOp` programs on witness tape `wit : ℕ → ℝ` and oracle
`A : Set (List ℝ)`. -/
@[expose] noncomputable def evalBytecodeOps (allowOracle : Bool) (A : Set (List ℝ))
    (wit : ℕ → ℝ) : ℕ → List ℝ → List BytecodeOp → Bool
  | _, _, [] => false
  | vIdx, stk, op :: rest =>
    match op with
    | .accept => true
    | .reject => false
    | .pushZero => evalBytecodeOps allowOracle A wit vIdx (0 :: stk) rest
    | .dblAdd0 => match stk with
      | v :: s => evalBytecodeOps allowOracle A wit vIdx ((v + v) :: s) rest
      | [] => false
    | .dblAdd1 => match stk with
      | v :: s => evalBytecodeOps allowOracle A wit vIdx ((v + v + 1) :: s) rest
      | [] => false
    | .neg => match stk with
      | v :: s => evalBytecodeOps allowOracle A wit vIdx ((-v) :: s) rest
      | [] => false
    | .add => match stk with
      | b :: a :: s => evalBytecodeOps allowOracle A wit vIdx ((a + b) :: s) rest
      | _ => false
    | .mul => match stk with
      | b :: a :: s => evalBytecodeOps allowOracle A wit vIdx ((a * b) :: s) rest
      | _ => false
    | .div => match stk with
      | b :: a :: s =>
        if b = 0 then false else evalBytecodeOps allowOracle A wit vIdx ((a / b) :: s) rest
      | _ => false
    | .varReset => evalBytecodeOps allowOracle A wit 0 stk rest
    | .varInc => evalBytecodeOps allowOracle A wit (vIdx + 1) stk rest
    | .pushWit => evalBytecodeOps allowOracle A wit vIdx (wit vIdx :: stk) rest
    | .checkZero => match stk with
      | v :: s => if v = 0 then evalBytecodeOps allowOracle A wit vIdx s rest else false
      | [] => false
    | .checkIntWit =>
      if allowOracle then
        @ite Bool ([wit vIdx] ∈ A) (Classical.propDecidable _)
          (evalBytecodeOps allowOracle A wit vIdx stk rest) false
      else false

@[simp] theorem evalBytecodeOps_nil (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) : evalBytecodeOps ao A wit vIdx stk [] = false := rfl
@[simp] theorem evalBytecodeOps_accept (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.accept :: rest) = true := rfl
@[simp] theorem evalBytecodeOps_reject (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.reject :: rest) = false := rfl
@[simp] theorem evalBytecodeOps_pushZero (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.pushZero :: rest) =
      evalBytecodeOps ao A wit vIdx (0 :: stk) rest := rfl
@[simp] theorem evalBytecodeOps_dblAdd0_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (v : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (v :: s) (.dblAdd0 :: rest) =
      evalBytecodeOps ao A wit vIdx ((v + v) :: s) rest := rfl
@[simp] theorem evalBytecodeOps_dblAdd0_nil (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx [] (.dblAdd0 :: rest) = false := rfl
@[simp] theorem evalBytecodeOps_dblAdd1_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (v : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (v :: s) (.dblAdd1 :: rest) =
      evalBytecodeOps ao A wit vIdx ((v + v + 1) :: s) rest := rfl
@[simp] theorem evalBytecodeOps_dblAdd1_nil (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx [] (.dblAdd1 :: rest) = false := rfl
@[simp] theorem evalBytecodeOps_neg_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (v : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (v :: s) (.neg :: rest) =
      evalBytecodeOps ao A wit vIdx ((-v) :: s) rest := rfl
@[simp] theorem evalBytecodeOps_neg_nil (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx [] (.neg :: rest) = false := rfl
@[simp] theorem evalBytecodeOps_add_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (b a : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (b :: a :: s) (.add :: rest) =
      evalBytecodeOps ao A wit vIdx ((a + b) :: s) rest := rfl
@[simp] theorem evalBytecodeOps_mul_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (b a : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (b :: a :: s) (.mul :: rest) =
      evalBytecodeOps ao A wit vIdx ((a * b) :: s) rest := rfl
@[simp] theorem evalBytecodeOps_div_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (b a : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (b :: a :: s) (.div :: rest) =
      (if b = 0 then false else evalBytecodeOps ao A wit vIdx ((a / b) :: s) rest) := rfl
@[simp] theorem evalBytecodeOps_varReset (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.varReset :: rest) =
      evalBytecodeOps ao A wit 0 stk rest := rfl
@[simp] theorem evalBytecodeOps_varInc (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.varInc :: rest) =
      evalBytecodeOps ao A wit (vIdx + 1) stk rest := rfl
@[simp] theorem evalBytecodeOps_pushWit (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.pushWit :: rest) =
      evalBytecodeOps ao A wit vIdx (wit vIdx :: stk) rest := rfl
@[simp] theorem evalBytecodeOps_checkZero_cons (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (v : ℝ) (s : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx (v :: s) (.checkZero :: rest) =
      (if v = 0 then evalBytecodeOps ao A wit vIdx s rest else false) := rfl
@[simp] theorem evalBytecodeOps_checkZero_nil (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx [] (.checkZero :: rest) = false := rfl
@[simp] theorem evalBytecodeOps_checkIntWit (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) (stk : List ℝ) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.checkIntWit :: rest) =
      (if ao then
        @ite Bool ([wit vIdx] ∈ A) (Classical.propDecidable _)
          (evalBytecodeOps ao A wit vIdx stk rest) false
      else false) := rfl
@[simp] theorem evalBytecodeOps_add_lt2 (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) {stk : List ℝ} (h : stk.length < 2) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.add :: rest) = false := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalBytecodeOps_mul_lt2 (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) {stk : List ℝ} (h : stk.length < 2) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.mul :: rest) = false := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h
@[simp] theorem evalBytecodeOps_div_lt2 (ao : Bool) (A : Set (List ℝ)) (wit : ℕ → ℝ)
    (vIdx : ℕ) {stk : List ℝ} (h : stk.length < 2) (rest : List BytecodeOp) :
    evalBytecodeOps ao A wit vIdx stk (.div :: rest) = false := by
  rcases stk with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · rfl
  · simp at h

/-! ### BSS continuation registers and modular blocks -/

/-- Bytecode evaluator register holding the current instruction index. -/
abbrev bcRIdx (k : ℕ) : ℕ := 11 + 2 * k
/-- Bytecode evaluator register holding the operand stack pointer. -/
abbrev bcRSp (k : ℕ) : ℕ := 12 + 2 * k
/-- Bytecode evaluator register holding the current witness-variable index. -/
abbrev bcRVar (k : ℕ) : ℕ := 13 + 2 * k
/-- Bytecode evaluator register holding the decoded opcode value. -/
abbrev bcROp (k : ℕ) : ℕ := 14 + 2 * k
/-- Bytecode evaluator register holding the first popped operand. -/
abbrev bcRA (k : ℕ) : ℕ := 15 + 2 * k
/-- Bytecode evaluator register holding the second popped operand. -/
abbrev bcRB (k : ℕ) : ℕ := 16 + 2 * k
/-- Bytecode evaluator register holding a temporary tape index. -/
abbrev bcRTmpIdx (k : ℕ) : ℕ := 17 + 2 * k

/-- Tape cell for stack slot `j` (bottom `j = 0`, top `j = sp - 1`): strictly disjoint from
`outCell n k 0 .. outCell n k (outLen - 1)`. -/
@[expose] def stackCell (n k outLen j : ℕ) : ℕ :=
  outCell n k (outLen + j)

theorem stackCell_le_outCell {n k outLen j m : ℕ} (h : outLen + j ≤ m) :
    stackCell n k outLen j ≤ outCell n k m :=
  outCell_mono h

theorem stackCell_ne_outCell {n k outLen j i : ℕ} (hi : i < outLen) :
    stackCell n k outLen j ≠ outCell n k i := by
  intro h
  have := outCell_injective n k h
  omega

theorem stackCell_injective (n k outLen : ℕ) : Function.Injective (stackCell n k outLen) := by
  intro j₁ j₂ h
  have := outCell_injective n k h
  omega

/-- Read `out[bcRIdx + off]` into `simRTmp2` (17 instructions, ends at `base + 17`). -/
@[expose] def emitReadOutBit (base k : ℕ) (off : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp (off : ℚ) (base + 1),
    .add (bcRTmpIdx k) (bcRIdx k) simRTmp (base + 2) ] ++
  emitOutAddr (base + 2) k (bcRTmpIdx k) (base + 7) ++
  emitSeek (base + 7) simRHead simRTgt simROne simRTmp (base + 15) ++
  [ .load simRTmp2 (base + 16),
    .copy simRTmp simRZero (base + 17) ]

@[simp] theorem emitReadOutBit_length (base k off : ℕ) :
    (emitReadOutBit base k off).length = 17 := by
  simp [emitReadOutBit]

theorem emitReadOutBit_oracleFree (base k off : ℕ) :
    BlockOracleFree (emitReadOutBit base k off) := by
  refine blockOracleFree_append (blockOracleFree_append
    (blockOracleFree_append ?_ (emitOutAddr_oracleFree _ _ _ _))
    (emitSeek_oracleFree _ _ _ _ _ _)) ?_
  · intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl <;> trivial

/-- Seek head to `stackCell n k outLen (bcRSp - subOff)` (16 instructions, ends at `base + 16`). -/
@[expose] def emitSeekStack (base k subOff : ℕ) : List (BSSInstr ℚ) :=
  [ .const simRTmp (subOff : ℚ) (base + 1),
    .sub (bcRTmpIdx k) (bcRSp k) simRTmp (base + 2),
    .add (bcRTmpIdx k) simROutLen (bcRTmpIdx k) (base + 3) ] ++
  emitOutAddr (base + 3) k (bcRTmpIdx k) (base + 8) ++
  emitSeek (base + 8) simRHead simRTgt simROne simRTmp (base + 16)

@[simp] theorem emitSeekStack_length (base k subOff : ℕ) :
    (emitSeekStack base k subOff).length = 16 := by
  simp [emitSeekStack]

theorem emitSeekStack_oracleFree (base k subOff : ℕ) :
    BlockOracleFree (emitSeekStack base k subOff) := by
  refine blockOracleFree_append
    (blockOracleFree_append ?_ (emitOutAddr_oracleFree _ _ _ _))
    (emitSeek_oracleFree _ _ _ _ _ _)
  intro i hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> trivial

/-- Emit unary stack-top update (`dblAdd0`, `dblAdd1`, or `neg`): checks `sp ≥ 1`, seeks top,
loads into `bcRA`, applies 2-instruction `body`, stores back, jumps to `fetchPC`. Length `22`. -/
@[expose] def emitUnaryOp (base k fetchPC rejectPC : ℕ)
    (body : List (BSSInstr ℚ)) : List (BSSInstr ℚ) :=
  [ .sub simRTmp (bcRSp k) simROne (base + 1),
    .branchGe simRTmp (base + 2) rejectPC ] ++
  emitSeekStack (base + 2) k 1 ++
  [ .load (bcRA k) (base + 19) ] ++
  body ++
  [ .store (bcRA k) fetchPC ]

@[simp] theorem emitUnaryOp_length (base k fetchPC rejectPC : ℕ) (body : List (BSSInstr ℚ)) :
    (emitUnaryOp base k fetchPC rejectPC body).length = 20 + body.length := by
  simp [emitUnaryOp]; omega

theorem CodeBlockAt.emitUnaryOp_parts {M : RationalBSSMachine} {base k fetchPC rejectPC : ℕ}
    {body : List (BSSInstr ℚ)}
    (hB : CodeBlockAt M base (emitUnaryOp base k fetchPC rejectPC body)) :
    M.toReal.code[base]? = some (.sub simRTmp (bcRSp k) simROne (base + 1)) ∧
    M.toReal.code[base + 1]? = some (.branchGe simRTmp (base + 2) rejectPC) ∧
    CodeBlockAt M (base + 2) (emitSeekStack (base + 2) k 1) ∧
    M.toReal.code[base + 18]? = some (.load (bcRA k) (base + 19)) ∧
    CodeBlockAt M (base + 19) body ∧
    M.toReal.code[base + 19 + body.length]? = some (.store (bcRA k) fetchPC) := by
  have h1 := hB.append_left
  have h2 := h1.append_left
  have h3 := h2.append_left
  have hPre := h3.append_left
  refine ⟨by simpa using hPre.at_offset (j := 0) (by simp),
    by simpa using hPre.at_offset (j := 1) (by simp),
    by simpa [List.length_cons, List.length_nil] using h3.append_right,
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      (h2.append_right).at_offset (j := 0) (by simp),
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      h1.append_right,
    by simpa [List.length_append, List.length_cons, List.length_nil,
        show base + (16 + (body.length + 1) + 1 + 1) = base + 19 + body.length by omega] using
      (hB.append_right).at_offset (j := 0) (by simp)⟩

/-- Emit binary stack op (`add`, `mul`, or `div`): checks `sp ≥ 2`, loads top `b` into `bcRB`,
loads second `a` into `bcRA`, executes `opInstr` (writing `bcRA`), stores `bcRA`, decrements
`bcRSp`, jumps to `fetchPC`. Fixed length `40`. -/
@[expose] def emitBinaryOp (base k fetchPC rejectPC : ℕ)
    (opInstr : BSSInstr ℚ) : List (BSSInstr ℚ) :=
  [ .const simRTmp 2 (base + 1),
    .sub simRTmp (bcRSp k) simRTmp (base + 2),
    .branchGe simRTmp (base + 3) rejectPC ] ++
  emitSeekStack (base + 3) k 1 ++
  [ .load (bcRB k) (base + 20) ] ++
  emitSeekStack (base + 20) k 2 ++
  [ .load (bcRA k) (base + 37),
    opInstr,
    .store (bcRA k) (base + 39),
    .sub (bcRSp k) (bcRSp k) simROne fetchPC ]

@[simp] theorem emitBinaryOp_length (base k fetchPC rejectPC : ℕ) (opInstr : BSSInstr ℚ) :
    (emitBinaryOp base k fetchPC rejectPC opInstr).length = 40 := by
  simp [emitBinaryOp]

theorem CodeBlockAt.emitBinaryOp_parts {M : RationalBSSMachine} {base k fetchPC rejectPC : ℕ}
    {opInstr : BSSInstr ℚ}
    (hB : CodeBlockAt M base (emitBinaryOp base k fetchPC rejectPC opInstr)) :
    M.toReal.code[base]? = some (.const simRTmp 2 (base + 1)) ∧
    M.toReal.code[base + 1]? = some (.sub simRTmp (bcRSp k) simRTmp (base + 2)) ∧
    M.toReal.code[base + 2]? = some (.branchGe simRTmp (base + 3) rejectPC) ∧
    CodeBlockAt M (base + 3) (emitSeekStack (base + 3) k 1) ∧
    M.toReal.code[base + 19]? = some (.load (bcRB k) (base + 20)) ∧
    CodeBlockAt M (base + 20) (emitSeekStack (base + 20) k 2) ∧
    M.toReal.code[base + 36]? = some (.load (bcRA k) (base + 37)) ∧
    M.toReal.code[base + 37]? = some (opInstr.map ((↑) : ℚ → ℝ)) ∧
    M.toReal.code[base + 38]? = some (.store (bcRA k) (base + 39)) ∧
    M.toReal.code[base + 39]? = some (.sub (bcRSp k) (bcRSp k) simROne fetchPC) := by
  have h1 := hB.append_left
  have h2 := h1.append_left
  have h3 := h2.append_left
  have hPre := h3.append_left
  have hTail := hB.append_right
  refine ⟨by simpa using hPre.at_offset (j := 0) (by simp),
    by simpa using hPre.at_offset (j := 1) (by simp),
    by simpa using hPre.at_offset (j := 2) (by simp),
    by simpa [List.length_cons, List.length_nil] using h3.append_right,
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      (h2.append_right).at_offset (j := 0) (by simp),
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      h1.append_right,
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      hTail.at_offset (j := 0) (by simp),
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      hTail.at_offset (j := 1) (by simp),
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      hTail.at_offset (j := 2) (by simp),
    by simpa [List.length_append, List.length_cons, List.length_nil, Nat.add_assoc] using
      hTail.at_offset (j := 3) (by simp)⟩

/-- Handler PC for each `BytecodeOp` inside `emitBytecodeEvalCont base k allowOracle`. -/
@[expose] def bcTargetPC (base : ℕ) : BytecodeOp → ℕ
  | .accept => base + 157
  | .reject => base + 158
  | .pushZero => base + 159
  | .dblAdd0 => base + 177
  | .dblAdd1 => base + 199
  | .neg => base + 221
  | .add => base + 243
  | .mul => base + 283
  | .div => base + 323
  | .varReset => base + 363
  | .varInc => base + 364
  | .pushWit => base + 365
  | .checkZero => base + 393
  | .checkIntWit => base + 418

@[simp] theorem bcTargetPC_accept (base : ℕ) : bcTargetPC base .accept = base + 157 := rfl
@[simp] theorem bcTargetPC_reject (base : ℕ) : bcTargetPC base .reject = base + 158 := rfl
@[simp] theorem bcTargetPC_pushZero (base : ℕ) : bcTargetPC base .pushZero = base + 159 := rfl
@[simp] theorem bcTargetPC_dblAdd0 (base : ℕ) : bcTargetPC base .dblAdd0 = base + 177 := rfl
@[simp] theorem bcTargetPC_dblAdd1 (base : ℕ) : bcTargetPC base .dblAdd1 = base + 199 := rfl
@[simp] theorem bcTargetPC_neg (base : ℕ) : bcTargetPC base .neg = base + 221 := rfl
@[simp] theorem bcTargetPC_add (base : ℕ) : bcTargetPC base .add = base + 243 := rfl
@[simp] theorem bcTargetPC_mul (base : ℕ) : bcTargetPC base .mul = base + 283 := rfl
@[simp] theorem bcTargetPC_div (base : ℕ) : bcTargetPC base .div = base + 323 := rfl
@[simp] theorem bcTargetPC_varReset (base : ℕ) : bcTargetPC base .varReset = base + 363 := rfl
@[simp] theorem bcTargetPC_varInc (base : ℕ) : bcTargetPC base .varInc = base + 364 := rfl
@[simp] theorem bcTargetPC_pushWit (base : ℕ) : bcTargetPC base .pushWit = base + 365 := rfl
@[simp] theorem bcTargetPC_checkZero (base : ℕ) : bcTargetPC base .checkZero = base + 393 := rfl
@[simp] theorem bcTargetPC_checkIntWit (base : ℕ) : bcTargetPC base .checkIntWit = base + 418 := rfl

/-- Complete bytecode evaluator continuation starting at `base`. -/
@[expose] def emitBytecodeEvalCont (base k : ℕ) (allowOracle : Bool) : List (BSSInstr ℚ) :=
  let fetchPC := base + 3
  let dispPC := base + 87
  let p0 := base + 157
  let p1 := base + 158
  let p2 := base + 159
  let p3 := base + 177
  let p4 := base + 199
  let p5 := base + 221
  let p6 := base + 243
  let p7 := base + 283
  let p8 := base + 323
  let p9 := base + 363
  let p10 := base + 364
  let p11 := base + 365
  let p12 := base + 393
  let p13 := base + 418
  let initB : List (BSSInstr ℚ) :=
    [ .const (bcRIdx k) 0 (base + 1),
      .const (bcRSp k) 0 (base + 2),
      .const (bcRVar k) 0 fetchPC ]
  let fetchB : List (BSSInstr ℚ) :=
    [ .const simRTmp 4 (fetchPC + 1),
      .add simRTmp (bcRIdx k) simRTmp (fetchPC + 2),
      .sub simRTmp simROutLen simRTmp (fetchPC + 3),
      .branchGe simRTmp (fetchPC + 4) p1 ] ++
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
  let dispB : List (BSSInstr ℚ) :=
    emitEqTest (dispPC + 0) (bcROp k) simRZero simRTmp 0 p0 (dispPC + 5) ++
    emitEqTest (dispPC + 5) (bcROp k) simRZero simRTmp 1 p1 (dispPC + 10) ++
    emitEqTest (dispPC + 10) (bcROp k) simRZero simRTmp 2 p2 (dispPC + 15) ++
    emitEqTest (dispPC + 15) (bcROp k) simRZero simRTmp 3 p3 (dispPC + 20) ++
    emitEqTest (dispPC + 20) (bcROp k) simRZero simRTmp 4 p4 (dispPC + 25) ++
    emitEqTest (dispPC + 25) (bcROp k) simRZero simRTmp 5 p5 (dispPC + 30) ++
    emitEqTest (dispPC + 30) (bcROp k) simRZero simRTmp 6 p6 (dispPC + 35) ++
    emitEqTest (dispPC + 35) (bcROp k) simRZero simRTmp 7 p7 (dispPC + 40) ++
    emitEqTest (dispPC + 40) (bcROp k) simRZero simRTmp 8 p8 (dispPC + 45) ++
    emitEqTest (dispPC + 45) (bcROp k) simRZero simRTmp 9 p9 (dispPC + 50) ++
    emitEqTest (dispPC + 50) (bcROp k) simRZero simRTmp 10 p10 (dispPC + 55) ++
    emitEqTest (dispPC + 55) (bcROp k) simRZero simRTmp 11 p11 (dispPC + 60) ++
    emitEqTest (dispPC + 60) (bcROp k) simRZero simRTmp 12 p12 (dispPC + 65) ++
    emitEqTest (dispPC + 65) (bcROp k) simRZero simRTmp 13 p13 p1
  let b0 : List (BSSInstr ℚ) := [.accept]
  let b1 : List (BSSInstr ℚ) := [.reject]
  let b2 : List (BSSInstr ℚ) :=
    emitSeekStack p2 k 0 ++
    [ .store simRZero (p2 + 17),
      .add (bcRSp k) (bcRSp k) simROne fetchPC ]
  let b3 : List (BSSInstr ℚ) :=
    emitUnaryOp p3 k fetchPC p1
      [ .add (bcRA k) (bcRA k) (bcRA k) (p3 + 20),
        .copy simRTmp simRZero (p3 + 21) ]
  let b4 : List (BSSInstr ℚ) :=
    emitUnaryOp p4 k fetchPC p1
      [ .add (bcRA k) (bcRA k) (bcRA k) (p4 + 20),
        .add (bcRA k) (bcRA k) simROne (p4 + 21) ]
  let b5 : List (BSSInstr ℚ) :=
    emitUnaryOp p5 k fetchPC p1
      [ .sub (bcRA k) simRZero (bcRA k) (p5 + 20),
        .copy simRTmp simRZero (p5 + 21) ]
  let b6 : List (BSSInstr ℚ) :=
    emitBinaryOp p6 k fetchPC p1 (.add (bcRA k) (bcRA k) (bcRB k) (p6 + 38))
  let b7 : List (BSSInstr ℚ) :=
    emitBinaryOp p7 k fetchPC p1 (.mul (bcRA k) (bcRA k) (bcRB k) (p7 + 38))
  let b8 : List (BSSInstr ℚ) :=
    emitBinaryOp p8 k fetchPC p1 (.div (bcRA k) (bcRA k) (bcRB k) (p8 + 38))
  let b9 : List (BSSInstr ℚ) := [.const (bcRVar k) 0 fetchPC]
  let b10 : List (BSSInstr ℚ) := [.add (bcRVar k) (bcRVar k) simROne fetchPC]
  let b11 : List (BSSInstr ℚ) :=
    [ .copy simRTgt (bcRVar k) (p11 + 1) ] ++
    emitSeek (p11 + 1) simRHead simRTgt simROne simRTmp (p11 + 9) ++
    [ .loadWitness (bcRA k) (p11 + 10) ] ++
    emitSeekStack (p11 + 10) k 0 ++
    [ .store (bcRA k) (p11 + 27),
      .add (bcRSp k) (bcRSp k) simROne fetchPC ]
  let b12 : List (BSSInstr ℚ) :=
    [ .sub simRTmp (bcRSp k) simROne (p12 + 1),
      .branchGe simRTmp (p12 + 2) p1 ] ++
    emitSeekStack (p12 + 2) k 1 ++
    [ .load (bcRA k) (p12 + 19),
      .sub (bcRSp k) (bcRSp k) simROne (p12 + 20) ] ++
    emitEqTest (p12 + 20) (bcRA k) simRZero simRTmp 0 fetchPC p1
  let b13 : List (BSSInstr ℚ) :=
    if allowOracle then
      [ .copy simRTgt (bcRVar k) (p13 + 1) ] ++
      emitSeek (p13 + 1) simRHead simRTgt simROne simRTmp (p13 + 9) ++
      [ .loadWitness (bcRA k) (p13 + 10),
        .queryClear (p13 + 11),
        .queryPush (bcRA k) (p13 + 12),
        .queryOracle fetchPC p1 ]
    else
      List.replicate 13 .reject
  initB ++ fetchB ++ dispB ++ b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++
    b11 ++ b12 ++ b13

/-- When `allowOracle = false`, `emitBytecodeEvalCont` is 100% oracle-free! -/
theorem emitBytecodeEvalCont_oracleFree (base k : ℕ) :
    BlockOracleFree (emitBytecodeEvalCont base k false) := by
  unfold emitBytecodeEvalCont emitUnaryOp emitBinaryOp
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | apply blockOracleFree_append
    | exact emitOutAddr_oracleFree _ _ _ _
    | exact emitSeek_oracleFree _ _ _ _ _ _
    | exact emitEqTest_oracleFree _ _ _ _ _ _ _
    | (intro i hi;
       first
       | (rw [List.mem_replicate] at hi; rw [hi.2]; trivial)
       | (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi;
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial)))

/-! ### Invariant and primitive tape-access simulations -/

/-- State invariant of the bytecode evaluator at `fetchPC = base + 3` and handler entry points. -/
@[expose] def BCInv (k n outLen : ℕ) (out : List Bool) (wit : ℕ → ℝ)
    (idx vIdx : ℕ) (stk : List ℝ) (c : BSSConfig) : Prop :=
  c.halted = none ∧
  c.regs simRZero = 0 ∧
  c.regs simROne = 1 ∧
  c.regs simRHead = (c.head : ℝ) ∧
  c.regs simRLen = (n : ℝ) ∧
  c.regs simROutLen = (outLen : ℝ) ∧
  c.regs (bcRIdx k) = (idx : ℝ) ∧
  c.regs (bcRSp k) = (stk.length : ℝ) ∧
  c.regs (bcRVar k) = (vIdx : ℝ) ∧
  c.wit = wit ∧
  (∀ j (_ : j < outLen), c.tape (outCell n k j) = if out.getD j false then 1 else 0) ∧
  (∀ j (hj : j < stk.length),
    c.tape (stackCell n k outLen j) = stk[stk.length - 1 - j]'(by omega))

/-- Correctness of `emitReadOutBit`: loads `out[idx + off]` into `simRTmp2` in `≤ 12 * H + 15`
steps while preserving non-scratch registers. -/
theorem emitReadOutBit_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n idx off : ℕ} {out : List Bool}
    (hBlk : CodeBlockAt M base (emitReadOutBit base k off))
    (c : BSSConfig) (H : ℕ)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrZero : c.regs simRZero = 0) (hrOne : c.regs simROne = 1)
    (hrHead : c.regs simRHead = (c.head : ℝ)) (hrLen : c.regs simRLen = (n : ℝ))
    (hrIdx : c.regs (bcRIdx k) = (idx : ℝ))
    (hHd : c.head ≤ H) (hCell : outCell n k (idx + off) ≤ H)
    (hbit : c.tape (outCell n k (idx + off)) = if out.getD (idx + off) false then 1 else 0) :
    ∃ (steps : ℕ) (head' : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 12 * H + 15 ∧ head' ≤ H ∧
      regs' simRHead = (head' : ℝ) ∧
      regs' simRTmp2 = (if out.getD (idx + off) false then 1 else 0) ∧
      (∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ simRTmp2 → r ≠ bcRTmpIdx k →
        regs' r = c.regs r) ∧
      BSSSteps M.toReal A steps c { c with pc := base + 17, head := head', regs := regs' } := by
  have hPre := ((hBlk.append_left).append_left).append_left
  have hAddr := ((hBlk.append_left).append_left).append_right
  have hSeek := (hBlk.append_left).append_right
  have hPost := hBlk.append_right
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_add,
    Rat.cast_natCast] at h0 h1
  let r0 := Function.update c.regs simRTmp (off : ℝ)
  let r1 := Function.update r0 (bcRTmpIdx k) ((idx : ℝ) + (off : ℝ))
  let c1 : BSSConfig := { c with pc := base + 2, regs := r1 }
  have hst1 : BSSSteps M.toReal A 2 c c1 := by
    have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r0 } :=
      BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
    have s1 : M.toReal.step A { c with pc := base + 1, regs := r0 } = c1 := by
      rw [BSSMachine.step_add (by exact hhalted) (by exact h1)]
      have hne : bcRIdx k ≠ simRTmp := by change 11 + 2 * k ≠ 9; omega
      simp [r0, r1, c1, Function.update_of_ne hne, hrIdx]
    exact BSSSteps.cons_step s0 (BSSSteps.one_of_step s1)
  have hAddr' : CodeBlockAt M (base + 2) (emitOutAddr (base + 2) k (bcRTmpIdx k) (base + 7)) := by
    simpa using hAddr
  have hLenNe : simRLen ≠ bcRTmpIdx k := by change 3 ≠ 17 + 2 * k; omega
  have hHeadNe : simRHead ≠ bcRTmpIdx k := by change 2 ≠ 17 + 2 * k; omega
  have hOneNe : simROne ≠ bcRTmpIdx k := by change 1 ≠ 17 + 2 * k; omega
  have hZeroNe : simRZero ≠ bcRTmpIdx k := by change 0 ≠ 17 + 2 * k; omega
  obtain ⟨rA, hrTgtA, hpresA, hstA⟩ :=
    emitOutAddr_spec hAddr' (by change 17 + 2 * k ≠ 9; omega) c1 n (idx + off) hhalted rfl
      (by simp [c1, r1, r0, Function.update_of_ne hLenNe, hrLen])
      (by simp [c1, r1])
  let cA : BSSConfig := { c with pc := base + 7, regs := rA }
  have hSeek' : CodeBlockAt M (base + 7)
      (emitSeek (base + 7) simRHead simRTgt simROne simRTmp (base + 15)) := by
    simpa [List.length_append, Nat.add_assoc] using hSeek
  obtain ⟨sS, rS, hsS, hrHS, hpresS, hstS⟩ :=
    emitSeek_spec hSeek' (by decide) (by decide) (by decide) (by decide) (by decide)
      cA (outCell n k (idx + off)) hhalted rfl
      (by
        dsimp only [cA]
        rw [hpresA simRHead (by decide) (by decide)]
        simp [c1, r1, r0, Function.update_of_ne hHeadNe, hrHead])
      hrTgtA
      (by
        dsimp only [cA]
        rw [hpresA simROne (by decide) (by decide)]
        simp [c1, r1, r0, Function.update_of_ne hOneNe, hrOne])
  let cS : BSSConfig := { c with pc := base + 15, head := outCell n k (idx + off), regs := rS }
  have hlen15 : ([BSSInstr.const simRTmp (off : ℚ) (base + 1),
      .add (bcRTmpIdx k) (bcRIdx k) simRTmp (base + 2)] ++
      emitOutAddr (base + 2) k (bcRTmpIdx k) (base + 7) ++
      emitSeek (base + 7) simRHead simRTgt simROne simRTmp (base + 15)).length = 15 := by
    simp
  have h15 := hPost.at_offset (j := 0) (by simp)
  have h16 := hPost.at_offset (j := 1) (by simp)
  rw [hlen15] at h15 h16
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_load,
    BSSInstr.map_copy] at h15 h16
  have hr0S : rS simRZero = 0 := by
    rw [hpresS simRZero (by decide) (by decide)]; dsimp only [cA]
    rw [hpresA simRZero (by decide) (by decide)]
    simp [c1, r1, r0, Function.update_of_ne hZeroNe, hrZero]
  let r15 := Function.update rS simRTmp2 (if out.getD (idx + off) false then 1 else 0)
  let rF := Function.update r15 simRTmp 0
  have hstPost : BSSSteps M.toReal A 2 cS
      { c with pc := base + 17, head := outCell n k (idx + off), regs := rF } := by
    have s15 : M.toReal.step A cS =
        { c with pc := base + 16, head := outCell n k (idx + off), regs := r15 } := by
      rw [BSSMachine.step_load (by exact hhalted) (by exact h15)]; simp [cS, hbit, r15]
    have s16 : M.toReal.step A
        { c with pc := base + 16, head := outCell n k (idx + off), regs := r15 } =
        { c with pc := base + 17, head := outCell n k (idx + off), regs := rF } := by
      rw [BSSMachine.step_copy (by exact hhalted) (by exact h16)]; simp [r15, rF, hr0S]
    exact BSSSteps.cons_step s15 (BSSSteps.one_of_step s16)
  dsimp only [cA] at hsS
  refine ⟨2 + 5 + sS + 2, outCell n k (idx + off), rF, by omega, hCell, ?_, ?_, ?_,
    ((hst1.trans hstA).trans hstS).trans hstPost⟩
  · simp [rF, r15, hrHS]
  · simp [rF, r15]
  · intro r h1' h2' h3' h4' h5'
    simp only [rF, r15, Function.update_of_ne h3', Function.update_of_ne h4']
    rw [hpresS r h1' h3']; dsimp only [cA]; rw [hpresA r h2' h3']
    simp [c1, r1, r0, Function.update_of_ne h5', Function.update_of_ne h3']

/-- Correctness of `emitSeekStack`: moves `head` to `stackCell n k outLen (sp - subOff)` in
`≤ 12 * H + 12` steps while preserving non-scratch registers. -/
theorem emitSeekStack_sim {M : RationalBSSMachine} {A : Set (List ℝ)}
    {base k n outLen sp subOff : ℕ}
    (hBlk : CodeBlockAt M base (emitSeekStack base k subOff))
    (c : BSSConfig) (H : ℕ) (hsub : subOff ≤ sp)
    (hhalted : c.halted = none) (hpc : c.pc = base)
    (hrOne : c.regs simROne = 1) (hrHead : c.regs simRHead = (c.head : ℝ))
    (hrLen : c.regs simRLen = (n : ℝ)) (hrOut : c.regs simROutLen = (outLen : ℝ))
    (hrSp : c.regs (bcRSp k) = (sp : ℝ))
    (hHd : c.head ≤ H) (hCell : stackCell n k outLen (sp - subOff) ≤ H) :
    ∃ (steps : ℕ) (head' : ℕ) (regs' : ℕ → ℝ),
      steps ≤ 12 * H + 12 ∧ head' = stackCell n k outLen (sp - subOff) ∧ head' ≤ H ∧
      regs' simRHead = (head' : ℝ) ∧
      (∀ r, r ≠ simRHead → r ≠ simRTgt → r ≠ simRTmp → r ≠ bcRTmpIdx k → regs' r = c.regs r) ∧
      BSSSteps M.toReal A steps c { c with pc := base + 16, head := head', regs := regs' } := by
  have hPre := (hBlk.append_left).append_left
  have hAddr := (hBlk.append_left).append_right
  have hSeek := hBlk.append_right
  have h0 := hPre.at_offset (j := 0) (by simp); rw [Nat.add_zero] at h0
  have h1 := hPre.at_offset (j := 1) (by simp)
  have h2 := hPre.at_offset (j := 2) (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, BSSInstr.map_const, BSSInstr.map_sub,
    BSSInstr.map_add, Rat.cast_natCast] at h0 h1 h2
  let r0 := Function.update c.regs simRTmp (subOff : ℝ)
  let r1 := Function.update r0 (bcRTmpIdx k) ((sp : ℝ) - (subOff : ℝ))
  let r3 := Function.update r1 (bcRTmpIdx k) ((outLen : ℝ) + ((sp : ℝ) - (subOff : ℝ)))
  let c3 : BSSConfig := { c with pc := base + 3, regs := r3 }
  have hOutNe : simROutLen ≠ bcRTmpIdx k := by change 5 ≠ 17 + 2 * k; omega
  have hLenNe : simRLen ≠ bcRTmpIdx k := by change 3 ≠ 17 + 2 * k; omega
  have hHeadNe : simRHead ≠ bcRTmpIdx k := by change 2 ≠ 17 + 2 * k; omega
  have hOneNe : simROne ≠ bcRTmpIdx k := by change 1 ≠ 17 + 2 * k; omega
  have hSpNe : bcRSp k ≠ simRTmp := by change 12 + 2 * k ≠ 9; omega
  have hst3 : BSSSteps M.toReal A 3 c c3 := by
    have s0 : M.toReal.step A c = { c with pc := base + 1, regs := r0 } :=
      BSSMachine.step_const (by exact hhalted) (by rw [hpc]; exact h0)
    have s1 : M.toReal.step A { c with pc := base + 1, regs := r0 } =
        { c with pc := base + 2, regs := r1 } := by
      rw [BSSMachine.step_sub (by exact hhalted) (by exact h1)]
      simp [r0, r1, Function.update_of_ne hSpNe, hrSp]
    have s2 : M.toReal.step A { c with pc := base + 2, regs := r1 } = c3 := by
      rw [BSSMachine.step_add (by exact hhalted) (by exact h2)]
      simp [r1, r0, r3, c3, Function.update_of_ne hOutNe, hrOut]
    exact BSSSteps.cons_step s0 (BSSSteps.cons_step s1 (BSSSteps.one_of_step s2))
  have hrIdx3 : c3.regs (bcRTmpIdx k) = ((outLen + (sp - subOff) : ℕ) : ℝ) := by
    simp only [c3, r3, Function.update_self, Nat.cast_add, Nat.cast_sub hsub]
  have hAddr' : CodeBlockAt M (base + 3) (emitOutAddr (base + 3) k (bcRTmpIdx k) (base + 8)) := by
    simpa using hAddr
  obtain ⟨rA, hrTgtA, hpresA, hstA⟩ :=
    emitOutAddr_spec hAddr' (by change 17 + 2 * k ≠ 9; omega) c3 n (outLen + (sp - subOff))
      hhalted rfl
      (by simp [c3, r3, r1, r0, Function.update_of_ne hLenNe, hrLen])
      hrIdx3
  let cA : BSSConfig := { c with pc := base + 8, regs := rA }
  have hSeek' : CodeBlockAt M (base + 8)
      (emitSeek (base + 8) simRHead simRTgt simROne simRTmp (base + 16)) := by
    simpa [List.length_append, Nat.add_assoc] using hSeek
  obtain ⟨sS, rS, hsS, hrHS, hpresS, hstS⟩ :=
    emitSeek_spec hSeek' (by decide) (by decide) (by decide) (by decide) (by decide)
      cA (stackCell n k outLen (sp - subOff)) hhalted rfl
      (by
        dsimp only [cA]
        rw [hpresA simRHead (by decide) (by decide)]
        simp [c3, r3, r1, r0, Function.update_of_ne hHeadNe, hrHead])
      hrTgtA
      (by
        dsimp only [cA]
        rw [hpresA simROne (by decide) (by decide)]
        simp [c3, r3, r1, r0, Function.update_of_ne hOneNe, hrOne])
  dsimp only [cA] at hsS
  refine ⟨3 + 5 + sS, stackCell n k outLen (sp - subOff), rS, by omega, rfl, hCell, hrHS, ?_,
    (hst3.trans hstA).trans hstS⟩
  intro r h1' h2' h3' h4'
  rw [hpresS r h1' h3']; dsimp only [cA]; rw [hpresA r h2' h3']
  simp [c3, r3, r1, r0, Function.update_of_ne h4', Function.update_of_ne h3']

end Papers.arxiv_2502_00680
