module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.GenericRAM.Defs
public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.Program.Structured
public import Papers.arxiv_2502_17600.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Real-RAM Machine Model and Structured Subroutines (`arXiv:2502.17600`)

This module instantiates the real-RAM model of computation described in `main.tex:350-351`
(supporting unit-cost exact real arithmetic `+`, `-`, `*`, `/` and comparisons, alongside
natural-number indexing arithmetic and indirect memory access) as a concrete
`Cslib.GenericRAM.Model`, connects it to `Cslib.Program.FlatMachine` for structured
verification and assembly, and proves reusable subroutines:

- `realRAM`: concrete `Cslib.GenericRAM.Model` with `Value := ℕ ⊕ ℝ`, `Address := ℕ`,
  `Const := ℕ ⊕ ℤ`.
- `realRAMFlat`: `Cslib.Program.FlatMachine` compiling structured `RCode r` programs to flat
  `Cslib.GenericRAM.Program realRAM r` with exact step preservation (`RExecWithin.toGenericRAM`).
- `binSearchLowerCode` / `binSearchUpperCode`: `O(log (len + 1))`-step binary search on a sorted
  real array in RAM memory.
- `sqDistCode` / `linfDistCode`: `O(d)`-step squared Euclidean distance and `L∞` distance between
  two `d`-dimensional points stored in RAM memory (without square roots).
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Real-RAM primitive operations, tests, and `Cslib.GenericRAM.Model` -/

/-- Primitive arithmetic operations on the Real RAM (`main.tex:350-351`). -/
inductive RealOp where
  /-- Natural addition for addresses and indices. -/
  | natAdd
  /-- Natural truncated subtraction for addresses and indices. -/
  | natSub
  /-- Natural multiplication for address offset calculations. -/
  | natMul
  /-- Natural halving `a ↦ a / 2` for binary search and divide-and-conquer midpoints. -/
  | natDiv2
  /-- Exact real addition `x + y`. -/
  | realAdd
  /-- Exact real subtraction `x - y`. -/
  | realSub
  /-- Exact real multiplication `x * y`. -/
  | realMul
  /-- Exact real division `x / y` (faults when `y = 0`). -/
  | realDiv
  deriving DecidableEq

/-- Arity of each Real-RAM operation. -/
abbrev RealOp.arity : RealOp → ℕ
  | .natAdd => 2
  | .natSub => 2
  | .natMul => 2
  | .natDiv2 => 1
  | .realAdd => 2
  | .realSub => 2
  | .realMul => 2
  | .realDiv => 2

/-- Primitive comparison tests on the Real RAM. -/
inductive RealTest where
  /-- Natural equality `a = b`. -/
  | natEq
  /-- Natural strict inequality `a < b`. -/
  | natLt
  /-- Natural non-strict inequality `a ≤ b`. -/
  | natLe
  /-- Real equality `x = y`. -/
  | realEq
  /-- Real strict inequality `x < y`. -/
  | realLt
  /-- Real non-strict inequality `x ≤ y`. -/
  | realLe
  deriving DecidableEq

/-- Arity of each Real-RAM test. -/
abbrev RealTest.arity : RealTest → ℕ
  | .natEq => 2
  | .natLt => 2
  | .natLe => 2
  | .realEq => 2
  | .realLt => 2
  | .realLe => 2

/-- Operations signature for `realRAM`. -/
abbrev realOpSig : Cslib.Circuits.Signature.{0} where
  Op := RealOp
  Arity := RealOp.arity

/-- Tests signature for `realRAM`. -/
abbrev realTestSig : Cslib.Circuits.Signature.{0} where
  Op := RealTest
  Arity := RealTest.arity

/-- Evaluate a Real-RAM primitive operation on `ℕ ⊕ ℝ` values. -/
@[expose] noncomputable def evalRealOp :
    (f : RealOp) → (Fin f.arity → ℕ ⊕ ℝ) → Option (ℕ ⊕ ℝ)
  | .natAdd, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (.inl (a + b))
    | _, _ => none
  | .natSub, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (.inl (a - b))
    | _, _ => none
  | .natMul, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (.inl (a * b))
    | _, _ => none
  | .natDiv2, args =>
    match args 0 with
    | .inl a => some (.inl (a / 2))
    | _ => none
  | .realAdd, args =>
    match args 0, args 1 with
    | .inr x, .inr y => some (.inr (x + y))
    | _, _ => none
  | .realSub, args =>
    match args 0, args 1 with
    | .inr x, .inr y => some (.inr (x - y))
    | _, _ => none
  | .realMul, args =>
    match args 0, args 1 with
    | .inr x, .inr y => some (.inr (x * y))
    | _, _ => none
  | .realDiv, args => by
    classical
    exact match args 0, args 1 with
      | .inr x, .inr y => if y = 0 then none else some (.inr (x / y))
      | _, _ => none

/-- Evaluate a Real-RAM comparison test (total: always returns `some b`, returning `some false` on
type mismatches so branches never fault). -/
@[expose] noncomputable def evalRealTest :
    (f : RealTest) → (Fin f.arity → ℕ ⊕ ℝ) → Option Bool
  | .natEq, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (decide (a = b))
    | _, _ => some false
  | .natLt, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (decide (a < b))
    | _, _ => some false
  | .natLe, args =>
    match args 0, args 1 with
    | .inl a, .inl b => some (decide (a ≤ b))
    | _, _ => some false
  | .realEq, args => by
    classical
    exact match args 0, args 1 with
      | .inr x, .inr y => some (decide (x = y))
      | _, _ => some false
  | .realLt, args => by
    classical
    exact match args 0, args 1 with
      | .inr x, .inr y => some (decide (x < y))
      | _, _ => some false
  | .realLe, args => by
    classical
    exact match args 0, args 1 with
      | .inr x, .inr y => some (decide (x ≤ y))
      | _, _ => some false

/-- Concrete Real-RAM instantiation of `Cslib.GenericRAM.Model` (`main.tex:350-351`). -/
noncomputable abbrev realRAM : Cslib.GenericRAM.Model where
  Value := ℕ ⊕ ℝ
  Address := ℕ
  Config := Unit
  Const := ℕ ⊕ ℤ
  operations := realOpSig
  tests := realTestSig
  constant _ c := match c with
    | .inl n => some (.inl n)
    | .inr z => some (.inr (z : ℝ))
  evalOp _ := evalRealOp
  evalTest _ := evalRealTest
  admissible _ _ := true
  address _ v := match v with
    | .inl a => some a
    | .inr _ => none
  validMove _ _ := true
  validPC _ _ := true

/-- Default zero memory cell value for the Real RAM. -/
abbrev rZero : realRAM.Value := Sum.inl 0

/-- Machine data (register file + memory) of an `r`-register Real RAM. -/
abbrev RData (r : ℕ) := Cslib.GenericRAM.Data realRAM r

/-- Structured instruction set for an `r`-register Real RAM. -/
noncomputable abbrev realRAMIS (r : ℕ) : Cslib.Program.InstructionSet where
  Data := RData r
  Op := Cslib.GenericRAM.Op realRAM r
  Test := Cslib.GenericRAM.Cond realRAM r
  eval := Cslib.GenericRAM.Op.eval ()
  Holds c x := c.eval () x = some true

/-- Structured Real-RAM program with `r` registers. -/
abbrev RCode (r : ℕ) :=
  Cslib.Program.Code (Cslib.GenericRAM.Op realRAM r) (Cslib.GenericRAM.Cond realRAM r)

/-- Exact-step structured execution on the Real RAM. -/
abbrev RExec (r : ℕ) := Cslib.Program.Exec (realRAMIS r)

/-- Bounded-step structured execution on the Real RAM. -/
abbrev RExecWithin (r : ℕ) := Cslib.Program.ExecWithin (realRAMIS r)

/-- `Cslib.Program.FlatMachine` compiling `RCode r` to flat `Cslib.GenericRAM.Program realRAM r`. -/
noncomputable abbrev realRAMFlat (r : ℕ) : Cslib.Program.FlatMachine (realRAMIS r) where
  Instr := Cslib.GenericRAM.Instr realRAM r
  op := Cslib.GenericRAM.Instr.op
  goto := Cslib.GenericRAM.Instr.jump
  jumpIf := Cslib.GenericRAM.Instr.branch
  Step p s t := Cslib.GenericRAM.Next () p ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op {p pc o x y} hpc heval := by
    dsimp only [Cslib.GenericRAM.Next, Cslib.GenericRAM.step]
    rw [hpc]
    simp only [ite_true]
    have hev : Cslib.GenericRAM.Op.eval () o x = some y := heval
    rw [hev]
    rfl
  step_goto {p pc label x} hpc := by
    dsimp only [Cslib.GenericRAM.Next, Cslib.GenericRAM.step]
    rw [hpc]
    simp only [ite_true]
    rfl
  step_jumpIf_pos {p pc label t x} hpc hholds := by
    dsimp only [Cslib.GenericRAM.Next, Cslib.GenericRAM.step]
    rw [hpc]
    simp only [ite_true]
    have hh : Cslib.GenericRAM.Cond.eval () t x = some true := hholds
    rw [hh]
    rfl
  step_jumpIf_neg {p pc label t x} hpc hnot := by
    dsimp only [Cslib.GenericRAM.Next, Cslib.GenericRAM.step]
    rw [hpc]
    simp only [ite_true]
    cases t with
    | test f args =>
      have htot : ∃ b : Bool, (Cslib.GenericRAM.Cond.test f args).eval () x = some b := by
        cases f <;> simp only [Cslib.GenericRAM.Cond.eval, evalRealTest] <;>
          split <;> exact ⟨_, rfl⟩
      rcases htot with ⟨b, hb⟩
      cases b with
      | true => exact absurd hb hnot
      | false =>
        rw [hb]
        rfl

/-- Compile a structured `RCode r` program and append `.halt outReg` to obtain a flat
`Cslib.GenericRAM.Program realRAM r`. -/
noncomputable def compileRCode {r : ℕ} (c : RCode r) (outReg : Fin r) :
    Cslib.GenericRAM.Program realRAM r :=
  c.assemble (realRAMFlat r) 0 ++ [Cslib.GenericRAM.Instr.halt outReg]

private theorem relatesInSteps_map_state {r : ℕ} {p : Cslib.GenericRAM.Program realRAM r}
    {s₁ s₂ : ℕ × RData r} {n : ℕ}
    (h : Relation.RelatesInSteps ((realRAMFlat r).Step p) s₁ s₂ n) :
    Cslib.GenericRAM.Runs () p ⟨s₁.1, s₁.2⟩ ⟨s₂.1, s₂.2⟩ n := by
  induction h using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact .refl _
  | hhead hab _ ih => exact ih.head _ _ _ _ hab

/-- **Structured-to-flat execution theorem with halting state**: any bounded structured execution
`RExecWithin r c x y T` compiles to a run of `compileRCode c outReg` reaching halting state
`⟨c.size, y⟩` in `n' ≤ T` steps, halting with `y.regs outReg`, and thus `Executes` in `n' + 1`
steps. -/
theorem RExecWithin.toGenericRAM_state {r : ℕ} {c : RCode r} {x y : RData r} {T : ℕ}
    (h : RExecWithin r c x y T) (outReg : Fin r) :
    ∃ n' ≤ T,
      Cslib.GenericRAM.Runs () (compileRCode c outReg) ⟨0, x⟩ ⟨c.size, y⟩ n' ∧
      Cslib.GenericRAM.step () (compileRCode c outReg) ⟨c.size, y⟩ = .halt (y.regs outReg) ∧
      Cslib.GenericRAM.Executes () (compileRCode c outReg) ⟨0, x⟩ (y.regs outReg) (n' + 1) := by
  rcases h with ⟨n, hn, hex⟩
  have hruns := hex.runs (realRAMFlat r) [] [Cslib.GenericRAM.Instr.halt outReg]
  simp only [List.nil_append, List.length_nil, zero_add] at hruns
  have hruns' : Cslib.GenericRAM.Runs () (compileRCode c outReg) ⟨0, x⟩ ⟨c.size, y⟩ n :=
    relatesInSteps_map_state (p := compileRCode c outReg) hruns
  have hhalt : Cslib.GenericRAM.step () (compileRCode c outReg) ⟨c.size, y⟩ =
      .halt (y.regs outReg) := by
    have hidx : (compileRCode c outReg)[c.size]? = some (Cslib.GenericRAM.Instr.halt outReg) := by
      dsimp only [compileRCode]
      have hlen : (c.assemble (realRAMFlat r) 0).length = c.size :=
        Cslib.Program.Code.length_assemble (realRAMFlat r) c 0
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    dsimp only [Cslib.GenericRAM.step]
    rw [hidx]
    simp only [ite_true]
  exact ⟨n, hn, hruns', hhalt, ⟨⟨c.size, y⟩, n, hruns', hhalt, rfl⟩⟩

/-- **Structured-to-flat execution theorem**: any bounded structured execution
`RExecWithin r c x y T` compiles to a halting `Cslib.GenericRAM.Executes` run of
`compileRCode c outReg` returning `y.regs outReg` in at most `T + 1` machine steps. -/
theorem RExecWithin.toGenericRAM {r : ℕ} {c : RCode r} {x y : RData r} {T : ℕ}
    (h : RExecWithin r c x y T) (outReg : Fin r) :
    ∃ n ≤ T + 1,
      Cslib.GenericRAM.Executes () (compileRCode c outReg) ⟨0, x⟩ (y.regs outReg) n := by
  rcases h.toGenericRAM_state outReg with ⟨n', hn', _, _, hexec⟩
  exact ⟨n' + 1, Nat.add_le_add_right hn' 1, hexec⟩

/-- A memory image `mem : ℕ → realRAM.Value` uses at most `S` static memory cells if every cell at
address `a ≥ S` is initialized to zero (`Sum.inl 0`). -/
@[expose] def MemSupported (mem : ℕ → realRAM.Value) (S : ℕ) : Prop :=
  ∀ a : ℕ, S ≤ a → mem a = rZero

/-! ### Smart instruction & test constructors and operational step lemmas -/

/-- Load a natural constant `n` into register `d`. -/
def rConstNat {r : ℕ} (d : Fin r) (n : ℕ) : RCode r := .op (.const d (.inl n))

/-- Load an integer constant `z` (as a real `(z : ℝ)`) into register `d`. -/
def rConstInt {r : ℕ} (d : Fin r) (z : ℤ) : RCode r := .op (.const d (.inr z))

/-- Copy register `s` into register `d`. -/
def rCopy {r : ℕ} (d s : Fin r) : RCode r := .op (.copy d s)

/-- Indirect load: `regs[d] := mem[regs[a]]`. -/
def rLoad {r : ℕ} (d a : Fin r) : RCode r := .op (.load d a)

/-- Indirect store: `mem[regs[a]] := regs[s]`. -/
def rStore {r : ℕ} (a s : Fin r) : RCode r := .op (.store a s)

/-- Natural addition: `regs[d] := regs[a] + regs[b]`. -/
def rNatAdd {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .natAdd d ![a, b])

/-- Natural subtraction: `regs[d] := regs[a] - regs[b]`. -/
def rNatSub {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .natSub d ![a, b])

/-- Natural multiplication: `regs[d] := regs[a] * regs[b]`. -/
def rNatMul {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .natMul d ![a, b])

/-- Natural halving: `regs[d] := regs[a] / 2`. -/
def rNatDiv2 {r : ℕ} (d a : Fin r) : RCode r := .op (.alu .natDiv2 d ![a])

/-- Real addition: `regs[d] := regs[a] + regs[b]`. -/
def rRealAdd {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .realAdd d ![a, b])

/-- Real subtraction: `regs[d] := regs[a] - regs[b]`. -/
def rRealSub {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .realSub d ![a, b])

/-- Real multiplication: `regs[d] := regs[a] * regs[b]`. -/
def rRealMul {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .realMul d ![a, b])

/-- Real division: `regs[d] := regs[a] / regs[b]`. -/
def rRealDiv {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .realDiv d ![a, b])

/-- Test `regs[a] = regs[b]` on natural values. -/
def tNatEq {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .natEq ![a, b]

/-- Test `regs[a] < regs[b]` on natural values. -/
def tNatLt {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .natLt ![a, b]

/-- Test `regs[a] ≤ regs[b]` on natural values. -/
def tNatLe {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .natLe ![a, b]

/-- Test `regs[a] = regs[b]` on real values. -/
def tRealEq {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .realEq ![a, b]

/-- Test `regs[a] < regs[b]` on real values. -/
def tRealLt {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .realLt ![a, b]

/-- Test `regs[a] ≤ regs[b]` on real values. -/
def tRealLe {r : ℕ} (a b : Fin r) : Cslib.GenericRAM.Cond realRAM r := .test .realLe ![a, b]

theorem exec_rConstNat {r : ℕ} (d : Fin r) (n : ℕ) (x : RData r) :
    RExecWithin r (rConstNat d n) x (x.set d (.inl n)) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put])

theorem exec_rConstInt {r : ℕ} (d : Fin r) (z : ℤ) (x : RData r) :
    RExecWithin r (rConstInt d z) x (x.set d (.inr (z : ℝ))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put])

theorem exec_rCopy {r : ℕ} (d s : Fin r) (x : RData r) :
    RExecWithin r (rCopy d s) x (x.set d (x.regs s)) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.move])

theorem exec_rLoad {r : ℕ} {d a : Fin r} {x : RData r} {addr : ℕ}
    (ha : x.regs a = .inl addr) :
    RExecWithin r (rLoad d a) x (x.set d (x.mem addr)) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.move, ha])

theorem exec_rStore {r : ℕ} {a s : Fin r} {x : RData r} {addr : ℕ}
    (ha : x.regs a = .inl addr) :
    RExecWithin r (rStore a s) x (x.write addr (x.regs s)) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, ha])

theorem exec_rNatAdd {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    RExecWithin r (rNatAdd d a b) x (x.set d (.inl (va + vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rNatSub {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    RExecWithin r (rNatSub d a b) x (x.set d (.inl (va - vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rNatMul {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    RExecWithin r (rNatMul d a b) x (x.set d (.inl (va * vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rNatDiv2 {r : ℕ} {d a : Fin r} {x : RData r} {va : ℕ}
    (ha : x.regs a = .inl va) :
    RExecWithin r (rNatDiv2 d a) x (x.set d (.inl (va / 2))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha])

theorem exec_rRealAdd {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    RExecWithin r (rRealAdd d a b) x (x.set d (.inr (va + vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rRealSub {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    RExecWithin r (rRealSub d a b) x (x.set d (.inr (va - vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rRealMul {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    RExecWithin r (rRealMul d a b) x (x.set d (.inr (va * vb))) 1 :=
  .op (by simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb])

theorem exec_rRealDiv {r : ℕ} {d a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) (h0 : vb ≠ 0) :
    RExecWithin r (rRealDiv d a b) x (x.set d (.inr (va / vb))) 1 :=
  .op (by
    classical
    simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, evalRealOp, ha, hb, h0])

theorem holds_tNatEq {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    (realRAMIS r).Holds (tNatEq a b) x ↔ va = vb := by
  simp [tNatEq, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

theorem holds_tNatLt {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    (realRAMIS r).Holds (tNatLt a b) x ↔ va < vb := by
  simp [tNatLt, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

theorem holds_tNatLe {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb) :
    (realRAMIS r).Holds (tNatLe a b) x ↔ va ≤ vb := by
  simp [tNatLe, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

theorem holds_tRealEq {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (realRAMIS r).Holds (tRealEq a b) x ↔ va = vb := by
  classical
  simp [tRealEq, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

theorem holds_tRealLt {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (realRAMIS r).Holds (tRealLt a b) x ↔ va < vb := by
  classical
  simp [tRealLt, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

theorem holds_tRealLe {r : ℕ} {a b : Fin r} {x : RData r} {va vb : ℝ}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (realRAMIS r).Holds (tRealLe a b) x ↔ va ≤ vb := by
  classical
  simp [tRealLe, Cslib.GenericRAM.Cond.eval, evalRealTest, ha, hb]

/-! ### Reusable frame lemmas on `RData` -/

/-- Convenience lemmas for `Data.set` and `Data.write` on `RData`. -/
@[simp] theorem rdata_set_regs_self {r : ℕ} (x : RData r) (i : Fin r) (v : realRAM.Value) :
    (x.set i v).regs i = v := by simp [Cslib.GenericRAM.Data.set]

@[simp] theorem rdata_set_regs_of_ne {r : ℕ} (x : RData r) {i j : Fin r} (h : j ≠ i)
    (v : realRAM.Value) : (x.set i v).regs j = x.regs j := by
  simp [Cslib.GenericRAM.Data.set, Function.update_of_ne h]

@[simp] theorem rdata_set_mem {r : ℕ} (x : RData r) (i : Fin r) (v : realRAM.Value) :
    (x.set i v).mem = x.mem := rfl

@[simp] theorem rdata_write_regs {r : ℕ} (x : RData r) (a : ℕ) (v : realRAM.Value) :
    (x.write a v).regs = x.regs := rfl

@[simp] theorem rdata_write_mem_self {r : ℕ} (x : RData r) (a : ℕ) (v : realRAM.Value) :
    (x.write a v).mem a = v := by simp [Cslib.GenericRAM.Data.write]

@[simp] theorem rdata_write_mem_of_ne {r : ℕ} (x : RData r) {a b : ℕ} (h : b ≠ a)
    (v : realRAM.Value) : (x.write a v).mem b = x.mem b := by
  simp [Cslib.GenericRAM.Data.write, Function.update_of_ne h]

/-! ### Binary search on sorted real arrays (`O(log (len + 1))` steps) -/

/-- Structured binary search over `mem[base .. base + len)` finding the smallest index
`lo ∈ [0, len]` with `mem[base + lo] ≥ key` (when `strict = false`) or `mem[base + lo] > key`
(when `strict = true`).
Inputs: `rBase = inl base`, `rLen = inl len`, `rKey = inr key`.
Output: `rLo = inl idx`. Uses scratch registers `rHi, rMid, rVal, rOne` (all pairwise distinct
from `rBase, rLen, rKey, rLo`). Does not modify memory. -/
def binSearchCode {r : ℕ} (strict : Bool)
    (rBase rLen rKey rLo rHi rMid rVal rOne : Fin r) : RCode r :=
  .seq (rConstNat rLo 0)
  (.seq (rCopy rHi rLen)
  (.seq (rConstNat rOne 1)
  (.loop (tNatLt rLo rHi)
    (.seq (rNatAdd rMid rLo rHi)
    (.seq (rNatDiv2 rMid rMid)
    (.seq (rNatAdd rVal rBase rMid)
    (.seq (rLoad rVal rVal)
    (.branch (if strict then tRealLe rVal rKey else tRealLt rVal rKey)
      (rNatAdd rLo rMid rOne)
      (rCopy rHi rMid)))))))))

/-- Exact specification and `O(log (len + 1))` step bound for `binSearchCode`. -/
theorem exec_binSearchCode {r : ℕ} (strict : Bool)
    {rBase rLen rKey rLo rHi rMid rVal rOne : Fin r}
    (hDistinct : ([rBase, rLen, rKey, rLo, rHi, rMid, rVal, rOne] : List (Fin r)).Nodup)
    {x : RData r} {base len : ℕ} {key : ℝ} {arr : ℕ → ℝ}
    (hBase : x.regs rBase = .inl base)
    (hLen : x.regs rLen = .inl len)
    (hKey : x.regs rKey = .inr key)
    (hMem : ∀ i < len, x.mem (base + i) = .inr (arr i))
    (hMono : ∀ i j, i < j → j < len → arr i ≤ arr j) :
    ∃ (y : RData r) (idx : ℕ),
      RExecWithin r (binSearchCode strict rBase rLen rKey rLo rHi rMid rVal rOne) x y
        (10 * (Nat.log 2 (len + 1) + 1) + 5) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rLo = .inl idx ∧
      idx ≤ len ∧
      (∀ i < idx, if strict then arr i ≤ key else arr i < key) ∧
      (∀ i, idx ≤ i → i < len → if strict then key < arr i else key ≤ arr i) := by
  -- Extract pairwise inequalities from `hDistinct`.
  have hne : ∀ (a b : Fin r), a ∈ ([rBase, rLen, rKey] : List (Fin r)) →
      b ∈ ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)) → a ≠ b := by
    intro a b ha hb heq
    subst heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hDistinct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;> tauto
  have hS_nd : ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)).Nodup :=
    hDistinct.tail.tail.tail
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hS_nd
  have hLoHi : rLo ≠ rHi := hS_nd.1.1
  have hLoMid : rLo ≠ rMid := hS_nd.1.2.1
  have hLoVal : rLo ≠ rVal := hS_nd.1.2.2.1
  have hLoOne : rLo ≠ rOne := hS_nd.1.2.2.2
  have hHiMid : rHi ≠ rMid := hS_nd.2.1.1
  have hHiVal : rHi ≠ rVal := hS_nd.2.1.2.1
  have hHiOne : rHi ≠ rOne := hS_nd.2.1.2.2
  have hMidVal : rMid ≠ rVal := hS_nd.2.2.1.1
  have hMidOne : rMid ≠ rOne := hS_nd.2.2.1.2
  have hValOne : rVal ≠ rOne := hS_nd.2.2.2.1
  -- Initial 3 steps: `rLo := 0`, `rHi := len`, `rOne := 1`.
  let x₁ := x.set rLo (.inl 0)
  let x₂ := x₁.set rHi (x₁.regs rLen)
  let x₃ := x₂.set rOne (.inl 1)
  have hinit : RExecWithin r (.seq (rConstNat rLo 0) (.seq (rCopy rHi rLen) (rConstNat rOne 1)))
      x x₃ 3 := by
    have h1 := exec_rConstNat rLo 0 x
    have h2 := exec_rCopy rHi rLen x₁
    have h3 := exec_rConstNat rOne 1 x₂
    exact (h1.seq (h2.seq h3)).mono (by omega)
  -- Loop invariant `P` and measure `μ`.
  let P (st : RData r) : Prop :=
    st.mem = x.mem ∧
    (∀ reg : Fin r, reg ∉ ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)) →
      st.regs reg = x.regs reg) ∧
    st.regs rOne = .inl 1 ∧
    ∃ lo hi : ℕ,
      st.regs rLo = .inl lo ∧ st.regs rHi = .inl hi ∧ lo ≤ hi ∧ hi ≤ len ∧
      (∀ i < lo, if strict then arr i ≤ key else arr i < key) ∧
      (∀ i, hi ≤ i → i < len → if strict then key < arr i else key ≤ arr i)
  let μ (st : RData r) : ℕ :=
    match st.regs rLo, st.regs rHi with
    | .inl lo, .inl hi => if lo < hi then Nat.log 2 (hi - lo) + 1 else 0
    | _, _ => 0
  have hPx₃ : P x₃ := by
    have hLenNot : rLen ∉ ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)) := by
      intro h; exact hne rLen rLen (by simp) h rfl
    have hx1Len : x₁.regs rLen = .inl len := by
      rw [rdata_set_regs_of_ne _ (fun h ↦ hne rLen rLo (by simp) (by simp) h), hLen]
    refine ⟨rfl, fun reg hreg ↦ ?_, rdata_set_regs_self _ _ _, 0, len, ?_, ?_, Nat.zero_le _,
      le_rfl, fun i hi ↦ by omega, fun i hi hlt ↦ by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [x₃, x₂, x₁]
      rw [rdata_set_regs_of_ne _ hreg.2.2.2.2, rdata_set_regs_of_ne _ hreg.2.1,
        rdata_set_regs_of_ne _ hreg.1]
    · dsimp [x₃, x₂, x₁]
      rw [rdata_set_regs_of_ne _ hLoOne, rdata_set_regs_of_ne _ hLoHi, rdata_set_regs_self]
    · dsimp [x₃, x₂, x₁]
      rw [rdata_set_regs_of_ne _ hHiOne, rdata_set_regs_self, hx1Len]
  have hμx₃ : μ x₃ ≤ Nat.log 2 (len + 1) + 1 := by
    have hx3Lo : x₃.regs rLo = .inl 0 := by
      dsimp [x₃, x₂, x₁]
      rw [rdata_set_regs_of_ne _ hLoOne, rdata_set_regs_of_ne _ hLoHi, rdata_set_regs_self]
    have hx3Hi : x₃.regs rHi = .inl len := by
      dsimp [x₃, x₂, x₁]
      rw [rdata_set_regs_of_ne _ hHiOne, rdata_set_regs_self,
        rdata_set_regs_of_ne _ (fun h ↦ hne rLen rLo (by simp) (by simp) h), hLen]
    dsimp [μ]; rw [hx3Lo, hx3Hi]; dsimp only
    split_ifs with hlt
    · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    · exact Nat.zero_le _
  -- Loop body preserves `P`, runs in `≤ 8` steps, and strictly decreases `μ`.
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rLo rHi) st →
      ∃ st', RExecWithin r
        (.seq (rNatAdd rMid rLo rHi)
        (.seq (rNatDiv2 rMid rMid)
        (.seq (rNatAdd rVal rBase rMid)
        (.seq (rLoad rVal rVal)
        (.branch (if strict then tRealLe rVal rKey else tRealLt rVal rKey)
          (rNatAdd rLo rMid rOne)
          (rCopy rHi rMid)))))) st st' 8 ∧ P st' ∧ μ st' < μ st := by
    intro st
      ⟨hmem_st, hframe_st, hone_st, lo, hi, hlo_st, hhi_st, hle, hhi_len, hleft, hright⟩ htest
    have hlt : lo < hi := (holds_tNatLt hlo_st hhi_st).mp htest
    have hBase_st : st.regs rBase = .inl base := by
      rw [hframe_st rBase (fun h ↦ hne rBase rBase (by simp) h rfl), hBase]
    have hKey_st : st.regs rKey = .inr key := by
      rw [hframe_st rKey (fun h ↦ hne rKey rKey (by simp) h rfl), hKey]
    set mid : ℕ := (lo + hi) / 2
    have hmid_ge : lo ≤ mid := by omega
    have hmid_lt : mid < hi := by omega
    have hmid_len : mid < len := lt_of_lt_of_le hmid_lt hhi_len
    let s1 := st.set rMid (.inl (lo + hi))
    let s2 := s1.set rMid (.inl mid)
    let s3 := s2.set rVal (.inl (base + mid))
    let s4 := s3.set rVal (.inr (arr mid))
    have hs1 : RExecWithin r (rNatAdd rMid rLo rHi) st s1 1 := exec_rNatAdd hlo_st hhi_st
    have hs2 : RExecWithin r (rNatDiv2 rMid rMid) s1 s2 1 :=
      exec_rNatDiv2 (rdata_set_regs_self st rMid (.inl (lo + hi)))
    have hs2Base : s2.regs rBase = .inl base := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ (hne rBase rMid (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rBase rMid (by simp) (by simp)), hBase_st]
    have hs2Mid : s2.regs rMid = .inl mid := rdata_set_regs_self _ _ _
    have hs3 : RExecWithin r (rNatAdd rVal rBase rMid) s2 s3 1 := exec_rNatAdd hs2Base hs2Mid
    have hs4 : RExecWithin r (rLoad rVal rVal) s3 s4 1 := by
      have hm : s3.mem (base + mid) = .inr (arr mid) := by
        dsimp [s3, s2, s1]; rw [hmem_st]; exact hMem mid hmid_len
      simpa [s4, hm] using exec_rLoad (d := rVal) (a := rVal) (x := s3) (rdata_set_regs_self _ _ _)
    have hs4Val : s4.regs rVal = .inr (arr mid) := rdata_set_regs_self _ _ _
    have hs4Key : s4.regs rKey = .inr key := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ (hne rKey rVal (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rKey rVal (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rKey rMid (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rKey rMid (by simp) (by simp)), hKey_st]
    have hs4Mid : s4.regs rMid = .inl mid := by
      dsimp [s4, s3]
      rw [rdata_set_regs_of_ne _ hMidVal, rdata_set_regs_of_ne _ hMidVal, hs2Mid]
    have hs4One : s4.regs rOne = .inl 1 := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hValOne.symm, rdata_set_regs_of_ne _ hValOne.symm,
        rdata_set_regs_of_ne _ hMidOne.symm, rdata_set_regs_of_ne _ hMidOne.symm, hone_st]
    have hs4Lo : s4.regs rLo = .inl lo := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hLoVal, rdata_set_regs_of_ne _ hLoVal,
        rdata_set_regs_of_ne _ hLoMid, rdata_set_regs_of_ne _ hLoMid, hlo_st]
    have hs4Hi : s4.regs rHi = .inl hi := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hHiVal, rdata_set_regs_of_ne _ hHiVal,
        rdata_set_regs_of_ne _ hHiMid, rdata_set_regs_of_ne _ hHiMid, hhi_st]
    have hs4Frame : ∀ reg : Fin r, reg ∉ ([rLo, rHi, rMid, rVal, rOne] : List (Fin r)) →
        s4.regs reg = x.regs reg := by
      intro reg hreg
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hreg.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.1,
        rdata_set_regs_of_ne _ hreg.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.1]
      exact hframe_st reg (by simp [hreg])
    have hlog_drop : ∀ d' : ℕ, 2 * d' ≤ hi - lo →
        (if 0 < d' then Nat.log 2 d' + 1 else 0) < Nat.log 2 (hi - lo) + 1 := by
      intro d' hd'
      split_ifs with hd0
      · have h1 : 2 ^ (Nat.log 2 d' + 1) = 2 * 2 ^ Nat.log 2 d' := by rw [pow_succ, Nat.mul_comm]
        have h2 : 2 ^ Nat.log 2 d' ≤ d' := Nat.pow_log_le_self 2 (by omega)
        have h3 : 2 ^ (Nat.log 2 d' + 1) ≤ hi - lo := by omega
        have h4 : Nat.log 2 d' + 1 ≤ Nat.log 2 (hi - lo) :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h3
        omega
      · omega
    -- Case split on the comparison test.
    by_cases hcond :
        (realRAMIS r).Holds (if strict then tRealLe rVal rKey else tRealLt rVal rKey) s4
    · have hcond_arr : if strict then arr mid ≤ key else arr mid < key := by
        cases strict with
        | true => exact (holds_tRealLe hs4Val hs4Key).mp hcond
        | false => exact (holds_tRealLt hs4Val hs4Key).mp hcond
      let s5 := s4.set rLo (.inl (mid + 1))
      have hbr : RExecWithin r
          (.branch (if strict then tRealLe rVal rKey else tRealLt rVal rKey)
            (rNatAdd rLo rMid rOne) (rCopy rHi rMid)) s4 s5 4 :=
        (Cslib.Program.ExecWithin.branch_pos hcond (exec_rNatAdd hs4Mid hs4One)).mono (by omega)
      refine ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hbr)))).mono (by omega), ?_, ?_⟩
      · refine ⟨hmem_st, fun reg hreg ↦ ?_, ?_, mid + 1, hi, rdata_set_regs_self _ _ _, ?_,
          by omega, hhi_len, ?_, hright⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
          rw [rdata_set_regs_of_ne _ hreg.1]
          exact hs4Frame reg (by simp [hreg])
        · rw [rdata_set_regs_of_ne _ hLoOne.symm, hs4One]
        · rw [rdata_set_regs_of_ne _ hLoHi.symm, hs4Hi]
        · intro i hi'
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt' | rfl
          · have hmono' := hMono i mid hlt' hmid_len
            cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond_arr ⊢ <;> linarith
          · exact hcond_arr
      · have hs5Lo : s5.regs rLo = .inl (mid + 1) := rdata_set_regs_self _ _ _
        have hs5Hi : s5.regs rHi = .inl hi := by rw [rdata_set_regs_of_ne _ hLoHi.symm, hs4Hi]
        dsimp [μ]; rw [hlo_st, hhi_st, hs5Lo, hs5Hi]; dsimp only
        rw [ite_eq_left hlt]
        have hdrop := hlog_drop (hi - (mid + 1)) (by omega)
        by_cases hlt2 : mid + 1 < hi
        · rw [ite_eq_left hlt2]; simpa [show 0 < hi - (mid + 1) by omega] using hdrop
        · rw [ite_eq_right hlt2]; omega
    · have hcond_arr : if strict then key < arr mid else key ≤ arr mid := by
        cases strict with
        | true =>
          simp only [↓reduceIte] at hcond ⊢
          exact not_le.mp ((holds_tRealLe hs4Val hs4Key).not.mp hcond)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcond ⊢
          exact not_lt.mp ((holds_tRealLt hs4Val hs4Key).not.mp hcond)
      let s5 := s4.set rHi (.inl mid)
      have hbr : RExecWithin r
          (.branch (if strict then tRealLe rVal rKey else tRealLt rVal rKey)
            (rNatAdd rLo rMid rOne) (rCopy rHi rMid)) s4 s5 4 := by
        have hcp : RExecWithin r (rCopy rHi rMid) s4 s5 1 := by
          simpa [s5, hs4Mid] using exec_rCopy rHi rMid s4
        exact (Cslib.Program.ExecWithin.branch_neg hcond hcp).mono (by omega)
      refine ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hbr)))).mono (by omega), ?_, ?_⟩
      · refine ⟨hmem_st, fun reg hreg ↦ ?_, ?_, lo, mid, ?_, rdata_set_regs_self _ _ _,
          hmid_ge, le_of_lt hmid_len, hleft, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
          rw [rdata_set_regs_of_ne _ hreg.2.1]
          exact hs4Frame reg (by simp [hreg])
        · rw [rdata_set_regs_of_ne _ hHiOne.symm, hs4One]
        · rw [rdata_set_regs_of_ne _ hLoHi, hs4Lo]
        · intro i hi' hilen
          rcases eq_or_lt_of_le hi' with rfl | hlt'
          · exact hcond_arr
          · have hmono' := hMono mid i hlt' hilen
            cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcond_arr ⊢ <;> linarith
      · have hs5Lo : s5.regs rLo = .inl lo := by rw [rdata_set_regs_of_ne _ hLoHi, hs4Lo]
        have hs5Hi : s5.regs rHi = .inl mid := rdata_set_regs_self _ _ _
        dsimp [μ]; rw [hlo_st, hhi_st, hs5Lo, hs5Hi]; dsimp only
        rw [ite_eq_left hlt]
        have hdrop := hlog_drop (mid - lo) (by omega)
        by_cases hlt2 : lo < mid
        · rw [ite_eq_left hlt2]; simpa [show 0 < mid - lo by omega] using hdrop
        · rw [ite_eq_right hlt2]; omega
  obtain ⟨y, hloop, hPy, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPx₃
  rcases hPy with ⟨hmem_y, hframe_y, _, lo, hi, hlo_y, hhi_y, hle, hhi_len, hleft, hright⟩
  have hnotlt : ¬ lo < hi := fun h ↦ hExit ((holds_tNatLt hlo_y hhi_y).mpr h)
  have hlo_eq : lo = hi := by omega
  subst hlo_eq
  refine ⟨y, lo, ?_, hmem_y, hframe_y, hlo_y, hhi_len, hleft, hright⟩
  have hcomb : RExecWithin r (binSearchCode strict rBase rLen rKey rLo rHi rMid rVal rOne) x y
      (3 + (μ x₃ * (8 + 2) + 2)) := by
    dsimp [binSearchCode]
    have h1 := exec_rConstNat rLo 0 x
    have h2 := exec_rCopy rHi rLen x₁
    have h3 := exec_rConstNat rOne 1 x₂
    exact (h1.seq (h2.seq (h3.seq hloop))).mono (by omega)
  exact hcomb.mono (by nlinarith)

/-! ### `O(d)`-step squared Euclidean distance and `L∞` distance between stored points -/

/-- Structured program computing `∑_{c < d} (p c - q c)^2 = dist p q ^ 2` for two `d`-dimensional
points stored consecutively at `mem[addrP .. addrP + d)` and `mem[addrQ .. addrQ + d)`.
Inputs: `rP = inl addrP`, `rQ = inl addrQ`.
Output: `rAcc = inr (dist p q ^ 2)`. Preserves memory and all non-scratch registers. -/
def sqDistCode {r : ℕ} (d : ℕ)
    (rP rQ rAcc rIdx rLim rOne rA rB rT : Fin r) : RCode r :=
  .seq (rConstInt rAcc 0)
  (.seq (rConstNat rIdx 0)
  (.seq (rConstNat rLim d)
  (.seq (rConstNat rOne 1)
  (.loop (tNatLt rIdx rLim)
    (.seq (rNatAdd rA rP rIdx)
    (.seq (rLoad rA rA)
    (.seq (rNatAdd rB rQ rIdx)
    (.seq (rLoad rB rB)
    (.seq (rRealSub rT rA rB)
    (.seq (rRealMul rT rT rT)
    (.seq (rRealAdd rAcc rAcc rT)
          (rNatAdd rIdx rIdx rOne))))))))))))

theorem exec_sqDistCode {r : ℕ} (d : ℕ)
    {rP rQ rAcc rIdx rLim rOne rA rB rT : Fin r}
    (hDistinct : ([rP, rQ, rAcc, rIdx, rLim, rOne, rA, rB, rT] : List (Fin r)).Nodup)
    {x : RData r} {addrP addrQ : ℕ} {p q : Point d}
    (hP : x.regs rP = .inl addrP)
    (hQ : x.regs rQ = .inl addrQ)
    (hMemP : ∀ c : Fin d, x.mem (addrP + c.val) = .inr (p c))
    (hMemQ : ∀ c : Fin d, x.mem (addrQ + c.val) = .inr (q c)) :
    ∃ y : RData r,
      RExecWithin r (sqDistCode d rP rQ rAcc rIdx rLim rOne rA rB rT) x y (10 * d + 6) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rAcc, rIdx, rLim, rOne, rA, rB, rT] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rAcc = .inr (dist p q ^ 2) := by
  have hne : ∀ (a b : Fin r), a ∈ ([rP, rQ] : List (Fin r)) →
      b ∈ ([rAcc, rIdx, rLim, rOne, rA, rB, rT] : List (Fin r)) → a ≠ b := by
    intro a b ha hb heq; subst heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hDistinct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hS : ([rAcc, rIdx, rLim, rOne, rA, rB, rT] : List (Fin r)).Nodup := hDistinct.tail.tail
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hS
  -- Extract pairwise inequalities among the 7 scratch registers cleanly.
  have hAccIdx : rAcc ≠ rIdx := hS.1.1
  have hAccLim : rAcc ≠ rLim := hS.1.2.1
  have hAccOne : rAcc ≠ rOne := hS.1.2.2.1
  have hAccA : rAcc ≠ rA := hS.1.2.2.2.1
  have hAccB : rAcc ≠ rB := hS.1.2.2.2.2.1
  have hAccT : rAcc ≠ rT := hS.1.2.2.2.2.2
  have hIdxLim : rIdx ≠ rLim := hS.2.1.1
  have hIdxOne : rIdx ≠ rOne := hS.2.1.2.1
  have hIdxA : rIdx ≠ rA := hS.2.1.2.2.1
  have hIdxB : rIdx ≠ rB := hS.2.1.2.2.2.1
  have hIdxT : rIdx ≠ rT := hS.2.1.2.2.2.2
  have hLimOne : rLim ≠ rOne := hS.2.2.1.1
  have hLimA : rLim ≠ rA := hS.2.2.1.2.1
  have hLimB : rLim ≠ rB := hS.2.2.1.2.2.1
  have hLimT : rLim ≠ rT := hS.2.2.1.2.2.2
  have hOneA : rOne ≠ rA := hS.2.2.2.1.1
  have hOneB : rOne ≠ rB := hS.2.2.2.1.2.1
  have hOneT : rOne ≠ rT := hS.2.2.2.1.2.2
  have hAB : rA ≠ rB := hS.2.2.2.2.1.1
  have hAT : rA ≠ rT := hS.2.2.2.2.1.2
  have hBT : rB ≠ rT := hS.2.2.2.2.2.1
  let partSum (k : ℕ) : ℝ :=
    ∑ c ∈ (Finset.univ : Finset (Fin d)).filter (fun c : Fin d ↦ c.val < k), (p c - q c) ^ 2
  let P (st : RData r) : Prop :=
    st.mem = x.mem ∧
    (∀ reg : Fin r, reg ∉ ([rAcc, rIdx, rLim, rOne, rA, rB, rT] : List (Fin r)) →
      st.regs reg = x.regs reg) ∧
    st.regs rLim = .inl d ∧ st.regs rOne = .inl 1 ∧
    ∃ k ≤ d, st.regs rIdx = .inl k ∧ st.regs rAcc = .inr (partSum k)
  let μ (st : RData r) : ℕ :=
    match st.regs rIdx with
    | .inl k => d - k
    | _ => 0
  let x1 := x.set rAcc (.inr 0)
  let x2 := x1.set rIdx (.inl 0)
  let x3 := x2.set rLim (.inl d)
  let x4 := x3.set rOne (.inl 1)
  have hPx4 : P x4 := by
    refine ⟨rfl, fun reg hreg ↦ ?_, ?_, rdata_set_regs_self _ _ _, 0, Nat.zero_le d, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [x4, x3, x2, x1]
      rw [rdata_set_regs_of_ne _ hreg.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.1,
        rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.1]
    · dsimp [x4, x3]; rw [rdata_set_regs_of_ne _ hLimOne, rdata_set_regs_self]
    · dsimp [x4, x3, x2]
      rw [rdata_set_regs_of_ne _ hIdxOne, rdata_set_regs_of_ne _ hIdxLim, rdata_set_regs_self]
    · dsimp [x4, x3, x2, x1, partSum]
      rw [rdata_set_regs_of_ne _ hAccOne, rdata_set_regs_of_ne _ hAccLim,
        rdata_set_regs_of_ne _ hAccIdx, rdata_set_regs_self]
      simp
  have hμx4 : μ x4 = d := by
    have hidx : x4.regs rIdx = .inl 0 := by
      dsimp [x4, x3, x2]
      rw [rdata_set_regs_of_ne _ hIdxOne, rdata_set_regs_of_ne _ hIdxLim, rdata_set_regs_self]
    simp [μ, hidx]
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rIdx rLim) st →
      ∃ st', RExecWithin r
        (.seq (rNatAdd rA rP rIdx)
        (.seq (rLoad rA rA)
        (.seq (rNatAdd rB rQ rIdx)
        (.seq (rLoad rB rB)
        (.seq (rRealSub rT rA rB)
        (.seq (rRealMul rT rT rT)
        (.seq (rRealAdd rAcc rAcc rT)
              (rNatAdd rIdx rIdx rOne)))))))) st st' 8 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hmem_st, hframe_st, hlim_st, hone_st, k, hkd, hidx_st, hacc_st⟩ htest
    have hklt : k < d := (holds_tNatLt hidx_st hlim_st).mp htest
    let ck : Fin d := ⟨k, hklt⟩
    have hP_st : st.regs rP = .inl addrP := by
      rw [hframe_st rP (fun h ↦ hne rP rP (by simp) h rfl), hP]
    have hQ_st : st.regs rQ = .inl addrQ := by
      rw [hframe_st rQ (fun h ↦ hne rQ rQ (by simp) h rfl), hQ]
    let s1 := st.set rA (.inl (addrP + k))
    let s2 := s1.set rA (.inr (p ck))
    let s3 := s2.set rB (.inl (addrQ + k))
    let s4 := s3.set rB (.inr (q ck))
    let s5 := s4.set rT (.inr (p ck - q ck))
    let s6 := s5.set rT (.inr ((p ck - q ck) * (p ck - q ck)))
    let s7 := s6.set rAcc (.inr (partSum k + (p ck - q ck) * (p ck - q ck)))
    let s8 := s7.set rIdx (.inl (k + 1))
    have e1 : RExecWithin r (rNatAdd rA rP rIdx) st s1 1 := exec_rNatAdd hP_st hidx_st
    have e2 : RExecWithin r (rLoad rA rA) s1 s2 1 := by
      have hm : s1.mem (addrP + k) = .inr (p ck) := by
        dsimp [s1]; rw [hmem_st]; exact hMemP ck
      simpa [s2, hm] using exec_rLoad (d := rA) (a := rA) (x := s1) (rdata_set_regs_self _ _ _)
    have hs2Q : s2.regs rQ = .inl addrQ := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ (hne rQ rA (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rQ rA (by simp) (by simp)), hQ_st]
    have hs2Idx : s2.regs rIdx = .inl k := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ hIdxA, rdata_set_regs_of_ne _ hIdxA, hidx_st]
    have e3 : RExecWithin r (rNatAdd rB rQ rIdx) s2 s3 1 := exec_rNatAdd hs2Q hs2Idx
    have e4 : RExecWithin r (rLoad rB rB) s3 s4 1 := by
      have hm : s3.mem (addrQ + k) = .inr (q ck) := by
        dsimp [s3, s2, s1]; rw [hmem_st]; exact hMemQ ck
      simpa [s4, hm] using exec_rLoad (d := rB) (a := rB) (x := s3) (rdata_set_regs_self _ _ _)
    have hs4A : s4.regs rA = .inr (p ck) := by
      dsimp [s4, s3]
      rw [rdata_set_regs_of_ne _ hAB, rdata_set_regs_of_ne _ hAB, rdata_set_regs_self]
    have hs4B : s4.regs rB = .inr (q ck) := rdata_set_regs_self _ _ _
    have e5 : RExecWithin r (rRealSub rT rA rB) s4 s5 1 := exec_rRealSub hs4A hs4B
    have e6 : RExecWithin r (rRealMul rT rT rT) s5 s6 1 :=
      exec_rRealMul (rdata_set_regs_self _ _ _) (rdata_set_regs_self _ _ _)
    have hs6Acc : s6.regs rAcc = .inr (partSum k) := by
      dsimp [s6, s5, s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hAccT, rdata_set_regs_of_ne _ hAccT,
        rdata_set_regs_of_ne _ hAccB, rdata_set_regs_of_ne _ hAccB,
        rdata_set_regs_of_ne _ hAccA, rdata_set_regs_of_ne _ hAccA, hacc_st]
    have e7 : RExecWithin r (rRealAdd rAcc rAcc rT) s6 s7 1 :=
      exec_rRealAdd hs6Acc (rdata_set_regs_self _ _ _)
    have hs7Idx : s7.regs rIdx = .inl k := by
      dsimp [s7, s6, s5, s4, s3]
      rw [rdata_set_regs_of_ne _ hAccIdx.symm, rdata_set_regs_of_ne _ hIdxT,
        rdata_set_regs_of_ne _ hIdxT, rdata_set_regs_of_ne _ hIdxB,
        rdata_set_regs_of_ne _ hIdxB, hs2Idx]
    have hs7One : s7.regs rOne = .inl 1 := by
      dsimp [s7, s6, s5, s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hAccOne.symm, rdata_set_regs_of_ne _ hOneT,
        rdata_set_regs_of_ne _ hOneT, rdata_set_regs_of_ne _ hOneB,
        rdata_set_regs_of_ne _ hOneB, rdata_set_regs_of_ne _ hOneA,
        rdata_set_regs_of_ne _ hOneA, hone_st]
    have e8 : RExecWithin r (rNatAdd rIdx rIdx rOne) s7 s8 1 := exec_rNatAdd hs7Idx hs7One
    have hps_step : partSum (k + 1) = partSum k + (p ck - q ck) * (p ck - q ck) := by
      dsimp [partSum]
      have hset : ((Finset.univ : Finset (Fin d)).filter fun c : Fin d ↦ c.val < k + 1) =
          insert ck ((Finset.univ : Finset (Fin d)).filter fun c : Fin d ↦ c.val < k) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ck]
        omega
      rw [hset, Finset.sum_insert (by simp [ck]), sq, add_comm]
    refine ⟨s8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))).mono (by omega),
      ?_, ?_⟩
    · refine ⟨hmem_st, fun reg hreg ↦ ?_, ?_, ?_, k + 1, hklt, rdata_set_regs_self _ _ _, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.1,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.1,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.1]
        exact hframe_st reg (by simp [hreg])
      · dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hIdxLim.symm, rdata_set_regs_of_ne _ hAccLim.symm,
          rdata_set_regs_of_ne _ hLimT, rdata_set_regs_of_ne _ hLimT,
          rdata_set_regs_of_ne _ hLimB, rdata_set_regs_of_ne _ hLimB,
          rdata_set_regs_of_ne _ hLimA, rdata_set_regs_of_ne _ hLimA, hlim_st]
      · dsimp [s8]; rw [rdata_set_regs_of_ne _ hIdxOne.symm, hs7One]
      · dsimp [s8, s7]
        rw [rdata_set_regs_of_ne _ hAccIdx, rdata_set_regs_self, ← hps_step]
    · simp only [μ, hidx_st, s8, rdata_set_regs_self]; omega
  obtain ⟨y, hloop, hPy, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPx4
  rcases hPy with ⟨hmem_y, hframe_y, hlim_y, _, k, hkd, hidx_y, hacc_y⟩
  have hnotlt : ¬ k < d := fun h ↦ hExit ((holds_tNatLt hidx_y hlim_y).mpr h)
  have hkeq : k = d := by omega
  subst k
  have hps_eq : partSum d = dist p q ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp [partSum]
    have huniv : ((Finset.univ : Finset (Fin d)).filter fun c : Fin d ↦ c.val < d) =
        Finset.univ := by
      ext c; simp
    rw [huniv]
    refine Finset.sum_congr rfl fun c _ ↦ by rw [Real.dist_eq, sq_abs]
  rw [hps_eq] at hacc_y
  refine ⟨y, ?_, hmem_y, hframe_y, hacc_y⟩
  have hcomb : RExecWithin r (sqDistCode d rP rQ rAcc rIdx rLim rOne rA rB rT) x y
      (4 + (μ x4 * (8 + 2) + 2)) := by
    dsimp [sqDistCode]
    have e1 : RExecWithin r (rConstInt rAcc 0) x x1 1 := by simpa [x1] using exec_rConstInt rAcc 0 x
    have e2 := exec_rConstNat rIdx 0 x1
    have e3 := exec_rConstNat rLim d x2
    have e4 := exec_rConstNat rOne 1 x3
    refine (e1.seq (e2.seq (e3.seq (e4.seq hloop)))).mono ?_
    omega
  rw [hμx4] at hcomb
  exact hcomb.mono (by omega)

/-- Structured program computing the `L∞` distance `max_{c < d} |p c - q c|` multiplied by `d`,
producing `r = d * ‖p - q‖_∞` (so `‖p - q‖₂ ≤ r ≤ d * ‖p - q‖₂`) using only exact real
subtraction, multiplication, and comparisons (zero `sqrt`).
Inputs: `rP = inl addrP`, `rQ = inl addrQ`.
Output: `rAcc = inr (d * max_{c < d} |p c - q c|)`. -/
def dLinfDistCode {r : ℕ} (d : ℕ)
    (rP rQ rAcc rIdx rLim rOne rA rB rT rZeroR : Fin r) : RCode r :=
  .seq (rConstInt rAcc 0)
  (.seq (rConstInt rZeroR 0)
  (.seq (rConstNat rIdx 0)
  (.seq (rConstNat rLim d)
  (.seq (rConstNat rOne 1)
  (.seq (.loop (tNatLt rIdx rLim)
    (.seq (rNatAdd rA rP rIdx)
    (.seq (rLoad rA rA)
    (.seq (rNatAdd rB rQ rIdx)
    (.seq (rLoad rB rB)
    (.seq (rRealSub rT rA rB)
    (.seq (.branch (tRealLt rT rZeroR) (rRealSub rT rZeroR rT) .skip)
    (.seq (.branch (tRealLt rAcc rT) (rCopy rAcc rT) .skip)
          (rNatAdd rIdx rIdx rOne)))))))))
  (.seq (rConstInt rT (d : ℤ))
        (rRealMul rAcc rAcc rT)))))))

theorem exec_dLinfDistCode {r : ℕ} (d : ℕ)
    {rP rQ rAcc rIdx rLim rOne rA rB rT rZeroR : Fin r}
    (hDistinct : ([rP, rQ, rAcc, rIdx, rLim, rOne, rA, rB, rT, rZeroR] : List (Fin r)).Nodup)
    {x : RData r} {addrP addrQ : ℕ} {p q : Point d}
    (hP : x.regs rP = .inl addrP)
    (hQ : x.regs rQ = .inl addrQ)
    (hMemP : ∀ c : Fin d, x.mem (addrP + c.val) = .inr (p c))
    (hMemQ : ∀ c : Fin d, x.mem (addrQ + c.val) = .inr (q c)) :
    ∃ (y : RData r) (rad : ℝ),
      RExecWithin r (dLinfDistCode d rP rQ rAcc rIdx rLim rOne rA rB rT rZeroR) x y
        (14 * d + 9) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rAcc, rIdx, rLim, rOne, rA, rB, rT, rZeroR] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rAcc = .inr rad ∧
      dist p q ≤ rad ∧
      rad ≤ (d : ℝ) * dist p q := by
  have hne : ∀ (a b : Fin r), a ∈ ([rP, rQ] : List (Fin r)) →
      b ∈ ([rAcc, rIdx, rLim, rOne, rA, rB, rT, rZeroR] : List (Fin r)) → a ≠ b := by
    intro a b ha hb heq; subst heq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hDistinct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hS : ([rAcc, rIdx, rLim, rOne, rA, rB, rT, rZeroR] : List (Fin r)).Nodup :=
    hDistinct.tail.tail
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hS
  have hAccIdx : rAcc ≠ rIdx := hS.1.1
  have hAccLim : rAcc ≠ rLim := hS.1.2.1
  have hAccOne : rAcc ≠ rOne := hS.1.2.2.1
  have hAccA : rAcc ≠ rA := hS.1.2.2.2.1
  have hAccB : rAcc ≠ rB := hS.1.2.2.2.2.1
  have hAccT : rAcc ≠ rT := hS.1.2.2.2.2.2.1
  have hAccZ : rAcc ≠ rZeroR := hS.1.2.2.2.2.2.2
  have hIdxLim : rIdx ≠ rLim := hS.2.1.1
  have hIdxOne : rIdx ≠ rOne := hS.2.1.2.1
  have hIdxA : rIdx ≠ rA := hS.2.1.2.2.1
  have hIdxB : rIdx ≠ rB := hS.2.1.2.2.2.1
  have hIdxT : rIdx ≠ rT := hS.2.1.2.2.2.2.1
  have hIdxZ : rIdx ≠ rZeroR := hS.2.1.2.2.2.2.2
  have hLimOne : rLim ≠ rOne := hS.2.2.1.1
  have hLimA : rLim ≠ rA := hS.2.2.1.2.1
  have hLimB : rLim ≠ rB := hS.2.2.1.2.2.1
  have hLimT : rLim ≠ rT := hS.2.2.1.2.2.2.1
  have hLimZ : rLim ≠ rZeroR := hS.2.2.1.2.2.2.2
  have hOneA : rOne ≠ rA := hS.2.2.2.1.1
  have hOneB : rOne ≠ rB := hS.2.2.2.1.2.1
  have hOneT : rOne ≠ rT := hS.2.2.2.1.2.2.1
  have hOneZ : rOne ≠ rZeroR := hS.2.2.2.1.2.2.2
  have hAB : rA ≠ rB := hS.2.2.2.2.1.1
  have hAT : rA ≠ rT := hS.2.2.2.2.1.2.1
  have hAZ : rA ≠ rZeroR := hS.2.2.2.2.1.2.2
  have hBT : rB ≠ rT := hS.2.2.2.2.2.1.1
  have hBZ : rB ≠ rZeroR := hS.2.2.2.2.2.1.2
  have hTZ : rT ≠ rZeroR := hS.2.2.2.2.2.2.1
  let P (st : RData r) : Prop :=
    st.mem = x.mem ∧
    (∀ reg : Fin r, reg ∉ ([rAcc, rIdx, rLim, rOne, rA, rB, rT, rZeroR] : List (Fin r)) →
      st.regs reg = x.regs reg) ∧
    st.regs rLim = .inl d ∧ st.regs rOne = .inl 1 ∧ st.regs rZeroR = .inr 0 ∧
    ∃ (k : ℕ) (acc : ℝ), k ≤ d ∧ st.regs rIdx = .inl k ∧ st.regs rAcc = .inr acc ∧
      0 ≤ acc ∧ (∀ c : Fin d, c.val < k → |p c - q c| ≤ acc) ∧
      (acc = 0 ∨ ∃ c : Fin d, c.val < k ∧ acc = |p c - q c|)
  let μ (st : RData r) : ℕ :=
    match st.regs rIdx with
    | .inl k => d - k
    | _ => 0
  let x1 := x.set rAcc (.inr 0)
  let x2 := x1.set rZeroR (.inr 0)
  let x3 := x2.set rIdx (.inl 0)
  let x4 := x3.set rLim (.inl d)
  let x5 := x4.set rOne (.inl 1)
  have hPx5 : P x5 := by
    refine ⟨rfl, fun reg hreg ↦ ?_, ?_, rdata_set_regs_self _ _ _, ?_, 0, 0, Nat.zero_le d,
      ?_, ?_, le_rfl, fun _ h ↦ by omega, Or.inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [x5, x4, x3, x2, x1]
      rw [rdata_set_regs_of_ne _ hreg.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.1,
        rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2.2,
        rdata_set_regs_of_ne _ hreg.1]
    · dsimp [x5, x4]; rw [rdata_set_regs_of_ne _ hLimOne, rdata_set_regs_self]
    · dsimp [x5, x4, x3, x2]
      rw [rdata_set_regs_of_ne _ hOneZ.symm, rdata_set_regs_of_ne _ hLimZ.symm,
        rdata_set_regs_of_ne _ hIdxZ.symm, rdata_set_regs_self]
    · dsimp [x5, x4, x3]
      rw [rdata_set_regs_of_ne _ hIdxOne, rdata_set_regs_of_ne _ hIdxLim, rdata_set_regs_self]
    · dsimp [x5, x4, x3, x2, x1]
      rw [rdata_set_regs_of_ne _ hAccOne, rdata_set_regs_of_ne _ hAccLim,
        rdata_set_regs_of_ne _ hAccIdx, rdata_set_regs_of_ne _ hAccZ, rdata_set_regs_self]
  have hμx5 : μ x5 = d := by
    have hidx : x5.regs rIdx = .inl 0 := by
      dsimp [x5, x4, x3]
      rw [rdata_set_regs_of_ne _ hIdxOne, rdata_set_regs_of_ne _ hIdxLim, rdata_set_regs_self]
    simp [μ, hidx]
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatLt rIdx rLim) st →
      ∃ st', RExecWithin r
        (.seq (rNatAdd rA rP rIdx)
        (.seq (rLoad rA rA)
        (.seq (rNatAdd rB rQ rIdx)
        (.seq (rLoad rB rB)
        (.seq (rRealSub rT rA rB)
        (.seq (.branch (tRealLt rT rZeroR) (rRealSub rT rZeroR rT) .skip)
        (.seq (.branch (tRealLt rAcc rT) (rCopy rAcc rT) .skip)
              (rNatAdd rIdx rIdx rOne)))))))) st st' 12 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hmem_st, hframe_st, hlim_st, hone_st, hzero_st, k, acc, hkd, hidx_st, hacc_st,
      hacc0, hacc_ge, hacc_att⟩ htest
    have hklt : k < d := (holds_tNatLt hidx_st hlim_st).mp htest
    let ck : Fin d := ⟨k, hklt⟩
    have hP_st : st.regs rP = .inl addrP := by
      rw [hframe_st rP (fun h ↦ hne rP rP (by simp) h rfl), hP]
    have hQ_st : st.regs rQ = .inl addrQ := by
      rw [hframe_st rQ (fun h ↦ hne rQ rQ (by simp) h rfl), hQ]
    let s1 := st.set rA (.inl (addrP + k))
    let s2 := s1.set rA (.inr (p ck))
    let s3 := s2.set rB (.inl (addrQ + k))
    let s4 := s3.set rB (.inr (q ck))
    let s5 := s4.set rT (.inr (p ck - q ck))
    have e1 : RExecWithin r (rNatAdd rA rP rIdx) st s1 1 := exec_rNatAdd hP_st hidx_st
    have e2 : RExecWithin r (rLoad rA rA) s1 s2 1 := by
      have hm : s1.mem (addrP + k) = .inr (p ck) := by
        dsimp [s1]; rw [hmem_st]; exact hMemP ck
      simpa [s2, hm] using exec_rLoad (d := rA) (a := rA) (x := s1) (rdata_set_regs_self _ _ _)
    have hs2Q : s2.regs rQ = .inl addrQ := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ (hne rQ rA (by simp) (by simp)),
        rdata_set_regs_of_ne _ (hne rQ rA (by simp) (by simp)), hQ_st]
    have hs2Idx : s2.regs rIdx = .inl k := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ hIdxA, rdata_set_regs_of_ne _ hIdxA, hidx_st]
    have e3 : RExecWithin r (rNatAdd rB rQ rIdx) s2 s3 1 := exec_rNatAdd hs2Q hs2Idx
    have e4 : RExecWithin r (rLoad rB rB) s3 s4 1 := by
      have hm : s3.mem (addrQ + k) = .inr (q ck) := by
        dsimp [s3, s2, s1]; rw [hmem_st]; exact hMemQ ck
      simpa [s4, hm] using exec_rLoad (d := rB) (a := rB) (x := s3) (rdata_set_regs_self _ _ _)
    have hs4A : s4.regs rA = .inr (p ck) := by
      dsimp [s4, s3]
      rw [rdata_set_regs_of_ne _ hAB, rdata_set_regs_of_ne _ hAB, rdata_set_regs_self]
    have hs4B : s4.regs rB = .inr (q ck) := rdata_set_regs_self _ _ _
    have e5 : RExecWithin r (rRealSub rT rA rB) s4 s5 1 := exec_rRealSub hs4A hs4B
    have hs5T : s5.regs rT = .inr (p ck - q ck) := rdata_set_regs_self _ _ _
    have hs5Z : s5.regs rZeroR = .inr 0 := by
      dsimp [s5, s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hTZ.symm, rdata_set_regs_of_ne _ hBZ.symm,
        rdata_set_regs_of_ne _ hBZ.symm, rdata_set_regs_of_ne _ hAZ.symm,
        rdata_set_regs_of_ne _ hAZ.symm, hzero_st]
    -- Compute `|p ck - q ck|` in `rT` via branch on `rT < 0`.
    let s6 := s5.set rT (.inr |p ck - q ck|)
    have e6 : RExecWithin r
        (.branch (tRealLt rT rZeroR) (rRealSub rT rZeroR rT) .skip) s5 s6 3 := by
      by_cases hneg : p ck - q ck < 0
      · have hH : (realRAMIS r).Holds (tRealLt rT rZeroR) s5 :=
          (holds_tRealLt hs5T hs5Z).mpr hneg
        have hsub : RExecWithin r (rRealSub rT rZeroR rT) s5 s6 1 := by
          have habs : 0 - (p ck - q ck) = |p ck - q ck| := by rw [abs_of_neg hneg]; ring
          simpa [s6, habs] using exec_rRealSub hs5Z hs5T
        exact (Cslib.Program.ExecWithin.branch_pos hH hsub).mono (by omega)
      · have hH : ¬ (realRAMIS r).Holds (tRealLt rT rZeroR) s5 := by
          rw [holds_tRealLt hs5T hs5Z]; exact hneg
        have heq : s5 = s6 := by
          ext j
          · by_cases hj : j = rT
            · subst hj; simp [s6, hs5T, abs_of_nonneg (not_lt.mp hneg)]
            · simp [s6, hj]
          · rfl
        rw [← heq]
        exact (Cslib.Program.ExecWithin.branch_neg hH
          (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega)
    have hs6T : s6.regs rT = .inr |p ck - q ck| := rdata_set_regs_self _ _ _
    have hs6Acc : s6.regs rAcc = .inr acc := by
      dsimp [s6, s5, s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hAccT, rdata_set_regs_of_ne _ hAccT,
        rdata_set_regs_of_ne _ hAccB, rdata_set_regs_of_ne _ hAccB,
        rdata_set_regs_of_ne _ hAccA, rdata_set_regs_of_ne _ hAccA, hacc_st]
    -- Update `rAcc := max acc |p ck - q ck|` via branch on `rAcc < rT`.
    let acc' : ℝ := max acc |p ck - q ck|
    let s7 := s6.set rAcc (.inr acc')
    have e7 : RExecWithin r (.branch (tRealLt rAcc rT) (rCopy rAcc rT) .skip) s6 s7 3 := by
      by_cases hlt : acc < |p ck - q ck|
      · have hH : (realRAMIS r).Holds (tRealLt rAcc rT) s6 := (holds_tRealLt hs6Acc hs6T).mpr hlt
        have hcp : RExecWithin r (rCopy rAcc rT) s6 s7 1 := by
          simpa [s7, acc', max_eq_right (le_of_lt hlt), hs6T] using exec_rCopy rAcc rT s6
        exact (Cslib.Program.ExecWithin.branch_pos hH hcp).mono (by omega)
      · have hH : ¬ (realRAMIS r).Holds (tRealLt rAcc rT) s6 := by
          rw [holds_tRealLt hs6Acc hs6T]; exact hlt
        have heq : s6 = s7 := by
          ext j
          · by_cases hj : j = rAcc
            · subst hj; simp [s7, acc', max_eq_left (not_lt.mp hlt), hs6Acc]
            · simp [s7, hj]
          · rfl
        rw [← heq]
        exact (Cslib.Program.ExecWithin.branch_neg hH
          (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega)
    have hs7Idx : s7.regs rIdx = .inl k := by
      dsimp [s7, s6, s5, s4, s3]
      rw [rdata_set_regs_of_ne _ hAccIdx.symm, rdata_set_regs_of_ne _ hIdxT,
        rdata_set_regs_of_ne _ hIdxT, rdata_set_regs_of_ne _ hIdxB,
        rdata_set_regs_of_ne _ hIdxB, hs2Idx]
    have hs7One : s7.regs rOne = .inl 1 := by
      dsimp [s7, s6, s5, s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hAccOne.symm, rdata_set_regs_of_ne _ hOneT,
        rdata_set_regs_of_ne _ hOneT, rdata_set_regs_of_ne _ hOneB,
        rdata_set_regs_of_ne _ hOneB, rdata_set_regs_of_ne _ hOneA,
        rdata_set_regs_of_ne _ hOneA, hone_st]
    let s8 := s7.set rIdx (.inl (k + 1))
    have e8 : RExecWithin r (rNatAdd rIdx rIdx rOne) s7 s8 1 := exec_rNatAdd hs7Idx hs7One
    refine ⟨s8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))).mono (by omega),
      ?_, ?_⟩
    · refine ⟨hmem_st, fun reg hreg ↦ ?_, ?_, ?_, ?_, k + 1, acc', hklt,
        rdata_set_regs_self _ _ _, ?_, le_trans hacc0 (le_max_left _ _), ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.1,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2.1,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.1,
          rdata_set_regs_of_ne _ hreg.2.2.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.1]
        exact hframe_st reg (by simp [hreg])
      · dsimp [s8, s7, s6, s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hIdxLim.symm, rdata_set_regs_of_ne _ hAccLim.symm,
          rdata_set_regs_of_ne _ hLimT, rdata_set_regs_of_ne _ hLimT,
          rdata_set_regs_of_ne _ hLimB, rdata_set_regs_of_ne _ hLimB,
          rdata_set_regs_of_ne _ hLimA, rdata_set_regs_of_ne _ hLimA, hlim_st]
      · dsimp [s8]; rw [rdata_set_regs_of_ne _ hIdxOne.symm, hs7One]
      · dsimp [s8, s7, s6]
        rw [rdata_set_regs_of_ne _ hIdxZ.symm, rdata_set_regs_of_ne _ hAccZ.symm,
          rdata_set_regs_of_ne _ hTZ.symm, hs5Z]
      · dsimp [s8, s7]; rw [rdata_set_regs_of_ne _ hAccIdx, rdata_set_regs_self]
      · intro c hc
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hlt | heq
        · exact le_trans (hacc_ge c hlt) (le_max_left _ _)
        · have : c = ck := Fin.ext heq; subst this; exact le_max_right _ _
      · rcases le_total acc |p ck - q ck| with hle | hle
        · exact Or.inr ⟨ck, by simp [ck], max_eq_right hle⟩
        · rcases hacc_att with rfl | ⟨c, hc, hceq⟩
          · exact Or.inl (max_eq_left hle)
          · exact Or.inr ⟨c, Nat.lt_succ_of_lt hc, (max_eq_left hle).trans hceq⟩
    · simp only [μ, hidx_st, s8, rdata_set_regs_self]; omega
  obtain ⟨y0, hloop, hPy0, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPx5
  rcases hPy0 with ⟨hmem_y0, hframe_y0, hlim_y0, _, _, k, acc, hkd, hidx_y0, hacc_y0,
    hacc0, hacc_ge, hacc_att⟩
  have hnotlt : ¬ k < d := fun h ↦ hExit ((holds_tNatLt hidx_y0 hlim_y0).mpr h)
  have hkeq : k = d := by omega
  subst k
  let y1 := y0.set rT (.inr (d : ℝ))
  let y2 := y1.set rAcc (.inr (acc * (d : ℝ)))
  have e_const : RExecWithin r (rConstInt rT (d : ℤ)) y0 y1 1 := by
    simpa [y1] using exec_rConstInt rT (d : ℤ) y0
  have hy1Acc : y1.regs rAcc = .inr acc := by
    dsimp [y1]; rw [rdata_set_regs_of_ne _ hAccT, hacc_y0]
  have e_mul : RExecWithin r (rRealMul rAcc rAcc rT) y1 y2 1 :=
    exec_rRealMul hy1Acc (rdata_set_regs_self _ _ _)
  have hdist_le : dist p q ≤ acc * (d : ℝ) := by
    rw [EuclideanSpace.dist_eq]
    have hsum_le : ∑ c : Fin d, dist (p c) (q c) ^ 2 ≤ (d : ℝ) * acc ^ 2 := by
      calc ∑ c : Fin d, dist (p c) (q c) ^ 2
          ≤ ∑ _c : Fin d, acc ^ 2 := Finset.sum_le_sum fun c _ ↦ by
            rw [Real.dist_eq]
            exact pow_le_pow_left₀ (abs_nonneg _) (hacc_ge c c.isLt) 2
        _ = (d : ℝ) * acc ^ 2 := by simp
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      cases d with
      | zero => simp
      | succ d' =>
        have : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d'
        nlinarith
    have hsq : ∑ c : Fin d, dist (p c) (q c) ^ 2 ≤ (acc * (d : ℝ)) ^ 2 := by
      have : (d : ℝ) * acc ^ 2 ≤ (acc * (d : ℝ)) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg acc]
      linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have hrad_le : acc * (d : ℝ) ≤ (d : ℝ) * dist p q := by
    have hacc_le : acc ≤ dist p q := by
      rcases hacc_att with rfl | ⟨c, _, rfl⟩
      · exact dist_nonneg
      · rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq (abs_nonneg _)]
        apply Real.sqrt_le_sqrt
        have hterm : |p c - q c| ^ 2 = dist (p c) (q c) ^ 2 := by rw [Real.dist_eq, sq_abs]
        rw [hterm]
        exact Finset.single_le_sum (f := fun i : Fin d ↦ dist (p i) (q i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨y2, acc * (d : ℝ), ?_, hmem_y0, fun reg hreg ↦ ?_, rdata_set_regs_self _ _ _,
    hdist_le, hrad_le⟩
  · have hcomb : RExecWithin r (dLinfDistCode d rP rQ rAcc rIdx rLim rOne rA rB rT rZeroR) x y2
        (5 + (μ x5 * (12 + 2) + 2) + 2) := by
      dsimp [dLinfDistCode]
      have e1 : RExecWithin r (rConstInt rAcc 0) x x1 1 := by
        simpa [x1] using exec_rConstInt rAcc 0 x
      have e2 : RExecWithin r (rConstInt rZeroR 0) x1 x2 1 := by
        simpa [x2] using exec_rConstInt rZeroR 0 x1
      have e3 := exec_rConstNat rIdx 0 x2
      have e4 := exec_rConstNat rLim d x3
      have e5 := exec_rConstNat rOne 1 x4
      refine (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (hloop.seq (e_const.seq e_mul))))))).mono ?_
      omega
    rw [hμx5] at hcomb
    exact hcomb.mono (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    dsimp [y2, y1]
    rw [rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.2.2.2.2.2.2.1]
    exact hframe_y0 reg (by simp [hreg])

end Papers.arxiv_2502_17600
