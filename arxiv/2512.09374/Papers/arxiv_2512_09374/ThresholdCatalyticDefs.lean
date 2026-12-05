module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ThresholdGroupShift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace-Uniform `TC¹` in Catalytic Logspace (`UniformTC1 ⊆ CLP ⊆ CL`)

Compiles the 8-step reversible group-shift algorithm of `ThresholdGroupShift` into an oracle-free
`CatalyticOracleQueryMachine` using a base-4 call stack of depth `O(log n)` (`4 ^ d = poly(n)`
calls) and `O(log n)` workspace, proving `UniformTC1 ⊆ CLP` and `UniformTC1 ⊆ CL`
(Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014; Section 2 / `prelims.tex:73-75`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Extra `ComputableInSpace` Arithmetic Combinators (`2^b` and `testBit`) -/

section BitArith

open Turing.MultiTapeTM.ComputableInSpace

/-- `2 ^ b` is `ComputableInSpace` whenever `b` is bounded by the space budget `Bs`. -/
theorem budget_twoPow {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {b : α → ℕ} (hb : ComputableInSpace b encIn encNat Bs) (hbB : b ≼ Bs) :
    ComputableInSpace (fun x => 2 ^ b x) encIn encNat Bs := by
  have hdbl : ComputableInSpace (fun m : ℕ => 2 * m) encNat encNat
      (fun m => (encNat m).length) :=
    budget_natMul (budget_const 2) (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
  have hB : (fun x => b x + 2) ≼ Bs := by
    obtain ⟨c, hc⟩ := hbB
    exact ⟨c + 2, fun x => by have := hc x; dsimp only; nlinarith⟩
  have hiter : ComputableInSpace (fun x => (fun m => 2 * m)^[b x] 1) encIn encNat Bs :=
    budget_iterate hb (budget_const 1) hdbl (fun x k hk => by
      have heq : (fun m => 2 * m)^[k] 1 = 2 ^ k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), pow_succ']
      rw [heq]
      have hlt : 2 ^ k < 2 ^ (b x + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      exact length_encNat_le_of_lt_two_pow hlt) hB
  refine hiter.of_enc_eq fun x => ?_
  have heq : (fun m => 2 * m)^[b x] 1 = 2 ^ b x := by
    induction b x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']
  exact congrArg encNat heq.symm

/-- `Nat.testBit v k` is `ComputableInSpace` when `k ≼ Bs`. -/
theorem budget_testBit {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {v k : α → ℕ} (hv : ComputableInSpace v encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) (hkB : k ≼ Bs) :
    ComputableInSpace (fun x => Nat.testBit (v x) (k x)) encIn encBool Bs := by
  have hp := budget_twoPow hk hkB
  have hd := budget_natDiv hv hp
  have hm := budget_natMod hd (budget_const 2)
  have heq := budget_natEq hm (budget_const 1)
  exact heq.of_enc_eq fun x => congrArg encBool Nat.testBit_eq_decide_div_mod_eq

end BitArith

/-! ### Base-4 Call-Stack Machine for `UniformTC1` -/

section CatalyticTC1Sim

/-- Finite-tuple state for the catalytic `UniformTC1` evaluator. -/
structure TCSt where
  /-- Top-level simulation stage of the catalytic `TC^1` evaluator. -/
  stage : Fin 6
  /-- Captured output bit of the evaluated circuit. -/
  outBit0 : Bool
  /-- Measured input length. -/
  n : ℕ
  /-- Current circuit layer depth on the recursion stack. -/
  curL : ℕ
  /-- Encoded bit-stack of recursive gate-evaluation frames. -/
  stack : ℕ
  /-- Active micro-phase of the catalytic gate-register shift. -/
  phase : Fin 5
  /-- Active gate index within the current layer. -/
  r : ℕ
  /-- Active child-wire or residue index. -/
  a : ℕ
  /-- Loop index over child gates or bit positions. -/
  j : ℕ
  /-- Fine-grained micro-step counter within a register update. -/
  micro : Fin 6
  /-- Bit index within a catalytic register word. -/
  bIdx : ℕ
  /-- Temporary sign or source register value. -/
  sVal : ℕ
  /-- Temporary target register or threshold value. -/
  tVal : ℕ
  /-- Running accumulator for catalytic register addition. -/
  acc : ℕ

private abbrev TCTup :=
  Fin 6 × Bool × ℕ × ℕ × ℕ × Fin 5 × ℕ × ℕ × ℕ × Fin 6 × ℕ × ℕ × ℕ × ℕ

private def tcToTup (s : TCSt) : TCTup :=
  (s.stage, s.outBit0, s.n, s.curL, s.stack, s.phase, s.r, s.a, s.j, s.micro, s.bIdx,
    s.sVal, s.tVal, s.acc)

private def encTCTup : TCTup ↪ List Bool :=
  encPair (encFinNat (n := 6)) (encPair encBool (encPair encNat (encPair encNat
    (encPair encNat (encPair (encFinNat (n := 5)) (encPair encNat (encPair encNat
      (encPair encNat (encPair (encFinNat (n := 6)) (encPair encNat (encPair encNat
        (encPair encNat encNat))))))))))))

/-- Binary encoding of `TCSt` for the catalytic `TC^1` machine. -/
def encTCSt : TCSt ↪ List Bool :=
  ⟨fun s => encTCTup (tcToTup s), fun a b h => by
    have ht := encTCTup.injective h
    rcases a with ⟨⟩; rcases b with ⟨⟩
    simp only [tcToTup, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
    rfl⟩

theorem length_encTCSt_eq (s : TCSt) :
    (encTCSt s).length =
      2 * (encFinNat s.stage).length + 2 * (encBool s.outBit0).length +
      2 * (encNat s.n).length + 2 * (encNat s.curL).length + 2 * (encNat s.stack).length +
      2 * (encFinNat s.phase).length + 2 * (encNat s.r).length + 2 * (encNat s.a).length +
      2 * (encNat s.j).length + 2 * (encFinNat s.micro).length + 2 * (encNat s.bIdx).length +
      2 * (encNat s.sVal).length + 2 * (encNat s.tVal).length + (encNat s.acc).length + 13 := by
  simp only [encTCSt, Function.Embedding.coeFn_mk, encTCTup, tcToTup, length_encPair]
  omega

/-- Family parameter helpers extracted from `F : UniformTC1Family`. -/
@[expose] def dOf (F : UniformTC1Family) (n : ℕ) : ℕ := (F.circ n).depth
/-- Circuit width `(F.circ n).width` for input length `n`. -/
@[expose] def wOf (F : UniformTC1Family) (n : ℕ) : ℕ := (F.circ n).width
/-- Circuit fan-in bound `(F.circ n).fanIn` for input length `n`. -/
@[expose] def fOf (F : UniformTC1Family) (n : ℕ) : ℕ := (F.circ n).fanInBound
/-- Output gate index `(F.circ n).out` for input length `n`. -/
@[expose] def outOf (F : UniformTC1Family) (n : ℕ) : ℕ := (F.circ n).outputGate.val
/-- Register bit-width `tcB (fOf F n)` for catalytic `TC^1` simulation. -/
@[expose] def bOf (F : UniformTC1Family) (n : ℕ) : ℕ := tcB (fOf F n)
/-- Register modulus `tcM (fOf F n)` for catalytic `TC^1` simulation. -/
@[expose] def mOf (F : UniformTC1Family) (n : ℕ) : ℕ := tcM (fOf F n)

/-- Wire weight of `(F.circ n)` at layer `ℓ` from `src` to `dst`. -/
@[expose] def wwOf (F : UniformTC1Family) (n ℓ dst src : ℕ) : ℕ :=
  if h : ℓ < dOf F n ∧ dst < wOf F n ∧ src < wOf F n then
    (F.circ n).wireWeight ⟨ℓ, h.1⟩ ⟨dst, h.2.1⟩ ⟨src, h.2.2⟩
  else 0

/-- Threshold comparison indicator for gate `r` at layer `ℓ` and index `a`. -/
@[expose] def gfOf (F : UniformTC1Family) (n ℓ r a : ℕ) : Bool :=
  if h : ℓ < dOf F n ∧ r < wOf F n then (F.circ n).gateFn ⟨ℓ, h.1⟩ ⟨r, h.2⟩ a else false

/-- Current catalytic add/subtract sign bit determined by `st`. -/
@[expose] def sgnOf (F : UniformTC1Family) (st : TCSt) : Bool :=
  if st.curL = dOf F st.n then decide (st.stage = 2) else decide ((st.stack % 4) % 2 = 0)

/-- Catalytic tape base address of the active destination register. -/
@[expose] def regDstAddr (F : UniformTC1Family) (st : TCSt) : ℕ :=
  let d := dOf F st.n
  let W := wOf F st.n
  let B := bOf F st.n
  let M := mOf F st.n
  if st.curL = 0 then
    if d = 0 then 0 else sAddr W M B 0 st.j
  else if st.phase = 0 ∨ st.phase = 2 then
    tAddr W M B (st.curL - 1) st.r ((M - st.sVal % M) % M)
  else if st.curL < d then
    sAddr W M B st.curL st.j
  else 0

/-- Signed increment magnitude applied to the active catalytic register. -/
@[expose] def regDelta (F : UniformTC1Family) (st : TCSt) : ℕ :=
  let d := dOf F st.n
  let M := mOf F st.n
  let sgn := sgnOf F st
  if st.curL = 0 then
    if d = 0 then addDelta sgn M 1 else addDelta sgn M (wwOf F st.n 0 st.j st.r)
  else if st.phase = 0 then 1
  else if st.phase = 2 then M - 1
  else
    let effSgn := if st.phase = 1 then sgn else !sgn
    if st.curL < d then addDelta effSgn M (wwOf F st.n st.curL st.j st.r * st.tVal)
    else addDelta effSgn M st.tVal

/-- Pop the recursion stack frame or enter halting stage at layer `0`. -/
@[expose] def popOrExit (F : UniformTC1Family) (st : TCSt) : TCSt :=
  if st.curL = dOf F st.n then
    if st.stage = 2 then
      ⟨3, st.outBit0, st.n, st.curL, st.stack, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    else
      ⟨5, st.outBit0, st.n, st.curL, st.stack, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else
    let q := st.stack % 4
    { st with
      curL := st.curL + 1, stack := st.stack / 4,
      phase := ⟨(q + 1) % 5, Nat.mod_lt _ (by omega)⟩,
      r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }

/-- Push a recursive child-gate evaluation frame for gate `q`. -/
@[expose] def pushCall (st : TCSt) (q : ℕ) : TCSt :=
  { st with
    curL := st.curL - 1, stack := st.stack * 4 + q, phase := 0,
    r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }

/-- Advance `TCSt` immediately after completing one catalytic register shift. -/
@[expose] def afterAddReg (F : UniformTC1Family) (st : TCSt) : TCSt :=
  let d := dOf F st.n
  let W := wOf F st.n
  if st.curL = 0 then
    if d = 0 then popOrExit F st
    else if st.j + 1 < W then { st with j := st.j + 1, micro := 3, bIdx := 0, acc := 0 }
    else { st with r := st.r + 1, j := 0, micro := 0, bIdx := 0, acc := 0 }
  else if st.phase = 0 ∨ st.phase = 2 then
    { st with r := st.r + 1, micro := 0, bIdx := 0, sVal := 0, acc := 0 }
  else if st.curL < d then
    if st.j + 1 < W then { st with j := st.j + 1, micro := 3, bIdx := 0, acc := 0 }
    else { st with a := st.a + 1, j := 0, micro := 5, bIdx := 0, tVal := 0, acc := 0 }
  else { st with a := st.a + 1, micro := 5, bIdx := 0, tVal := 0, acc := 0 }

/-- Oracle-free `CatalyticOracleQueryMachine` executing the reversible 8-step group-shift
evaluation of `F : UniformTC1Family`. Uses `st.bIdx % B` for bit powers so transitions run in
linear space even on arbitrary unreachable states. -/
@[expose] def tcMachine (F : UniformTC1Family) : CatalyticOracleQueryMachine TCSt where
  init := ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  action st :=
    let d := dOf F st.n
    let W := wOf F st.n
    let B := bOf F st.n
    let M := mOf F st.n
    if st.stage = 0 then .readInput st.n
    else if st.stage = 1 then .readCat 0
    else if st.stage = 3 then
      if st.micro = 0 then .readCat 0 else .emitBit st.outBit0
    else if st.stage = 5 then .nop
    else
      if st.micro = 0 then
        if st.curL = 0 then
          if d = 0 then .readInput (outOf F st.n)
          else if st.r < W then .readInput st.r else .nop
        else .nop
      else if st.micro = 1 then .readCat (sAddr W M B (st.curL - 1) st.r + st.bIdx)
      else if st.micro = 2 then
        .readCat (tAddr W M B (st.curL - 1) st.r ((st.a + M - st.sVal % M) % M) + st.bIdx)
      else if st.micro = 3 then .readCat (regDstAddr F st + st.bIdx)
      else if st.micro = 4 then
        .writeCat (regDstAddr F st + st.bIdx) (Nat.testBit st.acc (st.bIdx % B))
      else .nop
  next p :=
    let (st, rep) := p
    let d := dOf F st.n
    let W := wOf F st.n
    let B := bOf F st.n
    let M := mOf F st.n
    if st.stage = 0 then
      if rep.isSome then { st with n := st.n + 1 } else { st with stage := 1 }
    else if st.stage = 1 then
      { st with
        stage := 2, outBit0 := rep.getD false, curL := d, stack := 0, phase := 0,
        r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }
    else if st.stage = 3 then
      if st.micro = 0 then { st with micro := 1, outBit0 := xor st.outBit0 (rep.getD false) }
      else
        { st with
          stage := 4, curL := d, stack := 0, phase := 0, r := 0, a := 0, j := 0,
          micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }
    else if st.stage = 5 then st
    else
      if st.micro = 0 then
        if st.curL = 0 then
          if d = 0 then
            if rep = some true then { st with micro := 3, bIdx := 0, acc := 0 }
            else popOrExit F st
          else if st.r < W then
            if rep = some true then { st with j := 0, micro := 3, bIdx := 0, acc := 0 }
            else { st with r := st.r + 1 }
          else popOrExit F st
        else if st.phase = 4 then popOrExit F st
        else if st.r < W then { st with micro := 1, bIdx := 0, sVal := 0 }
        else pushCall st st.phase.val
      else if st.micro = 1 then
        let sVal' := st.sVal + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
        if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, sVal := sVal' }
        else if st.phase = 0 ∨ st.phase = 2 then
          { st with micro := 3, bIdx := 0, sVal := sVal', acc := 0 }
        else { st with a := 0, micro := 5, bIdx := 0, sVal := sVal' }
      else if st.micro = 2 then
        let tVal' := st.tVal + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
        if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, tVal := tVal' }
        else { st with j := 0, micro := 3, bIdx := 0, tVal := tVal', acc := 0 }
      else if st.micro = 3 then
        let acc' := st.acc + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
        if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, acc := acc' }
        else { st with micro := 4, bIdx := 0, acc := (acc' + regDelta F st) % M }
      else if st.micro = 4 then
        if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1 }
        else afterAddReg F st
      else
        if st.a < M then
          if gfOf F st.n (st.curL - 1) st.r st.a && decide (st.curL < d ∨ st.r = outOf F st.n) then
            { st with micro := 2, bIdx := 0, tVal := 0 }
          else { st with a := st.a + 1 }
        else { st with r := st.r + 1, a := 0, micro := 0, sVal := 0 }
  halted st := decide (st.stage = 5)

theorem tcMachine_isOracleFree (F : UniformTC1Family) (st : TCSt) :
    ((tcMachine F).action st).IsOracleFree := by
  dsimp only [tcMachine]
  split_ifs <;> trivial

theorem wwOf_eq (F : UniformTC1Family) (n ℓ dst src : ℕ) :
    wwOf F n ℓ dst src =
      if h : ℓ < dOf F n ∧ dst < wOf F n ∧ src < wOf F n then
        (F.circ n).wireWeight ⟨ℓ, h.1⟩ ⟨dst, h.2.1⟩ ⟨src, h.2.2⟩
      else 0 := rfl

theorem gfOf_eq (F : UniformTC1Family) (n ℓ r a : ℕ) :
    gfOf F n ℓ r a =
      if h : ℓ < dOf F n ∧ r < wOf F n then (F.circ n).gateFn ⟨ℓ, h.1⟩ ⟨r, h.2⟩ a
      else false := rfl

theorem sgnOf_eq (F : UniformTC1Family) (st : TCSt) :
    sgnOf F st =
      if st.curL = dOf F st.n then decide (st.stage = 2)
      else decide ((st.stack % 4) % 2 = 0) := rfl

theorem regDstAddr_eq (F : UniformTC1Family) (st : TCSt) :
    regDstAddr F st =
      let d := dOf F st.n; let W := wOf F st.n; let B := bOf F st.n; let M := mOf F st.n
      if st.curL = 0 then if d = 0 then 0 else sAddr W M B 0 st.j
      else if st.phase = 0 ∨ st.phase = 2 then
        tAddr W M B (st.curL - 1) st.r ((M - st.sVal % M) % M)
      else if st.curL < d then sAddr W M B st.curL st.j
      else 0 := rfl

theorem regDelta_eq (F : UniformTC1Family) (st : TCSt) :
    regDelta F st =
      let d := dOf F st.n; let M := mOf F st.n; let sgn := sgnOf F st
      if st.curL = 0 then
        if d = 0 then addDelta sgn M 1 else addDelta sgn M (wwOf F st.n 0 st.j st.r)
      else if st.phase = 0 then 1
      else if st.phase = 2 then M - 1
      else
        let effSgn := if st.phase = 1 then sgn else !sgn
        if st.curL < d then addDelta effSgn M (wwOf F st.n st.curL st.j st.r * st.tVal)
        else addDelta effSgn M st.tVal := rfl

theorem popOrExit_eq (F : UniformTC1Family) (st : TCSt) :
    popOrExit F st =
      if st.curL = dOf F st.n then
        if st.stage = 2 then ⟨3, st.outBit0, st.n, st.curL, st.stack, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
        else ⟨5, st.outBit0, st.n, st.curL, st.stack, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      else
        let q := st.stack % 4
        { st with
          curL := st.curL + 1, stack := st.stack / 4,
          phase := ⟨(q + 1) % 5, Nat.mod_lt _ (by omega)⟩,
          r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 } := rfl

theorem pushCall_eq (st : TCSt) (q : ℕ) :
    pushCall st q =
      { st with
        curL := st.curL - 1, stack := st.stack * 4 + q, phase := 0,
        r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 } := rfl

theorem afterAddReg_eq (F : UniformTC1Family) (st : TCSt) :
    afterAddReg F st =
      let d := dOf F st.n; let W := wOf F st.n
      if st.curL = 0 then
        if d = 0 then popOrExit F st
        else if st.j + 1 < W then { st with j := st.j + 1, micro := 3, bIdx := 0, acc := 0 }
        else { st with r := st.r + 1, j := 0, micro := 0, bIdx := 0, acc := 0 }
      else if st.phase = 0 ∨ st.phase = 2 then
        { st with r := st.r + 1, micro := 0, bIdx := 0, sVal := 0, acc := 0 }
      else if st.curL < d then
        if st.j + 1 < W then { st with j := st.j + 1, micro := 3, bIdx := 0, acc := 0 }
        else { st with a := st.a + 1, j := 0, micro := 5, bIdx := 0, tVal := 0, acc := 0 }
      else { st with a := st.a + 1, micro := 5, bIdx := 0, tVal := 0, acc := 0 } := rfl

theorem tcMachine_init (F : UniformTC1Family) :
    (tcMachine F).init = ⟨0, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

theorem tcMachine_halted (F : UniformTC1Family) (st : TCSt) :
    (tcMachine F).halted st = decide (st.stage = 5) := rfl

theorem tcMachine_action (F : UniformTC1Family) (st : TCSt) :
    (tcMachine F).action st =
      let d := dOf F st.n; let W := wOf F st.n; let B := bOf F st.n; let M := mOf F st.n
      if st.stage = 0 then .readInput st.n
      else if st.stage = 1 then .readCat 0
      else if st.stage = 3 then
        if st.micro = 0 then .readCat 0 else .emitBit st.outBit0
      else if st.stage = 5 then .nop
      else
        if st.micro = 0 then
          if st.curL = 0 then
            if d = 0 then .readInput (outOf F st.n)
            else if st.r < W then .readInput st.r else .nop
          else .nop
        else if st.micro = 1 then .readCat (sAddr W M B (st.curL - 1) st.r + st.bIdx)
        else if st.micro = 2 then
          .readCat (tAddr W M B (st.curL - 1) st.r ((st.a + M - st.sVal % M) % M) + st.bIdx)
        else if st.micro = 3 then .readCat (regDstAddr F st + st.bIdx)
        else if st.micro = 4 then
          .writeCat (regDstAddr F st + st.bIdx) (Nat.testBit st.acc (st.bIdx % B))
        else .nop := rfl

theorem tcMachine_next (F : UniformTC1Family) (p : TCSt × Option Bool) :
    (tcMachine F).next p =
      let (st, rep) := p
      let d := dOf F st.n; let W := wOf F st.n; let B := bOf F st.n; let M := mOf F st.n
      if st.stage = 0 then
        if rep.isSome then { st with n := st.n + 1 } else { st with stage := 1 }
      else if st.stage = 1 then
        { st with
          stage := 2, outBit0 := rep.getD false, curL := d, stack := 0, phase := 0,
          r := 0, a := 0, j := 0, micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }
      else if st.stage = 3 then
        if st.micro = 0 then { st with micro := 1, outBit0 := xor st.outBit0 (rep.getD false) }
        else
          { st with
            stage := 4, curL := d, stack := 0, phase := 0, r := 0, a := 0, j := 0,
            micro := 0, bIdx := 0, sVal := 0, tVal := 0, acc := 0 }
      else if st.stage = 5 then st
      else
        if st.micro = 0 then
          if st.curL = 0 then
            if d = 0 then
              if rep = some true then { st with micro := 3, bIdx := 0, acc := 0 }
              else popOrExit F st
            else if st.r < W then
              if rep = some true then { st with j := 0, micro := 3, bIdx := 0, acc := 0 }
              else { st with r := st.r + 1 }
            else popOrExit F st
          else if st.phase = 4 then popOrExit F st
          else if st.r < W then { st with micro := 1, bIdx := 0, sVal := 0 }
          else pushCall st st.phase.val
        else if st.micro = 1 then
          let sVal' := st.sVal + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
          if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, sVal := sVal' }
          else if st.phase = 0 ∨ st.phase = 2 then
            { st with micro := 3, bIdx := 0, sVal := sVal', acc := 0 }
          else { st with a := 0, micro := 5, bIdx := 0, sVal := sVal' }
        else if st.micro = 2 then
          let tVal' := st.tVal + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
          if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, tVal := tVal' }
          else { st with j := 0, micro := 3, bIdx := 0, tVal := tVal', acc := 0 }
        else if st.micro = 3 then
          let acc' := st.acc + (rep.getD false).toNat * 2 ^ (st.bIdx % B)
          if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1, acc := acc' }
          else { st with micro := 4, bIdx := 0, acc := (acc' + regDelta F st) % M }
        else if st.micro = 4 then
          if st.bIdx + 1 < B then { st with bIdx := st.bIdx + 1 } else afterAddReg F st
        else
          if st.a < M then
            if gfOf F st.n (st.curL - 1) st.r st.a &&
                decide (st.curL < d ∨ st.r = outOf F st.n) then
              { st with micro := 2, bIdx := 0, tVal := 0 }
            else { st with a := st.a + 1 }
          else { st with r := st.r + 1, a := 0, micro := 0, sVal := 0 } := rfl

/-! ### `ComputableInSpace` Certification of `tcMachine F` -/

private theorem budget_addDelta {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {sgn : α → Bool} {M d : α → ℕ}
    (hs : ComputableInSpace sgn encIn encBool Bs)
    (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x => addDelta (sgn x) (M x) (d x)) encIn encNat Bs := by
  have hmod := ComputableInSpace.budget_natMod hd hM
  have hsub := ComputableInSpace.budget_natMod (ComputableInSpace.budget_natSub hM hmod) hM
  exact (ComputableInSpace.budget_ite hs hmod hsub).of_enc_eq fun x => by
    dsimp only [addDelta_eq]

private theorem budget_tcParams {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (F : UniformTC1Family) {nFn : α → ℕ} (hn : ComputableInSpace nFn encIn encNat Bs) :
    ComputableInSpace (fun x => dOf F (nFn x)) encIn encNat Bs ∧
    ComputableInSpace (fun x => wOf F (nFn x)) encIn encNat Bs ∧
    ComputableInSpace (fun x => fOf F (nFn x)) encIn encNat Bs ∧
    ComputableInSpace (fun x => outOf F (nFn x)) encIn encNat Bs ∧
    ComputableInSpace (fun x => bOf F (nFn x)) encIn encNat Bs ∧
    ComputableInSpace (fun x => mOf F (nFn x)) encIn encNat Bs ∧
    ((fun x => bOf F (nFn x)) ≼ Bs) := by
  have hd := ComputableInSpace.budget_comp_linear F.depth_inSpace hn
  have hw := ComputableInSpace.budget_comp_linear F.width_inSpace hn
  have hf := ComputableInSpace.budget_comp_linear F.fanIn_inSpace hn
  have ho := ComputableInSpace.budget_comp_linear F.outGate_inSpace hn
  have hf1 := ComputableInSpace.budget_natSucc hf
  have hlog := ComputableInSpace.budget_natLog2 hf1
  have hb : ComputableInSpace (fun x => bOf F (nFn x)) encIn encNat Bs :=
    (ComputableInSpace.budget_natAdd hlog (ComputableInSpace.budget_const 2)).of_enc_eq
      fun _ => rfl
  have hbB : (fun x => bOf F (nFn x)) ≼ Bs := by
    obtain ⟨_, cF, _, hcF⟩ := hf1
    refine ⟨cF + 4, fun x => ?_⟩
    have h1 := log2_succ_le_length_encNat (fOf F (nFn x))
    have h2 := hcF x
    have h3 : Nat.log2 (fOf F (nFn x) + 1) ≤ Nat.log2 (fOf F (nFn x)) + 1 := by
      rcases Nat.eq_zero_or_pos (fOf F (nFn x)) with hz | hpos
      · simp [hz]
      · have hlt : fOf F (nFn x) < 2 ^ (Nat.log2 (fOf F (nFn x)) + 1) :=
          (Nat.log2_lt hpos.ne').mp (Nat.lt_succ_self _)
        have hlt2 : fOf F (nFn x) + 1 < 2 ^ (Nat.log2 (fOf F (nFn x)) + 2) := by
          have : 1 ≤ 2 ^ (Nat.log2 (fOf F (nFn x)) + 1) := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have := (Nat.log2_lt (show fOf F (nFn x) + 1 ≠ 0 by omega)).mpr hlt2
        omega
    dsimp only [bOf, fOf, tcB_eq] at h1 h3 ⊢
    nlinarith
  have hm : ComputableInSpace (fun x => mOf F (nFn x)) encIn encNat Bs :=
    (budget_twoPow hb hbB).of_enc_eq fun _ => rfl
  exact ⟨hd, hw, hf, ho, hb, hm, hbB⟩

private theorem budget_regDstAddr {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
    (F : UniformTC1Family) {st : α → TCSt} (hst : ComputableInSpace st encA encTCSt Bs) :
    ComputableInSpace (fun x => regDstAddr F (st x)) encA encNat Bs := by
  open Turing.MultiTapeTM.ComputableInSpace in
  have ht : ComputableInSpace (fun x => tcToTup (st x)) encA encTCTup Bs :=
    hst.of_enc_eq fun _ => rfl
  have r1 := snd' ht; have r2 := snd' r1; have hn := fst' r2; have r3 := snd' r2
  have hcurL := fst' r3; have r4 := snd' r3; have r5 := snd' r4; have hph := fst' r5
  have r6 := snd' r5; have hr := fst' r6; have r7 := snd' r6; have r8 := snd' r7
  have hj := fst' r8; have r9 := snd' r8; have r10 := snd' r9; have r11 := snd' r10
  have hsVal := fst' r11
  obtain ⟨hd, hw, _, _, hb, hm, _⟩ := budget_tcParams F hn
  have hsAddr0 : ComputableInSpace (fun x => sAddr (wOf F (st x).n) (mOf F (st x).n)
      (bOf F (st x).n) 0 (st x).j) encA encNat Bs :=
    (budget_natMul hb (budget_natAdd (budget_const 1)
      (budget_natMul (budget_natAdd (budget_natMul (budget_const 0) hw) hj)
        (budget_natSucc hm)))).of_enc_eq fun _ => rfl
  have hsAddrL : ComputableInSpace (fun x => sAddr (wOf F (st x).n) (mOf F (st x).n)
      (bOf F (st x).n) (st x).curL (st x).j) encA encNat Bs :=
    (budget_natMul hb (budget_natAdd (budget_const 1)
      (budget_natMul (budget_natAdd (budget_natMul hcurL hw) hj)
        (budget_natSucc hm)))).of_enc_eq fun _ => rfl
  have hu : ComputableInSpace (fun x => (mOf F (st x).n - (st x).sVal % mOf F (st x).n) %
      mOf F (st x).n) encA encNat Bs :=
    budget_natMod (budget_natSub hm (budget_natMod hsVal hm)) hm
  have htAddrL : ComputableInSpace (fun x => tAddr (wOf F (st x).n) (mOf F (st x).n)
      (bOf F (st x).n) ((st x).curL - 1) (st x).r
      ((mOf F (st x).n - (st x).sVal % mOf F (st x).n) % mOf F (st x).n)) encA encNat Bs :=
    (budget_natMul hb (budget_natAdd (budget_natAdd (budget_natAdd (budget_const 1)
      (budget_natMul (budget_natAdd (budget_natMul (budget_natPred hcurL) hw) hr)
        (budget_natSucc hm))) (budget_const 1)) hu)).of_enc_eq fun _ => rfl
  have hph02 := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = 0 ∨ p = 2)) hph
  refine (budget_ite (budget_natIsZero hcurL)
    (budget_ite (budget_natIsZero hd) (budget_const 0) hsAddr0)
    (budget_ite hph02 htAddrL
      (budget_ite (budget_natLt hcurL hd) hsAddrL (budget_const 0)))).of_enc_eq fun x => ?_
  unfold regDstAddr; dsimp only [tcToTup]
  by_cases h0 : (st x).curL = 0 <;> by_cases hd0 : dOf F (st x).n = 0 <;>
    by_cases hp : (st x).phase = 0 ∨ (st x).phase = 2 <;>
    by_cases hlt : (st x).curL < dOf F (st x).n <;> simp [h0, hd0, hp, hlt]

private theorem budget_regDelta {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
    (F : UniformTC1Family) {st : α → TCSt} (hst : ComputableInSpace st encA encTCSt Bs) :
    ComputableInSpace (fun x => regDelta F (st x)) encA encNat Bs := by
  open Turing.MultiTapeTM.ComputableInSpace in
  have ht : ComputableInSpace (fun x => tcToTup (st x)) encA encTCTup Bs :=
    hst.of_enc_eq fun _ => rfl
  have hstg := fst' ht; have r1 := snd' ht; have r2 := snd' r1; have hn := fst' r2
  have r3 := snd' r2; have hcurL := fst' r3; have r4 := snd' r3; have hstk := fst' r4
  have r5 := snd' r4; have hph := fst' r5; have r6 := snd' r5; have hr := fst' r6
  have r7 := snd' r6; have r8 := snd' r7; have hj := fst' r8; have r9 := snd' r8
  have r10 := snd' r9; have r11 := snd' r10; have r12 := snd' r11; have htVal := fst' r12
  obtain ⟨hd, _, _, _, _, hm, _⟩ := budget_tcParams F hn
  have hsgn : ComputableInSpace (fun x => sgnOf F (st x)) encA encBool Bs :=
    (budget_ite (budget_natEq hcurL hd)
      (budget_finite (encC := encBool) (fun p : Fin 6 => decide (p = 2)) hstg)
      (budget_natIsZero (budget_natMod (budget_natMod hstk (budget_const 4))
        (budget_const 2)))).of_enc_eq fun x => by
      unfold sgnOf; dsimp only [tcToTup]; congr 1
      by_cases h : (st x).curL = dOf F (st x).n <;> by_cases hs : (st x).stage = 2 <;>
        simp [h, hs]
  have hnotSgn := budget_finite (encC := encBool) Bool.not hsgn
  have hph1 := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = 1)) hph
  have heffSgn := budget_ite hph1 hsgn hnotSgn
  have hww0 : ComputableInSpace (fun x => wwOf F (st x).n 0 (st x).j (st x).r) encA encNat Bs :=
    (budget_comp_linear F.wireWeight_inSpace
      (budget_prod hn (budget_prod (budget_const 0) (budget_prod hj hr)))).of_enc_eq fun _ => rfl
  have hwwL : ComputableInSpace (fun x => wwOf F (st x).n (st x).curL (st x).j (st x).r)
      encA encNat Bs :=
    (budget_comp_linear F.wireWeight_inSpace
      (budget_prod hn (budget_prod hcurL (budget_prod hj hr)))).of_enc_eq fun _ => rfl
  have hph0 := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = 0)) hph
  have hph2 := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = 2)) hph
  refine (budget_ite (budget_natIsZero hcurL)
    (budget_ite (budget_natIsZero hd) (budget_addDelta hsgn hm (budget_const 1))
      (budget_addDelta hsgn hm hww0))
    (budget_ite hph0 (budget_const 1)
      (budget_ite hph2 (budget_natPred hm)
        (budget_ite (budget_natLt hcurL hd)
          (budget_addDelta heffSgn hm (budget_natMul hwwL htVal))
          (budget_addDelta heffSgn hm htVal))))).of_enc_eq fun x => ?_
  unfold regDelta; dsimp only [tcToTup]
  by_cases h0 : (st x).curL = 0 <;> by_cases hd0 : dOf F (st x).n = 0 <;>
    by_cases hp0 : (st x).phase = 0 <;> by_cases hp1 : (st x).phase = 1 <;>
    by_cases hp2 : (st x).phase = 2 <;> by_cases hlt : (st x).curL < dOf F (st x).n <;>
    simp [h0, hd0, hp0, hp1, hp2, hlt]

theorem tcMachine_parts_inSpace (F : UniformTC1Family) :
    ComputableInSpace (tcMachine F).action encTCSt encCatOp (fun st => (encTCSt st).length) ∧
    ComputableInSpace (tcMachine F).next (encPair encTCSt (encOption encBool)) encTCSt
      (fun p => (encPair encTCSt (encOption encBool) p).length) ∧
    ComputableInSpace (tcMachine F).halted encTCSt encBool (fun st => (encTCSt st).length) := by
  open Turing.MultiTapeTM.ComputableInSpace in
  let enc6 : Fin 6 ↪ List Bool := encFinNat
  let enc5 : Fin 5 ↪ List Bool := encFinNat
  let mkSt {α : Type} {encA : α ↪ List Bool} {Bs : α → ℕ}
      {f0 : α → Fin 6} {f1 : α → Bool} {f2 f3 f4 : α → ℕ} {f5 : α → Fin 5}
      {f6 f7 f8 : α → ℕ} {f9 : α → Fin 6} {f10 f11 f12 f13 : α → ℕ}
      (h0 : ComputableInSpace f0 encA enc6 Bs) (h1 : ComputableInSpace f1 encA encBool Bs)
      (h2 : ComputableInSpace f2 encA encNat Bs) (h3 : ComputableInSpace f3 encA encNat Bs)
      (h4 : ComputableInSpace f4 encA encNat Bs) (h5 : ComputableInSpace f5 encA enc5 Bs)
      (h6 : ComputableInSpace f6 encA encNat Bs) (h7 : ComputableInSpace f7 encA encNat Bs)
      (h8 : ComputableInSpace f8 encA encNat Bs) (h9 : ComputableInSpace f9 encA enc6 Bs)
      (h10 : ComputableInSpace f10 encA encNat Bs) (h11 : ComputableInSpace f11 encA encNat Bs)
      (h12 : ComputableInSpace f12 encA encNat Bs) (h13 : ComputableInSpace f13 encA encNat Bs) :
      ComputableInSpace (fun x => (⟨f0 x, f1 x, f2 x, f3 x, f4 x, f5 x, f6 x, f7 x, f8 x,
        f9 x, f10 x, f11 x, f12 x, f13 x⟩ : TCSt)) encA encTCSt Bs :=
    (budget_prod h0 (budget_prod h1 (budget_prod h2 (budget_prod h3 (budget_prod h4
      (budget_prod h5 (budget_prod h6 (budget_prod h7 (budget_prod h8 (budget_prod h9
        (budget_prod h10 (budget_prod h11 (budget_prod h12 h13))))))))))))).of_enc_eq fun _ => rfl
  -- Part 1: `action` and `halted`
  let Bs1 : TCSt → ℕ := fun st => (encTCSt st).length
  have hst1 : ComputableInSpace (id : TCSt → TCSt) encTCSt encTCSt Bs1 :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have ht1 : ComputableInSpace tcToTup encTCSt encTCTup Bs1 := hst1.of_enc_eq fun _ => rfl
  have hstg1 := fst' ht1; have r1 := snd' ht1
  have hout1 := fst' r1; have r2 := snd' r1
  have hn1 := fst' r2; have r3 := snd' r2
  have hcurL1 := fst' r3; have r4 := snd' r3
  have r5 := snd' r4; have r6 := snd' r5
  have hr1 := fst' r6; have r7 := snd' r6
  have ha1 := fst' r7; have r8 := snd' r7
  have r9 := snd' r8; have hmic1 := fst' r9; have r10 := snd' r9
  have hbIdx1 := fst' r10; have r11 := snd' r10
  have hsVal1 := fst' r11; have r12 := snd' r11
  have hacc1 := snd' r12
  obtain ⟨hd1, hw1, _, ho1, hb1, hm1, hbB1⟩ := budget_tcParams F hn1
  have hstgEq1 (k : Fin 6) :=
    budget_finite (encC := encBool) (fun p : Fin 6 => decide (p = k)) hstg1
  have hmicEq1 (k : Fin 6) :=
    budget_finite (encC := encBool) (fun p : Fin 6 => decide (p = k)) hmic1
  have hdst1 := budget_regDstAddr F hst1
  have hbMod1 := budget_natMod hbIdx1 hb1
  have hbModB1 : (fun st : TCSt => st.bIdx % bOf F st.n) ≼ Bs1 := by
    obtain ⟨c, hc⟩ := hbB1
    refine ⟨c, fun st => le_trans (Nat.le_of_lt (Nat.mod_lt _ <| by
      unfold bOf; dsimp only [tcB_eq]; omega)) ?_⟩
    exact hc st
  have hbit1 := budget_testBit hacc1 hbMod1 hbModB1
  have hsAddr1 : ComputableInSpace (fun st : TCSt =>
      sAddr (wOf F st.n) (mOf F st.n) (bOf F st.n) (st.curL - 1) st.r + st.bIdx)
      encTCSt encNat Bs1 :=
    (budget_natAdd (budget_natMul hb1 (budget_natAdd (budget_const 1)
      (budget_natMul (budget_natAdd (budget_natMul (budget_natPred hcurL1) hw1) hr1)
        (budget_natSucc hm1)))) hbIdx1).of_enc_eq fun _ => rfl
  have htIdx1 :=
    budget_natMod (budget_natSub (budget_natAdd ha1 hm1) (budget_natMod hsVal1 hm1)) hm1
  have htAddr1 : ComputableInSpace (fun st : TCSt =>
      tAddr (wOf F st.n) (mOf F st.n) (bOf F st.n) (st.curL - 1) st.r
        ((st.a + mOf F st.n - st.sVal % mOf F st.n) % mOf F st.n) + st.bIdx)
      encTCSt encNat Bs1 :=
    (budget_natAdd (budget_natMul hb1 (budget_natAdd (budget_natAdd (budget_natAdd (budget_const 1)
      (budget_natMul (budget_natAdd (budget_natMul (budget_natPred hcurL1) hw1) hr1)
        (budget_natSucc hm1))) (budget_const 1)) htIdx1)) hbIdx1).of_enc_eq fun _ => rfl
  have hactMain := budget_ite (hmicEq1 0)
    (budget_ite (budget_natIsZero hcurL1)
      (budget_ite (budget_natIsZero hd1) (ComputableInSpace.budget_catOp_readInput ho1)
        (budget_ite (budget_natLt hr1 hw1) (ComputableInSpace.budget_catOp_readInput hr1)
          ComputableInSpace.budget_catOp_nop))
      ComputableInSpace.budget_catOp_nop)
    (budget_ite (hmicEq1 1) (ComputableInSpace.budget_catOp_readCat hsAddr1)
      (budget_ite (hmicEq1 2) (ComputableInSpace.budget_catOp_readCat htAddr1)
        (budget_ite (hmicEq1 3)
          (ComputableInSpace.budget_catOp_readCat (budget_natAdd hdst1 hbIdx1))
          (budget_ite (hmicEq1 4)
            (ComputableInSpace.budget_catOp_writeCat (budget_natAdd hdst1 hbIdx1) hbit1)
            ComputableInSpace.budget_catOp_nop))))
  have hact : ComputableInSpace (tcMachine F).action encTCSt encCatOp Bs1 :=
    (budget_ite (hstgEq1 0) (ComputableInSpace.budget_catOp_readInput hn1)
      (budget_ite (hstgEq1 1) (ComputableInSpace.budget_catOp_readCat (budget_const 0))
        (budget_ite (hstgEq1 3)
          (budget_ite (hmicEq1 0) (ComputableInSpace.budget_catOp_readCat (budget_const 0))
            (ComputableInSpace.budget_catOp_emitBit hout1))
          (budget_ite (hstgEq1 5) ComputableInSpace.budget_catOp_nop hactMain)))).of_enc_eq
      fun st => by
      dsimp only [tcMachine, tcToTup, id_eq]
      rcases st with ⟨stg, _, n, curL, _, _, r, _, _, mic, _, _, _, _⟩
      fin_cases stg <;> fin_cases mic <;> (try simp; done)
      all_goals
        dsimp only [id_eq]
        by_cases h0 : curL = 0 <;> by_cases hd0 : dOf F n = 0 <;> by_cases hrw : r < wOf F n <;>
          simp [h0, hd0, hrw]
  have hhalt : ComputableInSpace (tcMachine F).halted encTCSt encBool Bs1 :=
    (hstgEq1 5).of_enc_eq fun _ => rfl
  -- Part 2: `next`
  let Bs2 : TCSt × Option Bool → ℕ := fun p => (encPair encTCSt (encOption encBool) p).length
  have hst2 := fst encTCSt (encOption encBool)
  have hrep2 := snd encTCSt (encOption encBool)
  have ht2 : ComputableInSpace (fun p : TCSt × Option Bool => tcToTup p.1)
      (encPair encTCSt (encOption encBool)) encTCTup Bs2 := hst2.of_enc_eq fun _ => rfl
  have hstg := fst' ht2; have u1 := snd' ht2
  have hout := fst' u1; have u2 := snd' u1
  have hn := fst' u2; have u3 := snd' u2
  have hcurL := fst' u3; have u4 := snd' u3
  have hstk := fst' u4; have u5 := snd' u4
  have hph := fst' u5; have u6 := snd' u5
  have hr := fst' u6; have u7 := snd' u6
  have ha := fst' u7; have u8 := snd' u7
  have hj := fst' u8; have u9 := snd' u8
  have hmic := fst' u9; have u10 := snd' u9
  have hbIdx := fst' u10; have u11 := snd' u10
  have hsVal := fst' u11; have u12 := snd' u11
  have htVal := fst' u12; have hacc := snd' u12
  obtain ⟨hd, hw, _, ho, hb, hm, hbB⟩ := budget_tcParams F hn
  have hstgEq (k : Fin 6) := budget_finite (encC := encBool) (fun p : Fin 6 => decide (p = k)) hstg
  have hmicEq (k : Fin 6) := budget_finite (encC := encBool) (fun p : Fin 6 => decide (p = k)) hmic
  have hphEq (k : Fin 5) := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = k)) hph
  have hph02 := budget_finite (encC := encBool) (fun p : Fin 5 => decide (p = 0 ∨ p = 2)) hph
  have hrepBit := budget_optionGetD false hrep2
  have hrepToNat := budget_finite (encC := encNat) Bool.toNat hrepBit
  have hrepTrue := budget_ite (budget_optionIsSome hrep2) hrepBit (budget_const false)
  have hxorOut := budget_finite (encC := encBool) (fun p : Bool × Bool => xor p.1 p.2)
    (budget_prod hout hrepBit)
  have hqVal := budget_natMod hstk (budget_const 4)
  have hqPh : ComputableInSpace (fun p : TCSt × Option Bool =>
      (⟨(p.1.stack % 4 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5))
      (encPair encTCSt (encOption encBool)) enc5 Bs2 :=
    (budget_natMod (budget_natSucc hqVal) (budget_const 5)).of_enc_eq fun _ => rfl
  have hpop : ComputableInSpace (fun p : TCSt × Option Bool => popOrExit F p.1)
      (encPair encTCSt (encOption encBool)) encTCSt Bs2 :=
    (budget_ite (budget_natEq hcurL hd)
      (budget_ite (hstgEq 2)
        (mkSt (budget_const (3 : Fin 6)) hout hn hcurL hstk (budget_const (0 : Fin 5))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))
        (mkSt (budget_const (5 : Fin 6)) hout hn hcurL hstk (budget_const (0 : Fin 5))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)))
      (mkSt hstg hout hn (budget_natSucc hcurL) (budget_natDiv hstk (budget_const 4)) hqPh
        (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
        (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))).of_enc_eq fun p => by
      unfold popOrExit; dsimp only [tcToTup]
      by_cases h1 : p.1.curL = dOf F p.1.n <;> by_cases h2 : p.1.stage = 2 <;> simp [h1, h2]
  have hphVal : ComputableInSpace (fun p : TCSt × Option Bool => p.1.phase.val)
      (encPair encTCSt (encOption encBool)) encNat Bs2 := hph.of_enc_eq fun _ => rfl
  have hpush : ComputableInSpace (fun p : TCSt × Option Bool => pushCall p.1 p.1.phase.val)
      (encPair encTCSt (encOption encBool)) encTCSt Bs2 :=
    (mkSt hstg hout hn (budget_natPred hcurL)
      (budget_natAdd (budget_natMul hstk (budget_const 4)) hphVal) (budget_const (0 : Fin 5))
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
      (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)).of_enc_eq fun _ => rfl
  have hafter : ComputableInSpace (fun p : TCSt × Option Bool => afterAddReg F p.1)
      (encPair encTCSt (encOption encBool)) encTCSt Bs2 :=
    (budget_ite (budget_natIsZero hcurL)
      (budget_ite (budget_natIsZero hd) hpop
        (budget_ite (budget_natLt (budget_natSucc hj) hw)
          (mkSt hstg hout hn hcurL hstk hph hr ha (budget_natSucc hj) (budget_const (3 : Fin 6))
            (budget_const 0) hsVal htVal (budget_const 0))
          (mkSt hstg hout hn hcurL hstk hph (budget_natSucc hr) ha (budget_const 0)
            (budget_const (0 : Fin 6)) (budget_const 0) hsVal htVal (budget_const 0))))
      (budget_ite hph02
        (mkSt hstg hout hn hcurL hstk hph (budget_natSucc hr) ha hj (budget_const (0 : Fin 6))
          (budget_const 0) (budget_const 0) htVal (budget_const 0))
        (budget_ite (budget_natLt hcurL hd)
          (budget_ite (budget_natLt (budget_natSucc hj) hw)
            (mkSt hstg hout hn hcurL hstk hph hr ha (budget_natSucc hj) (budget_const (3 : Fin 6))
              (budget_const 0) hsVal htVal (budget_const 0))
            (mkSt hstg hout hn hcurL hstk hph hr (budget_natSucc ha) (budget_const 0)
              (budget_const (5 : Fin 6)) (budget_const 0) hsVal (budget_const 0) (budget_const 0)))
          (mkSt hstg hout hn hcurL hstk hph hr (budget_natSucc ha) hj (budget_const (5 : Fin 6))
            (budget_const 0) hsVal (budget_const 0) (budget_const 0))))).of_enc_eq fun p => by
      unfold afterAddReg; dsimp only [tcToTup]
      by_cases h0 : p.1.curL = 0 <;> by_cases hd0 : dOf F p.1.n = 0 <;>
        by_cases hjw : p.1.j + 1 < wOf F p.1.n <;>
        by_cases hp02 : p.1.phase = 0 ∨ p.1.phase = 2 <;>
        by_cases hlt : p.1.curL < dOf F p.1.n <;> simp [h0, hd0, hjw, hp02, hlt]
  have hbMod := budget_natMod hbIdx hb
  have hbModB : (fun p : TCSt × Option Bool => p.1.bIdx % bOf F p.1.n) ≼ Bs2 := by
    obtain ⟨c, hc⟩ := hbB
    refine ⟨c, fun p => le_trans (Nat.le_of_lt (Nat.mod_lt _ <| by
      unfold bOf; dsimp only [tcB_eq]; omega)) ?_⟩
    exact hc p
  have hpowB := budget_twoPow hbMod hbModB
  have hterm := budget_natMul hrepToNat hpowB
  have hsVal' := budget_natAdd hsVal hterm
  have htVal' := budget_natAdd htVal hterm
  have hacc' := budget_natAdd hacc hterm
  have hdel := budget_regDelta F hst2
  have haccFin := budget_natMod (budget_natAdd hacc' hdel) hm
  have hbNext := budget_natLt (budget_natSucc hbIdx) hb
  have hgf : ComputableInSpace (fun p : TCSt × Option Bool =>
      gfOf F p.1.n (p.1.curL - 1) p.1.r p.1.a)
      (encPair encTCSt (encOption encBool)) encBool Bs2 := by
    have hthr := budget_comp_linear F.thresh_inSpace
      (budget_prod hn (budget_prod (budget_natPred hcurL) hr))
    have hneg := budget_comp_linear F.neg_inSpace
      (budget_prod hn (budget_prod (budget_natPred hcurL) hr))
    have hle : ComputableInSpace (fun p : TCSt × Option Bool =>
        decide ((if h : p.1.curL - 1 < dOf F p.1.n ∧ p.1.r < wOf F p.1.n then
          (F.circ p.1.n).thresh ⟨p.1.curL - 1, h.1⟩ ⟨p.1.r, h.2⟩ else 0) ≤ p.1.a))
        (encPair encTCSt (encOption encBool)) encBool Bs2 :=
      (budget_finite (encC := encBool) Bool.not (budget_natLt ha hthr)).of_enc_eq fun p => by
        congr 1
        set thr := if h : p.1.curL - 1 < (F.circ p.1.n).depth ∧ p.1.r < (F.circ p.1.n).width then
          (F.circ p.1.n).thresh ⟨p.1.curL - 1, h.1⟩ ⟨p.1.r, h.2⟩ else 0
        change decide (thr ≤ p.1.a) = !decide (p.1.a < thr)
        rw [← decide_not]; exact decide_eq_decide.mpr Nat.not_lt.symm
    have hxor := budget_finite (encC := encBool) (fun q : Bool × Bool => xor q.1 q.2)
      (budget_prod hneg hle)
    have hok := budget_ite (budget_natLt (budget_natPred hcurL) hd)
      (budget_natLt hr hw) (budget_const false)
    exact (budget_ite hok hxor (budget_const false)).of_enc_eq fun p => by
      unfold gfOf; dsimp only [LayeredThresholdCircuit.gateFn_eq]; dsimp only [tcToTup, dOf, wOf]
      by_cases h1 : p.1.curL - 1 < (F.circ p.1.n).depth <;>
        by_cases h2 : p.1.r < (F.circ p.1.n).width <;> simp [h1, h2]
  have hcond5 := budget_ite hgf
    (budget_ite (budget_natLt hcurL hd) (budget_const true) (budget_natEq hr ho))
    (budget_const false)
  have hnextM0 := budget_ite (budget_natIsZero hcurL)
    (budget_ite (budget_natIsZero hd)
      (budget_ite hrepTrue
        (mkSt hstg hout hn hcurL hstk hph hr ha hj (budget_const (3 : Fin 6))
          (budget_const 0) hsVal htVal (budget_const 0)) hpop)
      (budget_ite (budget_natLt hr hw)
        (budget_ite hrepTrue
          (mkSt hstg hout hn hcurL hstk hph hr ha (budget_const 0) (budget_const (3 : Fin 6))
            (budget_const 0) hsVal htVal (budget_const 0))
          (mkSt hstg hout hn hcurL hstk hph (budget_natSucc hr) ha hj hmic hbIdx hsVal htVal hacc))
        hpop))
    (budget_ite (hphEq 4) hpop
      (budget_ite (budget_natLt hr hw)
        (mkSt hstg hout hn hcurL hstk hph hr ha hj (budget_const (1 : Fin 6))
          (budget_const 0) (budget_const 0) htVal hacc) hpush))
  have hnextM1 := budget_ite hbNext
    (mkSt hstg hout hn hcurL hstk hph hr ha hj hmic (budget_natSucc hbIdx) hsVal' htVal hacc)
    (budget_ite hph02
      (mkSt hstg hout hn hcurL hstk hph hr ha hj (budget_const (3 : Fin 6))
        (budget_const 0) hsVal' htVal (budget_const 0))
      (mkSt hstg hout hn hcurL hstk hph hr (budget_const 0) hj (budget_const (5 : Fin 6))
        (budget_const 0) hsVal' htVal hacc))
  have hnextM2 := budget_ite hbNext
    (mkSt hstg hout hn hcurL hstk hph hr ha hj hmic (budget_natSucc hbIdx) hsVal htVal' hacc)
    (mkSt hstg hout hn hcurL hstk hph hr ha (budget_const 0) (budget_const (3 : Fin 6))
      (budget_const 0) hsVal htVal' (budget_const 0))
  have hnextM3 := budget_ite hbNext
    (mkSt hstg hout hn hcurL hstk hph hr ha hj hmic (budget_natSucc hbIdx) hsVal htVal hacc')
    (mkSt hstg hout hn hcurL hstk hph hr ha hj (budget_const (4 : Fin 6))
      (budget_const 0) hsVal htVal haccFin)
  have hnextM4 := budget_ite hbNext
    (mkSt hstg hout hn hcurL hstk hph hr ha hj hmic (budget_natSucc hbIdx) hsVal htVal hacc)
    hafter
  have hnextM5 := budget_ite (budget_natLt ha hm)
    (budget_ite hcond5
      (mkSt hstg hout hn hcurL hstk hph hr ha hj (budget_const (2 : Fin 6))
        (budget_const 0) hsVal (budget_const 0) hacc)
      (mkSt hstg hout hn hcurL hstk hph hr (budget_natSucc ha) hj hmic hbIdx hsVal htVal hacc))
    (mkSt hstg hout hn hcurL hstk hph (budget_natSucc hr) (budget_const 0) hj
      (budget_const (0 : Fin 6)) hbIdx (budget_const 0) htVal hacc)
  have hnextMain := budget_ite (hmicEq 0) hnextM0
    (budget_ite (hmicEq 1) hnextM1
      (budget_ite (hmicEq 2) hnextM2
        (budget_ite (hmicEq 3) hnextM3
          (budget_ite (hmicEq 4) hnextM4 hnextM5))))
  have hnext : ComputableInSpace (tcMachine F).next (encPair encTCSt (encOption encBool))
      encTCSt Bs2 :=
    (budget_ite (hstgEq 0)
      (budget_ite (budget_optionIsSome hrep2)
        (mkSt hstg hout (budget_natSucc hn) hcurL hstk hph hr ha hj hmic hbIdx hsVal htVal hacc)
        (mkSt (budget_const (1 : Fin 6)) hout hn hcurL hstk hph hr ha hj hmic hbIdx hsVal htVal
          hacc))
      (budget_ite (hstgEq 1)
        (mkSt (budget_const (2 : Fin 6)) hrepBit hn hd (budget_const 0) (budget_const (0 : Fin 5))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
          (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0))
        (budget_ite (hstgEq 3)
          (budget_ite (hmicEq 0)
            (mkSt hstg hxorOut hn hcurL hstk hph hr ha hj (budget_const (1 : Fin 6))
              hbIdx hsVal htVal hacc)
            (mkSt (budget_const (4 : Fin 6)) hout hn hd (budget_const 0) (budget_const (0 : Fin 5))
              (budget_const 0) (budget_const 0) (budget_const 0) (budget_const (0 : Fin 6))
              (budget_const 0) (budget_const 0) (budget_const 0) (budget_const 0)))
          (budget_ite (hstgEq 5) hst2 hnextMain)))).of_enc_eq fun ⟨st, rep⟩ => by
      dsimp only [tcMachine, tcToTup]
      rcases st with ⟨stg, ob, n, curL, stk, ph, r, a, j, mic, bIdx, sV, tV, acc⟩
      have hrt : (if rep.isSome = true then rep.getD false else false) =
          decide (rep = some true) := by
        cases rep with | none => rfl | some b => cases b <;> rfl
      fin_cases stg
      · cases rep <;> rfl
      · rfl
      · fin_cases mic
        · dsimp only
          by_cases h0 : curL = 0 <;> by_cases hd0 : dOf F n = 0 <;>
            by_cases hrw : r < wOf F n <;> by_cases hp4 : ph = 4 <;>
            simp [h0, hd0, hrw, hp4, hrt]
        · dsimp only
          by_cases hb : bIdx + 1 < bOf F n <;> by_cases hp : ph = 0 ∨ ph = 2 <;> simp [hb, hp]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only
          by_cases ha : a < mOf F n <;> by_cases hg : gfOf F n (curL - 1) r a = true <;>
            by_cases hc : curL < dOf F n <;> by_cases hro : r = outOf F n <;>
            simp [ha, hg, hc, hro]
      · fin_cases mic <;> rfl
      · fin_cases mic
        · dsimp only
          by_cases h0 : curL = 0 <;> by_cases hd0 : dOf F n = 0 <;>
            by_cases hrw : r < wOf F n <;> by_cases hp4 : ph = 4 <;>
            simp [h0, hd0, hrw, hp4, hrt]
        · dsimp only
          by_cases hb : bIdx + 1 < bOf F n <;> by_cases hp : ph = 0 ∨ ph = 2 <;> simp [hb, hp]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only; by_cases hb : bIdx + 1 < bOf F n <;> simp [hb]
        · dsimp only
          by_cases ha : a < mOf F n <;> by_cases hg : gfOf F n (curL - 1) r a = true <;>
            by_cases hc : curL < dOf F n <;> by_cases hro : r = outOf F n <;>
            simp [ha, hg, hc, hro]
      · rfl
  exact ⟨hact, hnext, hhalt⟩



/-- Partial `B`-bit register accumulation helper. -/
private def readRegPrefix {catLen : ℕ} (τ : Fin catLen → Bool) (base k : ℕ) : ℕ :=
  ∑ b : Fin k, if h : base + b.val < catLen then (τ ⟨base + b.val, h⟩).toNat * 2 ^ b.val else 0

/-- Partial `B`-bit register write helper. -/
private def writeRegPrefix {catLen : ℕ} (τ : Fin catLen → Bool) (base k v : ℕ) :
    Fin catLen → Bool :=
  fun i => if base ≤ i.val ∧ i.val < base + k then Nat.testBit v (i.val - base) else τ i

theorem iterate_compose_inv {α : Type*} {f : α → α} {P : α → Prop}
    {c₀ c₁ c₂ : α} {t₁ t₂ : ℕ}
    (h₁ : f^[t₁] c₀ = c₁ ∧ ∀ t < t₁, P (f^[t] c₀))
    (h₂ : f^[t₂] c₁ = c₂ ∧ ∀ t < t₂, P (f^[t] c₁)) :
    f^[t₁ + t₂] c₀ = c₂ ∧ ∀ t < t₁ + t₂, P (f^[t] c₀) := by
  refine ⟨by rw [Nat.add_comm t₁ t₂, Function.iterate_add_apply, h₁.1, h₂.1], fun t ht => ?_⟩
  by_cases hlt : t < t₁
  · exact h₁.2 t hlt
  · rw [show t = (t - t₁) + t₁ by omega, Function.iterate_add_apply, h₁.1]
    exact h₂.2 (t - t₁) (by omega)

theorem iterate_one_inv {α : Type*} {f : α → α} {P : α → Prop} {c₀ c₁ : α}
    (hstep : f c₀ = c₁) (hP : P c₀) : f^[1] c₀ = c₁ ∧ ∀ t < 1, P (f^[t] c₀) :=
  ⟨by simpa using hstep, fun t ht => by
    have h0 : t = 0 := by omega
    subst h0
    exact hP⟩

/-- Workspace upper bound for catalytic `TC^1` evaluation at input length `n`. -/
@[expose] def tcSbig (F : UniformTC1Family) (n : ℕ) : ℕ :=
  30 * (Nat.log2 (n + (F.circ n).depth + (F.circ n).width +
    tcM (F.circ n).fanInBound + 4 ^ (F.circ n).depth + 1) + 1) + 80

/-- Invariants guaranteeing `st` lies within catalytic space `catLen`. -/
@[expose] def tcGood (F : UniformTC1Family) (n catLen : ℕ)
    (cfg : CatalyticOracleQueryMachine.Cfg TCSt catLen) : Prop :=
  (tcMachine F).halted cfg.state = false ∧
  (encTCSt cfg.state).length ≤ tcSbig F n ∧
  ((tcMachine F).action cfg.state).scanPos ≤ max (max n (F.circ n).width) catLen

theorem tcStBound (F : UniformTC1Family) (n : ℕ) (st : TCSt) :
    let C := F.circ n
    st.n ≤ n → st.curL ≤ C.depth → st.stack ≤ 4 ^ C.depth →
    st.r ≤ C.width → st.a ≤ tcM C.fanInBound → st.j ≤ C.width → st.bIdx ≤ tcB C.fanInBound →
    st.sVal ≤ tcM C.fanInBound → st.tVal ≤ tcM C.fanInBound → st.acc ≤ tcM C.fanInBound →
    (encTCSt st).length ≤ tcSbig F n := by
  intro C hn hL hstk hr ha hj hb hs ht hacc
  let d := C.depth; let W := C.width; let B := tcB C.fanInBound; let M := tcM C.fanInBound
  let N := n + d + W + M + 4 ^ d + 1
  have hB_le : B ≤ M := le_of_lt (Nat.lt_two_pow_self (n := B))
  have hlogB : ∀ v ≤ N, (encNat v).length ≤ Nat.log2 N + 1 :=
    fun v hv => length_encNat_le_log2 hv
  have hstg : (encFinNat st.stage).length ≤ 3 := by
    simp only [encFinNat_eq, Function.Embedding.trans_apply, Fin.valEmbedding_apply]
    exact length_encNat_le_of_lt_two_pow (p := 3) (by have := st.stage.isLt; omega)
  have hph : (encFinNat st.phase).length ≤ 3 := by
    simp only [encFinNat_eq, Function.Embedding.trans_apply, Fin.valEmbedding_apply]
    exact length_encNat_le_of_lt_two_pow (p := 3) (by have := st.phase.isLt; omega)
  have hmic : (encFinNat st.micro).length ≤ 3 := by
    simp only [encFinNat_eq, Function.Embedding.trans_apply, Fin.valEmbedding_apply]
    exact length_encNat_le_of_lt_two_pow (p := 3) (by have := st.micro.isLt; omega)
  have hob : (encBool st.outBit0).length = 1 := by cases st.outBit0 <;> rfl
  have h1 := hlogB st.n (by dsimp only [N, d, W, B, M]; omega)
  have h2 := hlogB st.curL (by dsimp only [N, d, W, B, M]; omega)
  have h3 := hlogB st.stack (by dsimp only [N, d, W, B, M]; omega)
  have h4 := hlogB st.r (by dsimp only [N, d, W, B, M]; omega)
  have h5 := hlogB st.a (by dsimp only [N, d, W, B, M]; omega)
  have h6 := hlogB st.j (by dsimp only [N, d, W, B, M]; omega)
  have h7 := hlogB st.bIdx (by dsimp only [N, d, W, B, M]; omega)
  have h8 := hlogB st.sVal (by dsimp only [N, d, W, B, M]; omega)
  have h9 := hlogB st.tVal (by dsimp only [N, d, W, B, M]; omega)
  have h10 := hlogB st.acc (by dsimp only [N, d, W, B, M]; omega)
  rw [length_encTCSt_eq]
  change _ ≤ 30 * (Nat.log2 N + 1) + 80
  omega

theorem tcAddRegMicro (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4) (ob : Bool)
    (curL stk : ℕ) (ph : Fin 5) (r a j sV tV : ℕ) (τcur : Fin catLen → Bool) (out : List Bool)
    (hL : curL ≤ (F.circ input.length).depth)
    (hstk : stk ≤ 4 ^ (F.circ input.length).depth)
    (hr : r ≤ (F.circ input.length).width)
    (ha : a ≤ tcM (F.circ input.length).fanInBound)
    (hj : j ≤ (F.circ input.length).width)
    (hsV : sV ≤ tcM (F.circ input.length).fanInBound)
    (htV : tV ≤ tcM (F.circ input.length).fanInBound) :
    let n := input.length
    let C := F.circ n
    let B := tcB C.fanInBound
    let M := tcM C.fanInBound
    let st0 : TCSt := ⟨stg, ob, n, curL, stk, ph, r, a, j, 3, 0, sV, tV, 0⟩
    let dst := regDstAddr F st0
    let delta := regDelta F st0
    dst + B ≤ catLen →
    ((tcMachine F).step ∅ input)^[2 * B] ⟨st0, τcur, [], out⟩ =
      ⟨afterAddReg F ⟨stg, ob, n, curL, stk, ph, r, a, j, 4, B - 1, sV, tV,
          (readReg τcur dst B + delta) % M⟩,
        addReg τcur dst B delta, [], out⟩ ∧
    (∀ t < 2 * B, tcGood F n catLen (((tcMachine F).step ∅ input)^[t] ⟨st0, τcur, [], out⟩)) := by
  intro n C B M st0 dst delta hdst
  have hB2 : 2 ≤ B := tcB_ge_two C.fanInBound
  have hMpos : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  set TM := tcMachine F
  have hRead : ∀ k ≤ B,
      (TM.step ∅ input)^[k] ⟨st0, τcur, [], out⟩ =
        if k < B then ⟨{ st0 with bIdx := k, acc := readRegPrefix τcur dst k }, τcur, [], out⟩
        else ⟨{ st0 with micro := 4, bIdx := 0, acc := (readReg τcur dst B + delta) % M },
          τcur, [], out⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hB0 : 0 < B := by omega
      simp [st0, hB0, readRegPrefix]
    | succ k ih =>
      have hklt : k < B := by omega
      rw [Function.iterate_succ_apply', ih hklt.le]
      simp only [hklt, ↓reduceIte]
      have hlt : dst + k < catLen := by omega
      have hmod : k % B = k := Nat.mod_eq_of_lt hklt
      have hpref : readRegPrefix τcur dst k + (τcur ⟨dst + k, hlt⟩).toNat * 2 ^ k =
          readRegPrefix τcur dst (k + 1) := by
        unfold readRegPrefix
        rw [Fin.sum_univ_castSucc]
        simp [Fin.val_castSucc, Fin.val_last, hlt]
      have hdst_eq : regDstAddr F { st0 with bIdx := k, acc := readRegPrefix τcur dst k } = dst :=
        rfl
      have hdel_eq : regDelta F { st0 with bIdx := k, acc := readRegPrefix τcur dst k } = delta :=
        rfl
      unfold TM tcMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      rcases hstg with rfl | rfl <;>
        (simp only [st0, hbEq, hmEq, show (2 : Fin 6) ≠ 0 by decide,
            show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
            show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
            show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
            show (4 : Fin 6) ≠ 5 by decide, show (3 : Fin 6) ≠ 0 by decide,
            show (3 : Fin 6) ≠ 1 by decide, show (3 : Fin 6) ≠ 2 by decide,
            decide_false, Bool.false_eq_true, ↓reduceIte, hdst_eq, hdel_eq,
            execCatOpSem_eq, hlt, ↓reduceDIte, Option.getD_some, hmod, hpref];
         by_cases hkn : k + 1 < B
         · simp [hkn]
         · have hkeq : k + 1 = B := by omega
           simp only [hkeq, lt_self_iff_false, ↓reduceIte]; rfl)
  have hWrite : ∀ k ≤ B,
      let v := (readReg τcur dst B + delta) % M
      let stW : TCSt := { st0 with micro := 4, bIdx := 0, acc := v }
      (TM.step ∅ input)^[k] ⟨stW, τcur, [], out⟩ =
        if k < B then ⟨{ stW with bIdx := k }, writeRegPrefix τcur dst k v, [], out⟩
        else ⟨afterAddReg F { st0 with micro := 4, bIdx := B - 1, acc := v },
          addReg τcur dst B delta, [], out⟩ := by
    intro k hk v stW
    induction k with
    | zero =>
      have hB0 : 0 < B := by omega
      simp only [Function.iterate_zero_apply, hB0, ↓reduceIte]
      congr 1; funext i; unfold writeRegPrefix; simp
    | succ k ih =>
      have hklt : k < B := by omega
      rw [Function.iterate_succ_apply', ih hklt.le]
      simp only [hklt, ↓reduceIte]
      have hlt : dst + k < catLen := by omega
      have hmod : k % B = k := Nat.mod_eq_of_lt hklt
      have hupd : Function.update (writeRegPrefix τcur dst k v) ⟨dst + k, hlt⟩ (Nat.testBit v k) =
          writeRegPrefix τcur dst (k + 1) v := by
        funext ⟨i, hi⟩
        by_cases heq : i = dst + k
        · subst heq
          have hcond : dst ≤ dst + k ∧ dst + k < dst + (k + 1) := by omega
          simp [Function.update_self, writeRegPrefix, hcond]
        · have hne : (⟨i, hi⟩ : Fin catLen) ≠ ⟨dst + k, hlt⟩ := fun h => heq (congrArg Fin.val h)
          rw [Function.update_of_ne hne]
          unfold writeRegPrefix
          have hiff : (dst ≤ i ∧ i < dst + k) ↔ (dst ≤ i ∧ i < dst + (k + 1)) := by omega
          simp [hiff]
      have hdst_eq : regDstAddr F { stW with bIdx := k } = dst := rfl
      have hafter_eq : afterAddReg F { stW with bIdx := k } =
          afterAddReg F { st0 with micro := 4, bIdx := B - 1, acc := v } := rfl
      unfold TM tcMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      rcases hstg with rfl | rfl <;>
        (simp only [stW, st0, hbEq, show (2 : Fin 6) ≠ 0 by decide,
            show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
            show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
            show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
            show (4 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 2 by decide,
            decide_false, Bool.false_eq_true, ↓reduceIte, hdst_eq,
            execCatOpSem_eq, hlt, ↓reduceDIte, hmod, hupd, hafter_eq];
         by_cases hkn : k + 1 < B
         · simp [hkn]
         · have hkeq : k + 1 = B := by omega
           simp only [hkeq, lt_self_iff_false, ↓reduceIte]; rfl)
  have hReadB := hRead B le_rfl
  simp only [lt_self_iff_false, ↓reduceIte] at hReadB
  have hWriteB := hWrite B le_rfl
  simp only [lt_self_iff_false, ↓reduceIte] at hWriteB
  refine ⟨?_, fun t ht => ?_⟩
  · rw [show 2 * B = B + B by omega, Function.iterate_add_apply, hReadB, hWriteB]
  · by_cases hlt : t < B
    · rw [hRead t hlt.le]; simp only [hlt, ↓reduceIte]
      have haccLe : readRegPrefix τcur dst t ≤ M := by
        have h1 : readRegPrefix τcur dst t < 2 ^ t := by
          simpa [readRegPrefix, readReg_eq] using readReg_lt τcur dst t
        have h2 : 2 ^ t ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hlt.le
        omega
      refine ⟨by rcases hstg with rfl | rfl <;> rfl,
        tcStBound F n _ le_rfl hL hstk hr ha hj hlt.le hsV htV haccLe, ?_⟩
      unfold tcMachine
      rcases hstg with rfl | rfl <;>
        (simp only [st0, show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
            show (2 : Fin 6) ≠ 3 by decide, show (2 : Fin 6) ≠ 5 by decide,
            show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
            show (4 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 5 by decide,
            show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide,
            show (3 : Fin 6) ≠ 2 by decide, ↓reduceIte, CatOp.scanPos_eq];
         exact (show dst + t ≤ catLen by omega).trans (le_max_right (max n C.width) catLen))
    · have hsub : t - B < B := by omega
      rw [show t = (t - B) + B by omega, Function.iterate_add_apply, hReadB, hWrite (t - B) hsub.le]
      simp only [hsub, ↓reduceIte]
      have hvLe : (readReg τcur dst B + delta) % M ≤ M := (Nat.mod_lt _ hMpos).le
      refine ⟨by rcases hstg with rfl | rfl <;> rfl,
        tcStBound F n _ le_rfl hL hstk hr ha hj hsub.le hsV htV hvLe, ?_⟩
      unfold tcMachine
      rcases hstg with rfl | rfl <;>
        (simp only [st0, show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
            show (2 : Fin 6) ≠ 3 by decide, show (2 : Fin 6) ≠ 5 by decide,
            show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
            show (4 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 5 by decide,
            show (4 : Fin 6) ≠ 2 by decide, ↓reduceIte, CatOp.scanPos_eq];
         exact (show dst + (t - B) ≤ catLen by omega).trans (le_max_right (max n C.width) catLen))

theorem tcReadS (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4) (ob : Bool)
    (curL stk : ℕ) (ph : Fin 5) (r a j tV acc : ℕ) (τcur : Fin catLen → Bool) (out : List Bool)
    (hL1 : 1 ≤ curL) (hL : curL ≤ (F.circ input.length).depth)
    (hstk : stk ≤ 4 ^ (F.circ input.length).depth)
    (hr : r < (F.circ input.length).width)
    (ha : a ≤ tcM (F.circ input.length).fanInBound)
    (hj : j ≤ (F.circ input.length).width)
    (htV : tV ≤ tcM (F.circ input.length).fanInBound)
    (hacc : acc ≤ tcM (F.circ input.length).fanInBound) :
    let n := input.length
    let C := F.circ n
    let W := C.width
    let B := tcB C.fanInBound
    let M := tcM C.fanInBound
    let st0 : TCSt := ⟨stg, ob, n, curL, stk, ph, r, a, j, 1, 0, 0, tV, acc⟩
    let sV := readReg τcur (sAddr W M B (curL - 1) r) B
    ((tcMachine F).step ∅ input)^[B] ⟨st0, τcur, [], out⟩ =
      ⟨if ph = 0 ∨ ph = 2 then { st0 with micro := 3, bIdx := 0, sVal := sV, acc := 0 }
       else { st0 with a := 0, micro := 5, bIdx := 0, sVal := sV }, τcur, [], out⟩ ∧
    (∀ t < B, tcGood F n catLen (((tcMachine F).step ∅ input)^[t] ⟨st0, τcur, [], out⟩)) := by
  intro n C W B M st0 sV
  have hB2 : 2 ≤ B := tcB_ge_two C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hwEq : wOf F n = W := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  set TM := tcMachine F
  have hvalid : sAddr W M B (curL - 1) r + B ≤ catLen := (sAddr_add_le (by omega) hr).trans hcat
  have hstep : ∀ k ≤ B,
      (TM.step ∅ input)^[k] ⟨st0, τcur, [], out⟩ =
        if k < B then
          ⟨{ st0 with bIdx := k, sVal := readRegPrefix τcur (sAddr W M B (curL - 1) r) k },
            τcur, [], out⟩
        else
          ⟨if ph = 0 ∨ ph = 2 then { st0 with micro := 3, bIdx := 0, sVal := sV, acc := 0 }
           else { st0 with a := 0, micro := 5, bIdx := 0, sVal := sV }, τcur, [], out⟩ := by
    intro k hk
    induction k with
    | zero => simp [st0, show 0 < B by omega, readRegPrefix]
    | succ k ih =>
      have hklt : k < B := by omega
      rw [Function.iterate_succ_apply', ih hklt.le]
      simp only [hklt, ↓reduceIte]
      have hlt : sAddr W M B (curL - 1) r + k < catLen := by omega
      have hmod : k % B = k := Nat.mod_eq_of_lt hklt
      have hpref : readRegPrefix τcur (sAddr W M B (curL - 1) r) k +
          (τcur ⟨sAddr W M B (curL - 1) r + k, hlt⟩).toNat * 2 ^ k =
          readRegPrefix τcur (sAddr W M B (curL - 1) r) (k + 1) := by
        unfold readRegPrefix; rw [Fin.sum_univ_castSucc]
        simp [Fin.val_castSucc, Fin.val_last, hlt]
      unfold TM tcMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      rcases hstg with rfl | rfl <;>
        (simp only [st0, hwEq, hbEq, hmEq, show (2 : Fin 6) ≠ 0 by decide,
            show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
            show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
            show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
            show (4 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 0 by decide,
            decide_false, Bool.false_eq_true, ↓reduceIte, execCatOpSem_eq, hlt,
            ↓reduceDIte, Option.getD_some, hmod, hpref];
         by_cases hkn : k + 1 < B
         · simp [hkn]
         · have hkeq : k + 1 = B := by omega
           simp only [hkeq, lt_self_iff_false, ↓reduceIte]
           by_cases hp : ph = 0 ∨ ph = 2 <;> simp [hp, sV, readRegPrefix, readReg_eq])
  have hB := hstep B le_rfl; simp only [lt_self_iff_false, ↓reduceIte] at hB
  refine ⟨hB, fun t ht => ?_⟩
  rw [hstep t ht.le]; simp only [ht, ↓reduceIte]
  have hsLe : readRegPrefix τcur (sAddr W M B (curL - 1) r) t ≤ M := by
    have h1 : readRegPrefix τcur (sAddr W M B (curL - 1) r) t < 2 ^ t := by
      simpa [readRegPrefix, readReg_eq] using readReg_lt τcur _ t
    have h2 : 2 ^ t ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) ht.le
    omega
  refine ⟨by rcases hstg with rfl | rfl <;> rfl,
    tcStBound F n _ le_rfl hL hstk hr.le ha hj ht.le hsLe htV hacc, ?_⟩
  unfold tcMachine
  rcases hstg with rfl | rfl <;>
    (simp only [st0, hwEq, hbEq, hmEq, show (2 : Fin 6) ≠ 0 by decide,
        show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
        show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
        show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
        show (4 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 0 by decide,
        ↓reduceIte, CatOp.scanPos_eq];
     exact (show sAddr W M B (curL - 1) r + t ≤ catLen by omega).trans
       (le_max_right (max n W) catLen))

theorem tcReadT (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4) (ob : Bool)
    (curL stk : ℕ) (ph : Fin 5) (r a j sV acc : ℕ) (τcur : Fin catLen → Bool) (out : List Bool)
    (hL1 : 1 ≤ curL) (hL : curL ≤ (F.circ input.length).depth)
    (hstk : stk ≤ 4 ^ (F.circ input.length).depth)
    (hr : r < (F.circ input.length).width)
    (ha : a < tcM (F.circ input.length).fanInBound)
    (hj : j ≤ (F.circ input.length).width)
    (hsV : sV ≤ tcM (F.circ input.length).fanInBound)
    (hacc : acc ≤ tcM (F.circ input.length).fanInBound) :
    let n := input.length
    let C := F.circ n
    let W := C.width
    let B := tcB C.fanInBound
    let M := tcM C.fanInBound
    let st0 : TCSt := ⟨stg, ob, n, curL, stk, ph, r, a, j, 2, 0, sV, 0, acc⟩
    let u := (a + M - sV % M) % M
    let tV := readReg τcur (tAddr W M B (curL - 1) r u) B
    ((tcMachine F).step ∅ input)^[B] ⟨st0, τcur, [], out⟩ =
      ⟨{ st0 with j := 0, micro := 3, bIdx := 0, tVal := tV, acc := 0 }, τcur, [], out⟩ ∧
    (∀ t < B, tcGood F n catLen (((tcMachine F).step ∅ input)^[t] ⟨st0, τcur, [], out⟩)) := by
  intro n C W B M st0 u tV
  have hB2 : 2 ≤ B := tcB_ge_two C.fanInBound
  have hMpos : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hwEq : wOf F n = W := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  set TM := tcMachine F
  have hvalid : tAddr W M B (curL - 1) r u + B ≤ catLen :=
    (tAddr_add_le (by omega) hr (Nat.mod_lt _ hMpos)).trans hcat
  have hstep : ∀ k ≤ B,
      (TM.step ∅ input)^[k] ⟨st0, τcur, [], out⟩ =
        if k < B then
          ⟨{ st0 with bIdx := k, tVal := readRegPrefix τcur (tAddr W M B (curL - 1) r u) k },
            τcur, [], out⟩
        else
          ⟨{ st0 with j := 0, micro := 3, bIdx := 0, tVal := tV, acc := 0 }, τcur, [], out⟩ := by
    intro k hk
    induction k with
    | zero => simp [st0, show 0 < B by omega, readRegPrefix]
    | succ k ih =>
      have hklt : k < B := by omega
      rw [Function.iterate_succ_apply', ih hklt.le]
      simp only [hklt, ↓reduceIte]
      have hlt : tAddr W M B (curL - 1) r u + k < catLen := by omega
      have hmod : k % B = k := Nat.mod_eq_of_lt hklt
      have hpref : readRegPrefix τcur (tAddr W M B (curL - 1) r u) k +
          (τcur ⟨tAddr W M B (curL - 1) r u + k, hlt⟩).toNat * 2 ^ k =
          readRegPrefix τcur (tAddr W M B (curL - 1) r u) (k + 1) := by
        unfold readRegPrefix; rw [Fin.sum_univ_castSucc]
        simp [Fin.val_castSucc, Fin.val_last, hlt]
      have huEq : (a + M - sV % M) % M = u := rfl
      unfold TM tcMachine; dsimp only [CatalyticOracleQueryMachine.step_eq]
      rcases hstg with rfl | rfl <;>
        (simp only [st0, hwEq, hbEq, hmEq, huEq, show (2 : Fin 6) ≠ 0 by decide,
            show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
            show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
            show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
            show (4 : Fin 6) ≠ 5 by decide, decide_false, Bool.false_eq_true,
            ↓reduceIte, execCatOpSem_eq, hlt, ↓reduceDIte, Option.getD_some, hmod, hpref];
         by_cases hkn : k + 1 < B
         · simp [hkn]
         · have hkeq : k + 1 = B := by omega
           simp only [hkeq, lt_self_iff_false, ↓reduceIte]; rfl)
  have hB := hstep B le_rfl; simp only [lt_self_iff_false, ↓reduceIte] at hB
  refine ⟨hB, fun t ht => ?_⟩
  rw [hstep t ht.le]; simp only [ht, ↓reduceIte]
  have htLe : readRegPrefix τcur (tAddr W M B (curL - 1) r u) t ≤ M := by
    have h1 : readRegPrefix τcur (tAddr W M B (curL - 1) r u) t < 2 ^ t := by
      simpa [readRegPrefix, readReg_eq] using readReg_lt τcur _ t
    have h2 : 2 ^ t ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) ht.le
    omega
  refine ⟨by rcases hstg with rfl | rfl <;> rfl,
    tcStBound F n _ le_rfl hL hstk hr.le ha.le hj ht.le hsV htLe hacc, ?_⟩
  unfold tcMachine
  rcases hstg with rfl | rfl <;>
    (simp only [st0, hwEq, hbEq, hmEq, show (2 : Fin 6) ≠ 0 by decide,
        show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide,
        show (2 : Fin 6) ≠ 5 by decide, show (4 : Fin 6) ≠ 0 by decide,
        show (4 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 3 by decide,
        show (4 : Fin 6) ≠ 5 by decide, ↓reduceIte, CatOp.scanPos_eq];
     exact (show tAddr W M B (curL - 1) r u + t ≤ catLen by omega).trans
       (le_max_right (max n W) catLen))


end CatalyticTC1Sim

end Papers.arxiv_2512_09374
