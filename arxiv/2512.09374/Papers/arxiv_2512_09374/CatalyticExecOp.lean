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

public import Papers.arxiv_2512_09374.CatalyticCombinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hardware Operation Execution for Catalytic Query Machines

This module defines the primitive hardware instruction set `CatOp` for high-level catalytic query
machines and verifies a 2-work-tape native `CatalyticOracleTM` (`execCatOpTM`) that executes any
`CatOp` encoded on work tape `0` and writes its `Option Bool` reply to work tape `1` while
restoring `tape 0 := []`, `inputPos := 1`, `catPos := 0`, and both work heads to `0`.

## Main definitions

* `Papers.arxiv_2512_09374.CatOp`, `encCatOp`, `CatOp.IsOracleFree`, `CatOp.scanPos`:
  elementary random-access input/catalytic/oracle/output instructions and their prefix-free binary
  encoding.
* `Papers.arxiv_2512_09374.execCatOpSem`: exact abstract semantics of one `CatOp`.
* `Papers.arxiv_2512_09374.ExecState`, `execCatOpTM`: 2-work-tape hardware executor with an
  in-place LSB-first binary decrementer.

## Main results

* `Papers.arxiv_2512_09374.execCatOpTM_spec`: exact correctness, time, and work-head window bound
  `(encCatOp op).length + 4` for `execCatOpTM`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Elementary Hardware Operations (`CatOp` & `encCatOp`) -/

/-- Primitive hardware operations available to a high-level `CatalyticOracleQueryMachine`. -/
inductive CatOp where
  /-- Do nothing; reply is `none`. -/
  | nop
  /-- Emit one bit to the write-only output tape; reply is `none`. -/
  | emitBit (b : Bool)
  /-- Append one bit to the write-only oracle query buffer; reply is `none`. -/
  | pushQuery (b : Bool)
  /-- Query the oracle on `queryBuf` (clearing `queryBuf`); reply is `some (queryBuf ∈ A)`. -/
  | askOracle
  /-- Read bit `pos` of `input`; reply is `input[pos]?`. -/
  | readInput (pos : ℕ)
  /-- Read bit `pos` of `catTape`; reply is `some (catTape pos)` if `pos < catLen`, else `none`. -/
  | readCat (pos : ℕ)
  /-- Write `b` at position `pos` of `catTape` (if `pos < catLen`); reply is `none`. -/
  | writeCat (pos : ℕ) (b : Bool)
  deriving DecidableEq

/-- Prefix-free binary encoding of `CatOp` (3-bit opcode + LSB-first `Nat.bits` / 1-bit payload). -/
@[expose] def encCatOp : CatOp ↪ List Bool where
  toFun
    | .nop => [false, false, false]
    | .emitBit b => [false, false, true, b]
    | .pushQuery b => [false, true, false, b]
    | .askOracle => [false, true, true]
    | .readInput pos => [true, false, false] ++ encNat pos
    | .readCat pos => [true, false, true] ++ encNat pos
    | .writeCat pos b => [true, true, b] ++ encNat pos
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true,
      reduceCtorEq] at h
    all_goals first
      | rfl
      | (subst h; rfl)
      | (exact congrArg _ (encNat.injective h))
      | (obtain ⟨rfl, hp⟩ := h; exact congrArg (fun n => CatOp.writeCat n _) (encNat.injective hp))

/-- Whether a `CatOp` is allowed in an oracle-free catalytic machine. -/
@[expose] def CatOp.IsOracleFree : CatOp → Prop
  | .askOracle => False
  | _ => True

/-- The scan position of a `CatOp` (`0` for non-scanning ops). -/
@[expose] def CatOp.scanPos : CatOp → ℕ
  | .readInput pos => pos
  | .readCat pos => pos
  | .writeCat pos _ => pos
  | _ => 0

namespace ComputableInSpace

open Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

theorem budget_catOp_nop : ComputableInSpace (fun _ : α => CatOp.nop) encIn encCatOp Bs :=
  budget_const CatOp.nop

theorem budget_catOp_askOracle :
    ComputableInSpace (fun _ : α => CatOp.askOracle) encIn encCatOp Bs :=
  budget_const CatOp.askOracle

theorem budget_catOp_emitBit {b : α → Bool} (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => CatOp.emitBit (b x)) encIn encCatOp Bs :=
  budget_finite (encC := encCatOp) CatOp.emitBit hb

theorem budget_catOp_pushQuery {b : α → Bool} (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => CatOp.pushQuery (b x)) encIn encCatOp Bs :=
  budget_finite (encC := encCatOp) CatOp.pushQuery hb

theorem budget_catOp_readInput {pos : α → ℕ} (hpos : ComputableInSpace pos encIn encNat Bs) :
    ComputableInSpace (fun x => CatOp.readInput (pos x)) encIn encCatOp Bs :=
  (append (budget_const (encB := encBits) [true, false, false]) hpos
    (g := fun x => CatOp.readInput (pos x)) fun _ => rfl).weaken (.add (.refl _) (.refl _))

theorem budget_catOp_readCat {pos : α → ℕ} (hpos : ComputableInSpace pos encIn encNat Bs) :
    ComputableInSpace (fun x => CatOp.readCat (pos x)) encIn encCatOp Bs :=
  (append (budget_const (encB := encBits) [true, false, true]) hpos
    (g := fun x => CatOp.readCat (pos x)) fun _ => rfl).weaken (.add (.refl _) (.refl _))

theorem budget_catOp_writeCat {pos : α → ℕ} {b : α → Bool}
    (hpos : ComputableInSpace pos encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => CatOp.writeCat (pos x) (b x)) encIn encCatOp Bs := by
  have hpre : ComputableInSpace (fun x => [true, true, b x]) encIn encBits Bs :=
    budget_finite (encC := encBits) (fun bit : Bool => [true, true, bit]) hb
  exact (append hpre hpos (g := fun x => CatOp.writeCat (pos x) (b x)) fun _ => rfl).weaken
    (.add (.refl _) (.refl _))

end ComputableInSpace

/-! ### Hardware Executor `execCatOpTM` -/

/-- Semantics of executing one `CatOp` on `(input, τ, qb, out)`: returns the updated
`(τ', qb', out', reply)`. -/
@[expose] noncomputable def execCatOpSem (A : Set (List Bool)) {catLen : ℕ}
    (input : List Bool) (τ : Fin catLen → Bool) (qb out : List Bool) :
    CatOp → (Fin catLen → Bool) × List Bool × List Bool × Option Bool
  | .nop => (τ, qb, out, none)
  | .emitBit b => (τ, qb, out ++ [b], none)
  | .pushQuery b => (τ, qb ++ [b], out, none)
  | .askOracle => (τ, [], out, some (@decide (qb ∈ A) (Classical.propDecidable _)))
  | .readInput pos => (τ, qb, out, input[pos]?)
  | .readCat pos =>
    (τ, qb, out, if h : pos < catLen then some (τ ⟨pos, h⟩) else none)
  | .writeCat pos b =>
    (if h : pos < catLen then Function.update τ ⟨pos, h⟩ b else τ, qb, out, none)

/-- Control states for the 2-work-tape `execCatOpTM` hardware execution machine (`tape 0` holds
`encCatOp op` and is cleared back to `[]`; `tape 1` starts blank and receives `reply.toList`). -/
inductive ExecState where
  | r0 | r1 (b0 : Bool) | r2 (b0 b1 : Bool)
  | doEmit | doPush | doOracle | oracleWrite (b : Bool)
  | catEnter (isWrite : Bool) (wbit : Bool)
  | decScan (kind : Fin 3) (wbit : Bool)
  | decBack (kind : Fin 3) (wbit : Bool)
  | eraseScan (kind : Fin 3) (wbit : Bool)
  | eraseLeft1 (kind : Fin 3) (wbit : Bool)
  | eraseLeft2 (kind : Fin 3) (wbit : Bool)
  | actAndStartRewind (kind : Fin 3) (wbit : Bool)
  | rewInputWalk
  | rewCatWalk
  | rewOp3 | rewOp2 | rewOp1
  deriving DecidableEq

instance instFiniteExecState : Finite ExecState := by
  let enc : ExecState → Fin 16 × Bool × Bool × Fin 3 := fun s =>
    match s with
    | .r0 => (0, false, false, 0)
    | .r1 b0 => (1, b0, false, 0)
    | .r2 b0 b1 => (2, b0, b1, 0)
    | .doEmit => (3, false, false, 0)
    | .doPush => (4, false, false, 0)
    | .doOracle => (5, false, false, 0)
    | .oracleWrite b => (6, b, false, 0)
    | .catEnter iw wb => (7, iw, wb, 0)
    | .decScan k wb => (8, wb, false, k)
    | .decBack k wb => (9, wb, false, k)
    | .eraseScan k wb => (10, wb, false, k)
    | .eraseLeft1 k wb => (11, wb, false, k)
    | .eraseLeft2 k wb => (12, wb, false, k)
    | .actAndStartRewind k wb => (13, wb, false, k)
    | .rewInputWalk => (14, false, false, 0)
    | .rewCatWalk => (15, false, false, 0)
    | .rewOp3 => (0, true, false, 0)
    | .rewOp2 => (0, false, true, 0)
    | .rewOp1 => (0, true, true, 0)
  exact Finite.of_injective enc fun a b h => by cases a <;> cases b <;> simp_all [enc]

/-- Helper constructing a non-query `CatalyticOracleAction` for `execCatOpTM`. -/
@[expose] def mkStep (inpM : SignType) (w0 : Option (Option Bool) × SignType)
    (w1 : Option (Option Bool) × SignType) (out : Option Bool) (catW : Option Bool)
    (catM : SignType) (qb : Option Bool) (st : Option ExecState) :
    CatalyticOracleAction 2 ExecState :=
  .step
    { base := { inputTape := inpM, workTapes := ![w0, w1], output := out, state := st }
      catWrite := catW
      catMove := catM }
    qb

/-- Two-tape native `CatalyticOracleTM` executing any `CatOp` encoded on work tape `0` and writing
its `Option Bool` reply to work tape `1` (`[]` / `[false]` / `[true]`), restoring `tape 0 := []`,
`inputPos := 1`, `catPos := 0`, and all work heads to `0`. When `allowOracle = false`, `.askOracle`
never issues a `.query` action, keeping the machine `IsOracleFree`. -/
@[expose] def execCatOpTM (allowOracle : Bool) : CatalyticOracleTM 2 ExecState where
  q₀ := .r0
  tr q inp work cat :=
    let s0 := work 0
    match q with
    | .r0 =>
      mkStep 0 (some none, 1) (none, 0) none none 0 none (some (.r1 (s0.getD false)))
    | .r1 b0 =>
      mkStep 0 (some none, 1) (none, 0) none none 0 none (some (.r2 b0 (s0.getD false)))
    | .r2 b0 b1 =>
      let b2 := s0.getD false
      let next : ExecState :=
        if !b0 then
          if !b1 then (if !b2 then .rewOp3 else .doEmit)
          else (if !b2 then .doPush else .doOracle)
        else
          if !b1 then (if !b2 then .decScan 0 false else .catEnter false false)
          else .catEnter true b2
      mkStep 0 (some none, 1) (none, 0) none none 0 none (some next)
    | .doEmit =>
      mkStep 0 (some none, -1) (none, 0) (some (s0.getD false)) none 0 none (some .rewOp2)
    | .doPush =>
      mkStep 0 (some none, -1) (none, 0) none none 0 (some (s0.getD false)) (some .rewOp2)
    | .doOracle =>
      if allowOracle then .query (.oracleWrite false) (.oracleWrite true)
      else mkStep 0 (none, -1) (none, 0) none none 0 none (some .rewOp2)
    | .oracleWrite b =>
      mkStep 0 (none, -1) (some (some b), 0) none none 0 none (some .rewOp2)
    | .catEnter isWrite wb =>
      mkStep 0 (none, 0) (none, 0) none none 1 none
        (some (.decScan (if isWrite then 2 else 1) wb))
    | .decScan kind wb =>
      match s0 with
      | some false =>
        mkStep 0 (some (some true), 1) (none, 0) none none 0 none (some (.decScan kind wb))
      | some true =>
        let inpM : SignType := if kind = 0 then 1 else 0
        let catM : SignType := if kind = 0 then 0 else 1
        mkStep inpM (some (some false), -1) (none, 0) none none catM none
          (some (.decBack kind wb))
      | none =>
        mkStep 0 (none, -1) (none, 0) none none 0 none (some (.eraseScan kind wb))
    | .decBack kind wb =>
      match s0 with
      | some _ => mkStep 0 (none, -1) (none, 0) none none 0 none (some (.decBack kind wb))
      | none => mkStep 0 (none, 1) (none, 0) none none 0 none (some (.decScan kind wb))
    | .eraseScan kind wb =>
      match s0 with
      | some _ => mkStep 0 (some none, -1) (none, 0) none none 0 none (some (.eraseScan kind wb))
      | none => mkStep 0 (none, -1) (none, 0) none none 0 none (some (.eraseLeft1 kind wb))
    | .eraseLeft1 kind wb =>
      mkStep 0 (none, -1) (none, 0) none none 0 none (some (.eraseLeft2 kind wb))
    | .eraseLeft2 kind wb =>
      mkStep 0 (none, 0) (none, 0) none none 0 none (some (.actAndStartRewind kind wb))
    | .actAndStartRewind kind wb =>
      if kind = 0 then
        mkStep (-1) (none, 0) (match inp with | none => (none, 0) | some b => (some (some b), 0))
          none none 0 none (some .rewInputWalk)
      else if kind = 1 then
        mkStep 0 (none, 0) (match cat with | none => (none, 0) | some b => (some (some b), 0))
          none none (-1) none (some .rewCatWalk)
      else
        mkStep 0 (none, 0) (none, 0) none (some wb) (-1) none (some .rewCatWalk)
    | .rewInputWalk =>
      match inp with
      | some _ => mkStep (-1) (none, 0) (none, 0) none none 0 none (some .rewInputWalk)
      | none => mkStep 1 (none, 0) (none, 0) none none 0 none none
    | .rewCatWalk =>
      match cat with
      | some _ => mkStep 0 (none, 0) (none, 0) none none (-1) none (some .rewCatWalk)
      | none => mkStep 0 (none, 0) (none, 0) none none 0 none none
    | .rewOp3 => mkStep 0 (none, -1) (none, 0) none none 0 none (some .rewOp2)
    | .rewOp2 => mkStep 0 (none, -1) (none, 0) none none 0 none (some .rewOp1)
    | .rewOp1 => mkStep 0 (none, -1) (none, 0) none none 0 none none

theorem isOracleFree_execCatOpTM_false : (execCatOpTM false).IsOracleFree := by
  intro q inp work cat n y htr
  cases q <;> simp only [execCatOpTM, mkStep, Bool.false_eq_true, ↓reduceIte] at htr
  all_goals first
    | cases htr
    | (rcases h0 : work 0 with _ | (_ | _) <;> simp only [h0] at htr <;> cases htr)
    | (split_ifs at htr)
    | (cases inp <;> cases htr)
    | (cases cat <;> cases htr)

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

private theorem bitsVal_natBits (n : ℕ) : bitsVal n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsVal]
  | bit b n ih =>
    cases b with
    | false =>
      by_cases hn : n = 0
      · subst hn; simp [bitsVal]
      · rw [Nat.bits_append_bit n false (fun h => absurd h hn)]
        simp [bitsVal, ih, Nat.bit]
    | true =>
      rw [Nat.bits_append_bit n true (by simp)]
      simp [bitsVal, ih, Nat.bit]; omega

/-- Tape holding `w` shifted to start at cell `3` (blank everywhere else). -/
private def shiftedTape (w : List Bool) : ℤ → Option Bool :=
  fun z => if 3 ≤ z then w[(z - 3).toNat]? else none

private theorem shiftedTape_at (w : List Bool) (j : ℕ) :
    shiftedTape w ((3 + j : ℕ) : ℤ) = w[j]? := by
  simp [shiftedTape]

private theorem shiftedTape_lt3 (w : List Bool) {z : ℤ} (hz : z < 3) :
    shiftedTape w z = none := by
  simp [shiftedTape, show ¬ (3 : ℤ) ≤ z by omega]

private theorem shiftedTape_update_ge (w : List Bool) (j : ℕ) (hj : j < w.length) (b : Bool) :
    Function.update (shiftedTape w) ((3 + j : ℕ) : ℤ) (some b) =
      shiftedTape (w.set j b) := by
  funext z
  by_cases hz : z = ((3 + j : ℕ) : ℤ)
  · subst hz; simp [shiftedTape, hj]
  · rw [Function.update_of_ne hz]
    unfold shiftedTape
    split_ifs with h3
    · rw [List.getElem?_set_ne (by omega)]
    · rfl

private theorem shiftedTape_erase_last (w : List Bool) (b : Bool) :
    Function.update (shiftedTape (w ++ [b])) ((3 + w.length : ℕ) : ℤ) none =
      shiftedTape w := by
  funext z
  by_cases hz : z = ((3 + w.length : ℕ) : ℤ)
  · subst hz; simp [shiftedTape]
  · rw [Function.update_of_ne hz]
    unfold shiftedTape
    split_ifs with h3
    · by_cases hlt : (z - 3).toNat < w.length
      · rw [List.getElem?_append_left hlt]
      · have hgt : w.length < (z - 3).toNat := by omega
        have hlen : (w ++ [b]).length = w.length + 1 := by simp
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rfl

private theorem shiftedTape_nil : shiftedTape [] = fun _ => none := by
  funext z; simp [shiftedTape]

private theorem tapeOfList_drop3 (b0 b1 b2 : Bool) (rest : List Bool) :
    Function.update
      (Function.update
        (Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none) 1 none) 2 none =
      shiftedTape rest := by
  funext z
  by_cases h2 : z = 2
  · subst h2; simp [shiftedTape]
  · by_cases h1 : z = 1
    · subst h1; simp [shiftedTape]
    · by_cases h0 : z = 0
      · subst h0; simp [shiftedTape]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
        cases z with
        | negSucc n =>
          simp [tapeOfList, shiftedTape, show ¬ (3 : ℤ) ≤ Int.negSucc n by omega]
        | ofNat n =>
          simp only [Int.ofNat_eq_natCast] at h0 h1 h2
          have hge : 3 ≤ n := by omega
          simp only [shiftedTape, Int.ofNat_eq_natCast, show (3 : ℤ) ≤ (n : ℤ) by omega,
            ↓reduceIte, tapeOfList_ofNat]
          have hsub : ((n : ℤ) - 3).toNat = n - 3 := by omega
          rw [hsub]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
          simp [Nat.add_comm]

private theorem exec_confined1 {input : List Bool} {catLen : ℕ}
    {A : Set (List Bool)} {allowOracle : Bool}
    {c₁ c₂ : CatalyticOracleCfg 2 ExecState input catLen} {r : ℕ}
    (hs : (execCatOpTM allowOracle).step A c₁ = c₂)
    (hr₁ : ∀ i : Fin 2, (c₁.base.tapes.workTapePos i).natAbs ≤ r)
    (hr₂ : ∀ i : Fin 2, (c₂.base.tapes.workTapePos i).natAbs ≤ r) :
    CatConfined A (execCatOpTM allowOracle) c₁ c₂ 1 r := by
  refine ⟨by rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hs],
    fun j hj i => ?_⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact hr₁ i
  · rw [CatalyticOracleTM.runFrom_succ, CatalyticOracleTM.runFrom_zero, hs]; exact hr₂ i

private theorem exec_rewOp_step {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool)
    (cp : Fin (catLen + 2)) (s₁ : ExecState) (s₂ : Option ExecState) (p₁ p₂ : ℤ)
    (hp₁ : p₁.natAbs ≤ 3) (hp₂ : p₂.natAbs ≤ 3) (hstep : p₁ - 1 = p₂)
    (htr : ∀ inp work cat,
      (execCatOpTM allowOracle).tr s₁ inp work cat =
        mkStep 0 (none, -1) (none, 0) none none 0 none s₂) :
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some s₁, ip, ![t0, t1], ![p₁, 0], out⟩, τ, cp⟩, qb⟩
      ⟨⟨⟨s₂, ip, ![t0, t1], ![p₂, 0], out⟩, τ, cp⟩, qb⟩ 1 3 := by
  refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp [hp₁])
    (fun i => by fin_cases i <;> simp [hp₂])
  dsimp only [CatalyticOracleTM.step_eq]
  simp only [htr, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
    Option.toList, List.append_nil, moveInputPos_zero]
  refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp; omega

private theorem exec_rewOp1 {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool)
    (cp : Fin (catLen + 2)) :
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some .rewOp1, ip, ![t0, t1], ![1, 0], out⟩, τ, cp⟩, qb⟩
      ⟨⟨⟨none, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩ 1 3 :=
  exec_rewOp_step A allowOracle ip t0 t1 out qb τ cp .rewOp1 none 1 0
    (by decide) (by decide) rfl (fun _ _ _ => rfl)

private theorem exec_rewOp2 {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool)
    (cp : Fin (catLen + 2)) :
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some .rewOp2, ip, ![t0, t1], ![2, 0], out⟩, τ, cp⟩, qb⟩
      ⟨⟨⟨none, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩ 2 3 := by
  have h1 := exec_rewOp_step A allowOracle ip t0 t1 out qb τ cp .rewOp2 (some .rewOp1) 2 1
    (by decide) (by decide) rfl (fun _ _ _ => rfl)
  simpa [max_self] using h1.trans (exec_rewOp1 A allowOracle ip t0 t1 out qb τ cp)

private theorem exec_rewOp3 {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool)
    (cp : Fin (catLen + 2)) :
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some .rewOp3, ip, ![t0, t1], ![3, 0], out⟩, τ, cp⟩, qb⟩
      ⟨⟨⟨none, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩ 3 3 := by
  have h1 := exec_rewOp_step A allowOracle ip t0 t1 out qb τ cp .rewOp3 (some .rewOp2) 3 2
    (by decide) (by decide) rfl (fun _ _ _ => rfl)
  simpa [max_self] using h1.trans (exec_rewOp2 A allowOracle ip t0 t1 out qb τ cp)

private theorem exec_rewInputWalk {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (t0 t1 : ℤ → Option Bool)
    (out qb : List Bool) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) :
    ∀ (ip : Fin (input.length + 2)), ip.val ≤ input.length →
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some .rewInputWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨none, 1, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩ (ip.val + 1) 0 := by
  intro ip hip
  induction hj : ip.val generalizing ip with
  | zero =>
    obtain rfl : ip = 0 := Fin.ext hj
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
    have hinp : (⟨some ExecState.rewInputWalk, (0 : Fin (input.length + 2)),
        ![t0, t1], ![0, 0], out⟩ : Cfg 2 Bool ExecState input).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl rfl)
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [hinp, execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
      Option.toList, List.append_nil, moveInputPos_zero]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) rfl rfl) rfl
    · exact moveInputPos_pos_of_ne_right 0 (by simp)
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp
  | succ m ih =>
    have hm_lt : m < input.length := by omega
    have h1 : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some .rewInputWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some .rewInputWalk, ⟨m, by omega⟩, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩ 1 0 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      have hinp : (⟨some ExecState.rewInputWalk, ip, ![t0, t1], ![0, 0], out⟩ :
          Cfg 2 Bool ExecState input).inputSymbol = some input[m] :=
        inputSymbolInner m (by dsimp only; omega) hm_lt
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [hinp, execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) rfl rfl) rfl
      · ext; dsimp only
        have hv := val_moveInputPos_eq ip (-1); simp [SignType.cast] at hv; omega
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
    simpa [Nat.add_comm, max_self] using h1.trans (ih ⟨m, by omega⟩ (by simp; omega) rfl)

private theorem exec_rewCatWalk {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool) :
    ∀ (cp : Fin (catLen + 2)), cp.val ≤ catLen →
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some .rewCatWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨none, ip, ![t0, t1], ![0, 0], out⟩, τ, 0⟩, qb⟩ (cp.val + 1) 0 := by
  intro cp hcp
  induction hj : cp.val generalizing cp with
  | zero =>
    obtain rfl : cp = 0 := Fin.ext hj
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
    have hcs : (⟨⟨some ExecState.rewCatWalk, ip, ![t0, t1], ![0, 0], out⟩,
        τ, (0 : Fin (catLen + 2))⟩ : CatalyticCfg 2 ExecState input catLen).catSymbol = none :=
      CatalyticCfg.catSymbol_zero rfl
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [hcs, execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
      Option.toList, List.append_nil, moveInputPos_zero]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl <;>
      (funext i; fin_cases i <;> simp)
  | succ m ih =>
    have hm_lt : m < catLen := by omega
    have h1 : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some .rewCatWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some .rewCatWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, ⟨m, by omega⟩⟩, qb⟩ 1 0 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      have hcs : (⟨⟨some ExecState.rewCatWalk, ip, ![t0, t1], ![0, 0], out⟩, τ, cp⟩ :
          CatalyticCfg 2 ExecState input catLen).catSymbol = some (τ ⟨m, hm_lt⟩) :=
        CatalyticCfg.catSymbol_inner m hj hm_lt
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [hcs, execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl ?_) rfl
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
      · ext; dsimp only
        have hv := val_moveInputPos_eq cp (-1); simp [SignType.cast] at hv; omega
    simpa [Nat.add_comm, max_self] using h1.trans (ih ⟨m, by omega⟩ (by simp; omega) rfl)

private theorem exec_tape0_step {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (ip : Fin (input.length + 2))
    (t0 t0' t1 : ℤ → Option Bool) (p0 p0' : ℤ) (out qb : List Bool)
    (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) (r : ℕ)
    (s₁ : ExecState) (s₂ : Option ExecState) (wr0 : Option (Option Bool)) (mv0 : SignType)
    (hr1 : p0.natAbs ≤ r) (hr2 : p0'.natAbs ≤ r)
    (ht0 : (match wr0 with | none => t0 | some s => Function.update t0 p0 s) = t0')
    (hp0 : p0 + mv0 = p0')
    (htr : ∀ inp cat, (execCatOpTM allowOracle).tr s₁ inp ![t0 p0, t1 0] cat =
      mkStep 0 (wr0, mv0) (none, 0) none none 0 none s₂) :
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some s₁, ip, ![t0, t1], ![p0, 0], out⟩, τ, cp⟩, qb⟩
      ⟨⟨⟨s₂, ip, ![t0', t1], ![p0', 0], out⟩, τ, cp⟩, qb⟩ 1 r := by
  refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp [hr1])
    (fun i => by fin_cases i <;> simp [hr2])
  dsimp only [CatalyticOracleTM.step_eq]
  have hws : (⟨some s₁, ip, ![t0, t1], ![p0, 0], out⟩ :
      Cfg 2 Bool ExecState input).workTapeSymbols = ![t0 p0, t1 0] := by
    funext i; fin_cases i <;> rfl
  simp only [hws, htr, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
    Option.toList, List.append_nil, moveInputPos_zero]
  refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
  · funext i; fin_cases i
    · cases wr0 with
      | none => simpa using ht0
      | some s =>
        rw [← ht0]; funext z; by_cases hz : z = p0
        · subst hz; simp [Function.update]
        · simp [Function.update, hz]
    · simp
  · funext i; fin_cases i
    · simpa [SignType.cast] using hp0
    · simp

private theorem exec_decBack {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (kind : Fin 3) (wb : Bool)
    (ip : Fin (input.length + 2)) (w : List Bool) (t1 : ℤ → Option Bool)
    (out qb : List Bool) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) :
    ∀ j, j ≤ w.length →
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.decBack kind wb), ip, ![shiftedTape w, t1], ![((2 + j : ℕ) : ℤ), 0], out⟩,
          τ, cp⟩, qb⟩
        ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape w, t1], ![3, 0], out⟩, τ, cp⟩, qb⟩
        (j + 1) (w.length + 3) := by
  intro j hj
  induction j with
  | zero =>
    have hs0 : shiftedTape w ((2 : ℕ) : ℤ) = none := shiftedTape_lt3 w (by omega)
    exact exec_tape0_step A allowOracle ip (shiftedTape w) (shiftedTape w) t1
      ((2 + 0 : ℕ) : ℤ) 3 out qb τ cp (w.length + 3) (.decBack kind wb) (some (.decScan kind wb))
      none 1 (by simp) (by simp) rfl (by simp [SignType.cast])
      (fun _ _ => by dsimp only [execCatOpTM]; rw [hs0]; rfl)
  | succ j ih =>
    have hpos : ((2 + (j + 1) : ℕ) : ℤ) = ((3 + j : ℕ) : ℤ) := by omega
    have hs0 : shiftedTape w ((2 + (j + 1) : ℕ) : ℤ) = some (w[j]'(by omega)) := by
      rw [hpos, shiftedTape_at, List.getElem?_eq_getElem (by omega)]
    have h1 := exec_tape0_step A allowOracle ip (shiftedTape w) (shiftedTape w) t1
      ((2 + (j + 1) : ℕ) : ℤ) ((2 + j : ℕ) : ℤ) out qb τ cp (w.length + 3)
      (.decBack kind wb) (some (.decBack kind wb)) none (-1)
      (by simp; omega) (by simp; omega) rfl (by simp [SignType.cast]; omega)
      (fun _ _ => by dsimp only [execCatOpTM]; rw [hs0]; rfl)
    simpa [Nat.add_comm, max_self] using h1.trans (ih (by omega))

private theorem exec_eraseScan {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (kind : Fin 3) (wb : Bool)
    (ip : Fin (input.length + 2)) (t1 : ℤ → Option Bool)
    (out qb : List Bool) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) :
    ∀ w : List Bool,
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.eraseScan kind wb), ip, ![shiftedTape w, t1],
            ![((2 + w.length : ℕ) : ℤ), 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some (.eraseLeft1 kind wb), ip, ![fun _ => none, t1], ![1, 0], out⟩, τ, cp⟩, qb⟩
        (w.length + 1) (w.length + 3) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    have hs0 : shiftedTape [] ((2 + ([] : List Bool).length : ℕ) : ℤ) = none :=
      shiftedTape_lt3 [] (by simp)
    exact exec_tape0_step A allowOracle ip (shiftedTape []) (fun _ => none) t1
      ((2 + ([] : List Bool).length : ℕ) : ℤ) 1 out qb τ cp (([] : List Bool).length + 3)
      (.eraseScan kind wb) (some (.eraseLeft1 kind wb)) none (-1)
      (by simp) (by simp) (by simp [shiftedTape_nil]) (by simp [SignType.cast])
      (fun _ _ => by dsimp only [execCatOpTM]; rw [hs0]; rfl)
  | append_singleton w b ih =>
    have hlen : (w ++ [b]).length = w.length + 1 := by simp
    have hpos : ((2 + (w ++ [b]).length : ℕ) : ℤ) = ((3 + w.length : ℕ) : ℤ) := by omega
    have hs0 : shiftedTape (w ++ [b]) ((2 + (w ++ [b]).length : ℕ) : ℤ) = some b := by
      rw [hpos, shiftedTape_at]; simp
    have h1 := exec_tape0_step A allowOracle ip (shiftedTape (w ++ [b])) (shiftedTape w) t1
      ((2 + (w ++ [b]).length : ℕ) : ℤ) ((2 + w.length : ℕ) : ℤ) out qb τ cp
      ((w ++ [b]).length + 3) (.eraseScan kind wb) (some (.eraseScan kind wb)) (some none) (-1)
      (by simp; omega) (by simp; omega) (by rw [hpos]; exact shiftedTape_erase_last w b)
      (by simp [SignType.cast]; omega) (fun _ _ => by dsimp only [execCatOpTM]; rw [hs0]; rfl)
    have h2 := ih.mono (r' := (w ++ [b]).length + 3) (by omega)
    simpa [hlen, Nat.add_comm, Nat.add_assoc, max_self] using h1.trans h2

private theorem exec_decWalkFalse {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (kind : Fin 3) (wb : Bool)
    (ip : Fin (input.length + 2)) (w : List Bool) (t1 : ℤ → Option Bool)
    (out qb : List Bool) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) :
    ∀ p (hp : p ≤ w.length), (∀ j (hj : j < p), w[j]'(by omega) = false) →
      ∃ (wp : List Bool) (hlen : wp.length = w.length),
        (∀ j (hj : j < w.length), wp[j]'(hlen ▸ hj) = if j < p then true else w[j]) ∧
        CatConfined A (execCatOpTM allowOracle)
          ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape w, t1], ![3, 0], out⟩, τ, cp⟩, qb⟩
          ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape wp, t1], ![((3 + p : ℕ) : ℤ), 0], out⟩,
            τ, cp⟩, qb⟩ p (w.length + 3) := by
  intro p hp hfalse
  induction p with
  | zero =>
    exact ⟨w, rfl, fun j _ => by simp,
      CatConfined.refl _ fun i => by fin_cases i <;> simp⟩
  | succ p ih =>
    obtain ⟨wp, hlen, hget, hconf⟩ := ih (by omega) (fun j hj => hfalse j (by omega))
    have hwp_p : wp[p]'(by omega) = false := by
      rw [hget p (by omega)]; simp [hfalse p (Nat.lt_succ_self p)]
    have hstep : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape wp, t1], ![((3 + p : ℕ) : ℤ), 0], out⟩,
          τ, cp⟩, qb⟩
        ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape (wp.set p true), t1],
            ![((3 + (p + 1) : ℕ) : ℤ), 0], out⟩, τ, cp⟩, qb⟩ 1 (w.length + 3) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp; omega)
        (fun i => by fin_cases i <;> simp; omega)
      have hs0 : shiftedTape wp ((3 + p : ℕ) : ℤ) = some false := by
        rw [shiftedTape_at, List.getElem?_eq_getElem (by omega), hwp_p]
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
        CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
        moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i
        · exact shiftedTape_update_ge wp p (by omega) true
        · simp
      · funext i; fin_cases i <;> simp; omega
    refine ⟨wp.set p true, by simp [hlen], fun j hj => ?_,
      by simpa [max_self] using hconf.trans hstep⟩
    by_cases hjp : j = p
    · subst j; simp [show p < p + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm hjp), hget j hj]
      have : (j < p + 1) ↔ (j < p) := by omega
      simp [this]

private theorem exec_decOne {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (kind : Fin 3) (wb : Bool)
    (ip : Fin (input.length + 2)) (w : List Bool) (v : ℕ) (hv : bitsVal w = v + 1)
    (t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool) (cp : Fin (catLen + 2)) :
    ∃ w' : List Bool, w'.length = w.length ∧ bitsVal w' = v ∧ ∃ t ≤ 2 * w.length + 2,
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape w, t1], ![3, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some (.decScan kind wb),
            if kind = 0 then moveInputPos ip 1 else ip,
            ![shiftedTape w', t1], ![3, 0], out⟩,
          τ, if kind = 0 then cp else moveInputPos cp 1⟩, qb⟩ t (w.length + 3) := by
  have hex : ∃ j, ∃ hj : j < w.length, w[j] = true := by
    by_contra hno
    push Not at hno
    have h0 : ∀ l : List Bool, (∀ j (hj : j < l.length), l[j] = false) → bitsVal l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a as ih =>
        have ha : a = false := hl 0 (by simp)
        subst ha
        simp only [bitsVal, Bool.toNat_false, zero_add]
        rw [ih fun j hj => hl (j + 1) (by simpa using hj)]
    have := h0 w fun j hj => Bool.eq_false_iff.mpr (hno j hj)
    omega
  classical
  set idx := Nat.find hex
  obtain ⟨hidx_lt, hidx_true⟩ := Nat.find_spec hex
  have hbefore : ∀ j (hj : j < idx), w[j]'(by omega) = false := fun j hj => by
    have hnot := Nat.find_min hex hj
    push Not at hnot
    exact Bool.eq_false_iff.mpr (hnot (by omega))
  obtain ⟨wp, hlen_wp, hget_wp, hwalk_idx⟩ :=
    exec_decWalkFalse A allowOracle kind wb ip w t1 out qb τ cp idx (le_of_lt hidx_lt) hbefore
  let w' := wp.set idx false
  have hlen_w' : w'.length = w.length := by simp [w', hlen_wp]
  have hval_w' : bitsVal w' = v := by
    have hadd : ∀ (l₁ l₂ : List Bool) (m : ℕ) (hl : l₁.length = l₂.length) (hm : m < l₁.length),
        (∀ j (hj : j < m), l₁[j]'(by omega) = false ∧ l₂[j]'(by omega) = true) →
        l₁[m]'hm = true → l₂[m]'(by omega) = false →
        (∀ j (hj : j < l₁.length), m < j → l₁[j] = l₂[j]'(by omega)) →
        bitsVal l₂ + 1 = bitsVal l₁ := by
      intro l₁ l₂ m
      induction m generalizing l₁ l₂ with
      | zero =>
        intro hl hm _ h1 h2 hgt
        cases l₁ with
        | nil => simp at hm
        | cons a₁ as₁ =>
          cases l₂ with
          | nil => simp at hl
          | cons a₂ as₂ =>
            simp only [List.getElem_cons_zero] at h1 h2
            subst h1; subst h2
            have heq : as₁ = as₂ := List.ext_getElem (by simpa using hl) fun j hj1 hj2 =>
              hgt (j + 1) (by simpa using hj1) (Nat.succ_pos j)
            subst heq; simp [bitsVal]; omega
      | succ m ih =>
        intro hl hm hlt h1 h2 hgt
        cases l₁ with
        | nil => simp at hm
        | cons a₁ as₁ =>
          cases l₂ with
          | nil => simp at hl
          | cons a₂ as₂ =>
            have h0 := hlt 0 (Nat.succ_pos m)
            simp only [List.getElem_cons_zero] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hrec := ih as₁ as₂ (by simpa using hl) (by simpa using hm)
              (fun j hj => hlt (j + 1) (by omega))
              (by simpa using h1) (by simpa using h2)
              (fun j hj hmj => hgt (j + 1) (by simpa using hj) (by omega))
            simp only [bitsVal, Bool.toNat_true, Bool.toNat_false]
            omega
    have := hadd w w' idx hlen_w'.symm hidx_lt
      (fun j hj => ⟨hbefore j hj, by
        simp only [w']; rw [List.getElem_set_ne (by omega), hget_wp j (by omega)]
        simp [hj]⟩)
      hidx_true (by simp [w'])
      (fun j hj hmj => by
        simp only [w']; rw [List.getElem_set_ne (by omega), hget_wp j hj]
        simp [show ¬ j < idx by omega])
    omega
  have hstep_flip : CatConfined A (execCatOpTM allowOracle)
      ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape wp, t1], ![((3 + idx : ℕ) : ℤ), 0], out⟩,
        τ, cp⟩, qb⟩
      ⟨⟨⟨some (.decBack kind wb), if kind = 0 then moveInputPos ip 1 else ip,
          ![shiftedTape w', t1], ![((2 + idx : ℕ) : ℤ), 0], out⟩,
        τ, if kind = 0 then cp else moveInputPos cp 1⟩, qb⟩ 1 (w.length + 3) := by
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp; omega)
      (fun i => by fin_cases i <;> simp; omega)
    have hwp_idx : wp[idx]'(by omega) = true := by
      rw [hget_wp idx hidx_lt]; simp only [lt_self_iff_false, ↓reduceIte]; exact hidx_true
    have hs0 : shiftedTape wp ((3 + idx : ℕ) : ℤ) = some true := by
      rw [shiftedTape_at, List.getElem?_eq_getElem (by omega), hwp_idx]
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
      CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl ?_ ?_ ?_ rfl) rfl ?_) rfl
    · split_ifs <;> simp
    · funext i; fin_cases i
      · exact shiftedTape_update_ge wp idx (by omega) false
      · simp
    · funext i; fin_cases i <;> simp; omega
    · split_ifs <;> simp
  have hback := (exec_decBack A allowOracle kind wb
    (if kind = 0 then moveInputPos ip 1 else ip) w' t1 out qb τ
    (if kind = 0 then cp else moveInputPos cp 1) idx (by omega)).mono
      (r' := w.length + 3) (by omega)
  refine ⟨w', hlen_w', hval_w', idx + 1 + (idx + 1), by omega, ?_⟩
  simpa [max_self] using (hwalk_idx.trans hstep_flip).trans hback

private theorem exec_decLoop {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (kind : Fin 3) (wb : Bool)
    (t1 : ℤ → Option Bool) (out qb : List Bool) (τ : Fin catLen → Bool) :
    ∀ (v : ℕ) (w : List Bool), bitsVal w = v →
      ∀ (ip : Fin (input.length + 2)) (cp : Fin (catLen + 2)),
      ∃ t ≤ (v + 1) * (2 * w.length + 4) + 2,
        CatConfined A (execCatOpTM allowOracle)
          ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape w, t1], ![3, 0], out⟩, τ, cp⟩, qb⟩
          ⟨⟨⟨some (.actAndStartRewind kind wb),
              if kind = 0 then (fun p => moveInputPos p 1)^[v] ip else ip,
              ![fun _ => none, t1], ![0, 0], out⟩,
            τ, if kind = 0 then cp else (fun p => moveInputPos p 1)^[v] cp⟩, qb⟩
          t (w.length + 3) := by
  intro v
  induction v with
  | zero =>
    intro w hw ip cp
    have hall : ∀ j (hj : j < w.length), w[j] = false := by
      have haux : ∀ l : List Bool, bitsVal l = 0 → ∀ j (hj : j < l.length), l[j] = false := by
        intro l hl
        induction l with
        | nil => intro j hj; simp at hj
        | cons a as ih =>
          simp only [bitsVal] at hl
          have ha : a = false := by cases a <;> simp at hl ⊢
          subst ha
          intro j hj
          cases j with
          | zero => rfl
          | succ j => exact ih (by simpa using hl) j (by simpa using hj)
      exact haux w hw
    obtain ⟨wp, hlen_wp, _, hwalk_end⟩ :=
      exec_decWalkFalse A allowOracle kind wb ip w t1 out qb τ cp w.length le_rfl
        (fun j hj => hall j hj)
    have hc_hit : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.decScan kind wb), ip, ![shiftedTape wp, t1], ![((3 + w.length : ℕ) : ℤ), 0],
            out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some (.eraseScan kind wb), ip, ![shiftedTape wp, t1], ![((2 + wp.length : ℕ) : ℤ), 0],
            out⟩, τ, cp⟩, qb⟩ 1 (w.length + 3) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp; omega)
        (fun i => by fin_cases i <;> simp; omega)
      have hs0 : shiftedTape wp ((3 + w.length : ℕ) : ℤ) = none := by
        rw [shiftedTape_at, List.getElem?_eq_none (by omega)]
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
        CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
        moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp; omega
    have hc_erase := (exec_eraseScan A allowOracle kind wb ip t1 out qb τ cp wp).mono
      (r' := w.length + 3) (by omega)
    have ha : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.eraseLeft1 kind wb), ip, ![fun _ => none, t1], ![1, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some (.eraseLeft2 kind wb), ip, ![fun _ => none, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        1 (w.length + 3) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl <;>
        (funext i; fin_cases i <;> simp)
    have hb : CatConfined A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.eraseLeft2 kind wb), ip, ![fun _ => none, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        ⟨⟨⟨some (.actAndStartRewind kind wb), ip, ![fun _ => none, t1], ![0, 0], out⟩, τ, cp⟩, qb⟩
        1 (w.length + 3) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl <;>
        (funext i; fin_cases i <;> simp)
    refine ⟨w.length + 1 + (wp.length + 1) + 2, by omega, ?_⟩
    simpa [max_self, Nat.add_assoc] using
      (((hwalk_end.trans hc_hit).trans hc_erase).trans ha).trans hb
  | succ v ih =>
    intro w hw ip cp
    obtain ⟨w', hlen', hv', t1', ht1', hc1⟩ :=
      exec_decOne A allowOracle kind wb ip w v hw t1 out qb τ cp
    obtain ⟨t2', ht2', hc2⟩ := ih w' hv' (if kind = 0 then moveInputPos ip 1 else ip)
      (if kind = 0 then cp else moveInputPos cp 1)
    have hcomp := hc1.trans (hc2.mono (r' := w.length + 3) (by omega))
    refine ⟨t1' + t2', by nlinarith, ?_⟩
    have hip_eq : (if kind = 0 then (fun p => moveInputPos p 1)^[v]
          (if kind = 0 then moveInputPos ip 1 else ip)
        else if kind = 0 then moveInputPos ip 1 else ip) =
        if kind = 0 then (fun p => moveInputPos p 1)^[v + 1] ip else ip := by
      split_ifs <;> simp [Function.iterate_succ_apply]
    have hcp_eq : (if kind = 0 then (if kind = 0 then cp else moveInputPos cp 1)
        else (fun p => moveInputPos p 1)^[v] (if kind = 0 then cp else moveInputPos cp 1)) =
        if kind = 0 then cp else (fun p => moveInputPos p 1)^[v + 1] cp := by
      split_ifs <;> simp [Function.iterate_succ_apply]
    rw [hip_eq, hcp_eq, max_self] at hcomp
    exact hcomp

private theorem iterate_moveInputPos_one {n : ℕ} (p : Fin (n + 2)) (v : ℕ) :
    ((fun q => moveInputPos q 1)^[v] p).val = min (n + 1) (p.val + v) := by
  induction v with
  | zero => have := p.isLt; simp; omega
  | succ v ih =>
    rw [Function.iterate_succ_apply']
    have hv := val_moveInputPos_eq ((fun q => moveInputPos q 1)^[v] p) 1
    simp [SignType.cast, ih] at hv; omega

private theorem exec_pre3 {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (τ : Fin catLen → Bool) (qb out : List Bool)
    (b0 b1 b2 : Bool) (rest : List Bool) :
    let next : ExecState :=
      if !b0 then
        if !b1 then (if !b2 then .rewOp3 else .doEmit)
        else (if !b2 then .doPush else .doOracle)
      else
        if !b1 then (if !b2 then .decScan 0 false else .catEnter false false)
        else .catEnter true b2
    CatConfined A (execCatOpTM allowOracle)
      ⟨⟨wordsCfg input (some .r0) ![b0 :: b1 :: b2 :: rest, []] out, τ, 0⟩, qb⟩
      ⟨⟨⟨some next, 1, ![shiftedTape rest, fun _ => none], ![3, 0], out⟩, τ, 0⟩, qb⟩
      3 (rest.length + 4) := by
  intro next
  have h0 : CatConfined (input := input) A (execCatOpTM allowOracle)
      ⟨⟨wordsCfg input (some .r0) ![b0 :: b1 :: b2 :: rest, []] out, τ, 0⟩, qb⟩
      ⟨⟨⟨some (.r1 b0), 1,
          ![Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none, fun _ => none],
          ![1, 0], out⟩, τ, 0⟩, qb⟩ 1 (rest.length + 4) := by
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp [wordsCfg])
      (fun i => by fin_cases i <;> simp)
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [wordsCfg, Cfg.workTapeSymbols, Matrix.cons_val_zero, tapeOfList_zero,
      List.head?_cons, execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
      Option.toList, List.append_nil, moveInputPos_zero, Option.getD_some]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
    · funext i; fin_cases i <;> simp [tapeOfList_nil]
    · funext i; fin_cases i <;> simp
  have h1 : CatConfined (input := input) A (execCatOpTM allowOracle)
      ⟨⟨⟨some (.r1 b0), 1,
          ![Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none, fun _ => none],
          ![1, 0], out⟩, τ, 0⟩, qb⟩
      ⟨⟨⟨some (.r2 b0 b1), 1,
          ![Function.update (Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none) 1 none,
            fun _ => none],
          ![2, 0], out⟩, τ, 0⟩, qb⟩ 1 (rest.length + 4) := by
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp)
    have hs0 : Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none 1 = some b1 := by
      rw [Function.update_of_ne (by decide)]; rfl
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
      CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
      moveInputPos_zero, Option.getD_some]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp
  have h2 : CatConfined (input := input) A (execCatOpTM allowOracle)
      ⟨⟨⟨some (.r2 b0 b1), 1,
          ![Function.update (Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none) 1 none,
            fun _ => none],
          ![2, 0], out⟩, τ, 0⟩, qb⟩
      ⟨⟨⟨some next, 1, ![shiftedTape rest, fun _ => none], ![3, 0], out⟩, τ, 0⟩, qb⟩
      1 (rest.length + 4) := by
    refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
      (fun i => by fin_cases i <;> simp)
    have hs0 : Function.update (Function.update (tapeOfList (b0 :: b1 :: b2 :: rest)) 0 none)
        1 none 2 = some b2 := by
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; rfl
    dsimp only [CatalyticOracleTM.step_eq]
    simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
      CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
      moveInputPos_zero, Option.getD_some]
    refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
    · funext i; fin_cases i
      · exact tapeOfList_drop3 b0 b1 b2 rest
      · simp
    · funext i; fin_cases i <;> simp
  simpa [max_self] using (h0.trans h1).trans h2

/-- Main correctness & resource bound for `execCatOpTM`: started with `encCatOp op` on tape `0`,
blank tape `1`, `inputPos = 1`, `catPos = 0`, it halts with blank tape `0`, `reply.toList` on tape
`1`, updated `(τ', qb', out')`, `inputPos = 1`, `catPos = 0`, in time
`≤ (op.scanPos + 1) * (2 * (encCatOp op).length + 4) + input.length + catLen + 20` and window
`≤ (encCatOp op).length + 4`. -/
theorem execCatOpTM_spec {input : List Bool} {catLen : ℕ}
    (A : Set (List Bool)) (allowOracle : Bool) (op : CatOp)
    (hallow : allowOracle = true ∨ op.IsOracleFree)
    (τ : Fin catLen → Bool) (qb out : List Bool) :
    let res := execCatOpSem A input τ qb out op
    ∃ t ≤ (op.scanPos + 1) * (2 * (encCatOp op).length + 4) + input.length + catLen + 20,
      CatConfined A (execCatOpTM allowOracle)
        ⟨⟨wordsCfg input (some (execCatOpTM allowOracle).q₀) ![encCatOp op, []] out, τ, 0⟩, qb⟩
        ⟨⟨wordsCfg input none ![[], res.2.2.2.toList] res.2.2.1, res.1, 0⟩, res.2.1⟩
        t ((encCatOp op).length + 4) := by
  classical
  have hwcfg : ∀ (r : Option Bool) (o : List Bool),
      wordsCfg input (none : Option ExecState) ![[], r.toList] o =
        ⟨none, 1, ![fun _ => none,
          Option.elim r (fun _ => none) (fun b => Function.update (fun _ => none) 0 (some b))],
          ![0, 0], o⟩ := by
    intro r o
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · funext i; fin_cases i
      · simp [wordsCfg, tapeOfList_nil]
      · cases r with
        | none => simp [wordsCfg, tapeOfList_nil]
        | some b =>
          funext z
          change tapeOfList [b] z = Function.update (fun _ => none) 0 (some b) z
          cases z with
          | negSucc n => simp [tapeOfList]
          | ofNat n =>
            cases n with
            | zero => simp [tapeOfList]
            | succ n =>
              rw [Function.update_of_ne (by simp [Int.ofNat_eq_natCast]; omega)]
              simp [tapeOfList]
    · funext i; fin_cases i <;> rfl
  have hwcfg_none : ∀ (o : List Bool),
      wordsCfg input (none : Option ExecState) ![[], []] o =
        ⟨none, 1, ![fun _ => none, fun _ => none], ![0, 0], o⟩ := fun o => hwcfg none o
  have hwcfg_some : ∀ (b : Bool) (o : List Bool),
      wordsCfg input (none : Option ExecState) ![[], [b]] o =
        ⟨none, 1, ![fun _ => none, Function.update (fun _ => none) 0 (some b)], ![0, 0], o⟩ :=
    fun b o => hwcfg (some b) o
  have hq0 : (execCatOpTM allowOracle).q₀ = .r0 := rfl
  cases op with
  | nop =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out false false false []
    have h2 := (exec_rewOp3 (input := input) A allowOracle 1 (fun _ => none) (fun _ => none)
      out qb τ 0).mono (r' := 7) (by omega)
    refine ⟨6, by simp [encCatOp, CatOp.scanPos], ?_⟩
    have htot := (h1.mono (r' := 7) (by simp)).trans (by simpa [shiftedTape_nil] using h2)
    simp only [Nat.reduceAdd, max_self] at htot
    rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg_none] using htot
  | emitBit b =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out false false true [b]
    have h2 : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some .doEmit, 1, ![shiftedTape [b], fun _ => none], ![3, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some .rewOp2, 1, ![fun _ => none, fun _ => none], ![2, 0], out ++ [b]⟩, τ, 0⟩, qb⟩
        1 8 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      have hs0 : shiftedTape [b] 3 = some b := by simpa using shiftedTape_at [b] 0
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
        CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
        moveInputPos_zero, Option.getD_some]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i
        · simpa [shiftedTape_nil] using shiftedTape_erase_last [] b
        · simp
      · funext i; fin_cases i <;> simp
    have h3 := (exec_rewOp2 (input := input) A allowOracle 1 (fun _ => none) (fun _ => none)
      (out ++ [b]) qb τ 0).mono (r' := 8) (by omega)
    refine ⟨6, by simp [encCatOp, CatOp.scanPos], ?_⟩
    have htot := ((h1.mono (r' := 8) (by simp)).trans h2).trans h3
    simp only [Nat.reduceAdd, max_self] at htot
    rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg_none] using htot
  | pushQuery b =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out false true false [b]
    have h2 : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some .doPush, 1, ![shiftedTape [b], fun _ => none], ![3, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some .rewOp2, 1, ![fun _ => none, fun _ => none], ![2, 0], out⟩, τ, 0⟩, qb ++ [b]⟩
        1 8 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      have hs0 : shiftedTape [b] 3 = some b := by simpa using shiftedTape_at [b] 0
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [Cfg.workTapeSymbols, Matrix.cons_val_zero, hs0, execCatOpTM, mkStep,
        CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
        moveInputPos_zero, Option.getD_some]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i
        · simpa [shiftedTape_nil] using shiftedTape_erase_last [] b
        · simp
      · funext i; fin_cases i <;> simp
    have h3 := (exec_rewOp2 (input := input) A allowOracle 1 (fun _ => none) (fun _ => none)
      out (qb ++ [b]) τ 0).mono (r' := 8) (by omega)
    refine ⟨6, by simp [encCatOp, CatOp.scanPos], ?_⟩
    have htot := ((h1.mono (r' := 8) (by simp)).trans h2).trans h3
    simp only [Nat.reduceAdd, max_self] at htot
    rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg_none] using htot
  | askOracle =>
    have hall : allowOracle = true := hallow.resolve_right not_false
    subst hall
    have h1 := exec_pre3 (input := input) A true τ qb out false true true []
    let ans := decide (qb ∈ A)
    have h2a : CatConfined (input := input) A (execCatOpTM true)
        ⟨⟨⟨some .doOracle, 1, ![fun _ => none, fun _ => none], ![3, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some (.oracleWrite ans), 1, ![fun _ => none, fun _ => none], ![3, 0], out⟩, τ, 0⟩, []⟩
        1 7 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, ↓reduceIte, ans]
      by_cases hmem : qb ∈ A <;> simp [hmem]
    have h2b : CatConfined (input := input) A (execCatOpTM true)
        ⟨⟨⟨some (.oracleWrite ans), 1, ![fun _ => none, fun _ => none], ![3, 0], out⟩, τ, 0⟩, []⟩
        ⟨⟨⟨some .rewOp2, 1, ![fun _ => none, Function.update (fun _ => none) 0 (some ans)],
          ![2, 0], out⟩, τ, 0⟩, []⟩ 1 7 := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl <;>
        (funext i; fin_cases i <;> simp)
    have h3 := (exec_rewOp2 (input := input) A true 1 (fun _ => none)
      (Function.update (fun _ => none) 0 (some ans)) out [] τ 0).mono (r' := 7) (by omega)
    refine ⟨7, by simp [encCatOp, CatOp.scanPos], ?_⟩
    have htot := (((h1.mono (r' := 7) (by simp)).trans
      (by simpa [shiftedTape_nil] using h2a)).trans h2b).trans h3
    simp only [Nat.reduceAdd, max_self] at htot
    rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg_some, ans] using htot
  | readInput pos =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out true false false (encNat pos)
    obtain ⟨tdec, htdec, h2⟩ := exec_decLoop (input := input) A allowOracle 0 false (fun _ => none)
      out qb τ pos (encNat pos) (bitsVal_natBits pos) 1 0
    set ip' := (fun p : Fin (input.length + 2) => moveInputPos p 1)^[pos] 1
    have hip'_val : ip'.val = min (input.length + 1) (1 + pos) := by
      simpa [ip'] using iterate_moveInputPos_one (1 : Fin (input.length + 2)) pos
    have hinp_eq : (⟨some (ExecState.actAndStartRewind 0 false), ip',
        ![fun _ => none, fun _ => none], ![0, 0], out⟩ :
        Cfg 2 Bool ExecState input).inputSymbol = input[pos]? := by
      by_cases hlt : pos < input.length
      · rw [List.getElem?_eq_getElem hlt]
        exact inputSymbolInner pos (by simp [hip'_val]; omega) hlt
      · rw [List.getElem?_eq_none (by omega)]
        exact inputSymbol_eq_none_of_boundary (Or.inr (by simp [hip'_val]; omega))
    let t1' : ℤ → Option Bool :=
      Option.elim input[pos]? (fun _ => none) (fun b => Function.update (fun _ => none) 0 (some b))
    have h3 : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.actAndStartRewind 0 false), ip', ![fun _ => none, fun _ => none],
            ![0, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some .rewInputWalk, moveInputPos ip' (-1), ![fun _ => none, t1'],
            ![0, 0], out⟩, τ, 0⟩, qb⟩ 1 ((encNat pos).length + 7) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [hinp_eq, execCatOpTM, ↓reduceIte, mkStep, CatalyticAction.apply_eq, Action.apply,
        SignType.cast, Option.toList, List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i
        · simp
        · rcases h : input[pos]? with _ | b <;> simp [t1', h]
      · funext i; fin_cases i
        · simp
        · cases input[pos]? <;> simp
    have hback_le : (moveInputPos ip' (-1)).val ≤ input.length := by
      have hv := val_moveInputPos_eq ip' (-1); simp [SignType.cast] at hv; have := ip'.isLt; omega
    have h4 := (exec_rewInputWalk (input := input) A allowOracle (fun _ => none) t1' out qb τ 0
      (moveInputPos ip' (-1)) hback_le).mono (r' := (encNat pos).length + 7) (by omega)
    have htot := (((h1.mono (r' := (encNat pos).length + 7) (by omega)).trans
      (by simpa [ip'] using h2.mono (r' := (encNat pos).length + 7) (by omega))).trans h3).trans h4
    refine ⟨3 + tdec + 1 + ((moveInputPos ip' (-1)).val + 1), ?_, ?_⟩
    · have hlen_op : (encCatOp (CatOp.readInput pos)).length = 3 + (encNat pos).length := by
        simp [encCatOp]; omega
      rw [hlen_op]; dsimp only [CatOp.scanPos]; nlinarith
    · rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg, t1', max_self, Nat.add_assoc] using htot
  | readCat pos =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out true false true (encNat pos)
    have h1b : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.catEnter false false), 1, ![shiftedTape (encNat pos), fun _ => none],
            ![3, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some (.decScan 1 false), 1, ![shiftedTape (encNat pos), fun _ => none],
            ![3, 0], out⟩, τ, 1⟩, qb⟩ 1 ((encNat pos).length + 7) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero, Bool.false_eq_true, ↓reduceIte]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl ?_) rfl
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
      · exact moveInputPos_pos_of_ne_right 0 (by simp)
    obtain ⟨tdec, htdec, h2⟩ := exec_decLoop (input := input) A allowOracle 1 false (fun _ => none)
      out qb τ pos (encNat pos) (bitsVal_natBits pos) 1 1
    set cp' := (fun p : Fin (catLen + 2) => moveInputPos p 1)^[pos] 1
    have hcp'_val : cp'.val = min (catLen + 1) (1 + pos) := by
      simpa [cp'] using iterate_moveInputPos_one (1 : Fin (catLen + 2)) pos
    let sym : Option Bool := if h : pos < catLen then some (τ ⟨pos, h⟩) else none
    have hcs_eq : (⟨⟨some (ExecState.actAndStartRewind 1 false), 1,
        ![fun _ => none, fun _ => none], ![0, 0], out⟩, τ, cp'⟩ :
        CatalyticCfg 2 ExecState input catLen).catSymbol = sym := by
      dsimp only [sym]
      split_ifs with hlt
      · exact CatalyticCfg.catSymbol_inner pos (by simp [hcp'_val]; omega) hlt
      · exact CatalyticCfg.catSymbol_rightBoundary (by simp [hcp'_val]; omega)
    let t1' : ℤ → Option Bool :=
      Option.elim sym (fun _ => none) (fun b => Function.update (fun _ => none) 0 (some b))
    have h3 : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.actAndStartRewind 1 false), 1, ![fun _ => none, fun _ => none],
            ![0, 0], out⟩, τ, cp'⟩, qb⟩
        ⟨⟨⟨some .rewCatWalk, 1, ![fun _ => none, t1'],
            ![0, 0], out⟩, τ, moveInputPos cp' (-1)⟩, qb⟩ 1 ((encNat pos).length + 7) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [hcs_eq, execCatOpTM, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, mkStep,
        CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList, List.append_nil,
        moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext i; fin_cases i
        · simp
        · rcases h : sym with _ | b <;> simp [t1', h]
      · funext i; fin_cases i
        · simp
        · cases sym <;> simp
    have hback_le : (moveInputPos cp' (-1)).val ≤ catLen := by
      have hv := val_moveInputPos_eq cp' (-1); simp [SignType.cast] at hv; have := cp'.isLt; omega
    have h4 := (exec_rewCatWalk (input := input) A allowOracle 1 (fun _ => none) t1' out qb τ
      (moveInputPos cp' (-1)) hback_le).mono (r' := (encNat pos).length + 7) (by omega)
    have htot := ((((h1.mono (r' := (encNat pos).length + 7) (by omega)).trans h1b).trans
      (by simpa [cp', show (1 : Fin 3) ≠ 0 by decide] using
        h2.mono (r' := (encNat pos).length + 7) (by omega))).trans h3).trans h4
    refine ⟨3 + 1 + tdec + 1 + ((moveInputPos cp' (-1)).val + 1), ?_, ?_⟩
    · have hlen_op : (encCatOp (CatOp.readCat pos)).length = 3 + (encNat pos).length := by
        simp [encCatOp]; omega
      rw [hlen_op]; dsimp only [CatOp.scanPos]; nlinarith
    · rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg, sym, t1', max_self, Nat.add_assoc] using htot
  | writeCat pos b =>
    have h1 := exec_pre3 (input := input) A allowOracle τ qb out true true b (encNat pos)
    have h1b : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.catEnter true b), 1, ![shiftedTape (encNat pos), fun _ => none],
            ![3, 0], out⟩, τ, 0⟩, qb⟩
        ⟨⟨⟨some (.decScan 2 b), 1, ![shiftedTape (encNat pos), fun _ => none],
            ![3, 0], out⟩, τ, 1⟩, qb⟩ 1 ((encNat pos).length + 7) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp)
        (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast,
        Option.toList, List.append_nil, moveInputPos_zero, ↓reduceIte]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl ?_) rfl
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
      · exact moveInputPos_pos_of_ne_right 0 (by simp)
    obtain ⟨tdec, htdec, h2⟩ := exec_decLoop (input := input) A allowOracle 2 b (fun _ => none)
      out qb τ pos (encNat pos) (bitsVal_natBits pos) 1 1
    set cp' := (fun p : Fin (catLen + 2) => moveInputPos p 1)^[pos] 1
    have hcp'_val : cp'.val = min (catLen + 1) (1 + pos) := by
      simpa [cp'] using iterate_moveInputPos_one (1 : Fin (catLen + 2)) pos
    let τ' : Fin catLen → Bool := if h : pos < catLen then Function.update τ ⟨pos, h⟩ b else τ
    have h3 : CatConfined (input := input) A (execCatOpTM allowOracle)
        ⟨⟨⟨some (.actAndStartRewind 2 b), 1, ![fun _ => none, fun _ => none],
            ![0, 0], out⟩, τ, cp'⟩, qb⟩
        ⟨⟨⟨some .rewCatWalk, 1, ![fun _ => none, fun _ => none],
            ![0, 0], out⟩, τ', moveInputPos cp' (-1)⟩, qb⟩ 1 ((encNat pos).length + 7) := by
      refine exec_confined1 ?_ (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [execCatOpTM, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        ↓reduceIte, mkStep, CatalyticAction.apply_eq, Action.apply, SignType.cast, Option.toList,
        List.append_nil, moveInputPos_zero]
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) ?_ rfl) rfl
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
      · dsimp only [τ']
        split_ifs with h1 h2 hlt hlt'
        · exfalso; omega
        · rfl
        · exfalso; omega
        · rfl
        · congr 1; ext; dsimp only; omega
        · exfalso; omega
    have hback_le : (moveInputPos cp' (-1)).val ≤ catLen := by
      have hv := val_moveInputPos_eq cp' (-1); simp [SignType.cast] at hv; have := cp'.isLt; omega
    have h4 := (exec_rewCatWalk (input := input) A allowOracle 1 (fun _ => none) (fun _ => none)
      out qb τ' (moveInputPos cp' (-1)) hback_le).mono (r' := (encNat pos).length + 7) (by omega)
    have htot := ((((h1.mono (r' := (encNat pos).length + 7) (by omega)).trans h1b).trans
      (by simpa [cp', show (2 : Fin 3) ≠ 0 by decide] using
        h2.mono (r' := (encNat pos).length + 7) (by omega))).trans h3).trans h4
    refine ⟨3 + 1 + tdec + 1 + ((moveInputPos cp' (-1)).val + 1), ?_, ?_⟩
    · have hlen_op : (encCatOp (CatOp.writeCat pos b)).length = 3 + (encNat pos).length := by
        simp [encCatOp]; omega
      rw [hlen_op]; dsimp only [CatOp.scanPos]; nlinarith
    · rw [hq0]; simpa [encCatOp, execCatOpSem, hwcfg_none, τ', max_self, Nat.add_assoc] using htot

/-! ### Semantic API Lemmas -/

theorem encCatOp_apply (op : CatOp) :
    encCatOp op =
      match op with
      | .nop => [false, false, false]
      | .emitBit b => [false, false, true, b]
      | .pushQuery b => [false, true, false, b]
      | .askOracle => [false, true, true]
      | .readInput pos => [true, false, false] ++ encNat pos
      | .readCat pos => [true, false, true] ++ encNat pos
      | .writeCat pos b => [true, true, b] ++ encNat pos := by
  cases op <;> rfl

theorem CatOp.IsOracleFree_eq (op : CatOp) :
    op.IsOracleFree =
      match op with
      | .askOracle => False
      | _ => True := rfl

theorem CatOp.scanPos_eq (op : CatOp) :
    op.scanPos =
      match op with
      | .readInput pos => pos
      | .readCat pos => pos
      | .writeCat pos _ => pos
      | _ => 0 := rfl

theorem execCatOpSem_eq (A : Set (List Bool)) {catLen : ℕ}
    (input : List Bool) (τ : Fin catLen → Bool) (qb out : List Bool) (op : CatOp) :
    execCatOpSem A input τ qb out op =
      match op with
      | .nop => (τ, qb, out, none)
      | .emitBit b => (τ, qb, out ++ [b], none)
      | .pushQuery b => (τ, qb ++ [b], out, none)
      | .askOracle => (τ, [], out, some (@decide (qb ∈ A) (Classical.propDecidable _)))
      | .readInput pos => (τ, qb, out, input[pos]?)
      | .readCat pos =>
        (τ, qb, out, if h : pos < catLen then some (τ ⟨pos, h⟩) else none)
      | .writeCat pos b =>
        (if h : pos < catLen then Function.update τ ⟨pos, h⟩ b else τ, qb, out, none) := rfl

end Papers.arxiv_2512_09374
