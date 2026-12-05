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

public import Papers.arxiv_2512_09374.OracleCatalyticOneWay
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Universal 3-Tape Block-Operation `1way-inplaceFL` Machine Core

This module defines `BlockOpCmd`, `applyBlockCmd`, `encBlockCmd`, and the 3-work-tape
`OneWayInPlaceTM` `oneWayBlockOpTM` along with its core subroutine invariants (`blk_run_copyRest`,
`blk_run_abortCheck`, `blk_run_rewTape`, `blk_run_cnt`, `blk_run_insFifo`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 3. Universal Block-Operation `1way-inplaceFL` Machine (`delWindow` / `insWindow`) -/

section BlockOpMachine

/-- Block-level in-place catalytic tape command supported by `oneWayBlockOp`. -/
inductive BlockOpCmd
  | nop
  | delWindow (a d : ℕ) (data : List Bool)
  | insWindow (a d : ℕ) (data : List Bool)
  deriving DecidableEq

/-- Exact semantic effect of `BlockOpCmd` on a bit list `z` (length-preserving). -/
@[expose] def applyBlockCmd (cmd : BlockOpCmd) (z : List Bool) : List Bool :=
  match cmd with
  | .nop => z
  | .delWindow a d data =>
    if a + d + data.length ≤ z.length then
      z.take a ++ (z.drop (a + data.length)).take d ++ data ++ z.drop (a + d + data.length)
    else z
  | .insWindow a d data =>
    if a + d + data.length ≤ z.length then
      z.take a ++ data ++ (z.drop a).take d ++ z.drop (a + d + data.length)
    else z

theorem applyBlockCmd_nop (z : List Bool) : applyBlockCmd .nop z = z := rfl

theorem applyBlockCmd_delWindow (a d : ℕ) (data z : List Bool) :
    applyBlockCmd (.delWindow a d data) z =
      if a + d + data.length ≤ z.length then
        z.take a ++ (z.drop (a + data.length)).take d ++ data ++ z.drop (a + d + data.length)
      else z := rfl

theorem applyBlockCmd_insWindow (a d : ℕ) (data z : List Bool) :
    applyBlockCmd (.insWindow a d data) z =
      if a + d + data.length ≤ z.length then
        z.take a ++ data ++ (z.drop a).take d ++ z.drop (a + d + data.length)
      else z := rfl

theorem length_applyBlockCmd (cmd : BlockOpCmd) (z : List Bool) :
    (applyBlockCmd cmd z).length = z.length := by
  cases cmd with
  | nop => rfl
  | delWindow a d data =>
    unfold applyBlockCmd; dsimp only
    split_ifs with h
    · simp [List.length_take, List.length_drop]; omega
    · rfl
  | insWindow a d data =>
    unfold applyBlockCmd; dsimp only
    split_ifs with h
    · simp [List.length_take, List.length_drop]; omega
    · rfl

/-- Exact inverse property: `insWindow a d saved` restores `delWindow a d tail` identically when
`saved = (z.drop a).take tail.length`. -/
theorem applyBlockCmd_ins_del {a d : ℕ} {tail z : List Bool}
    (h : a + d + tail.length ≤ z.length) :
    applyBlockCmd (.insWindow a d ((z.drop a).take tail.length))
      (applyBlockCmd (.delWindow a d tail) z) = z := by
  set len := tail.length
  set z' := z.take a ++ (z.drop (a + len)).take d ++ tail ++ z.drop (a + d + len)
  have hz'_len : z'.length = z.length := by
    simp [z', List.length_take, List.length_drop]; omega
  have hsaved_len : ((z.drop a).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have htake_a : z'.take a = z.take a := by
    have h1 : (z.take a).length = a := by simp [List.length_take]; omega
    simp only [z', List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop_a : (z'.drop a).take d = (z.drop (a + len)).take d := by
    have h1 : (z.take a).length = a := by simp [List.length_take]; omega
    have h2 : ((z.drop (a + len)).take d).length = d := by
      simp [List.length_take, List.length_drop]; omega
    simp only [z', List.append_assoc]
    rw [List.drop_append, h1, Nat.sub_self, List.drop_zero, List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop_end : z'.drop (a + d + len) = z.drop (a + d + len) := by
    have h1 : (z.take a ++ (z.drop (a + len)).take d ++ tail).length = a + d + len := by
      simp [List.length_take, List.length_drop, len]; omega
    rw [show z' = (z.take a ++ (z.drop (a + len)).take d ++ tail) ++ z.drop (a + d + len) from rfl,
      List.drop_append, h1, Nat.sub_self, List.drop_zero, List.drop_of_length_le (by omega),
      List.nil_append]
  have hdel : applyBlockCmd (.delWindow a d tail) z = z' := by
    unfold applyBlockCmd; dsimp only; exact ite_eq_left h
  rw [hdel]
  unfold applyBlockCmd; dsimp only
  simp only [hsaved_len, hz'_len, h, ↓reduceIte, htake_a, hdrop_a, hdrop_end]
  have hsplit1 : z = z.take a ++ z.drop a := (List.take_append_drop a z).symm
  have hsplit2 : z.drop a = (z.drop a).take len ++ z.drop (a + len) := by
    conv_lhs => rw [← List.take_append_drop len (z.drop a)]
    rw [List.drop_drop]
  have hsplit3 : z.drop (a + len) = (z.drop (a + len)).take d ++ z.drop (a + d + len) := by
    conv_lhs => rw [← List.take_append_drop d (z.drop (a + len))]
    rw [List.drop_drop]; congr 2; omega
  conv_rhs => rw [hsplit1, hsplit2, hsplit3]
  simp only [List.append_assoc]

/-- Overwriting a window `[a, a + data.length)` is `delWindow a 0 data`. -/
theorem applyBlockCmd_overwrite {a : ℕ} {data z : List Bool} (h : a + data.length ≤ z.length) :
    applyBlockCmd (.delWindow a 0 data) z = z.take a ++ data ++ z.drop (a + data.length) := by
  unfold applyBlockCmd
  simp [h]

/-- 2-bit-per-bit framed encoding of a bit list. -/
@[expose] def encTwoBitStream (l : List Bool) : List Bool :=
  l.flatMap fun b => [true, b]

theorem encTwoBitStream_nil : encTwoBitStream [] = [] := rfl

theorem encTwoBitStream_cons (b : Bool) (l : List Bool) :
    encTwoBitStream (b :: l) = true :: b :: encTwoBitStream l := rfl

/-- 2-bit-per-bit framed encoding of `BlockOpCmd`
(length `≤ 2 * (a.size + d.size + data.length) + 8`). -/
@[expose] def encBlockCmd : BlockOpCmd → List Bool
  | .nop => [false]
  | .delWindow a d data =>
    [true, false] ++ encTwoBitStream (Nat.bits a) ++ [false, false] ++
      encTwoBitStream (Nat.bits d) ++ [false, false] ++ encTwoBitStream data
  | .insWindow a d data =>
    [true, true] ++ encTwoBitStream (Nat.bits a) ++ [false, false] ++
      encTwoBitStream (Nat.bits d) ++ [false, false] ++ encTwoBitStream data

theorem encBlockCmd_nop : encBlockCmd .nop = [false] := rfl

theorem encBlockCmd_delWindow (a d : ℕ) (data : List Bool) :
    encBlockCmd (.delWindow a d data) =
      [true, false] ++ encTwoBitStream (Nat.bits a) ++ [false, false] ++
        encTwoBitStream (Nat.bits d) ++ [false, false] ++ encTwoBitStream data := rfl

theorem encBlockCmd_insWindow (a d : ℕ) (data : List Bool) :
    encBlockCmd (.insWindow a d data) =
      [true, true] ++ encTwoBitStream (Nat.bits a) ++ [false, false] ++
        encTwoBitStream (Nat.bits d) ++ [false, false] ++ encTwoBitStream data := rfl

theorem length_encTwoBitStream (l : List Bool) : (encTwoBitStream l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encTwoBitStream]; omega

theorem length_encBlockCmd_le (cmd : BlockOpCmd) :
    match cmd with
    | .nop => (encBlockCmd cmd).length = 1
    | .delWindow a d data | .insWindow a d data =>
      (encBlockCmd cmd).length = 2 * (Nat.bits a).length + 2 * (Nat.bits d).length +
        2 * data.length + 6 := by
  cases cmd <;> simp [encBlockCmd, length_encTwoBitStream] <;> omega

/-- Finite control states of the universal 3-tape `1way-inplaceFL` block-operation machine. -/
inductive BlockOpState
  | start
  | readHdr
  | readMode
  | loadTag (mode : Bool) (fld : Fin 3)
  | loadBit (mode : Bool) (fld : Fin 3)
  | skipSep (mode : Bool) (fld : Fin 2)
  | rewLoad (mode : Bool) (fld : Fin 3)
  | rewLoadStep (mode : Bool) (fld : Fin 3)
  | startRead (mode : Bool)
  | cntScan (mode : Bool) (isD : Bool)
  | cntRewNZ (mode : Bool) (isD : Bool)
  | cntSub (mode : Bool) (isD : Bool)
  | cntRewDone (mode : Bool) (isD : Bool)
  | cntRewZ (mode : Bool) (isD : Bool)
  | copyA (mode : Bool)
  | delSkip
  | delSkipRew
  | delCopyD
  | delEmit
  | insSwap
  | insSwapRew
  | insFifoStart
  | insFifoGoRight (bIn : Bool)
  | insFifoShiftLeft (carry : Bool)
  | copyRest
  | abortCheck
  | abortRew
  deriving DecidableEq

instance : Finite BlockOpState := by
  let enc : BlockOpState → Fin 69
    | .start => ⟨0, by decide⟩
    | .readHdr => ⟨1, by decide⟩
    | .readMode => ⟨2, by decide⟩
    | .loadTag m f => ⟨3 + (if m then 3 else 0) + f.val, by cases m <;> fin_cases f <;> decide⟩
    | .loadBit m f => ⟨9 + (if m then 3 else 0) + f.val, by cases m <;> fin_cases f <;> decide⟩
    | .skipSep m f => ⟨15 + (if m then 2 else 0) + f.val, by cases m <;> fin_cases f <;> decide⟩
    | .rewLoad m f => ⟨19 + (if m then 3 else 0) + f.val, by cases m <;> fin_cases f <;> decide⟩
    | .rewLoadStep m f =>
      ⟨25 + (if m then 3 else 0) + f.val, by cases m <;> fin_cases f <;> decide⟩
    | .startRead m => ⟨31 + (if m then 1 else 0), by cases m <;> decide⟩
    | .cntScan m d =>
      ⟨33 + (if m then 2 else 0) + (if d then 1 else 0), by cases m <;> cases d <;> decide⟩
    | .cntRewNZ m d =>
      ⟨37 + (if m then 2 else 0) + (if d then 1 else 0), by cases m <;> cases d <;> decide⟩
    | .cntSub m d =>
      ⟨41 + (if m then 2 else 0) + (if d then 1 else 0), by cases m <;> cases d <;> decide⟩
    | .cntRewDone m d =>
      ⟨45 + (if m then 2 else 0) + (if d then 1 else 0), by cases m <;> cases d <;> decide⟩
    | .cntRewZ m d =>
      ⟨49 + (if m then 2 else 0) + (if d then 1 else 0), by cases m <;> cases d <;> decide⟩
    | .copyA m => ⟨53 + (if m then 1 else 0), by cases m <;> decide⟩
    | .delSkip => ⟨55, by decide⟩
    | .delSkipRew => ⟨56, by decide⟩
    | .delCopyD => ⟨57, by decide⟩
    | .delEmit => ⟨58, by decide⟩
    | .insSwap => ⟨59, by decide⟩
    | .insSwapRew => ⟨60, by decide⟩
    | .insFifoStart => ⟨61, by decide⟩
    | .insFifoGoRight b => ⟨62 + (if b then 1 else 0), by cases b <;> decide⟩
    | .insFifoShiftLeft c => ⟨64 + (if c then 1 else 0), by cases c <;> decide⟩
    | .copyRest => ⟨66, by decide⟩
    | .abortCheck => ⟨67, by decide⟩
    | .abortRew => ⟨68, by decide⟩
  let dec (x : Fin 69) : BlockOpState :=
    match x.val with
    | 0 => .start | 1 => .readHdr | 2 => .readMode
    | 3 => .loadTag false 0 | 4 => .loadTag false 1 | 5 => .loadTag false 2
    | 6 => .loadTag true 0 | 7 => .loadTag true 1 | 8 => .loadTag true 2
    | 9 => .loadBit false 0 | 10 => .loadBit false 1 | 11 => .loadBit false 2
    | 12 => .loadBit true 0 | 13 => .loadBit true 1 | 14 => .loadBit true 2
    | 15 => .skipSep false 0 | 16 => .skipSep false 1
    | 17 => .skipSep true 0 | 18 => .skipSep true 1
    | 19 => .rewLoad false 0 | 20 => .rewLoad false 1 | 21 => .rewLoad false 2
    | 22 => .rewLoad true 0 | 23 => .rewLoad true 1 | 24 => .rewLoad true 2
    | 25 => .rewLoadStep false 0 | 26 => .rewLoadStep false 1 | 27 => .rewLoadStep false 2
    | 28 => .rewLoadStep true 0 | 29 => .rewLoadStep true 1 | 30 => .rewLoadStep true 2
    | 31 => .startRead false | 32 => .startRead true
    | 33 => .cntScan false false | 34 => .cntScan false true
    | 35 => .cntScan true false | 36 => .cntScan true true
    | 37 => .cntRewNZ false false | 38 => .cntRewNZ false true
    | 39 => .cntRewNZ true false | 40 => .cntRewNZ true true
    | 41 => .cntSub false false | 42 => .cntSub false true
    | 43 => .cntSub true false | 44 => .cntSub true true
    | 45 => .cntRewDone false false | 46 => .cntRewDone false true
    | 47 => .cntRewDone true false | 48 => .cntRewDone true true
    | 49 => .cntRewZ false false | 50 => .cntRewZ false true
    | 51 => .cntRewZ true false | 52 => .cntRewZ true true
    | 53 => .copyA false | 54 => .copyA true
    | 55 => .delSkip | 56 => .delSkipRew | 57 => .delCopyD | 58 => .delEmit
    | 59 => .insSwap | 60 => .insSwapRew | 61 => .insFifoStart
    | 62 => .insFifoGoRight false | 63 => .insFifoGoRight true
    | 64 => .insFifoShiftLeft false | 65 => .insFifoShiftLeft true
    | 66 => .copyRest | 67 => .abortCheck | _ => .abortRew
  have hleft : Function.LeftInverse dec enc := fun s => by
    cases s with
    | loadTag m f => cases m <;> fin_cases f <;> rfl
    | loadBit m f => cases m <;> fin_cases f <;> rfl
    | skipSep m f => cases m <;> fin_cases f <;> rfl
    | rewLoad m f => cases m <;> fin_cases f <;> rfl
    | rewLoadStep m f => cases m <;> fin_cases f <;> rfl
    | startRead m => cases m <;> rfl
    | cntScan m d => cases m <;> cases d <;> rfl
    | cntRewNZ m d => cases m <;> cases d <;> rfl
    | cntSub m d => cases m <;> cases d <;> rfl
    | cntRewDone m d => cases m <;> cases d <;> rfl
    | cntRewZ m d => cases m <;> cases d <;> rfl
    | copyA m => cases m <;> rfl
    | insFifoGoRight b => cases b <;> rfl
    | insFifoShiftLeft c => cases c <;> rfl
    | _ => rfl
  exact Finite.of_injective enc hleft.injective

/-- Construct a `OneWayInPlaceAction` moving aux head by `auxM` and work tapes by `wt`. -/
@[simps -isSimp, expose] def blkAct (auxM : SignType)
    (wt : Fin 3 → Option (Option Bool) × SignType)
    (st : Option BlockOpState) (readM : SignType) (ioW : Option Bool) :
    OneWayInPlaceAction 3 BlockOpState where
  auxMove := auxM
  workTapes := wt
  state := st
  readMove := readM
  ioWrite := ioW

theorem blkAct_eq (auxM : SignType) (wt : Fin 3 → Option (Option Bool) × SignType)
    (st : Option BlockOpState) (readM : SignType) (ioW : Option Bool) :
    blkAct auxM wt st readM ioW =
      ⟨auxM, wt, st, readM, ioW⟩ := rfl

/-- Single-tape work action array updating tape `fld` by `a` and leaving others idle. -/
@[expose] def blkOne (fld : Fin 3) (a : Option (Option Bool) × SignType) :
    Fin 3 → Option (Option Bool) × SignType :=
  fun i => if i = fld then a else (none, 0)

theorem blkOne_apply (fld : Fin 3) (a : Option (Option Bool) × SignType) (i : Fin 3) :
    blkOne fld a i = if i = fld then a else (none, 0) := rfl

theorem blkOne_eq (fld : Fin 3) (a : Option (Option Bool) × SignType) :
    blkOne fld a = fun i => if i = fld then a else (none, 0) := rfl

/-- No-op work-tape action array leaving all three work tapes unchanged. -/
@[expose] def blkNop : Fin 3 → Option (Option Bool) × SignType := fun _ => (none, 0)

theorem blkNop_apply (i : Fin 3) : blkNop i = (none, 0) := rfl

theorem blkNop_eq : blkNop = fun _ => (none, 0) := rfl

/-- Native `OneWayInPlaceTM` executing catalytic block-command operations. -/
@[simps -isSimp, expose] def oneWayBlockOpTM : OneWayInPlaceTM 3 BlockOpState where
  q₀ := .start
  tr st auxSym readSym wSyms :=
    match st with
    | .start =>
      blkAct 1 (fun _ => (none, 1)) (some .readHdr) 0 none
    | .readHdr =>
      match auxSym with
      | some true => blkAct 1 blkNop (some .readMode) 0 none
      | _ => blkAct 0 blkNop (some .copyRest) 1 none
    | .readMode =>
      match auxSym with
      | some m => blkAct 1 blkNop (some (.loadTag m 0)) 0 none
      | none => blkAct 0 blkNop (some .copyRest) 1 none
    | .loadTag m fld =>
      match auxSym with
      | some true => blkAct 1 blkNop (some (.loadBit m fld)) 0 none
      | some false =>
        if h : fld.val < 2 then blkAct 1 blkNop (some (.skipSep m ⟨fld.val, h⟩)) 0 none
        else blkAct 0 (blkOne fld (none, -1)) (some (.rewLoad m fld)) 0 none
      | none =>
        if fld.val = 2 then blkAct 0 (blkOne fld (none, -1)) (some (.rewLoad m fld)) 0 none
        else blkAct 0 blkNop (some .copyRest) 1 none
    | .loadBit m fld =>
      match auxSym with
      | some b => blkAct 1 (blkOne fld (some (some b), 1)) (some (.loadTag m fld)) 0 none
      | none => blkAct 0 blkNop (some .copyRest) 1 none
    | .skipSep m fld =>
      match auxSym with
      | some false => blkAct 1 (blkOne ⟨fld.val, by omega⟩ (none, -1))
          (some (.rewLoad m ⟨fld.val, by omega⟩)) 0 none
      | _ => blkAct 0 blkNop (some .copyRest) 1 none
    | .rewLoad m fld =>
      match wSyms fld with
      | some _ => blkAct 0 (blkOne fld (none, -1)) (some (.rewLoad m fld)) 0 none
      | none => blkAct 0 (blkOne fld (none, 1)) (some (.rewLoadStep m fld)) 0 none
    | .rewLoadStep m fld =>
      if h : fld.val < 2 then
        blkAct 0 blkNop (some (.loadTag m ⟨fld.val + 1, by omega⟩)) 0 none
      else
        blkAct 0 blkNop (some (.startRead m)) 1 none
    | .startRead m =>
      blkAct 0 blkNop (some (.cntScan m false)) 0 none
    | .cntScan m isD =>
      let fld : Fin 3 := if isD then 1 else 0
      match wSyms fld with
      | some false => blkAct 0 (blkOne fld (none, 1)) (some (.cntScan m isD)) 0 none
      | some true => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewNZ m isD)) 0 none
      | none => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewZ m isD)) 0 none
    | .cntRewNZ m isD =>
      let fld : Fin 3 := if isD then 1 else 0
      match wSyms fld with
      | some _ => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewNZ m isD)) 0 none
      | none => blkAct 0 (blkOne fld (none, 1)) (some (.cntSub m isD)) 0 none
    | .cntSub m isD =>
      let fld : Fin 3 := if isD then 1 else 0
      match wSyms fld with
      | some false => blkAct 0 (blkOne fld (some (some true), 1)) (some (.cntSub m isD)) 0 none
      | _ => blkAct 0 (blkOne fld (some (some false), -1)) (some (.cntRewDone m isD)) 0 none
    | .cntRewDone m isD =>
      let fld : Fin 3 := if isD then 1 else 0
      match wSyms fld with
      | some _ => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewDone m isD)) 0 none
      | none =>
        let body : BlockOpState :=
          if !isD then .copyA m
          else if !m then .delCopyD
          else .insFifoStart
        blkAct 0 (blkOne fld (none, 1)) (some body) 0 none
    | .cntRewZ m isD =>
      let fld : Fin 3 := if isD then 1 else 0
      match wSyms fld with
      | some _ => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewZ m isD)) 0 none
      | none =>
        let next : BlockOpState :=
          if !isD then (if !m then .delSkip else .insSwap)
          else (if !m then .delEmit else .copyRest)
        blkAct 0 (blkOne fld (none, 1)) (some next) 0 none
    | .copyA m =>
      match readSym with
      | some b => blkAct 0 blkNop (some (.cntScan m false)) 1 (some b)
      | none => blkAct 0 blkNop none 0 none
    | .delSkip =>
      match wSyms 2 with
      | none => blkAct 0 (blkOne 2 (none, -1)) (some .delSkipRew) 0 none
      | some _ =>
        match readSym with
        | some _ => blkAct 0 (blkOne 2 (none, 1)) (some .delSkip) 1 none
        | none => blkAct 0 blkNop (some .abortCheck) 0 none
    | .delSkipRew =>
      match wSyms 2 with
      | some _ => blkAct 0 (blkOne 2 (none, -1)) (some .delSkipRew) 0 none
      | none => blkAct 0 (blkOne 2 (none, 1)) (some (.cntScan false true)) 0 none
    | .delCopyD =>
      match readSym with
      | some b => blkAct 0 blkNop (some (.cntScan false true)) 1 (some b)
      | none => blkAct 0 blkNop (some .abortCheck) 0 none
    | .delEmit =>
      match wSyms 2 with
      | some b => blkAct 0 (blkOne 2 (none, 1)) (some .delEmit) 0 (some b)
      | none => blkAct 0 blkNop (some .copyRest) 0 none
    | .insSwap =>
      match wSyms 2 with
      | none => blkAct 0 (blkOne 2 (none, -1)) (some .insSwapRew) 0 none
      | some bOut =>
        match readSym with
        | some bIn => blkAct 0 (blkOne 2 (some (some bIn), 1)) (some .insSwap) 1 (some bOut)
        | none => blkAct 0 blkNop none 0 none
    | .insSwapRew =>
      match wSyms 2 with
      | some _ => blkAct 0 (blkOne 2 (none, -1)) (some .insSwapRew) 0 none
      | none => blkAct 0 (blkOne 2 (none, 1)) (some (.cntScan true true)) 0 none
    | .insFifoStart =>
      match readSym with
      | none => blkAct 0 blkNop none 0 none
      | some bIn =>
        match wSyms 2 with
        | none => blkAct 0 blkNop (some (.cntScan true true)) 1 (some bIn)
        | some bOut => blkAct 0 (blkOne 2 (none, 1)) (some (.insFifoGoRight bIn)) 1 (some bOut)
    | .insFifoGoRight bIn =>
      match wSyms 2 with
      | some _ => blkAct 0 (blkOne 2 (none, 1)) (some (.insFifoGoRight bIn)) 0 none
      | none => blkAct 0 (blkOne 2 (none, -1)) (some (.insFifoShiftLeft bIn)) 0 none
    | .insFifoShiftLeft carry =>
      match wSyms 2 with
      | some old =>
        blkAct 0 (blkOne 2 (some (some carry), -1)) (some (.insFifoShiftLeft old)) 0 none
      | none => blkAct 0 (blkOne 2 (none, 1)) (some (.cntScan true true)) 0 none
    | .copyRest =>
      match readSym with
      | some b => blkAct 0 blkNop (some .copyRest) 1 (some b)
      | none => blkAct 0 blkNop none 0 none
    | .abortCheck =>
      blkAct 0 blkNop (some .abortRew) (-1) none
    | .abortRew =>
      match readSym with
      | some _ => blkAct 0 blkNop (some .abortRew) (-1) none
      | none => blkAct 0 blkNop (some .copyRest) 1 none

/-- Tape content representing a bit list `l` on cells `1 .. l.length` (with `none` elsewhere). -/
@[expose] def tapeSeg (l : List Bool) (pos : ℤ) : Option Bool :=
  if h : 1 ≤ pos ∧ pos ≤ l.length then some (l[(pos - 1).toNat]'(by omega)) else none

theorem tapeSeg_eq (l : List Bool) (pos : ℤ) :
    tapeSeg l pos =
      if h : 1 ≤ pos ∧ pos ≤ l.length then some (l[(pos - 1).toNat]'(by omega)) else none := rfl

theorem tapeSeg_zero (l : List Bool) : tapeSeg l 0 = none := by
  unfold tapeSeg; simp

theorem tapeSeg_end (l : List Bool) : tapeSeg l ((l.length : ℤ) + 1) = none := by
  unfold tapeSeg; simp

theorem tapeSeg_inner {l : List Bool} {i : ℕ} (hi : i < l.length) :
    tapeSeg l ((i : ℤ) + 1) = some (l[i]'hi) := by
  unfold tapeSeg
  have h1 : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ l.length := by omega
  rw [dite_eq_left h1]
  congr 1; congr 1; omega

theorem tapeSeg_append_one (l : List Bool) (b : Bool) :
    Function.update (tapeSeg l) ((l.length : ℤ) + 1) (some b) = tapeSeg (l ++ [b]) := by
  funext pos
  by_cases he : pos = (l.length : ℤ) + 1
  · subst he; rw [Function.update_self]
    have h := tapeSeg_inner (l := l ++ [b]) (i := l.length) (by simp)
    simpa using h.symm
  · rw [Function.update_of_ne he]
    unfold tapeSeg
    by_cases h1 : 1 ≤ pos ∧ pos ≤ l.length
    · have h2 : 1 ≤ pos ∧ pos ≤ (l ++ [b]).length := by simp; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      congr 1; rw [List.getElem_append_left (by omega)]
    · have h2 : ¬ (1 ≤ pos ∧ pos ≤ (l ++ [b]).length) := by simp; omega
      rw [dite_eq_right h1, dite_eq_right h2]

theorem tapeSeg_update_inner {l : List Bool} {i : ℕ} (hi : i < l.length) (b : Bool) :
    Function.update (tapeSeg l) ((i : ℤ) + 1) (some b) =
      tapeSeg (l.take i ++ [b] ++ l.drop (i + 1)) := by
  have hlen : (l.take i ++ [b] ++ l.drop (i + 1)).length = l.length := by
    simp [List.length_take, List.length_drop]; omega
  funext pos
  by_cases he : pos = (i : ℤ) + 1
  · subst he; rw [Function.update_self]
    have h := tapeSeg_inner (l := l.take i ++ [b] ++ l.drop (i + 1)) (i := i) (by omega)
    rw [h]; congr 1
    rw [List.getElem_append_left (by simp [List.length_take]; omega),
      List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left hi.le])]
    simp [List.length_take, Nat.min_eq_left hi.le]
  · rw [Function.update_of_ne he]
    unfold tapeSeg
    by_cases h1 : 1 ≤ pos ∧ pos ≤ l.length
    · have h2 : 1 ≤ pos ∧ pos ≤ (l.take i ++ [b] ++ l.drop (i + 1)).length := by omega
      rw [dite_eq_left h1, dite_eq_left h2]; congr 1
      set idx := (pos - 1).toNat
      have hne : idx ≠ i := by omega
      by_cases hlt : idx < i
      · rw [List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
      · rw [List.getElem_append_right (by simp [List.length_take]; omega)]
        simp only [List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left hi.le, List.getElem_drop]
        congr 1; omega
    · have h2 : ¬ (1 ≤ pos ∧ pos ≤ (l.take i ++ [b] ++ l.drop (i + 1)).length) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]

/-- Numeric value of an LSB-first bit list. -/
@[expose] def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs

theorem lsbVal_natBits (n : ℕ) : lsbVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [lsbVal]
  | bit b n ih =>
    by_cases hbn : b = false ∧ n = 0
    · rcases hbn with ⟨rfl, rfl⟩; simp [lsbVal]
    · have hne : Nat.bit b n ≠ 0 := by
        cases b <;> simp [Nat.bit] at hbn ⊢; omega
      rw [Nat.bits_append_bit n b (fun h => by cases b <;> simp_all), lsbVal, ih]
      cases b <;> simp [Nat.bit]; omega

theorem lsbVal_eq_zero_iff (l : List Bool) : lsbVal l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp [lsbVal]
  | cons b bs ih =>
    cases b <;> simp [lsbVal, ih]

/-- Decrement a nonzero LSB-first bit list preserving length. -/
@[expose] def lsbDec : List Bool → List Bool
  | [] => []
  | true :: bs => false :: bs
  | false :: bs => true :: lsbDec bs

theorem length_lsbDec (l : List Bool) : (lsbDec l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [lsbDec, ih]

theorem lsbVal_lsbDec {l : List Bool} (h : 0 < lsbVal l) :
    lsbVal (lsbDec l) + 1 = lsbVal l := by
  induction l with
  | nil => simp [lsbVal] at h
  | cons b bs ih =>
    cases b with
    | true => simp [lsbDec, lsbVal]; omega
    | false =>
      simp only [lsbVal, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      have hpos : 0 < lsbVal bs := by omega
      simp only [lsbDec, lsbVal, ↓reduceIte, Bool.false_eq_true, zero_add]
      have := ih hpos; omega

/-- Helper predicate: every step in `0 .. t` of `oneWayBlockOpTM` from `cfg` keeps all 3 work heads
inside `[0, cap]`. -/
@[expose] def BlkHeadsIn (aux : List Bool) {p : ℕ} (cfg : OneWayInPlaceCfg 3 BlockOpState aux p)
    (t cap : ℕ) : Prop :=
  ∀ r ≤ t, ∀ i : Fin 3,
    0 ≤ (oneWayBlockOpTM.runFrom cfg r).workTapePos i ∧
    (oneWayBlockOpTM.runFrom cfg r).workTapePos i ≤ cap

theorem blkHeadsIn_zero {aux : List Bool} {p : ℕ}
    {cfg : OneWayInPlaceCfg 3 BlockOpState aux p} {cap : ℕ}
    (h : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap) :
    BlkHeadsIn aux cfg 0 cap := by
  intro r hr i; have hr0 : r = 0 := Nat.le_zero.mp hr; subst hr0; exact h i

theorem blkHeadsIn_trans {aux : List Bool} {p : ℕ}
    {cfg : OneWayInPlaceCfg 3 BlockOpState aux p} {t₁ t₂ cap : ℕ}
    (h1 : BlkHeadsIn aux cfg t₁ cap)
    (h2 : BlkHeadsIn aux (oneWayBlockOpTM.runFrom cfg t₁) t₂ cap) :
    BlkHeadsIn aux cfg (t₁ + t₂) cap := by
  intro r hr i
  by_cases hle : r ≤ t₁
  · exact h1 r hle i
  · have heq : oneWayBlockOpTM.runFrom cfg r =
        oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom cfg t₁) (r - t₁) := by
      dsimp only [OneWayInPlaceTM.runFrom_eq]
      rw [← Function.iterate_add_apply, show r - t₁ + t₁ = r by omega]
    rw [heq]; exact h2 (r - t₁) (by omega) i

theorem blkHeadsIn_of_const {aux : List Bool} {p : ℕ}
    {cfg : OneWayInPlaceCfg 3 BlockOpState aux p} {t cap : ℕ}
    (h0 : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap)
    (hconst : ∀ r ≤ t, (oneWayBlockOpTM.runFrom cfg r).workTapePos = cfg.workTapePos) :
    BlkHeadsIn aux cfg t cap := by
  intro r hr i; rw [hconst r hr]; exact h0 i

/-- Generic step helper when `workTapePos` is preserved and `ioTape` / `writePos` / `readPos`
evolve under `.copyRest`. -/
theorem blk_run_copyRest {aux : List Bool} {p : ℕ} (z : Fin p → Bool)
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p) (cap : ℕ)
    (hst : cfg.state = some .copyRest)
    (hrp : cfg.readPos.val = cfg.writePos.val + 1)
    (_hunread : ∀ i : Fin p, cfg.writePos.val ≤ i.val → cfg.ioTape i = z i)
    (hcap : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap) :
    let t := p - cfg.writePos.val + 1
    let fin := oneWayBlockOpTM.runFrom cfg t
    fin.state = none ∧ fin.writePos.val = p ∧ fin.ioTape = cfg.ioTape ∧
    BlkHeadsIn aux cfg t cap := by
  have hloop : ∀ k (hk : cfg.writePos.val + k ≤ p),
      let c := oneWayBlockOpTM.runFrom cfg k
      c.state = some .copyRest ∧ c.writePos.val = cfg.writePos.val + k ∧
      c.readPos.val = cfg.writePos.val + k + 1 ∧ c.ioTape = cfg.ioTape ∧
      c.workTapePos = cfg.workTapePos := by
    intro k hk
    induction k with
    | zero => exact ⟨hst, by simp [OneWayInPlaceTM.runFrom_eq],
        by simp [OneWayInPlaceTM.runFrom_eq, hrp], rfl, rfl⟩
    | succ k ih =>
      obtain ⟨hs, hw, hr, hio, hwp⟩ := ih (by omega)
      rw [OneWayInPlaceTM.runFrom_succ]
      have hrs : (oneWayBlockOpTM.runFrom cfg k).readSymbol =
          some (cfg.ioTape ⟨cfg.writePos.val + k, by omega⟩) := by
        dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have h1 : ¬ (oneWayBlockOpTM.runFrom cfg k).readPos.val ≤
            (oneWayBlockOpTM.runFrom cfg k).writePos.val := by omega
        have h2 : (oneWayBlockOpTM.runFrom cfg k).readPos.val ≠ p + 1 := by omega
        simp only [h1, h2, ↓reduceDIte, hio]
        congr 2; ext; dsimp; omega
      have hact : oneWayBlockOpTM.step (oneWayBlockOpTM.runFrom cfg k) =
          OneWayInPlaceAction.apply (blkAct 0 blkNop (some .copyRest) 1
            (some (cfg.ioTape ⟨cfg.writePos.val + k, by omega⟩)))
            (oneWayBlockOpTM.runFrom cfg k) := by
        dsimp only [OneWayInPlaceTM.step_eq]; rw [hs]
        change OneWayInPlaceAction.apply (match (oneWayBlockOpTM.runFrom cfg k).readSymbol with
          | some b => blkAct 0 blkNop (some .copyRest) 1 (some b)
          | none => blkAct 0 blkNop none 0 none) (oneWayBlockOpTM.runFrom cfg k) = _
        rw [hrs]
      rw [hact]
      unfold blkAct blkNop; dsimp only [OneWayInPlaceAction.apply_eq]
      have hlt : (oneWayBlockOpTM.runFrom cfg k).writePos.val < p := by omega
      refine ⟨rfl, by rw [dite_eq_left hlt]; dsimp only; omega,
        by
          simp only [OneWayInPlaceCfg.clampReadPos_val, dite_eq_left hlt]
          omega, ?_, ?_⟩
      · simp only [hlt, ↓reduceDIte, hio]
        funext idx
        by_cases he : idx = ⟨(oneWayBlockOpTM.runFrom cfg k).writePos.val, hlt⟩
        · subst he; rw [Function.update_self]; congr 1; ext; dsimp; omega
        · rw [Function.update_of_ne he]
      · funext i; rw [hwp]; simp
  set d := p - cfg.writePos.val
  have hd := hloop d (by omega)
  have hd_w : (oneWayBlockOpTM.runFrom cfg d).writePos.val = p := by omega
  have hd_r : (oneWayBlockOpTM.runFrom cfg d).readPos.val = p + 1 := by omega
  have hfin : oneWayBlockOpTM.runFrom cfg (d + 1) =
      { oneWayBlockOpTM.runFrom cfg d with state := none } := by
    rw [OneWayInPlaceTM.runFrom_succ]
    dsimp only [OneWayInPlaceTM.step_eq]; rw [hd.1]
    have hrs : (oneWayBlockOpTM.runFrom cfg d).readSymbol = none := by
      dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp [hd_r]
    change OneWayInPlaceAction.apply (match (oneWayBlockOpTM.runFrom cfg d).readSymbol with
      | some b => blkAct 0 blkNop (some .copyRest) 1 (some b)
      | none => blkAct 0 blkNop none 0 none) (oneWayBlockOpTM.runFrom cfg d) = _
    rw [hrs]
    unfold blkAct blkNop; dsimp only [OneWayInPlaceAction.apply_eq]
    refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ rfl (funext fun _ => by simp)
    ext; simp [OneWayInPlaceCfg.clampReadPos_val, hd_w, hd_r]
  refine ⟨by rw [hfin], by rw [hfin]; exact hd_w, by rw [hfin]; exact hd.2.2.2.1, ?_⟩
  refine blkHeadsIn_of_const hcap fun r hr => ?_
  by_cases hle : r ≤ d
  · exact (hloop r (by omega)).2.2.2.2
  · have : r = d + 1 := by omega
    subst this; rw [hfin]; exact hd.2.2.2.2

/-- Rewinding from `.abortCheck` (with `readPos = p + 1`) reaches `.copyRest` with
`readPos = writePos + 1`, leaving `ioTape`, `writePos`, and all work tapes untouched. -/
theorem blk_run_abortCheck {aux : List Bool} {p : ℕ}
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p) (cap : ℕ)
    (hst : cfg.state = some .abortCheck)
    (hrp : cfg.readPos.val = p + 1)
    (hcap : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap) :
    let t := p - cfg.writePos.val + 2
    let c := oneWayBlockOpTM.runFrom cfg t
    c.state = some .copyRest ∧ c.writePos = cfg.writePos ∧
    c.readPos.val = cfg.writePos.val + 1 ∧ c.ioTape = cfg.ioTape ∧
    c.workTapePos = cfg.workTapePos ∧ BlkHeadsIn aux cfg t cap := by
  have h1 : oneWayBlockOpTM.runFrom cfg 1 =
      { cfg with state := some .abortRew, readPos := ⟨p, by omega⟩ } := by
    change oneWayBlockOpTM.step cfg = _
    dsimp only [OneWayInPlaceTM.step_eq]; rw [hst]
    dsimp only [oneWayBlockOpTM]; unfold blkAct blkNop; dsimp only [OneWayInPlaceAction.apply_eq]
    ext
    · rfl
    · simp
    · rfl
    · rfl
    · have hw := cfg.writePos.isLt
      simp [OneWayInPlaceCfg.clampReadPos_val, hrp]; omega
    · rfl
    · simp
  have hloop : ∀ k (hk : k ≤ p - cfg.writePos.val),
      oneWayBlockOpTM.runFrom cfg (1 + k) =
        { cfg with state := some .abortRew, readPos := ⟨p - k, by omega⟩ } := by
    intro k hk
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega, OneWayInPlaceTM.runFrom_succ, ih (by omega)]
      dsimp only [OneWayInPlaceTM.step_eq]
      let cfgK : OneWayInPlaceCfg 3 BlockOpState aux p :=
        { cfg with
          state := some .abortRew,
          readPos := ⟨p - k, by omega⟩ }
      have hrs : cfgK.readSymbol = some (cfg.ioTape ⟨p - k - 1, by omega⟩) := by
        unfold cfgK; dsimp only [OneWayInPlaceCfg.readSymbol_eq]
        have ha : ¬ p - k ≤ cfg.writePos.val := by omega
        have hb : p - k ≠ p + 1 := by omega
        simp [ha, hb]
      dsimp only [oneWayBlockOpTM]
      change OneWayInPlaceAction.apply (match cfgK.readSymbol with
        | some _ => blkAct 0 blkNop (some .abortRew) (-1) none
        | none => blkAct 0 blkNop (some .copyRest) 1 none) cfgK = _
      rw [hrs]
      unfold blkAct blkNop cfgK; dsimp only [OneWayInPlaceAction.apply_eq]
      ext
      · rfl
      · simp
      · rfl
      · rfl
      · simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · rfl
      · simp
  set d := p - cfg.writePos.val
  have hfin : oneWayBlockOpTM.runFrom cfg (d + 2) =
      { cfg with state := some .copyRest, readPos := ⟨cfg.writePos.val + 1, by omega⟩ } := by
    rw [show d + 2 = (1 + d) + 1 by omega, OneWayInPlaceTM.runFrom_succ, hloop d le_rfl]
    dsimp only [OneWayInPlaceTM.step_eq]
    have hpeq : p - d = cfg.writePos.val := by have := cfg.writePos.isLt; omega
    let cfgD : OneWayInPlaceCfg 3 BlockOpState aux p :=
      { cfg with
        state := some .abortRew,
        readPos := ⟨p - d, by omega⟩ }
    have hrs : cfgD.readSymbol = none := by
      unfold cfgD; dsimp only [OneWayInPlaceCfg.readSymbol_eq]; simp [hpeq]
    dsimp only [oneWayBlockOpTM]
    change OneWayInPlaceAction.apply (match cfgD.readSymbol with
      | some _ => blkAct 0 blkNop (some .abortRew) (-1) none
      | none => blkAct 0 blkNop (some .copyRest) 1 none) cfgD = _
    rw [hrs]
    unfold blkAct blkNop cfgD; dsimp only [OneWayInPlaceAction.apply_eq]
    ext
    · rfl
    · simp
    · rfl
    · rfl
    · have := cfg.writePos.isLt
      simp [OneWayInPlaceCfg.clampReadPos_val, hpeq]; omega
    · rfl
    · simp
  refine ⟨by rw [hfin], by rw [hfin], by rw [hfin], by rw [hfin], by rw [hfin], ?_⟩
  refine blkHeadsIn_of_const hcap fun r hr => ?_
  by_cases h0 : r = 0
  · subst h0; rfl
  · by_cases hle : r ≤ 1 + d
    · have := hloop (r - 1) (by omega)
      rw [show 1 + (r - 1) = r by omega] at this
      rw [this]
    · have : r = d + 2 := by omega
      subst this; rw [hfin]

/-- Rewinding a tape `fld` holding `tapeSeg l` from position `pos` (`0 ≤ pos ≤ l.length`) down to
cell `0` and stepping right to cell `1`. -/
theorem blk_run_rewTape {aux : List Bool} {p : ℕ}
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p) (stRew stNext : BlockOpState)
    (fld : Fin 3) (l : List Bool) (pos cap : ℕ)
    (hst : cfg.state = some stRew)
    (hwr : cfg.writePos.val ≤ cfg.readPos.val)
    (htape : cfg.workTapes fld = tapeSeg l)
    (hpos : cfg.workTapePos fld = (pos : ℤ))
    (hpos_le : pos ≤ l.length)
    (hcap_l : l.length + 1 ≤ cap)
    (hcap : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap)
    (htr_some : ∀ auxS readS wS b, wS fld = some b →
      oneWayBlockOpTM.tr stRew auxS readS wS = blkAct 0 (blkOne fld (none, -1)) (some stRew) 0 none)
    (htr_none : ∀ auxS readS wS, wS fld = none →
      oneWayBlockOpTM.tr stRew auxS readS wS =
        blkAct 0 (blkOne fld (none, 1)) (some stNext) 0 none) :
    let t := pos + 1
    let c := oneWayBlockOpTM.runFrom cfg t
    c.state = some stNext ∧ c.auxPos = cfg.auxPos ∧ c.ioTape = cfg.ioTape ∧
    c.writePos = cfg.writePos ∧ c.readPos = cfg.readPos ∧ c.workTapes = cfg.workTapes ∧
    c.workTapePos = Function.update cfg.workTapePos fld 1 ∧
    BlkHeadsIn aux cfg t cap := by
  have hloop : ∀ k (hk : k ≤ pos),
      oneWayBlockOpTM.runFrom cfg k =
        { cfg with workTapePos := Function.update cfg.workTapePos fld ((pos - k : ℕ) : ℤ) } := by
    intro k hk
    induction k with
    | zero =>
      rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
      refine OneWayInPlaceCfg.ext rfl rfl rfl rfl rfl rfl (funext fun i => ?_)
      dsimp only
      by_cases hi : i = fld
      · subst hi; rw [Function.update_self, Nat.sub_zero]; exact hpos
      · rw [Function.update_of_ne hi]
    | succ k ih =>
      rw [OneWayInPlaceTM.runFrom_succ, ih (by omega)]
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [hst]
      have hsym : cfg.workTapes fld (Function.update cfg.workTapePos fld ((pos - k : ℕ) : ℤ) fld) =
          some (l[pos - k - 1]'(by omega)) := by
        rw [Function.update_self, htape]
        have h := tapeSeg_inner (l := l) (i := pos - k - 1) (by omega)
        have heq : (((pos - k - 1 : ℕ) : ℤ) + 1) = ((pos - k : ℕ) : ℤ) := by omega
        rwa [heq] at h
      rw [htr_some _ _ _ _ hsym]
      unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
      · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · funext i x; dsimp only; split_ifs <;> rfl
      · dsimp only
        by_cases hi : i = fld
        · subst hi
          have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
          simp only [↓reduceIte, Function.update_self, hcn]; omega
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
  have hfin : oneWayBlockOpTM.runFrom cfg (pos + 1) =
      { cfg with state := some stNext, workTapePos := Function.update cfg.workTapePos fld 1 } := by
    rw [OneWayInPlaceTM.runFrom_succ, hloop pos le_rfl]
    dsimp only [OneWayInPlaceTM.step_eq]
    simp only [hst]
    have hsym : cfg.workTapes fld (Function.update cfg.workTapePos fld ((pos - pos : ℕ) : ℤ) fld) =
        none := by
      rw [Function.update_self, htape, Nat.sub_self, Nat.cast_zero, tapeSeg_zero]
    rw [htr_none _ _ _ hsym]
    unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
    refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
    · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
    · funext i x; dsimp only; split_ifs <;> rfl
    · dsimp only
      by_cases hi : i = fld
      · subst hi
        have hcp : ((1 : SignType).cast : ℤ) = 1 := rfl
        simp only [↓reduceIte, Function.update_self, Nat.sub_self, Nat.cast_zero, hcp]; omega
      · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
  refine ⟨by rw [hfin], by rw [hfin], by rw [hfin], by rw [hfin], by rw [hfin], by rw [hfin],
    by rw [hfin], fun r hr i => ?_⟩
  by_cases hle : r ≤ pos
  · rw [hloop r hle]
    dsimp only
    by_cases hi : i = fld
    · subst hi; simp; omega
    · rw [Function.update_of_ne hi]; exact hcap i
  · have : r = pos + 1 := by omega
    subst this; rw [hfin]; dsimp only
    by_cases hi : i = fld
    · subst hi; simp; omega
    · rw [Function.update_of_ne hi]; exact hcap i

/-- Run the binary counter check-and-decrement subroutine from `.cntScan m isD`.
* When `lsbVal l = 0`, reaches the loop-exit state in `2 * l.length + 2` steps with `l` unchanged.
* When `lsbVal l > 0`, reaches the loop-body state in `≤ 4 * l.length + 6` steps with `l` replaced
  by `lsbDec l`. -/
theorem blk_run_cnt {aux : List Bool} {p : ℕ}
    (cfg : OneWayInPlaceCfg 3 BlockOpState aux p) (m isD : Bool) (l : List Bool) (cap : ℕ)
    (hst : cfg.state = some (.cntScan m isD))
    (hwr : cfg.writePos.val ≤ cfg.readPos.val)
    (htape : cfg.workTapes (if isD then 1 else 0) = tapeSeg l)
    (hpos : cfg.workTapePos (if isD then 1 else 0) = 1)
    (hcap_l : l.length + 1 ≤ cap)
    (hcap : ∀ i : Fin 3, 0 ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ cap) :
    let fld : Fin 3 := if isD then 1 else 0
    if lsbVal l = 0 then
      ∃ t ≤ 2 * l.length + 3,
        let c := oneWayBlockOpTM.runFrom cfg t
        c.state = some (if !isD then (if !m then .delSkip else .insSwap)
          else (if !m then .delEmit else .copyRest)) ∧
        c.auxPos = cfg.auxPos ∧ c.ioTape = cfg.ioTape ∧
        c.writePos = cfg.writePos ∧ c.readPos = cfg.readPos ∧
        c.workTapes = cfg.workTapes ∧ c.workTapePos = cfg.workTapePos ∧
        BlkHeadsIn aux cfg t cap
    else
      ∃ t ≤ 4 * l.length + 6,
        let c := oneWayBlockOpTM.runFrom cfg t
        c.state = some (if !isD then .copyA m else if !m then .delCopyD else .insFifoStart) ∧
        c.auxPos = cfg.auxPos ∧ c.ioTape = cfg.ioTape ∧
        c.writePos = cfg.writePos ∧ c.readPos = cfg.readPos ∧
        c.workTapes = Function.update cfg.workTapes fld (tapeSeg (lsbDec l)) ∧
        c.workTapePos = cfg.workTapePos ∧
        BlkHeadsIn aux cfg t cap := by
  dsimp only
  set fld : Fin 3 := if isD then 1 else 0
  have hscan : ∀ k (hk : k ≤ l.length),
      (∀ j (hj : j < k), l[j]'(by omega) = false) →
      oneWayBlockOpTM.runFrom cfg k =
        { cfg with workTapePos := Function.update cfg.workTapePos fld ((k : ℤ) + 1) } := by
    intro k hk hall
    induction k with
    | zero =>
      rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply]
      refine OneWayInPlaceCfg.ext rfl rfl rfl rfl rfl rfl (funext fun i => ?_)
      dsimp only
      by_cases hi : i = fld
      · subst hi; rw [Function.update_self]; simpa using hpos
      · rw [Function.update_of_ne hi]
    | succ k ih =>
      rw [OneWayInPlaceTM.runFrom_succ, ih (by omega) (fun j hj => hall j (by omega))]
      dsimp only [OneWayInPlaceTM.step_eq]
      simp only [hst, oneWayBlockOpTM]
      have hsym : cfg.workTapes fld (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) =
          some false := by
        rw [Function.update_self, htape, tapeSeg_inner (by omega : k < l.length),
          hall k (Nat.lt_succ_self k)]
      change OneWayInPlaceAction.apply
          (match cfg.workTapes fld (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) with
            | some false => blkAct 0 (blkOne fld (none, 1)) (some (.cntScan m isD)) 0 none
            | some true => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewNZ m isD)) 0 none
            | none => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewZ m isD)) 0 none) _ = _
      rw [hsym]
      unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
      · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · funext i x; dsimp only; split_ifs <;> rfl
      · dsimp only
        by_cases hi : i = fld
        · subst hi
          have hcp : ((1 : SignType).cast : ℤ) = 1 := rfl
          simp only [↓reduceIte, Function.update_self, hcp]; omega
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
  by_cases hz : lsbVal l = 0
  · rw [ite_eq_left hz]
    -- Zero case: scan all `l.length` false bits, hit `none`, rewind via `.cntRewZ`.
    have hall : ∀ j (hj : j < l.length), l[j]'hj = false := fun j hj =>
      (lsbVal_eq_zero_iff l).mp hz _ (List.getElem_mem hj)
    have hstep1 : oneWayBlockOpTM.runFrom cfg (l.length + 1) =
        { cfg with
          state := some (.cntRewZ m isD),
          workTapePos := Function.update cfg.workTapePos fld (l.length : ℤ) } := by
      rw [OneWayInPlaceTM.runFrom_succ, hscan l.length le_rfl hall]
      dsimp only [OneWayInPlaceTM.step_eq]; simp only [hst, oneWayBlockOpTM]
      have hsym : cfg.workTapes fld (Function.update cfg.workTapePos fld ((l.length : ℤ) + 1) fld) =
          none := by
        rw [Function.update_self, htape, tapeSeg_end]
      change OneWayInPlaceAction.apply
          (match cfg.workTapes fld
              (Function.update cfg.workTapePos fld ((l.length : ℤ) + 1) fld) with
            | some false => blkAct 0 (blkOne fld (none, 1)) (some (.cntScan m isD)) 0 none
            | some true => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewNZ m isD)) 0 none
            | none => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewZ m isD)) 0 none) _ = _
      rw [hsym]
      unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
      · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · funext i x; dsimp only; split_ifs <;> rfl
      · dsimp only
        by_cases hi : i = fld
        · subst hi
          have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
          simp only [↓reduceIte, Function.update_self, hcn]; omega
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
    have hbd1 : BlkHeadsIn aux cfg (l.length + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ l.length
      · rw [hscan r hle (fun j hj => hall j (by omega))]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
      · have : r = l.length + 1 := by omega
        subst this; rw [hstep1]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
    have hrew := blk_run_rewTape (oneWayBlockOpTM.runFrom cfg (l.length + 1))
      (.cntRewZ m isD)
      (if !isD then (if !m then .delSkip else .insSwap) else (if !m then .delEmit else .copyRest))
      fld l l.length cap (by rw [hstep1]) (by rw [hstep1]; exact hwr)
      (by rw [hstep1]; exact htape) (by rw [hstep1]; simp) le_rfl hcap_l (hbd1 _ le_rfl)
      (fun _ _ wS b hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
      (fun _ _ wS hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
    refine ⟨(l.length + 1) + (l.length + 1), by omega, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom cfg ((l.length + 1) + (l.length + 1)) =
        oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom cfg (l.length + 1)) (l.length + 1) := by
      dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply, add_comm]
    have hupd : Function.update (oneWayBlockOpTM.runFrom cfg (l.length + 1)).workTapePos fld 1 =
        cfg.workTapePos := by
      rw [hstep1]; funext i
      by_cases hi : i = fld
      · subst hi; simp [hpos]
      · simp [Function.update_of_ne hi]
    refine ⟨by rw [hrun]; exact hrew.1, by rw [hrun, hrew.2.1, hstep1],
      by rw [hrun, hrew.2.2.1, hstep1], by rw [hrun, hrew.2.2.2.1, hstep1],
      by rw [hrun, hrew.2.2.2.2.1, hstep1], by rw [hrun, hrew.2.2.2.2.2.1, hstep1],
      by rw [hrun, hrew.2.2.2.2.2.2.1, hupd], blkHeadsIn_trans hbd1 hrew.2.2.2.2.2.2.2⟩
  · rw [ite_eq_right hz]
    -- Nonzero case: find the least index `k < l.length` with `l[k] = true`.
    have hex : ∃ k : ℕ, ∃ hk : k < l.length, l[k]'hk = true := by
      by_contra hno
      push Not at hno
      have hall : ∀ b ∈ l, b = false := by
        intro b hb
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        exact Bool.eq_false_iff.mpr (hno k hk)
      exact hz ((lsbVal_eq_zero_iff l).mpr hall)
    let k := Nat.find hex
    obtain ⟨hk_lt, hk_true⟩ := Nat.find_spec hex
    have hk_false : ∀ j (hj : j < k), l[j]'(by omega) = false := fun j hj =>
      Bool.eq_false_iff.mpr fun ht => Nat.find_min hex hj ⟨by omega, ht⟩
    have hdec_eq : lsbDec l = List.replicate k true ++ [false] ++ l.drop (k + 1) := by
      have hgen : ∀ (bs : List Bool) (j : ℕ) (hj : j < bs.length),
          (∀ r (hr : r < j), bs[r]'(by omega) = false) → bs[j]'hj = true →
          lsbDec bs = List.replicate j true ++ [false] ++ bs.drop (j + 1) := by
        intro bs
        induction bs with
        | nil => intro j hj; simp at hj
        | cons b bs ih =>
          intro j hj hlt ht
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at ht; subst ht
            simp [lsbDec]
          | succ j =>
            have hb : b = false := hlt 0 (Nat.zero_lt_succ j)
            subst hb
            simp only [lsbDec, List.replicate_succ, List.cons_append, List.drop_succ_cons]
            congr 1
            exact ih j (by simpa using hj) (fun r hr => hlt (r + 1) (by omega))
              (by simpa using ht)
      exact hgen l k hk_lt hk_false hk_true
    -- Step 1: scan `k` false bits + hit `true` at cell `k + 1` → `.cntRewNZ` at pos `k`.
    have hstep1 : oneWayBlockOpTM.runFrom cfg (k + 1) =
        { cfg with
          state := some (.cntRewNZ m isD),
          workTapePos := Function.update cfg.workTapePos fld (k : ℤ) } := by
      rw [OneWayInPlaceTM.runFrom_succ, hscan k (by omega) hk_false]
      dsimp only [OneWayInPlaceTM.step_eq]; simp only [hst, oneWayBlockOpTM]
      have hsym : cfg.workTapes fld (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) =
          some true := by
        rw [Function.update_self, htape, tapeSeg_inner hk_lt, hk_true]
      change OneWayInPlaceAction.apply
          (match cfg.workTapes fld (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) with
            | some false => blkAct 0 (blkOne fld (none, 1)) (some (.cntScan m isD)) 0 none
            | some true => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewNZ m isD)) 0 none
            | none => blkAct 0 (blkOne fld (none, -1)) (some (.cntRewZ m isD)) 0 none) _ = _
      rw [hsym]
      unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
      · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · funext i x; dsimp only; split_ifs <;> rfl
      · dsimp only
        by_cases hi : i = fld
        · subst hi
          have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
          simp only [↓reduceIte, Function.update_self, hcn]; omega
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
    have hbd1 : BlkHeadsIn aux cfg (k + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ k
      · rw [hscan r (by omega) (fun j hj => hk_false j (by omega))]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
      · have : r = k + 1 := by omega
        subst this; rw [hstep1]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
    -- Step 2: rewind `.cntRewNZ` back to cell `1` → `.cntSub`.
    have hrew1 := blk_run_rewTape (oneWayBlockOpTM.runFrom cfg (k + 1))
      (.cntRewNZ m isD) (.cntSub m isD) fld l k cap
      (by rw [hstep1]) (by rw [hstep1]; exact hwr) (by rw [hstep1]; exact htape)
      (by rw [hstep1]; simp) (by omega) hcap_l (hbd1 _ le_rfl)
      (fun _ _ wS b hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
      (fun _ _ wS hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
    set t12 := (k + 1) + (k + 1)
    set cfg2 := oneWayBlockOpTM.runFrom cfg t12
    have hcfg2_eq : cfg2 = { cfg with state := some (.cntSub m isD) } := by
      have hrun : cfg2 = oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom cfg (k + 1)) (k + 1) := by
        unfold cfg2 t12; dsimp only [OneWayInPlaceTM.runFrom_eq]; rw [← Function.iterate_add_apply,
          add_comm]
      rw [hrun]
      refine OneWayInPlaceCfg.ext hrew1.1 (by rw [hrew1.2.1, hstep1])
        (by rw [hrew1.2.2.1, hstep1]) (by rw [hrew1.2.2.2.1, hstep1])
        (by rw [hrew1.2.2.2.2.1, hstep1]) (by rw [hrew1.2.2.2.2.2.1, hstep1])
        (funext fun i => ?_)
      rw [hrew1.2.2.2.2.2.2.1, hstep1]
      dsimp only
      by_cases hi : i = fld
      · subst hi; simp [hpos]
      · simp [Function.update_of_ne hi]
    have hbd12 : BlkHeadsIn aux cfg t12 cap := blkHeadsIn_trans hbd1 hrew1.2.2.2.2.2.2.2
    -- Step 3: `.cntSub` flips `k` leading `false`s to `true`, then flips `k`-th `true` to `false`.
    have hsub_loop : ∀ r (hr : r ≤ k),
        oneWayBlockOpTM.runFrom cfg2 r =
          { cfg with
            state := some (.cntSub m isD),
            workTapes := Function.update cfg.workTapes fld
              (tapeSeg (List.replicate r true ++ l.drop r)),
            workTapePos := Function.update cfg.workTapePos fld ((r : ℤ) + 1) } := by
      intro r hr
      induction r with
      | zero =>
        rw [OneWayInPlaceTM.runFrom_eq, Function.iterate_zero_apply, hcfg2_eq]
        refine OneWayInPlaceCfg.ext rfl rfl rfl rfl rfl (funext fun i => ?_) (funext fun i => ?_)
        · dsimp only
          by_cases hi : i = fld
          · subst hi; rw [Function.update_self]; simpa using htape
          · rw [Function.update_of_ne hi]
        · dsimp only
          by_cases hi : i = fld
          · subst hi; rw [Function.update_self]; simpa using hpos
          · rw [Function.update_of_ne hi]
      | succ r ih =>
        rw [OneWayInPlaceTM.runFrom_succ, ih (by omega)]
        dsimp only [OneWayInPlaceTM.step_eq]; simp only [oneWayBlockOpTM]
        set curL := List.replicate r true ++ l.drop r
        have hcurLen : curL.length = l.length := by simp [curL]; omega
        have hcur_r : curL[r]'(by omega) = false := by
          simp only [curL, List.getElem_append_right (by simp : (List.replicate r true).length ≤ r),
            List.length_replicate, Nat.sub_self, List.getElem_drop, add_zero]
          exact hk_false r (by omega)
        have hsym : Function.update cfg.workTapes fld (tapeSeg curL) fld
            (Function.update cfg.workTapePos fld ((r : ℤ) + 1) fld) = some false := by
          rw [Function.update_self, Function.update_self,
            tapeSeg_inner (by omega : r < curL.length), hcur_r]
        change OneWayInPlaceAction.apply
            (match Function.update cfg.workTapes fld (tapeSeg curL) fld
                (Function.update cfg.workTapePos fld ((r : ℤ) + 1) fld) with
              | some false =>
                blkAct 0 (blkOne fld (some (some true), 1)) (some (.cntSub m isD)) 0 none
              | _ =>
                blkAct 0 (blkOne fld (some (some false), -1)) (some (.cntRewDone m isD)) 0 none)
            _ = _
        rw [hsym]
        unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
        refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
        · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
        · funext i
          dsimp only
          by_cases hi : i = fld
          · subst hi
            simp only [↓reduceIte, Function.update_self]
            have hu := tapeSeg_update_inner (l := curL) (i := r) (by omega) true
            have hlist : curL.take r ++ [true] ++ curL.drop (r + 1) =
                List.replicate (r + 1) true ++ l.drop (r + 1) := by
              have ht1 : curL.take r = List.replicate r true := by
                dsimp only [curL]
                rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
              have hd1 : curL.drop (r + 1) = l.drop (r + 1) := by
                dsimp only [curL]
                rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
                  List.nil_append, List.drop_drop]
                congr 1; omega
              rw [ht1, hd1, List.replicate_succ', List.append_assoc]
            rw [hu, hlist]
          · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
        · dsimp only
          by_cases hi : i = fld
          · subst hi
            have hcp : ((1 : SignType).cast : ℤ) = 1 := rfl
            simp only [↓reduceIte, Function.update_self, hcp]; omega
          · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
    have hsub_fin : oneWayBlockOpTM.runFrom cfg2 (k + 1) =
        { cfg with
          state := some (.cntRewDone m isD),
          workTapes := Function.update cfg.workTapes fld (tapeSeg (lsbDec l)),
          workTapePos := Function.update cfg.workTapePos fld (k : ℤ) } := by
      rw [OneWayInPlaceTM.runFrom_succ, hsub_loop k le_rfl]
      dsimp only [OneWayInPlaceTM.step_eq]; simp only [oneWayBlockOpTM]
      set curL := List.replicate k true ++ l.drop k
      have hcurLen : curL.length = l.length := by simp [curL]; omega
      have hcur_k : curL[k]'(by omega) = true := by
        simp only [curL, List.getElem_append_right (by simp : (List.replicate k true).length ≤ k),
          List.length_replicate, Nat.sub_self, List.getElem_drop, add_zero]
        exact hk_true
      have hsym : Function.update cfg.workTapes fld (tapeSeg curL) fld
          (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) = some true := by
        rw [Function.update_self, Function.update_self, tapeSeg_inner (by omega : k < curL.length),
          hcur_k]
      change OneWayInPlaceAction.apply
          (match Function.update cfg.workTapes fld (tapeSeg curL) fld
              (Function.update cfg.workTapePos fld ((k : ℤ) + 1) fld) with
            | some false =>
              blkAct 0 (blkOne fld (some (some true), 1)) (some (.cntSub m isD)) 0 none
            | _ =>
              blkAct 0 (blkOne fld (some (some false), -1)) (some (.cntRewDone m isD)) 0 none)
          _ = _
      rw [hsym]
      unfold blkAct blkOne; dsimp only [OneWayInPlaceAction.apply_eq]
      refine OneWayInPlaceCfg.ext rfl (by simp) rfl rfl ?_ ?_ (funext fun i => ?_)
      · ext; have := cfg.readPos.isLt; simp [OneWayInPlaceCfg.clampReadPos_val]; omega
      · funext i
        dsimp only
        by_cases hi : i = fld
        · subst hi
          simp only [↓reduceIte, Function.update_self]
          have hu := tapeSeg_update_inner (l := curL) (i := k) (by omega) false
          have hlist : curL.take k ++ [false] ++ curL.drop (k + 1) = lsbDec l := by
            rw [hdec_eq]
            have ht1 : curL.take k = List.replicate k true := by
              dsimp only [curL]
              rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
            have hd1 : curL.drop (k + 1) = l.drop (k + 1) := by
              dsimp only [curL]
              rw [List.drop_append, List.length_replicate, List.drop_of_length_le (by simp),
                List.nil_append, List.drop_drop]
              congr 1; omega
            rw [ht1, hd1]
          rw [hu, hlist]
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]
      · dsimp only
        by_cases hi : i = fld
        · subst hi
          have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
          simp only [↓reduceIte, Function.update_self, hcn]; omega
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; simp
    have hbd3 : BlkHeadsIn aux cfg2 (k + 1) cap := by
      intro r hr i
      by_cases hle : r ≤ k
      · rw [hsub_loop r hle]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
      · have : r = k + 1 := by omega
        subst this; rw [hsub_fin]; dsimp only
        by_cases hi : i = fld
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact hcap i
    -- Step 4: rewind `.cntRewDone` back to cell `1` → body state.
    have hrew2 := blk_run_rewTape (oneWayBlockOpTM.runFrom cfg2 (k + 1))
      (.cntRewDone m isD)
      (if !isD then .copyA m else if !m then .delCopyD else .insFifoStart)
      fld (lsbDec l) k cap
      (by rw [hsub_fin]) (by rw [hsub_fin]; exact hwr) (by rw [hsub_fin]; simp)
      (by rw [hsub_fin]; simp) (by rw [length_lsbDec]; omega) (by rw [length_lsbDec]; exact hcap_l)
      (hbd3 _ le_rfl)
      (fun _ _ wS b hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
      (fun _ _ wS hb => by
        unfold oneWayBlockOpTM; dsimp only
        change (match wS fld with | some _ => _ | none => _) = _; rw [hb])
    refine ⟨t12 + ((k + 1) + (k + 1)), by dsimp only [t12]; omega, ?_⟩
    have hrun : oneWayBlockOpTM.runFrom cfg (t12 + ((k + 1) + (k + 1))) =
        oneWayBlockOpTM.runFrom (oneWayBlockOpTM.runFrom cfg2 (k + 1)) (k + 1) := by
      unfold cfg2; dsimp only [OneWayInPlaceTM.runFrom_eq]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    have hupd : Function.update (oneWayBlockOpTM.runFrom cfg2 (k + 1)).workTapePos fld 1 =
        cfg.workTapePos := by
      rw [hsub_fin]; funext i
      by_cases hi : i = fld
      · subst hi; simp [hpos]
      · simp [Function.update_of_ne hi]
    refine ⟨by rw [hrun]; exact hrew2.1, by rw [hrun, hrew2.2.1, hsub_fin],
      by rw [hrun, hrew2.2.2.1, hsub_fin], by rw [hrun, hrew2.2.2.2.1, hsub_fin],
      by rw [hrun, hrew2.2.2.2.2.1, hsub_fin], by rw [hrun, hrew2.2.2.2.2.2.1, hsub_fin],
      by rw [hrun, hrew2.2.2.2.2.2.2.1, hupd],
      blkHeadsIn_trans hbd12 (blkHeadsIn_trans hbd3 hrew2.2.2.2.2.2.2.2)⟩

end BlockOpMachine

end Papers.arxiv_2512_09374
