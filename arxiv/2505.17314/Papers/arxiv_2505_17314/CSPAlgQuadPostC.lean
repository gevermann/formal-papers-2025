module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgQuadPostB

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 3 (`quadCommitLevelCode`, `quadAdvanceStateCode`) and `quadPostCall0` for Theorem 4.3(2)

Implements and certifies the level-commit loop, control-state advancement, complete `postCall`
routine `quadPostCall0`, and final code `quadFinalCode0` on `quadBankSize F k` registers under
standard Lean axioms:

1. `quadCommitLevelCode` (`exec_quadCommitLevelCode`): in `42 * actLen + 20` steps, copies the
   diagonal-dominance boxes `diagB1..3[active[j]]` into `prev1..3[j]` and clears
   `diagSeen[active[j]] := 0`, restoring an all-zero `diagSeen` array.
2. `quadAdvanceStateCode` (`exec_quadAdvanceStateCode`): advances `(cIdx, bIdx, curD, sNext,
   w12, w23, w13, prevLen, actLen, cont)` according to `quadNextCtrl`, running
   `quadCommitLevelCode` only when descending to the next dyadic level (`curD + 1 < D ∧ 0 < actLen`)
   and resetting `prev[0] := (0, 0, 0)` when advancing to the next cross-weight triple.
3. `quadPostCall0` (`exec_quadPostCall0`) and `quadFinalCode0`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma finR_ne_w {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); omega) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_pc {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

private lemma oddAddr_ne_same {oddStart a i j : ℕ} (h : i ≠ j) :
    oddStart + 2 * (a + i) ≠ oddStart + 2 * (a + j) :=
  fun he ↦ h (by omega)

private lemma oddAddr_ne_lt {oddStart a b i j D : ℕ} (hab : a + D ≤ b) (hi : i < D) :
    oddStart + 2 * (a + i) ≠ oddStart + 2 * (b + j) := by
  omega

/-! ### 1. Pure Control State `QuadCtrl` and Transition `quadNextCtrl` -/

/-- Persistent scalar control registers of the Theorem 4.3(2) outer loop. -/
@[ext] structure QuadCtrl where
  /-- Current dyadic level `curD < D`. -/
  curD : ℕ
  /-- Child side-length base `sNext = P / 2^(curD + 1)`. -/
  sNext : ℕ
  /-- Target shifted cross weight `w12 ≤ 2 * quadCrossShift F a1 a2`. -/
  w12 : ℕ
  /-- Target shifted cross weight `w23 ≤ 2 * quadCrossShift F a2 a3`. -/
  w23 : ℕ
  /-- Target shifted cross weight `w13 ≤ 2 * quadCrossShift F a1 a3`. -/
  w13 : ℕ
  /-- Number of active parent boxes at level `curD`. -/
  prevLen : ℕ
  /-- Index of current parent box `< prevLen`. -/
  bIdx : ℕ
  /-- Index of current child box `< 2^k`. -/
  cIdx : ℕ
  /-- Number of distinct diagonals collected for level `curD + 1`. -/
  actLen : ℕ
  /-- Continuation flag (`1` while running, `0` once exhausted). -/
  cont : ℕ

/-- Upper bound `2 * quadCrossShift F (quadA1 k) (quadA2 k)` on `w12`. -/
@[expose] def quadW12Max (F : ConstraintFamily) (k : ℕ) : ℕ :=
  2 * quadCrossShift F (quadA1 k) (quadA2 k)

/-- Upper bound `2 * quadCrossShift F (quadA2 k) (quadA3 k)` on `w23`. -/
@[expose] def quadW23Max (F : ConstraintFamily) (k : ℕ) : ℕ :=
  2 * quadCrossShift F (quadA2 k) (quadA3 k)

/-- Upper bound `2 * quadCrossShift F (quadA1 k) (quadA3 k)` on `w13`. -/
@[expose] def quadW13Max (F : ConstraintFamily) (k : ℕ) : ℕ :=
  2 * quadCrossShift F (quadA1 k) (quadA3 k)

/-- Combined formulas for `quadW12Max`, `quadW23Max`, and `quadW13Max`. -/
theorem quadWMax_eq (F : ConstraintFamily) (k : ℕ) :
    quadW12Max F k = 2 * quadCrossShift F (quadA1 k) (quadA2 k) ∧
    quadW23Max F k = 2 * quadCrossShift F (quadA2 k) (quadA3 k) ∧
    quadW13Max F k = 2 * quadCrossShift F (quadA1 k) (quadA3 k) :=
  ⟨rfl, rfl, rfl⟩

/-- Pure transition of `QuadCtrl` performed by `quadAdvanceStateCode`. -/
@[expose] def quadNextCtrl (F : ConstraintFamily) (k D P : ℕ) (c : QuadCtrl) : QuadCtrl :=
  if c.cIdx + 1 < 2 ^ k then { c with cIdx := c.cIdx + 1 }
  else if c.bIdx + 1 < c.prevLen then { c with bIdx := c.bIdx + 1, cIdx := 0 }
  else if c.curD + 1 < D ∧ 0 < c.actLen then
    { c with curD := c.curD + 1, sNext := c.sNext / 2, prevLen := c.actLen,
             bIdx := 0, cIdx := 0, actLen := 0 }
  else if c.w13 < quadW13Max F k then
    { c with curD := 0, sNext := P / 2, w13 := c.w13 + 1, prevLen := 1,
             bIdx := 0, cIdx := 0, actLen := 0 }
  else if c.w23 < quadW23Max F k then
    { c with curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0, prevLen := 1,
             bIdx := 0, cIdx := 0, actLen := 0 }
  else if c.w12 < quadW12Max F k then
    { c with curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0, w13 := 0, prevLen := 1,
             bIdx := 0, cIdx := 0, actLen := 0 }
  else { c with bIdx := c.bIdx + 1, cIdx := 0, cont := 0 }

/-- Branch expansion of `quadNextCtrl`. -/
theorem quadNextCtrl_eq (F : ConstraintFamily) (k D P : ℕ) (c : QuadCtrl) :
    quadNextCtrl F k D P c =
      if c.cIdx + 1 < 2 ^ k then { c with cIdx := c.cIdx + 1 }
      else if c.bIdx + 1 < c.prevLen then { c with bIdx := c.bIdx + 1, cIdx := 0 }
      else if c.curD + 1 < D ∧ 0 < c.actLen then
        { c with curD := c.curD + 1, sNext := c.sNext / 2, prevLen := c.actLen,
                 bIdx := 0, cIdx := 0, actLen := 0 }
      else if c.w13 < quadW13Max F k then
        { c with curD := 0, sNext := P / 2, w13 := c.w13 + 1, prevLen := 1,
                 bIdx := 0, cIdx := 0, actLen := 0 }
      else if c.w23 < quadW23Max F k then
        { c with curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0, prevLen := 1,
                 bIdx := 0, cIdx := 0, actLen := 0 }
      else if c.w12 < quadW12Max F k then
        { c with curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0, w13 := 0, prevLen := 1,
                 bIdx := 0, cIdx := 0, actLen := 0 }
      else { c with bIdx := c.bIdx + 1, cIdx := 0, cont := 0 } := rfl

/-- Register-state agreement with a `QuadCtrl` value on registers `2, 10, 12..19`. -/
@[expose] def QuadCtrlRegs {F : ConstraintFamily} {k : ℕ} (c : QuadCtrl)
    (x : Data (quadBankSize F k)) : Prop :=
  x.regs (qR 2) = c.cont ∧ x.regs (qR 10) = c.curD ∧ x.regs (qR 12) = c.sNext ∧
  x.regs (qR 13) = c.w12 ∧ x.regs (qR 14) = c.w23 ∧ x.regs (qR 15) = c.w13 ∧
  x.regs (qR 16) = c.prevLen ∧ x.regs (qR 17) = c.bIdx ∧ x.regs (qR 18) = c.cIdx ∧
  x.regs (qR 19) = c.actLen

/-! ### 2. Level-Commit Loop `quadCommitLevelCode` (`O(actLen)`) -/

private def QuadCommitSlots (sl : QuadSlots) (D_cap : ℕ) : Prop :=
  sl.prev2 = sl.prev1 + D_cap ∧ sl.prev3 = sl.prev2 + D_cap ∧
  sl.diagSeen = sl.prev1 + 6 * D_cap ∧ sl.diagShift = sl.diagSeen + D_cap ∧
  sl.diagB1 = sl.diagShift + D_cap ∧ sl.diagB2 = sl.diagB1 + D_cap ∧
  sl.diagB3 = sl.diagB2 + D_cap ∧ sl.active = sl.prev1 + 11 * D_cap ∧
  sl.sortScratch = sl.active + D_cap ∧ sl.sortScratch ≤ sl.totalSlots

private lemma quadCommit_block_le {sl : QuadSlots} {D_cap : ℕ} (hsl : QuadCommitSlots sl D_cap) :
    sl.prev1 + D_cap ≤ sl.prev2 ∧ sl.prev1 + D_cap ≤ sl.prev3 ∧
    sl.prev1 + D_cap ≤ sl.diagSeen ∧ sl.prev1 + D_cap ≤ sl.diagB2 ∧
    sl.prev1 + D_cap ≤ sl.diagB3 ∧ sl.prev2 + D_cap ≤ sl.prev3 ∧
    sl.prev2 + D_cap ≤ sl.diagSeen ∧ sl.prev2 + D_cap ≤ sl.diagB3 ∧
    sl.prev3 + D_cap ≤ sl.diagSeen ∧ sl.diagSeen + D_cap ≤ sl.diagB1 ∧
    sl.diagSeen + D_cap ≤ sl.diagB2 ∧ sl.diagSeen + D_cap ≤ sl.diagB3 := by
  unfold QuadCommitSlots at hsl; omega

private lemma quadCommit_range {sl : QuadSlots} {D_cap : ℕ} (hsl : QuadCommitSlots sl D_cap) :
    sl.prev1 ≤ sl.prev2 ∧ sl.prev1 ≤ sl.prev3 ∧ sl.prev1 ≤ sl.diagSeen ∧
    sl.prev1 + D_cap ≤ sl.sortScratch ∧ sl.prev2 + D_cap ≤ sl.sortScratch ∧
    sl.prev3 + D_cap ≤ sl.sortScratch ∧ sl.diagSeen + D_cap ≤ sl.sortScratch ∧
    sl.diagSeen + D_cap ≤ sl.active := by
  unfold QuadCommitSlots at hsl; omega

private def quadCommitClearCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  .seq (.op (.const (qR 33) 11)) <|
  .seq (.op (.bin .mul (qR 32) (qR 33) (qR 23))) <|
  .seq (.op (.bin .add (qR 32) (qR 41) (qR 32))) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 42))) <|
  .seq (oddReadCode (qR 26) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.const (qR 33) 6)) <|
  .seq (.op (.bin .mul (qR 32) (qR 33) (qR 23))) <|
  .seq (.op (.bin .add (qR 32) (qR 41) (qR 32))) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 26))) <|
  oddWriteCode (qR 6) (qR 32) (qR 25) (qR 34)

private def quadCommitCopyCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 23))) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 23))) <|
  .seq (oddReadCode (qR 28) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 33) (qR 41) (qR 42))) <|
  .seq (oddWriteCode (qR 6) (qR 33) (qR 28) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 23))) <|
  .seq (oddReadCode (qR 28) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 33) (qR 33) (qR 23))) <|
  .seq (oddWriteCode (qR 6) (qR 33) (qR 28) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 23))) <|
  .seq (oddReadCode (qR 28) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 33) (qR 33) (qR 23))) <|
  .seq (oddWriteCode (qR 6) (qR 33) (qR 28) (qR 34)) <|
  .op (.bin .add (qR 42) (qR 42) (qR 24))

private lemma exec_quadCommitClearCode {F : ConstraintFamily} {k w oddStart D_cap j idx : ℕ}
    (sl : QuadSlots) (s : Data (quadBankSize F k))
    (hsl : QuadCommitSlots sl D_cap) (hj_D : j < D_cap) (hidx_lt : idx < D_cap)
    (hs_pb : s.regs (qR 41) = sl.prev1) (hs_j : s.regs (qR 42) = j)
    (hs_os : s.regs (qR 6) = oddStart) (hs_dc : s.regs (qR 23) = D_cap)
    (hs_0 : s.regs (qR 25) = 0) (hs_act : s.mem (oddStart + 2 * (sl.active + j)) = idx)
    (hfit : Fits w (oddStart + 2 * sl.totalSlots + 40)) :
    let R := quadBankSize F k
    ∃ b5 : Data R,
      ExecWithin w (quadCommitClearCode F k) s b5 14 ∧
      b5.mem = Function.update s.mem (oddStart + 2 * (sl.diagSeen + idx)) 0 ∧
      b5.regs (qR 32) = sl.diagSeen + idx ∧
      ∀ reg : Fin R, (reg.val < 26 ∨ reg = qR 41 ∨ reg = qR 42) → b5.regs reg = s.regs reg := by
  intro R
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rOddStart : Fin R := (qR 6); let rDCap : Fin R := (qR 23)
  let rZero : Fin R := (qR 25); let r26 : Fin R := (qR 26)
  let r32 : Fin R := (qR 32); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34); let rPB : Fin R := (qR 41)
  let rJ : Fin R := (qR 42)
  have hK_ne : ∀ {reg : Fin R}, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) →
      reg ≠ r26 ∧ reg ≠ r32 ∧ reg ≠ r33 ∧ reg ≠ rTmp := fun {reg} hK ↦ by
    rcases hK with h | rfl | rfl
    · exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w⟩
    · exact ⟨finR_ne, finR_ne, finR_ne, finR_ne⟩
    · exact ⟨finR_ne, finR_ne, finR_ne, finR_ne⟩
  have hact_le : sl.active + D_cap ≤ sl.totalSlots := by unfold QuadCommitSlots at hsl; omega
  have hseen_le : sl.diagSeen + D_cap ≤ sl.totalSlots := by unfold QuadCommitSlots at hsl; omega
  let a1 := s.set r33 11; let a2 := a1.set r32 (11 * D_cap)
  let a3 := a2.set r32 sl.active; let a4 := a3.set r32 (sl.active + j)
  have ea1 : ExecWithin (B := .standard) w (.op (.const r33 11)) s a1 1 :=
    ExecWithin.const (hb 11 (by omega))
  have ea2 : ExecWithin w (.op (.bin .mul r32 r33 rDCap)) a1 a2 1 :=
    exec_bin_pc .mul r32 r33 rDCap a1 (11 * D_cap)
      (by simp [a1, Function.update_of_ne (finR_ne : rDCap ≠ r33), rDCap, hs_dc, BinOp.eval])
      (hb _ (by unfold QuadCommitSlots at hsl; omega))
  have ea3 : ExecWithin w (.op (.bin .add r32 rPB r32)) a2 a3 1 :=
    exec_bin_pc .add r32 rPB r32 a2 sl.active
      (by simp [a2, a1, Function.update_of_ne (finR_ne : rPB ≠ r32),
            Function.update_of_ne (finR_ne : rPB ≠ r33), rPB, hs_pb, BinOp.eval,
            hsl.2.2.2.2.2.2.2.1]) (hb _ (by omega))
  have ea4 : ExecWithin w (.op (.bin .add r32 r32 rJ)) a3 a4 1 :=
    exec_bin_pc .add r32 r32 rJ a3 (sl.active + j)
      (by simp [a3, a2, a1, Function.update_of_ne (finR_ne : rJ ≠ r32),
            Function.update_of_ne (finR_ne : rJ ≠ r33), rJ, hs_j, BinOp.eval]) (hb _ (by omega))
  obtain ⟨a5, ea5, ha5_m, ha5_26, ha5_f⟩ :=
    exec_oddReadCode (w := w) r26 rOddStart r32 rTmp finR_ne a4 (hb _ (by
      simp [a4, a3, a2, a1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
        Function.update_of_ne (finR_ne : rOddStart ≠ r33), rOddStart, hs_os]; omega))
  have ha5_idx : a5.regs r26 = idx := by
    rw [ha5_26]; simp [a4, a3, a2, a1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
      Function.update_of_ne (finR_ne : rOddStart ≠ r33), rOddStart, hs_os, hs_act]
  have ha5_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → a5.regs reg = s.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [ha5_f reg hn.1 hn.2.2.2]
      simp [a4, a3, a2, a1, Function.update_of_ne hn.2.1, Function.update_of_ne hn.2.2.1]
  let b1 := a5.set r33 6; let b2 := b1.set r32 (6 * D_cap)
  let b3 := b2.set r32 sl.diagSeen; let b4 := b3.set r32 (sl.diagSeen + idx)
  have eb1 : ExecWithin (B := .standard) w (.op (.const r33 6)) a5 b1 1 :=
    ExecWithin.const (hb 6 (by omega))
  have eb2 : ExecWithin w (.op (.bin .mul r32 r33 rDCap)) b1 b2 1 :=
    exec_bin_pc .mul r32 r33 rDCap b1 (6 * D_cap)
      (by simp [b1, Function.update_of_ne (finR_ne : rDCap ≠ r33),
            ha5_k rDCap (Or.inl qd), rDCap, hs_dc, BinOp.eval])
      (hb _ (by unfold QuadCommitSlots at hsl; omega))
  have eb3 : ExecWithin w (.op (.bin .add r32 rPB r32)) b2 b3 1 :=
    exec_bin_pc .add r32 rPB r32 b2 sl.diagSeen
      (by simp [b2, b1, Function.update_of_ne (finR_ne : rPB ≠ r32),
            Function.update_of_ne (finR_ne : rPB ≠ r33),
            ha5_k rPB (Or.inr (Or.inl rfl)), rPB, hs_pb, BinOp.eval, hsl.2.2.1]) (hb _ (by omega))
  have eb4 : ExecWithin w (.op (.bin .add r32 r32 r26)) b3 b4 1 :=
    exec_bin_pc .add r32 r32 r26 b3 (sl.diagSeen + idx)
      (by simp [b3, b2, b1, Function.update_of_ne (finR_ne : r26 ≠ r32),
            Function.update_of_ne (finR_ne : r26 ≠ r33), ha5_idx, BinOp.eval]) (hb _ (by omega))
  obtain ⟨b5, eb5, hb5_m, hb5_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r32 rZero rTmp finR_ne finR_ne b4 (hb _ (by
      simp [b4, b3, b2, b1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
        Function.update_of_ne (finR_ne : rOddStart ≠ r33),
        ha5_k rOddStart (Or.inl qd), rOddStart, hs_os]; omega))
  have eAll := ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq
    (eb1.seq (eb2.seq (eb3.seq (eb4.seq eb5))))))))
  refine ⟨b5, eAll.mono (by decide), ?_, by rw [hb5_f r32 finR_ne]; simp [b4], fun reg hK ↦ by
    have hn := hK_ne hK; rw [hb5_f reg hn.2.2.2]
    simp [b4, b3, b2, b1, Function.update_of_ne hn.2.1, Function.update_of_ne hn.2.2.1,
      ha5_k reg hK]⟩
  rw [hb5_m]; simp [b4, b3, b2, b1, ha5_m, a4, a3, a2, a1,
    Function.update_of_ne (finR_ne : rOddStart ≠ r32),
    Function.update_of_ne (finR_ne : rOddStart ≠ r33),
    Function.update_of_ne (finR_ne : rZero ≠ r32),
    Function.update_of_ne (finR_ne : rZero ≠ r33),
    ha5_k rOddStart (Or.inl qd), ha5_k rZero (Or.inl qd), rOddStart, hs_os, rZero, hs_0]

private lemma exec_quadCommitCopyCode {F : ConstraintFamily} {k w oddStart D_cap j idx v1 v2 v3 : ℕ}
    (sl : QuadSlots) (b5 : Data (quadBankSize F k))
    (hsl : QuadCommitSlots sl D_cap) (hj_D : j < D_cap) (hidx_lt : idx < D_cap)
    (hb_pb : b5.regs (qR 41) = sl.prev1) (hb_j : b5.regs (qR 42) = j)
    (hb_32 : b5.regs (qR 32) = sl.diagSeen + idx)
    (hb_os : b5.regs (qR 6) = oddStart) (hb_dc : b5.regs (qR 23) = D_cap)
    (hb_1 : b5.regs (qR 24) = 1)
    (hb_v1 : b5.mem (oddStart + 2 * (sl.diagB1 + idx)) = v1)
    (hb_v2 : b5.mem (oddStart + 2 * (sl.diagB2 + idx)) = v2)
    (hb_v3 : b5.mem (oddStart + 2 * (sl.diagB3 + idx)) = v3)
    (hfit : Fits w (oddStart + 2 * sl.totalSlots + 40)) :
    let R := quadBankSize F k
    ∃ t : Data R,
      ExecWithin w (quadCommitCopyCode F k) b5 t 26 ∧
      t.mem = Function.update (Function.update (Function.update b5.mem
        (oddStart + 2 * (sl.prev1 + j)) v1)
        (oddStart + 2 * (sl.prev2 + j)) v2)
        (oddStart + 2 * (sl.prev3 + j)) v3 ∧
      t.regs (qR 42) = j + 1 ∧
      ∀ reg : Fin R, (reg.val < 26 ∨ reg = qR 41) → t.regs reg = b5.regs reg := by
  intro R
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rOddStart : Fin R := (qR 6); let rDCap : Fin R := (qR 23)
  let rOne : Fin R := (qR 24); let r28 : Fin R := (qR 28)
  let r32 : Fin R := (qR 32); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34); let rPB : Fin R := (qR 41)
  let rJ : Fin R := (qR 42)
  have hK_ne : ∀ {reg : Fin R}, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) →
      reg ≠ r28 ∧ reg ≠ r32 ∧ reg ≠ r33 ∧ reg ≠ rTmp := fun {reg} hK ↦ by
    rcases hK with h | rfl | rfl
    · exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w⟩
    · exact ⟨finR_ne, finR_ne, finR_ne, finR_ne⟩
    · exact ⟨finR_ne, finR_ne, finR_ne, finR_ne⟩
  have hblk := quadCommit_block_le hsl
  have htot : sl.prev1 + D_cap ≤ sl.totalSlots ∧ sl.prev2 + D_cap ≤ sl.totalSlots ∧
      sl.prev3 + D_cap ≤ sl.totalSlots ∧ sl.diagShift + D_cap ≤ sl.totalSlots ∧
      sl.diagB1 + D_cap ≤ sl.totalSlots ∧ sl.diagB2 + D_cap ≤ sl.totalSlots ∧
      sl.diagB3 + D_cap ≤ sl.totalSlots := by unfold QuadCommitSlots at hsl; omega
  let c1 := b5.set r32 (sl.diagShift + idx); let c2 := c1.set r32 (sl.diagB1 + idx)
  have ec1 : ExecWithin w (.op (.bin .add r32 r32 rDCap)) b5 c1 1 :=
    exec_bin_pc .add r32 r32 rDCap b5 (sl.diagShift + idx)
      (by rw [BinOp.eval, hb_32, hb_dc, hsl.2.2.2.1]; omega) (hb _ (by omega))
  have ec2 : ExecWithin w (.op (.bin .add r32 r32 rDCap)) c1 c2 1 :=
    exec_bin_pc .add r32 r32 rDCap c1 (sl.diagB1 + idx)
      (by simp [c1, Function.update_of_ne (finR_ne : rDCap ≠ r32), rDCap, hb_dc, BinOp.eval,
            hsl.2.2.2.2.1]; omega) (hb _ (by omega))
  obtain ⟨c3, ec3, hc3_m, hc3_28, hc3_f⟩ :=
    exec_oddReadCode (w := w) r28 rOddStart r32 rTmp finR_ne c2 (hb _ (by
      simp [c2, c1, Function.update_of_ne (finR_ne : rOddStart ≠ r32), rOddStart, hb_os]; omega))
  have hc3_v1 : c3.regs r28 = v1 := by
    rw [hc3_28]; simp [c2, c1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
      rOddStart, hb_os, hb_v1]
  have hc3_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → c3.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hc3_f reg hn.1 hn.2.2.2]
      simp [c2, c1, Function.update_of_ne hn.2.1]
  have hc3_32 : c3.regs r32 = sl.diagB1 + idx := by rw [hc3_f r32 finR_ne finR_ne]; simp [c2]
  let c4 := c3.set r33 (sl.prev1 + j)
  have ec4 : ExecWithin w (.op (.bin .add r33 rPB rJ)) c3 c4 1 :=
    exec_bin_pc .add r33 rPB rJ c3 (sl.prev1 + j)
      (by rw [BinOp.eval, hc3_k rPB (Or.inr (Or.inl rfl)), hb_pb,
            hc3_k rJ (Or.inr (Or.inr rfl)), hb_j]) (hb _ (by omega))
  obtain ⟨c5, ec5, hc5_m, hc5_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r33 r28 rTmp finR_ne finR_ne c4 (hb _ (by
      simp [c4, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
        hc3_k rOddStart (Or.inl qd), rOddStart, hb_os]; omega))
  have hc5_mem : c5.mem = Function.update b5.mem (oddStart + 2 * (sl.prev1 + j)) v1 := by
    rw [hc5_m]; simp [c4, hc3_m, c2, c1, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
      Function.update_of_ne (finR_ne : r28 ≠ r33),
      hc3_k rOddStart (Or.inl qd), rOddStart, hb_os, hc3_v1]
  have hc5_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → c5.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hc5_f reg hn.2.2.2]
      simp [c4, Function.update_of_ne hn.2.2.1, hc3_k reg hK]
  have hc5_32 : c5.regs r32 = sl.diagB1 + idx := by
    rw [hc5_f r32 finR_ne]; simp [c4, Function.update_of_ne (finR_ne : r32 ≠ r33), hc3_32]
  have hc5_33 : c5.regs r33 = sl.prev1 + j := by rw [hc5_f r33 finR_ne]; simp [c4]
  let d1 := c5.set r32 (sl.diagB2 + idx)
  have ed1 : ExecWithin w (.op (.bin .add r32 r32 rDCap)) c5 d1 1 :=
    exec_bin_pc .add r32 r32 rDCap c5 (sl.diagB2 + idx)
      (by rw [BinOp.eval, hc5_32, hc5_k rDCap (Or.inl qd), hb_dc, hsl.2.2.2.2.2.1]; omega)
      (hb _ (by omega))
  obtain ⟨d2, ed2, hd2_m, hd2_28, hd2_f⟩ :=
    exec_oddReadCode (w := w) r28 rOddStart r32 rTmp finR_ne d1 (hb _ (by
      simp [d1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
        hc5_k rOddStart (Or.inl qd), rOddStart, hb_os]; omega))
  have hd2_v2 : d2.regs r28 = v2 := by
    rw [hd2_28]; simp [d1, hc5_mem, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
      hc5_k rOddStart (Or.inl qd), rOddStart, hb_os,
      Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.1 hj_D).symm, hb_v2]
  have hd2_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → d2.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hd2_f reg hn.1 hn.2.2.2]
      simp [d1, Function.update_of_ne hn.2.1, hc5_k reg hK]
  have hd2_32 : d2.regs r32 = sl.diagB2 + idx := by rw [hd2_f r32 finR_ne finR_ne]; simp [d1]
  have hd2_33 : d2.regs r33 = sl.prev1 + j := by
    rw [hd2_f r33 finR_ne finR_ne]; simp [d1, Function.update_of_ne (finR_ne : r33 ≠ r32), hc5_33]
  let d3 := d2.set r33 (sl.prev2 + j)
  have ed3 : ExecWithin w (.op (.bin .add r33 r33 rDCap)) d2 d3 1 :=
    exec_bin_pc .add r33 r33 rDCap d2 (sl.prev2 + j)
      (by rw [BinOp.eval, hd2_33, hd2_k rDCap (Or.inl qd), hb_dc, hsl.1]; omega) (hb _ (by omega))
  obtain ⟨d4, ed4, hd4_m, hd4_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r33 r28 rTmp finR_ne finR_ne d3 (hb _ (by
      simp [d3, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
        hd2_k rOddStart (Or.inl qd), rOddStart, hb_os]; omega))
  have hd4_mem : d4.mem = Function.update c5.mem (oddStart + 2 * (sl.prev2 + j)) v2 := by
    rw [hd4_m]; simp [d3, hd2_m, d1, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
      Function.update_of_ne (finR_ne : r28 ≠ r33),
      hd2_k rOddStart (Or.inl qd), rOddStart, hb_os, hd2_v2]
  have hd4_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → d4.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hd4_f reg hn.2.2.2]
      simp [d3, Function.update_of_ne hn.2.2.1, hd2_k reg hK]
  have hd4_32 : d4.regs r32 = sl.diagB2 + idx := by
    rw [hd4_f r32 finR_ne]; simp [d3, Function.update_of_ne (finR_ne : r32 ≠ r33), hd2_32]
  have hd4_33 : d4.regs r33 = sl.prev2 + j := by rw [hd4_f r33 finR_ne]; simp [d3]
  let f1 := d4.set r32 (sl.diagB3 + idx)
  have ef1 : ExecWithin w (.op (.bin .add r32 r32 rDCap)) d4 f1 1 :=
    exec_bin_pc .add r32 r32 rDCap d4 (sl.diagB3 + idx)
      (by rw [BinOp.eval, hd4_32, hd4_k rDCap (Or.inl qd), hb_dc, hsl.2.2.2.2.2.2.1]; omega)
      (hb _ (by omega))
  obtain ⟨f2, ef2, hf2_m, hf2_28, hf2_f⟩ :=
    exec_oddReadCode (w := w) r28 rOddStart r32 rTmp finR_ne f1 (hb _ (by
      simp [f1, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
        hd4_k rOddStart (Or.inl qd), rOddStart, hb_os]; omega))
  have hf2_v3 : f2.regs r28 = v3 := by
    rw [hf2_28]; simp [f1, hd4_mem, hc5_mem, Function.update_of_ne (finR_ne : rOddStart ≠ r32),
      hd4_k rOddStart (Or.inl qd), rOddStart, hb_os,
      Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.1 hj_D).symm,
      Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.1 hj_D).symm, hb_v3]
  have hf2_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → f2.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hf2_f reg hn.1 hn.2.2.2]
      simp [f1, Function.update_of_ne hn.2.1, hd4_k reg hK]
  have hf2_33 : f2.regs r33 = sl.prev2 + j := by
    rw [hf2_f r33 finR_ne finR_ne]; simp [f1, Function.update_of_ne (finR_ne : r33 ≠ r32), hd4_33]
  let f3 := f2.set r33 (sl.prev3 + j)
  have ef3 : ExecWithin w (.op (.bin .add r33 r33 rDCap)) f2 f3 1 :=
    exec_bin_pc .add r33 r33 rDCap f2 (sl.prev3 + j)
      (by rw [BinOp.eval, hf2_33, hf2_k rDCap (Or.inl qd), hb_dc, hsl.2.1]; omega) (hb _ (by omega))
  obtain ⟨f4, ef4, hf4_m, hf4_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r33 r28 rTmp finR_ne finR_ne f3 (hb _ (by
      simp [f3, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
        hf2_k rOddStart (Or.inl qd), rOddStart, hb_os]; omega))
  have hf4_mem : f4.mem = Function.update d4.mem (oddStart + 2 * (sl.prev3 + j)) v3 := by
    rw [hf4_m]; simp [f3, hf2_m, f1, Function.update_of_ne (finR_ne : rOddStart ≠ r33),
      Function.update_of_ne (finR_ne : r28 ≠ r33),
      hf2_k rOddStart (Or.inl qd), rOddStart, hb_os, hf2_v3]
  have hf4_k : ∀ reg, (reg.val < 26 ∨ reg = rPB ∨ reg = rJ) → f4.regs reg = b5.regs reg :=
    fun reg hK ↦ by
      have hn := hK_ne hK; rw [hf4_f reg hn.2.2.2]
      simp [f3, Function.update_of_ne hn.2.2.1, hf2_k reg hK]
  let t := f4.set rJ (j + 1)
  have ef5 : ExecWithin w (.op (.bin .add rJ rJ rOne)) f4 t 1 :=
    exec_bin_pc .add rJ rJ rOne f4 (j + 1)
      (by rw [BinOp.eval, hf4_k rJ (Or.inr (Or.inr rfl)), hb_j, hf4_k rOne (Or.inl qd), hb_1])
      (hb _ (by omega))
  have eAll := ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ed1.seq (ed2.seq (ed3.seq
    (ed4.seq (ef1.seq (ef2.seq (ef3.seq (ef4.seq ef5))))))))))))
  refine ⟨t, eAll.mono (by decide), by change f4.mem = _; rw [hf4_mem, hd4_mem, hc5_mem],
    by simp [t, rJ], fun reg hK ↦ by
      have hne : reg ≠ rJ := hK.elim (fun h ↦ finR_ne_w) (fun h ↦ h ▸ finR_ne)
      simp [t, Function.update_of_ne hne,
        hf4_k reg (hK.elim Or.inl (fun e ↦ Or.inr (Or.inl e)))]⟩

/-- Copies `diagB1..3[active[j]]` into `prev1..3[j]` and clears `diagSeen[active[j]] := 0` for
`0 ≤ j < rActLen`, preserving all registers `0..25` and all memory outside `prev1..3` and
`diagSeen`. -/
def quadCommitLevelCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rActLen : Fin R := (qR 19); let r27 : Fin R := (qR 27)
  let rPB : Fin R := (qR 41); let rJ : Fin R := (qR 42)
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.copy rPB r27)) <|
  .seq (.op (.const rJ 0)) <|
  .loop (.lt rJ rActLen) (.seq (quadCommitClearCode F k) (quadCommitCopyCode F k))

/-- Execution certificate for `quadCommitLevelCode`: copies `diagB1..3[active[j]] → prev1..3[j]`
and clears all `diagSeen` entries to `0` in `42 * actLen + 20` steps. -/
theorem exec_quadCommitLevelCode {F : ConstraintFamily} {k w P oddStart : ℕ}
    (n m actLen : ℕ) (x : Data (quadBankSize F k))
    (hdiag : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
      (mkQuadSlots n m P k) actLen x.mem)
    (hr_n : x.regs (qR 4) = n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_al : x.regs (qR 19) = actLen)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots n m P k).totalSlots + 40)) :
    let R := quadBankSize F k
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let D_cap := N2 * N3 + N1 * N3 + N1 * N2
    let sl := mkQuadSlots n m P k
    ∃ y : Data R,
      ExecWithin w (quadCommitLevelCode F k) x y (42 * actLen + 20) ∧
      (∀ j < actLen,
        let idx := x.mem (oddStart + 2 * (sl.active + j))
        y.mem (oddStart + 2 * (sl.prev1 + j)) = x.mem (oddStart + 2 * (sl.diagB1 + idx)) ∧
        y.mem (oddStart + 2 * (sl.prev2 + j)) = x.mem (oddStart + 2 * (sl.diagB2 + idx)) ∧
        y.mem (oddStart + 2 * (sl.prev3 + j)) = x.mem (oddStart + 2 * (sl.diagB3 + idx))) ∧
      (∀ idx < D_cap, y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0) ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl 0 y.mem ∧
      (∀ a, (∀ s, sl.prev1 ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R N1 N2 N3 D_cap sl
  have hsl : QuadCommitSlots sl D_cap := by
    simp only [QuadCommitSlots, sl, D_cap, N1, N2, N3, mkQuadSlots_prev1, mkQuadSlots_prev2,
      mkQuadSlots_prev3, mkQuadSlots_diagSeen, mkQuadSlots_diagShift, mkQuadSlots_diagB1,
      mkQuadSlots_diagB2, mkQuadSlots_diagB3, mkQuadSlots_active, mkQuadSlots_sortScratch,
      mkQuadSlots_totalSlots]
    refine ⟨trivial, by ring, by ring, trivial, by ring, trivial, by ring, by ring, trivial,
      by omega⟩
  have hblk := quadCommit_block_le hsl
  let rActLen : Fin R := (qR 19); let r27 : Fin R := (qR 27)
  let rPB : Fin R := (qR 41); let rJ : Fin R := (qR 42)
  obtain ⟨u0, eu0, hu0_m, hu0_base, _, _, hu0_f⟩ :=
    exec_quadSetBaseScrCode (w := w) n m P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hfit.of_le (by omega))
  let u1 := u0.set rPB sl.prev1; let u2 := u1.set rJ 0
  have eu1 : ExecWithin (B := .standard) w (.op (.copy rPB r27)) u0 u1 1 := by
    rw [show u1 = u0.set rPB (u0.regs r27) by rw [hu0_base]]; exact ExecWithin.copy
  have eu2 : ExecWithin (B := .standard) w (.op (.const rJ 0)) u1 u2 1 :=
    ExecWithin.const (fits_zero w)
  let Inv (s : Data R) : Prop :=
    let j := s.regs rJ
    j ≤ actLen ∧
    s.regs rPB = sl.prev1 ∧
    (∀ reg : Fin R, reg.val < 26 → s.regs reg = x.regs reg) ∧
    (∀ i < j,
      let idx := x.mem (oddStart + 2 * (sl.active + i))
      s.mem (oddStart + 2 * (sl.prev1 + i)) = x.mem (oddStart + 2 * (sl.diagB1 + idx)) ∧
      s.mem (oddStart + 2 * (sl.prev2 + i)) = x.mem (oddStart + 2 * (sl.diagB2 + idx)) ∧
      s.mem (oddStart + 2 * (sl.prev3 + i)) = x.mem (oddStart + 2 * (sl.diagB3 + idx)) ∧
      s.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0) ∧
    (∀ idx < D_cap, (∀ i < j, x.mem (oddStart + 2 * (sl.active + i)) ≠ idx) →
      s.mem (oddStart + 2 * (sl.diagSeen + idx)) = x.mem (oddStart + 2 * (sl.diagSeen + idx))) ∧
    (∀ a, (∀ i < j, a ≠ oddStart + 2 * (sl.prev1 + i) ∧ a ≠ oddStart + 2 * (sl.prev2 + i) ∧
        a ≠ oddStart + 2 * (sl.prev3 + i)) →
      (∀ idx < D_cap, a ≠ oddStart + 2 * (sl.diagSeen + idx)) →
      s.mem a = x.mem a)
  have hInv0 : Inv u2 := by
    refine ⟨Nat.zero_le _, by simp [u2, u1, Function.update_of_ne (finR_ne : rPB ≠ rJ)],
      fun reg hlt ↦ by
        simp [u2, u1, Function.update_of_ne (finR_ne_w : reg ≠ rJ),
          Function.update_of_ne (finR_ne_w : reg ≠ rPB), hu0_f reg (Or.inl hlt)],
      fun i hi ↦ by simp [u2] at hi, fun idx _ _ ↦ by rw [show u2.mem = x.mem from hu0_m],
      fun a _ _ ↦ by rw [show u2.mem = x.mem from hu0_m]⟩
  have hStep : ∀ s, Inv s → s.regs rJ < s.regs rActLen →
      ∃ t : Data R,
        ExecWithin w (.seq (quadCommitClearCode F k) (quadCommitCopyCode F k)) s t 40 ∧
        Inv t ∧ t.regs rJ = s.regs rJ + 1 := by
    intro s hs hlt_j
    obtain ⟨hj_le, hs_pb, hs_lt26, hs_done, hs_rem, hs_out⟩ := hs
    let j := s.regs rJ
    have hj_lt : j < actLen := by rwa [hs_lt26 rActLen qd, hr_al] at hlt_j
    have hj_D : j < D_cap := lt_of_lt_of_le hj_lt hdiag.actLen_le
    let idx := x.mem (oddStart + 2 * (sl.active + j))
    have hidx_lt : idx < D_cap := hdiag.active_lt j hj_lt
    have hrng := quadCommit_range hsl
    have hs_hi : ∀ base k, sl.diagSeen + D_cap ≤ base →
        s.mem (oddStart + 2 * (base + k)) = x.mem (oddStart + 2 * (base + k)) := fun base k hb ↦
      hs_out _ (fun i hi ↦ have hiD := lt_trans hi hj_D
        ⟨(oddAddr_ne_lt (le_trans hblk.2.2.1 (by omega)) hiD).symm,
         (oddAddr_ne_lt (le_trans hblk.2.2.2.2.2.2.1 (by omega)) hiD).symm,
         (oddAddr_ne_lt (le_trans hblk.2.2.2.2.2.2.2.2.1 (by omega)) hiD).symm⟩)
        (fun i hi ↦ (oddAddr_ne_lt hb hi).symm)
    obtain ⟨b5, eb5, hb5_mem, hb5_32, hb5_k⟩ :=
      exec_quadCommitClearCode (w := w) sl s hsl hj_D hidx_lt hs_pb rfl
        ((hs_lt26 (qR 6) qd).trans hr_os) ((hs_lt26 (qR 23) qd).trans hr_dc)
        ((hs_lt26 (qR 25) qd).trans hr_0) (hs_hi _ _ hrng.2.2.2.2.2.2.2) hfit
    obtain ⟨t, et, ht_mem0, ht_j, ht_k⟩ :=
      exec_quadCommitCopyCode (w := w) sl b5 hsl hj_D hidx_lt
        ((hb5_k (qR 41) (Or.inr (Or.inl rfl))).trans hs_pb)
        (hb5_k (qR 42) (Or.inr (Or.inr rfl))) hb5_32
        ((hb5_k (qR 6) (Or.inl qd)).trans ((hs_lt26 (qR 6) qd).trans hr_os))
        ((hb5_k (qR 23) (Or.inl qd)).trans ((hs_lt26 (qR 23) qd).trans hr_dc))
        ((hb5_k (qR 24) (Or.inl qd)).trans ((hs_lt26 (qR 24) qd).trans hr_1))
        (by rw [hb5_mem,
          Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.2.1 hidx_lt).symm,
          hs_hi _ _ hblk.2.2.2.2.2.2.2.2.2.1])
        (by rw [hb5_mem, Function.update_of_ne
          (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.2.2.1 hidx_lt).symm,
          hs_hi _ _ hblk.2.2.2.2.2.2.2.2.2.2.1])
        (by rw [hb5_mem, Function.update_of_ne
          (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.2.2.2 hidx_lt).symm,
          hs_hi _ _ hblk.2.2.2.2.2.2.2.2.2.2.2]) hfit
    have ht_mem : t.mem = Function.update (Function.update (Function.update (Function.update s.mem
        (oddStart + 2 * (sl.diagSeen + idx)) 0)
        (oddStart + 2 * (sl.prev1 + j)) (x.mem (oddStart + 2 * (sl.diagB1 + idx))))
        (oddStart + 2 * (sl.prev2 + j)) (x.mem (oddStart + 2 * (sl.diagB2 + idx))))
        (oddStart + 2 * (sl.prev3 + j)) (x.mem (oddStart + 2 * (sl.diagB3 + idx))) := by
      rw [ht_mem0, hb5_mem]
    refine ⟨t, eb5.seq et, ⟨by change t.regs (qR 42) ≤ actLen; rw [ht_j]; omega,
      (ht_k (qR 41) (Or.inr rfl)).trans ((hb5_k (qR 41) (Or.inr (Or.inl rfl))).trans hs_pb),
      fun reg hlt ↦ (ht_k reg (Or.inl hlt)).trans
        ((hb5_k reg (Or.inl hlt)).trans (hs_lt26 reg hlt)),
      fun i hi ↦ ?_, fun idx' hlt' hne' ↦ ?_, fun a ha1 ha2 ↦ ?_⟩, ht_j⟩
    · change i < t.regs (qR 42) at hi; rw [ht_j] at hi
      by_cases hij : i < j
      · have hi_D : i < D_cap := lt_trans hij hj_D
        have hne_idx : x.mem (oddStart + 2 * (sl.active + i)) ≠ idx := fun heq ↦
          Nat.ne_of_lt hij (hdiag.active_inj i (lt_trans hij hj_lt) j hj_lt heq)
        have hd := hs_done i hij
        rw [ht_mem]
        refine ⟨by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.1 hi_D),
            Function.update_of_ne (oddAddr_ne_lt hblk.1 hi_D),
            Function.update_of_ne (oddAddr_ne_same hij.ne),
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.1 hi_D)]; exact hd.1,
          by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.1 hi_D),
            Function.update_of_ne (oddAddr_ne_same hij.ne),
            Function.update_of_ne (oddAddr_ne_lt hblk.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.1 hi_D)]; exact hd.2.1,
          by rw [Function.update_of_ne (oddAddr_ne_same hij.ne),
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.1 hi_D)]; exact hd.2.2.1,
          by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_same hne_idx)]; exact hd.2.2.2⟩
      · have hi_eq : i = j := by omega
        subst hi_eq; rw [ht_mem]
        refine ⟨by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.1 hj_D),
            Function.update_of_ne (oddAddr_ne_lt hblk.1 hj_D), Function.update_self],
          by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.1 hj_D), Function.update_self],
          by rw [Function.update_self],
          by rw [Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.1 hj_D).symm,
            Function.update_of_ne (oddAddr_ne_lt hblk.2.2.1 hj_D).symm, Function.update_self]⟩
    · change ∀ i < t.regs (qR 42), _ at hne'; rw [ht_j] at hne'
      have hne_j : idx' ≠ idx := (hne' j (Nat.lt_succ_self j)).symm
      rw [ht_mem, Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.2.2.1 hj_D).symm,
        Function.update_of_ne (oddAddr_ne_lt hblk.2.2.2.2.2.2.1 hj_D).symm,
        Function.update_of_ne (oddAddr_ne_lt hblk.2.2.1 hj_D).symm,
        Function.update_of_ne (oddAddr_ne_same hne_j)]
      exact hs_rem idx' hlt' fun i hi ↦ hne' i (Nat.lt_succ_of_lt hi)
    · change ∀ i < t.regs (qR 42), _ at ha1; rw [ht_j] at ha1
      have haj := ha1 j (Nat.lt_succ_self j)
      rw [ht_mem, Function.update_of_ne haj.2.2, Function.update_of_ne haj.2.1,
        Function.update_of_ne haj.1, Function.update_of_ne (ha2 idx hidx_lt)]
      exact hs_out a (fun i hi ↦ ha1 i (Nat.lt_succ_of_lt hi)) ha2
  obtain ⟨y, ey, hy_inv, hy_ge⟩ :=
    alg_loop_count1 Inv (fun s hs ↦ (hs.2.2.1 rActLen qd).trans hr_al) hStep
      (by simp [u2]) hInv0
  have hy_j : y.regs rJ = actLen :=
    le_antisymm hy_inv.1 (by rwa [(hy_inv.2.2.1 rActLen qd).trans hr_al] at hy_ge)
  obtain ⟨_, _, hy_lt26, hy_done, hy_rem, hy_out⟩ := hy_inv
  rw [hy_j] at hy_done hy_rem hy_out
  have hy_seen0 : ∀ idx < D_cap, y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := fun idx hlt ↦ by
    by_cases hex : ∃ i < actLen, x.mem (oddStart + 2 * (sl.active + i)) = idx
    · obtain ⟨i, hi, heq⟩ := hex
      simpa only [heq] using (hy_done i hi).2.2.2
    · push Not at hex
      rw [hy_rem idx hlt hex]
      have hle : x.mem (oddStart + 2 * (sl.diagSeen + idx)) ≤ 1 := (hdiag.seen_iff idx hlt).2
      have hne1 : x.mem (oddStart + 2 * (sl.diagSeen + idx)) ≠ 1 := fun h1 ↦ by
        obtain ⟨i, hi, heq⟩ := (hdiag.seen_iff idx hlt).1.mp h1
        exact hex i hi heq
      clear * - hle hne1; omega
  have hy_diag0 : QuadDiagTableInv N1 N2 N3 oddStart sl 0 y.mem :=
    ⟨Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
     fun _ h ↦ absurd h (Nat.not_lt_zero _),
     fun idx hlt ↦ ⟨⟨fun h1 ↦ absurd ((hy_seen0 idx hlt).symm.trans h1) (by decide),
       fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩,
         by rw [hy_seen0 idx hlt]; exact Nat.zero_le 1⟩,
     fun idx hlt h1 ↦ absurd ((hy_seen0 idx hlt).symm.trans h1) (by decide)⟩
  have hrng := quadCommit_range hsl
  have eAll := eu0.seq (eu1.seq (eu2.seq ey))
  refine ⟨y, eAll.mono (by simp [u2]; omega),
    fun j hj ↦ ⟨(hy_done j hj).1, (hy_done j hj).2.1, (hy_done j hj).2.2.1⟩,
    hy_seen0, hy_diag0,
    fun a ha ↦ hy_out a
      (fun i hi ↦ have hiD : i < D_cap := lt_of_lt_of_le hi hdiag.actLen_le
        ⟨ha (sl.prev1 + i) (by omega) (by clear * - hiD hrng; omega),
         ha (sl.prev2 + i) (by clear * - hrng; omega) (by clear * - hiD hrng; omega),
         ha (sl.prev3 + i) (by clear * - hrng; omega) (by clear * - hiD hrng; omega)⟩)
      (fun idx hlt ↦ ha (sl.diagSeen + idx) (by clear * - hrng; omega)
        (by clear * - hlt hrng; omega)),
    hy_lt26⟩

/-! ### 3. Control-State Advancement `quadAdvanceStateCode` -/

/-- Resets `prev[0] := (0, 0, 0)` and restores root-level control registers
`(curD := 0, sNext := P / 2, prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0)`. -/
def quadResetRootCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOddStart : Fin R := (qR 6); let rCurD : Fin R := (qR 10)
  let rP : Fin R := (qR 11); let rSNext : Fin R := (qR 12)
  let rPrevLen : Fin R := (qR 16); let rBIdx : Fin R := (qR 17)
  let rCIdx : Fin R := (qR 18); let rActLen : Fin R := (qR 19)
  let rDCap : Fin R := (qR 23); let rZero : Fin R := (qR 25)
  let r27 : Fin R := (qR 27); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34)
  .seq (quadSetBaseScrCode F k) <|
  .seq (oddWriteCode rOddStart r27 rZero rTmp) <|
  .seq (.op (.bin .add r27 r27 rDCap)) <|
  .seq (oddWriteCode rOddStart r27 rZero rTmp) <|
  .seq (.op (.bin .add r27 r27 rDCap)) <|
  .seq (oddWriteCode rOddStart r27 rZero rTmp) <|
  .seq (.op (.const rPrevLen 1)) <|
  .seq (.op (.const rActLen 0)) <|
  .seq (.op (.const rBIdx 0)) <|
  .seq (.op (.const rCIdx 0)) <|
  .seq (.op (.const rCurD 0)) <|
  .seq (.op (.const r33 2)) <|
  .op (.bin .div rSNext rP r33)

private lemma exec_quadResetRootCode {F : ConstraintFamily} {k w P oddStart : ℕ}
    (n m : ℕ) (x : Data (quadBankSize F k))
    (hDcap_pos : 0 < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k)
    (hr_n : x.regs (qR 4) = n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots n m P k).totalSlots + P + 40)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots n m P k
    ∃ y : Data R,
      ExecWithin w (quadResetRootCode F k) x y 30 ∧
      y.mem (oddStart + 2 * sl.prev1) = 0 ∧
      y.mem (oddStart + 2 * sl.prev2) = 0 ∧
      y.mem (oddStart + 2 * sl.prev3) = 0 ∧
      (∀ a, a ≠ oddStart + 2 * sl.prev1 → a ≠ oddStart + 2 * sl.prev2 →
        a ≠ oddStart + 2 * sl.prev3 → y.mem a = x.mem a) ∧
      y.regs (qR 10) = 0 ∧ y.regs (qR 12) = P / 2 ∧
      y.regs (qR 16) = 1 ∧ y.regs (qR 17) = 0 ∧
      y.regs (qR 18) = 0 ∧ y.regs (qR 19) = 0 ∧
      ∀ reg : Fin R, reg.val < 26 →
        reg.val ∉ ({10, 12, 16, 17, 18, 19} : Finset ℕ) → y.regs reg = x.regs reg := by
  intro R sl
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hsl : sl.prev2 = sl.prev1 + D_cap ∧ sl.prev3 = sl.prev2 + D_cap ∧
      sl.prev3 + D_cap ≤ sl.totalSlots := by
    simp only [sl, D_cap, N1, N2, N3, mkQuadSlots_prev1, mkQuadSlots_prev2, mkQuadSlots_prev3,
      mkQuadSlots_totalSlots]
    exact ⟨trivial, by ring, by omega⟩
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + P + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rOddStart : Fin R := (qR 6); let rCurD : Fin R := (qR 10)
  let rP : Fin R := (qR 11); let rSNext : Fin R := (qR 12)
  let rPrevLen : Fin R := (qR 16); let rBIdx : Fin R := (qR 17)
  let rCIdx : Fin R := (qR 18); let rActLen : Fin R := (qR 19)
  let rDCap : Fin R := (qR 23); let rZero : Fin R := (qR 25)
  let r27 : Fin R := (qR 27); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34)
  obtain ⟨u0, eu0, hu0_m, hu0_base, _, _, hu0_f⟩ :=
    exec_quadSetBaseScrCode (w := w) n m P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hb _ (by dsimp only [sl]; omega))
  obtain ⟨u1, eu1, hu1_m, hu1_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r27 rZero rTmp finR_ne finR_ne u0
      (hb _ (by rw [hu0_f rOddStart (Or.inl qd), hr_os, hu0_base]; dsimp only [sl] at hsl ⊢; omega))
  have hu1_mem : u1.mem = Function.update x.mem (oddStart + 2 * sl.prev1) 0 := by
    rw [hu1_m, hu0_m, hu0_f rOddStart (Or.inl qd), hr_os, hu0_base,
      hu0_f rZero (Or.inl qd), hr_0]
  have hu1_lt26 : ∀ reg : Fin R, reg.val < 26 → u1.regs reg = x.regs reg :=
    fun reg hlt ↦ (hu1_f reg (finR_ne_w)).trans (hu0_f reg (Or.inl hlt))
  let u2 := u1.set r27 sl.prev2
  have eu2 : ExecWithin w (.op (.bin .add r27 r27 rDCap)) u1 u2 1 :=
    exec_bin_pc .add r27 r27 rDCap u1 sl.prev2
      (by rw [BinOp.eval, hu1_f r27 finR_ne, hu0_base, hu1_lt26 rDCap qd, hr_dc, hsl.1])
      (hb _ (by omega))
  obtain ⟨u3, eu3, hu3_m, hu3_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r27 rZero rTmp finR_ne finR_ne u2 (hb _ (by
      simp [u2, Function.update_of_ne (finR_ne : rOddStart ≠ r27),
        hu1_lt26 rOddStart qd, rOddStart, hr_os]; omega))
  have hu3_mem : u3.mem = Function.update u1.mem (oddStart + 2 * sl.prev2) 0 := by
    rw [hu3_m]; simp [u2, Function.update_of_ne (finR_ne : rOddStart ≠ r27),
      Function.update_of_ne (finR_ne : rZero ≠ r27),
      hu1_lt26 rOddStart qd, rOddStart, hr_os, hu1_lt26 rZero qd, rZero, hr_0]
  have hu3_lt26 : ∀ reg : Fin R, reg.val < 26 → u3.regs reg = x.regs reg := fun reg hlt ↦ by
    rw [hu3_f reg (finR_ne_w)]
    simp [u2, Function.update_of_ne (finR_ne_w : reg ≠ r27), hu1_lt26 reg hlt]
  let u4 := u3.set r27 sl.prev3
  have eu4 : ExecWithin w (.op (.bin .add r27 r27 rDCap)) u3 u4 1 :=
    exec_bin_pc .add r27 r27 rDCap u3 sl.prev3
      (by rw [BinOp.eval, hu3_f r27 finR_ne, hu3_lt26 rDCap qd, hr_dc]
          simp [u2, hsl.2.1, D_cap, N1, N2, N3]) (hb _ (by omega))
  obtain ⟨u5, eu5, hu5_m, hu5_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r27 rZero rTmp finR_ne finR_ne u4 (hb _ (by
      simp [u4, Function.update_of_ne (finR_ne : rOddStart ≠ r27),
        hu3_lt26 rOddStart qd, rOddStart, hr_os]; omega))
  have hu5_mem : u5.mem = Function.update u3.mem (oddStart + 2 * sl.prev3) 0 := by
    rw [hu5_m]; simp [u4, Function.update_of_ne (finR_ne : rOddStart ≠ r27),
      Function.update_of_ne (finR_ne : rZero ≠ r27),
      hu3_lt26 rOddStart qd, rOddStart, hr_os, hu3_lt26 rZero qd, rZero, hr_0]
  have hu5_lt26 : ∀ reg : Fin R, reg.val < 26 → u5.regs reg = x.regs reg := fun reg hlt ↦ by
    rw [hu5_f reg (finR_ne_w)]
    simp [u4, Function.update_of_ne (finR_ne_w : reg ≠ r27), hu3_lt26 reg hlt]
  let u6 := u5.set rPrevLen 1; let u7 := u6.set rActLen 0; let u8 := u7.set rBIdx 0
  let u9 := u8.set rCIdx 0; let u10 := u9.set rCurD 0; let u11 := u10.set r33 2
  let y := u11.set rSNext (P / 2)
  have eu6 : ExecWithin (B := .standard) w (.op (.const rPrevLen 1)) u5 u6 1 :=
    ExecWithin.const (hb 1 (by omega))
  have eu7 : ExecWithin (B := .standard) w (.op (.const rActLen 0)) u6 u7 1 :=
    ExecWithin.const (fits_zero w)
  have eu8 : ExecWithin (B := .standard) w (.op (.const rBIdx 0)) u7 u8 1 :=
    ExecWithin.const (fits_zero w)
  have eu9 : ExecWithin (B := .standard) w (.op (.const rCIdx 0)) u8 u9 1 :=
    ExecWithin.const (fits_zero w)
  have eu10 : ExecWithin (B := .standard) w (.op (.const rCurD 0)) u9 u10 1 :=
    ExecWithin.const (fits_zero w)
  have eu11 : ExecWithin (B := .standard) w (.op (.const r33 2)) u10 u11 1 :=
    ExecWithin.const (hb 2 (by omega))
  have eu12 : ExecWithin w (.op (.bin .div rSNext rP r33)) u11 y 1 :=
    exec_bin_pc .div rSNext rP r33 u11 (P / 2)
      (by simp [u11, u10, u9, u8, u7, u6,
            Function.update_of_ne (finR_ne : rP ≠ r33),
            Function.update_of_ne (finR_ne : rP ≠ rCurD),
            Function.update_of_ne (finR_ne : rP ≠ rCIdx),
            Function.update_of_ne (finR_ne : rP ≠ rBIdx),
            Function.update_of_ne (finR_ne : rP ≠ rActLen),
            Function.update_of_ne (finR_ne : rP ≠ rPrevLen),
            hu5_lt26 rP qd, rP, hr_p, BinOp.eval])
      (hb _ (by have := Nat.div_le_self P 2; omega))
  have hy_mem : y.mem = Function.update (Function.update (Function.update x.mem
      (oddStart + 2 * sl.prev1) 0) (oddStart + 2 * sl.prev2) 0) (oddStart + 2 * sl.prev3) 0 := by
    change u5.mem = _; rw [hu5_mem, hu3_mem, hu1_mem]
  have eAll := eu0.seq (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq
    (eu9.seq (eu10.seq (eu11.seq eu12)))))))))))
  have hD0 : 0 < D_cap := hDcap_pos
  refine ⟨y, eAll.mono (by decide),
    by rw [hy_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_self],
    by rw [hy_mem, Function.update_of_ne (by omega), Function.update_self],
    by rw [hy_mem, Function.update_self],
    fun a h1 h2 h3 ↦ by rw [hy_mem, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1],
    by simp [y, u11, u10, rCurD, rSNext, r33, Fin.ext_iff], by simp [y, rSNext],
    by simp [y, u11, u10, u9, u8, u7, u6, rPrevLen, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
         Fin.ext_iff],
    by simp [y, u11, u10, u9, u8, rBIdx, rSNext, r33, rCurD, rCIdx, Fin.ext_iff],
    by simp [y, u11, u10, u9, rCIdx, rSNext, r33, rCurD, Fin.ext_iff],
    by simp [y, u11, u10, u9, u8, u7, rActLen, rSNext, r33, rCurD, rCIdx, rBIdx, Fin.ext_iff],
    fun reg hlt hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp only [y, u11, u10, u9, u8, u7, u6, Data.set_regs,
        Function.update_of_ne (finR_ne hnot.2.1 : reg ≠ rSNext),
        Function.update_of_ne (finR_ne_w : reg ≠ r33),
        Function.update_of_ne (finR_ne hnot.1 : reg ≠ rCurD),
        Function.update_of_ne (finR_ne hnot.2.2.2.2.1 : reg ≠ rCIdx),
        Function.update_of_ne (finR_ne hnot.2.2.2.1 : reg ≠ rBIdx),
        Function.update_of_ne (finR_ne hnot.2.2.2.2.2 : reg ≠ rActLen),
        Function.update_of_ne (finR_ne hnot.2.2.1 : reg ≠ rPrevLen)]
      exact hu5_lt26 reg hlt⟩

/-- Phase 3 of `postCall`: advances the control state `QuadCtrl` according to `quadNextCtrl`,
committing the diagonal table via `quadCommitLevelCode` when descending a dyadic level and resetting
`prev[0] := (0, 0, 0)` when advancing to a new cross-weight triple. -/
def quadAdvanceStateCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rCont : Fin R := (qR 2); let rD : Fin R := (qR 9)
  let rCurD : Fin R := (qR 10); let rSNext : Fin R := (qR 12)
  let rW12 : Fin R := (qR 13); let rW23 : Fin R := (qR 14)
  let rW13 : Fin R := (qR 15); let rPrevLen : Fin R := (qR 16)
  let rBIdx : Fin R := (qR 17); let rCIdx : Fin R := (qR 18)
  let rActLen : Fin R := (qR 19); let rOne : Fin R := (qR 24)
  let rZero : Fin R := (qR 25); let r26 : Fin R := (qR 26)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let advanceTripleCode : Code .standard R :=
    .seq (.op (.const r26 (quadW13Max F k))) <|
    .branch (.lt rW13 r26)
      (.seq (.op (.bin .add rW13 rW13 rOne)) (quadResetRootCode F k))
      (.seq (.op (.const r26 (quadW23Max F k))) <|
       .branch (.lt rW23 r26)
         (.seq (.op (.const rW13 0)) <|
          .seq (.op (.bin .add rW23 rW23 rOne)) <| quadResetRootCode F k)
         (.seq (.op (.const r26 (quadW12Max F k))) <|
          .branch (.lt rW12 r26)
            (.seq (.op (.const rW13 0)) <|
             .seq (.op (.const rW23 0)) <|
             .seq (.op (.bin .add rW12 rW12 rOne)) <| quadResetRootCode F k)
            (.op (.const rCont 0))))
  let endLevelCode : Code .standard R :=
    .seq (.op (.bin .add r26 rCurD rOne)) <|
    .branch (.lt r26 rD)
      (.branch (.lt rZero rActLen)
        (.seq (quadCommitLevelCode F k) <|
         .seq (.op (.copy rPrevLen rActLen)) <|
         .seq (.op (.const rActLen 0)) <|
         .seq (.op (.const rBIdx 0)) <|
         .seq (.op (.const rCIdx 0)) <|
         .seq (.op (.bin .add rCurD rCurD rOne)) <|
         .seq (.op (.const r33 2)) <|
         .op (.bin .div rSNext rSNext r33))
        advanceTripleCode)
      advanceTripleCode
  .seq (.op (.bin .add rCIdx rCIdx rOne)) <|
  .seq (.op (.const r26 (2 ^ k))) <|
  .branch (.lt rCIdx r26)
    (.op (.copy rTmp rTmp))
    (.seq (.op (.const rCIdx 0)) <|
     .seq (.op (.bin .add rBIdx rBIdx rOne)) <|
     .branch (.lt rBIdx rPrevLen)
       (.op (.copy rTmp rTmp))
       endLevelCode)

private lemma exec_advanceTripleCode {F : ConstraintFamily} {k w P oddStart : ℕ}
    (n m : ℕ) (c : QuadCtrl) (x : Data (quadBankSize F k))
    (hDcap_pos : 0 < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k)
    (hc_eq : QuadCtrlRegs { c with bIdx := c.bIdx + 1, cIdx := 0 } x)
    (hc_w : c.w12 ≤ quadW12Max F k ∧ c.w23 ≤ quadW23Max F k ∧ c.w13 ≤ quadW13Max F k)
    (hr_n : x.regs (qR 4) = n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots n m P k).totalSlots + P +
      quadW12Max F k + quadW23Max F k + quadW13Max F k + 40)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots n m P k
    let rCont : Fin R := (qR 2)
    let rW12 : Fin R := (qR 13); let rW23 : Fin R := (qR 14)
    let rW13 : Fin R := (qR 15); let rOne : Fin R := (qR 24)
    let r26 : Fin R := (qR 26)
    let cNext : QuadCtrl :=
      if c.w13 < quadW13Max F k then
        { c with
          curD := 0, sNext := P / 2, w13 := c.w13 + 1,
          prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
      else if c.w23 < quadW23Max F k then
        { c with
          curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0,
          prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
      else if c.w12 < quadW12Max F k then
        { c with
          curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0, w13 := 0,
          prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
      else { c with bIdx := c.bIdx + 1, cIdx := 0, cont := 0 }
    ∃ y : Data R,
      ExecWithin w
        (.seq (.op (.const r26 (quadW13Max F k))) <|
         .branch (.lt rW13 r26)
           (.seq (.op (.bin .add rW13 rW13 rOne)) (quadResetRootCode F k))
           (.seq (.op (.const r26 (quadW23Max F k))) <|
            .branch (.lt rW23 r26)
              (.seq (.op (.const rW13 0)) <|
               .seq (.op (.bin .add rW23 rW23 rOne)) <| quadResetRootCode F k)
              (.seq (.op (.const r26 (quadW12Max F k))) <|
               .branch (.lt rW12 r26)
                 (.seq (.op (.const rW13 0)) <|
                  .seq (.op (.const rW23 0)) <|
                  .seq (.op (.bin .add rW12 rW12 rOne)) <| quadResetRootCode F k)
                 (.op (.const rCont 0))))) x y 42 ∧
      QuadCtrlRegs cNext y ∧
      (cNext.cont = 1 →
        y.mem (oddStart + 2 * sl.prev1) = 0 ∧ y.mem (oddStart + 2 * sl.prev2) = 0 ∧
        y.mem (oddStart + 2 * sl.prev3) = 0) ∧
      (∀ a, a ≠ oddStart + 2 * sl.prev1 → a ≠ oddStart + 2 * sl.prev2 →
        a ≠ oddStart + 2 * sl.prev3 → y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 →
        reg.val ∉ ({2, 10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R sl rCont rW12 rW23 rW13 rOne r26 cNext
  obtain ⟨hc_ct, hc_cd, hc_sn, hc_12, hc_23, hc_13, hc_pl, hc_bi, hc_ci, hc_al⟩ := hc_eq
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + P + quadW12Max F k + quadW23Max F k +
      quadW13Max F k + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let a1 := x.set r26 (quadW13Max F k)
  have ea1 : ExecWithin (B := .standard) w (.op (.const r26 (quadW13Max F k))) x a1 1 :=
    ExecWithin.const (hb _ (by omega))
  by_cases h13 : c.w13 < quadW13Max F k
  · have hc1 : Cond.Holds (.lt rW13 r26) a1 := by
      rw [Cond.holds_lt]; simp [a1, Function.update_of_ne (finR_ne : rW13 ≠ r26), rW13, hc_13, h13]
    let a2 := a1.set rW13 (c.w13 + 1)
    have ha2_ne : ∀ reg : Fin R, reg ≠ rW13 → reg ≠ r26 → a2.regs reg = x.regs reg :=
      fun _ h1 h2 ↦ by simp [a2, a1, Function.update_of_ne h1, Function.update_of_ne h2]
    have ea2 : ExecWithin w (.op (.bin .add rW13 rW13 rOne)) a1 a2 1 :=
      exec_bin_pc .add rW13 rW13 rOne a1 (c.w13 + 1)
        (by simp [a1, Function.update_of_ne (finR_ne : rW13 ≠ r26),
              Function.update_of_ne (finR_ne : rOne ≠ r26), rW13, hc_13, rOne, hr_1, BinOp.eval])
        (hb _ (by omega))
    obtain ⟨y, ey, hp1, hp2, hp3, hmf, hy10, hy12, hy16, hy17, hy18, hy19, hyf⟩ :=
      exec_quadResetRootCode (w := w) n m a2 hDcap_pos
        ((ha2_ne _ finR_ne finR_ne).trans hr_n) ((ha2_ne _ finR_ne finR_ne).trans hr_os)
        ((ha2_ne _ finR_ne finR_ne).trans hr_p) ((ha2_ne _ finR_ne finR_ne).trans hr_n1)
        ((ha2_ne _ finR_ne finR_ne).trans hr_n2) ((ha2_ne _ finR_ne finR_ne).trans hr_n3)
        ((ha2_ne _ finR_ne finR_ne).trans hr_dc) ((ha2_ne _ finR_ne finR_ne).trans hr_1)
        ((ha2_ne _ finR_ne finR_ne).trans hr_0) (hb _ (by dsimp only [sl]; omega))
    have hcNext : cNext = { c with
        curD := 0, sNext := P / 2, w13 := c.w13 + 1,
        prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 } := ite_eq_left h13
    refine ⟨y, (ea1.seq (alg_branch_pos hc1 (ea2.seq ey))).mono (by decide), ?_,
      fun _ ↦ ⟨hp1, hp2, hp3⟩, hmf, fun reg hlt hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact (hyf reg hlt (by simp; omega)).trans
          (ha2_ne reg (finR_ne hnot.2.2.2.2.2.1) finR_ne_w)⟩
    rw [hcNext]
    refine ⟨(hyf rCont qd qd).trans ((ha2_ne _ finR_ne finR_ne).trans hc_ct), hy10, hy12,
      (hyf rW12 qd qd).trans ((ha2_ne _ finR_ne finR_ne).trans hc_12),
      (hyf rW23 qd qd).trans ((ha2_ne _ finR_ne finR_ne).trans hc_23),
      (hyf rW13 qd qd).trans (by simp [a2]), hy16, hy17, hy18, hy19⟩
  · have hc1 : ¬Cond.Holds (.lt rW13 r26) a1 := by
      rw [Cond.holds_lt]; simp [a1, Function.update_of_ne (finR_ne : rW13 ≠ r26), rW13, hc_13, h13]
    let b1 := a1.set r26 (quadW23Max F k)
    have eb1 : ExecWithin (B := .standard) w (.op (.const r26 (quadW23Max F k))) a1 b1 1 :=
      ExecWithin.const (hb _ (by omega))
    by_cases h23 : c.w23 < quadW23Max F k
    · have hc2 : Cond.Holds (.lt rW23 r26) b1 := by
        rw [Cond.holds_lt]; simp [b1, a1, Function.update_of_ne (finR_ne : rW23 ≠ r26),
          rW23, hc_23, h23]
      let b2 := b1.set rW13 0; let b3 := b2.set rW23 (c.w23 + 1)
      have hb3_ne : ∀ reg : Fin R, reg ≠ rW23 → reg ≠ rW13 → reg ≠ r26 →
          b3.regs reg = x.regs reg := fun _ h1 h2 h3 ↦ by
        simp [b3, b2, b1, a1, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      have eb2 : ExecWithin (B := .standard) w (.op (.const rW13 0)) b1 b2 1 :=
        ExecWithin.const (fits_zero w)
      have eb3 : ExecWithin w (.op (.bin .add rW23 rW23 rOne)) b2 b3 1 :=
        exec_bin_pc .add rW23 rW23 rOne b2 (c.w23 + 1)
          (by simp [b2, b1, a1, Function.update_of_ne (finR_ne : rW23 ≠ rW13),
                Function.update_of_ne (finR_ne : rW23 ≠ r26),
                Function.update_of_ne (finR_ne : rOne ≠ rW13),
                Function.update_of_ne (finR_ne : rOne ≠ r26), rW23, hc_23, rOne, hr_1, BinOp.eval])
          (hb _ (by omega))
      have b3r : ∀ r : Fin R, r.val ≠ 14 ∧ r.val ≠ 15 ∧ r.val ≠ 26 → b3.regs r = x.regs r :=
        fun _ h ↦ hb3_ne _ (finR_ne h.1) (finR_ne h.2.1) (finR_ne h.2.2)
      obtain ⟨y, ey, hp1, hp2, hp3, hmf, hy10, hy12, hy16, hy17, hy18, hy19, hyf⟩ :=
        exec_quadResetRootCode (w := w) n m b3 hDcap_pos
          ((b3r _ qd).trans hr_n) ((b3r _ qd).trans hr_os) ((b3r _ qd).trans hr_p)
          ((b3r _ qd).trans hr_n1) ((b3r _ qd).trans hr_n2) ((b3r _ qd).trans hr_n3)
          ((b3r _ qd).trans hr_dc) ((b3r _ qd).trans hr_1) ((b3r _ qd).trans hr_0)
          (hb _ (by dsimp only [sl]; omega))
      have hcNext : cNext = { c with
          curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0,
          prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 } := by
        dsimp only [cNext]; rw [ite_eq_right h13, ite_eq_left h23]
      refine ⟨y, (ea1.seq (alg_branch_neg hc1 (eb1.seq (alg_branch_pos hc2
          (eb2.seq (eb3.seq ey)))))).mono (by decide), ?_, fun _ ↦ ⟨hp1, hp2, hp3⟩, hmf,
        fun reg hlt hnot ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact (hyf reg hlt (by simp; omega)).trans
            (hb3_ne reg (finR_ne hnot.2.2.2.2.1) (finR_ne hnot.2.2.2.2.2.1) finR_ne_w)⟩
      rw [hcNext]
      refine ⟨(hyf rCont qd qd).trans ((hb3_ne _ finR_ne finR_ne finR_ne).trans hc_ct),
        hy10, hy12, (hyf rW12 qd qd).trans ((hb3_ne _ finR_ne finR_ne finR_ne).trans hc_12),
        (hyf rW23 qd qd).trans (by simp [b3]),
        (hyf rW13 qd qd).trans (by simp [b3, b2, Function.update_of_ne (finR_ne : rW13 ≠ rW23)]),
        hy16, hy17, hy18, hy19⟩
    · have hc2 : ¬Cond.Holds (.lt rW23 r26) b1 := by
        rw [Cond.holds_lt]; simp [b1, a1, Function.update_of_ne (finR_ne : rW23 ≠ r26),
          rW23, hc_23, h23]
      let c1 := b1.set r26 (quadW12Max F k)
      have ec1 : ExecWithin (B := .standard) w (.op (.const r26 (quadW12Max F k))) b1 c1 1 :=
        ExecWithin.const (hb _ (by omega))
      by_cases h12 : c.w12 < quadW12Max F k
      · have hc3 : Cond.Holds (.lt rW12 r26) c1 := by
          rw [Cond.holds_lt]; simp [c1, b1, a1,
            Function.update_of_ne (finR_ne : rW12 ≠ r26), rW12, hc_12, h12]
        let c2 := c1.set rW13 0; let c3 := c2.set rW23 0; let c4 := c3.set rW12 (c.w12 + 1)
        have hc4_ne : ∀ reg : Fin R, reg ≠ rW12 → reg ≠ rW23 → reg ≠ rW13 → reg ≠ r26 →
            c4.regs reg = x.regs reg := fun _ h1 h2 h3 h4 ↦ by
          simp [c4, c3, c2, c1, b1, a1, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4]
        have ec2 : ExecWithin (B := .standard) w (.op (.const rW13 0)) c1 c2 1 :=
          ExecWithin.const (fits_zero w)
        have ec3 : ExecWithin (B := .standard) w (.op (.const rW23 0)) c2 c3 1 :=
          ExecWithin.const (fits_zero w)
        have ec4 : ExecWithin w (.op (.bin .add rW12 rW12 rOne)) c3 c4 1 :=
          exec_bin_pc .add rW12 rW12 rOne c3 (c.w12 + 1)
            (by simp [c3, c2, c1, b1, a1, Function.update_of_ne (finR_ne : rW12 ≠ rW23),
                  Function.update_of_ne (finR_ne : rW12 ≠ rW13),
                  Function.update_of_ne (finR_ne : rW12 ≠ r26),
                  Function.update_of_ne (finR_ne : rOne ≠ rW23),
                  Function.update_of_ne (finR_ne : rOne ≠ rW13),
                  Function.update_of_ne (finR_ne : rOne ≠ r26),
                  rW12, hc_12, rOne, hr_1, BinOp.eval]) (hb _ (by omega))
        have c4r : ∀ r : Fin R, r.val ≠ 13 ∧ r.val ≠ 14 ∧ r.val ≠ 15 ∧ r.val ≠ 26 →
            c4.regs r = x.regs r :=
          fun _ h ↦ hc4_ne _ (finR_ne h.1) (finR_ne h.2.1) (finR_ne h.2.2.1) (finR_ne h.2.2.2)
        obtain ⟨y, ey, hp1, hp2, hp3, hmf, hy10, hy12, hy16, hy17, hy18, hy19, hyf⟩ :=
          exec_quadResetRootCode (w := w) n m c4 hDcap_pos
            ((c4r _ qd).trans hr_n) ((c4r _ qd).trans hr_os) ((c4r _ qd).trans hr_p)
            ((c4r _ qd).trans hr_n1) ((c4r _ qd).trans hr_n2) ((c4r _ qd).trans hr_n3)
            ((c4r _ qd).trans hr_dc) ((c4r _ qd).trans hr_1) ((c4r _ qd).trans hr_0)
            (hb _ (by dsimp only [sl]; omega))
        have hcNext : cNext = { c with
            curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0,
            w13 := 0, prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 } := by
          dsimp only [cNext]; rw [ite_eq_right h13, ite_eq_right h23, ite_eq_left h12]
        refine ⟨y, (ea1.seq (alg_branch_neg hc1 (eb1.seq (alg_branch_neg hc2 (ec1.seq
            (alg_branch_pos hc3 (ec2.seq (ec3.seq (ec4.seq ey))))))))).mono (by decide), ?_,
          fun _ ↦ ⟨hp1, hp2, hp3⟩, hmf, fun reg hlt hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact (hyf reg hlt (by simp; omega)).trans
              (hc4_ne reg (finR_ne hnot.2.2.2.1) (finR_ne hnot.2.2.2.2.1)
                (finR_ne hnot.2.2.2.2.2.1) finR_ne_w)⟩
        rw [hcNext]
        refine ⟨(hyf rCont qd qd).trans ((hc4_ne _ finR_ne finR_ne finR_ne finR_ne).trans hc_ct),
          hy10, hy12, (hyf rW12 qd qd).trans (by simp [c4]),
          (hyf rW23 qd qd).trans (by simp [c4, c3, Function.update_of_ne (finR_ne : rW23 ≠ rW12)]),
          (hyf rW13 qd qd).trans (by simp [c4, c3, c2,
            Function.update_of_ne (finR_ne : rW13 ≠ rW12),
            Function.update_of_ne (finR_ne : rW13 ≠ rW23)]), hy16, hy17, hy18, hy19⟩
      · have hc3 : ¬Cond.Holds (.lt rW12 r26) c1 := by
          rw [Cond.holds_lt]; simp [c1, b1, a1,
            Function.update_of_ne (finR_ne : rW12 ≠ r26), rW12, hc_12, h12]
        let y := c1.set rCont 0
        have hy_ne : ∀ reg : Fin R, reg ≠ rCont → reg ≠ r26 → y.regs reg = x.regs reg :=
          fun _ h1 h2 ↦ by simp [y, c1, b1, a1, Function.update_of_ne h1, Function.update_of_ne h2]
        have ec2 : ExecWithin (B := .standard) w (.op (.const rCont 0)) c1 y 1 :=
          ExecWithin.const (fits_zero w)
        have hcNext : cNext = { c with bIdx := c.bIdx + 1, cIdx := 0, cont := 0 } := by
          dsimp only [cNext]; rw [ite_eq_right h13, ite_eq_right h23, ite_eq_right h12]
        refine ⟨y, (ea1.seq (alg_branch_neg hc1 (eb1.seq (alg_branch_neg hc2 (ec1.seq
            (alg_branch_neg hc3 ec2)))))).mono (by decide), ?_,
          fun h1 ↦ by simp [hcNext] at h1, fun _ _ _ _ ↦ rfl,
          fun reg hlt hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hy_ne reg (finR_ne hnot.1) finR_ne_w⟩
        rw [hcNext]
        exact ⟨by simp [y, rCont],
          (hy_ne _ finR_ne finR_ne).trans hc_cd,
          (hy_ne _ finR_ne finR_ne).trans hc_sn,
          (hy_ne _ finR_ne finR_ne).trans hc_12,
          (hy_ne _ finR_ne finR_ne).trans hc_23,
          (hy_ne _ finR_ne finR_ne).trans hc_13,
          (hy_ne _ finR_ne finR_ne).trans hc_pl,
          (hy_ne _ finR_ne finR_ne).trans hc_bi,
          (hy_ne _ finR_ne finR_ne).trans hc_ci,
          (hy_ne _ finR_ne finR_ne).trans hc_al⟩

/-- Execution certificate for `quadAdvanceStateCode`: updates registers `2, 10, 12..19` to
`quadNextCtrl F k D P c`, preserves `QuadDiagTableInv`, preserves all memory outside
`[sl.prev1, sl.sortScratch)`, and runs in `42 * commitCost + 55` steps (`commitCost = c.actLen`
only at the end of a non-leaf dyadic level, `0` otherwise). -/
theorem exec_quadAdvanceStateCode {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (n m : ℕ) (c : QuadCtrl) (x : Data (quadBankSize F k))
    (hDcap_pos : 0 < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k)
    (hc_eq : QuadCtrlRegs c x)
    (hc_bd : c.curD < D ∧ c.cIdx < 2 ^ k ∧ c.bIdx < c.prevLen ∧
      c.w12 ≤ quadW12Max F k ∧ c.w23 ≤ quadW23Max F k ∧ c.w13 ≤ quadW13Max F k)
    (hdiag : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
      (mkQuadSlots n m P k) c.actLen x.mem)
    (hleaf_zero : c.curD + 1 = D → c.actLen = 0)
    (hr_n : x.regs (qR 4) = n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_d : x.regs (qR 9) = D) (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots n m P k).totalSlots + P + D + 2 ^ k +
      c.prevLen + c.sNext + quadW12Max F k + quadW23Max F k + quadW13Max F k + 40)) :
    let R := quadBankSize F k
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let sl := mkQuadSlots n m P k
    let cNext := quadNextCtrl F k D P c
    let isCommit := c.cIdx + 1 = 2 ^ k ∧ c.bIdx + 1 = c.prevLen ∧ c.curD + 1 < D ∧ 0 < c.actLen
    let isReset := c.cIdx + 1 = 2 ^ k ∧ c.bIdx + 1 = c.prevLen ∧ ¬(c.curD + 1 < D ∧ 0 < c.actLen)
    let commitCost := if isCommit then c.actLen else 0
    ∃ y : Data R,
      ExecWithin w (quadAdvanceStateCode F k) x y (42 * commitCost + 55) ∧
      QuadCtrlRegs cNext y ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl cNext.actLen y.mem ∧
      (¬isCommit → ¬isReset → y.mem = x.mem) ∧
      (isCommit → ∀ j < c.actLen,
        let idx := x.mem (oddStart + 2 * (sl.active + j))
        y.mem (oddStart + 2 * (sl.prev1 + j)) = x.mem (oddStart + 2 * (sl.diagB1 + idx)) ∧
        y.mem (oddStart + 2 * (sl.prev2 + j)) = x.mem (oddStart + 2 * (sl.diagB2 + idx)) ∧
        y.mem (oddStart + 2 * (sl.prev3 + j)) = x.mem (oddStart + 2 * (sl.diagB3 + idx))) ∧
      (isReset → cNext.cont = 1 →
        y.mem (oddStart + 2 * sl.prev1) = 0 ∧ y.mem (oddStart + 2 * sl.prev2) = 0 ∧
        y.mem (oddStart + 2 * sl.prev3) = 0) ∧
      (∀ a, (∀ s, sl.prev1 ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 →
        reg.val ∉ ({2, 10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R N1 N2 N3 sl cNext isCommit isReset commitCost
  obtain ⟨hc_ct, hc_cd, hc_sn, hc_12, hc_23, hc_13, hc_pl, hc_bi, hc_ci, hc_al⟩ := hc_eq
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + P + D + 2 ^ k + c.prevLen + c.sNext +
      quadW12Max F k + quadW23Max F k + quadW13Max F k + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rD : Fin R := (qR 9); let rCurD : Fin R := (qR 10)
  let rSNext : Fin R := (qR 12); let rPrevLen : Fin R := (qR 16)
  let rBIdx : Fin R := (qR 17); let rCIdx : Fin R := (qR 18)
  let rActLen : Fin R := (qR 19); let rOne : Fin R := (qR 24)
  let rZero : Fin R := (qR 25); let r26 : Fin R := (qR 26)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let s1 := x.set rCIdx (c.cIdx + 1); let s2 := s1.set r26 (2 ^ k)
  have hs2_ne : ∀ reg : Fin R, reg ≠ r26 → reg ≠ rCIdx → s2.regs reg = x.regs reg :=
    fun _ h1 h2 ↦ by simp [s2, s1, Function.update_of_ne h1, Function.update_of_ne h2]
  have es1 : ExecWithin w (.op (.bin .add rCIdx rCIdx rOne)) x s1 1 :=
    exec_bin_pc .add rCIdx rCIdx rOne x (c.cIdx + 1)
      (by rw [BinOp.eval, hc_ci, hr_1]) (hb _ (by omega))
  have es2 : ExecWithin (B := .standard) w (.op (.const r26 (2 ^ k))) s1 s2 1 :=
    ExecWithin.const (hb _ (by omega))
  by_cases hci : c.cIdx + 1 < 2 ^ k
  · have hc1 : Cond.Holds (.lt rCIdx r26) s2 := by
      rw [Cond.holds_lt]; simp [s2, s1, Function.update_of_ne (finR_ne : rCIdx ≠ r26), hci]
    let y := s2.set rTmp (s2.regs rTmp)
    have hy_ne : ∀ reg : Fin R, reg ≠ rTmp → reg ≠ r26 → reg ≠ rCIdx → y.regs reg = x.regs reg :=
      fun reg h1 h2 h3 ↦ by simp [y, Function.update_of_ne h1, hs2_ne reg h2 h3]
    have hcNext : cNext = { c with cIdx := c.cIdx + 1 } := by
      dsimp only [cNext, quadNextCtrl]; exact ite_eq_left hci
    have hnotC : ¬isCommit := fun h ↦ by omega
    have hnotR : ¬isReset := fun h ↦ by omega
    refine ⟨y, (es1.seq (es2.seq (alg_branch_pos hc1 ExecWithin.copy))).mono (by omega), ?_,
      by rw [hcNext]; exact hdiag, fun _ _ ↦ rfl, fun h ↦ absurd h hnotC,
      fun h ↦ absurd h hnotR, fun _ _ ↦ rfl, fun reg hlt hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hy_ne reg finR_ne_w finR_ne_w (finR_ne hnot.2.2.2.2.2.2.2.2.1)⟩
    rw [hcNext]
    have yr : ∀ r : Fin R, r.val ≠ 34 ∧ r.val ≠ 26 ∧ r.val ≠ 18 → y.regs r = x.regs r :=
      fun _ h ↦ hy_ne _ (finR_ne h.1) (finR_ne h.2.1) (finR_ne h.2.2)
    exact ⟨(yr _ qd).trans hc_ct, (yr _ qd).trans hc_cd, (yr _ qd).trans hc_sn,
      (yr _ qd).trans hc_12, (yr _ qd).trans hc_23, (yr _ qd).trans hc_13, (yr _ qd).trans hc_pl,
      (yr _ qd).trans hc_bi, by simp [y, s2, s1, Function.update_of_ne (finR_ne : rCIdx ≠ rTmp),
        Function.update_of_ne (finR_ne : rCIdx ≠ r26), rCIdx], (yr _ qd).trans hc_al⟩
  · have hci_eq : c.cIdx + 1 = 2 ^ k := by omega
    have hc1 : ¬Cond.Holds (.lt rCIdx r26) s2 := by
      rw [Cond.holds_lt]; simp [s2, s1, Function.update_of_ne (finR_ne : rCIdx ≠ r26), hci]
    let s3 := s2.set rCIdx 0; let s4 := s3.set rBIdx (c.bIdx + 1)
    have hs4_ne : ∀ reg : Fin R, reg ≠ rBIdx → reg ≠ rCIdx → reg ≠ r26 →
        s4.regs reg = x.regs reg := fun reg h1 h2 h3 ↦ by
      simp [s4, s3, Function.update_of_ne h1, Function.update_of_ne h2, hs2_ne reg h3 h2]
    have es3 : ExecWithin (B := .standard) w (.op (.const rCIdx 0)) s2 s3 1 :=
      ExecWithin.const (fits_zero w)
    have es4 : ExecWithin w (.op (.bin .add rBIdx rBIdx rOne)) s3 s4 1 :=
      exec_bin_pc .add rBIdx rBIdx rOne s3 (c.bIdx + 1)
        (by rw [BinOp.eval]; simp [s3, Function.update_of_ne (finR_ne : rBIdx ≠ rCIdx),
              Function.update_of_ne (finR_ne : rOne ≠ rCIdx),
              hs2_ne rBIdx finR_ne finR_ne, hs2_ne rOne finR_ne finR_ne, rBIdx, hc_bi, rOne, hr_1])
        (hb _ (by omega))
    by_cases hbi : c.bIdx + 1 < c.prevLen
    · have hc2 : Cond.Holds (.lt rBIdx rPrevLen) s4 := by
        rw [Cond.holds_lt, hs4_ne rPrevLen finR_ne finR_ne finR_ne, hc_pl]; simp [s4, hbi]
      let y := s4.set rTmp (s4.regs rTmp)
      have hy_ne : ∀ reg : Fin R, reg ≠ rTmp → reg ≠ rBIdx → reg ≠ rCIdx → reg ≠ r26 →
          y.regs reg = x.regs reg := fun reg h1 h2 h3 h4 ↦ by
        simp [y, Function.update_of_ne h1, hs4_ne reg h2 h3 h4]
      have hcNext : cNext = { c with bIdx := c.bIdx + 1, cIdx := 0 } := by
        dsimp only [cNext, quadNextCtrl]; rw [ite_eq_right hci, ite_eq_left hbi]
      have hnotC : ¬isCommit := fun h ↦ by omega
      have hnotR : ¬isReset := fun h ↦ by omega
      refine ⟨y, (es1.seq (es2.seq (alg_branch_neg hc1 (es3.seq (es4.seq
          (alg_branch_pos hc2 ExecWithin.copy)))))).mono (by omega), ?_,
        by rw [hcNext]; exact hdiag, fun _ _ ↦ rfl, fun h ↦ absurd h hnotC,
        fun h ↦ absurd h hnotR, fun _ _ ↦ rfl, fun reg hlt hnot ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hy_ne reg finR_ne_w (finR_ne hnot.2.2.2.2.2.2.2.1)
            (finR_ne hnot.2.2.2.2.2.2.2.2.1) finR_ne_w⟩
      rw [hcNext]
      have yr : ∀ r : Fin R, r.val ≠ 34 ∧ r.val ≠ 17 ∧ r.val ≠ 18 ∧ r.val ≠ 26 →
          y.regs r = x.regs r :=
        fun _ h ↦ hy_ne _ (finR_ne h.1) (finR_ne h.2.1) (finR_ne h.2.2.1) (finR_ne h.2.2.2)
      exact ⟨(yr _ qd).trans hc_ct, (yr _ qd).trans hc_cd, (yr _ qd).trans hc_sn,
        (yr _ qd).trans hc_12, (yr _ qd).trans hc_23, (yr _ qd).trans hc_13, (yr _ qd).trans hc_pl,
        by simp [y, s4, Function.update_of_ne (finR_ne : rBIdx ≠ rTmp), rBIdx],
        by simp [y, s4, s3, Function.update_of_ne (finR_ne : rCIdx ≠ rTmp),
             Function.update_of_ne (finR_ne : rCIdx ≠ rBIdx), rCIdx], (yr _ qd).trans hc_al⟩
    · have hbi_eq : c.bIdx + 1 = c.prevLen := by omega
      have hc2 : ¬Cond.Holds (.lt rBIdx rPrevLen) s4 := by
        rw [Cond.holds_lt, hs4_ne rPrevLen finR_ne finR_ne finR_ne, hc_pl]; simp [s4, hbi]
      let s5 := s4.set r26 (c.curD + 1)
      have hs5_ne : ∀ reg : Fin R, reg ≠ r26 → reg ≠ rBIdx → reg ≠ rCIdx →
          s5.regs reg = x.regs reg := fun reg h1 h2 h3 ↦ by
        simp [s5, Function.update_of_ne h1, hs4_ne reg h2 h3 h1]
      have es5 : ExecWithin w (.op (.bin .add r26 rCurD rOne)) s4 s5 1 :=
        exec_bin_pc .add r26 rCurD rOne s4 (c.curD + 1)
          (by rw [BinOp.eval, hs4_ne rCurD finR_ne finR_ne finR_ne,
                hs4_ne rOne finR_ne finR_ne finR_ne, hc_cd, hr_1]) (hb _ (by omega))
      have s5r : ∀ r : Fin R, r.val ≠ 26 ∧ r.val ≠ 17 ∧ r.val ≠ 18 → s5.regs r = x.regs r :=
        fun _ h ↦ hs5_ne _ (finR_ne h.1) (finR_ne h.2.1) (finR_ne h.2.2)
      have hs5_ctrl : QuadCtrlRegs { c with bIdx := c.bIdx + 1, cIdx := 0 } s5 :=
        ⟨(s5r _ qd).trans hc_ct, (s5r _ qd).trans hc_cd, (s5r _ qd).trans hc_sn,
         (s5r _ qd).trans hc_12, (s5r _ qd).trans hc_23, (s5r _ qd).trans hc_13,
         (s5r _ qd).trans hc_pl,
         by simp [s5, s4, Function.update_of_ne (finR_ne : rBIdx ≠ r26), rBIdx],
         by simp [s5, s4, s3, Function.update_of_ne (finR_ne : rCIdx ≠ r26),
              Function.update_of_ne (finR_ne : rCIdx ≠ rBIdx), rCIdx], (s5r _ qd).trans hc_al⟩
      have hs5_f : ∀ reg : Fin R, reg.val < 26 →
          reg.val ∉ ({2, 10, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) →
          s5.regs reg = x.regs reg := fun reg hlt hnot ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hs5_ne reg finR_ne_w (finR_ne hnot.2.2.2.2.2.2.2.1) (finR_ne hnot.2.2.2.2.2.2.2.2.1)
      by_cases hcomm : c.curD + 1 < D ∧ 0 < c.actLen
      · obtain ⟨hcd, hal⟩ := hcomm
        have hc3 : Cond.Holds (.lt r26 rD) s5 := by
          rw [Cond.holds_lt, hs5_ne rD finR_ne finR_ne finR_ne, hr_d]; simp [s5, hcd]
        have hc4 : Cond.Holds (.lt rZero rActLen) s5 := by
          rw [Cond.holds_lt, hs5_ne rZero finR_ne finR_ne finR_ne,
            hs5_ne rActLen finR_ne finR_ne finR_ne, hr_0, hc_al]; exact hal
        have hIsC : isCommit := ⟨hci_eq, hbi_eq, hcd, hal⟩
        have hnotR : ¬isReset := fun h ↦ h.2.2 ⟨hcd, hal⟩
        obtain ⟨u, eu, hu_cp, _, hu_diag0, hu_out, hu_lt26⟩ :=
          exec_quadCommitLevelCode (w := w) n m c.actLen s5 hdiag
            ((hs5_f _ qd qd).trans hr_n) ((hs5_f _ qd qd).trans hr_os)
            ((hs5_ne _ finR_ne finR_ne finR_ne).trans hc_al)
            ((hs5_f _ qd qd).trans hr_n1) ((hs5_f _ qd qd).trans hr_n2)
            ((hs5_f _ qd qd).trans hr_n3) ((hs5_f _ qd qd).trans hr_dc)
            ((hs5_f _ qd qd).trans hr_1) ((hs5_f _ qd qd).trans hr_0)
            (hb _ (by dsimp only [sl]; omega))
        let v1 := u.set rPrevLen c.actLen; let v2 := v1.set rActLen 0
        let v3 := v2.set rBIdx 0; let v4 := v3.set rCIdx 0
        let v5 := v4.set rCurD (c.curD + 1); let v6 := v5.set r33 2
        let y := v6.set rSNext (c.sNext / 2)
        have ev1 : ExecWithin (B := .standard) w (.op (.copy rPrevLen rActLen)) u v1 1 := by
          rw [show v1 = u.set rPrevLen (u.regs rActLen) by
            rw [hu_lt26 rActLen qd, hs5_ctrl.2.2.2.2.2.2.2.2.2]]
          exact ExecWithin.copy
        have ev2 : ExecWithin (B := .standard) w (.op (.const rActLen 0)) v1 v2 1 :=
          ExecWithin.const (fits_zero w)
        have ev3 : ExecWithin (B := .standard) w (.op (.const rBIdx 0)) v2 v3 1 :=
          ExecWithin.const (fits_zero w)
        have ev4 : ExecWithin (B := .standard) w (.op (.const rCIdx 0)) v3 v4 1 :=
          ExecWithin.const (fits_zero w)
        have ev5 : ExecWithin w (.op (.bin .add rCurD rCurD rOne)) v4 v5 1 :=
          exec_bin_pc .add rCurD rCurD rOne v4 (c.curD + 1)
            (by simp [v4, v3, v2, v1,
                  Function.update_of_ne (finR_ne : rCurD ≠ rCIdx),
                  Function.update_of_ne (finR_ne : rCurD ≠ rBIdx),
                  Function.update_of_ne (finR_ne : rCurD ≠ rActLen),
                  Function.update_of_ne (finR_ne : rCurD ≠ rPrevLen),
                  Function.update_of_ne (finR_ne : rOne ≠ rCIdx),
                  Function.update_of_ne (finR_ne : rOne ≠ rBIdx),
                  Function.update_of_ne (finR_ne : rOne ≠ rActLen),
                  Function.update_of_ne (finR_ne : rOne ≠ rPrevLen),
                  hu_lt26 rCurD qd, hu_lt26 rOne qd, rCurD, hs5_ctrl.2.1,
                  hs5_f rOne qd qd, rOne, hr_1, BinOp.eval])
            (hb _ (by omega))
        have ev6 : ExecWithin (B := .standard) w (.op (.const r33 2)) v5 v6 1 :=
          ExecWithin.const (hb 2 (by omega))
        have ev7 : ExecWithin w (.op (.bin .div rSNext rSNext r33)) v6 y 1 :=
          exec_bin_pc .div rSNext rSNext r33 v6 (c.sNext / 2)
            (by simp [v6, v5, v4, v3, v2, v1,
                  Function.update_of_ne (finR_ne : rSNext ≠ r33),
                  Function.update_of_ne (finR_ne : rSNext ≠ rCurD),
                  Function.update_of_ne (finR_ne : rSNext ≠ rCIdx),
                  Function.update_of_ne (finR_ne : rSNext ≠ rBIdx),
                  Function.update_of_ne (finR_ne : rSNext ≠ rActLen),
                  Function.update_of_ne (finR_ne : rSNext ≠ rPrevLen),
                  hu_lt26 rSNext qd, rSNext, hs5_ctrl.2.2.1, BinOp.eval])
            (hb _ (by have := Nat.div_le_self c.sNext 2; omega))
        have hcNext : cNext = { c with
            curD := c.curD + 1, sNext := c.sNext / 2,
            prevLen := c.actLen, bIdx := 0, cIdx := 0, actLen := 0 } := by
          dsimp only [cNext, quadNextCtrl]
          rw [ite_eq_right hci, ite_eq_right hbi, ite_eq_left ⟨hcd, hal⟩]
        have hcc : commitCost = c.actLen := ite_eq_left hIsC
        have eAll : ExecWithin w (quadAdvanceStateCode F k) x y _ :=
          es1.seq (es2.seq (alg_branch_neg hc1 (es3.seq (es4.seq (alg_branch_neg hc2
            (es5.seq (alg_branch_pos hc3 (alg_branch_pos hc4
              (eu.seq (ev1.seq (ev2.seq (ev3.seq (ev4.seq (ev5.seq (ev6.seq ev7)))))))))))))))
        refine ⟨y, eAll.mono (by rw [hcc]; omega), ?_, by rw [hcNext]; exact hu_diag0,
          fun h ↦ absurd hIsC h, fun _ ↦ hu_cp, fun h ↦ absurd h hnotR, hu_out,
          fun reg hlt hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp only [y, v6, v5, v4, v3, v2, v1, Data.set_regs,
              Function.update_of_ne (finR_ne hnot.2.2.1 : reg ≠ rSNext),
              Function.update_of_ne (finR_ne_w : reg ≠ r33),
              Function.update_of_ne (finR_ne hnot.2.1 : reg ≠ rCurD),
              Function.update_of_ne (finR_ne hnot.2.2.2.2.2.2.2.2.1 : reg ≠ rCIdx),
              Function.update_of_ne (finR_ne hnot.2.2.2.2.2.2.2.1 : reg ≠ rBIdx),
              Function.update_of_ne (finR_ne hnot.2.2.2.2.2.2.2.2.2 : reg ≠ rActLen),
              Function.update_of_ne (finR_ne hnot.2.2.2.2.2.2.1 : reg ≠ rPrevLen)]
            exact (hu_lt26 reg hlt).trans (hs5_f reg hlt (by simp; omega))⟩
        rw [hcNext]
        exact ⟨by simp [y, v6, v5, v4, v3, v2, v1, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            rPrevLen, Fin.ext_iff, hu_lt26 (qR 2) qd, hs5_ctrl.1],
          by simp [y, v6, v5, rSNext, r33, rCurD, Fin.ext_iff], by simp [y, rSNext],
          by simp [y, v6, v5, v4, v3, v2, v1, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            rPrevLen, Fin.ext_iff, hu_lt26 (qR 13) qd, hs5_ctrl.2.2.2.1],
          by simp [y, v6, v5, v4, v3, v2, v1, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            rPrevLen, Fin.ext_iff, hu_lt26 (qR 14) qd, hs5_ctrl.2.2.2.2.1],
          by simp [y, v6, v5, v4, v3, v2, v1, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            rPrevLen, Fin.ext_iff, hu_lt26 (qR 15) qd, hs5_ctrl.2.2.2.2.2.1],
          by simp [y, v6, v5, v4, v3, v2, v1, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            rPrevLen, Fin.ext_iff],
          by simp [y, v6, v5, v4, v3, rSNext, r33, rCurD, rCIdx, rBIdx, Fin.ext_iff],
          by simp [y, v6, v5, v4, rSNext, r33, rCurD, rCIdx, Fin.ext_iff],
          by simp [y, v6, v5, v4, v3, v2, rSNext, r33, rCurD, rCIdx, rBIdx, rActLen,
            Fin.ext_iff]⟩
      · have hal0 : c.actLen = 0 := by
          by_cases hcd : c.curD + 1 < D
          · omega
          · exact hleaf_zero (by omega)
        have hnotC : ¬isCommit := fun h ↦ hcomm ⟨h.2.2.1, h.2.2.2⟩
        have hIsR : isReset := ⟨hci_eq, hbi_eq, hcomm⟩
        obtain ⟨y, ey, hy_ctrl, hy_p, hy_mf, hy_rf⟩ :=
          exec_advanceTripleCode (w := w) n m c s5 hDcap_pos hs5_ctrl
            ⟨hc_bd.2.2.2.1, hc_bd.2.2.2.2.1, hc_bd.2.2.2.2.2⟩
            ((hs5_f _ qd qd).trans hr_n) ((hs5_f _ qd qd).trans hr_os)
            ((hs5_f _ qd qd).trans hr_p) ((hs5_f _ qd qd).trans hr_n1)
            ((hs5_f _ qd qd).trans hr_n2) ((hs5_f _ qd qd).trans hr_n3)
            ((hs5_f _ qd qd).trans hr_dc) ((hs5_f _ qd qd).trans hr_1)
            ((hs5_f _ qd qd).trans hr_0) (hb _ (by dsimp only [sl]; omega))
        have eAll : ExecWithin w (quadAdvanceStateCode F k) x y (42 * commitCost + 55) := by
          by_cases hcd : c.curD + 1 < D
          · have hc3 : Cond.Holds (.lt r26 rD) s5 := by
              rw [Cond.holds_lt, hs5_ne rD finR_ne finR_ne finR_ne, hr_d]; simp [s5, hcd]
            have hc4 : ¬Cond.Holds (.lt rZero rActLen) s5 := by
              rw [Cond.holds_lt, hs5_ne rZero finR_ne finR_ne finR_ne,
                hs5_ne rActLen finR_ne finR_ne finR_ne, hr_0, hc_al]; omega
            exact (es1.seq (es2.seq (alg_branch_neg hc1 (es3.seq (es4.seq (alg_branch_neg hc2
              (es5.seq (alg_branch_pos hc3 (alg_branch_neg hc4 ey))))))))).mono (by omega)
          · have hc3 : ¬Cond.Holds (.lt r26 rD) s5 := by
              rw [Cond.holds_lt, hs5_ne rD finR_ne finR_ne finR_ne, hr_d]; simp [s5, hcd]
            exact (es1.seq (es2.seq (alg_branch_neg hc1 (es3.seq (es4.seq (alg_branch_neg hc2
              (es5.seq (alg_branch_neg hc3 ey)))))))).mono (by omega)
        have hcNext_eq : cNext =
            if c.w13 < quadW13Max F k then
              { c with
                curD := 0, sNext := P / 2, w13 := c.w13 + 1,
                prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
            else if c.w23 < quadW23Max F k then
              { c with
                curD := 0, sNext := P / 2, w23 := c.w23 + 1, w13 := 0,
                prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
            else if c.w12 < quadW12Max F k then
              { c with
                curD := 0, sNext := P / 2, w12 := c.w12 + 1, w23 := 0, w13 := 0,
                prevLen := 1, bIdx := 0, cIdx := 0, actLen := 0 }
            else { c with bIdx := c.bIdx + 1, cIdx := 0, cont := 0 } := by
          dsimp only [cNext, quadNextCtrl]
          rw [ite_eq_right hci, ite_eq_right hbi, ite_eq_right hcomm]
        have hy_al0 : cNext.actLen = 0 := by rw [hcNext_eq]; split_ifs <;> simp [hal0]
        have hdiag_y : QuadDiagTableInv N1 N2 N3 oddStart sl cNext.actLen y.mem := by
          rw [hy_al0]; rw [hal0] at hdiag
          have hseen0 : ∀ idx < N2 * N3 + N1 * N3 + N1 * N2,
              y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := fun idx hlt ↦ by
            have hne_p : oddStart + 2 * (sl.diagSeen + idx) ≠ oddStart + 2 * sl.prev1 ∧
                oddStart + 2 * (sl.diagSeen + idx) ≠ oddStart + 2 * sl.prev2 ∧
                oddStart + 2 * (sl.diagSeen + idx) ≠ oddStart + 2 * sl.prev3 := by
              simp only [sl, N1, N2, N3, mkQuadSlots_diagSeen, mkQuadSlots_prev1,
                mkQuadSlots_prev2, mkQuadSlots_prev3] at hlt ⊢; exact ⟨by omega, by omega, by omega⟩
            rw [hy_mf _ hne_p.1 hne_p.2.1 hne_p.2.2]
            change x.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0
            have hle : x.mem (oddStart + 2 * (sl.diagSeen + idx)) ≤ 1 := (hdiag.seen_iff idx hlt).2
            have hne1 : x.mem (oddStart + 2 * (sl.diagSeen + idx)) ≠ 1 := fun h1 ↦ by
              obtain ⟨_, hj, _⟩ :=
                (hdiag.seen_iff idx hlt).1.mp h1; exact absurd hj (Nat.not_lt_zero _)
            clear * - hle hne1; omega
          exact ⟨Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun _ h ↦ absurd h (Nat.not_lt_zero _),
            fun idx hlt ↦ ⟨⟨fun h1 ↦ absurd ((hseen0 idx hlt).symm.trans h1) (by decide),
              fun ⟨_, h, _⟩ ↦ absurd h (Nat.not_lt_zero _)⟩,
                by rw [hseen0 idx hlt]; exact Nat.zero_le 1⟩,
            fun idx hlt h1 ↦ absurd ((hseen0 idx hlt).symm.trans h1) (by decide)⟩
        have hp_lt : sl.prev1 < sl.sortScratch ∧ sl.prev2 < sl.sortScratch ∧
            sl.prev3 < sl.sortScratch ∧ sl.prev1 ≤ sl.prev2 ∧ sl.prev1 ≤ sl.prev3 := by
          simp only [sl, mkQuadSlots_prev1, mkQuadSlots_prev2, mkQuadSlots_prev3,
            mkQuadSlots_sortScratch] at hDcap_pos ⊢
          exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        refine ⟨y, eAll, hcNext_eq ▸ hy_ctrl, hdiag_y,
          fun _ h ↦ absurd hIsR h, fun h ↦ absurd h hnotC, fun _ hct ↦ hy_p (hcNext_eq ▸ hct),
          fun a ha ↦ hy_mf a (ha _ le_rfl hp_lt.1) (ha _ hp_lt.2.2.2.1 hp_lt.2.1)
            (ha _ hp_lt.2.2.2.2 hp_lt.2.2.1),
          fun reg hlt hnot ↦ (hy_rf reg hlt hnot).trans (hs5_f reg hlt hnot)⟩

/-! ### 4. Complete `quadPostCall0` and `quadFinalCode0` -/

/-- Complete `postCall` routine on `quadBankSize F k` registers (`3 ≤ k`): checks the rectangular
matrix multiplication output for a valid triangle in child box `(r35, r36, r37)`, updates `rBest`
(at leaf level) or the diagonal-dominance table (at non-leaf levels), and advances the outer-loop
control state. -/
@[expose] def quadPostCall0 (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  .seq (quadCheckHitCode F k hk) (.seq (quadRecordHitCode F k) (quadAdvanceStateCode F k))

/-- Trivial final code on `quadBankSize F k` registers (`rBest` already sits in register `3`). -/
def quadFinalCode0 (F : ConstraintFamily) (k : ℕ) : Code .standard (quadBankSize F k) :=
  .op (.copy (qR 3) (qR 3))

/-- Execution certificate for `quadFinalCode0`: preserves memory and `rBest = regs 3` in `1` step.
-/
theorem exec_quadFinalCode0 {F : ConstraintFamily} {k w : ℕ} (x : Data (quadBankSize F k)) :
    ∃ y : Data (quadBankSize F k),
      ExecWithin w (quadFinalCode0 F k) x y 1 ∧ y.regs (qR 3) = x.regs (qR 3) :=
  ⟨x.set (qR 3) (x.regs (qR 3)), ExecWithin.copy, by simp⟩

end Papers.arxiv_2505_17314

end
