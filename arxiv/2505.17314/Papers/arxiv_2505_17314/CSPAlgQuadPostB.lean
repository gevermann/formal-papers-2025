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

public import Papers.arxiv_2505_17314.CSPAlgQuadPostA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 (`quadRecordHitCode`) and Diagonal-Dominance Table for Theorem 4.3(2)

Implements and certifies `quadRecordHitCode` on `quadBankSize F k` registers under standard Lean
axioms: handles `rHit = 0` (`exec_quadRecordHitCode_zero`), leaf score updates when
`curD + 1 = D` (`exec_quadRecordHitCode_leaf`), and non-leaf diagonal-dominance table insertion
when `curD + 1 < D` (`exec_quadRecordHitCode_nonLeaf`, preserving `QuadDiagTableInv`).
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

private lemma exec_bin_pb {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

/-! ### 3. Phase 2: `quadRecordHitCode` (`O(1)` Leaf Score Update or Diagonal Table Insertion) -/

private def quadWriteDiagEntryCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  .seq (.op (.bin .add (qR 42) (qR 32) (qR 23))) <|
  .seq (oddWriteCode (qR 6) (qR 42) (qR 28) (qR 34)) <|
  .seq (.op (.bin .add (qR 42) (qR 42) (qR 23))) <|
  .seq (oddWriteCode (qR 6) (qR 42) (qR 35) (qR 34)) <|
  .seq (.op (.bin .add (qR 42) (qR 42) (qR 23))) <|
  .seq (oddWriteCode (qR 6) (qR 42) (qR 36) (qR 34)) <|
  .seq (.op (.bin .add (qR 42) (qR 42) (qR 23))) <|
  oddWriteCode (qR 6) (qR 42) (qR 37) (qR 34)

private def quadComputeDiagIdxCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOddStart : Fin R := (qR 6); let rN1 : Fin R := (qR 20)
  let rN2 : Fin R := (qR 21); let rN3 : Fin R := (qR 22)
  let rDCap : Fin R := (qR 23); let rZero : Fin R := (qR 25)
  let r26 : Fin R := (qR 26); let r27 : Fin R := (qR 27)
  let r28 : Fin R := (qR 28); let r29 : Fin R := (qR 29)
  let r30 : Fin R := (qR 30); let r31 : Fin R := (qR 31)
  let r32 : Fin R := (qR 32); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34); let rI1 : Fin R := (qR 35)
  let rI2 : Fin R := (qR 36); let rI3 : Fin R := (qR 37)
  let rPB : Fin R := (qR 41)
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.copy rPB r27)) <|
  .seq (.op (.copy r28 rI1)) <|
  .seq (.branch (.lt rI2 r28) (.op (.copy r28 rI2)) (.op (.copy rTmp rTmp))) <|
  .seq (.branch (.lt rI3 r28) (.op (.copy r28 rI3)) (.op (.copy rTmp rTmp))) <|
  .seq (.op (.bin .sub r29 rI1 r28)) <|
  .seq (.op (.bin .sub r30 rI2 r28)) <|
  .seq (.op (.bin .sub r31 rI3 r28)) <|
  .seq (.branch (.eq r29 rZero)
    (.seq (.op (.bin .mul r26 r30 rN3)) (.op (.bin .add r26 r26 r31)))
    (.branch (.eq r30 rZero)
      (.seq (.op (.bin .mul r26 rN2 rN3)) <|
       .seq (.op (.bin .mul r33 r29 rN3)) <|
       .seq (.op (.bin .add r26 r26 r33)) <|
       .op (.bin .add r26 r26 r31))
      (.seq (.op (.bin .mul r26 rN2 rN3)) <|
       .seq (.op (.bin .mul r33 rN1 rN3)) <|
       .seq (.op (.bin .add r26 r26 r33)) <|
       .seq (.op (.bin .mul r33 r29 rN2)) <|
       .seq (.op (.bin .add r26 r26 r33)) <|
       .op (.bin .add r26 r26 r30)))) <|
  .seq (.op (.const r33 6)) <|
  .seq (.op (.bin .mul r32 r33 rDCap)) <|
  .seq (.op (.bin .add r32 rPB r32)) <|
  .seq (.op (.bin .add r32 r32 r26)) <|
  oddReadCode r33 rOddStart r32 rTmp

private def quadNonLeafNewCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOddStart : Fin R := (qR 6); let rActLen : Fin R := (qR 19)
  let rDCap : Fin R := (qR 23); let rOne : Fin R := (qR 24)
  let r26 : Fin R := (qR 26); let r32 : Fin R := (qR 32)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let rPB : Fin R := (qR 41); let rSlot : Fin R := (qR 42)
  .seq (oddWriteCode rOddStart r32 rOne rTmp) <|
  .seq (quadWriteDiagEntryCode F k) <|
  .seq (.op (.const r33 11)) <|
  .seq (.op (.bin .mul rSlot r33 rDCap)) <|
  .seq (.op (.bin .add rSlot rPB rSlot)) <|
  .seq (.op (.bin .add rSlot rSlot rActLen)) <|
  .seq (oddWriteCode rOddStart rSlot r26 rTmp) <|
  .op (.bin .add rActLen rActLen rOne)

private def quadNonLeafOldCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOddStart : Fin R := (qR 6); let rDCap : Fin R := (qR 23)
  let r28 : Fin R := (qR 28); let r32 : Fin R := (qR 32)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let rSlot : Fin R := (qR 42)
  .seq (.op (.bin .add rSlot r32 rDCap)) <|
  .seq (oddReadCode r33 rOddStart rSlot rTmp) <|
  .branch (.lt r28 r33) (quadWriteDiagEntryCode F k) (.op (.copy rTmp rTmp))

/-- Phase 2 of `postCall`: if `rHit = 1`, either updates `rBest` with the exact leaf-triangle score
when `rCurD + 1 = rD`, or inserts child box `(r35, r36, r37)` into the injective diagonal-dominance
table (`diagSeen`, `diagShift`, `diagB1..3`, `active`, `rActLen`) when `rCurD + 1 < rD`. -/
def quadRecordHitCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rBest : Fin R := (qR 3); let rN : Fin R := (qR 4)
  let rOddStart : Fin R := (qR 6); let rPosEmpty : Fin R := (qR 7)
  let rNegShift : Fin R := (qR 8); let rD : Fin R := (qR 9)
  let rCurD : Fin R := (qR 10); let rW12 : Fin R := (qR 13)
  let rW23 : Fin R := (qR 14); let rW13 : Fin R := (qR 15)
  let rN1 : Fin R := (qR 20); let rN2 : Fin R := (qR 21); let rN3 : Fin R := (qR 22)
  let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
  let r26 : Fin R := (qR 26)
  let r28 : Fin R := (qR 28); let r29 : Fin R := (qR 29)
  let r30 : Fin R := (qR 30); let r31 : Fin R := (qR 31)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let rI1 : Fin R := (qR 35); let rI2 : Fin R := (qR 36)
  let rI3 : Fin R := (qR 37); let rSlot : Fin R := (qR 42)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  -- Leaf update (`rCurD + 1 = rD`): `val = (posEmpty + nw1[I1] + nw2[I2] + nw3[I3] + w12+w23+w13) -
  -- negShift`
  let leafCode : Code .standard R :=
    .seq (.op (.bin .add r26 rN rOne)) <|
    .seq (.op (.bin .mul r26 r26 r26)) <|
    .seq (.op (.bin .add r26 r26 r26)) <|        -- r26 = sl.code1
    .seq (.op (.bin .add r26 r26 rN1)) <|
    .seq (.op (.bin .add r26 r26 rN1)) <|        -- r26 = sl.nw1
    .seq (.op (.bin .add rSlot r26 rI1)) <|
    .seq (oddReadCode r28 rOddStart rSlot rTmp) <| -- r28 = nw1[I1]
    .seq (.op (.bin .add r26 r26 rN1)) <|        -- r26 = sl.code2
    .seq (.op (.bin .add r26 r26 rN2)) <|
    .seq (.op (.bin .add r26 r26 rN2)) <|        -- r26 = sl.nw2
    .seq (.op (.bin .add rSlot r26 rI2)) <|
    .seq (oddReadCode r29 rOddStart rSlot rTmp) <| -- r29 = nw2[I2]
    .seq (.op (.bin .add r26 r26 rN2)) <|        -- r26 = sl.code3
    .seq (.op (.bin .add r26 r26 rN3)) <|
    .seq (.op (.bin .add r26 r26 rN3)) <|        -- r26 = sl.nw3
    .seq (.op (.bin .add rSlot r26 rI3)) <|
    .seq (oddReadCode r30 rOddStart rSlot rTmp) <| -- r30 = nw3[I3]
    .seq (.op (.bin .add r31 rPosEmpty r28)) <|
    .seq (.op (.bin .add r31 r31 r29)) <|
    .seq (.op (.bin .add r31 r31 r30)) <|
    .seq (.op (.bin .add r31 r31 rW12)) <|
    .seq (.op (.bin .add r31 r31 rW23)) <|
    .seq (.op (.bin .add r31 r31 rW13)) <|
    .seq (.op (.bin .sub r31 r31 rNegShift)) <|
    .branch (.lt rBest r31) (.op (.copy rBest r31)) (.op (.copy rTmp rTmp))
  -- Non-leaf diagonal table update (`rCurD + 1 < rD`):
  let nonLeafCode : Code .standard R :=
    .seq (quadComputeDiagIdxCode F k) <|
    .branch (.eq r33 rZero) (quadNonLeafNewCode F k) (quadNonLeafOldCode F k)
  .branch (.eq rHit rOne)
    (.seq (.op (.bin .add r26 rCurD rOne)) <|
     .branch (.eq r26 rD) leafCode nonLeafCode)
    (.op (.copy rTmp rTmp))

/-- Execution certificate for `quadRecordHitCode` when `rHit = 0` (no-op preserving all memory and
all registers `0..25`). -/
theorem exec_quadRecordHitCode_zero {F : ConstraintFamily} {k w : ℕ}
    (x : Data (quadBankSize F k))
    (hr_1 : x.regs (qR 24) = 1)
    (hr_hit : x.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = 0) :
    let R := quadBankSize F k
    ∃ y : Data R,
      ExecWithin w (quadRecordHitCode F k) x y 75 ∧
      y.mem = x.mem ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R
  let rTmp : Fin R := (qR 34)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  have hnc : ¬Cond.Holds (.eq rHit (qR 24)) x := by
    rw [Cond.holds_eq, hr_hit, hr_1]; decide
  let y := x.set rTmp (x.regs rTmp)
  exact ⟨y, (alg_branch_neg hnc (ExecWithin.copy : ExecWithin (B := .standard) w _ x y 1)).mono
      (by decide), rfl,
    fun reg hlt ↦ by simp [y, Function.update_of_ne (finR_ne_w : reg ≠ rTmp)]⟩

/-- Execution certificate for `quadRecordHitCode` in the leaf hit case (`rHit = 1`, `curD + 1 = D`):
updates `rBest := max best val` where `val = (posEmpty + nw1[I1] + nw2[I2] + nw3[I3] + w12 + w23 +
w13) - negShift`, preserving all memory and all other registers `0..25`. -/
theorem exec_quadRecordHitCode_leaf {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (hstat : QuadStaticTables Φ D P k oddStart x.mem)
    (best posEmpty negShift curD w12 w23 w13 : ℕ) (box : Box3)
    (hleaf : curD + 1 = D)
    (hb_lt : box.1 < P ^ quadA1 k ∧ box.2.1 < P ^ quadA2 k ∧ box.2.2 < P ^ quadA3 k)
    (hr_best : x.regs (qR 3) = best) (hr_n : x.regs (qR 4) = Φ.n)
    (hr_os : x.regs (qR 6) = oddStart) (hr_pe : x.regs (qR 7) = posEmpty)
    (hr_ns : x.regs (qR 8) = negShift) (hr_d : x.regs (qR 9) = D)
    (hr_cd : x.regs (qR 10) = curD) (hr_w12 : x.regs (qR 13) = w12)
    (hr_w23 : x.regs (qR 14) = w23) (hr_w13 : x.regs (qR 15) = w13)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_1 : x.regs (qR 24) = 1)
    (hr_i1 : x.regs (qR 35) = box.1) (hr_i2 : x.regs (qR 36) = box.2.1)
    (hr_i3 : x.regs (qR 37) = box.2.2)
    (hr_hit : x.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = 1)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      posEmpty + 2 * quadNodeShift Φ.constraints.length (quadA1 k) +
      2 * quadNodeShift Φ.constraints.length (quadA2 k) +
      2 * quadNodeShift Φ.constraints.length (quadA3 k) + w12 + w23 + w13 + D + 20)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let nw1 := x.mem (oddStart + 2 * (sl.nw1 + box.1))
    let nw2 := x.mem (oddStart + 2 * (sl.nw2 + box.2.1))
    let nw3 := x.mem (oddStart + 2 * (sl.nw3 + box.2.2))
    let score := (posEmpty + nw1 + nw2 + nw3 + w12 + w23 + w13) - negShift
    ∃ y : Data R,
      ExecWithin w (quadRecordHitCode F k) x y 75 ∧
      y.mem = x.mem ∧
      y.regs (qR 3) = max best score ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 3 → y.regs reg = x.regs reg := by
  intro R sl nw1 nw2 nw3 score
  let n := Φ.n; let m := Φ.constraints.length
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let cSz := (n + 1) ^ 2
  have hnw1_le : nw1 ≤ 2 * quadNodeShift m (quadA1 k) := (hstat.sorted1.bounds box.1 hb_lt.1).2
  have hnw2_le : nw2 ≤ 2 * quadNodeShift m (quadA2 k) := (hstat.sorted2.bounds box.2.1 hb_lt.2.1).2
  have hnw3_le : nw3 ≤ 2 * quadNodeShift m (quadA3 k) := (hstat.sorted3.bounds box.2.2 hb_lt.2.2).2
  have hprev1_le : sl.prev1 ≤ sl.totalSlots := by
    simp only [sl, mkQuadSlots_prev1, mkQuadSlots_totalSlots]; omega
  have hnw_slots :
      sl.nw1 = 2 * cSz + N1 + N1 ∧ sl.nw2 = sl.nw1 + N1 + N2 + N2 ∧
      sl.nw3 = sl.nw2 + N2 + N3 + N3 ∧ sl.nw3 + N3 = sl.prev1 := by
    simp only [sl, cSz, N1, N2, N3, mkQuadSlots_nw1, mkQuadSlots_nw2, mkQuadSlots_nw3,
      mkQuadSlots_prev1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + posEmpty + 2 * quadNodeShift m (quadA1 k) +
      2 * quadNodeShift m (quadA2 k) + 2 * quadNodeShift m (quadA3 k) + w12 + w23 + w13 + D + 20,
      Fits w u := fun _ hu ↦ hfit.of_le hu
  let rBest : Fin R := (qR 3); let rN : Fin R := (qR 4)
  let rOddStart : Fin R := (qR 6); let rPosEmpty : Fin R := (qR 7)
  let rNegShift : Fin R := (qR 8); let rD : Fin R := (qR 9)
  let rCurD : Fin R := (qR 10); let rW12 : Fin R := (qR 13)
  let rW23 : Fin R := (qR 14); let rW13 : Fin R := (qR 15)
  let rN1 : Fin R := (qR 20); let rN2 : Fin R := (qR 21)
  let rN3 : Fin R := (qR 22); let rOne : Fin R := (qR 24)
  let r26 : Fin R := (qR 26); let r28 : Fin R := (qR 28)
  let r29 : Fin R := (qR 29); let r30 : Fin R := (qR 30)
  let r31 : Fin R := (qR 31); let rTmp : Fin R := (qR 34)
  let rI1 : Fin R := (qR 35); let rI2 : Fin R := (qR 36)
  let rI3 : Fin R := (qR 37); let rSlot : Fin R := (qR 42)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  have hcHit : Cond.Holds (.eq rHit rOne) x := by rw [Cond.holds_eq, hr_hit, hr_1]
  let p0 := x.set r26 D
  have ep0 : ExecWithin w (.op (.bin .add r26 rCurD rOne)) x p0 1 :=
    exec_bin_pb .add r26 rCurD rOne x D (by rw [BinOp.eval, hr_cd, hr_1, hleaf]) (hb _ (by omega))
  have hcLeaf : Cond.Holds (.eq r26 rD) p0 := by
    simp [Cond.holds_eq, p0, Function.update_of_ne (finR_ne : rD ≠ r26), rD, hr_d]
  let a1 := p0.set r26 (n + 1); let a2 := a1.set r26 cSz; let a3 := a2.set r26 (2 * cSz)
  let a4 := a3.set r26 (2 * cSz + N1); let a5 := a4.set r26 sl.nw1
  let a6 := a5.set rSlot (sl.nw1 + box.1)
  have ea1 : ExecWithin w (.op (.bin .add r26 rN rOne)) p0 a1 1 :=
    exec_bin_pb .add r26 rN rOne p0 (n + 1)
      (by simp [p0, rN, rOne, r26, Fin.ext_iff, hr_n, hr_1, BinOp.eval, n])
      (hb _ (by
        have h1 : n + 1 ≤ (n + 1) ^ 2 := by clear * -; nlinarith
        have h2 : (n + 1) ^ 2 ≤ sl.totalSlots := by
          simp only [sl, n, mkQuadSlots_totalSlots]; clear * -; omega
        clear * - h1 h2; omega))
  have ea2 : ExecWithin w (.op (.bin .mul r26 r26 r26)) a1 a2 1 :=
    exec_bin_pb .mul r26 r26 r26 a1 cSz (by simp [a1, BinOp.eval, cSz, sq]) (hb _ (by omega))
  have ea3 : ExecWithin w (.op (.bin .add r26 r26 r26)) a2 a3 1 :=
    exec_bin_pb .add r26 r26 r26 a2 (2 * cSz) (by simp [a2, BinOp.eval]; omega) (hb _ (by omega))
  have ea4 : ExecWithin w (.op (.bin .add r26 r26 rN1)) a3 a4 1 :=
    exec_bin_pb .add r26 r26 rN1 a3 (2 * cSz + N1)
      (by simp [a3, a2, a1, p0, r26, rN1, Fin.ext_iff, hr_n1, BinOp.eval, N1]) (hb _ (by omega))
  have ea5 : ExecWithin w (.op (.bin .add r26 r26 rN1)) a4 a5 1 :=
    exec_bin_pb .add r26 r26 rN1 a4 sl.nw1
      (by simp [a4, a3, a2, a1, p0, r26, rN1, Fin.ext_iff, hr_n1, BinOp.eval, N1, hnw_slots.1])
      (hb _ (by omega))
  have ea6 : ExecWithin w (.op (.bin .add rSlot r26 rI1)) a5 a6 1 :=
    exec_bin_pb .add rSlot r26 rI1 a5 (sl.nw1 + box.1)
      (by simp [a5, a4, a3, a2, a1, p0, r26, rI1, Fin.ext_iff, hr_i1, BinOp.eval])
      (hb _ (by omega))
  have ha6_f : ∀ reg : Fin R, reg ≠ r26 → reg ≠ rSlot → a6.regs reg = x.regs reg :=
    fun reg h26 h42 ↦ by
      simp [a6, a5, a4, a3, a2, a1, p0, Function.update_of_ne h26, Function.update_of_ne h42]
  obtain ⟨a7, ea7, ha7_m, ha7_nw1, ha7_f⟩ :=
    exec_oddReadCode (w := w) r28 rOddStart rSlot rTmp (finR_ne) a6
      (hb _ (by rw [ha6_f rOddStart (finR_ne) (finR_ne), hr_os]
                simp [a6]; omega))
  have ha7_nw1_eq : a7.regs r28 = nw1 := by
    rw [ha7_nw1, ha6_f rOddStart (finR_ne) (finR_ne), hr_os]
    simp [a6, a5, a4, a3, a2, a1, p0, nw1]
  have ha7_26 : a7.regs r26 = sl.nw1 := by
    rw [ha7_f r26 (finR_ne) (finR_ne)]
    simp [a6, Function.update_of_ne (finR_ne : r26 ≠ rSlot), a5]
  have ha7_k : ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({36, 37} : Finset ℕ) →
      a7.regs reg = x.regs reg := fun reg hr ↦ by
    have hne : reg ≠ r28 ∧ reg ≠ rTmp ∧ reg ≠ r26 ∧ reg ≠ rSlot := by
      rcases hr with h1 | h2
      · exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w⟩
    rw [ha7_f reg hne.1 hne.2.1]; exact ha6_f reg hne.2.2.1 hne.2.2.2
  let b1 := a7.set r26 (sl.nw1 + N1); let b2 := b1.set r26 (sl.nw1 + N1 + N2)
  let b3 := b2.set r26 sl.nw2; let b4 := b3.set rSlot (sl.nw2 + box.2.1)
  have eb1 : ExecWithin w (.op (.bin .add r26 r26 rN1)) a7 b1 1 :=
    exec_bin_pb .add r26 r26 rN1 a7 (sl.nw1 + N1)
      (by rw [BinOp.eval, ha7_26, ha7_k rN1 (Or.inl qd), hr_n1]) (hb _ (by omega))
  have eb2 : ExecWithin w (.op (.bin .add r26 r26 rN2)) b1 b2 1 :=
    exec_bin_pb .add r26 r26 rN2 b1 (sl.nw1 + N1 + N2)
      (by simp [b1, r26, rN2, Fin.ext_iff, ha7_k rN2 (Or.inl qd), hr_n2, BinOp.eval, N2])
      (hb _ (by omega))
  have eb3 : ExecWithin w (.op (.bin .add r26 r26 rN2)) b2 b3 1 :=
    exec_bin_pb .add r26 r26 rN2 b2 sl.nw2
      (by simp [b2, b1, r26, rN2, Fin.ext_iff, ha7_k rN2 (Or.inl qd), hr_n2, BinOp.eval,
            N2, hnw_slots.2.1]) (hb _ (by omega))
  have eb4 : ExecWithin w (.op (.bin .add rSlot r26 rI2)) b3 b4 1 :=
    exec_bin_pb .add rSlot r26 rI2 b3 (sl.nw2 + box.2.1)
      (by simp [b3, b2, b1, r26, rI2, Fin.ext_iff, ha7_k rI2 (Or.inr qd), hr_i2,
            BinOp.eval]) (hb _ (by omega))
  obtain ⟨b5, eb5, hb5_m, hb5_nw2, hb5_f⟩ :=
    exec_oddReadCode (w := w) r29 rOddStart rSlot rTmp (finR_ne) b4
      (hb _ (by simp [b4, b3, b2, b1, rOddStart, rSlot, r26, Fin.ext_iff,
        ha7_k rOddStart (Or.inl qd), hr_os]; omega))
  have hb5_nw2_eq : b5.regs r29 = nw2 := by
    rw [hb5_nw2]
    simp [b4, b3, b2, b1, ha7_m, a6, a5, a4, a3, a2, a1, p0, rOddStart, rSlot, r26, Fin.ext_iff,
      ha7_k rOddStart (Or.inl qd), hr_os, nw2]
  have hb5_26 : b5.regs r26 = sl.nw2 := by
    rw [hb5_f r26 (finR_ne) (finR_ne)]
    simp [b4, b3, r26, rSlot, Fin.ext_iff]
  have hb5_28 : b5.regs r28 = nw1 := by
    rw [hb5_f r28 (finR_ne) (finR_ne)]
    simp [b4, b3, b2, b1, r28, rSlot, r26, Fin.ext_iff, ha7_nw1_eq]
  have hb5_k : ∀ reg : Fin R, reg.val < 26 ∨ reg.val = 37 → b5.regs reg = x.regs reg :=
    fun reg hr ↦ by
      have hne : reg ≠ r29 ∧ reg ≠ rTmp ∧ reg ≠ r26 ∧ reg ≠ rSlot := by
        rcases hr with h1 | h2 <;>
          exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w⟩
      rw [hb5_f reg hne.1 hne.2.1]
      simp only [b4, b3, b2, b1, Data.set_regs, Function.update_of_ne hne.2.2.1,
        Function.update_of_ne hne.2.2.2]
      exact ha7_k reg (hr.elim Or.inl fun h ↦ Or.inr (by simp [h]))
  let c1 := b5.set r26 (sl.nw2 + N2); let c2 := c1.set r26 (sl.nw2 + N2 + N3)
  let c3 := c2.set r26 sl.nw3; let c4 := c3.set rSlot (sl.nw3 + box.2.2)
  have ec1 : ExecWithin w (.op (.bin .add r26 r26 rN2)) b5 c1 1 :=
    exec_bin_pb .add r26 r26 rN2 b5 (sl.nw2 + N2)
      (by rw [BinOp.eval, hb5_26, hb5_k rN2 (Or.inl qd), hr_n2]) (hb _ (by omega))
  have ec2 : ExecWithin w (.op (.bin .add r26 r26 rN3)) c1 c2 1 :=
    exec_bin_pb .add r26 r26 rN3 c1 (sl.nw2 + N2 + N3)
      (by simp [c1, r26, rN3, Fin.ext_iff, hb5_k rN3 (Or.inl qd), hr_n3, BinOp.eval, N3])
      (hb _ (by omega))
  have ec3 : ExecWithin w (.op (.bin .add r26 r26 rN3)) c2 c3 1 :=
    exec_bin_pb .add r26 r26 rN3 c2 sl.nw3
      (by simp [c2, c1, r26, rN3, Fin.ext_iff, hb5_k rN3 (Or.inl qd), hr_n3, BinOp.eval,
            N3, hnw_slots.2.2.1]) (hb _ (by omega))
  have ec4 : ExecWithin w (.op (.bin .add rSlot r26 rI3)) c3 c4 1 :=
    exec_bin_pb .add rSlot r26 rI3 c3 (sl.nw3 + box.2.2)
      (by simp [c3, c2, c1, r26, rI3, Fin.ext_iff, hb5_k rI3 (Or.inr rfl), hr_i3, BinOp.eval])
      (hb _ (by omega))
  obtain ⟨c5, ec5, hc5_m, hc5_nw3, hc5_f⟩ :=
    exec_oddReadCode (w := w) r30 rOddStart rSlot rTmp (finR_ne) c4
      (hb _ (by simp [c4, c3, c2, c1, rOddStart, rSlot, r26, Fin.ext_iff,
        hb5_k rOddStart (Or.inl qd), hr_os]; omega))
  have hc5_nw3_eq : c5.regs r30 = nw3 := by
    rw [hc5_nw3]
    simp [c4, c3, c2, c1, hb5_m, b4, b3, b2, b1, ha7_m, a6, a5, a4, a3, a2, a1, p0,
      rOddStart, rSlot, r26, Fin.ext_iff, hb5_k rOddStart (Or.inl qd), hr_os, nw3]
  have hc5_28 : c5.regs r28 = nw1 := by
    rw [hc5_f r28 (finR_ne) (finR_ne)]
    simp [c4, c3, c2, c1, r28, rSlot, r26, Fin.ext_iff, hb5_28]
  have hc5_29 : c5.regs r29 = nw2 := by
    rw [hc5_f r29 (finR_ne) (finR_ne)]
    simp [c4, c3, c2, c1, r29, rSlot, r26, Fin.ext_iff, hb5_nw2_eq]
  have hc5_lt26 : ∀ reg : Fin R, reg.val < 26 → c5.regs reg = x.regs reg := fun reg hlt ↦ by
    rw [hc5_f reg finR_ne_w finR_ne_w]
    simp [c4, c3, c2, c1, Function.update_of_ne (finR_ne_w : reg ≠ rSlot),
      Function.update_of_ne (finR_ne_w : reg ≠ r26), hb5_k reg (Or.inl hlt)]
  let s1 := c5.set r31 (posEmpty + nw1); let s2 := s1.set r31 (posEmpty + nw1 + nw2)
  let s3 := s2.set r31 (posEmpty + nw1 + nw2 + nw3)
  let s4 := s3.set r31 (posEmpty + nw1 + nw2 + nw3 + w12)
  let s5 := s4.set r31 (posEmpty + nw1 + nw2 + nw3 + w12 + w23)
  let s6 := s5.set r31 (posEmpty + nw1 + nw2 + nw3 + w12 + w23 + w13)
  let s7 := s6.set r31 score
  have es1 : ExecWithin w (.op (.bin .add r31 rPosEmpty r28)) c5 s1 1 :=
    exec_bin_pb .add r31 rPosEmpty r28 c5 (posEmpty + nw1)
      (by rw [BinOp.eval, hc5_lt26 rPosEmpty qd, hr_pe, hc5_28]) (hb _ (by omega))
  have es2 : ExecWithin w (.op (.bin .add r31 r31 r29)) s1 s2 1 :=
    exec_bin_pb .add r31 r31 r29 s1 (posEmpty + nw1 + nw2)
      (by simp [s1, r31, r29, Fin.ext_iff, hc5_29, BinOp.eval]) (hb _ (by omega))
  have es3 : ExecWithin w (.op (.bin .add r31 r31 r30)) s2 s3 1 :=
    exec_bin_pb .add r31 r31 r30 s2 (posEmpty + nw1 + nw2 + nw3)
      (by simp [s2, s1, r31, r30, Fin.ext_iff, hc5_nw3_eq, BinOp.eval]) (hb _ (by omega))
  have es4 : ExecWithin w (.op (.bin .add r31 r31 rW12)) s3 s4 1 :=
    exec_bin_pb .add r31 r31 rW12 s3 (posEmpty + nw1 + nw2 + nw3 + w12)
      (by simp [s3, s2, s1, r31, rW12, Fin.ext_iff, hc5_lt26 rW12 qd, hr_w12, BinOp.eval])
      (hb _ (by omega))
  have es5 : ExecWithin w (.op (.bin .add r31 r31 rW23)) s4 s5 1 :=
    exec_bin_pb .add r31 r31 rW23 s4 (posEmpty + nw1 + nw2 + nw3 + w12 + w23)
      (by simp [s4, s3, s2, s1, r31, rW23, Fin.ext_iff, hc5_lt26 rW23 qd, hr_w23,
            BinOp.eval]) (hb _ (by omega))
  have es6 : ExecWithin w (.op (.bin .add r31 r31 rW13)) s5 s6 1 :=
    exec_bin_pb .add r31 r31 rW13 s5 (posEmpty + nw1 + nw2 + nw3 + w12 + w23 + w13)
      (by simp [s5, s4, s3, s2, s1, r31, rW13, Fin.ext_iff, hc5_lt26 rW13 qd, hr_w13,
            BinOp.eval]) (hb _ (by omega))
  have es7 : ExecWithin w (.op (.bin .sub r31 r31 rNegShift)) s6 s7 1 :=
    exec_bin_pb .sub r31 r31 rNegShift s6 score
      (by simp [s6, s5, s4, s3, s2, s1, r31, rNegShift, Fin.ext_iff, hc5_lt26 rNegShift qd,
            hr_ns, BinOp.eval, score])
      (hb _ (by dsimp [score]; omega))
  have hs7_lt26 : ∀ reg : Fin R, reg.val < 26 → s7.regs reg = x.regs reg := fun reg hlt ↦ by
    simp [s7, s6, s5, s4, s3, s2, s1, Function.update_of_ne (finR_ne_w : reg ≠ r31),
      hc5_lt26 reg hlt]
  have hs7_m : s7.mem = x.mem := hc5_m.trans (hb5_m.trans ha7_m)
  have hmax : ∃ y : Data R,
      ExecWithin (B := .standard) w
        (.branch (.lt rBest r31) (.op (.copy rBest r31)) (.op (.copy rTmp rTmp))) s7 y 3 ∧
      y.mem = x.mem ∧ y.regs rBest = max best score ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 3 → y.regs reg = x.regs reg := by
    by_cases hlt : best < score
    · have hc : Cond.Holds (.lt rBest r31) s7 := by
        rw [Cond.holds_lt, hs7_lt26 rBest qd, hr_best]; simp [s7, hlt]
      let y := s7.set rBest score
      have ec : ExecWithin (B := .standard) w (.op (.copy rBest r31)) s7 y 1 := by
        rw [show y = s7.set rBest (s7.regs r31) by simp [y, s7]]; exact ExecWithin.copy
      exact ⟨y, (alg_branch_pos hc ec).mono (by decide), hs7_m,
        by simp [y, Nat.max_eq_right hlt.le],
        fun reg hlt26 hne3 ↦ by
          simp [y, Function.update_of_ne (finR_ne hne3 : reg ≠ rBest), hs7_lt26 reg hlt26]⟩
    · have hnc : ¬Cond.Holds (.lt rBest r31) s7 := by
        rw [Cond.holds_lt, hs7_lt26 rBest qd, hr_best]; simp [s7, hlt]
      let y := s7.set rTmp (s7.regs rTmp)
      exact ⟨y, (alg_branch_neg hnc (ExecWithin.copy : ExecWithin (B := .standard) w _ s7 y 1)).mono
          (by decide), hs7_m,
        by simp [y, Function.update_of_ne (finR_ne : rBest ≠ rTmp),
          hs7_lt26 rBest qd, rBest, hr_best, Nat.max_eq_left (Nat.le_of_not_lt hlt)],
        fun reg hlt26 _ ↦ by
          simp [y, Function.update_of_ne (finR_ne_w : reg ≠ rTmp), hs7_lt26 reg hlt26]⟩
  obtain ⟨y, ey, hy_m, hy_best, hy_f⟩ := hmax
  have eLeaf := ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq (eb1.seq (eb2.seq
    (eb3.seq (eb4.seq (eb5.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (es1.seq (es2.seq
      (es3.seq (es4.seq (es5.seq (es6.seq (es7.seq ey)))))))))))))))))))))))
  exact ⟨y, (alg_branch_pos hcHit (ep0.seq (alg_branch_pos hcLeaf eLeaf))).mono (by decide),
    hy_m, hy_best, hy_f⟩

/-- Diagonal-dominance table invariant maintained across child boxes within a single dyadic level.
-/
structure QuadDiagTableInv (N1 N2 N3 oddStart : ℕ) (sl : QuadSlots) (actLen : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- `D_cap = N2 * N3 + N1 * N3 + N1 * N2` bounds `actLen`. -/
  actLen_le : actLen ≤ N2 * N3 + N1 * N3 + N1 * N2
  /-- Active diagonal slots `active[0 .. actLen - 1]` are pairwise distinct and `< D_cap`. -/
  active_lt : ∀ j < actLen, mem (oddStart + 2 * (sl.active + j)) < N2 * N3 + N1 * N3 + N1 * N2
  /-- `active[0 .. actLen - 1]` contains no duplicates. -/
  active_inj : ∀ j₁ < actLen, ∀ j₂ < actLen,
    mem (oddStart + 2 * (sl.active + j₁)) = mem (oddStart + 2 * (sl.active + j₂)) → j₁ = j₂
  /-- `diagSeen[idx] = 1` iff `idx` occurs in `active[0 .. actLen - 1]` (otherwise `0`). -/
  seen_iff : ∀ idx < N2 * N3 + N1 * N3 + N1 * N2,
    (mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ↔
      ∃ j < actLen, mem (oddStart + 2 * (sl.active + j)) = idx) ∧
    mem (oddStart + 2 * (sl.diagSeen + idx)) ≤ 1
  /-- Every seen diagonal stores a box `b` with `quadDiagIdx N1 N2 N3 b = idx`,
  `diagShift[idx] = boxShift b`, and `b ∈ [0, N1) × [0, N2) × [0, N3)`. -/
  entry_sound : ∀ idx < N2 * N3 + N1 * N3 + N1 * N2,
    mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 →
      let b : Box3 := (mem (oddStart + 2 * (sl.diagB1 + idx)),
        mem (oddStart + 2 * (sl.diagB2 + idx)), mem (oddStart + 2 * (sl.diagB3 + idx)))
      b.1 < N1 ∧ b.2.1 < N2 ∧ b.2.2 < N3 ∧
      quadDiagIdx N1 N2 N3 b = idx ∧
      mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b

private lemma exec_writeDiagEntry {F : ConstraintFamily} {k w oddStart : ℕ}
    (sl : QuadSlots) (D_cap idx t : ℕ) (box : Box3) (x : Data (quadBankSize F k))
    (hidx_lt : idx < D_cap)
    (hsl_dc : sl.diagShift = sl.diagSeen + D_cap ∧ sl.diagB1 = sl.diagShift + D_cap ∧
      sl.diagB2 = sl.diagB1 + D_cap ∧ sl.diagB3 = sl.diagB2 + D_cap ∧
      sl.diagB3 + D_cap ≤ sl.totalSlots)
    (hr_os : x.regs (qR 6) = oddStart) (hr_dc : x.regs (qR 23) = D_cap)
    (hr_t : x.regs (qR 28) = t) (hr_s : x.regs (qR 32) = sl.diagSeen + idx)
    (hr_i1 : x.regs (qR 35) = box.1) (hr_i2 : x.regs (qR 36) = box.2.1)
    (hr_i3 : x.regs (qR 37) = box.2.2)
    (hfit : Fits w (oddStart + 2 * sl.totalSlots + 20)) :
    let R := quadBankSize F k
    let rTmp : Fin R := (qR 34)
    let rSlot : Fin R := (qR 42)
    ∃ y : Data R,
      ExecWithin w (quadWriteDiagEntryCode F k) x y 16 ∧
      y.mem (oddStart + 2 * (sl.diagShift + idx)) = t ∧
      y.mem (oddStart + 2 * (sl.diagB1 + idx)) = box.1 ∧
      y.mem (oddStart + 2 * (sl.diagB2 + idx)) = box.2.1 ∧
      y.mem (oddStart + 2 * (sl.diagB3 + idx)) = box.2.2 ∧
      (∀ a, a ≠ oddStart + 2 * (sl.diagShift + idx) → a ≠ oddStart + 2 * (sl.diagB1 + idx) →
        a ≠ oddStart + 2 * (sl.diagB2 + idx) → a ≠ oddStart + 2 * (sl.diagB3 + idx) →
        y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → y.regs reg = x.regs reg := by
  intro R rTmp rSlot
  let rOddStart : Fin R := (qR 6); let rDCap : Fin R := (qR 23)
  let r28 : Fin R := (qR 28); let r32 : Fin R := (qR 32)
  let rI1 : Fin R := (qR 35); let rI2 : Fin R := (qR 36); let rI3 : Fin R := (qR 37)
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 20, Fits w u := fun _ hu ↦ hfit.of_le hu
  let s1 := x.set rSlot (sl.diagShift + idx)
  have e1 : ExecWithin w (.op (.bin .add rSlot r32 rDCap)) x s1 1 :=
    exec_bin_pb .add rSlot r32 rDCap x (sl.diagShift + idx)
      (by rw [BinOp.eval, hr_s, hr_dc, hsl_dc.1]; omega) (hb _ (by omega))
  obtain ⟨s2, e2, hs2_m, hs2_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot r28 rTmp (finR_ne) (finR_ne) s1
      (hb _ (by
        simp [s1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), rOddStart, hr_os]
        omega))
  have hs2_keep : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → s2.regs reg = x.regs reg :=
    fun reg h42 h34 ↦ by rw [hs2_f reg h34]; simp [s1, Function.update_of_ne h42]
  have hs2_slot : s2.regs rSlot = sl.diagShift + idx := by rw [hs2_f rSlot finR_ne]; simp [s1]
  let s3 := s2.set rSlot (sl.diagB1 + idx)
  have e3 : ExecWithin w (.op (.bin .add rSlot rSlot rDCap)) s2 s3 1 :=
    exec_bin_pb .add rSlot rSlot rDCap s2 (sl.diagB1 + idx)
      (by rw [BinOp.eval, hs2_slot, hs2_keep rDCap finR_ne finR_ne, hr_dc, hsl_dc.2.1]; omega)
      (hb _ (by omega))
  obtain ⟨s4, e4, hs4_m, hs4_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rI1 rTmp finR_ne finR_ne s3 (hb _ (by
      simp [s3, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
        hs2_keep rOddStart finR_ne finR_ne, rOddStart, hr_os]; omega))
  have hs4_keep : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → s4.regs reg = x.regs reg :=
    fun reg h42 h34 ↦ by
      rw [hs4_f reg h34]; simp [s3, Function.update_of_ne h42, hs2_keep reg h42 h34]
  have hs4_slot : s4.regs rSlot = sl.diagB1 + idx := by rw [hs4_f rSlot finR_ne]; simp [s3]
  let s5 := s4.set rSlot (sl.diagB2 + idx)
  have e5 : ExecWithin w (.op (.bin .add rSlot rSlot rDCap)) s4 s5 1 :=
    exec_bin_pb .add rSlot rSlot rDCap s4 (sl.diagB2 + idx)
      (by rw [BinOp.eval, hs4_slot, hs4_keep rDCap finR_ne finR_ne, hr_dc, hsl_dc.2.2.1]; omega)
      (hb _ (by omega))
  obtain ⟨s6, e6, hs6_m, hs6_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rI2 rTmp finR_ne finR_ne s5 (hb _ (by
      simp [s5, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
        hs4_keep rOddStart finR_ne finR_ne, rOddStart, hr_os]; omega))
  have hs6_keep : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → s6.regs reg = x.regs reg :=
    fun reg h42 h34 ↦ by
      rw [hs6_f reg h34]; simp [s5, Function.update_of_ne h42, hs4_keep reg h42 h34]
  have hs6_slot : s6.regs rSlot = sl.diagB2 + idx := by rw [hs6_f rSlot finR_ne]; simp [s5]
  let s7 := s6.set rSlot (sl.diagB3 + idx)
  have e7 : ExecWithin w (.op (.bin .add rSlot rSlot rDCap)) s6 s7 1 :=
    exec_bin_pb .add rSlot rSlot rDCap s6 (sl.diagB3 + idx)
      (by rw [BinOp.eval, hs6_slot, hs6_keep rDCap finR_ne finR_ne, hr_dc, hsl_dc.2.2.2.1]; omega)
      (hb _ (by omega))
  obtain ⟨y, e8, hy_m, hy_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot rI3 rTmp finR_ne finR_ne s7 (hb _ (by
      simp [s7, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
        hs6_keep rOddStart finR_ne finR_ne, rOddStart, hr_os]; omega))
  have hm_eq : y.mem = Function.update (Function.update (Function.update (Function.update x.mem
      (oddStart + 2 * (sl.diagShift + idx)) t) (oddStart + 2 * (sl.diagB1 + idx)) box.1)
      (oddStart + 2 * (sl.diagB2 + idx)) box.2.1) (oddStart + 2 * (sl.diagB3 + idx)) box.2.2 := by
    rw [hy_m]; simp only [s7, Data.set_mem, Data.set_regs, Function.update_self,
      Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rI3 ≠ rSlot), hs6_keep rOddStart finR_ne finR_ne,
      hs6_keep rI3 finR_ne finR_ne, rOddStart, rI3, hr_os, hr_i3]
    rw [hs6_m]; simp only [s5, Data.set_mem, Data.set_regs, Function.update_self,
      Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rI2 ≠ rSlot), hs4_keep rOddStart finR_ne finR_ne,
      hs4_keep rI2 finR_ne finR_ne, rOddStart, rI2, hr_os, hr_i2]
    rw [hs4_m]; simp only [s3, Data.set_mem, Data.set_regs, Function.update_self,
      Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rI1 ≠ rSlot), hs2_keep rOddStart finR_ne finR_ne,
      hs2_keep rI1 finR_ne finR_ne, rOddStart, rI1, hr_os, hr_i1]
    rw [hs2_m]; simp only [s1, Data.set_mem, Data.set_regs, Function.update_self,
      Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : r28 ≠ rSlot), rOddStart, r28, hr_os, hr_t]
  have eAll := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))
  refine ⟨y, eAll.mono (by decide), ?_, ?_, ?_, ?_, ?_, fun reg h42 h34 ↦ by
    rw [hy_f reg h34]; simp [s7, Function.update_of_ne h42, hs6_keep reg h42 h34]⟩
  · rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  · rw [hm_eq, Function.update_of_ne (by omega), Function.update_self]
  · rw [hm_eq, Function.update_self]
  · intro a h1 h2 h3 h4
    rw [hm_eq, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]

private lemma exec_computeDiagIdx {F : ConstraintFamily} {k w oddStart : ℕ}
    (n m P : ℕ) (box : Box3) (x : Data (quadBankSize F k))
    (hb_lt : box.1 < P ^ quadA1 k ∧ box.2.1 < P ^ quadA2 k ∧ box.2.2 < P ^ quadA3 k)
    (hr_n : x.regs (qR 4) = n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hr_i1 : x.regs (qR 35) = box.1) (hr_i2 : x.regs (qR 36) = box.2.1)
    (hr_i3 : x.regs (qR 37) = box.2.2)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots n m P k).totalSlots + 40)) :
    let R := quadBankSize F k
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let sl := mkQuadSlots n m P k
    let idx := quadDiagIdx N1 N2 N3 box
    let r26 : Fin R := (qR 26); let r28 : Fin R := (qR 28)
    let r32 : Fin R := (qR 32); let r33 : Fin R := (qR 33)
    let rPB : Fin R := (qR 41)
    ∃ y : Data R,
      ExecWithin w (quadComputeDiagIdxCode F k) x y 39 ∧
      y.mem = x.mem ∧
      y.regs rPB = sl.prev1 ∧
      y.regs r28 = boxShift box ∧
      y.regs r26 = idx ∧
      y.regs r32 = sl.diagSeen + idx ∧
      y.regs r33 = x.mem (oddStart + 2 * (sl.diagSeen + idx)) ∧
      ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R N1 N2 N3 sl idx r26 r28 r32 r33 rPB
  let rOddStart : Fin R := (qR 6); let rN1 : Fin R := (qR 20)
  let rN2 : Fin R := (qR 21); let rN3 : Fin R := (qR 22)
  let rDCap : Fin R := (qR 23); let rZero : Fin R := (qR 25)
  let r27 : Fin R := (qR 27); let r29 : Fin R := (qR 29)
  let r30 : Fin R := (qR 30); let r31 : Fin R := (qR 31)
  let rTmp : Fin R := (qR 34); let rI1 : Fin R := (qR 35)
  let rI2 : Fin R := (qR 36); let rI3 : Fin R := (qR 37)
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hidx_lt : idx < D_cap := quadDiagIdx_lt hb_lt
  have hds : sl.diagSeen = sl.prev1 + 6 * D_cap ∧ sl.diagSeen + D_cap ≤ sl.totalSlots := by
    simp only [sl, D_cap, N1, N2, N3, mkQuadSlots_diagSeen, mkQuadSlots_prev1,
      mkQuadSlots_totalSlots]; exact ⟨by ring, by omega⟩
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let Keep (reg : Fin R) : Prop := reg.val < 26 ∨ reg.val ∈ ({35, 36, 37} : Finset ℕ)
  have hK_ge : ∀ {reg : Fin R}, Keep reg → reg.val < 26 ∨ 35 ≤ reg.val := fun {reg} hK ↦ by
    rcases hK with h | h
    · exact Or.inl h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
  have hK_ne : ∀ {reg : Fin R}, Keep reg →
      reg ≠ rPB ∧ reg ≠ r26 ∧ reg ≠ r28 ∧ reg ≠ r29 ∧ reg ≠ r30 ∧
      reg ≠ r31 ∧ reg ≠ r32 ∧ reg ≠ r33 ∧ reg ≠ rTmp := fun {reg} hK ↦ by
    rcases hK with h | h
    · exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w,
        finR_ne_w, finR_ne_w, finR_ne_w⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact ⟨finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w, finR_ne_w,
        finR_ne_w, finR_ne_w, finR_ne_w⟩
  obtain ⟨u0, eu0, hu0_m, hu0_base, _, _, hu0_f⟩ :=
    exec_quadSetBaseScrCode (w := w) n m P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hb _ (by dsimp only [sl]; omega))
  let u1 := u0.set rPB sl.prev1; let u2 := u1.set r28 box.1
  have eu1 : ExecWithin (B := .standard) w (.op (.copy rPB r27)) u0 u1 1 := by
    rw [show u1 = u0.set rPB (u0.regs r27) by rw [hu0_base]]; exact ExecWithin.copy
  have eu2 : ExecWithin (B := .standard) w (.op (.copy r28 rI1)) u1 u2 1 := by
    have h : u1.regs rI1 = box.1 := by
      simp [u1, Function.update_of_ne (finR_ne : rI1 ≠ rPB),
        hu0_f rI1 (Or.inr qd), rI1, hr_i1]
    rw [show u2 = u1.set r28 (u1.regs rI1) by rw [h]]; exact ExecWithin.copy
  have hu2_k : ∀ reg, Keep reg → u2.regs reg = x.regs reg := fun reg hK ↦ by
    have hn := hK_ne hK
    simp [u2, u1, Function.update_of_ne hn.2.2.1, Function.update_of_ne hn.1, hu0_f reg (hK_ge hK)]
  have hu2_pb : u2.regs rPB = sl.prev1 := by
    simp [u2, u1, Function.update_of_ne (finR_ne : rPB ≠ r28)]
  have hm1 : ∃ u3 : Data R,
      ExecWithin (B := .standard) w
        (.branch (.lt rI2 r28) (.op (.copy r28 rI2)) (.op (.copy rTmp rTmp))) u2 u3 3 ∧
      u3.mem = x.mem ∧ u3.regs rPB = sl.prev1 ∧ u3.regs r28 = min box.1 box.2.1 ∧
      ∀ reg, Keep reg → u3.regs reg = x.regs reg := by
    by_cases h12 : box.2.1 < box.1
    · have hc : Cond.Holds (.lt rI2 r28) u2 := by
        rw [Cond.holds_lt, hu2_k rI2 (Or.inr qd), hr_i2]; simp [u2, h12]
      let u3 := u2.set r28 box.2.1
      have ec : ExecWithin (B := .standard) w (.op (.copy r28 rI2)) u2 u3 1 := by
        rw [show u3 = u2.set r28 (u2.regs rI2) by rw [hu2_k rI2 (Or.inr qd), hr_i2]]
        exact ExecWithin.copy
      exact ⟨u3, alg_branch_pos hc ec, hu0_m,
        by simp [u3, Function.update_of_ne (finR_ne : rPB ≠ r28), hu2_pb],
        by simp [u3, min_eq_right h12.le],
        fun reg hK ↦ by simp [u3, Function.update_of_ne (hK_ne hK).2.2.1, hu2_k reg hK]⟩
    · have hc : ¬Cond.Holds (.lt rI2 r28) u2 := by
        rw [Cond.holds_lt, hu2_k rI2 (Or.inr qd), hr_i2]; simp [u2, h12]
      exact ⟨u2.set rTmp (u2.regs rTmp), alg_branch_neg hc ExecWithin.copy, hu0_m,
        by simp [Function.update_of_ne (finR_ne : rPB ≠ rTmp), hu2_pb],
        by simp [u2, Function.update_of_ne (finR_ne : r28 ≠ rTmp),
          min_eq_left (Nat.le_of_not_lt h12)],
        fun reg hK ↦ by simp [Function.update_of_ne (hK_ne hK).2.2.2.2.2.2.2.2, hu2_k reg hK]⟩
  obtain ⟨u3, eu3, hu3_m, hu3_pb, hu3_28, hu3_k⟩ := hm1
  let t := boxShift box
  have ht_eq : min (min box.1 box.2.1) box.2.2 = t := by
    dsimp only [t]; rw [boxShift_eq]; exact min_assoc box.1 box.2.1 box.2.2
  have hm2 : ∃ u4 : Data R,
      ExecWithin (B := .standard) w
        (.branch (.lt rI3 r28) (.op (.copy r28 rI3)) (.op (.copy rTmp rTmp))) u3 u4 3 ∧
      u4.mem = x.mem ∧ u4.regs rPB = sl.prev1 ∧ u4.regs r28 = t ∧
      ∀ reg, Keep reg → u4.regs reg = x.regs reg := by
    by_cases h3 : box.2.2 < min box.1 box.2.1
    · have hc : Cond.Holds (.lt rI3 r28) u3 := by
        rw [Cond.holds_lt, hu3_k rI3 (Or.inr qd), hr_i3, hu3_28]; exact h3
      let u4 := u3.set r28 box.2.2
      have ec : ExecWithin (B := .standard) w (.op (.copy r28 rI3)) u3 u4 1 := by
        rw [show u4 = u3.set r28 (u3.regs rI3) by rw [hu3_k rI3 (Or.inr qd), hr_i3]]
        exact ExecWithin.copy
      exact ⟨u4, alg_branch_pos hc ec, hu3_m,
        by simp [u4, Function.update_of_ne (finR_ne : rPB ≠ r28), hu3_pb],
        by rw [show u4.regs r28 = box.2.2 from by simp [u4], ← ht_eq, min_eq_right h3.le],
        fun reg hK ↦ by simp [u4, Function.update_of_ne (hK_ne hK).2.2.1, hu3_k reg hK]⟩
    · have hc : ¬Cond.Holds (.lt rI3 r28) u3 := by
        rw [Cond.holds_lt, hu3_k rI3 (Or.inr qd), hr_i3, hu3_28]; exact h3
      exact ⟨u3.set rTmp (u3.regs rTmp), alg_branch_neg hc ExecWithin.copy, hu3_m,
        by simp [Function.update_of_ne (finR_ne : rPB ≠ rTmp), hu3_pb],
        by simp only [Data.set_regs, Function.update_of_ne (finR_ne : r28 ≠ rTmp),
          hu3_28, ← ht_eq, min_eq_left (Nat.le_of_not_lt h3)],
        fun reg hK ↦ by simp [Function.update_of_ne (hK_ne hK).2.2.2.2.2.2.2.2, hu3_k reg hK]⟩
  obtain ⟨u4, eu4, hu4_m, hu4_pb, hu4_28, hu4_k⟩ := hm2
  let d1 := box.1 - t; let d2 := box.2.1 - t; let d3 := box.2.2 - t
  have hN_le : N1 ≤ sl.totalSlots ∧ N2 ≤ sl.totalSlots ∧ N3 ≤ sl.totalSlots := by
    simp only [sl, N1, N2, N3, mkQuadSlots_totalSlots]; omega
  let u5 := u4.set r29 d1; let u6 := u5.set r30 d2; let u7 := u6.set r31 d3
  have eu5 : ExecWithin w (.op (.bin .sub r29 rI1 r28)) u4 u5 1 :=
    exec_bin_pb .sub r29 rI1 r28 u4 d1
      (by rw [BinOp.eval, hu4_k rI1 (Or.inr qd), hr_i1, hu4_28]) (hb _ (by omega))
  have eu6 : ExecWithin w (.op (.bin .sub r30 rI2 r28)) u5 u6 1 :=
    exec_bin_pb .sub r30 rI2 r28 u5 d2
      (by simp [u5, Function.update_of_ne (finR_ne : rI2 ≠ r29),
            Function.update_of_ne (finR_ne : r28 ≠ r29),
            hu4_k rI2 (Or.inr qd), rI2, hr_i2, hu4_28, BinOp.eval, d2])
      (hb _ (by omega))
  have eu7 : ExecWithin w (.op (.bin .sub r31 rI3 r28)) u6 u7 1 :=
    exec_bin_pb .sub r31 rI3 r28 u6 d3
      (by simp [u6, u5, Function.update_of_ne (finR_ne : rI3 ≠ r30),
            Function.update_of_ne (finR_ne : rI3 ≠ r29),
            Function.update_of_ne (finR_ne : r28 ≠ r30),
            Function.update_of_ne (finR_ne : r28 ≠ r29),
            hu4_k rI3 (Or.inr qd), rI3, hr_i3, hu4_28, BinOp.eval, d3])
      (hb _ (by omega))
  have hu7_k : ∀ reg, Keep reg → u7.regs reg = x.regs reg := fun reg hK ↦ by
    have hn := hK_ne hK
    simp [u7, u6, u5, Function.update_of_ne hn.2.2.2.2.2.1, Function.update_of_ne hn.2.2.2.2.1,
      Function.update_of_ne hn.2.2.2.1, hu4_k reg hK]
  have hu7_pb : u7.regs rPB = sl.prev1 := by
    simp [u7, u6, u5, Function.update_of_ne (finR_ne : rPB ≠ r31),
      Function.update_of_ne (finR_ne : rPB ≠ r30),
      Function.update_of_ne (finR_ne : rPB ≠ r29), hu4_pb]
  have hu7_28 : u7.regs r28 = t := by
    simp [u7, u6, u5, Function.update_of_ne (finR_ne : r28 ≠ r31),
      Function.update_of_ne (finR_ne : r28 ≠ r30),
      Function.update_of_ne (finR_ne : r28 ≠ r29), hu4_28]
  have hu7_d : u7.regs r29 = d1 ∧ u7.regs r30 = d2 ∧ u7.regs r31 = d3 :=
    ⟨by simp [u7, u6, u5, Function.update_of_ne (finR_ne : r29 ≠ r31),
          Function.update_of_ne (finR_ne : r29 ≠ r30)],
     by simp [u7, u6, Function.update_of_ne (finR_ne : r30 ≠ r31)], by simp [u7]⟩
  have hdiag_br : ∃ u8 : Data R,
      ExecWithin w
        (.branch (.eq r29 rZero)
          (.seq (.op (.bin .mul r26 r30 rN3)) (.op (.bin .add r26 r26 r31)))
          (.branch (.eq r30 rZero)
            (.seq (.op (.bin .mul r26 rN2 rN3)) <|
             .seq (.op (.bin .mul r33 r29 rN3)) <|
             .seq (.op (.bin .add r26 r26 r33)) <|
             .op (.bin .add r26 r26 r31))
            (.seq (.op (.bin .mul r26 rN2 rN3)) <|
             .seq (.op (.bin .mul r33 rN1 rN3)) <|
             .seq (.op (.bin .add r26 r26 r33)) <|
             .seq (.op (.bin .mul r33 r29 rN2)) <|
             .seq (.op (.bin .add r26 r26 r33)) <|
             .op (.bin .add r26 r26 r30)))) u7 u8 10 ∧
      u8.mem = x.mem ∧ u8.regs rPB = sl.prev1 ∧ u8.regs r28 = t ∧ u8.regs r26 = idx ∧
      ∀ reg, Keep reg → u8.regs reg = x.regs reg := by
    have hd_lt : d1 < N1 ∧ d2 < N2 ∧ d3 < N3 := ⟨by omega, by omega, by omega⟩
    have hidx_eq : idx = if d1 = 0 then d2 * N3 + d3
        else if d2 = 0 then N2 * N3 + d1 * N3 + d3
        else N2 * N3 + N1 * N3 + d1 * N2 + d2 := rfl
    by_cases hd1 : d1 = 0
    · have hc1 : Cond.Holds (.eq r29 rZero) u7 := by
        rw [Cond.holds_eq, hu7_d.1, hu7_k rZero (Or.inl qd), hr_0, hd1]
      have hidx_v : idx = d2 * N3 + d3 := by rw [hidx_eq, ite_eq_left hd1]
      let q1 := u7.set r26 (d2 * N3); let q2 := q1.set r26 idx
      have eq1 : ExecWithin w (.op (.bin .mul r26 r30 rN3)) u7 q1 1 :=
        exec_bin_pb .mul r26 r30 rN3 u7 (d2 * N3)
          (by rw [BinOp.eval, hu7_d.2.1, hu7_k rN3 (Or.inl qd), hr_n3])
          (hb _ (by
            have : d2 * N3 ≤ N2 * N3 := Nat.mul_le_mul_right _ hd_lt.2.1.le
            dsimp only [D_cap] at hds; omega))
      have eq2 : ExecWithin w (.op (.bin .add r26 r26 r31)) q1 q2 1 :=
        exec_bin_pb .add r26 r26 r31 q1 idx
          (by simp [q1, Function.update_of_ne (finR_ne : r31 ≠ r26), hu7_d.2.2,
                BinOp.eval, hidx_v]) (hb _ (by omega))
      exact ⟨q2, (alg_branch_pos hc1 (eq1.seq eq2)).mono (by decide), hu4_m,
        by simp [q2, q1, Function.update_of_ne (finR_ne : rPB ≠ r26), hu7_pb],
        by simp [q2, q1, Function.update_of_ne (finR_ne : r28 ≠ r26), hu7_28],
        by simp [q2],
        fun reg hK ↦ by simp [q2, q1, Function.update_of_ne (hK_ne hK).2.1, hu7_k reg hK]⟩
    · have hc1 : ¬Cond.Holds (.eq r29 rZero) u7 := by
        rw [Cond.holds_eq, hu7_d.1, hu7_k rZero (Or.inl qd), hr_0]; exact hd1
      by_cases hd2 : d2 = 0
      · have hc2 : Cond.Holds (.eq r30 rZero) u7 := by
          rw [Cond.holds_eq, hu7_d.2.1, hu7_k rZero (Or.inl qd), hr_0, hd2]
        have hidx_v : idx = N2 * N3 + d1 * N3 + d3 := by
          rw [hidx_eq, ite_eq_right hd1, ite_eq_left hd2]
        let q1 := u7.set r26 (N2 * N3); let q2 := q1.set r33 (d1 * N3)
        let q3 := q2.set r26 (N2 * N3 + d1 * N3); let q4 := q3.set r26 idx
        have eq1 : ExecWithin w (.op (.bin .mul r26 rN2 rN3)) u7 q1 1 :=
          exec_bin_pb .mul r26 rN2 rN3 u7 (N2 * N3)
            (by rw [BinOp.eval, hu7_k rN2 (Or.inl qd), hr_n2,
                  hu7_k rN3 (Or.inl qd), hr_n3]) (hb _ (by omega))
        have eq2 : ExecWithin w (.op (.bin .mul r33 r29 rN3)) q1 q2 1 :=
          exec_bin_pb .mul r33 r29 rN3 q1 (d1 * N3)
            (by simp [q1, Function.update_of_ne (finR_ne : r29 ≠ r26),
                  Function.update_of_ne (finR_ne : rN3 ≠ r26), hu7_d.1,
                  hu7_k rN3 (Or.inl qd), rN3, hr_n3, N3, BinOp.eval])
            (hb _ (by have : d1 * N3 ≤ N1 * N3 := Nat.mul_le_mul_right _ hd_lt.1.le; omega))
        have eq3 : ExecWithin w (.op (.bin .add r26 r26 r33)) q2 q3 1 :=
          exec_bin_pb .add r26 r26 r33 q2 (N2 * N3 + d1 * N3)
            (by simp [q2, q1, Function.update_of_ne (finR_ne : r26 ≠ r33), BinOp.eval])
            (hb _ (by omega))
        have eq4 : ExecWithin w (.op (.bin .add r26 r26 r31)) q3 q4 1 :=
          exec_bin_pb .add r26 r26 r31 q3 idx
            (by simp [q3, q2, q1, Function.update_of_ne (finR_ne : r31 ≠ r26),
                  Function.update_of_ne (finR_ne : r31 ≠ r33), hu7_d.2.2, BinOp.eval,
                  hidx_v]) (hb _ (by omega))
        exact ⟨q4, (alg_branch_neg hc1 (alg_branch_pos hc2
            (eq1.seq (eq2.seq (eq3.seq eq4))))).mono (by decide), hu4_m,
          by simp [q4, q3, q2, q1, Function.update_of_ne (finR_ne : rPB ≠ r26),
               Function.update_of_ne (finR_ne : rPB ≠ r33), hu7_pb],
          by simp [q4, q3, q2, q1, Function.update_of_ne (finR_ne : r28 ≠ r26),
               Function.update_of_ne (finR_ne : r28 ≠ r33), hu7_28],
          by simp [q4],
          fun reg hK ↦ by
            have hn := hK_ne hK
            simp [q4, q3, q2, q1, Function.update_of_ne hn.2.1,
              Function.update_of_ne hn.2.2.2.2.2.2.2.1, hu7_k reg hK]⟩
      · have hc2 : ¬Cond.Holds (.eq r30 rZero) u7 := by
          rw [Cond.holds_eq, hu7_d.2.1, hu7_k rZero (Or.inl qd), hr_0]; exact hd2
        have hidx_v : idx = N2 * N3 + N1 * N3 + d1 * N2 + d2 := by
          rw [hidx_eq, ite_eq_right hd1, ite_eq_right hd2]
        let q1 := u7.set r26 (N2 * N3); let q2 := q1.set r33 (N1 * N3)
        let q3 := q2.set r26 (N2 * N3 + N1 * N3); let q4 := q3.set r33 (d1 * N2)
        let q5 := q4.set r26 (N2 * N3 + N1 * N3 + d1 * N2); let q6 := q5.set r26 idx
        have eq1 : ExecWithin w (.op (.bin .mul r26 rN2 rN3)) u7 q1 1 :=
          exec_bin_pb .mul r26 rN2 rN3 u7 (N2 * N3)
            (by rw [BinOp.eval, hu7_k rN2 (Or.inl qd), hr_n2,
                  hu7_k rN3 (Or.inl qd), hr_n3]) (hb _ (by omega))
        have eq2 : ExecWithin w (.op (.bin .mul r33 rN1 rN3)) q1 q2 1 :=
          exec_bin_pb .mul r33 rN1 rN3 q1 (N1 * N3)
            (by simp [q1, Function.update_of_ne (finR_ne : rN1 ≠ r26),
                  Function.update_of_ne (finR_ne : rN3 ≠ r26),
                  hu7_k rN1 (Or.inl qd), rN1, hr_n1, hu7_k rN3 (Or.inl qd), rN3, hr_n3,
                  N1, N3, BinOp.eval]) (hb _ (by omega))
        have eq3 : ExecWithin w (.op (.bin .add r26 r26 r33)) q2 q3 1 :=
          exec_bin_pb .add r26 r26 r33 q2 (N2 * N3 + N1 * N3)
            (by simp [q2, q1, Function.update_of_ne (finR_ne : r26 ≠ r33), BinOp.eval])
            (hb _ (by omega))
        have eq4 : ExecWithin w (.op (.bin .mul r33 r29 rN2)) q3 q4 1 :=
          exec_bin_pb .mul r33 r29 rN2 q3 (d1 * N2)
            (by simp [q3, q2, q1, Function.update_of_ne (finR_ne : r29 ≠ r26),
                  Function.update_of_ne (finR_ne : r29 ≠ r33),
                  Function.update_of_ne (finR_ne : rN2 ≠ r26),
                  Function.update_of_ne (finR_ne : rN2 ≠ r33),
                  hu7_d.1, hu7_k rN2 (Or.inl qd), rN2, hr_n2, N2, BinOp.eval])
            (hb _ (by have : d1 * N2 ≤ N1 * N2 := Nat.mul_le_mul_right _ hd_lt.1.le; omega))
        have eq5 : ExecWithin w (.op (.bin .add r26 r26 r33)) q4 q5 1 :=
          exec_bin_pb .add r26 r26 r33 q4 (N2 * N3 + N1 * N3 + d1 * N2)
            (by simp [q4, q3, Function.update_of_ne (finR_ne : r26 ≠ r33), BinOp.eval])
            (hb _ (by omega))
        have eq6 : ExecWithin w (.op (.bin .add r26 r26 r30)) q5 q6 1 :=
          exec_bin_pb .add r26 r26 r30 q5 idx
            (by simp [q5, q4, q3, q2, q1, Function.update_of_ne (finR_ne : r30 ≠ r26),
                  Function.update_of_ne (finR_ne : r30 ≠ r33), hu7_d.2.1, BinOp.eval,
                  hidx_v]) (hb _ (by omega))
        exact ⟨q6, (alg_branch_neg hc1 (alg_branch_neg hc2
            (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq eq6))))))).mono (by decide), hu4_m,
          by simp [q6, q5, q4, q3, q2, q1, Function.update_of_ne (finR_ne : rPB ≠ r26),
               Function.update_of_ne (finR_ne : rPB ≠ r33), hu7_pb],
          by simp [q6, q5, q4, q3, q2, q1, Function.update_of_ne (finR_ne : r28 ≠ r26),
               Function.update_of_ne (finR_ne : r28 ≠ r33), hu7_28],
          by simp [q6],
          fun reg hK ↦ by
            have hn := hK_ne hK
            simp [q6, q5, q4, q3, q2, q1, Function.update_of_ne hn.2.1,
              Function.update_of_ne hn.2.2.2.2.2.2.2.1, hu7_k reg hK]⟩
  obtain ⟨u8, eu8, hu8_m, hu8_pb, hu8_28, hu8_26, hu8_k⟩ := hdiag_br
  let u9 := u8.set r33 6; let u10 := u9.set r32 (6 * D_cap)
  let u11 := u10.set r32 sl.diagSeen; let u12 := u11.set r32 (sl.diagSeen + idx)
  have eu9 : ExecWithin (B := .standard) w (.op (.const r33 6)) u8 u9 1 :=
    ExecWithin.const (hb 6 (by omega))
  have eu10 : ExecWithin w (.op (.bin .mul r32 r33 rDCap)) u9 u10 1 :=
    exec_bin_pb .mul r32 r33 rDCap u9 (6 * D_cap)
      (by simp [u9, Function.update_of_ne (finR_ne : rDCap ≠ r33),
            hu8_k rDCap (Or.inl qd), rDCap, hr_dc, D_cap, N1, N2, N3, BinOp.eval])
      (hb _ (by omega))
  have eu11 : ExecWithin w (.op (.bin .add r32 rPB r32)) u10 u11 1 :=
    exec_bin_pb .add r32 rPB r32 u10 sl.diagSeen
      (by simp [u10, u9, Function.update_of_ne (finR_ne : rPB ≠ r32),
            Function.update_of_ne (finR_ne : rPB ≠ r33), hu8_pb, BinOp.eval, hds.1])
      (hb _ (by omega))
  have eu12 : ExecWithin w (.op (.bin .add r32 r32 r26)) u11 u12 1 :=
    exec_bin_pb .add r32 r32 r26 u11 (sl.diagSeen + idx)
      (by simp [u11, u10, u9, Function.update_of_ne (finR_ne : r26 ≠ r32),
            Function.update_of_ne (finR_ne : r26 ≠ r33), hu8_26, BinOp.eval])
      (hb _ (by omega))
  obtain ⟨y, ey, hy_m, hy_33, hy_f⟩ :=
    exec_oddReadCode (w := w) r33 rOddStart r32 rTmp (finR_ne) u12
      (hb _ (by
        simp [u12, u11, u10, u9,
          Function.update_of_ne (finR_ne : rOddStart ≠ r32),
          Function.update_of_ne (finR_ne : rOddStart ≠ r33),
          hu8_k rOddStart (Or.inl qd), rOddStart, hr_os]
        omega))
  have eAll := eu0.seq (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (eu7.seq (eu8.seq
    (eu9.seq (eu10.seq (eu11.seq (eu12.seq ey))))))))))))
  refine ⟨y, eAll.mono (by decide), hy_m.trans hu8_m,
    (hy_f rPB (finR_ne) (finR_ne)).trans
      (by simp [u12, u11, u10, u9, Function.update_of_ne (finR_ne : rPB ≠ r32),
            Function.update_of_ne (finR_ne : rPB ≠ r33), hu8_pb]),
    (hy_f r28 (finR_ne) (finR_ne)).trans
      (by simp [u12, u11, u10, u9, Function.update_of_ne (finR_ne : r28 ≠ r32),
            Function.update_of_ne (finR_ne : r28 ≠ r33), hu8_28, t]),
    (hy_f r26 (finR_ne) (finR_ne)).trans
      (by simp [u12, u11, u10, u9, Function.update_of_ne (finR_ne : r26 ≠ r32),
            Function.update_of_ne (finR_ne : r26 ≠ r33), hu8_26]),
    (hy_f r32 (finR_ne) (finR_ne)).trans (by simp [u12]),
    by rw [hy_33]; simp [u12, u11, u10, u9, hu8_m,
         Function.update_of_ne (finR_ne : rOddStart ≠ r32),
         Function.update_of_ne (finR_ne : rOddStart ≠ r33),
         hu8_k rOddStart (Or.inl qd), rOddStart, hr_os],
    fun reg hK ↦ by
      have hn := hK_ne hK
      rw [hy_f reg hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2]
      simp [u12, u11, u10, u9, Function.update_of_ne hn.2.2.2.2.2.2.1,
        Function.update_of_ne hn.2.2.2.2.2.2.2.1, hu8_k reg hK]⟩

private def QuadSlotsRel (sl : QuadSlots) (D_cap : ℕ) : Prop :=
  sl.diagSeen = sl.prev1 + 6 * D_cap ∧ sl.diagShift = sl.diagSeen + D_cap ∧
  sl.diagB1 = sl.diagShift + D_cap ∧ sl.diagB2 = sl.diagB1 + D_cap ∧
  sl.diagB3 = sl.diagB2 + D_cap ∧ sl.active = sl.prev1 + 11 * D_cap ∧
  sl.sortScratch = sl.active + D_cap ∧ sl.sortScratch ≤ sl.totalSlots

private def QuadDiagOtherAgree (sl : QuadSlots) (oddStart D_cap idx : ℕ)
    (m1 m2 : ℕ → ℕ) : Prop :=
  ∀ idx' < D_cap, idx' ≠ idx →
    m1 (oddStart + 2 * (sl.diagSeen + idx')) = m2 (oddStart + 2 * (sl.diagSeen + idx')) ∧
    m1 (oddStart + 2 * (sl.diagShift + idx')) = m2 (oddStart + 2 * (sl.diagShift + idx')) ∧
    m1 (oddStart + 2 * (sl.diagB1 + idx')) = m2 (oddStart + 2 * (sl.diagB1 + idx')) ∧
    m1 (oddStart + 2 * (sl.diagB2 + idx')) = m2 (oddStart + 2 * (sl.diagB2 + idx')) ∧
    m1 (oddStart + 2 * (sl.diagB3 + idx')) = m2 (oddStart + 2 * (sl.diagB3 + idx'))

private lemma oddAddr_ne_same {oddStart a i j : ℕ} (h : i ≠ j) :
    oddStart + 2 * (a + i) ≠ oddStart + 2 * (a + j) :=
  fun he ↦ h (by omega)

private lemma oddAddr_ne_lt {oddStart a b i j D : ℕ} (hab : a + D ≤ b) (hi : i < D) :
    oddStart + 2 * (a + i) ≠ oddStart + 2 * (b + j) := by
  omega

private lemma quadDiag_block_le {sl : QuadSlots} {D_cap : ℕ} (h : QuadSlotsRel sl D_cap) :
    (sl.diagSeen + D_cap ≤ sl.diagShift ∧ sl.diagSeen + D_cap ≤ sl.diagB1 ∧
      sl.diagSeen + D_cap ≤ sl.diagB2 ∧ sl.diagSeen + D_cap ≤ sl.diagB3 ∧
      sl.diagSeen + D_cap ≤ sl.active) ∧
    (sl.diagShift + D_cap ≤ sl.diagB1 ∧ sl.diagShift + D_cap ≤ sl.diagB2 ∧
      sl.diagShift + D_cap ≤ sl.diagB3 ∧ sl.diagShift + D_cap ≤ sl.active) ∧
    (sl.diagB1 + D_cap ≤ sl.diagB2 ∧ sl.diagB1 + D_cap ≤ sl.diagB3 ∧
      sl.diagB1 + D_cap ≤ sl.active) ∧
    (sl.diagB2 + D_cap ≤ sl.diagB3 ∧ sl.diagB2 + D_cap ≤ sl.active) ∧
    sl.diagB3 + D_cap ≤ sl.active := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, _, _⟩
  omega

private lemma exec_quadNonLeafNewCode {F : ConstraintFamily} {k w oddStart : ℕ}
    (sl : QuadSlots) (N1 N2 N3 actLen : ℕ) (box : Box3) (u : Data (quadBankSize F k))
    (hb_lt : box.1 < N1 ∧ box.2.1 < N2 ∧ box.2.2 < N3)
    (hdiag_inv : QuadDiagTableInv N1 N2 N3 oddStart sl actLen u.mem)
    (hsl_rel : QuadSlotsRel sl (N2 * N3 + N1 * N3 + N1 * N2))
    (hnew : u.mem (oddStart + 2 * (sl.diagSeen + quadDiagIdx N1 N2 N3 box)) = 0)
    (hu_os : u.regs (qR 6) = oddStart) (hu_al : u.regs (qR 19) = actLen)
    (hu_dc : u.regs (qR 23) = N2 * N3 + N1 * N3 + N1 * N2)
    (hu_1 : u.regs (qR 24) = 1) (hu_pb : u.regs (qR 41) = sl.prev1)
    (hu_26 : u.regs (qR 26) = quadDiagIdx N1 N2 N3 box)
    (hu_28 : u.regs (qR 28) = boxShift box)
    (hu_32 : u.regs (qR 32) = sl.diagSeen + quadDiagIdx N1 N2 N3 box)
    (hu_i1 : u.regs (qR 35) = box.1) (hu_i2 : u.regs (qR 36) = box.2.1)
    (hu_i3 : u.regs (qR 37) = box.2.2)
    (hfit : Fits w (oddStart + 2 * sl.totalSlots + 40)) :
    let R := quadBankSize F k
    let idx := quadDiagIdx N1 N2 N3 box
    ∃ y : Data R,
      ExecWithin w (quadNonLeafNewCode F k) u y 28 ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl (actLen + 1) y.mem ∧
      y.regs (qR 19) = actLen + 1 ∧
      y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
      y.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift box ∧
      y.mem (oddStart + 2 * (sl.diagB1 + idx)) = box.1 ∧
      y.mem (oddStart + 2 * (sl.diagB2 + idx)) = box.2.1 ∧
      y.mem (oddStart + 2 * (sl.diagB3 + idx)) = box.2.2 ∧
      y.mem (oddStart + 2 * (sl.active + actLen)) = idx ∧
      QuadDiagOtherAgree sl oddStart (N2 * N3 + N1 * N3 + N1 * N2) idx y.mem u.mem ∧
      (∀ j < actLen,
        y.mem (oddStart + 2 * (sl.active + j)) = u.mem (oddStart + 2 * (sl.active + j))) ∧
      (∀ a, (∀ s, sl.diagSeen ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        y.mem a = u.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 19 → y.regs reg = u.regs reg := by
  intro R idx
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hidx_lt : idx < D_cap := quadDiagIdx_lt hb_lt
  have hact_lt : actLen < D_cap := by
    let f : Fin actLen → Fin D_cap :=
      fun j ↦ ⟨u.mem (oddStart + 2 * (sl.active + j.val)), hdiag_inv.active_lt j.val j.isLt⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      Fin.ext (hdiag_inv.active_inj j₁.val j₁.isLt j₂.val j₂.isLt (congrArg Fin.val h))
    have hsub : Finset.image f Finset.univ ⊆ Finset.univ.erase ⟨idx, hidx_lt⟩ := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
      have h1 : u.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 :=
        (hdiag_inv.seen_iff idx hidx_lt).1.mpr ⟨j.val, j.isLt, congrArg Fin.val heq⟩
      exact absurd (h1.symm.trans hnew) (by decide)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + 40, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hsl_dc : sl.diagShift = sl.diagSeen + D_cap ∧ sl.diagB1 = sl.diagShift + D_cap ∧
      sl.diagB2 = sl.diagB1 + D_cap ∧ sl.diagB3 = sl.diagB2 + D_cap ∧
      sl.diagB3 + D_cap ≤ sl.totalSlots :=
    ⟨hsl_rel.2.1, hsl_rel.2.2.1, hsl_rel.2.2.2.1, hsl_rel.2.2.2.2.1,
      by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega⟩
  obtain ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ :=
    quadDiag_block_le hsl_rel
  let rOddStart : Fin R := (qR 6); let rActLen : Fin R := (qR 19)
  let rDCap : Fin R := (qR 23); let rOne : Fin R := (qR 24)
  let r26 : Fin R := (qR 26); let r32 : Fin R := (qR 32)
  let r33 : Fin R := (qR 33); let rTmp : Fin R := (qR 34)
  let rPB : Fin R := (qR 41); let rSlot : Fin R := (qR 42)
  obtain ⟨v1, ev1, hv1_m, hv1_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart r32 rOne rTmp (finR_ne) (finR_ne)
      u (hb _ (by rw [hu_os, hu_32]; rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have hv1_mem : v1.mem = Function.update u.mem (oddStart + 2 * (sl.diagSeen + idx)) 1 := by
    rw [hv1_m, hu_os, hu_32, hu_1]
  obtain ⟨v2, ev2, hv2_sh, hv2_b1, hv2_b2, hv2_b3, hv2_mf, hv2_rf⟩ :=
    exec_writeDiagEntry (w := w) sl D_cap idx (boxShift box) box v1 hidx_lt hsl_dc
      ((hv1_f rOddStart (finR_ne)).trans hu_os) ((hv1_f rDCap (finR_ne)).trans hu_dc)
      ((hv1_f (qR 28) (finR_ne)).trans hu_28) ((hv1_f r32 (finR_ne)).trans hu_32)
      ((hv1_f (qR 35) (finR_ne)).trans hu_i1) ((hv1_f (qR 36) (finR_ne)).trans hu_i2)
      ((hv1_f (qR 37) (finR_ne)).trans hu_i3) (hb _ (by clear * -; omega))
  have hv2_k : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ rTmp → v2.regs reg = u.regs reg :=
    fun reg h42 h34 ↦ (hv2_rf reg h42 h34).trans (hv1_f reg h34)
  let v3 := v2.set r33 11; let v4 := v3.set rSlot (11 * D_cap)
  let v5 := v4.set rSlot sl.active; let v6 := v5.set rSlot (sl.active + actLen)
  have ev3 : ExecWithin (B := .standard) w (.op (.const r33 11)) v2 v3 1 :=
    ExecWithin.const (hb 11 (by clear * -; omega))
  have ev4 : ExecWithin w (.op (.bin .mul rSlot r33 rDCap)) v3 v4 1 :=
    exec_bin_pb .mul rSlot r33 rDCap v3 (11 * D_cap)
      (by simp [v3, Function.update_of_ne (finR_ne : rDCap ≠ r33),
            hv2_k rDCap (finR_ne) (finR_ne), rDCap, hu_dc, D_cap, BinOp.eval])
      (hb _ (by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have ev5 : ExecWithin w (.op (.bin .add rSlot rPB rSlot)) v4 v5 1 :=
    exec_bin_pb .add rSlot rPB rSlot v4 sl.active
      (by simp [v4, v3, Function.update_of_ne (finR_ne : rPB ≠ rSlot),
            Function.update_of_ne (finR_ne : rPB ≠ r33),
            hv2_k rPB (finR_ne) (finR_ne), rPB, hu_pb, D_cap, BinOp.eval, hsl_rel.2.2.2.2.2.1])
      (hb _ (by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have ev6 : ExecWithin w (.op (.bin .add rSlot rSlot rActLen)) v5 v6 1 :=
    exec_bin_pb .add rSlot rSlot rActLen v5 (sl.active + actLen)
      (by simp [v5, v4, v3, Function.update_of_ne (finR_ne : rActLen ≠ rSlot),
            Function.update_of_ne (finR_ne : rActLen ≠ r33),
            hv2_k rActLen (finR_ne) (finR_ne), rActLen, hu_al, BinOp.eval])
      (hb _ (by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  obtain ⟨v7, ev7, hv7_m, hv7_f⟩ :=
    exec_oddWriteCode (w := w) rOddStart rSlot r26 rTmp (finR_ne) (finR_ne) v6
      (hb _ (by
        simp [v6, v5, v4, v3, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
          Function.update_of_ne (finR_ne : rOddStart ≠ r33),
          hv2_k rOddStart (finR_ne) (finR_ne), rOddStart, hu_os]
        rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have hv7_mem : v7.mem = Function.update v2.mem (oddStart + 2 * (sl.active + actLen)) idx := by
    rw [hv7_m]; simp [v6, v5, v4, v3,
      Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      Function.update_of_ne (finR_ne : rOddStart ≠ r33),
      Function.update_of_ne (finR_ne : r26 ≠ rSlot),
      Function.update_of_ne (finR_ne : r26 ≠ r33),
      hv2_k rOddStart (finR_ne) (finR_ne), hv2_k r26 (finR_ne) (finR_ne),
      rOddStart, hu_os, r26, hu_26, idx]
  let y := v7.set rActLen (actLen + 1)
  have ev8 : ExecWithin w (.op (.bin .add rActLen rActLen rOne)) v7 y 1 :=
    exec_bin_pb .add rActLen rActLen rOne v7 (actLen + 1)
      (by rw [BinOp.eval, hv7_f rActLen (finR_ne), hv7_f rOne (finR_ne)]
          simp [v6, v5, v4, v3, Function.update_of_ne (finR_ne : rActLen ≠ rSlot),
            Function.update_of_ne (finR_ne : rActLen ≠ r33),
            Function.update_of_ne (finR_ne : rOne ≠ rSlot),
            Function.update_of_ne (finR_ne : rOne ≠ r33),
            hv2_k rActLen (finR_ne) (finR_ne), hv2_k rOne (finR_ne) (finR_ne),
            rActLen, hu_al, rOne, hu_1])
      (hb _ (by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have hy_mem_eq : y.mem = v7.mem := rfl
  have hy_other : ∀ a, a ≠ oddStart + 2 * (sl.diagSeen + idx) →
      a ≠ oddStart + 2 * (sl.diagShift + idx) → a ≠ oddStart + 2 * (sl.diagB1 + idx) →
      a ≠ oddStart + 2 * (sl.diagB2 + idx) → a ≠ oddStart + 2 * (sl.diagB3 + idx) →
      a ≠ oddStart + 2 * (sl.active + actLen) → y.mem a = u.mem a :=
    fun a h0 h1 h2 h3 h4 h5 ↦ by
      rw [hy_mem_eq, hv7_mem, Function.update_of_ne h5, hv2_mf a h1 h2 h3 h4, hv1_mem,
        Function.update_of_ne h0]
  have hy_seen_idx : y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 := by
    rw [hy_mem_eq, hv7_mem, Function.update_of_ne (oddAddr_ne_lt h05 hidx_lt),
      hv2_mf _ (oddAddr_ne_lt h01 hidx_lt) (oddAddr_ne_lt h02 hidx_lt)
        (oddAddr_ne_lt h03 hidx_lt) (oddAddr_ne_lt h04 hidx_lt), hv1_mem, Function.update_self]
  have hy_sh_idx : y.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift box := by
    rw [hy_mem_eq, hv7_mem, Function.update_of_ne (oddAddr_ne_lt h15 hidx_lt), hv2_sh]
  have hy_b1_idx : y.mem (oddStart + 2 * (sl.diagB1 + idx)) = box.1 := by
    rw [hy_mem_eq, hv7_mem, Function.update_of_ne (oddAddr_ne_lt h25 hidx_lt), hv2_b1]
  have hy_b2_idx : y.mem (oddStart + 2 * (sl.diagB2 + idx)) = box.2.1 := by
    rw [hy_mem_eq, hv7_mem, Function.update_of_ne (oddAddr_ne_lt h35 hidx_lt), hv2_b2]
  have hy_b3_idx : y.mem (oddStart + 2 * (sl.diagB3 + idx)) = box.2.2 := by
    rw [hy_mem_eq, hv7_mem, Function.update_of_ne (oddAddr_ne_lt h45 hidx_lt), hv2_b3]
  have hy_act_new : y.mem (oddStart + 2 * (sl.active + actLen)) = idx := by
    rw [hy_mem_eq, hv7_mem, Function.update_self]
  have hy_act_old : ∀ j < actLen,
      y.mem (oddStart + 2 * (sl.active + j)) = u.mem (oddStart + 2 * (sl.active + j)) :=
    fun _ hj ↦ hy_other _ (oddAddr_ne_lt h05 hidx_lt).symm (oddAddr_ne_lt h15 hidx_lt).symm
      (oddAddr_ne_lt h25 hidx_lt).symm (oddAddr_ne_lt h35 hidx_lt).symm
      (oddAddr_ne_lt h45 hidx_lt).symm (oddAddr_ne_same hj.ne)
  have hy_other_idx : QuadDiagOtherAgree sl oddStart D_cap idx y.mem u.mem :=
    fun _ hlt hne ↦
      ⟨hy_other _ (oddAddr_ne_same hne) (oddAddr_ne_lt h01 hlt) (oddAddr_ne_lt h02 hlt)
         (oddAddr_ne_lt h03 hlt) (oddAddr_ne_lt h04 hlt) (oddAddr_ne_lt h05 hlt),
       hy_other _ (oddAddr_ne_lt h01 hidx_lt).symm (oddAddr_ne_same hne) (oddAddr_ne_lt h12 hlt)
         (oddAddr_ne_lt h13 hlt) (oddAddr_ne_lt h14 hlt) (oddAddr_ne_lt h15 hlt),
       hy_other _ (oddAddr_ne_lt h02 hidx_lt).symm (oddAddr_ne_lt h12 hidx_lt).symm
         (oddAddr_ne_same hne) (oddAddr_ne_lt h23 hlt) (oddAddr_ne_lt h24 hlt)
         (oddAddr_ne_lt h25 hlt),
       hy_other _ (oddAddr_ne_lt h03 hidx_lt).symm (oddAddr_ne_lt h13 hidx_lt).symm
         (oddAddr_ne_lt h23 hidx_lt).symm (oddAddr_ne_same hne) (oddAddr_ne_lt h34 hlt)
         (oddAddr_ne_lt h35 hlt),
       hy_other _ (oddAddr_ne_lt h04 hidx_lt).symm (oddAddr_ne_lt h14 hidx_lt).symm
         (oddAddr_ne_lt h24 hidx_lt).symm (oddAddr_ne_lt h34 hidx_lt).symm
         (oddAddr_ne_same hne) (oddAddr_ne_lt h45 hlt)⟩
  have hy_inv : QuadDiagTableInv N1 N2 N3 oddStart sl (actLen + 1) y.mem := by
    refine ⟨by omega, fun j hj ↦ ?_, fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_, fun idx' hlt' ↦ ?_,
      fun idx' hlt' hs' ↦ ?_⟩
    · by_cases hja : j < actLen
      · rw [hy_act_old j hja]; exact hdiag_inv.active_lt j hja
      · have hj_eq : j = actLen := by omega
        subst hj_eq; rw [hy_act_new]; exact hidx_lt
    · by_cases h1 : j₁ < actLen <;> by_cases h2 : j₂ < actLen
      · rw [hy_act_old j₁ h1, hy_act_old j₂ h2] at hEq
        exact hdiag_inv.active_inj j₁ h1 j₂ h2 hEq
      · have he2 : j₂ = actLen := by omega
        subst he2; rw [hy_act_old j₁ h1, hy_act_new] at hEq
        exact absurd (((hdiag_inv.seen_iff idx hidx_lt).1.mpr ⟨j₁, h1, hEq⟩).symm.trans hnew)
          (by decide)
      · have he1 : j₁ = actLen := by omega
        subst he1; rw [hy_act_new, hy_act_old j₂ h2] at hEq
        exact absurd (((hdiag_inv.seen_iff idx hidx_lt).1.mpr ⟨j₂, h2, hEq.symm⟩).symm.trans hnew)
          (by decide)
      · omega
    · by_cases heq : idx' = idx
      · subst heq
        exact ⟨⟨fun _ ↦ ⟨actLen, Nat.lt_succ_self actLen, hy_act_new⟩, fun _ ↦ hy_seen_idx⟩,
          by rw [hy_seen_idx]⟩
      · rw [(hy_other_idx idx' hlt' heq).1]
        refine ⟨⟨fun h1 ↦ ?_, fun ⟨j, hj, hact⟩ ↦ ?_⟩, (hdiag_inv.seen_iff idx' hlt').2⟩
        · obtain ⟨j, hj, hact⟩ := (hdiag_inv.seen_iff idx' hlt').1.mp h1
          exact ⟨j, Nat.lt_succ_of_lt hj, (hy_act_old j hj).trans hact⟩
        · by_cases hja : j < actLen
          · rw [hy_act_old j hja] at hact
            exact (hdiag_inv.seen_iff idx' hlt').1.mpr ⟨j, hja, hact⟩
          · have hje : j = actLen := by omega
            subst hje; rw [hy_act_new] at hact; exact absurd hact.symm heq
    · by_cases heq : idx' = idx
      · subst heq; dsimp only; rw [hy_b1_idx, hy_b2_idx, hy_b3_idx, hy_sh_idx]
        exact ⟨hb_lt.1, hb_lt.2.1, hb_lt.2.2, rfl, rfl⟩
      · have ho := hy_other_idx idx' hlt' heq
        rw [ho.1] at hs'; dsimp only; rw [ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2]
        exact hdiag_inv.entry_sound idx' hlt' hs'
  have eNew : ExecWithin w (quadNonLeafNewCode F k) u y _ :=
    ev1.seq (ev2.seq (ev3.seq (ev4.seq (ev5.seq (ev6.seq (ev7.seq ev8))))))
  have hrng : sl.diagSeen + idx < sl.sortScratch ∧ sl.diagShift + idx < sl.sortScratch ∧
      sl.diagB1 + idx < sl.sortScratch ∧ sl.diagB2 + idx < sl.sortScratch ∧
      sl.diagB3 + idx < sl.sortScratch ∧ sl.active + actLen < sl.sortScratch ∧
      sl.diagSeen ≤ sl.diagShift ∧ sl.diagSeen ≤ sl.diagB1 ∧ sl.diagSeen ≤ sl.diagB2 ∧
      sl.diagSeen ≤ sl.diagB3 ∧ sl.diagSeen ≤ sl.active := by
    rcases hsl_rel with ⟨h_s, h_sh, h_b1, h_b2, h_b3, h_ac, h_ss, _⟩
    clear * - hidx_lt hact_lt h_s h_sh h_b1 h_b2 h_b3 h_ac h_ss; omega
  refine ⟨y, eNew.mono (by decide), hy_inv, by simp [y, rActLen], hy_seen_idx,
    hy_sh_idx, hy_b1_idx, hy_b2_idx, hy_b3_idx, hy_act_new, hy_other_idx, hy_act_old,
    fun a ha ↦ hy_other a (ha _ (Nat.le_add_right _ _) hrng.1)
      (ha _ (hrng.2.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.1)
      (ha _ (hrng.2.2.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.2.1)
      (ha _ (hrng.2.2.2.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.2.2.1)
      (ha _ (hrng.2.2.2.2.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.2.2.2.1)
      (ha _ (hrng.2.2.2.2.2.2.2.2.2.2.trans (Nat.le_add_right _ _)) hrng.2.2.2.2.2.1),
    fun reg hlt h19 ↦ by
      simp only [y, Data.set_regs, Function.update_of_ne (finR_ne h19 : reg ≠ rActLen)]
      rw [hv7_f reg finR_ne_w]
      simp only [v6, v5, v4, v3, Data.set_regs,
        Function.update_of_ne (finR_ne_w : reg ≠ rSlot),
        Function.update_of_ne (finR_ne_w : reg ≠ r33)]
      exact hv2_k reg finR_ne_w finR_ne_w⟩

private lemma exec_quadNonLeafOldCode {F : ConstraintFamily} {k w oddStart : ℕ}
    (sl : QuadSlots) (N1 N2 N3 actLen : ℕ) (box : Box3) (u : Data (quadBankSize F k))
    (hb_lt : box.1 < N1 ∧ box.2.1 < N2 ∧ box.2.2 < N3)
    (hdiag_inv : QuadDiagTableInv N1 N2 N3 oddStart sl actLen u.mem)
    (hsl_rel : QuadSlotsRel sl (N2 * N3 + N1 * N3 + N1 * N2))
    (hold : u.mem (oddStart + 2 * (sl.diagSeen + quadDiagIdx N1 N2 N3 box)) ≠ 0)
    (hu_os : u.regs (qR 6) = oddStart) (hu_al : u.regs (qR 19) = actLen)
    (hu_dc : u.regs (qR 23) = N2 * N3 + N1 * N3 + N1 * N2)
    (hu_28 : u.regs (qR 28) = boxShift box)
    (hu_32 : u.regs (qR 32) = sl.diagSeen + quadDiagIdx N1 N2 N3 box)
    (hu_i1 : u.regs (qR 35) = box.1) (hu_i2 : u.regs (qR 36) = box.2.1)
    (hu_i3 : u.regs (qR 37) = box.2.2)
    (hfit : Fits w (oddStart + 2 * sl.totalSlots + 40)) :
    let R := quadBankSize F k
    let idx := quadDiagIdx N1 N2 N3 box
    ∃ y : Data R,
      ExecWithin w (quadNonLeafOldCode F k) u y 22 ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl actLen y.mem ∧
      y.regs (qR 19) = actLen ∧
      y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
      y.mem (oddStart + 2 * (sl.diagShift + idx)) ≤ boxShift box ∧
      y.mem (oddStart + 2 * (sl.diagShift + idx)) ≤ u.mem (oddStart + 2 * (sl.diagShift + idx)) ∧
      (let bNew : Box3 := (y.mem (oddStart + 2 * (sl.diagB1 + idx)),
          y.mem (oddStart + 2 * (sl.diagB2 + idx)), y.mem (oddStart + 2 * (sl.diagB3 + idx)));
        bNew = box ∨ bNew = (u.mem (oddStart + 2 * (sl.diagB1 + idx)),
          u.mem (oddStart + 2 * (sl.diagB2 + idx)), u.mem (oddStart + 2 * (sl.diagB3 + idx)))) ∧
      QuadDiagOtherAgree sl oddStart (N2 * N3 + N1 * N3 + N1 * N2) idx y.mem u.mem ∧
      (∀ j < actLen,
        y.mem (oddStart + 2 * (sl.active + j)) = u.mem (oddStart + 2 * (sl.active + j))) ∧
      (∀ a, (∀ s, sl.diagSeen ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        y.mem a = u.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 19 → y.regs reg = u.regs reg := by
  intro R idx
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hidx_lt : idx < D_cap := quadDiagIdx_lt hb_lt
  have hseen1 : u.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 := by
    have hle := (hdiag_inv.seen_iff idx hidx_lt).2
    dsimp only [idx] at hle ⊢; clear * - hle hold; omega
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + 40, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hsl_dc : sl.diagShift = sl.diagSeen + D_cap ∧ sl.diagB1 = sl.diagShift + D_cap ∧
      sl.diagB2 = sl.diagB1 + D_cap ∧ sl.diagB3 = sl.diagB2 + D_cap ∧
      sl.diagB3 + D_cap ≤ sl.totalSlots :=
    ⟨hsl_rel.2.1, hsl_rel.2.2.1, hsl_rel.2.2.2.1, hsl_rel.2.2.2.2.1,
      by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega⟩
  obtain ⟨⟨h01, h02, h03, h04, _⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ :=
    quadDiag_block_le hsl_rel
  let rOddStart : Fin R := (qR 6); let rActLen : Fin R := (qR 19)
  let rDCap : Fin R := (qR 23); let r28 : Fin R := (qR 28)
  let r32 : Fin R := (qR 32); let r33 : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34); let rSlot : Fin R := (qR 42)
  let v1 := u.set rSlot (sl.diagShift + idx)
  have ev1 : ExecWithin w (.op (.bin .add rSlot r32 rDCap)) u v1 1 :=
    exec_bin_pb .add rSlot r32 rDCap u (sl.diagShift + idx)
      (by rw [BinOp.eval, hu_32, hu_dc, hsl_rel.2.1]; dsimp only [D_cap, idx]; omega)
      (hb _ (by rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  obtain ⟨v2, ev2, hv2_m, hv2_33, hv2_f⟩ :=
    exec_oddReadCode (w := w) r33 rOddStart rSlot rTmp (finR_ne) v1
      (hb _ (by
        simp [v1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), rOddStart, hu_os]
        rcases hsl_rel with ⟨_, _, _, _, _, _, _, _⟩; omega))
  have hv2_sh_val : v2.regs r33 = u.mem (oddStart + 2 * (sl.diagShift + idx)) := by
    rw [hv2_33]; simp [v1, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot), rOddStart, hu_os]
  have hv2_k : ∀ reg : Fin R, reg ≠ rSlot → reg ≠ r33 → reg ≠ rTmp → v2.regs reg = u.regs reg :=
    fun reg h42 h33 h34 ↦ (hv2_f reg h33 h34).trans (by simp [v1, Function.update_of_ne h42])
  by_cases hlt_sh : boxShift box < u.mem (oddStart + 2 * (sl.diagShift + idx))
  · have hcLt : Cond.Holds (.lt r28 r33) v2 := by
      rw [Cond.holds_lt, hv2_k r28 (finR_ne) (finR_ne) (finR_ne), hu_28, hv2_sh_val]; exact hlt_sh
    obtain ⟨y, ey, hy_sh, hy_b1, hy_b2, hy_b3, hy_mf, hy_rf⟩ :=
      exec_writeDiagEntry (w := w) sl D_cap idx (boxShift box) box v2 hidx_lt hsl_dc
        ((hv2_k rOddStart (finR_ne) (finR_ne) (finR_ne)).trans hu_os)
        ((hv2_k rDCap (finR_ne) (finR_ne) (finR_ne)).trans hu_dc)
        ((hv2_k r28 (finR_ne) (finR_ne) (finR_ne)).trans hu_28)
        ((hv2_k r32 (finR_ne) (finR_ne) (finR_ne)).trans hu_32)
        ((hv2_k (qR 35) (finR_ne) (finR_ne) (finR_ne)).trans hu_i1)
        ((hv2_k (qR 36) (finR_ne) (finR_ne) (finR_ne)).trans hu_i2)
        ((hv2_k (qR 37) (finR_ne) (finR_ne) (finR_ne)).trans hu_i3) (hb _ (by clear * -; omega))
    have hy_other : ∀ a, a ≠ oddStart + 2 * (sl.diagShift + idx) →
        a ≠ oddStart + 2 * (sl.diagB1 + idx) → a ≠ oddStart + 2 * (sl.diagB2 + idx) →
        a ≠ oddStart + 2 * (sl.diagB3 + idx) → y.mem a = u.mem a :=
      fun a h1 h2 h3 h4 ↦ (hy_mf a h1 h2 h3 h4).trans (congrFun hv2_m a)
    have hy_act_old : ∀ j < actLen,
        y.mem (oddStart + 2 * (sl.active + j)) = u.mem (oddStart + 2 * (sl.active + j)) :=
      fun _ _ ↦ hy_other _ (oddAddr_ne_lt h15 hidx_lt).symm (oddAddr_ne_lt h25 hidx_lt).symm
        (oddAddr_ne_lt h35 hidx_lt).symm (oddAddr_ne_lt h45 hidx_lt).symm
    have hy_seen_all : ∀ idx' < D_cap,
        y.mem (oddStart + 2 * (sl.diagSeen + idx')) =
          u.mem (oddStart + 2 * (sl.diagSeen + idx')) :=
      fun _ hlt' ↦ hy_other _ (oddAddr_ne_lt h01 hlt') (oddAddr_ne_lt h02 hlt')
        (oddAddr_ne_lt h03 hlt') (oddAddr_ne_lt h04 hlt')
    have hy_other_idx : QuadDiagOtherAgree sl oddStart D_cap idx y.mem u.mem :=
      fun idx' hlt' hne ↦
        ⟨hy_seen_all idx' hlt',
         hy_other _ (oddAddr_ne_same hne) (oddAddr_ne_lt h12 hlt') (oddAddr_ne_lt h13 hlt')
           (oddAddr_ne_lt h14 hlt'),
         hy_other _ (oddAddr_ne_lt h12 hidx_lt).symm (oddAddr_ne_same hne)
           (oddAddr_ne_lt h23 hlt') (oddAddr_ne_lt h24 hlt'),
         hy_other _ (oddAddr_ne_lt h13 hidx_lt).symm (oddAddr_ne_lt h23 hidx_lt).symm
           (oddAddr_ne_same hne) (oddAddr_ne_lt h34 hlt'),
         hy_other _ (oddAddr_ne_lt h14 hidx_lt).symm (oddAddr_ne_lt h24 hidx_lt).symm
           (oddAddr_ne_lt h34 hidx_lt).symm (oddAddr_ne_same hne)⟩
    have hy_inv : QuadDiagTableInv N1 N2 N3 oddStart sl actLen y.mem := by
      refine ⟨hdiag_inv.actLen_le, fun j hj ↦ by
          rw [hy_act_old j hj]; exact hdiag_inv.active_lt j hj,
        fun j₁ hj₁ j₂ hj₂ hEq ↦ by
          rw [hy_act_old j₁ hj₁, hy_act_old j₂ hj₂] at hEq
          exact hdiag_inv.active_inj j₁ hj₁ j₂ hj₂ hEq,
        fun idx' hlt' ↦ by
          rw [hy_seen_all idx' hlt']
          refine ⟨⟨fun h1 ↦ ?_, fun ⟨j, hj, hact⟩ ↦ ?_⟩, (hdiag_inv.seen_iff idx' hlt').2⟩
          · obtain ⟨j, hj, hact⟩ := (hdiag_inv.seen_iff idx' hlt').1.mp h1
            exact ⟨j, hj, (hy_act_old j hj).trans hact⟩
          · rw [hy_act_old j hj] at hact; exact (hdiag_inv.seen_iff idx' hlt').1.mpr ⟨j, hj, hact⟩,
        fun idx' hlt' hs' ↦ by
          by_cases heq : idx' = idx
          · subst heq; dsimp only; rw [hy_b1, hy_b2, hy_b3, hy_sh]
            exact ⟨hb_lt.1, hb_lt.2.1, hb_lt.2.2, rfl, rfl⟩
          · have ho := hy_other_idx idx' hlt' heq
            rw [ho.1] at hs'; dsimp only; rw [ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2]
            exact hdiag_inv.entry_sound idx' hlt' hs'⟩
    have eOld : ExecWithin w (quadNonLeafOldCode F k) u y _ :=
      ev1.seq (ev2.seq (alg_branch_pos hcLt ey))
    have hrng : sl.diagShift + idx < sl.sortScratch ∧ sl.diagB1 + idx < sl.sortScratch ∧
        sl.diagB2 + idx < sl.sortScratch ∧ sl.diagB3 + idx < sl.sortScratch ∧
        sl.diagSeen ≤ sl.diagShift ∧ sl.diagSeen ≤ sl.diagB1 ∧ sl.diagSeen ≤ sl.diagB2 ∧
        sl.diagSeen ≤ sl.diagB3 := by
      rcases hsl_rel with ⟨h_s, h_sh, h_b1, h_b2, h_b3, h_ac, h_ss, _⟩
      clear * - hidx_lt h_s h_sh h_b1 h_b2 h_b3 h_ac h_ss; omega
    refine ⟨y, eOld.mono (by decide), hy_inv,
      by rw [hy_rf rActLen finR_ne finR_ne, hv2_k rActLen finR_ne finR_ne finR_ne, hu_al],
      (hy_seen_all idx hidx_lt).trans hseen1, hy_sh.le, hy_sh ▸ hlt_sh.le,
      Or.inl (by rw [hy_b1, hy_b2, hy_b3]), hy_other_idx, hy_act_old,
      fun a ha ↦ hy_other a (ha _ (hrng.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.1)
        (ha _ (hrng.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.1)
        (ha _ (hrng.2.2.2.2.2.2.1.trans (Nat.le_add_right _ _)) hrng.2.2.1)
        (ha _ (hrng.2.2.2.2.2.2.2.trans (Nat.le_add_right _ _)) hrng.2.2.2.1),
      fun reg hlt _ ↦ by
        rw [hy_rf reg finR_ne_w finR_ne_w, hv2_k reg finR_ne_w finR_ne_w finR_ne_w]⟩
  · have hcLt : ¬Cond.Holds (.lt r28 r33) v2 := by
      rw [Cond.holds_lt, hv2_k r28 finR_ne finR_ne finR_ne, hu_28, hv2_sh_val]; exact hlt_sh
    let y := v2.set rTmp (v2.regs rTmp)
    have eOld : ExecWithin w (quadNonLeafOldCode F k) u y _ :=
      ev1.seq (ev2.seq (alg_branch_neg hcLt ExecWithin.copy))
    refine ⟨y, eOld.mono (by decide), hv2_m.symm ▸ hdiag_inv,
      by simp [y, Function.update_of_ne (finR_ne : rActLen ≠ rTmp),
           hv2_k rActLen finR_ne finR_ne finR_ne, rActLen, hu_al],
      by rw [show y.mem = u.mem from hv2_m]; exact hseen1,
      by rw [show y.mem = u.mem from hv2_m]; exact Nat.le_of_not_lt hlt_sh,
      by rw [show y.mem = u.mem from hv2_m], Or.inr (by simp only [show y.mem = u.mem from hv2_m]),
      fun _ _ _ ↦ by rw [show y.mem = u.mem from hv2_m]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ ↦ by rw [show y.mem = u.mem from hv2_m],
      fun _ _ ↦ by rw [show y.mem = u.mem from hv2_m],
      fun reg hlt _ ↦ by
        simp only [y, Data.set_regs, Function.update_of_ne (finR_ne_w : reg ≠ rTmp)]
        exact hv2_k reg finR_ne_w finR_ne_w finR_ne_w⟩

/-- Execution certificate for `quadRecordHitCode` in the non-leaf hit case (`rHit = 1`,
`curD + 1 < D`): updates the diagonal-dominance table in `[sl.diagSeen, sl.sortScratch)` with child
box `box`, preserving `QuadDiagTableInv`, monotonicity of `diagShift`, box provenance, all even
memory, all odd memory outside `[sl.diagSeen, sl.sortScratch)`, and all registers `0..25` except
possibly `rActLen` (`19`). -/
theorem exec_quadRecordHitCode_nonLeaf {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (curD actLen : ℕ) (box : Box3)
    (hnonLeaf : curD + 1 < D)
    (hb_lt : box.1 < P ^ quadA1 k ∧ box.2.1 < P ^ quadA2 k ∧ box.2.2 < P ^ quadA3 k)
    (hdiag_inv : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
      (mkQuadSlots Φ.n Φ.constraints.length P k) actLen x.mem)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_d : x.regs (qR 9) = D) (hr_cd : x.regs (qR 10) = curD)
    (hr_al : x.regs (qR 19) = actLen)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hr_i1 : x.regs (qR 35) = box.1) (hr_i2 : x.regs (qR 36) = box.2.1)
    (hr_i3 : x.regs (qR 37) = box.2.2)
    (hr_hit : x.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = 1)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      D + 40)) :
    let R := quadBankSize F k
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let idx := quadDiagIdx N1 N2 N3 box
    let isNew := x.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0
    let actLen' := if isNew then actLen + 1 else actLen
    ∃ y : Data R,
      ExecWithin w (quadRecordHitCode F k) x y 75 ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl actLen' y.mem ∧
      y.regs (qR 19) = actLen' ∧
      y.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
      y.mem (oddStart + 2 * (sl.diagShift + idx)) ≤ boxShift box ∧
      (¬isNew → y.mem (oddStart + 2 * (sl.diagShift + idx)) ≤
        x.mem (oddStart + 2 * (sl.diagShift + idx))) ∧
      (let bNew : Box3 := (y.mem (oddStart + 2 * (sl.diagB1 + idx)),
          y.mem (oddStart + 2 * (sl.diagB2 + idx)), y.mem (oddStart + 2 * (sl.diagB3 + idx)));
        bNew = box ∨
          (¬isNew ∧ bNew = (x.mem (oddStart + 2 * (sl.diagB1 + idx)),
            x.mem (oddStart + 2 * (sl.diagB2 + idx)),
            x.mem (oddStart + 2 * (sl.diagB3 + idx))))) ∧
      (isNew → y.mem (oddStart + 2 * (sl.active + actLen)) = idx) ∧
      (∀ idx' < N2 * N3 + N1 * N3 + N1 * N2, idx' ≠ idx →
        y.mem (oddStart + 2 * (sl.diagSeen + idx')) = x.mem (oddStart + 2 * (sl.diagSeen + idx')) ∧
        y.mem (oddStart + 2 * (sl.diagShift + idx')) =
          x.mem (oddStart + 2 * (sl.diagShift + idx')) ∧
        y.mem (oddStart + 2 * (sl.diagB1 + idx')) = x.mem (oddStart + 2 * (sl.diagB1 + idx')) ∧
        y.mem (oddStart + 2 * (sl.diagB2 + idx')) = x.mem (oddStart + 2 * (sl.diagB2 + idx')) ∧
        y.mem (oddStart + 2 * (sl.diagB3 + idx')) = x.mem (oddStart + 2 * (sl.diagB3 + idx'))) ∧
      (∀ j < actLen,
        y.mem (oddStart + 2 * (sl.active + j)) = x.mem (oddStart + 2 * (sl.active + j))) ∧
      (∀ a, (∀ s, sl.diagSeen ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        y.mem a = x.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 19 → y.regs reg = x.regs reg := by
  intro R N1 N2 N3 sl idx isNew actLen'
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hsl_rel : QuadSlotsRel sl D_cap := by
    simp only [QuadSlotsRel, sl, D_cap, N1, N2, N3, mkQuadSlots_prev1,
      mkQuadSlots_diagSeen, mkQuadSlots_diagShift, mkQuadSlots_diagB1,
      mkQuadSlots_diagB2, mkQuadSlots_diagB3, mkQuadSlots_active, mkQuadSlots_sortScratch,
      mkQuadSlots_totalSlots]
    refine ⟨by omega, trivial, by omega, trivial, by omega, by omega, trivial, by omega⟩
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + D + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rD : Fin R := (qR 9); let rCurD : Fin R := (qR 10)
  let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
  let r26 : Fin R := (qR 26); let r33 : Fin R := (qR 33)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  have hcHit : Cond.Holds (.eq rHit rOne) x := by rw [Cond.holds_eq, hr_hit, hr_1]
  let p0 := x.set r26 (curD + 1)
  have hp0 : ∀ reg : Fin R, reg ≠ r26 → p0.regs reg = x.regs reg :=
    fun _ h ↦ Function.update_of_ne h _ _
  have ep0 : ExecWithin w (.op (.bin .add r26 rCurD rOne)) x p0 1 :=
    exec_bin_pb .add r26 rCurD rOne x (curD + 1) (by rw [BinOp.eval, hr_cd, hr_1]) (hb _ (by omega))
  have hcNL : ¬Cond.Holds (.eq r26 rD) p0 := by
    rw [Cond.holds_eq, hp0 rD finR_ne, hr_d]; simp [p0]; omega
  obtain ⟨u, eu, hu_m, hu_pb, hu_28, hu_26, hu_32, hu_33, hu_k⟩ :=
    exec_computeDiagIdx (w := w) (oddStart := oddStart) Φ.n Φ.constraints.length P box p0 hb_lt
      ((hp0 _ finR_ne).trans hr_n) ((hp0 _ finR_ne).trans hr_os) ((hp0 _ finR_ne).trans hr_n1)
      ((hp0 _ finR_ne).trans hr_n2) ((hp0 _ finR_ne).trans hr_n3) ((hp0 _ finR_ne).trans hr_dc)
      ((hp0 _ finR_ne).trans hr_1) ((hp0 _ finR_ne).trans hr_0) ((hp0 _ finR_ne).trans hr_i1)
      ((hp0 _ finR_ne).trans hr_i2) ((hp0 _ finR_ne).trans hr_i3) (hb _ (by dsimp only [sl]; omega))
  have hu_m' : u.mem = x.mem := hu_m
  have hu_lt26 : ∀ reg : Fin R, reg.val < 26 → u.regs reg = x.regs reg := fun reg hlt ↦
    (hu_k reg (Or.inl hlt)).trans (hp0 reg finR_ne_w)
  have hu_i : u.regs (qR 35) = box.1 ∧ u.regs (qR 36) = box.2.1 ∧ u.regs (qR 37) = box.2.2 :=
    ⟨(hu_k _ (Or.inr qd)).trans ((hp0 _ finR_ne).trans hr_i1),
     (hu_k _ (Or.inr qd)).trans ((hp0 _ finR_ne).trans hr_i2),
     (hu_k _ (Or.inr qd)).trans ((hp0 _ finR_ne).trans hr_i3)⟩
  by_cases hnew : isNew
  · have hcZ : Cond.Holds (.eq r33 rZero) u := by
      rw [Cond.holds_eq, hu_33, hu_lt26 rZero qd, hr_0]; exact hnew
    obtain ⟨y, ey, hy_inv, hy_al, hy_seen, hy_sh, hy_b1, hy_b2, hy_b3, hy_act, hy_oi, hy_ao,
      hy_out, hy_rf⟩ := exec_quadNonLeafNewCode sl N1 N2 N3 actLen box u hb_lt
        (hu_m'.symm ▸ hdiag_inv) hsl_rel (hu_m'.symm ▸ hnew) ((hu_lt26 (qR 6) qd).trans hr_os)
        ((hu_lt26 (qR 19) qd).trans hr_al) ((hu_lt26 (qR 23) qd).trans hr_dc)
        ((hu_lt26 (qR 24) qd).trans hr_1) hu_pb hu_26 hu_28 hu_32 hu_i.1 hu_i.2.1 hu_i.2.2
        (hb _ (by omega))
    have hal : actLen' = actLen + 1 := ite_eq_left hnew
    exact ⟨y, (alg_branch_pos hcHit (ep0.seq (alg_branch_neg hcNL
        (eu.seq (alg_branch_pos hcZ ey))))).mono (by decide),
      hal ▸ hy_inv, hy_al.trans hal.symm, hy_seen, hy_sh.le,
      fun hn ↦ absurd hnew hn, Or.inl (by rw [hy_b1, hy_b2, hy_b3]), fun _ ↦ hy_act,
      fun idx' hlt' hne ↦ by simpa only [hu_m'] using hy_oi idx' hlt' hne,
      fun j hj ↦ by simpa only [hu_m'] using hy_ao j hj,
      fun a ha ↦ (hy_out a ha).trans (congrFun hu_m' a),
      fun reg hlt h19 ↦ (hy_rf reg hlt h19).trans (hu_lt26 reg hlt)⟩
  · have hcZ : ¬Cond.Holds (.eq r33 rZero) u := by
      rw [Cond.holds_eq, hu_33, hu_lt26 rZero qd, hr_0]; exact hnew
    obtain ⟨y, ey, hy_inv, hy_al, hy_seen, hy_sh1, hy_sh2, hy_box, hy_oi, hy_ao, hy_out, hy_rf⟩ :=
      exec_quadNonLeafOldCode sl N1 N2 N3 actLen box u hb_lt (hu_m'.symm ▸ hdiag_inv) hsl_rel
        (hu_m'.symm ▸ hnew) ((hu_lt26 (qR 6) qd).trans hr_os) ((hu_lt26 (qR 19) qd).trans hr_al)
        ((hu_lt26 (qR 23) qd).trans hr_dc) hu_28 hu_32 hu_i.1 hu_i.2.1 hu_i.2.2 (hb _ (by omega))
    have hal : actLen' = actLen := ite_eq_right hnew
    exact ⟨y, (alg_branch_pos hcHit (ep0.seq (alg_branch_neg hcNL
        (eu.seq (alg_branch_neg hcZ ey))))).mono (by decide),
      hal ▸ hy_inv, hy_al.trans hal.symm, hy_seen, hy_sh1,
      fun _ ↦ hu_m' ▸ hy_sh2, hy_box.elim Or.inl fun h ↦ Or.inr ⟨hnew, hu_m' ▸ h⟩,
      fun hn ↦ absurd hn hnew,
      fun idx' hlt' hne ↦ by simpa only [hu_m'] using hy_oi idx' hlt' hne,
      fun j hj ↦ by simpa only [hu_m'] using hy_ao j hj,
      fun a ha ↦ (hy_out a ha).trans (congrFun hu_m' a),
      fun reg hlt h19 ↦ (hy_rf reg hlt h19).trans (hu_lt26 reg hlt)⟩

end Papers.arxiv_2505_17314

end
