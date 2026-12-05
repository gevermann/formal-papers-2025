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

public import Papers.arxiv_2505_17314.CSPAlgQuadSort
public import Papers.arxiv_2505_17314.CSPAlgQuadInitA

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `initCode` Phases B & C and Complete Entrypoint for Theorem 4.3(2)

Certifies `quadInitPhaseBCode`, `quadInitPhaseCCode`, and the complete `quadInitCode0`
(`exec_quadInitCode0_lt` and `exec_quadInitCode0_ge`) on `quadBankSize F k` registers under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop} (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_q {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

private lemma exec_load_q {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  simpa only [hv] using (ExecWithin.load : ExecWithin (B := .standard) w (.op (.load d a)) x _ 1)

private lemma exec_copy_q {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.regs a = v) :
    ExecWithin (B := .standard) w (.op (.copy d a)) x (x.set d v) 1 := by
  simpa only [hv] using (ExecWithin.copy : ExecWithin (B := .standard) w (.op (.copy d a)) x _ 1)


/-! ### 3. Factored `initCode` Phases (`quadInitPhaseA`, `quadInitPhaseB`, `quadInitPhaseC`) -/

/-- Set registers `35..40` (`slCode, slVal, slNW, slRaw, slCnt, slPos`) from `(rCurCode=29,
rNr=33, rCurScr=30)` for exponent `a`. -/
def quadPrepSortRegsCode (F : ConstraintFamily) (k a : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rM : Fin R := qR 5; let rOne : Fin R := qR 24; let rCurCode : Fin R := qR 29
  let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31; let rNr : Fin R := qR 33
  let r35 : Fin R := qR 35; let r36 : Fin R := qR 36; let r37 : Fin R := qR 37
  let r38 : Fin R := qR 38; let r39 : Fin R := qR 39; let r40 : Fin R := qR 40
  .seq (.op (.const rCurB ((a + a * a) * 32))) <|
  .seq (.op (.bin .mul rCurB rCurB rM)) <|
  .seq (.op (.bin .add rCurB rCurB rOne)) <|
  .seq (.op (.bin .add rCurB rCurB rOne)) <|
  .seq (.op (.copy r35 rCurCode)) <|
  .seq (.op (.bin .add r36 r35 rNr)) <|
  .seq (.op (.bin .add r37 r36 rNr)) <|
  .seq (.op (.copy r38 rCurScr)) <|
  .seq (.op (.bin .add r39 r38 rNr)) <|
  .op (.bin .add r40 r39 rCurB)

private lemma exec_quadPrepSortRegsCode {F : ConstraintFamily} {k a w : ℕ}
    (m curCode curScr nr : ℕ) (x : Data (quadBankSize F k))
    (hr_m : x.regs (qR 5) =
      m) (hr_1 : x.regs (qR 24) = 1)
    (hr_cc : x.regs (qR 29) =
      curCode) (hr_cs : x.regs (qR 30) = curScr)
    (hr_nr : x.regs (qR 33) = nr)
    (hfit : Fits w (curCode + 2 * nr + curScr + (a + a * a) * 32 * m + (a + a * a) * 32 + 10)) :
    let R := quadBankSize F k
    let B := 2 * quadNodeShift m a + 2
    ∃ y : Data R,
      ExecWithin w (quadPrepSortRegsCode F k a) x y 10 ∧
      y.mem = x.mem ∧
      y.regs (qR 35) = curCode ∧
        y.regs (qR 36) = curCode + nr ∧
      y.regs (qR 37) = curCode + 2 * nr ∧
        y.regs (qR 38) = curScr ∧
      y.regs (qR 39) = curScr + nr ∧
        y.regs (qR 40) = curScr + nr + B ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R B
  have hB_eq : B = (a + a * a) * 32 * m + 2 := by dsimp [B]; rw [quadNodeShift_eq]; ring
  have hb : ∀ v ≤ curCode + 2 * nr + curScr + (a + a * a) * 32 * m + (a + a * a) * 32 + 10,
      Fits w v := fun _ hv ↦ hfit.of_le hv
  let rM : Fin R := qR 5; let rOne : Fin R := qR 24; let rCurCode : Fin R := qR 29
  let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31; let rNr : Fin R := qR 33
  let r35 : Fin R := qR 35; let r36 : Fin R := qR 36; let r37 : Fin R := qR 37
  let r38 : Fin R := qR 38; let r39 : Fin R := qR 39; let r40 : Fin R := qR 40
  let u1 := x.set rCurB ((a + a * a) * 32)
  let u2 := u1.set rCurB ((a + a * a) * 32 * m)
  let u3 := u2.set rCurB ((a + a * a) * 32 * m + 1)
  let u4 := u3.set rCurB B; let u5 := u4.set r35 curCode
  let u6 := u5.set r36 (curCode + nr); let u7 := u6.set r37 (curCode + 2 * nr)
  let u8 := u7.set r38 curScr; let u9 := u8.set r39 (curScr + nr)
  let y := u9.set r40 (curScr + nr + B)
  have e1 : ExecWithin (B := .standard) w (.op (.const rCurB ((a + a * a) * 32))) x u1 1 :=
    ExecWithin.const (hb _ (by omega))
  have e2 : ExecWithin w (.op (.bin .mul rCurB rCurB rM)) u1 u2 1 :=
    exec_bin_q .mul rCurB rCurB rM u1 ((a + a * a) * 32 * m)
      (by simp [u1, rCurB, rM, Fin.ext_iff, hr_m, BinOp.eval])
      (hb _ (by omega))
  have e3 : ExecWithin w (.op (.bin .add rCurB rCurB rOne)) u2 u3 1 :=
    exec_bin_q .add rCurB rCurB rOne u2 ((a + a * a) * 32 * m + 1)
      (by simp [u2, u1, rCurB, rOne, Fin.ext_iff, hr_1, BinOp.eval])
      (hb _ (by omega))
  have e4 : ExecWithin w (.op (.bin .add rCurB rCurB rOne)) u3 u4 1 :=
    exec_bin_q .add rCurB rCurB rOne u3 B
      (by simp [u3, u2, u1, rCurB, rOne, Fin.ext_iff, hr_1, BinOp.eval,
            hB_eq])
      (hb _ (by omega))
  have e5 : ExecWithin (B := .standard) w (.op (.copy r35 rCurCode)) u4 u5 1 :=
    exec_copy_q r35 rCurCode u4 curCode
      (by simp [u4, u3, u2, u1, rCurCode, rCurB, Fin.ext_iff, hr_cc])
  have e6 : ExecWithin w (.op (.bin .add r36 r35 rNr)) u5 u6 1 :=
    exec_bin_q .add r36 r35 rNr u5 (curCode + nr)
      (by simp [u5, u4, u3, u2, u1, r35, rNr, rCurB, Fin.ext_iff, hr_nr,
            BinOp.eval])
      (hb _ (by omega))
  have e7 : ExecWithin w (.op (.bin .add r37 r36 rNr)) u6 u7 1 :=
    exec_bin_q .add r37 r36 rNr u6 (curCode + 2 * nr)
      (by simp [u6, u5, u4, u3, u2, u1, r36, r35, rNr, rCurB, Fin.ext_iff,
            hr_nr, BinOp.eval]; omega)
      (hb _ (by omega))
  have e8 : ExecWithin (B := .standard) w (.op (.copy r38 rCurScr)) u7 u8 1 :=
    exec_copy_q r38 rCurScr u7 curScr
      (by simp [u7, u6, u5, u4, u3, u2, u1, rCurScr, r37, r36, r35, rCurB, Fin.ext_iff, hr_cs])
  have e9 : ExecWithin w (.op (.bin .add r39 r38 rNr)) u8 u9 1 :=
    exec_bin_q .add r39 r38 rNr u8 (curScr + nr)
      (by simp [u8, u7, u6, u5, u4, u3, u2, u1, r38, r37, r36, r35, rNr, rCurB, Fin.ext_iff, hr_nr,
        BinOp.eval])
      (hb _ (by omega))
  have e10 : ExecWithin w (.op (.bin .add r40 r39 rCurB)) u9 y 1 :=
    exec_bin_q .add r40 r39 rCurB u9 (curScr + nr + B)
      (by simp [u9, u8, u7, u6, u5, u4, r39, r38, r37, r36, r35, rCurB, Fin.ext_iff, BinOp.eval])
      (hb _ (by omega))
  refine ⟨y, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10)))))))),
    rfl,
    by simp [y, u9, u8, u7, u6, u5, r35, r36, r37, r38, r39, r40, Fin.ext_iff],
    by simp [y, u9, u8, u7, u6, r36, r37, r38, r39, r40, Fin.ext_iff],
    by simp [y, u9, u8, u7, r37, r38, r39, r40, Fin.ext_iff],
    by simp [y, u9, u8, r38, r39, r40, Fin.ext_iff],
    by simp [y, u9, r39, r40, Fin.ext_iff], by simp [y, r40],
    fun reg hlt ↦ by
      simp only [y, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.set_regs,
        Function.update_apply, Fin.ext_iff]
      have : reg.val ≠ 40 ∧ reg.val ≠ 39 ∧ reg.val ≠ 38 ∧ reg.val ≠ 37 ∧ reg.val ≠ 36 ∧
          reg.val ≠ 35 ∧ reg.val ≠ 31 := by omega
      simp [r40, r39, r38, r37, r36, r35, rCurB, this]⟩

/-- Helper computing `rLen = (n + 1)^2`, `rBase = sl.prev1`, `rCurScr = sl.sortScratch` from
persistent registers `rN, rN1, rN2, rN3, rDCap, rOne`. -/
def quadSetBaseScrCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rN : Fin R := qR 4; let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21
  let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23; let rOne : Fin R := qR 24
  let rBase : Fin R := qR 27; let rLen : Fin R := qR 28; let rCurScr : Fin R := qR 30
  let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
  .seq (.op (.bin .add rLen rN rOne)) <|
  .seq (.op (.bin .mul rLen rLen rLen)) <|
  .seq (.op (.bin .add rBase rLen rLen)) <|
  .seq (.op (.const rVal 3)) <|
  .seq (.op (.bin .add rTmp rN1 rN2)) <|
  .seq (.op (.bin .add rTmp rTmp rN3)) <|
  .seq (.op (.bin .mul rTmp rVal rTmp)) <|
  .seq (.op (.bin .add rBase rBase rTmp)) <|
  .seq (.op (.const rVal 12)) <|
  .seq (.op (.bin .mul rTmp rVal rDCap)) <|
  .op (.bin .add rCurScr rBase rTmp)

/-- Execution certificate for `quadSetBaseScrCode`: sets `rBase = sl.prev1`,
`rLen = (n + 1) ^ 2`, and `rCurScr = sl.sortScratch` in `11` steps, preserving memory and all
registers `< 26` or `≥ 35`. -/
theorem exec_quadSetBaseScrCode {F : ConstraintFamily} {k w : ℕ}
    (n m P : ℕ) (x : Data (quadBankSize F k))
    (hr_n : x.regs (qR 4) = n)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1)
    (hfit : Fits w ((mkQuadSlots n m P k).totalSlots + 20)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots n m P k
    ∃ y : Data R,
      ExecWithin w (quadSetBaseScrCode F k) x y 11 ∧
      y.mem = x.mem ∧
      y.regs (qR 27) = sl.prev1 ∧
      y.regs (qR 28) = (n + 1) ^ 2 ∧
      y.regs (qR 30) = sl.sortScratch ∧
      ∀ reg : Fin R, reg.val < 26 ∨ 35 ≤ reg.val → y.regs reg = x.regs reg := by
  intro R sl
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hprev1 : sl.prev1 = 2 * (n + 1) ^ 2 + 3 * (N1 + N2 + N3) := by
    simp only [sl, mkQuadSlots_prev1, N1, N2, N3]; ring
  have hscr : sl.sortScratch = sl.prev1 + 12 * D_cap := by
    simp only [sl, mkQuadSlots_sortScratch, mkQuadSlots_prev1, D_cap, N1, N2, N3]; ring
  have hscr_le : sl.sortScratch ≤ sl.totalSlots := by
    simp only [sl, mkQuadSlots_sortScratch, mkQuadSlots_totalSlots]; omega
  have hb : ∀ v ≤ sl.totalSlots + 20, Fits w v := fun _ hv ↦ hfit.of_le hv
  let rN : Fin R := qR 4; let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21
  let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23; let rOne : Fin R := qR 24
  let rBase : Fin R := qR 27; let rLen : Fin R := qR 28; let rCurScr : Fin R := qR 30
  let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
  let u1 := x.set rLen (n + 1); let u2 := u1.set rLen ((n + 1) ^ 2)
  let u3 := u2.set rBase (2 * (n + 1) ^ 2); let u4 := u3.set rVal 3
  let u5 := u4.set rTmp (N1 + N2); let u6 := u5.set rTmp (N1 + N2 + N3)
  let u7 := u6.set rTmp (3 * (N1 + N2 + N3)); let u8 := u7.set rBase sl.prev1
  let u9 := u8.set rVal 12; let u10 := u9.set rTmp (12 * D_cap)
  let y := u10.set rCurScr sl.sortScratch
  have e1 : ExecWithin w (.op (.bin .add rLen rN rOne)) x u1 1 :=
    exec_bin_q .add rLen rN rOne x (n + 1) (by rw [BinOp.eval, hr_n, hr_1])
      (hb _ (by nlinarith))
  have e2 : ExecWithin w (.op (.bin .mul rLen rLen rLen)) u1 u2 1 :=
    exec_bin_q .mul rLen rLen rLen u1 ((n + 1) ^ 2) (by simp [u1, BinOp.eval, sq])
      (hb _ (by omega))
  have e3 : ExecWithin w (.op (.bin .add rBase rLen rLen)) u2 u3 1 :=
    exec_bin_q .add rBase rLen rLen u2 (2 * (n + 1) ^ 2) (by simp [u2, BinOp.eval]; omega)
      (hb _ (by omega))
  have e4 : ExecWithin (B := .standard) w (.op (.const rVal 3)) u3 u4 1 :=
    ExecWithin.const (hb 3 (by omega))
  have e5 : ExecWithin w (.op (.bin .add rTmp rN1 rN2)) u4 u5 1 :=
    exec_bin_q .add rTmp rN1 rN2 u4 (N1 + N2)
      (by simp [u4, u3, u2, u1, rN1, rN2, rVal, rBase, rLen, Fin.ext_iff, hr_n1, hr_n2, BinOp.eval,
        N1, N2])
      (hb _ (by omega))
  have e6 : ExecWithin w (.op (.bin .add rTmp rTmp rN3)) u5 u6 1 :=
    exec_bin_q .add rTmp rTmp rN3 u5 (N1 + N2 + N3)
      (by simp [u5, u4, u3, u2, u1, rN3, rTmp, rVal, rBase, rLen, Fin.ext_iff, hr_n3, BinOp.eval,
        N3])
      (hb _ (by omega))
  have e7 : ExecWithin w (.op (.bin .mul rTmp rVal rTmp)) u6 u7 1 :=
    exec_bin_q .mul rTmp rVal rTmp u6 (3 * (N1 + N2 + N3))
      (by simp [u6, u5, u4, rTmp, rVal, Fin.ext_iff, BinOp.eval])
      (hb _ (by omega))
  have e8 : ExecWithin w (.op (.bin .add rBase rBase rTmp)) u7 u8 1 :=
    exec_bin_q .add rBase rBase rTmp u7 sl.prev1
      (by simp [u7, u6, u5, u4, u3, rBase, rTmp, rVal, Fin.ext_iff,
            BinOp.eval, hprev1])
      (hb _ (by omega))
  have e9 : ExecWithin (B := .standard) w (.op (.const rVal 12)) u8 u9 1 :=
    ExecWithin.const (hb 12 (by omega))
  have e10 : ExecWithin w (.op (.bin .mul rTmp rVal rDCap)) u9 u10 1 :=
    exec_bin_q .mul rTmp rVal rDCap u9 (12 * D_cap)
      (by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, rVal, rDCap, rBase, rTmp, rLen, Fin.ext_iff,
        hr_dc, BinOp.eval, D_cap, N1, N2, N3])
      (hb _ (by omega))
  have e11 : ExecWithin w (.op (.bin .add rCurScr rBase rTmp)) u10 y 1 :=
    exec_bin_q .add rCurScr rBase rTmp u10 sl.sortScratch
      (by simp [u10, u9, u8, rBase, rTmp, rVal, Fin.ext_iff,
            BinOp.eval, hscr])
      (hb _ (by omega))
  refine ⟨y, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq e11))))))))), rfl,
    by simp [y, u10, u9, u8, rBase, rCurScr, rTmp, rVal, Fin.ext_iff],
    by simp [y, u10, u9, u8, u7, u6, u5, u4, u3, u2, rLen, rCurScr, rTmp, rVal, rBase, Fin.ext_iff],
    by simp [y, rCurScr],
    fun reg hlt ↦ by
      simp only [y, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.set_regs,
        Function.update_apply, Fin.ext_iff]
      have : reg.val ≠ 30 ∧ reg.val ≠ 34 ∧ reg.val ≠ 33 ∧ reg.val ≠ 27 ∧ reg.val ≠ 28 := by omega
      simp [rCurScr, rTmp, rVal, rBase, rLen, this]⟩

/-- Helper advancing `rCurScr += rNr + 2 * B_a`. -/
def quadAddScrCode (F : ConstraintFamily) (k a : ℕ) (rNr : Fin (quadBankSize F k)) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rM : Fin R := qR 5; let rOne : Fin R := qR 24
  let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31
  .seq (.op (.const rCurB ((a + a * a) * 32))) <|
  .seq (.op (.bin .mul rCurB rCurB rM)) <|
  .seq (.op (.bin .add rCurB rCurB rOne)) <|
  .seq (.op (.bin .add rCurB rCurB rOne)) <|
  .seq (.op (.bin .add rCurScr rCurScr rNr)) <|
  .seq (.op (.bin .add rCurScr rCurScr rCurB)) <|
  .op (.bin .add rCurScr rCurScr rCurB)

private lemma exec_quadAddScrCode {F : ConstraintFamily} {k a w : ℕ}
    (rNr : Fin (quadBankSize F k)) (hrNr_lt : rNr.val < 26)
    (m curScr nr : ℕ) (x : Data (quadBankSize F k))
    (hr_m : x.regs (qR 5) =
      m) (hr_1 : x.regs (qR 24) = 1)
    (hr_cs : x.regs (qR 30) = curScr) (hr_nr : x.regs rNr = nr)
    (hfit : Fits w (curScr + nr + 2 * (2 * quadNodeShift m a + 2) + (a + a * a) * 32 + 10)) :
    let R := quadBankSize F k
    let B := 2 * quadNodeShift m a + 2
    ∃ y : Data R,
      ExecWithin w (quadAddScrCode F k a rNr) x y 7 ∧
      y.mem = x.mem ∧
      y.regs (qR 30) = curScr + (nr + 2 * B) ∧
      ∀ reg : Fin R, reg.val < 30 → y.regs reg = x.regs reg := by
  intro R B
  have hB_eq : B = (a + a * a) * 32 * m + 2 := by dsimp [B]; rw [quadNodeShift_eq]; ring
  have hb : ∀ v ≤ curScr + nr + 2 * B + (a + a * a) * 32 + 10, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let rM : Fin R := qR 5; let rOne : Fin R := qR 24
  let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31
  let u1 := x.set rCurB ((a + a * a) * 32); let u2 := u1.set rCurB ((a + a * a) * 32 * m)
  let u3 := u2.set rCurB ((a + a * a) * 32 * m + 1); let u4 := u3.set rCurB B
  let u5 := u4.set rCurScr (curScr + nr); let u6 := u5.set rCurScr (curScr + nr + B)
  let y := u6.set rCurScr (curScr + (nr + 2 * B))
  have e1 : ExecWithin (B := .standard) w (.op (.const rCurB ((a + a * a) * 32))) x u1 1 :=
    ExecWithin.const (hb _ (by omega))
  have e2 : ExecWithin w (.op (.bin .mul rCurB rCurB rM)) u1 u2 1 :=
    exec_bin_q .mul rCurB rCurB rM u1 ((a + a * a) * 32 * m)
      (by simp [u1, rCurB, rM, Fin.ext_iff, hr_m, BinOp.eval])
      (hb _ (by omega))
  have e3 : ExecWithin w (.op (.bin .add rCurB rCurB rOne)) u2 u3 1 :=
    exec_bin_q .add rCurB rCurB rOne u2 ((a + a * a) * 32 * m + 1)
      (by simp [u2, u1, rCurB, rOne, Fin.ext_iff, hr_1, BinOp.eval])
      (hb _ (by omega))
  have e4 : ExecWithin w (.op (.bin .add rCurB rCurB rOne)) u3 u4 1 :=
    exec_bin_q .add rCurB rCurB rOne u3 B
      (by simp [u3, u2, u1, rCurB, rOne, Fin.ext_iff, hr_1, BinOp.eval,
            hB_eq])
      (hb _ (by omega))
  have e5 : ExecWithin w (.op (.bin .add rCurScr rCurScr rNr)) u4 u5 1 :=
    exec_bin_q .add rCurScr rCurScr rNr u4 (curScr + nr)
      (by have hne : rNr ≠ rCurB := fun e ↦ by
            have h := congrArg Fin.val e; simp only [rCurB] at h; omega
          simp [u4, u3, u2, u1, rCurScr, rCurB, Function.update_of_ne hne, Fin.ext_iff, hr_cs,
            hr_nr, BinOp.eval])
      (hb _ (by omega))
  have e6 : ExecWithin w (.op (.bin .add rCurScr rCurScr rCurB)) u5 u6 1 :=
    exec_bin_q .add rCurScr rCurScr rCurB u5 (curScr + nr + B)
      (by simp [u5, u4, rCurScr, rCurB, Fin.ext_iff, BinOp.eval])
      (hb _ (by omega))
  have e7 : ExecWithin w (.op (.bin .add rCurScr rCurScr rCurB)) u6 y 1 :=
    exec_bin_q .add rCurScr rCurScr rCurB u6 (curScr + (nr + 2 * B))
      (by simp [u6, u5, u4, rCurScr, rCurB, Fin.ext_iff, BinOp.eval]; omega)
      (hb _ (by omega))
  refine ⟨y, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), rfl, by simp [y, rCurScr],
    fun reg hlt ↦ by
      simp only [y, u6, u5, u4, u3, u2, u1, Data.set_regs, Function.update_apply, Fin.ext_iff]
      have : reg.val ≠ 30 ∧ reg.val ≠ 31 := by omega
      simp [rCurScr, rCurB, this]⟩


/-- Phase B of `quadInitCode0`: runs the three non-increasing bucket sorts for `(a1, a2, a3)` using
disjoint scratch regions inside `mkQuadSlots`. -/
def quadInitPhaseBCode (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  have ha1 : 1 ≤ a1 := (quadA_pos_and_sum hk).1
  have ha2 : 1 ≤ a2 := (quadA_pos_and_sum hk).2.1
  have ha3 : 1 ≤ a3 := (quadA_pos_and_sum hk).2.2.1
  have ha1_k : a1 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
  have ha2_k : a2 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
  have ha3_k : a3 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
  let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21; let rN3 : Fin R := qR 22
  let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29; let rVal : Fin R := qR 33
  let rTmp : Fin R := qR 34
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.bin .add rCurCode rLen rLen)) <|
  .seq (.op (.copy rVal rN1)) <|
  .seq (quadPrepSortRegsCode F k a1) <|
  .seq (quadBucketSortCode F k a1 ha1 ha1_k) <|
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.bin .add rCurCode rLen rLen)) <|
  .seq (.op (.const rVal 3)) <|
  .seq (.op (.bin .mul rTmp rVal rN1)) <|
  .seq (.op (.bin .add rCurCode rCurCode rTmp)) <|
  .seq (quadAddScrCode F k a1 rN1) <|
  .seq (.op (.copy rVal rN2)) <|
  .seq (quadPrepSortRegsCode F k a2) <|
  .seq (quadBucketSortCode F k a2 ha2 ha2_k) <|
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.bin .add rCurCode rLen rLen)) <|
  .seq (.op (.const rVal 3)) <|
  .seq (.op (.bin .add rTmp rN1 rN2)) <|
  .seq (.op (.bin .mul rTmp rVal rTmp)) <|
  .seq (.op (.bin .add rCurCode rCurCode rTmp)) <|
  .seq (quadAddScrCode F k a1 rN1) <|
  .seq (quadAddScrCode F k a2 rN2) <|
  .seq (.op (.copy rVal rN3)) <|
  .seq (quadPrepSortRegsCode F k a3) <|
  quadBucketSortCode F k a3 ha3 ha3_k

/-- Phase C of `quadInitCode0`: computes `rOddBase = oddStart + 2 * sl.totalSlots`, zeroes odd
workspace `[sl.prev1, sl.sortScratch)`, and initializes persistent outer-loop registers `0..25`. -/
def quadInitPhaseCCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let rOddBase : Fin R := qR 1; let rCont : Fin R := qR 2; let rBest : Fin R := qR 3
  let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6; let rCurD : Fin R := qR 10
  let rW12 : Fin R := qR 13; let rW23 : Fin R := qR 14; let rW13 : Fin R := qR 15
  let rPrevLen : Fin R := qR 16; let rBIdx : Fin R := qR 17; let rCIdx : Fin R := qR 18
  let rActLen : Fin R := qR 19; let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21
  let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23; let rOne : Fin R := qR 24
  let rZero : Fin R := qR 25; let rIdx : Fin R := qR 26; let rBase : Fin R := qR 27
  let rLen : Fin R := qR 28; let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31
  let rSlot : Fin R := qR 32; let rVal : Fin R := qR 33
  let rTmp : Fin R := (qR 34)
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.const rVal 12)) <|
  .seq (.op (.bin .mul rLen rVal rDCap)) <|
  .seq (.op (.const rCurB (((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 64))) <|
  .seq (.op (.bin .mul rCurB rCurB rM)) <|
  .seq (.op (.const rVal 16)) <|
  .seq (.op (.bin .add rCurB rCurB rVal)) <|
  .seq (.op (.bin .add rCurScr rCurScr rN1)) <|
  .seq (.op (.bin .add rCurScr rCurScr rN2)) <|
  .seq (.op (.bin .add rCurScr rCurScr rN3)) <|
  .seq (.op (.bin .add rCurScr rCurScr rCurB)) <|
  .seq (.op (.bin .add rCurScr rCurScr rCurScr)) <|
  .seq (.op (.bin .add rOddBase rOddStart rCurScr)) <|
  .seq (zeroOddSlotsCode rOddStart rBase rLen rZero rOne rIdx rSlot rTmp) <|
  .seq (.op (.const rBest 0)) <|
  .seq (.op (.const rCurD 0)) <|
  .seq (.op (.const rW12 0)) <|
  .seq (.op (.const rW23 0)) <|
  .seq (.op (.const rW13 0)) <|
  .seq (.op (.const rPrevLen 1)) <|
  .seq (.op (.const rBIdx 0)) <|
  .seq (.op (.const rCIdx 0)) <|
  .seq (.op (.const rActLen 0)) <|
  .op (.const rCont 1)

/-- Complete `initCode` routine on `quadBankSize F k` registers (`3 ≤ k`). -/
def quadInitCode0 (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rOddBase : Fin R := (qR 1); let rCont : Fin R :=
    (qR 2)
  let rBest : Fin R := (qR 3); let rN : Fin R :=
    (qR 4)
  let rOne : Fin R := (qR 24); let rZero : Fin R :=
    (qR 25)
  let rIdx : Fin R := (qR 26); let rLen : Fin R :=
    (qR 28)
  let rVal : Fin R := (qR 33)
  let fastExit : Code .standard R :=
    .seq (.op (.const rZero 0)) <|
    .seq (.op (.load rLen rZero)) <|
    .seq (.op (.bin .add rLen rLen rOne)) <|
    .seq (.op (.const rIdx 0)) <|
    .seq (zeroFill rIdx rLen rZero rOne) <|
    .seq (.op (.const rOddBase 1)) <|
    .seq (.op (.const rCont 0)) <|
    .op (.const rBest 0)
  .seq (.op (.const rOne 1)) <|
  .seq (.op (.load rN rOne)) <|
  .seq (.op (.const rVal k)) <|
  .branch (.lt rN rVal) fastExit
    (.seq (quadInitPhaseACode F k hk) <|
     .seq (quadInitPhaseBCode F k hk) <|
     quadInitPhaseCCode F k)

/-- Small-case certificate (`Φ.n < k`) for `quadInitCode0`: clears memory, sets `rOddBase = 1`,
`rCont = 0`, `rBest = 0`. -/
theorem exec_quadInitCode0_lt {F : ConstraintFamily} {k w : ℕ} (hk : 3 ≤ k)
    (Φ : CSPInstance F) (hnk : Φ.n < k)
    (hfit : Fits w ((encodeCSPInstance Φ).length + k + 5)) :
    let R := quadBankSize F k
    let inp := encodeCSPInstance Φ
    ∃ y : Data R,
      ExecWithin w (quadInitCode0 F k hk) (.init inp) y (4 * inp.length + 25) ∧
      (∀ a, y.mem a = 0) ∧
      y.regs (qR 1) = 1 ∧ y.regs (qR 2) = 0 ∧
        y.regs (qR 3) = 0 := by
  intro R inp
  have hb_fits : ∀ v ≤ inp.length + k + 5, Fits w v := fun _ hv ↦ hfit.of_le hv
  let rOddBase : Fin R := (qR 1); let rCont : Fin R :=
    (qR 2)
  let rBest : Fin R := (qR 3); let rN : Fin R :=
    (qR 4)
  let rOne : Fin R := (qR 24); let rZero : Fin R :=
    (qR 25)
  let rIdx : Fin R := (qR 26); let rLen : Fin R :=
    (qR 28)
  let rVal : Fin R := (qR 33)
  let x0 : Data R := .init inp
  have hx0_m0 : x0.mem 0 = inp.length := Data.init_mem_zero inp
  have hx0_m1 : x0.mem 1 = Φ.n := init_mem_encodeCSPInstance_one Φ
  let a1 := x0.set rOne 1; let a2 := a1.set rN Φ.n; let a3 := a2.set rVal k
  have ea1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x0 a1 1 :=
    ExecWithin.const (hb_fits 1 (by omega))
  have ea2 : ExecWithin (B := .standard) w (.op (.load rN rOne)) a1 a2 1 :=
    exec_load_q rN rOne a1 Φ.n (by simp [a1, hx0_m1])
  have ea3 : ExecWithin (B := .standard) w (.op (.const rVal k)) a2 a3 1 :=
    ExecWithin.const (hb_fits k (by omega))
  have hc_lt : Cond.Holds (.lt rN rVal) a3 := by
    simp [Cond.holds_lt, a3, a2, rN, rVal, Fin.ext_iff, hnk]
  let b1 := a3.set rZero 0; let b2 := b1.set rLen inp.length
  let b3 := b2.set rLen (inp.length + 1); let b4 := b3.set rIdx 0
  have eb1 : ExecWithin (B := .standard) w (.op (.const rZero 0)) a3 b1 1 :=
    ExecWithin.const (fits_zero w)
  have eb2 : ExecWithin (B := .standard) w (.op (.load rLen rZero)) b1 b2 1 :=
    exec_load_q rLen rZero b1 inp.length (by simp [b1, a3, a2, a1, hx0_m0])
  have eb3 : ExecWithin w (.op (.bin .add rLen rLen rOne)) b2 b3 1 :=
    exec_bin_q .add rLen rLen rOne b2 (inp.length + 1)
      (by simp [b2, b1, a3, a2, a1, rLen, rZero, rVal, rN, rOne, Fin.ext_iff, BinOp.eval])
      (hb_fits _ (by omega))
  have eb4 : ExecWithin (B := .standard) w (.op (.const rIdx 0)) b3 b4 1 :=
    ExecWithin.const (fits_zero w)
  have hb4_idx : b4.regs rIdx = 0 := by simp [b4]
  have hb4_len : b4.regs rLen = inp.length + 1 := by
    simp [b4, b3, rLen, rIdx, Fin.ext_iff]
  have ezf := (zeroFill_exec (w := w) (cur := rIdx) (stop := rLen) (zero := rZero) (one := rOne)
    (x := b4) (finR_ne) (finR_ne) (finR_ne)
    (by simp [b4, b3, b2, b1, rZero, rIdx, rLen, Fin.ext_iff])
    (by simp [b4, b3, b2, b1, a3, a2, a1, rOne, rIdx, rLen, rZero, rVal, rN, Fin.ext_iff])
    (by rw [hb4_idx, hb4_len]; omega) (hb_fits _ (by rw [hb4_len]; omega))).within
  let b5 : Data R :=
    ⟨Function.update b4.regs rIdx (b4.regs rLen),
     clear b4.mem (b4.regs rIdx) (b4.regs rLen - b4.regs rIdx)⟩
  change ExecWithin w (zeroFill rIdx rLen rZero rOne) b4 b5 _ at ezf
  let b6 := b5.set rOddBase 1; let b7 := b6.set rCont 0; let y := b7.set rBest 0
  have eb6 : ExecWithin (B := .standard) w (.op (.const rOddBase 1)) b5 b6 1 :=
    ExecWithin.const (hb_fits 1 (by omega))
  have eb7 : ExecWithin (B := .standard) w (.op (.const rCont 0)) b6 b7 1 :=
    ExecWithin.const (fits_zero w)
  have ey : ExecWithin (B := .standard) w (.op (.const rBest 0)) b7 y 1 :=
    ExecWithin.const (fits_zero w)
  have eFast := eb1.seq (eb2.seq (eb3.seq (eb4.seq (ezf.seq (eb6.seq (eb7.seq ey))))))
  have eAll : ExecWithin w (quadInitCode0 F k hk) x0 y _ :=
    ea1.seq (ea2.seq (ea3.seq (alg_branch_pos hc_lt eFast)))
  refine ⟨y, eAll.mono (by rw [hb4_idx, hb4_len]; omega), fun a ↦ ?_,
    by simp [y, b7, b6, rOddBase, rCont, rBest, Fin.ext_iff],
    by simp [y, b7, rCont, rBest, Fin.ext_iff], by simp [y, rBest]⟩
  simp only [y, b7, b6, b5, Data.set_mem, hb4_idx, hb4_len, Nat.sub_zero, Nat.zero_add, clear,
    Nat.zero_le, true_and]
  by_cases ha : a < inp.length + 1
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    cases a with
    | zero => omega
    | succ idx =>
      have hge : inp.length ≤ idx := by omega
      simp [b4, b3, b2, b1, a3, a2, a1, x0, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hge]


private lemma quadInit_scale_le {P m k : ℕ} (hP_pos : 0 < P) :
    (∀ a ≤ k, P ^ a ≤ P ^ k) ∧ (∀ a ≤ k, a + a * a ≤ k + k * k) ∧
    (∀ a ≤ k, (a + a * a) * 32 * m ≤ (k + k * k) * 64 * m) ∧
    (∀ a ≤ k, 2 * quadNodeShift m a ≤ (k + k * k) * 64 * m) := by
  have haa : ∀ a ≤ k, a + a * a ≤ k + k * k := fun a ha ↦ by clear * - ha; nlinarith
  have haa_m : ∀ a ≤ k, (a + a * a) * 32 * m ≤ (k + k * k) * 64 * m := fun a ha ↦
    Nat.mul_le_mul_right m ((Nat.mul_le_mul_right 32 (haa a ha)).trans (by omega))
  exact ⟨fun a ha ↦ Nat.pow_le_pow_right hP_pos ha, haa, haa_m, fun a ha ↦ by
    rw [quadNodeShift_eq]
    exact (by ring : 2 * ((a + a * a) * (16 * m)) = (a + a * a) * 32 * m) ▸ haa_m a ha⟩

private lemma exec_quadInitPhaseB_s1 {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (Φ : CSPInstance F)
    (hD : 2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n) (hodd : oddStart % 2 = 1)
    (x : Data (quadBankSize F k))
    (hx_pos : ∀ addr < (Φ.n + 1) ^ 2, x.mem (oddStart + 2 * addr) =
      brutePosCell 2 Φ.constraints addr)
    (hx_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hx_even : ∀ a, x.mem (2 * a) = 0)
    (hx_odd_hi : ∀ s, 2 * (Φ.n + 1) ^ 2 ≤ s → x.mem (oddStart + 2 * s) = 0)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_m : x.regs (qR 5) = Φ.constraints.length)
    (hr_os : x.regs (qR 6) = oddStart) (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k) (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * Φ.constraints.length + (k + k * k) * 64 + P ^ k +
      60)) :
    let R := quadBankSize F k; let m := Φ.constraints.length; let sl := mkQuadSlots Φ.n m P k
    let a1 := quadA1 k; let ha1 : 1 ≤ a1 := (quadA_pos_and_sum hk).1
    let ha1_k : a1 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
    let scr2 := sl.sortScratch + (P ^ a1 + 2 * (2 * quadNodeShift m a1 + 2))
    let T_s := 12 * (k + k * k) + 5 * k + 90
    ∃ s1 : Data R,
      (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ}, ExecWithin w tail s1 z tm →
        ExecWithin w
          (.seq (quadSetBaseScrCode F k) <| .seq (.op (.bin .add (qR 29) (qR 28) (qR 28))) <|
           .seq (.op (.copy (qR 33) (qR 20))) <| .seq (quadPrepSortRegsCode F k a1) <|
           .seq (quadBucketSortCode F k a1 ha1 ha1_k) tail) x z
          (T_s * (P ^ a1 + 1) + 20 * (2 * quadNodeShift m a1 + 3) + k + 50 + tm)) ∧
      QuadSortedPart Φ P a1
        (fun v ↦ s1.mem (oddStart + 2 * (sl.code1 + v)))
        (fun v ↦ s1.mem (oddStart + 2 * (sl.val1 + v)))
        (fun v ↦ s1.mem (oddStart + 2 * (sl.nw1 + v))) ∧
      (∀ addr < (Φ.n + 1) ^ 2, s1.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr) ∧
      (∀ addr < (Φ.n + 1) ^ 2,
        s1.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr) ∧
      (∀ a, s1.mem (2 * a) = 0) ∧
      (∀ s, scr2 ≤ s → s1.mem (oddStart + 2 * s) = 0) ∧
      ∀ reg : Fin R, reg.val < 26 → s1.regs reg = x.regs reg := by
  intro R m sl a1 ha1 ha1_k scr2 T_s
  let a2 := quadA2 k; let a3 := quadA3 k
  have hP_pos : 0 < P := by rw [hD.2.1]; exact Nat.two_pow_pos D
  let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
  let B1 := 2 * quadNodeShift m a1 + 2; let B2 := 2 * quadNodeShift m a2 + 2
  let B3 := 2 * quadNodeShift m a3 + 2
  let scr1 := sl.sortScratch; let scr3 := scr2 + (N2 + 2 * B2)
  have htot_eq : sl.totalSlots = scr3 + (N3 + 2 * B3) + 4 := by
    simp [sl, scr3, scr2, N2, N3, B2, B3, a1, a2, a3]
  have hcode1 : sl.code1 = 2 * (Φ.n + 1) ^ 2 := by simp [sl]
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * m +
      (k + k * k) * 64 + P ^ k + 60, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hPa_le, haa_le, haa_m, hns_le⟩ := quadInit_scale_le (m := m) (k := k) hP_pos
  let rN1 : Fin R := qR 20; let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29
  let rVal : Fin R := qR 33
  obtain ⟨u1, eu1, hu1_m, _, hu1_len, hu1_scr, hu1_f⟩ :=
    exec_quadSetBaseScrCode (w := w) Φ.n m P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hb _ (by dsimp only [sl]; omega))
  let u2 := u1.set rCurCode sl.code1; let u3 := u2.set rVal N1
  have eu2 : ExecWithin w (.op (.bin .add rCurCode rLen rLen)) u1 u2 1 :=
    exec_bin_q .add rCurCode rLen rLen u1 sl.code1 (by rw [BinOp.eval, hu1_len, hcode1]; omega)
      (hb _ (by simp [sl] at *; omega))
  have eu3 : ExecWithin (B := .standard) w (.op (.copy rVal rN1)) u2 u3 1 :=
    exec_copy_q rVal rN1 u2 N1
      (by simp [u2, rN1, rCurCode, Fin.ext_iff, hu1_f rN1 qd, hr_n1, N1, a1])
  have hu3_lt26 : ∀ reg : Fin R, reg.val < 26 → u3.regs reg = x.regs reg := fun reg hlt ↦ by
    have h29 : reg ≠ rCurCode := fun e ↦ by subst e; dsimp [rCurCode] at hlt; omega
    have h33 : reg ≠ rVal := fun e ↦ by subst e; dsimp [rVal] at hlt; omega
    simp [u3, u2, Function.update_of_ne h33, Function.update_of_ne h29, hu1_f reg (Or.inl hlt)]
  obtain ⟨u4, eu4, hu4_m, hu4_35, hu4_36, hu4_37, hu4_38, hu4_39, hu4_40, hu4_f⟩ :=
    exec_quadPrepSortRegsCode (w := w) (a := a1) m sl.code1 scr1 N1 u3
      ((hu3_lt26 (qR 5) qd).trans hr_m) ((hu3_lt26 (qR 24) qd).trans hr_1)
      (by simp [u3, u2, rCurCode, rVal, Fin.ext_iff])
      (by simp [u3, u2, rCurCode, rVal, Fin.ext_iff, hu1_scr, scr1]; rfl)
      (by simp [u3, rVal])
      (hb _ (by have h1 := haa_le a1 ha1_k; have h2 := haa_m a1 ha1_k
                simp [sl, scr1, N1, a1] at h1 h2 ⊢; omega))
  have hu4_lt26 : ∀ reg : Fin R, reg.val < 26 → u4.regs reg = x.regs reg :=
    fun reg hlt ↦ (hu4_f reg hlt).trans (hu3_lt26 reg hlt)
  have hu4_mem_x : u4.mem = x.mem := hu4_m.trans hu1_m
  obtain ⟨s1, es1, hs1_sort, hs1_frame, hs1_f⟩ :=
    exec_quadBucketSortCode (w := w) har ha1 ha1_k hP_pos Φ oddStart sl.code1 sl.val1 sl.nw1
      scr1 (scr1 + N1) (scr1 + N1 + B1) sl.totalSlots
      ⟨by simp [sl], by simp [sl, a1],
        by simp [sl, a1]; omega, by simp [sl, scr1, a1]; omega,
        by dsimp only [N1]; omega, by dsimp only [B1, m]; omega,
        by dsimp only [B1, scr3, scr2, scr1, N1, m, a1] at htot_eq ⊢; omega⟩
      u4 ((hu4_lt26 (qR 4) qd).trans hr_n) ((hu4_lt26 (qR 5) qd).trans hr_m)
      ((hu4_lt26 (qR 6) qd).trans hr_os) ((hu4_lt26 (qR 11) qd).trans hr_p)
      ((hu4_lt26 (qR 24) qd).trans hr_1) ((hu4_lt26 (qR 25) qd).trans hr_0)
      hu4_35 (by rw [hu4_36]; rfl) (by rw [hu4_37]; rfl) hu4_38 hu4_39 hu4_40
      (fun addr ha ↦ (congrFun hu4_mem_x _).trans (hx_pos addr ha))
      (fun addr ha ↦ (congrFun hu4_mem_x _).trans (hx_neg addr ha))
      (fun b _ ↦ (congrFun hu4_mem_x _).trans
        (hx_odd_hi _ (by simp [scr1, sl]; omega)))
      (hb _ (by have h1 := hPa_le a1 ha1_k; have h2 := haa_le a1 ha1_k; have h3 := hns_le a1 ha1_k
                dsimp only [m, a1] at h1 h2 h3 ⊢; omega))
  refine ⟨s1, fun htail ↦ (eu1.seq (eu2.seq (eu3.seq (eu4.seq (es1.seq htail))))).mono (by
      have h1 : 12 * (a1 + a1 * a1) + 5 * a1 + 50 + 35 ≤ T_s := by
        have := haa_le a1 ha1_k; dsimp [T_s]; omega
      have m1 := Nat.mul_le_mul_right (P ^ a1 + 1) h1
      dsimp only [m, a1, T_s] at m1 ⊢; omega),
    hs1_sort,
    fun addr ha ↦ (hs1_frame _ (by simp [sl]; omega)).trans
      ((congrFun hu4_mem_x _).trans (hx_pos addr ha)),
    fun addr ha ↦ (hs1_frame _ (by simp [sl]; omega)).trans
      ((congrFun hu4_mem_x _).trans (hx_neg addr ha)),
    fun a ↦ (hs1_frame (2 * a) (by omega)).trans ((congrFun hu4_mem_x _).trans (hx_even a)),
    fun s hs ↦ (hs1_frame _ (by dsimp only [scr2, scr1, N1, B1, m, a1] at hs ⊢; omega)).trans
      ((congrFun hu4_mem_x _).trans
        (hx_odd_hi _ (by simp [scr2, sl] at hs; omega))),
    fun reg hlt ↦ (hs1_f reg hlt).trans (hu4_lt26 reg hlt)⟩

private lemma exec_quadInitPhaseB_s12 {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (Φ : CSPInstance F)
    (hD : 2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n) (hodd : oddStart % 2 = 1)
    (x : Data (quadBankSize F k))
    (hx_pos : ∀ addr < (Φ.n + 1) ^ 2, x.mem (oddStart + 2 * addr) =
      brutePosCell 2 Φ.constraints addr)
    (hx_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hx_even : ∀ a, x.mem (2 * a) = 0)
    (hx_odd_hi : ∀ s, 2 * (Φ.n + 1) ^ 2 ≤ s → x.mem (oddStart + 2 * s) = 0)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_m : x.regs (qR 5) = Φ.constraints.length)
    (hr_os : x.regs (qR 6) = oddStart) (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k) (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * Φ.constraints.length + (k + k * k) * 64 + P ^ k +
      60)) :
    let R := quadBankSize F k; let m := Φ.constraints.length; let sl := mkQuadSlots Φ.n m P k
    let a1 := quadA1 k; let a2 := quadA2 k
    let ha1 : 1 ≤ a1 := (quadA_pos_and_sum hk).1
    let ha2 : 1 ≤ a2 := (quadA_pos_and_sum hk).2.1
    let ha1_k : a1 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
    let ha2_k : a2 ≤ k := by have := (quadA_pos_and_sum hk).2.2.2; omega
    let scr3 := sl.sortScratch + (P ^ a1 + 2 * (2 * quadNodeShift m a1 + 2)) +
      (P ^ a2 + 2 * (2 * quadNodeShift m a2 + 2))
    let T_s := 12 * (k + k * k) + 5 * k + 90
    ∃ s2 : Data R,
      (∀ {tail : Code .standard R} {z : Data R} {tm : ℕ}, ExecWithin w tail s2 z tm →
        ExecWithin w
          (.seq (quadSetBaseScrCode F k) <| .seq (.op (.bin .add (qR 29) (qR 28) (qR 28))) <|
           .seq (.op (.copy (qR 33) (qR 20))) <| .seq (quadPrepSortRegsCode F k a1) <|
           .seq (quadBucketSortCode F k a1 ha1 ha1_k) <| .seq (quadSetBaseScrCode F k) <|
           .seq (.op (.bin .add (qR 29) (qR 28) (qR 28))) <| .seq (.op (.const (qR 33) 3)) <|
           .seq (.op (.bin .mul (qR 34) (qR 33) (qR 20))) <|
           .seq (.op (.bin .add (qR 29) (qR 29) (qR 34))) <| .seq (quadAddScrCode F k a1 (qR 20)) <|
           .seq (.op (.copy (qR 33) (qR 21))) <| .seq (quadPrepSortRegsCode F k a2) <|
           .seq (quadBucketSortCode F k a2 ha2 ha2_k) tail) x z
          (T_s * (P ^ a1 + P ^ a2 + 2) +
            20 * (2 * quadNodeShift m a1 + 2 * quadNodeShift m a2 + 6) + 2 * k + 120 + tm)) ∧
      QuadSortedPart Φ P a1
        (fun v ↦ s2.mem (oddStart + 2 * (sl.code1 + v)))
        (fun v ↦ s2.mem (oddStart + 2 * (sl.val1 + v)))
        (fun v ↦ s2.mem (oddStart + 2 * (sl.nw1 + v))) ∧
      QuadSortedPart Φ P a2
        (fun v ↦ s2.mem (oddStart + 2 * (sl.code2 + v)))
        (fun v ↦ s2.mem (oddStart + 2 * (sl.val2 + v)))
        (fun v ↦ s2.mem (oddStart + 2 * (sl.nw2 + v))) ∧
      (∀ addr < (Φ.n + 1) ^ 2, s2.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr) ∧
      (∀ addr < (Φ.n + 1) ^ 2,
        s2.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr) ∧
      (∀ a, s2.mem (2 * a) = 0) ∧
      (∀ s, scr3 ≤ s → s2.mem (oddStart + 2 * s) = 0) ∧
      ∀ reg : Fin R, reg.val < 26 → s2.regs reg = x.regs reg := by
  intro R m sl a1 a2 ha1 ha2 ha1_k ha2_k scr3 T_s
  let a3 := quadA3 k
  have hP_pos : 0 < P := by rw [hD.2.1]; exact Nat.two_pow_pos D
  let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
  let B1 := 2 * quadNodeShift m a1 + 2; let B2 := 2 * quadNodeShift m a2 + 2
  let B3 := 2 * quadNodeShift m a3 + 2
  let scr1 := sl.sortScratch; let scr2 := scr1 + (N1 + 2 * B1)
  have htot_eq : sl.totalSlots = scr3 + (N3 + 2 * B3) + 4 := by
    simp [sl, scr3, N3, B3, a1, a2, a3]
  have hcode2 : sl.code2 = 2 * (Φ.n + 1) ^ 2 + 3 * N1 := by simp [sl, N1, a1]
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * m +
      (k + k * k) * 64 + P ^ k + 60, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hPa_le, haa_le, haa_m, hns_le⟩ := quadInit_scale_le (m := m) (k := k) hP_pos
  let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21; let rLen : Fin R := qR 28
  let rCurCode : Fin R := qR 29; let rVal : Fin R := qR 33; let rTmp : Fin R := qR 34
  obtain ⟨s1, es1, hs1_sort, hs1_pos, hs1_neg, hs1_even, hs1_ge_scr2, hs1_lt26⟩ :=
    exec_quadInitPhaseB_s1 hk har Φ hD hodd x hx_pos hx_neg hx_even hx_odd_hi hr_n hr_m hr_os
      hr_p hr_n1 hr_n2 hr_n3 hr_dc hr_1 hr_0 hfit
  -- Sort 2 (`s1 → s2`):
  obtain ⟨v1, ev1, hv1_m, _, hv1_len, hv1_scr, hv1_f⟩ :=
    exec_quadSetBaseScrCode (w := w) Φ.n m P s1
      ((hs1_lt26 (qR 4) qd).trans hr_n) ((hs1_lt26 (qR 20) qd).trans hr_n1)
      ((hs1_lt26 (qR 21) qd).trans hr_n2) ((hs1_lt26 (qR 22) qd).trans hr_n3)
      ((hs1_lt26 (qR 23) qd).trans hr_dc) ((hs1_lt26 (qR 24) qd).trans hr_1)
      (hb _ (by dsimp only [sl]; omega))
  let v2 := v1.set rCurCode (2 * (Φ.n + 1) ^ 2); let v3 := v2.set rVal 3
  let v4 := v3.set rTmp (3 * N1); let v5 := v4.set rCurCode sl.code2
  have ev2 : ExecWithin w (.op (.bin .add rCurCode rLen rLen)) v1 v2 1 :=
    exec_bin_q .add rCurCode rLen rLen v1 (2 * (Φ.n + 1) ^ 2) (by rw [BinOp.eval, hv1_len]; omega)
      (hb _ (by omega))
  have ev3 : ExecWithin (B := .standard) w (.op (.const rVal 3)) v2 v3 1 :=
    ExecWithin.const (hb 3 (by omega))
  have ev4 : ExecWithin w (.op (.bin .mul rTmp rVal rN1)) v3 v4 1 :=
    exec_bin_q .mul rTmp rVal rN1 v3 (3 * N1)
      (by simp [v3, v2, rVal, rN1, rCurCode, Fin.ext_iff, hv1_f rN1 qd, hs1_lt26 rN1 qd, hr_n1,
            BinOp.eval, N1, a1])
      (hb _ (by simp [sl, N1, a1] at *; omega))
  have ev5 : ExecWithin w (.op (.bin .add rCurCode rCurCode rTmp)) v4 v5 1 :=
    exec_bin_q .add rCurCode rCurCode rTmp v4 sl.code2
      (by simp [v4, v3, v2, rCurCode, rTmp, rVal, Fin.ext_iff, BinOp.eval, hcode2])
      (hb _ (by simp [sl] at *; omega))
  have hv5_lt26 : ∀ reg : Fin R, reg.val < 26 → v5.regs reg = x.regs reg := fun reg hlt ↦ by
    have : reg.val ≠ 29 ∧ reg.val ≠ 33 ∧ reg.val ≠ 34 := by omega
    simp only [v5, v4, v3, v2, Data.set_regs, Function.update_apply, Fin.ext_iff,
      rCurCode, rVal, rTmp, this, ↓reduceIte]
    exact (hv1_f reg (Or.inl hlt)).trans (hs1_lt26 reg hlt)
  obtain ⟨v6, ev6, hv6_m, hv6_scr, hv6_f⟩ :=
    exec_quadAddScrCode (w := w) (a := a1) rN1 qd m scr1 N1 v5
      ((hv5_lt26 (qR 5) qd).trans hr_m) ((hv5_lt26 (qR 24) qd).trans hr_1)
      (by simp [v5, v4, v3, v2, rCurCode, rTmp, rVal, Fin.ext_iff, hv1_scr, scr1]; rfl)
      ((hv5_lt26 rN1 qd).trans hr_n1)
      (hb _ (by have := haa_le a1 ha1_k; dsimp only [scr3, scr2, scr1, B1, N1] at htot_eq ⊢; omega))
  let v7 := v6.set rVal N2
  have ev7 : ExecWithin (B := .standard) w (.op (.copy rVal rN2)) v6 v7 1 :=
    exec_copy_q rVal rN2 v6 N2 ((hv6_f rN2 qd).trans ((hv5_lt26 rN2 qd).trans hr_n2))
  have hv7_lt26 : ∀ reg : Fin R, reg.val < 26 → v7.regs reg = x.regs reg := fun reg hlt ↦ by
    have h33 : reg ≠ rVal := fun e ↦ by subst e; dsimp [rVal] at hlt; omega
    simp [v7, Function.update_of_ne h33, hv6_f reg (by omega), hv5_lt26 reg hlt]
  obtain ⟨v8, ev8, hv8_m, hv8_35, hv8_36, hv8_37, hv8_38, hv8_39, hv8_40, hv8_f⟩ :=
    exec_quadPrepSortRegsCode (w := w) (a := a2) m sl.code2 scr2 N2 v7
      ((hv7_lt26 (qR 5) qd).trans hr_m) ((hv7_lt26 (qR 24) qd).trans hr_1)
      (by simp [v7, rCurCode, rVal, Fin.ext_iff, hv6_f rCurCode qd, v5])
      (by simp [v7, rVal, Fin.ext_iff, hv6_scr, scr2, B1])
      (by simp [v7, rVal])
      (hb _ (by have h1 := haa_le a2 ha2_k; have h2 := haa_m a2 ha2_k
                simp [sl, scr3, scr2, scr1, N1, N2, B1, a1, a2] at h1 h2 htot_eq ⊢
                omega))
  have hv8_lt26 : ∀ reg : Fin R, reg.val < 26 → v8.regs reg = x.regs reg :=
    fun reg hlt ↦ (hv8_f reg hlt).trans (hv7_lt26 reg hlt)
  have hv8_mem_s1 : v8.mem = s1.mem := hv8_m.trans (hv6_m.trans hv1_m)
  obtain ⟨s2, es2, hs2_sort, hs2_frame, hs2_f⟩ :=
    exec_quadBucketSortCode (w := w) har ha2 ha2_k hP_pos Φ oddStart sl.code2 sl.val2 sl.nw2
      scr2 (scr2 + N2) (scr2 + N2 + B2) sl.totalSlots
      ⟨by simp [sl], by simp [sl, a2],
        by simp [sl, a2]; omega,
        by simp [sl, scr2, scr1, a2]; omega,
        by dsimp only [N2]; omega, by dsimp only [B2, m]; omega,
        by dsimp only [scr3, scr2, scr1, N1, N2, B1, B2, m, a1, a2] at htot_eq ⊢; omega⟩
      v8 ((hv8_lt26 (qR 4) qd).trans hr_n) ((hv8_lt26 (qR 5) qd).trans hr_m)
      ((hv8_lt26 (qR 6) qd).trans hr_os) ((hv8_lt26 (qR 11) qd).trans hr_p)
      ((hv8_lt26 (qR 24) qd).trans hr_1) ((hv8_lt26 (qR 25) qd).trans hr_0)
      hv8_35 (by rw [hv8_36]; rfl) (by rw [hv8_37]; rfl) hv8_38 hv8_39 hv8_40
      (fun addr ha ↦ (congrFun hv8_mem_s1 _).trans (hs1_pos addr ha))
      (fun addr ha ↦ (congrFun hv8_mem_s1 _).trans (hs1_neg addr ha))
      (fun b _ ↦ (congrFun hv8_mem_s1 _).trans
        (hs1_ge_scr2 _ (by dsimp only [sl, scr2, scr1, N1, B1, a1, m]; omega)))
      (hb _ (by have h1 := hPa_le a2 ha2_k; have h2 := haa_le a2 ha2_k; have h3 := hns_le a2 ha2_k
                dsimp only [m, a2] at h1 h2 h3 ⊢; omega))
  have hs2_lt_c2 : ∀ s < sl.code2, s2.mem (oddStart + 2 * s) = s1.mem (oddStart + 2 * s) :=
    fun s hs ↦ (hs2_frame _ (by omega)).trans (congrFun hv8_mem_s1 _)
  have hs2_sort1 : QuadSortedPart Φ P a1
      (fun v ↦ s2.mem (oddStart + 2 * (sl.code1 + v)))
      (fun v ↦ s2.mem (oddStart + 2 * (sl.val1 + v)))
      (fun v ↦ s2.mem (oddStart + 2 * (sl.nw1 + v))) := by
    obtain ⟨hb0, hs0, hz0, ha0, hc0⟩ := hs1_sort
    have hEq : ∀ v < P ^ a1, s2.mem (oddStart + 2 * (sl.code1 + v)) =
      s1.mem (oddStart + 2 * (sl.code1 + v)) ∧
        s2.mem (oddStart + 2 * (sl.val1 + v)) = s1.mem (oddStart + 2 * (sl.val1 + v)) ∧
        s2.mem (oddStart + 2 * (sl.nw1 + v)) = s1.mem (oddStart + 2 * (sl.nw1 + v)) := fun v hv ↦
      ⟨hs2_lt_c2 _ (by simp [sl, a1] at hv ⊢; omega),
       hs2_lt_c2 _ (by simp [sl, a1] at hv ⊢; omega),
       hs2_lt_c2 _ (by simp [sl, a1] at hv ⊢; omega)⟩
    refine ⟨fun v hv ↦ by rw [(hEq v hv).2.1, (hEq v hv).2.2]; exact hb0 v hv,
      fun v hv h1 ↦ by
        rw [(hEq v hv).2.1] at h1; rw [(hEq v hv).1, (hEq v hv).2.2]; exact hs0 v hv h1,
      fun v hv h0 ↦ by rw [(hEq v hv).2.1] at h0; rw [(hEq v hv).2.2]; exact hz0 v hv h0,
      fun {u v} huv hv ↦ by
        rw [(hEq v hv).2.2, (hEq u (lt_of_le_of_lt huv hv)).2.2]; exact ha0 huv hv,
      fun hnP t ht ↦ by
        obtain ⟨v, hv, h1, h2, h3⟩ := hc0 hnP t ht
        exact ⟨v, hv, by rwa [(hEq v hv).2.1], by rwa [(hEq v hv).1], by rwa [(hEq v hv).2.2]⟩⟩
  refine ⟨s2, fun htail ↦ (es1 (ev1.seq (ev2.seq (ev3.seq (ev4.seq (ev5.seq (ev6.seq (ev7.seq
      (ev8.seq (es2.seq htail)))))))))).mono (by
      have h2 : 12 * (a2 + a2 * a2) + 5 * a2 + 50 + 35 ≤ T_s := by
        have := haa_le a2 ha2_k; dsimp [T_s]; omega
      have m2 := Nat.mul_le_mul_right (P ^ a2 + 1) h2
      have hsum : T_s * (P ^ a1 + 1) + T_s * (P ^ a2 + 1) = T_s * (P ^ a1 + P ^ a2 + 2) := by ring
      dsimp only [m, a1, a2, T_s] at hsum m2 ⊢; omega),
    hs2_sort1, hs2_sort,
    fun addr ha ↦ (hs2_lt_c2 addr (by simp [sl]; omega)).trans (hs1_pos addr ha),
    fun addr ha ↦ (hs2_lt_c2 _ (by simp [sl]; omega)).trans (hs1_neg addr ha),
    fun a ↦ (hs2_frame (2 * a) (by omega)).trans ((congrFun hv8_mem_s1 _).trans (hs1_even a)),
    fun s hs ↦
      (hs2_frame _ (by dsimp only [scr3, scr2, scr1, N1, N2, B1, B2, m, a1, a2] at hs ⊢; omega))
        |>.trans
      ((congrFun hv8_mem_s1 _).trans
        (hs1_ge_scr2 _ (by dsimp only [sl, scr3, scr2, scr1, N1, B1, N2, B2, a1, a2, m] at hs ⊢
                           omega))),
    fun reg hlt ↦ (hs2_f reg hlt).trans (hv8_lt26 reg hlt)⟩

private lemma exec_quadInitPhaseB {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (Φ : CSPInstance F)
    (hD : 2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n) (hodd : oddStart % 2 = 1)
    (x : Data (quadBankSize F k))
    (hx_pos : ∀ addr < (Φ.n + 1) ^ 2, x.mem (oddStart + 2 * addr) =
      brutePosCell 2 Φ.constraints addr)
    (hx_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hx_even : ∀ a, x.mem (2 * a) = 0)
    (hx_odd_hi : ∀ s, 2 * (Φ.n + 1) ^ 2 ≤ s → x.mem (oddStart + 2 * s) = 0)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_m : x.regs (qR 5) = Φ.constraints.length)
    (hr_os : x.regs (qR 6) = oddStart) (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k) (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * Φ.constraints.length + (k + k * k) * 64 + P ^ k +
      60)) :
    let R := quadBankSize F k; let m := Φ.constraints.length; let sl := mkQuadSlots Φ.n m P k
    let T_s := 12 * (k + k * k) + 5 * k + 90
    ∃ y : Data R,
      ExecWithin w (quadInitPhaseBCode F k hk) x y
        (T_s * (P ^ quadA1 k + P ^ quadA2 k + P ^ quadA3 k + 3) +
          20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
            2 * quadNodeShift m (quadA3 k) + 9) + 3 * k + 180) ∧
      QuadStaticTables Φ D P k oddStart y.mem ∧
      (∀ a, y.mem (2 * a) = 0) ∧
      (∀ s, sl.totalSlots ≤ s → y.mem (oddStart + 2 * s) = 0) ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R m sl T_s
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  have ha1_k : a1 ≤ k := by omega
  have ha2_k : a2 ≤ k := by omega
  have ha3_k : a3 ≤ k := by omega
  have hP_pos : 0 < P := by rw [hD.2.1]; exact Nat.two_pow_pos D
  let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
  let B1 := 2 * quadNodeShift m a1 + 2; let B2 := 2 * quadNodeShift m a2 + 2
  let B3 := 2 * quadNodeShift m a3 + 2
  let scr1 := sl.sortScratch; let scr2 := scr1 + (N1 + 2 * B1); let scr3 := scr2 + (N2 + 2 * B2)
  have htot_eq : sl.totalSlots = scr3 + (N3 + 2 * B3) + 4 := by
    simp [sl, scr3, scr2, scr1, N1, N2, N3, B1, B2, B3, a1, a2, a3]
  have hcode3 : sl.code3 = 2 * (Φ.n + 1) ^ 2 + 3 * (N1 + N2) := by
    simp only [sl, mkQuadSlots_code3, N1, N2, a1, a2]; ring
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * m +
      (k + k * k) * 64 + P ^ k + 60, Fits w v := fun _ hv ↦ hfit.of_le hv
  obtain ⟨hPa_le, haa_le, haa_m, hns_le⟩ := quadInit_scale_le (m := m) (k := k) hP_pos
  let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21; let rN3 : Fin R := qR 22
  let rLen : Fin R := qR 28; let rCurCode : Fin R := qR 29; let rVal : Fin R := qR 33
  let rTmp : Fin R := qR 34
  obtain ⟨s2, es12, hs2_sort1, hs2_sort2, hs2_pos, hs2_neg, hs2_even, hs2_ge_scr3, hs2_lt26⟩ :=
    exec_quadInitPhaseB_s12 hk har Φ hD hodd x hx_pos hx_neg hx_even hx_odd_hi hr_n hr_m hr_os
      hr_p hr_n1 hr_n2 hr_n3 hr_dc hr_1 hr_0 hfit
  -- Sort 3 (`s2 → y`):
  obtain ⟨w1, ew1, hw1_m, _, hw1_len, hw1_scr, hw1_f⟩ :=
    exec_quadSetBaseScrCode (w := w) Φ.n m P s2
      ((hs2_lt26 (qR 4) qd).trans hr_n) ((hs2_lt26 (qR 20) qd).trans hr_n1)
      ((hs2_lt26 (qR 21) qd).trans hr_n2) ((hs2_lt26 (qR 22) qd).trans hr_n3)
      ((hs2_lt26 (qR 23) qd).trans hr_dc) ((hs2_lt26 (qR 24) qd).trans hr_1)
      (hb _ (by dsimp only [sl]; omega))
  let w2 := w1.set rCurCode (2 * (Φ.n + 1) ^ 2); let w3 := w2.set rVal 3
  let w4 := w3.set rTmp (N1 + N2); let w5 := w4.set rTmp (3 * (N1 + N2))
  let w6 := w5.set rCurCode sl.code3
  have ew2 : ExecWithin w (.op (.bin .add rCurCode rLen rLen)) w1 w2 1 :=
    exec_bin_q .add rCurCode rLen rLen w1 (2 * (Φ.n + 1) ^ 2) (by rw [BinOp.eval, hw1_len]; omega)
      (hb _ (by omega))
  have ew3 : ExecWithin (B := .standard) w (.op (.const rVal 3)) w2 w3 1 :=
    ExecWithin.const (hb 3 (by omega))
  have ew4 : ExecWithin w (.op (.bin .add rTmp rN1 rN2)) w3 w4 1 :=
    exec_bin_q .add rTmp rN1 rN2 w3 (N1 + N2)
      (by simp [w3, w2, rN1, rN2, rVal, rCurCode, Fin.ext_iff, hw1_f rN1 qd, hw1_f rN2 qd,
            hs2_lt26 rN1 qd, hs2_lt26 rN2 qd, hr_n1, hr_n2, BinOp.eval, N1, N2, a1, a2])
      (hb _ (by simp [sl, N1, N2, a1, a2] at *; omega))
  have ew5 : ExecWithin w (.op (.bin .mul rTmp rVal rTmp)) w4 w5 1 :=
    exec_bin_q .mul rTmp rVal rTmp w4 (3 * (N1 + N2))
      (by simp [w4, w3, rTmp, rVal, Fin.ext_iff, BinOp.eval])
      (hb _ (by simp [sl, N1, N2, a1, a2] at *; omega))
  have ew6 : ExecWithin w (.op (.bin .add rCurCode rCurCode rTmp)) w5 w6 1 :=
    exec_bin_q .add rCurCode rCurCode rTmp w5 sl.code3
      (by simp [w5, w4, w3, w2, rCurCode, rTmp, rVal, Fin.ext_iff, BinOp.eval, hcode3])
      (hb _ (by simp [sl] at *; omega))
  have hw6_lt26 : ∀ reg : Fin R, reg.val < 26 → w6.regs reg = x.regs reg := fun reg hlt ↦ by
    have : reg.val ≠ 29 ∧ reg.val ≠ 33 ∧ reg.val ≠ 34 := by omega
    simp only [w6, w5, w4, w3, w2, Data.set_regs, Function.update_apply, Fin.ext_iff,
      rCurCode, rVal, rTmp, this, ↓reduceIte]
    exact (hw1_f reg (Or.inl hlt)).trans (hs2_lt26 reg hlt)
  obtain ⟨w7, ew7, hw7_m, hw7_scr, hw7_f⟩ :=
    exec_quadAddScrCode (w := w) (a := a1) rN1 qd m scr1 N1 w6
      ((hw6_lt26 (qR 5) qd).trans hr_m) ((hw6_lt26 (qR 24) qd).trans hr_1)
      (by simp [w6, w5, w4, w3, w2, rCurCode, rTmp, rVal, Fin.ext_iff, hw1_scr, scr1]; rfl)
      ((hw6_lt26 rN1 qd).trans hr_n1)
      (hb _ (by have := haa_le a1 ha1_k; dsimp only [scr3, scr2, scr1, B1, N1] at htot_eq ⊢; omega))
  obtain ⟨w8, ew8, hw8_m, hw8_scr, hw8_f⟩ :=
    exec_quadAddScrCode (w := w) (a := a2) rN2 qd m scr2 N2 w7
      ((hw7_f (qR 5) qd).trans ((hw6_lt26 (qR 5) qd).trans hr_m))
      ((hw7_f (qR 24) qd).trans ((hw6_lt26 (qR 24) qd).trans hr_1))
      hw7_scr
      ((hw7_f rN2 qd).trans ((hw6_lt26 rN2 qd).trans hr_n2))
      (hb _ (by have := haa_le a2 ha2_k; dsimp only [scr3, scr2, B2, N2] at htot_eq ⊢; omega))
  let w9 := w8.set rVal N3
  have ew9 : ExecWithin (B := .standard) w (.op (.copy rVal rN3)) w8 w9 1 :=
    exec_copy_q rVal rN3 w8 N3
      ((hw8_f rN3 qd).trans ((hw7_f rN3 qd).trans ((hw6_lt26 rN3 qd).trans hr_n3)))
  have hw9_lt26 : ∀ reg : Fin R, reg.val < 26 → w9.regs reg = x.regs reg := fun reg hlt ↦ by
    have h33 : reg ≠ rVal := fun e ↦ by subst e; dsimp [rVal] at hlt; omega
    simp [w9, Function.update_of_ne h33, hw8_f reg (by omega), hw7_f reg (by omega),
      hw6_lt26 reg hlt]
  obtain ⟨w10, ew10, hw10_m, hw10_35, hw10_36, hw10_37, hw10_38, hw10_39, hw10_40, hw10_f⟩ :=
    exec_quadPrepSortRegsCode (w := w) (a := a3) m sl.code3 scr3 N3 w9
      ((hw9_lt26 (qR 5) qd).trans hr_m) ((hw9_lt26 (qR 24) qd).trans hr_1)
      (by simp [w9, rCurCode, rVal, Fin.ext_iff, hw8_f rCurCode qd, hw7_f rCurCode qd, w6])
      (by simp [w9, rVal, Fin.ext_iff, hw8_scr, scr3, B2])
      (by simp [w9, rVal])
      (hb _ (by have h1 := haa_le a3 ha3_k; have h2 := haa_m a3 ha3_k
                simp [sl, scr3, scr2, scr1, N1, N2, N3, B1, B2, a1, a2, a3] at h1 h2 htot_eq ⊢
                omega))
  have hw10_lt26 : ∀ reg : Fin R, reg.val < 26 → w10.regs reg = x.regs reg :=
    fun reg hlt ↦ (hw10_f reg hlt).trans (hw9_lt26 reg hlt)
  have hw10_mem_s2 : w10.mem = s2.mem := hw10_m.trans (hw8_m.trans (hw7_m.trans hw1_m))
  obtain ⟨y, es3, hy_sort3, hy_frame, hy_f⟩ :=
    exec_quadBucketSortCode (w := w) har ha3 ha3_k hP_pos Φ oddStart sl.code3 sl.val3 sl.nw3
      scr3 (scr3 + N3) (scr3 + N3 + B3) sl.totalSlots
      ⟨by simp [sl]; omega, by simp [sl],
        by simp [sl]; omega,
        by simp [sl, scr3, scr2, scr1]; omega,
        by dsimp only [N3, a3]; omega, by dsimp only [B3, m, a3]; omega,
        by dsimp only [B3, m, a3] at htot_eq ⊢; omega⟩
      w10 ((hw10_lt26 (qR 4) qd).trans hr_n) ((hw10_lt26 (qR 5) qd).trans hr_m)
      ((hw10_lt26 (qR 6) qd).trans hr_os) ((hw10_lt26 (qR 11) qd).trans hr_p)
      ((hw10_lt26 (qR 24) qd).trans hr_1) ((hw10_lt26 (qR 25) qd).trans hr_0)
      hw10_35 (by rw [hw10_36]; rfl) (by rw [hw10_37]; rfl) hw10_38 hw10_39 hw10_40
      (fun addr ha ↦ (congrFun hw10_mem_s2 _).trans (hs2_pos addr ha))
      (fun addr ha ↦ (congrFun hw10_mem_s2 _).trans (hs2_neg addr ha))
      (fun b _ ↦ (congrFun hw10_mem_s2 _).trans
        (hs2_ge_scr3 _ (by dsimp only [sl, scr3, scr2, scr1, N1, N2, B1, B2, a1, a2, m]; omega)))
      (hb _ (by have h1 := hPa_le a3 ha3_k; have h2 := haa_le a3 ha3_k; have h3 := hns_le a3 ha3_k
                dsimp only [m, a3] at h1 h2 h3 ⊢; omega))
  have hy_lt_c3 : ∀ s < sl.code3, y.mem (oddStart + 2 * s) = s2.mem (oddStart + 2 * s) :=
    fun s hs ↦ (hy_frame _ (by omega)).trans (congrFun hw10_mem_s2 _)
  have hpart_eq : ∀ {a bC bV bW : ℕ} {mem₁ mem₂ : ℕ → ℕ},
      (∀ v < P ^ a, mem₂ (oddStart + 2 * (bC + v)) = mem₁ (oddStart + 2 * (bC + v)) ∧
        mem₂ (oddStart + 2 * (bV + v)) = mem₁ (oddStart + 2 * (bV + v)) ∧
        mem₂ (oddStart + 2 * (bW + v)) = mem₁ (oddStart + 2 * (bW + v))) →
      QuadSortedPart Φ P a (fun v ↦ mem₁ (oddStart + 2 * (bC + v)))
        (fun v ↦ mem₁ (oddStart + 2 * (bV + v))) (fun v ↦ mem₁ (oddStart + 2 * (bW + v))) →
      QuadSortedPart Φ P a (fun v ↦ mem₂ (oddStart + 2 * (bC + v)))
        (fun v ↦ mem₂ (oddStart + 2 * (bV + v))) (fun v ↦ mem₂ (oddStart + 2 * (bW + v))) := by
    intro a bC bV bW m1 m2 hEq ⟨hb0, hs0, hz0, ha0, hc0⟩
    refine ⟨fun v hv ↦ by rw [(hEq v hv).2.1, (hEq v hv).2.2]; exact hb0 v hv,
      fun v hv h1 ↦ by
        rw [(hEq v hv).2.1] at h1; rw [(hEq v hv).1, (hEq v hv).2.2]; exact hs0 v hv h1,
      fun v hv h0 ↦ by rw [(hEq v hv).2.1] at h0; rw [(hEq v hv).2.2]; exact hz0 v hv h0,
      fun {u v} huv hv ↦ by
        rw [(hEq v hv).2.2, (hEq u (lt_of_le_of_lt huv hv)).2.2]; exact ha0 huv hv,
      fun hnP t ht ↦ by
        obtain ⟨v, hv, h1, h2, h3⟩ := hc0 hnP t ht
        exact ⟨v, hv, by rwa [(hEq v hv).2.1], by rwa [(hEq v hv).1], by rwa [(hEq v hv).2.2]⟩⟩
  have hstat : QuadStaticTables Φ D P k oddStart y.mem :=
    ⟨hD, hodd,
      fun addr ha ↦ (hy_lt_c3 addr (by simp [sl]; omega)).trans (hs2_pos addr ha),
      fun addr ha ↦ (hy_lt_c3 _ (by simp [sl]; omega)).trans (hs2_neg addr ha),
      hpart_eq (fun v hv ↦ ⟨hy_lt_c3 _ (by simp [sl] at hv ⊢; omega),
        hy_lt_c3 _ (by simp [sl] at hv ⊢; omega),
        hy_lt_c3 _ (by simp [sl] at hv ⊢; omega)⟩) hs2_sort1,
      hpart_eq (fun v hv ↦ ⟨hy_lt_c3 _ (by simp [sl] at hv ⊢; omega),
        hy_lt_c3 _ (by simp [sl] at hv ⊢; omega),
        hy_lt_c3 _ (by simp [sl] at hv ⊢; omega)⟩) hs2_sort2,
      hy_sort3⟩
  have eAll := es12 (ew1.seq (ew2.seq (ew3.seq (ew4.seq (ew5.seq (ew6.seq (ew7.seq (ew8.seq
    (ew9.seq (ew10.seq es3))))))))))
  refine ⟨y, eAll.mono (by
      have h3 : 12 * (a3 + a3 * a3) + 5 * a3 + 50 + 35 ≤ T_s := by
        have := haa_le a3 ha3_k; dsimp [T_s]; omega
      have m3 := Nat.mul_le_mul_right (P ^ a3 + 1) h3
      have hsum : T_s * (P ^ a1 + P ^ a2 + 2) + T_s * (P ^ a3 + 1) =
          T_s * (P ^ a1 + P ^ a2 + P ^ a3 + 3) := by ring
      dsimp only [m, a1, a2, a3, T_s] at hsum m3 ⊢; omega),
    hstat,
    fun a ↦ (hy_frame (2 * a) (by omega)).trans ((congrFun hw10_mem_s2 _).trans (hs2_even a)),
    fun s hs ↦ (hy_frame _ (by dsimp only [B3, m, a3] at htot_eq hs ⊢; omega)).trans
      ((congrFun hw10_mem_s2 _).trans (hs2_ge_scr3 s (by
        dsimp only [sl, scr3, scr2, scr1, N1, N2, B1, B2, B3, a1, a2, a3, m] at htot_eq hs ⊢
        omega))),
    fun reg hlt ↦ (hy_f reg hlt).trans (hw10_lt26 reg hlt)⟩

private lemma exec_quadInitPhaseC {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (Φ : CSPInstance F)
    (x : Data (quadBankSize F k)) (hx_stat : QuadStaticTables Φ D P k oddStart x.mem)
    (hx_even : ∀ a, x.mem (2 * a) = 0)
    (hx_odd_hi : ∀ s, (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots ≤ s →
      x.mem (oddStart + 2 * s) = 0)
    (hr_n : x.regs (qR 4) =
      Φ.n) (hr_m : x.regs (qR 5) = Φ.constraints.length)
    (hr_os : x.regs (qR 6) = oddStart)
    (hr_n1 : x.regs (qR 20) =
      P ^ quadA1 k) (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) =
      1) (hr_0 : x.regs (qR 25) = 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      (k + k * k) * 200 + 40)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k
    let oddLogBase := oddStart + 2 * sl.totalSlots
    ∃ y : Data R,
      ExecWithin w (quadInitPhaseCCode F k) x y (84 * D_cap + 45) ∧
      QuadStaticTables Φ D P k oddStart y.mem ∧
      (∀ a, y.mem (2 * a) = 0) ∧
      (∀ b, oddLogBase ≤ 2 * b + 1 → y.mem (2 * b + 1) = 0) ∧
      (∀ i < 12 * D_cap, y.mem (oddStart + 2 * (sl.prev1 + i)) = 0) ∧
      y.regs (qR 1) = oddLogBase ∧
      y.regs (qR 2) = 1 ∧ y.regs (qR 3) = 0 ∧
      y.regs (qR 10) = 0 ∧ y.regs (qR 13) = 0 ∧
      y.regs (qR 14) = 0 ∧ y.regs (qR 15) = 0 ∧
      y.regs (qR 16) = 1 ∧ y.regs (qR 17) = 0 ∧
      y.regs (qR 18) = 0 ∧ y.regs (qR 19) = 0 ∧
      ∀ reg : Fin R, reg.val ∈ ({4, 5, 6, 7, 8, 9, 11, 12, 20, 21, 22, 23, 24, 25} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R sl D_cap oddLogBase
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let m := Φ.constraints.length
  let N1 := P ^ a1; let N2 := P ^ a2; let N3 := P ^ a3
  let C_b64 := ((a1 + a1 * a1) + (a2 + a2 * a2) + (a3 + a3 * a3)) * 64
  have hCb_le : C_b64 ≤ (k + k * k) * 200 := by
    have ⟨hA1, hA2, hA3⟩ := quadA_eq k
    have : a1 ≤ k ∧ a2 ≤ k ∧ a3 ≤ k := by dsimp [a1, a2, a3]; omega
    dsimp only [C_b64]; nlinarith
  have htot_eq : sl.totalSlots = sl.sortScratch + N1 + N2 + N3 + (C_b64 * m + 16) := by
    simp only [sl, mkQuadSlots_totalSlots, mkQuadSlots_sortScratch, N1, N2, N3, C_b64,
      quadNodeShift_eq]; ring
  have hscr_eq : sl.sortScratch = sl.prev1 + 12 * D_cap := by
    simp only [sl, mkQuadSlots_sortScratch, mkQuadSlots_prev1, D_cap]; ring
  have hb : ∀ v ≤ oddStart + 2 * sl.totalSlots + (k + k * k) * 200 + 40, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let rOddBase : Fin R := qR 1; let rCont : Fin R := qR 2; let rBest : Fin R := qR 3
  let rM : Fin R := qR 5; let rOddStart : Fin R := qR 6; let rCurD : Fin R := qR 10
  let rW12 : Fin R := qR 13; let rW23 : Fin R := qR 14; let rW13 : Fin R := qR 15
  let rPrevLen : Fin R := qR 16; let rBIdx : Fin R := qR 17; let rCIdx : Fin R := qR 18
  let rActLen : Fin R := qR 19; let rN1 : Fin R := qR 20; let rN2 : Fin R := qR 21
  let rN3 : Fin R := qR 22; let rDCap : Fin R := qR 23; let rOne : Fin R := qR 24
  let rZero : Fin R := qR 25; let rIdx : Fin R := qR 26; let rBase : Fin R := qR 27
  let rLen : Fin R := qR 28; let rCurScr : Fin R := qR 30; let rCurB : Fin R := qR 31
  let rSlot : Fin R := qR 32; let rVal : Fin R := qR 33
  let rTmp : Fin R := (qR 34)
  obtain ⟨u0, eu0, hu0_m, hu0_base, _, hu0_scr, hu0_f⟩ :=
    exec_quadSetBaseScrCode (w := w) Φ.n Φ.constraints.length P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hb _ (by dsimp only [sl]; omega))
  let u1 := u0.set rVal 12; let u2 := u1.set rLen (12 * D_cap)
  let u3 := u2.set rCurB C_b64; let u4 := u3.set rCurB (C_b64 * m)
  let u5 := u4.set rVal 16; let u6 := u5.set rCurB (C_b64 * m + 16)
  let u7 := u6.set rCurScr (sl.sortScratch + N1)
  let u8 := u7.set rCurScr (sl.sortScratch + N1 + N2)
  let u9 := u8.set rCurScr (sl.sortScratch + N1 + N2 + N3)
  let u10 := u9.set rCurScr sl.totalSlots
  let u11 := u10.set rCurScr (2 * sl.totalSlots)
  let u12 := u11.set rOddBase oddLogBase
  have e1 : ExecWithin (B := .standard) w (.op (.const rVal 12)) u0 u1 1 :=
    ExecWithin.const (hb 12 (by omega))
  have e2 : ExecWithin w (.op (.bin .mul rLen rVal rDCap)) u1 u2 1 :=
    exec_bin_q .mul rLen rVal rDCap u1 (12 * D_cap)
      (by simp [u1, rVal, rDCap, Fin.ext_iff,
        hu0_f rDCap qd,
            hr_dc, BinOp.eval, D_cap])
      (hb _ (by omega))
  have e3 : ExecWithin (B := .standard) w (.op (.const rCurB C_b64)) u2 u3 1 :=
    ExecWithin.const (hb C_b64 (by omega))
  have e4 : ExecWithin w (.op (.bin .mul rCurB rCurB rM)) u3 u4 1 :=
    exec_bin_q .mul rCurB rCurB rM u3 (C_b64 * m)
      (by simp [u3, u2, u1, rCurB, rM, rLen, rVal, Fin.ext_iff,
            hu0_f rM qd, hr_m, BinOp.eval, m])
      (hb _ (by omega))
  have e5 : ExecWithin (B := .standard) w (.op (.const rVal 16)) u4 u5 1 :=
    ExecWithin.const (hb 16 (by omega))
  have e6 : ExecWithin w (.op (.bin .add rCurB rCurB rVal)) u5 u6 1 :=
    exec_bin_q .add rCurB rCurB rVal u5 (C_b64 * m + 16)
      (by simp [u5, u4, rCurB, rVal, Fin.ext_iff, BinOp.eval])
      (hb _ (by omega))
  have e7 : ExecWithin w (.op (.bin .add rCurScr rCurScr rN1)) u6 u7 1 :=
    exec_bin_q .add rCurScr rCurScr rN1 u6 (sl.sortScratch + N1)
      (by simp [u6, u5, u4, u3, u2, u1, rCurScr, rN1, rCurB, rVal, rLen, Fin.ext_iff, hu0_scr,
        hu0_f rN1 qd, hr_n1, BinOp.eval, N1, a1]; rfl)
      (hb _ (by omega))
  have e8 : ExecWithin w (.op (.bin .add rCurScr rCurScr rN2)) u7 u8 1 :=
    exec_bin_q .add rCurScr rCurScr rN2 u7 (sl.sortScratch + N1 + N2)
      (by simp [u7, u6, u5, u4, u3, u2, u1, rCurScr, rN2, rCurB, rVal, rLen, Fin.ext_iff,
        hu0_f rN2 qd, hr_n2, BinOp.eval, N2, a2])
      (hb _ (by omega))
  have e9 : ExecWithin w (.op (.bin .add rCurScr rCurScr rN3)) u8 u9 1 :=
    exec_bin_q .add rCurScr rCurScr rN3 u8 (sl.sortScratch + N1 + N2 + N3)
      (by simp [u8, u7, u6, u5, u4, u3, u2, u1, rCurScr, rN3, rCurB, rVal, rLen, Fin.ext_iff,
        hu0_f rN3 qd, hr_n3, BinOp.eval, N3, a3])
      (hb _ (by omega))
  have e10 : ExecWithin w (.op (.bin .add rCurScr rCurScr rCurB)) u9 u10 1 :=
    exec_bin_q .add rCurScr rCurScr rCurB u9 sl.totalSlots
      (by simp [u9, u8, u7, u6, rCurScr, rCurB, Fin.ext_iff, BinOp.eval,
            htot_eq])
      (hb _ (by omega))
  have e11 : ExecWithin w (.op (.bin .add rCurScr rCurScr rCurScr)) u10 u11 1 :=
    exec_bin_q .add rCurScr rCurScr rCurScr u10 (2 * sl.totalSlots)
      (by simp [u10, BinOp.eval]; omega) (hb _ (by omega))
  have e12 : ExecWithin w (.op (.bin .add rOddBase rOddStart rCurScr)) u11 u12 1 :=
    exec_bin_q .add rOddBase rOddStart rCurScr u11 oddLogBase
      (by simp [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, rOddStart, rCurScr, rCurB, rVal, rLen,
        Fin.ext_iff, hu0_f rOddStart qd, hr_os,
              BinOp.eval,
            oddLogBase])
      (hb _ (by dsimp [oddLogBase]; omega))
  have hu12_lt26 : ∀ reg : Fin R, reg.val < 26 → reg ≠ rOddBase → u12.regs reg = x.regs reg :=
    fun reg hlt hne1 ↦ by
      have : reg.val ≠ 30 ∧ reg.val ≠ 31 ∧ reg.val ≠ 33 ∧ reg.val ≠ 28 := by omega
      simp only [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Data.set_regs,
        Function.update_of_ne hne1, Function.update_apply, Fin.ext_iff,
        rCurScr, rCurB, rVal, rLen, this, ↓reduceIte]
      exact hu0_f reg (Or.inl hlt)
  obtain ⟨z1, ez1, hz1_z, hz1_out, hz1_f⟩ :=
    exec_zeroOddSlotsCode (w := w) oddStart sl.prev1 (12 * D_cap) u12
      ((hu12_lt26 (qR 6) qd (finR_ne)).trans hr_os)
      ((hu12_lt26 (qR 24) qd (finR_ne)).trans hr_1)
      ((hu12_lt26 (qR 25) qd (finR_ne)).trans hr_0)
      (by simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, rOddBase, rCurScr,
            rCurB, rVal, rLen, Fin.ext_iff, hu0_base]; rfl)
      (by simp [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, rLen, rOddBase, rCurScr,
            rCurB, rVal, Fin.ext_iff])
      (hb _ (by omega))
  let c1 := z1.set rBest 0; let c2 := c1.set rCurD 0; let c3 := c2.set rW12 0
  let c4 := c3.set rW23 0; let c5 := c4.set rW13 0; let c6 := c5.set rPrevLen 1
  let c7 := c6.set rBIdx 0; let c8 := c7.set rCIdx 0; let c9 := c8.set rActLen 0
  let y := c9.set rCont 1
  have ec1 : ExecWithin (B := .standard) w (.op (.const rBest 0)) z1 c1 1 :=
    ExecWithin.const (fits_zero w)
  have ec2 : ExecWithin (B := .standard) w (.op (.const rCurD 0)) c1 c2 1 :=
    ExecWithin.const (fits_zero w)
  have ec3 : ExecWithin (B := .standard) w (.op (.const rW12 0)) c2 c3 1 :=
    ExecWithin.const (fits_zero w)
  have ec4 : ExecWithin (B := .standard) w (.op (.const rW23 0)) c3 c4 1 :=
    ExecWithin.const (fits_zero w)
  have ec5 : ExecWithin (B := .standard) w (.op (.const rW13 0)) c4 c5 1 :=
    ExecWithin.const (fits_zero w)
  have ec6 : ExecWithin (B := .standard) w (.op (.const rPrevLen 1)) c5 c6 1 :=
    ExecWithin.const (hb 1 (by omega))
  have ec7 : ExecWithin (B := .standard) w (.op (.const rBIdx 0)) c6 c7 1 :=
    ExecWithin.const (fits_zero w)
  have ec8 : ExecWithin (B := .standard) w (.op (.const rCIdx 0)) c7 c8 1 :=
    ExecWithin.const (fits_zero w)
  have ec9 : ExecWithin (B := .standard) w (.op (.const rActLen 0)) c8 c9 1 :=
    ExecWithin.const (fits_zero w)
  have ec10 : ExecWithin (B := .standard) w (.op (.const rCont 1)) c9 y 1 :=
    ExecWithin.const (hb 1 (by omega))
  have eAll := eu0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
    (e10.seq (e11.seq (e12.seq (ez1.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq
      (ec7.seq (ec8.seq (ec9.seq ec10))))))))))))))))))))))
  have hy_mem_z1 : y.mem = z1.mem := rfl
  have hodd : oddStart % 2 = 1 := hx_stat.oddStart_odd
  refine ⟨y, eAll.mono (by omega),
    hx_stat.of_mem_agree (fun s hs ↦
      (hz1_out _ (fun i _ ↦ by dsimp only [sl] at *; omega)).trans (congrFun hu0_m _)),
    fun a ↦ (hz1_out (2 * a) (fun i _ ↦ by omega)).trans ((congrFun hu0_m _).trans (hx_even a)),
    fun b hb_odd ↦ ?_,
    hz1_z,
    by simp [y, c9, c8, c7, c6, c5, c4, c3, c2, c1, rOddBase, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, rW13, rW23, rW12, rCurD, rBest, Fin.ext_iff,
         hz1_f rOddBase qd, u12],
    by simp [y, rCont],
    by simp [y, c9, c8, c7, c6, c5, c4, c3, c2, c1, rBest, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, rW13, rW23, rW12, rCurD, Fin.ext_iff],
    by simp [y, c9, c8, c7, c6, c5, c4, c3, c2, rCurD, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, rW13, rW23, rW12, Fin.ext_iff],
    by simp [y, c9, c8, c7, c6, c5, c4, c3, rW12, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, rW13, rW23, Fin.ext_iff],
    by simp [y, c9, c8, c7, c6, c5, c4, rW23, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, rW13, Fin.ext_iff],
    by simp [y, c9, c8, c7, c6, c5, rW13, rCont, rActLen, rCIdx, rBIdx,
         rPrevLen, Fin.ext_iff],
    by simp [y, c9, c8, c7, c6, rPrevLen, rCont, rActLen, rCIdx, rBIdx, Fin.ext_iff],
    by simp [y, c9, c8, c7, rBIdx, rCont, rActLen, rCIdx, Fin.ext_iff],
    by simp [y, c9, c8, rCIdx, rCont, rActLen, Fin.ext_iff],
    by simp [y, c9, rActLen, rCont, Fin.ext_iff],
    fun reg hmem ↦ ?_⟩
  · let s := (2 * b + 1 - oddStart) / 2
    have hs_eq : oddStart + 2 * s = 2 * b + 1 := by dsimp [oddLogBase] at hb_odd; omega
    have hs_ge : sl.totalSlots ≤ s := by dsimp [oddLogBase] at hb_odd; omega
    rw [hy_mem_z1, ← hs_eq, hz1_out _ (fun i hi ↦ by omega)]
    exact (congrFun hu0_m _).trans (hx_odd_hi s hs_ge)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlt26 : reg.val < 26 := by omega
    have hne : reg.val ≠ 1 ∧ reg.val ≠ 2 ∧ reg.val ≠ 3 ∧ reg.val ≠ 10 ∧ reg.val ≠ 13 ∧
        reg.val ≠ 14 ∧ reg.val ≠ 15 ∧ reg.val ≠ 16 ∧ reg.val ≠ 17 ∧ reg.val ≠ 18 ∧
        reg.val ≠ 19 := by omega
    simp only [y, c9, c8, c7, c6, c5, c4, c3, c2, c1, Data.set_regs, Function.update_apply,
      Fin.ext_iff, rCont, rActLen, rCIdx, rBIdx, rPrevLen, rW13, rW23, rW12, rCurD, rBest,
      hne, ↓reduceIte]
    exact (hz1_f reg hlt26).trans (hu12_lt26 reg hlt26 (fun e ↦ hne.1 (congrArg Fin.val e)))

private lemma quadInit_B_top_bounds {F : ConstraintFamily} {k P : ℕ} (hk : 3 ≤ k)
    (Φ : CSPInstance F) (hP_lt2n : P < 2 * Φ.n) :
    let m := Φ.constraints.length; let R_max := familyMaxArity F
    let endDirty := (encodeCSPInstance Φ).length + 1 + 2 * (Φ.n + 1) ^ 2
    let oddStart := 2 * endDirty + 1; let sl := mkQuadSlots Φ.n m P k
    let B_top := (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k
    k + 1 ≤ B_top ∧
    oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + (k + k * k) * 64 * m + (k + k * k) * 64 +
      P ^ k + 60 ≤ B_top ∧
    oddStart + 2 * sl.totalSlots + (k + k * k) * 200 + 40 ≤ B_top := by
  intro m R_max endDirty oddStart sl B_top
  let U := (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k
  have hB_eq : B_top = (4 ^ R_max + R_max + F.length + 200) * 64 * U := by
    dsimp only [B_top, U]; ring
  have hsc_ge : Φ.n + m + F.length + R_max + 3 ≤ Φ.scale := le_rfl
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk2_pos : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (by omega)
  have hsp_pos : 1 ≤ (Φ.scale + 3) ^ k := Nat.one_le_pow k _ (by omega)
  have hU_pos : 1 ≤ U := Nat.mul_pos (Nat.mul_pos hk2_pos h2k_pos) hsp_pos
  have hpow1_2 : Φ.scale + 3 ≤ (Φ.scale + 3) ^ 2 := Nat.le_self_pow (by decide) _
  have hpow2_k : (Φ.scale + 3) ^ 2 ≤ (Φ.scale + 3) ^ k :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hP_pow : ∀ e ≤ k, P ^ e ≤ 2 ^ k * (Φ.scale + 3) ^ k := fun e he ↦
    ((Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)).trans_eq
      (Nat.mul_pow 2 (Φ.scale + 3) k)
  have h2kS_le_U : 2 ^ k * (Φ.scale + 3) ^ k ≤ U := by
    rw [show U = (k + 1) ^ 2 * (2 ^ k * (Φ.scale + 3) ^ k) by dsimp only [U]; ring]
    exact Nat.le_mul_of_pos_left _ hk2_pos
  have hS_le_U : (Φ.scale + 3) ^ k ≤ U := (Nat.le_mul_of_pos_left _ h2k_pos).trans h2kS_le_U
  have hk2S_le_U : (k + 1) ^ 2 * (Φ.scale + 3) ^ k ≤ U := by
    rw [show U = 2 ^ k * ((k + 1) ^ 2 * (Φ.scale + 3) ^ k) by dsimp only [U]; ring]
    exact Nat.le_mul_of_pos_left _ h2k_pos
  have hk2_le_U : (k + 1) ^ 2 ≤ U :=
    (Nat.le_mul_of_pos_right _ h2k_pos).trans (Nat.le_mul_of_pos_right _ hsp_pos)
  have hlen_le : (encodeCSPInstance Φ).length ≤ 2 + (R_max + 1) * m :=
    length_encodeCSPInstance_le Φ
  have hodd_le : oddStart ≤ (2 * R_max + 10) * U := by
    have hinp : (encodeCSPInstance Φ).length + 1 ≤ (R_max + 2) * (Φ.scale + 3) := by
      have : (R_max + 1) * m ≤ (R_max + 1) * (Φ.scale + 3) := Nat.mul_le_mul_left _ (by omega)
      calc (encodeCSPInstance Φ).length + 1 ≤ 3 + (R_max + 1) * m := by omega
        _ ≤ (Φ.scale + 3) + (R_max + 1) * (Φ.scale + 3) := Nat.add_le_add (by omega) this
        _ = (R_max + 2) * (Φ.scale + 3) := by ring
    have hinp2 : (encodeCSPInstance Φ).length + 1 ≤ (R_max + 2) * (Φ.scale + 3) ^ 2 :=
      hinp.trans (Nat.mul_le_mul_left _ hpow1_2)
    have hcSz : (Φ.n + 1) ^ 2 ≤ (Φ.scale + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ (Φ.scale + 3) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hodd2 : oddStart ≤ (2 * R_max + 10) * (Φ.scale + 3) ^ 2 := by
      dsimp only [oddStart, endDirty]
      calc 2 * ((encodeCSPInstance Φ).length + 1 + 2 * (Φ.n + 1) ^ 2) + 1
          ≤ 2 * ((R_max + 2) * (Φ.scale + 3) ^ 2 + 2 * (Φ.scale + 3) ^ 2) + (Φ.scale + 3) ^ 2 := by
            omega
        _ = (2 * R_max + 9) * (Φ.scale + 3) ^ 2 := by ring
        _ ≤ (2 * R_max + 10) * (Φ.scale + 3) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    exact hodd2.trans ((Nat.mul_le_mul_left _ hpow2_k).trans (Nat.mul_le_mul_left _ hS_le_U))
  have hsl_le : sl.totalSlots ≤ 260 * U := by
    obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
    have hP1 := (hP_pow (quadA1 k) (by omega)).trans h2kS_le_U
    have hP2 := (hP_pow (quadA2 k) (by omega)).trans h2kS_le_U
    have hP3 := (hP_pow (quadA3 k) (by omega)).trans h2kS_le_U
    have hP23 : P ^ quadA2 k * P ^ quadA3 k ≤ U := by
      rw [← Nat.pow_add]; exact (hP_pow _ (by omega)).trans h2kS_le_U
    have hP13 : P ^ quadA1 k * P ^ quadA3 k ≤ U := by
      rw [← Nat.pow_add]; exact (hP_pow _ (by omega)).trans h2kS_le_U
    have hP12 : P ^ quadA1 k * P ^ quadA2 k ≤ U := by
      rw [← Nat.pow_add]; exact (hP_pow _ (by omega)).trans h2kS_le_U
    have hcSz : (Φ.n + 1) ^ 2 ≤ U :=
      ((Nat.pow_le_pow_left (by omega) 2).trans hpow2_k).trans hS_le_U
    have hm_S : m ≤ (Φ.scale + 3) ^ k := (by omega : m ≤ Φ.scale + 3).trans (hpow1_2.trans hpow2_k)
    have hns : ∀ a ≤ k, 2 * quadNodeShift m a + 2 ≤ 34 * U := fun a ha ↦ by
      have haa : a + a * a ≤ (k + 1) ^ 2 := by clear * - ha; nlinarith
      rw [quadNodeShift_eq]
      calc 2 * ((a + a * a) * (16 * m)) + 2 = 32 * ((a + a * a) * m) + 2 := by ring
        _ ≤ 32 * ((k + 1) ^ 2 * (Φ.scale + 3) ^ k) + 2 * U :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul haa hm_S)) (by omega)
        _ ≤ 32 * U + 2 * U := Nat.add_le_add (Nat.mul_le_mul_left _ hk2S_le_U) le_rfl
        _ = 34 * U := by ring
    have hB1 := hns (quadA1 k) (by omega); have hB2 := hns (quadA2 k) (by omega)
    have hB3 := hns (quadA3 k) (by omega)
    have htot_form : sl.totalSlots = 2 * (Φ.n + 1) ^ 2 + 4 * P ^ quadA1 k + 4 * P ^ quadA2 k +
        4 * P ^ quadA3 k + 12 * (P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
          P ^ quadA1 k * P ^ quadA2 k) +
        2 * (2 * quadNodeShift m (quadA1 k) + 2) + 2 * (2 * quadNodeShift m (quadA2 k) + 2) +
        2 * (2 * quadNodeShift m (quadA3 k) + 2) + 4 := by
      simp only [sl, mkQuadSlots_totalSlots]; ring
    rw [htot_form]; omega
  have hkk : k + k * k ≤ (k + 1) ^ 2 := by clear * -; nlinarith
  have hm_S : m ≤ (Φ.scale + 3) ^ k := (by omega : m ≤ Φ.scale + 3).trans (hpow1_2.trans hpow2_k)
  have hcSz : (Φ.n + 1) ^ 2 ≤ U :=
    ((Nat.pow_le_pow_left (by omega) 2).trans hpow2_k).trans hS_le_U
  have hPk : P ^ k ≤ U := (hP_pow k le_rfl).trans h2kS_le_U
  have hkm : (k + k * k) * 64 * m ≤ 64 * U := by
    calc (k + k * k) * 64 * m = 64 * ((k + k * k) * m) := by ring
      _ ≤ 64 * ((k + 1) ^ 2 * (Φ.scale + 3) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hkk hm_S)
      _ ≤ 64 * U := Nat.mul_le_mul_left _ hk2S_le_U
  have hk64 : (k + k * k) * 64 ≤ 64 * U :=
    (Nat.mul_le_mul_right 64 hkk).trans
      ((Nat.mul_comm _ 64).le.trans (Nat.mul_le_mul_left 64 hk2_le_U))
  have hk200 : (k + k * k) * 200 ≤ 200 * U :=
    (Nat.mul_le_mul_right 200 hkk).trans
      ((Nat.mul_comm _ 200).le.trans (Nat.mul_le_mul_left 200 hk2_le_U))
  have h4R_pos : 1 ≤ 4 ^ R_max := Nat.one_le_pow _ _ (by decide)
  rw [hB_eq]
  have hcoeff1 : (2 * R_max + 740) * U ≤ (4 ^ R_max + R_max + F.length + 200) * 64 * U :=
    Nat.mul_le_mul_right U (by omega)
  have hcoeff2 : (2 * R_max + 780) * U ≤ (4 ^ R_max + R_max + F.length + 200) * 64 * U :=
    Nat.mul_le_mul_right U (by omega)
  refine ⟨(by clear * -; nlinarith : k + 1 ≤ (k + 1) ^ 2).trans (hk2_le_U.trans
      (Nat.le_mul_of_pos_left U (by omega))),
    ((by omega : _ ≤ (2 * R_max + 10) * U + 730 * U).trans_eq (by ring)).trans hcoeff1,
    ((by omega : _ ≤ (2 * R_max + 10) * U + 770 * U).trans_eq (by ring)).trans hcoeff2⟩

/-- Main-case (`3 ≤ k ≤ Φ.n`) execution certificate for `quadInitCode0`: produces clean even
memory, clean odd memory `≥ oddLogBase`, populated `QuadStaticTables Φ D P k oddStart`, zeroed
active-box / diagonal workspace `[sl.prev1, sl.sortScratch)`, and initialized registers `0..25`. -/
theorem exec_quadInitCode0_ge {F : ConstraintFamily} {k w : ℕ} (hk : 3 ≤ k)
    (har : familyMaxArity F ≤ 2) (Φ : CSPInstance F) (hkn : k ≤ Φ.n)
    (hfit : Fits w ((4 ^ familyMaxArity F + familyMaxArity F + F.length + 200) * 64 *
      (k + 1) ^ 2 * 2 ^ k * (Φ.scale + 3) ^ k)) :
    let W := max (familyMaxArity F) 2
    let R := quadBankSize F k
    let inp := encodeCSPInstance Φ
    let endDirty := inp.length + 1 + 2 * (Φ.n + 1) ^ 2
    let oddStart := 2 * endDirty + 1
    let m := Φ.constraints.length
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
    let C_p1 := 2 ^ familyMaxArity F * T_sub + 12 * F.length + 30
    let T_s := 12 * (k + k * k) + 5 * k + 90
    ∃ (D P : ℕ) (y : Data R),
      let sl := mkQuadSlots Φ.n m P k
      let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
        P ^ quadA1 k * P ^ quadA2 k
      let oddLogBase := oddStart + 2 * sl.totalSlots
      2 ≤ D ∧ P = 2 ^ D ∧ Φ.n ≤ P ∧ 2 ^ (D - 1) < Φ.n ∧
      ExecWithin w (quadInitCode0 F k hk) (.init inp) y
        (C_p1 * (m + 1) + 18 * (Φ.n + 1) ^ 2 + 4 * endDirty + 12 * Φ.n +
          T_s * (P ^ quadA1 k + P ^ quadA2 k + P ^ quadA3 k + 3) +
          20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
            2 * quadNodeShift m (quadA3 k) + 9) + 84 * D_cap + 5 * k + 330) ∧
      QuadStaticTables Φ D P k oddStart y.mem ∧
      (∀ a, y.mem (2 * a) = 0) ∧
      (∀ b, oddLogBase ≤ 2 * b + 1 → y.mem (2 * b + 1) = 0) ∧
      (∀ i < 12 * D_cap, y.mem (oddStart + 2 * (sl.prev1 + i)) = 0) ∧
      y.regs (qR 1) = oddLogBase ∧ y.regs (qR 2) = 1 ∧ y.regs (qR 3) = 0 ∧ y.regs (qR 4) = Φ.n ∧
      y.regs (qR 5) = m ∧ y.regs (qR 6) = oddStart ∧
      y.regs (qR 7) = brutePosCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) ∧
      y.regs (qR 8) =
        bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) + quadTotalShift F k m ∧
      y.regs (qR 9) = D ∧ y.regs (qR 10) = 0 ∧ y.regs (qR 11) = P ∧ y.regs (qR 12) = P / 2 ∧
      y.regs (qR 13) = 0 ∧ y.regs (qR 14) = 0 ∧ y.regs (qR 15) = 0 ∧ y.regs (qR 16) = 1 ∧
      y.regs (qR 17) = 0 ∧ y.regs (qR 18) = 0 ∧ y.regs (qR 19) = 0 ∧
      y.regs (qR 20) = P ^ quadA1 k ∧ y.regs (qR 21) = P ^ quadA2 k ∧
      y.regs (qR 22) = P ^ quadA3 k ∧ y.regs (qR 23) = D_cap ∧
      y.regs (qR 24) = 1 ∧ y.regs (qR 25) = 0 := by
  intro W R inp endDirty oddStart m T_sub C_p1 T_s
  let rN : Fin R := qR 4; let rOne : Fin R := qR 24; let rVal : Fin R := qR 33
  let x0 : Data R := .init inp
  have hx0_m1 : x0.mem 1 = Φ.n := init_mem_encodeCSPInstance_one Φ
  let a1 := x0.set rOne 1; let a2 := a1.set rN Φ.n; let a3 := a2.set rVal k
  obtain ⟨D, P, yA, hD2, hP_eq, hnP, hDprev, eyA, hyA_pos, hyA_neg, hyA_even, hyA_odd,
    hyA_n, hyA_m, hyA_os, hyA_pe, hyA_ns, hyA_d, hyA_p, hyA_sn, hyA_n1, hyA_n2, hyA_n3,
    hyA_dc, hyA_1, hyA_0⟩ := exec_quadInitPhaseA hk Φ hkn a3 rfl hfit
  have hP_lt2n : P < 2 * Φ.n := by
    rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]; omega
  obtain ⟨hk1_le, hB_le, hC_le⟩ := quadInit_B_top_bounds hk Φ hP_lt2n
  have ea1 : ExecWithin (B := .standard) w (.op (.const rOne 1)) x0 a1 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  have ea2 : ExecWithin (B := .standard) w (.op (.load rN rOne)) a1 a2 1 :=
    exec_load_q rN rOne a1 Φ.n (by simp [a1, hx0_m1])
  have ea3 : ExecWithin (B := .standard) w (.op (.const rVal k)) a2 a3 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  have hc_nlt : ¬Cond.Holds (.lt rN rVal) a3 := by
    simp [Cond.holds_lt, a3, a2, rN, rVal, Fin.ext_iff]; omega
  obtain ⟨yB, eyB, hyB_stat, hyB_even, hyB_odd, hyB_f⟩ :=
    exec_quadInitPhaseB hk har Φ ⟨hD2, hP_eq, hnP, hDprev⟩ (by omega) yA
      hyA_pos hyA_neg hyA_even hyA_odd hyA_n hyA_m hyA_os hyA_p hyA_n1 hyA_n2 hyA_n3 hyA_dc
      hyA_1 hyA_0 (hfit.of_le hB_le)
  obtain ⟨y, eyC, hy_stat, hy_even, hy_oddLog, hy_z12, hy_ob, hy_ct, hy_b, hy_cd, hy_w12, hy_w23,
    hy_w13, hy_pl, hy_bi, hy_ci, hy_al, hy_keep⟩ :=
    exec_quadInitPhaseC Φ yB hyB_stat hyB_even hyB_odd
      ((hyB_f (qR 4) qd).trans hyA_n)
      ((hyB_f (qR 5) qd).trans hyA_m)
      ((hyB_f (qR 6) qd).trans hyA_os)
      ((hyB_f (qR 20) qd).trans hyA_n1)
      ((hyB_f (qR 21) qd).trans hyA_n2)
      ((hyB_f (qR 22) qd).trans hyA_n3)
      ((hyB_f (qR 23) qd).trans hyA_dc)
      ((hyB_f (qR 24) qd).trans hyA_1)
      ((hyB_f (qR 25) qd).trans hyA_0)
      (hfit.of_le hC_le)
  have eMain := eyA.seq (eyB.seq eyC)
  have eAll : ExecWithin w (quadInitCode0 F k hk) x0 y _ :=
    ea1.seq (ea2.seq (ea3.seq (alg_branch_neg hc_nlt eMain)))
  refine ⟨D, P, y, hD2, hP_eq, hnP, hDprev,
    eAll.mono (by dsimp only [m, inp, C_p1, T_s, T_sub, W, endDirty]; omega),
    hy_stat, hy_even, hy_oddLog, hy_z12, hy_ob, hy_ct, hy_b,
    (hy_keep (qR 4) qd).trans ((hyB_f (qR 4) qd).trans hyA_n),
    (hy_keep (qR 5) qd).trans ((hyB_f (qR 5) qd).trans hyA_m),
    (hy_keep (qR 6) qd).trans ((hyB_f (qR 6) qd).trans hyA_os),
    (hy_keep (qR 7) qd).trans ((hyB_f (qR 7) qd).trans hyA_pe),
    (hy_keep (qR 8) qd).trans ((hyB_f (qR 8) qd).trans hyA_ns),
    (hy_keep (qR 9) qd).trans ((hyB_f (qR 9) qd).trans hyA_d),
    hy_cd,
    (hy_keep (qR 11) qd).trans ((hyB_f (qR 11) qd).trans hyA_p),
    (hy_keep (qR 12) qd).trans ((hyB_f (qR 12) qd).trans hyA_sn),
    hy_w12, hy_w23, hy_w13, hy_pl, hy_bi, hy_ci, hy_al,
    (hy_keep (qR 20) qd).trans ((hyB_f (qR 20) qd).trans hyA_n1),
    (hy_keep (qR 21) qd).trans ((hyB_f (qR 21) qd).trans hyA_n2),
    (hy_keep (qR 22) qd).trans ((hyB_f (qR 22) qd).trans hyA_n3),
    (hy_keep (qR 23) qd).trans ((hyB_f (qR 23) qd).trans hyA_dc),
    (hy_keep (qR 24) qd).trans ((hyB_f (qR 24) qd).trans hyA_1),
    (hy_keep (qR 25) qd).trans ((hyB_f (qR 25) qd).trans hyA_0)⟩

end Papers.arxiv_2505_17314

end
