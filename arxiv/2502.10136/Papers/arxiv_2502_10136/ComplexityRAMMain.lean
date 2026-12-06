module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Vesna Iršič Chenoweth, Andrej
   Taranenko, "The radius capture number", arXiv:2502.10136, https://arxiv.org/abs/2502.10136.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.RegisterMachine
public import Papers.arxiv_2502_10136.ComplexityRAMCore
public import Papers.arxiv_2502_10136.ComplexityRAMBFS
public import Papers.arxiv_2502_10136.ComplexityRAM

import Mathlib.Tactic.Ring

/-!
# Formal Unit-Cost RAM $O(n^5)$ and $O(n^6)$ Complexity Theorems

Constructs top-level unit-cost Random-Access Machine programs (`PaperLib.Computability.RAMProgram`)
and proves explicit polynomial step-count bounds matching Corollary 5
(`main.tex:143–152`) and the $O(n^5)$ decision subroutine from `[BCP-2010]`:

* `Papers.arxiv_2502_10136.winCheckBlock` and `Papers.arxiv_2502_10136.winCheckBlock_exitsWithin`:
  deciding `isRadiusCaptureWinAdj n adj k` in $O(n^5)$ steps.
* `Papers.arxiv_2502_10136.isRadiusCaptureWinRAMProg` and
  `Papers.arxiv_2502_10136.decidesInTime_isRadiusCaptureWin_O_n5`: explicit `RAMProgram`
  deciding `isRadiusCaptureWinLanguage` ($c_k(G) \le 1$) in at most `200 * n^5 + 40` RAM steps.
* `Papers.arxiv_2502_10136.radiusCaptureRAMProg` and
  `Papers.arxiv_2502_10136.computesInTime_radiusCaptureNumber_O_n6`: explicit `RAMProgram`
  computing `encodeENatNat ∘ radiusCaptureNumber` in at most `300 * n^6 + 50` RAM steps.
* `Papers.arxiv_2502_10136.radiusCaptureRAMProg_evalTime_le_radiusCaptureOps`: operational link
  showing that `radiusCaptureRAMProg.evalTime` is linearly bounded by `radiusCaptureOps I`
  (`≤ 105 * radiusCaptureOps I + 60`, and `≤ 105 * radiusCaptureOps I` when `1 ≤ I.1`).

## Main declarations

* `Papers.arxiv_2502_10136.winCheckBlock`, `Papers.arxiv_2502_10136.winCheckBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.isRadiusCaptureWinRAMProg`,
  `Papers.arxiv_2502_10136.isRadiusCaptureWinRAMProg_spec`,
  `Papers.arxiv_2502_10136.decidesInTime_isRadiusCaptureWin_O_n5`.
* `Papers.arxiv_2502_10136.radiusCaptureRAMProg`,
  `Papers.arxiv_2502_10136.radiusCaptureRAMProg_spec`,
  `Papers.arxiv_2502_10136.computesInTime_radiusCaptureNumber_O_n6`,
  `Papers.arxiv_2502_10136.radiusCaptureRAMProg_evalTime_le_radiusCaptureOps`,
  `Papers.arxiv_2502_10136.radiusCaptureRAMProg_evalTime_le_radiusCaptureOps_of_pos`.

## Source correspondence

* Section 3 (Bounds and complexity, `main.tex`, lines 143–152):
  Corollary 5: `decidesInTime_isRadiusCaptureWin_O_n5`,
  `computesInTime_radiusCaptureNumber_O_n6`,
  `radiusCaptureRAMProg_evalTime_le_radiusCaptureOps`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.Computability

namespace Papers.arxiv_2502_10136

/-! ### 1. Polynomial Arithmetic Helpers -/

section Helpers

private lemma pow_le_pow_five {n k : ℕ} (hk : k ≤ 5) : n ^ k ≤ n ^ 5 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases k <;> simp
  · exact Nat.le_trans (Nat.pow_le_pow_right hn hk) (Nat.le_succ _)

private lemma winCheck_poly_le (n : ℕ) :
    2 + (6 * n + 10 +
      (28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
        47 * (n * n) + 23 * n + 19 + 1)) + 1 ≤ 200 * n ^ 5 + 40 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have h4 : n * n * n * n ≤ n ^ 5 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 4 ≤ 5 by omega)
    have h3 : n * n * n ≤ n ^ 5 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 3 ≤ 5 by omega)
    have h2 : n * n ≤ n ^ 5 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 2 ≤ 5 by omega)
    have h1 : n ≤ n ^ 5 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 1 ≤ 5 by omega)
    have h5 : n * n * n * n * n = n ^ 5 := by ring
    omega

private lemma radiusCapture_poly_le (n : ℕ) :
    3 + (6 * n + 10) + (14 * (n * n * n * n) + 18 * (n * n * n) + 27 * (n * n) + 13 * n + 13) +
      (n * (28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
        47 * (n * n) + 23 * n + 19 + 12 + 2) + 4) + 1 + 1 ≤ 300 * n ^ 6 + 50 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have h5 : n * n * n * n * n ≤ n ^ 6 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 5 ≤ 6 by omega)
    have h4 : n * n * n * n ≤ n ^ 6 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 4 ≤ 6 by omega)
    have h3 : n * n * n ≤ n ^ 6 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 3 ≤ 6 by omega)
    have h2 : n * n ≤ n ^ 6 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 2 ≤ 6 by omega)
    have h1 : n ≤ n ^ 6 := by
      simpa [pow_succ] using Nat.pow_le_pow_right hn (show 1 ≤ 6 by omega)
    have hmul : n * (28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
        47 * (n * n) + 23 * n + 19 + 12 + 2) =
        28 * n ^ 6 + 56 * (n * n * n * n * n) + 31 * (n * n * n * n) +
          47 * (n * n * n) + 23 * (n * n) + 33 * n := by ring
    rw [hmul]
    omega

private lemma winCheckBlock_bound (n : ℕ) :
    3 + (14 * (n * n * n * n) + 18 * (n * n * n) + 18 * (n * n) + 13 * n + 5 +
      ((n * n) * (4 + 3) + 2 +
      ((n * n) * ((28 * (n * n * n) + 42 * (n * n) + 13 * n + 8) + 3) + 2 +
      (2 + (n * ((9 * n + 7) + 3) + 2))))) ≤
      28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
        47 * (n * n) + 23 * n + 19 := by
  have hring0 : (n * n) * (4 + 3) = 7 * (n * n) := by ring
  have hring1 : (n * n) * ((28 * (n * n * n) + 42 * (n * n) + 13 * n + 8) + 3) =
      28 * (n * n * n * n * n) + 42 * (n * n * n * n) + 13 * (n * n * n) + 11 * (n * n) := by
    ring
  have hring2 : n * ((9 * n + 7) + 3) = 9 * (n * n) + 10 * n := by ring
  rw [hring0, hring1, hring2]
  omega

end Helpers

/-! ### 2. $O(n^5)$ Winning-Table Check Block (`winCheckBlock`) -/

section WinCheck

/-- Loop body copying the initial reachability table from `rDistBase` to `rWinBase`. -/
def winCopyBody : RAMProgram :=
  [.add rTmp1 rDistBase rIdx, .loadMem rTmp3 rTmp1,
    .add rTmp1 rWinBase rIdx, .storeMem rTmp1 rTmp3]

/-- Initialization block for scanning whether any starting cop vertex wins across all robber
positions. -/
def winScanInit : RAMProgram :=
  [.loadConst rWinFlag 0, .loadConst rRowI 0]

/-- Inner `j`-loop body scanning row `i` of the final winning table. -/
def winScanJBody : RAMProgram :=
  RAMProgram.seq [.add rTmp1 rWinBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
    (ifRegEqProg rTmp3 rZero [.loadConst rFlag 0] [])

/-- Outer `i`-loop body setting `rWinFlag := 1` if some cop start `i` wins for all `j`. -/
def winScanOuterBody : RAMProgram :=
  RAMProgram.seq [.loadConst rFlag 1]
    (RAMProgram.seq (forRangeProg rJ rN winScanJBody)
      (RAMProgram.seq (ifRegEqProg rFlag rZero [] [.loadConst rWinFlag 1])
        [.add rRowI rRowI rN]))

/-- Computes `winTable n adj k` and sets `reg rWinFlag := if isRadiusCaptureWinAdj n adj k
then 1 else 0` in $O(n^5)$ steps. -/
def winCheckBlock : RAMProgram :=
  RAMProgram.seq (ifRegLtProg rK rN [.mov rLimit rK] [.mov rLimit rN])
    (RAMProgram.seq reachTableBlock
      (RAMProgram.seq (forRangeProg rIdx rN2 winCopyBody)
        (RAMProgram.seq (forRangeProg rRound rN2 winStepBlock)
          (RAMProgram.seq winScanInit (forRangeProg rI rN winScanOuterBody)))))

/-- Definitional equality for `winCheckBlock`. -/
lemma winCheckBlock_def :
    winCheckBlock =
      RAMProgram.seq (ifRegLtProg rK rN [.mov rLimit rK] [.mov rLimit rN])
        (RAMProgram.seq reachTableBlock
          (RAMProgram.seq (forRangeProg rIdx rN2 winCopyBody)
            (RAMProgram.seq (forRangeProg rRound rN2 winStepBlock)
              (RAMProgram.seq winScanInit (forRangeProg rI rN winScanOuterBody))))) := by
  rfl

lemma winCheckBlock_exitsWithin (n k : ℕ) (adjBits : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrK : st.reg rK = k) (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrDist : st.reg rDistBase = n * n) (hrWin : st.reg rWinBase = 2 * (n * n))
    (hrRob : st.reg rRobBase = 3 * (n * n)) (hrNext : st.reg rNextBase = 4 * (n * n))
    (hrZero : st.reg rZero = 0) (hadj : MemTable st.mem 0 n adjBits) :
    ∃ st', ExitsWithin winCheckBlock st st'
        (28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
          47 * (n * n) + 23 * n + 19) ∧
      st'.reg rWinFlag = (if isRadiusCaptureWinAdj n adjBits k then 1 else 0) ∧
      (∀ a, a < n * n ∨ 5 * (n * n) ≤ a → st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag,
          rRound, rLimit, rWinFlag] → st'.reg r = st.reg r) := by
  let Plim : RAMState → Prop := fun s ↦
    s.reg rLimit = min k n ∧ s.mem = st.mem ∧
    (∀ r, r ≠ rLimit → s.reg r = st.reg r)
  have hlim : ∃ st1, ExitsWithin (ifRegLtProg rK rN [.mov rLimit rK] [.mov rLimit rN])
      st st1 3 ∧ Plim { st1 with pc := 0 } := by
    refine ifRegLt_exitsWithin hpc hh (fun hlt ↦ ?_) (fun hnlt ↦ ?_)
    · have hklt : k < n := by simpa [hrK, hrN] using hlt
      let s1 := (RAMInstr.mov rLimit rK).exec st
      refine ⟨s1, exitsWithin_instr _ st hpc hh
        ⟨by simp [RAMInstr.exec_mov, hpc], by simp [RAMInstr.exec_mov, hh]⟩, ?_⟩
      dsimp only [Plim]
      refine ⟨by simp [s1, RAMInstr.exec_mov, hrK, Nat.min_eq_left (le_of_lt hklt)],
        by simp [s1, RAMInstr.exec_mov],
        fun r hr ↦ by simp [s1, RAMInstr.exec_mov, Function.update_of_ne hr]⟩
    · have hnle : n ≤ k := by rw [← hrK, ← hrN]; exact Nat.le_of_not_lt hnlt
      let s1 := (RAMInstr.mov rLimit rN).exec st
      refine ⟨s1, exitsWithin_instr _ st hpc hh
        ⟨by simp [RAMInstr.exec_mov, hpc], by simp [RAMInstr.exec_mov, hh]⟩, ?_⟩
      dsimp only [Plim]
      refine ⟨by simp [s1, RAMInstr.exec_mov, hrN, Nat.min_eq_right hnle],
        by simp [s1, RAMInstr.exec_mov],
        fun r hr ↦ by simp [s1, RAMInstr.exec_mov, Function.update_of_ne hr]⟩
  rcases hlim with ⟨st1, hex1, h1Lim, h1Mem, h1Pres⟩
  dsimp only at h1Lim h1Mem h1Pres
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by rcases hex1 with ⟨_, _, _, _, _, h⟩; exact h
  have h1N : st1'.reg rN = n := (h1Pres rN (by decide)).trans hrN
  have h1N2 : st1'.reg rN2 = n * n := (h1Pres rN2 (by decide)).trans hrN2
  have h1Dist : st1'.reg rDistBase = n * n := (h1Pres rDistBase (by decide)).trans hrDist
  have h1Win : st1'.reg rWinBase = 2 * (n * n) := (h1Pres rWinBase (by decide)).trans hrWin
  have h1Rob : st1'.reg rRobBase = 3 * (n * n) := (h1Pres rRobBase (by decide)).trans hrRob
  have h1Next : st1'.reg rNextBase = 4 * (n * n) := (h1Pres rNextBase (by decide)).trans hrNext
  have h1Zero : st1'.reg rZero = 0 := (h1Pres rZero (by decide)).trans hrZero
  have h1Adj : MemTable st1'.mem 0 n adjBits := by simpa [st1', h1Mem] using hadj
  rcases reachTableBlock_exitsWithin n (min k n) (Nat.min_le_right k n) adjBits st1' rfl hh1
    h1N h1N2 h1Dist h1Next h1Zero (by simpa [st1'] using h1Lim) h1Adj with
    ⟨st2, hex2, h2DistTbl, h2Out, h2Pres⟩
  let st2' := { st2 with pc := 0 }
  have hh2 : st2'.halted = false := by rcases hex2 with ⟨_, _, _, _, _, h⟩; exact h
  have h2N : st2'.reg rN = n := by simpa [st2'] using (h2Pres rN (by decide)).trans h1N
  have h2N2 : st2'.reg rN2 = n * n := by simpa [st2'] using (h2Pres rN2 (by decide)).trans h1N2
  have h2Dist : st2'.reg rDistBase = n * n := by
    simpa [st2'] using (h2Pres rDistBase (by decide)).trans h1Dist
  have h2Win : st2'.reg rWinBase = 2 * (n * n) := by
    simpa [st2'] using (h2Pres rWinBase (by decide)).trans h1Win
  have h2Rob : st2'.reg rRobBase = 3 * (n * n) := by
    simpa [st2'] using (h2Pres rRobBase (by decide)).trans h1Rob
  have h2Next : st2'.reg rNextBase = 4 * (n * n) := by
    simpa [st2'] using (h2Pres rNextBase (by decide)).trans h1Next
  have h2Zero : st2'.reg rZero = 0 := by simpa [st2'] using (h2Pres rZero (by decide)).trans h1Zero
  let distTbl := reachTable n adjBits (min k n)
  let InvCopy : ℕ → RAMState → Prop := fun idx s ↦
    s.reg rDistBase = n * n ∧ s.reg rWinBase = 2 * (n * n) ∧ s.reg rN2 = n * n ∧
    (∀ i < idx, s.mem (2 * (n * n) + i) = if distTbl.getD i false then 1 else 0) ∧
    (∀ a, a < 2 * (n * n) ∨ 3 * (n * n) ≤ a → s.mem a = st2'.mem a) ∧
    (∀ r, r ∉ [rIdx, rTmp1, rTmp3] → s.reg r = st2'.reg r)
  have hinvC0 : InvCopy 0 { st2' with reg := Function.update st2'.reg rIdx 0 } := by
    refine ⟨by simp [h2Dist], by simp [h2Win], by simp [h2N2],
      fun _ hi ↦ by simp at hi, fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact Function.update_of_ne hr.1 _ _
  have hstepC : ∀ idx < n * n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = idx → s.reg rN2 = n * n → InvCopy idx s →
      ∃ s', ExitsWithin winCopyBody s s' 4 ∧
        s'.reg rIdx = idx ∧ s'.reg rN2 = n * n ∧ InvCopy (idx + 1) { s' with pc := 0 } := by
    intro idx hidx s hspc shh hsIdx hsN2 ⟨hsDist, hsWin, _, hmemC, houtC, hpresC⟩
    let s1 := winCopyBody.foldl (fun z i ↦ i.exec z) s
    refine ⟨s1, exitsWithin_linear_list winCopyBody (by decide) s hspc shh, ?_, ?_, ?_⟩
    · simp [s1, winCopyBody, hsIdx]
    · simp [s1, winCopyBody, hsN2]
    · have hsrc : s.mem (n * n + idx) = if distTbl.getD idx false then 1 else 0 := by
        rw [houtC (n * n + idx) (Or.inl (by
          calc n * n + idx < n * n + n * n := Nat.add_lt_add_left hidx _
            _ = 2 * (n * n) := by ring))]
        simpa [st2'] using h2DistTbl idx hidx
      have hs1mem : s1.mem = Function.update s.mem (2 * (n * n) + idx) (s.mem (n * n + idx)) := by
        simp [s1, winCopyBody, hsDist, hsIdx, hsWin]
      refine ⟨by simp [s1, winCopyBody, hsDist], by simp [s1, winCopyBody, hsWin],
        by simp [s1, winCopyBody, hsN2], fun i hi ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
      · rw [hs1mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · rw [Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left hilt _))]
          exact hmemC i hilt
        · rw [Function.update_self, hsrc]
      · rw [hs1mem]
        have hne : 2 * (n * n) + idx ≠ a := by
          rcases ha with h1 | h2
          · exact Nat.ne_of_gt (lt_of_lt_of_le h1 (Nat.le_add_right _ _))
          · have hlt3 : 2 * (n * n) + idx < 3 * (n * n) := by
              rw [show 3 * (n * n) = 2 * (n * n) + n * n by ring]
              exact Nat.add_lt_add_left hidx _
            exact Nat.ne_of_lt (lt_of_lt_of_le hlt3 h2)
        rw [Function.update_of_ne hne.symm]
        exact houtC a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [s1, winCopyBody, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
          RAMInstr.exec_loadMem, RAMInstr.exec_storeMem,
          Function.update_of_ne hr.2.1, Function.update_of_ne hr.2.2]
        exact hpresC r (by simp [hr.1, hr.2.1, hr.2.2])
  rcases forRange_exitsWithin (by decide : rIdx ≠ rN2) InvCopy st2' rfl hh2 h2N2 hinvC0 hstepC
    (fun idx s v ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], h4, h5,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.1, h6 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st3, hex3, _, _, ⟨h3Dist, h3Win, h3N2, h3WinTbl, h3Out, h3Pres⟩⟩
  dsimp only at h3Dist h3Win h3N2 h3WinTbl h3Out h3Pres
  let st3' := { st3 with pc := 0 }
  have hh3 : st3'.halted = false := by rcases hex3 with ⟨_, _, _, _, _, h⟩; exact h
  have h3N : st3'.reg rN = n := by simpa [st3'] using (h3Pres rN (by decide)).trans h2N
  have h3Rob : st3'.reg rRobBase = 3 * (n * n) := by
    simpa [st3'] using (h3Pres rRobBase (by decide)).trans h2Rob
  have h3Next : st3'.reg rNextBase = 4 * (n * n) := by
    simpa [st3'] using (h3Pres rNextBase (by decide)).trans h2Next
  have h3Zero : st3'.reg rZero = 0 := by
    simpa [st3'] using (h3Pres rZero (by decide)).trans h2Zero
  have h3Adj : MemTable st3'.mem 0 n adjBits := fun idx hidx ↦ by
    have hlt2 : idx < 2 * (n * n) :=
      lt_of_lt_of_le hidx (Nat.le_mul_of_pos_left _ (by decide))
    rw [show st3'.mem (0 + idx) = st2'.mem (0 + idx) from
      h3Out (0 + idx) (Or.inl (by simpa using hlt2))]
    have h2eq : st2'.mem (0 + idx) = st1'.mem (0 + idx) := by
      simpa [st2'] using h2Out (0 + idx) (Or.inl (by simpa using hidx))
    rw [h2eq]
    exact h1Adj idx hidx
  have h3DistTbl : MemTable st3'.mem (n * n) n distTbl := fun idx hidx ↦ by
    have hlt2 : n * n + idx < 2 * (n * n) := by
      rw [two_mul]; exact Nat.add_lt_add_left hidx _
    rw [show st3'.mem (n * n + idx) = st2'.mem (n * n + idx) from h3Out (n * n + idx) (Or.inl hlt2)]
    simpa [st2'] using h2DistTbl idx hidx
  have h3OutSt : ∀ a, a < n * n ∨ 5 * (n * n) ≤ a → st3'.mem a = st.mem a := fun a ha ↦ by
    have h32 : st3'.mem a = st2'.mem a := h3Out a (by
      rcases ha with h1 | h2
      · exact Or.inl (lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (by decide)))
      · exact Or.inr (le_trans (Nat.mul_le_mul_right (n * n) (show 3 ≤ 5 by decide)) h2))
    have h21 : st2'.mem a = st1'.mem a := by
      simpa [st2'] using h2Out a (by
        rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2))
    rw [h32, h21, show st1'.mem a = st.mem a from by simpa [st1'] using congrFun h1Mem a]
  let InvWin : ℕ → RAMState → Prop := fun round s ↦
    s.reg rN = n ∧ s.reg rN2 = n * n ∧ s.reg rDistBase = n * n ∧
    s.reg rWinBase = 2 * (n * n) ∧ s.reg rRobBase = 3 * (n * n) ∧
    s.reg rNextBase = 4 * (n * n) ∧ s.reg rZero = 0 ∧
    MemTable s.mem 0 n adjBits ∧ MemTable s.mem (n * n) n distTbl ∧
    MemTable s.mem (2 * (n * n)) n ((winStepTable n adjBits distTbl)^[round] distTbl) ∧
    (∀ a, a < n * n ∨ 5 * (n * n) ≤ a → s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound, rLimit] →
      s.reg r = st.reg r)
  have hinvW0 : InvWin 0 { st3' with reg := Function.update st3'.reg rRound 0 } := by
    refine ⟨by simp [h3N], by simp [st3', h3N2], by simp [st3', h3Dist],
      by simp [st3', h3Win], by simp [h3Rob], by simp [h3Next], by simp [h3Zero],
      by simpa using h3Adj, by simpa using h3DistTbl,
      fun idx hidx ↦ by simpa [st3'] using h3WinTbl idx hidx,
      by simpa using h3OutSt, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    dsimp only
    rw [Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.1]
    have h3r := h3Pres r (by simp [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1])
    have h2r : st2'.reg r = st1'.reg r := by
      simpa [st2'] using h2Pres r (by
        simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2.2.2.1])
    have h1r : st1'.reg r = st.reg r := by
      simpa [st1'] using h1Pres r hr.2.2.2.2.2.2.2.2.2.2.2
    exact h3r.trans (h2r.trans h1r)
  have hstepW : ∀ round < n * n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rRound = round → s.reg rN2 = n * n → InvWin round s →
      ∃ s', ExitsWithin winStepBlock s s' (28 * (n * n * n) + 42 * (n * n) + 13 * n + 8) ∧
        s'.reg rRound = round ∧ s'.reg rN2 = n * n ∧ InvWin (round + 1) { s' with pc := 0 } := by
    intro round _ s hspc shh hsRnd hsN2
      ⟨hsN, _, hsDist, hsWin, hsRob, hsNext, hsZero, hsAdj, hsDistT, hsCurW, hsOut, hsPres⟩
    rcases winStepBlock_exitsWithin n adjBits distTbl
        ((winStepTable n adjBits distTbl)^[round] distTbl) s hspc shh hsN hsN2 hsDist hsWin
        hsRob hsNext hsZero hsAdj hsDistT hsCurW with ⟨s', hex', hs'win, hs'out, hs'pres⟩
    refine ⟨s', hex', (hs'pres rRound (by decide)).trans hsRnd,
      (hs'pres rN2 (by decide)).trans hsN2,
      (hs'pres rN (by decide)).trans hsN, (hs'pres rN2 (by decide)).trans hsN2,
      (hs'pres rDistBase (by decide)).trans hsDist, (hs'pres rWinBase (by decide)).trans hsWin,
      (hs'pres rRobBase (by decide)).trans hsRob, (hs'pres rNextBase (by decide)).trans hsNext,
      (hs'pres rZero (by decide)).trans hsZero, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
    · exact memTable_congr hsAdj fun idx hidx ↦ by
        simpa using hs'out idx (Or.inl (lt_of_lt_of_le hidx (Nat.le_mul_of_pos_left _ (by decide))))
    · exact memTable_congr hsDistT fun idx hidx ↦ by
        have hlt2 : n * n + idx < 2 * (n * n) := by
          rw [two_mul]; exact Nat.add_lt_add_left hidx _
        simpa using hs'out (n * n + idx) (Or.inl hlt2)
    · simpa [Function.iterate_succ_apply'] using hs'win
    · intro a ha
      have hsub : a < 2 * (n * n) ∨ 5 * (n * n) ≤ a := by
        rcases ha with h1 | h2
        · exact Or.inl (lt_of_lt_of_le h1 (Nat.le_mul_of_pos_left _ (by decide)))
        · exact Or.inr h2
      exact (hs'out a hsub).trans (hsOut a ha)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hs'pres r (by simp [hr.1, hr.2.1, hr.2.2])]
      exact hsPres r (by simp [hr.1, hr.2.1, hr.2.2])
  rcases forRange_exitsWithin (by decide : rRound ≠ rN2) InvWin st3' rfl hh3 h3N2 hinvW0 hstepW
    (fun round s v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
       by simp [h5], by simp [h6], by simp [h7],
       by simpa using h8, by simpa using h9, by simpa using h10, by simpa using h11,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.1,
           h12 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st4, hex4, _, _,
      ⟨h4N, _, _, h4Win, _, _, h4Zero, _, _, h4WinTbl, h4Out, h4Pres⟩⟩
  dsimp only at h4N h4Win h4Zero h4WinTbl h4Out h4Pres
  let st4' := { st4 with pc := 0 }
  have hh4 : st4'.halted = false := by rcases hex4 with ⟨_, _, _, _, _, h⟩; exact h
  have h4WinTbl' : MemTable st4'.mem (2 * (n * n)) n (winTable n adjBits k) := by
    simpa [st4', winTable_def] using h4WinTbl
  let st5 := winScanInit.foldl (fun z i ↦ i.exec z) st4'
  have hex5 : ExitsWithin winScanInit st4' st5 2 :=
    exitsWithin_linear_list winScanInit (by decide) st4' rfl hh4
  let st5' := { st5 with pc := 0 }
  have hh5 : st5'.halted = false := by simp [st5', st5, winScanInit, hh4]
  have h5N : st5'.reg rN = n := by simpa [st5', st5, winScanInit, st4'] using h4N
  let InvScanI : ℕ → RAMState → Prop := fun c s ↦
    s.reg rWinBase = 2 * (n * n) ∧ s.reg rZero = 0 ∧ s.reg rRowI = c * n ∧
    s.reg rWinFlag = (if ∃ c₁ < c, ∀ r₁ < n,
      (winTable n adjBits k).getD (c₁ * n + r₁) false = true then 1 else 0) ∧
    s.mem = st4'.mem ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag,
        rRound, rLimit, rWinFlag] → s.reg r = st.reg r)
  have hinvS0 : InvScanI 0 { st5' with reg := Function.update st5'.reg rI 0 } := by
    refine ⟨by simpa [st5', st5, winScanInit, st4'] using h4Win,
      by simpa [st5', st5, winScanInit, st4'] using h4Zero,
      by simp [st5', st5, winScanInit], by simp [st5', st5, winScanInit],
      by simp [st5', st5, winScanInit, st4'], fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [st5', st5, winScanInit, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst,
      Function.update_of_ne hr.1, Function.update_of_ne hr.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.2.2]
    exact h4Pres r (by simp [hr.1, hr.2.1, hr.2.2])
  have hstepS : ∀ c < n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rI = c → s.reg rN = n → InvScanI c s →
      ∃ s', ExitsWithin winScanOuterBody s s' (9 * n + 7) ∧
        s'.reg rI = c ∧ s'.reg rN = n ∧ InvScanI (c + 1) { s' with pc := 0 } := by
    intro c hc s hspc shh hsI hsN ⟨hsWin, hsZero, hsRowI, hsWF, hsMem, hsPres⟩
    let s1 := (RAMInstr.loadConst rFlag 1).exec s
    have hs1ex : ExitsWithin [.loadConst rFlag 1] s s1 1 :=
      exitsWithin_instr (.loadConst rFlag 1) s hspc shh
        ⟨by simp [RAMInstr.exec_loadConst, hspc], by simp [RAMInstr.exec_loadConst, shh]⟩
    let s1' := { s1 with pc := 0 }
    have hs1hh : s1'.halted = false := by simp [s1', s1, RAMInstr.exec_loadConst, shh]
    have hs1N : s1'.reg rN = n := by simp [s1', s1, RAMInstr.exec_loadConst, hsN]
    let InvScanJ : ℕ → RAMState → Prop := fun j u ↦
      u.reg rI = c ∧ u.reg rWinBase = 2 * (n * n) ∧ u.reg rZero = 0 ∧
      u.reg rRowI = c * n ∧ u.reg rWinFlag = s.reg rWinFlag ∧
      u.reg rFlag = (if ∀ r₁ < j, (winTable n adjBits k).getD (c * n + r₁) false = true
        then 1 else 0) ∧
      u.mem = st4'.mem ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag,
          rRound, rLimit, rWinFlag] → u.reg r = st.reg r)
    have hinvJ0 : InvScanJ 0 { s1' with reg := Function.update s1'.reg rJ 0 } := by
      refine ⟨by simp [s1', s1, RAMInstr.exec_loadConst, hsI],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsWin],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsZero],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsRowI],
        by simp [s1', s1, RAMInstr.exec_loadConst],
        by simp [s1', s1, RAMInstr.exec_loadConst],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsMem], fun r hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [s1', s1, RAMInstr.exec_loadConst, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.1]
      exact hsPres r (by simp [hr.1, hr.2.1, hr.2.2])
    have hstepJ : ∀ j < n, ∀ u, u.pc = 0 → u.halted = false →
        u.reg rJ = j → u.reg rN = n → InvScanJ j u →
        ∃ u', ExitsWithin winScanJBody u u' 6 ∧
          u'.reg rJ = j ∧ u'.reg rN = n ∧ InvScanJ (j + 1) { u' with pc := 0 } := by
      intro j hj u hupc uhh huJ huN
        ⟨huI, huWin, huZero, huRowI, huWF, huFlag, huMem, huPres⟩
      let jpre : RAMProgram :=
        [.add rTmp1 rWinBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
      let u1 := jpre.foldl (fun z i ↦ i.exec z) u
      have hjpre : ExitsWithin jpre u u1 3 := exitsWithin_linear_list jpre (by decide) u hupc uhh
      let u1' := { u1 with pc := 0 }
      have hu1hh : u1'.halted = false := by simp [u1', u1, jpre, uhh]
      have htbl : u1'.mem (2 * (n * n) + (c * n + j)) =
          if (winTable n adjBits k).getD (c * n + j) false then 1 else 0 := by
        rw [show u1'.mem = st4'.mem by simpa [u1', u1, jpre] using huMem]
        exact h4WinTbl' (c * n + j) (idx_lt_sq hc hj)
      have hu1_tmp3 : u1'.reg rTmp3 =
          if (winTable n adjBits k).getD (c * n + j) false then 1 else 0 := by
        simpa [u1', u1, jpre, huWin, huRowI, huJ, Nat.add_assoc] using htbl
      let Pj : RAMState → Prop := fun u2 ↦
        u2.reg rJ = j ∧ u2.reg rN = n ∧ InvScanJ (j + 1) u2
      have hbr : ∃ u2, ExitsWithin (ifRegEqProg rTmp3 rZero [.loadConst rFlag 0] [])
          u1' u2 (1 + 2) ∧ Pj { u2 with pc := 0 } := by
        refine ifRegEq_exitsWithin rfl hu1hh (fun heqz ↦ ?_) (fun hnez ↦ ?_)
        · have hfls : (winTable n adjBits k).getD (c * n + j) false = false := by
            have hzr : u1'.reg rZero = 0 := by
              simp [u1', u1, jpre, Function.update_of_ne, huZero]
            rw [hzr] at heqz
            cases hb : (winTable n adjBits k).getD (c * n + j) false with
            | false => rfl
            | true => rw [hb] at hu1_tmp3; simp [hu1_tmp3] at heqz
          have hnot : ¬ ∀ r₁ < j + 1,
              (winTable n adjBits k).getD (c * n + r₁) false = true := fun h ↦ by
            have := h j (Nat.lt_succ_self j); rw [hfls] at this; cases this
          let u2 := (RAMInstr.loadConst rFlag 0).exec u1'
          refine ⟨u2, exitsWithin_mono (by decide) (exitsWithin_instr _ u1' rfl hu1hh
            ⟨by simp [RAMInstr.exec_loadConst, u1'],
             by simp [RAMInstr.exec_loadConst, hu1hh]⟩), ?_⟩
          refine ⟨by simp [u2, u1', u1, jpre, Function.update_of_ne, huJ],
            by simp [u2, u1', u1, jpre, Function.update_of_ne, huN], ?_⟩
          refine ⟨by simp [u2, u1', u1, jpre, Function.update_of_ne, huI],
            by simp [u2, u1', u1, jpre, Function.update_of_ne, huWin],
            by simp [u2, u1', u1, jpre, Function.update_of_ne, huZero],
            by simp [u2, u1', u1, jpre, Function.update_of_ne, huRowI],
            by simp [u2, u1', u1, jpre, Function.update_of_ne, huWF],
            (by
              simp only [u2, RAMInstr.exec_loadConst, Function.update_self]
              split_ifs
              rfl),
            by simp [u2, u1', u1, jpre, huMem], fun r hr ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [u2, u1', u1, jpre, List.foldl_cons, List.foldl_nil,
            RAMInstr.exec_loadConst, RAMInstr.exec_add, RAMInstr.exec_loadMem,
            Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.2.1]
          exact huPres r (by simp [hr.1, hr.2.1, hr.2.2])
        · have htru : (winTable n adjBits k).getD (c * n + j) false = true := by
            have hzr : u1'.reg rZero = 0 := by
              simp [u1', u1, jpre, Function.update_of_ne, huZero]
            rw [hzr] at hnez
            cases hb : (winTable n adjBits k).getD (c * n + j) false with
            | false => rw [hb] at hu1_tmp3; simp [hu1_tmp3] at hnez
            | true => rfl
          have heqAll : (∀ r₁ < j + 1, (winTable n adjBits k).getD (c * n + r₁) false = true) ↔
              (∀ r₁ < j, (winTable n adjBits k).getD (c * n + r₁) false = true) :=
            ⟨fun h r₁ hr₁ ↦ h r₁ (Nat.lt_succ_of_lt hr₁),
             fun h r₁ hr₁ ↦ by
               rcases Nat.lt_succ_iff_lt_or_eq.mp hr₁ with hlt | rfl
               · exact h r₁ hlt
               · exact htru⟩
          refine ⟨u1', exitsWithin_mono (by decide) (exitsWithin_nil u1' rfl hu1hh), ?_⟩
          refine ⟨by simp [u1', u1, jpre, Function.update_of_ne, huJ],
            by simp [u1', u1, jpre, Function.update_of_ne, huN], ?_⟩
          refine ⟨by simp [u1', u1, jpre, Function.update_of_ne, huI],
            by simp [u1', u1, jpre, Function.update_of_ne, huWin],
            by simp [u1', u1, jpre, Function.update_of_ne, huZero],
            by simp [u1', u1, jpre, Function.update_of_ne, huRowI],
            by simp [u1', u1, jpre, Function.update_of_ne, huWF],
            (by
                rw [show u1'.reg rFlag = u.reg rFlag by simp [u1', u1, jpre], huFlag]
                exact if_congr heqAll.symm rfl rfl),
            by simp [u1', u1, jpre, huMem], fun r hr ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [u1', u1, jpre, List.foldl_cons, List.foldl_nil,
            RAMInstr.exec_add, RAMInstr.exec_loadMem,
            Function.update_of_ne hr.2.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.2.1]
          exact huPres r (by simp [hr.1, hr.2.1, hr.2.2])
      rcases hbr with ⟨u2, hu2ex, hu2J, hu2N, hu2Inv⟩
      exact ⟨u2.shiftPC jpre.length, exitsWithin_mono (by decide) (exitsWithin_seq hjpre hu2ex),
        by simpa [RAMState.shiftPC_reg] using hu2J,
        by simpa [RAMState.shiftPC_reg] using hu2N,
        by simpa [shiftPC_with_pc_zero] using hu2Inv⟩
    rcases forRange_exitsWithin (by decide : rJ ≠ rN) InvScanJ s1' rfl hs1hh hs1N hinvJ0 hstepJ
      (fun j u v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
        ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
         by simp [h6], h7,
         fun r hr ↦ by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
           simp [Function.update_of_ne hr.2.1, h8 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
      ⟨s2, hs2ex, _, _, ⟨hs2I, hs2Win, hs2Zero, hs2RowI, hs2WF, hs2Flag, hs2Mem, hs2Pres⟩⟩
    dsimp only at hs2I hs2Win hs2Zero hs2RowI hs2WF hs2Flag hs2Mem hs2Pres
    let s2' := { s2 with pc := 0 }
    have hs2hh : s2'.halted = false := by rcases hs2ex with ⟨_, _, _, _, _, h⟩; exact h
    let Pbr : RAMState → Prop := fun s3 ↦
      s3.reg rI = c ∧ s3.reg rN = n ∧ s3.reg rWinBase = 2 * (n * n) ∧
      s3.reg rZero = 0 ∧ s3.reg rRowI = c * n ∧
      s3.reg rWinFlag = (if ∃ c₁ < c + 1, ∀ r₁ < n,
        (winTable n adjBits k).getD (c₁ * n + r₁) false = true then 1 else 0) ∧
      s3.mem = st4'.mem ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag,
          rRound, rLimit, rWinFlag] → s3.reg r = st.reg r)
    have hbrI : ∃ s3, ExitsWithin (ifRegEqProg rFlag rZero [] [.loadConst rWinFlag 1])
        s2' s3 (1 + 2) ∧ Pbr { s3 with pc := 0 } := by
      refine ifRegEq_exitsWithin rfl hs2hh (fun heqf ↦ ?_) (fun hnef ↦ ?_)
      · have hnotc : ¬ ∀ r₁ < n, (winTable n adjBits k).getD (c * n + r₁) false = true := by
          intro h
          have hv : s2'.reg rFlag = 1 := by
            rw [show s2'.reg rFlag = s2.reg rFlag from rfl, hs2Flag]
            split_ifs
            rfl
          have hzr : s2'.reg rZero = 0 := by simpa [s2'] using hs2Zero
          rw [hv, hzr] at heqf
          omega
        have heqEx : (∃ c₁ < c + 1, ∀ r₁ < n,
              (winTable n adjBits k).getD (c₁ * n + r₁) false = true) ↔
            (∃ c₁ < c, ∀ r₁ < n,
              (winTable n adjBits k).getD (c₁ * n + r₁) false = true) :=
          ⟨fun ⟨c₁, hc₁, h⟩ ↦ by
             rcases Nat.lt_succ_iff_lt_or_eq.mp hc₁ with hlt | rfl
             · exact ⟨c₁, hlt, h⟩
             · exact absurd h hnotc,
           fun ⟨c₁, hc₁, h⟩ ↦ ⟨c₁, Nat.lt_succ_of_lt hc₁, h⟩⟩
        refine ⟨s2', exitsWithin_mono (by decide) (exitsWithin_nil s2' rfl hs2hh),
          hs2I, ?_, hs2Win, hs2Zero, hs2RowI, ?_, hs2Mem, hs2Pres⟩
        · simpa [s2'] using (hs2Pres rN (by decide)).trans hrN
        · rw [show s2'.reg rWinFlag = s.reg rWinFlag from hs2WF, hsWF]
          exact if_congr heqEx.symm rfl rfl
      · have hcwin : ∀ r₁ < n, (winTable n adjBits k).getD (c * n + r₁) false = true := by
          have hzr : s2'.reg rZero = 0 := by simpa [s2'] using hs2Zero
          rw [hzr] at hnef
          by_contra hnot
          have hv : s2'.reg rFlag = 0 := by
            rw [show s2'.reg rFlag = s2.reg rFlag from rfl, hs2Flag, ite_eq_right_iff]
            intro h
            exact (hnot h).elim
          exact hnef hv
        have hexC : ∃ c₁ < c + 1, ∀ r₁ < n,
            (winTable n adjBits k).getD (c₁ * n + r₁) false = true :=
          ⟨c, Nat.lt_succ_self c, hcwin⟩
        let s3 := (RAMInstr.loadConst rWinFlag 1).exec s2'
        refine ⟨s3, exitsWithin_mono (by decide) (exitsWithin_instr _ s2' rfl hs2hh
          ⟨by simp [s2', RAMInstr.exec_loadConst],
           by simp [RAMInstr.exec_loadConst, hs2hh]⟩), ?_⟩
        refine ⟨by simpa [s3, s2'] using hs2I,
          by simpa [s3, s2'] using (hs2Pres rN (by decide)).trans hrN,
          by simpa [s3, s2'] using hs2Win,
          by simpa [s3, s2'] using hs2Zero,
          by simpa [s3, s2'] using hs2RowI,
          (by
            simp only [s3, RAMInstr.exec_loadConst, Function.update_self]
            split_ifs
            rfl),
          by simpa [s3, s2'] using hs2Mem, fun r hr ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [s3, RAMInstr.exec_loadConst,
          Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.2.2]
        exact hs2Pres r (by simp [hr.1, hr.2.1, hr.2.2])
    rcases hbrI with ⟨s3, hs3ex, hs3I, hs3N, hs3Win, hs3Zero, hs3RowI, hs3WF, hs3Mem, hs3Pres⟩
    dsimp only at hs3I hs3N hs3Win hs3Zero hs3RowI hs3WF hs3Mem hs3Pres
    let s3' := { s3 with pc := 0 }
    have hs3hh : s3'.halted = false := by rcases hs3ex with ⟨_, _, _, _, _, h⟩; exact h
    let s4 := (RAMInstr.add rRowI rRowI rN).exec s3'
    have hs4ex : ExitsWithin [.add rRowI rRowI rN] s3' s4 1 :=
      exitsWithin_instr (.add rRowI rRowI rN) s3' rfl hs3hh
        ⟨by simp [s3', RAMInstr.exec_add], by simp [RAMInstr.exec_add, hs3hh]⟩
    have hseq := exitsWithin_seq hs1ex (exitsWithin_seq hs2ex (exitsWithin_seq hs3ex hs4ex))
    refine ⟨_, exitsWithin_mono (by omega) hseq,
      by simp [s4, s3', hs3I], by simp [s4, s3', hs3N],
      by simp [s4, s3', hs3Win], by simp [s4, s3', hs3Zero],
      by simp [s4, s3', hs3RowI, hs3N]; ring,
      by simp [s4, s3', hs3WF], by simp [s4, s3', hs3Mem], fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RAMState.shiftPC_reg, s4, RAMInstr.exec_add, Function.update_of_ne hr.2.2.2.1]
    exact hs3Pres r (by simp [hr.1, hr.2.1, hr.2.2])
  rcases forRange_exitsWithin (by decide : rI ≠ rN) InvScanI st5' rfl hh5 h5N hinvS0 hstepS
    (fun c s v ⟨h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], h5,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.1, h6 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st6, hex6, _, _, ⟨_, _, _, h6WF, h6Mem, h6Pres⟩⟩
  dsimp only at h6WF h6Mem h6Pres
  have hfull := exitsWithin_seq hex1
    (exitsWithin_seq hex2 (exitsWithin_seq hex3 (exitsWithin_seq hex4 (exitsWithin_seq hex5 hex6))))
  rw [winCheckBlock_def]
  refine ⟨_, exitsWithin_mono (winCheckBlock_bound n) hfull, ?_, ?_, ?_⟩
  · simp only [RAMState.shiftPC_reg, h6WF]
    exact if_congr (isRadiusCaptureWinAdj_eq_true_iff n adjBits k).symm rfl rfl
  · intro a ha
    simp only [RAMState.shiftPC_mem]
    rw [h6Mem]
    exact h4Out a ha
  · simpa [RAMState.shiftPC_reg] using h6Pres

end WinCheck

/-! ### 3. $O(n^5)$ RAM Decision Program for $\mathcal{CWRC}(k)$ (`isRadiusCaptureWinLanguage`) -/

section WinDecisionRAM

/-- Explicit unit-cost RAM program deciding whether `(I, k) ∈ isRadiusCaptureWinLanguage`
(`c_k(G) ≤ 1`) from `RAMState.ofList (encodeFinGraphWithKRAM p)` in $O(n^5)$ steps. -/
def isRadiusCaptureWinRAMProg : RAMProgram :=
  RAMProgram.seq
    (RAMProgram.seq [RAMInstr.subConst rN2 0 1, RAMInstr.loadMem rK rN2]
      (RAMProgram.seq initSetupBlock
        (RAMProgram.seq winCheckBlock [.mov 0 rWinFlag])))
    [.halt]

/-- Definitional equality for `isRadiusCaptureWinRAMProg`. -/
lemma isRadiusCaptureWinRAMProg_def :
    isRadiusCaptureWinRAMProg =
      RAMProgram.seq
        (RAMProgram.seq [RAMInstr.subConst rN2 0 1, RAMInstr.loadMem rK rN2]
          (RAMProgram.seq initSetupBlock
            (RAMProgram.seq winCheckBlock [.mov 0 rWinFlag])))
        [.halt] := by
  rfl

/-- Exact correctness and $O(n^5)$ step-count specification of `isRadiusCaptureWinRAMProg`. -/
theorem isRadiusCaptureWinRAMProg_spec (p : FinGraph × ℕ) :
    isRadiusCaptureWinRAMProg.HaltsIn (RAMState.ofList (encodeFinGraphWithKRAM p))
      (200 * p.1.1 ^ 5 + 40) ∧
    isRadiusCaptureWinRAMProg.evalOutput (RAMState.ofList (encodeFinGraphWithKRAM p)) =
      if isRadiusCaptureWinAdj p.1.1 (encodeFinGraph p.1) p.2 then 1 else 0 := by
  let n := p.1.1
  let k := p.2
  let adj := encodeFinGraph p.1
  let st0 := RAMState.ofList (encodeFinGraphWithKRAM p)
  have hpc0 : st0.pc = 0 := RAMState.ofList_pc _
  have hh0 : st0.halted = false := RAMState.ofList_halted _
  let pre : RAMProgram := [.subConst rN2 0 1, .loadMem rK rN2]
  let st1 := pre.foldl (fun s i ↦ i.exec s) st0
  have hex1 : ExitsWithin pre st0 st1 2 :=
    exitsWithin_linear_list pre (by decide) st0 hpc0 hh0
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, pre, st0]
  have h1N2 : st1'.reg rN2 = n * n := by
    simp [st1', st1, pre, st0, length_encodeFinGraphWithKRAM, n]
  have h1K : st1'.reg rK = k := by
    have hlen : (encodeFinGraphRAM p.1).length = n * n := length_encodeFinGraphRAM p.1
    simp only [st1', st1, pre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_subConst,
      RAMInstr.exec_loadMem, Function.update_self, st0, RAMState.ofList_reg_zero,
      length_encodeFinGraphWithKRAM, Nat.add_sub_cancel, RAMState.ofList_mem]
    rw [encodeFinGraphWithKRAM_def, List.getElem?_append_right (by rw [hlen])]
    simp [hlen, n, k]
  have h1Zero : st1'.reg rZero = 0 := by
    simp [st1', st1, pre, st0]
  have h1adj : MemTable st1'.mem 0 n adj := by
    intro idx hidx
    simpa [st1', st1, pre, st0] using ofList_encodeFinGraphWithKRAM_mem p idx hidx
  rcases initSetupBlock_exitsWithin n st1' rfl hh1 h1N2 with
    ⟨st2, hex2, h2N, h2N2, h2Dist, h2Win, h2Rob, h2Next, h2Pres, h2Mem⟩
  let st2' := { st2 with pc := 0 }
  have hh2 : st2'.halted = false := by rcases hex2 with ⟨_, _, _, _, _, h⟩; exact h
  have h2K : st2'.reg rK = k := by simpa [st2'] using (h2Pres rK (by decide)).trans h1K
  have h2Zero : st2'.reg rZero = 0 := by simpa [st2'] using (h2Pres rZero (by decide)).trans h1Zero
  have h2adj : MemTable st2'.mem 0 n adj := by simpa [st2', h2Mem] using h1adj
  rcases winCheckBlock_exitsWithin n k adj st2' rfl hh2 h2K (by simpa [st2'] using h2N)
    (by simpa [st2'] using h2N2) (by simpa [st2'] using h2Dist)
    (by simpa [st2'] using h2Win) (by simpa [st2'] using h2Rob)
    (by simpa [st2'] using h2Next) h2Zero h2adj with ⟨st3, hex3, h3WF, _, _⟩
  let st3' := { st3 with pc := 0 }
  have hh3 : st3'.halted = false := by rcases hex3 with ⟨_, _, _, _, _, h⟩; exact h
  let post : RAMProgram := [.mov 0 rWinFlag]
  let st4 := post.foldl (fun s i ↦ i.exec s) st3'
  have hex4 : ExitsWithin post st3' st4 1 :=
    exitsWithin_linear_list post (by decide) st3' rfl hh3
  have hexBody := exitsWithin_seq hex1 (exitsWithin_seq hex2 (exitsWithin_seq hex3 hex4))
  rcases halt_of_exitsWithin hexBody with ⟨hhalt, heval⟩
  rw [isRadiusCaptureWinRAMProg_def]
  refine ⟨hhalt.mono (winCheck_poly_le n), ?_⟩
  simpa [st4, post, st3', h3WF, n, k, adj] using heval

/-- Corollary 5 (`main.tex:145–148` / `[BCP-2010]`): deciding whether $c_k(G) \le 1$
(`isRadiusCaptureWinLanguage`) belongs to `DecidesInTime encodeFinGraphWithKRAM (fun p ↦ p.1.1)
(fun n ↦ 200 * n ^ 5 + 40)`. -/
theorem decidesInTime_isRadiusCaptureWin_O_n5 :
    DecidesInTime encodeFinGraphWithKRAM (fun p ↦ p.1.1) (fun n ↦ 200 * n ^ 5 + 40)
      isRadiusCaptureWinLanguage := by
  refine decidesInTime_iff.mpr ⟨isRadiusCaptureWinRAMProg, fun p ↦ ?_⟩
  rcases isRadiusCaptureWinRAMProg_spec p with ⟨hhalt, heval⟩
  refine ⟨hhalt, fun hp ↦ ?_, fun hnp ↦ ?_⟩
  · have hw : isRadiusCaptureWinAdj p.1.1 (encodeFinGraph p.1) p.2 = true := by
      rw [mem_isRadiusCaptureWinLanguage_iff, ← isRadiusCaptureWinBool_eq_true_iff,
        isRadiusCaptureWinBool_def] at hp
      exact hp
    simpa [hw] using heval
  · cases hw : isRadiusCaptureWinAdj p.1.1 (encodeFinGraph p.1) p.2 with
    | false => simpa [hw] using heval
    | true =>
      refine (hnp ?_).elim
      rw [mem_isRadiusCaptureWinLanguage_iff, ← isRadiusCaptureWinBool_eq_true_iff,
        isRadiusCaptureWinBool_def]
      exact hw

end WinDecisionRAM

/-! ### 4. $O(n^6)$ RAM Program for `radiusCaptureNumber` and `radiusCaptureOps` Link -/

section RadiusCaptureRAM

private lemma findFirstWinAdj_append_one (n : ℕ) (adj : List Bool) (rem k : ℕ) :
    findFirstWinAdj n adj (rem + 1) k =
      match findFirstWinAdj n adj rem k with
      | some m => some m
      | none => if isRadiusCaptureWinAdj n adj (k + rem) then some (k + rem) else none := by
  induction rem generalizing k with
  | zero => simp [findFirstWinAdj_zero, findFirstWinAdj_succ]
  | succ rem ih =>
    conv_lhs => rw [findFirstWinAdj_succ]
    by_cases h : isRadiusCaptureWinAdj n adj k = true
    · simp [h, findFirstWinAdj_succ]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1), findFirstWinAdj_succ]
      simp [h, Nat.add_assoc, Nat.add_comm 1 rem]

private lemma findFirstWinAdj_isSome_mono {n : ℕ} {adj : List Bool} {k m : ℕ} (hkm : k ≤ m)
    (hs : (findFirstWinAdj n adj k 0).isSome = true) :
    (findFirstWinAdj n adj m 0).isSome = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    have h1 := ih (by omega)
    rw [← Nat.add_assoc, findFirstWinAdj_append_one]
    cases hprev : findFirstWinAdj n adj (k + d) 0 with
    | none => simp [hprev] at h1
    | some _ => simp

/-- Loop body testing capture radius `rK` and recording the smallest winning value in `rAns`. -/
def rcSearchBody : RAMProgram :=
  ifRegEqProg rFound rZero
    (RAMProgram.seq winCheckBlock
      (ifRegEqProg rWinFlag rZero [] [.addConst rAns rK 1, .loadConst rFound 1]))
    []

/-- Explicit unit-cost RAM program computing `encodeENatNat (radiusCaptureNumber I.2)` from
`RAMState.ofList (encodeFinGraphRAM I)` in $O(n^6)$ steps (and in $O(\mathrm{radiusCaptureOps}\ I)$
steps by early stopping). -/
def radiusCaptureRAMProg : RAMProgram :=
  RAMProgram.seq
    (RAMProgram.seq [.mov rN2 0, .loadConst rAns 0, .loadConst rFound 0]
      (RAMProgram.seq initSetupBlock
        (RAMProgram.seq isConnectedBlock
          (RAMProgram.seq (ifRegEqProg rConnected rZero [] (forRangeProg rK rN rcSearchBody))
            [.mov 0 rAns]))))
    [.halt]

/-- Definitional equality for `radiusCaptureRAMProg`. -/
lemma radiusCaptureRAMProg_def :
    radiusCaptureRAMProg =
      RAMProgram.seq
        (RAMProgram.seq [.mov rN2 0, .loadConst rAns 0, .loadConst rFound 0]
          (RAMProgram.seq initSetupBlock
            (RAMProgram.seq isConnectedBlock
              (RAMProgram.seq (ifRegEqProg rConnected rZero [] (forRangeProg rK rN rcSearchBody))
                [.mov 0 rAns]))))
        [.halt] := by
  rfl

private def winCheckTime (n : ℕ) : ℕ :=
  28 * (n * n * n * n * n) + 56 * (n * n * n * n) + 31 * (n * n * n) +
    47 * (n * n) + 23 * n + 19

private def rcSearchStepCost (n : ℕ) (adj : List Bool) (k : ℕ) : ℕ :=
  if (findFirstWinAdj n adj k 0).isSome then 2 else winCheckTime n + 11

private lemma winCheckTime_add_le_ops {n k : ℕ} (hn : 1 ≤ n) :
    winCheckTime n + 14 ≤ 105 * isRadiusCaptureWinOps n k := by
  have hops : 2 * n ^ 5 + 2 * n ^ 4 + n ^ 2 ≤ isRadiusCaptureWinOps n k := by
    simp only [isRadiusCaptureWinOps_def, winTableOps_def, reachInOps_def, bfsStepOps_def,
      winRoundOps_def]
    have hpow : (n * n) * (2 * (n ^ 2 * (n + 1))) = 2 * n ^ 5 + 2 * n ^ 4 := by ring
    rw [hpow]
    have h0 := Nat.zero_le (min k n * (n ^ 2 * (n + 1)))
    omega
  have h5 : n * n * n * n * n = n ^ 5 := by ring
  have h4 : n * n * n * n = n ^ 4 := by ring
  have h3 : n * n * n ≤ n ^ 4 := by
    have : n * n * n = n ^ 3 := by ring
    rw [this]
    exact Nat.pow_le_pow_right hn (by omega)
  have h2 : n * n = n ^ 2 := by ring
  have h1 : n ≤ n ^ 2 := by
    simpa [pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ 2 by omega)
  have hconst : 1 ≤ n ^ 2 := by
    simpa using Nat.pow_le_pow_right hn (show 0 ≤ 2 by omega)
  simp only [winCheckTime]
  omega

private lemma isConnectedRAM_le_ops {n : ℕ} (hn : 1 ≤ n) :
    3 + (6 * n + 10) + (14 * (n * n * n * n) + 18 * (n * n * n) + 27 * (n * n) + 13 * n + 13) +
      4 + 1 + 1 + 6 * n ≤ 105 * isConnectedOps n := by
  have hops : n ^ 4 + n ^ 2 + 1 ≤ isConnectedOps n := by
    simp only [isConnectedOps_def, reachInOps_def, bfsStepOps_def]
    have hsub : (n - 1) * (n ^ 2 * (n + 1)) + n ^ 2 = n ^ 4 := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.succ_sub_one]
        ring
    omega
  have h4 : n * n * n * n = n ^ 4 := by ring
  have h3 : n * n * n ≤ n ^ 4 := by
    have : n * n * n = n ^ 3 := by ring
    rw [this]
    exact Nat.pow_le_pow_right hn (by omega)
  have h2 : n * n = n ^ 2 := by ring
  have h1 : n ≤ n ^ 2 := by
    simpa [pow_one] using Nat.pow_le_pow_right hn (show 1 ≤ 2 by omega)
  omega

private lemma sumCost_rcSearch_le_ops (n : ℕ) (hn : 1 ≤ n) (adj : List Bool) :
    ∀ rem k, findFirstWinAdj n adj k 0 = none →
      sumCost (fun i ↦ rcSearchStepCost n adj i + 1) k rem ≤
        105 * findFirstWinOpsAdj n adj rem k + 6 * rem := by
  intro rem
  induction rem with
  | zero =>
    intro k _
    simp [sumCost_zero, findFirstWinOpsAdj_zero]
  | succ rem ih =>
    intro k hk
    rw [sumCost_succ, findFirstWinOpsAdj_succ]
    rw [show rcSearchStepCost n adj k = winCheckTime n + 11 by simp [rcSearchStepCost, hk]]
    have hwin : winCheckTime n + 14 ≤ 105 * isRadiusCaptureWinOps n k := winCheckTime_add_le_ops hn
    by_cases hw : isRadiusCaptureWinAdj n adj k = true
    · have hk1 : (findFirstWinAdj n adj (k + 1) 0).isSome = true := by
        rw [findFirstWinAdj_append_one, hk]
        simp [hw]
      have htail : ∀ s m, (findFirstWinAdj n adj s 0).isSome = true →
          sumCost (fun i ↦ rcSearchStepCost n adj i + 1) s m = 5 * m := by
        intro s m hsm
        induction m generalizing s with
        | zero => simp [sumCost_zero]
        | succ m ihs =>
          have hs1 : (findFirstWinAdj n adj (s + 1) 0).isSome = true :=
            findFirstWinAdj_isSome_mono (by omega) hsm
          rw [sumCost_succ, ihs (s + 1) hs1]
          rw [show rcSearchStepCost n adj s = 2 by simp [rcSearchStepCost, hsm]]
          omega
      rw [htail (k + 1) rem hk1]
      simp only [hw, ↓reduceIte, Nat.add_zero]
      omega
    · have hwfalse : isRadiusCaptureWinAdj n adj k = false := Bool.eq_false_iff.mpr hw
      have hk1 : findFirstWinAdj n adj (k + 1) 0 = none := by
        rw [findFirstWinAdj_append_one, hk]
        simp [hwfalse]
      have hrest := ih (k + 1) hk1
      simp only [hwfalse, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma radiusCaptureRAMProg_core_spec (I : FinGraph) :
    ∃ st_end, ExitsWithin
        (RAMProgram.seq [.mov rN2 0, .loadConst rAns 0, .loadConst rFound 0]
          (RAMProgram.seq initSetupBlock
            (RAMProgram.seq isConnectedBlock
              (RAMProgram.seq (ifRegEqProg rConnected rZero [] (forRangeProg rK rN rcSearchBody))
                [.mov 0 rAns]))))
        (RAMState.ofList (encodeFinGraphRAM I)) st_end
        (if isConnectedBool I then
          3 + (6 * I.1 + 10) +
            (14 * (I.1 * I.1 * I.1 * I.1) + 18 * (I.1 * I.1 * I.1) +
              27 * (I.1 * I.1) + 13 * I.1 + 13) +
            (sumCost (fun k ↦ rcSearchStepCost I.1 (encodeFinGraph I) k + 1) 0 I.1 + 4) + 1
        else
          3 + (6 * I.1 + 10) +
            (14 * (I.1 * I.1 * I.1 * I.1) + 18 * (I.1 * I.1 * I.1) +
              27 * (I.1 * I.1) + 13 * I.1 + 13) + 3 + 1) ∧
      st_end.reg 0 = encodeENatNat (radiusCaptureNumber I.2) := by
  let n := I.1
  let adj := encodeFinGraph I
  let st0 := RAMState.ofList (encodeFinGraphRAM I)
  let pre : RAMProgram := [.mov rN2 0, .loadConst rAns 0, .loadConst rFound 0]
  let st1 := pre.foldl (fun s i ↦ i.exec s) st0
  have hex1 : ExitsWithin pre st0 st1 3 :=
    exitsWithin_linear_list pre (by decide) st0 (RAMState.ofList_pc _) (RAMState.ofList_halted _)
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, pre, st0]
  have h1N2 : st1'.reg rN2 = n * n := by
    simp [st1', st1, pre, st0, length_encodeFinGraphRAM, n]
  have h1Ans : st1'.reg rAns = 0 := by
    simp [st1', st1, pre, st0]
  have h1Found : st1'.reg rFound = 0 := by
    simp [st1', st1, pre, st0]
  have h1Zero : st1'.reg rZero = 0 := by
    simp [st1', st1, pre, st0]
  have h1adj : MemTable st1'.mem 0 n adj := by
    intro idx _
    simpa [st1', st1, pre, st0] using ofList_encodeFinGraphRAM_mem I idx
  rcases initSetupBlock_exitsWithin n st1' rfl hh1 h1N2 with
    ⟨st2, hex2, h2N, h2N2, h2Dist, h2Win, h2Rob, h2Next, h2Pres, h2Mem⟩
  let st2' := { st2 with pc := 0 }
  have hh2 : st2'.halted = false := by rcases hex2 with ⟨_, _, _, _, _, h⟩; exact h
  have h2Ans : st2'.reg rAns = 0 := by simpa [st2'] using (h2Pres rAns (by decide)).trans h1Ans
  have h2Found : st2'.reg rFound = 0 := by
    simpa [st2'] using (h2Pres rFound (by decide)).trans h1Found
  have h2Zero : st2'.reg rZero = 0 := by simpa [st2'] using (h2Pres rZero (by decide)).trans h1Zero
  have h2adj : MemTable st2'.mem 0 n adj := by simpa [st2', h2Mem] using h1adj
  rcases isConnectedBlock_exitsWithin n adj st2' rfl hh2 (by simpa [st2'] using h2N)
    (by simpa [st2'] using h2N2) (by simpa [st2'] using h2Dist)
    (by simpa [st2'] using h2Next) h2Zero h2adj with ⟨st3, hex3, h3Conn, h3out, h3Pres⟩
  let st3' := { st3 with pc := 0 }
  have hh3 : st3'.halted = false := by rcases hex3 with ⟨_, _, _, _, _, h⟩; exact h
  have h3N : st3'.reg rN = n := by simpa [st3'] using (h3Pres rN (by decide)).trans h2N
  have h3N2 : st3'.reg rN2 = n * n := by simpa [st3'] using (h3Pres rN2 (by decide)).trans h2N2
  have h3Dist : st3'.reg rDistBase = n * n := by
    simpa [st3'] using (h3Pres rDistBase (by decide)).trans h2Dist
  have h3Win : st3'.reg rWinBase = 2 * (n * n) := by
    simpa [st3'] using (h3Pres rWinBase (by decide)).trans h2Win
  have h3Rob : st3'.reg rRobBase = 3 * (n * n) := by
    simpa [st3'] using (h3Pres rRobBase (by decide)).trans h2Rob
  have h3Next : st3'.reg rNextBase = 4 * (n * n) := by
    simpa [st3'] using (h3Pres rNextBase (by decide)).trans h2Next
  have h3Zero : st3'.reg rZero = 0 := by simpa [st3'] using (h3Pres rZero (by decide)).trans h2Zero
  have h3Ans : st3'.reg rAns = 0 := by simpa [st3'] using (h3Pres rAns (by decide)).trans h2Ans
  have h3Found : st3'.reg rFound = 0 := by
    simpa [st3'] using (h3Pres rFound (by decide)).trans h2Found
  have h3adj : MemTable st3'.mem 0 n adj :=
    memTable_congr h2adj fun idx hidx ↦ by simpa [st3'] using h3out idx (Or.inl hidx)
  have hconn_eq : isConnectedAdj n adj = isConnectedBool I := (isConnectedBool_def I).symm
  let condProg := ifRegEqProg rConnected rZero [] (forRangeProg rK rN rcSearchBody)
  let Pcond : RAMState → Prop := fun s ↦
    s.reg rAns = encodeENatNat (radiusCaptureAlg I)
  have hcond : ∃ st4, ExitsWithin condProg st3' st4
      ((if isConnectedBool I then sumCost (fun k ↦ rcSearchStepCost n adj k + 1) 0 n + 2
        else 1) + 2) ∧
      Pcond { st4 with pc := 0 } := by
    refine ifRegEq_exitsWithin rfl hh3 (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
    · have hcf : isConnectedBool I = false := by
        have hv : st3'.reg rConnected = if isConnectedBool I then 1 else 0 := by
          simpa [st3', hconn_eq] using h3Conn
        rw [h3Zero] at heq0
        cases hb : isConnectedBool I with
        | false => rfl
        | true => rw [hb] at hv; simp [hv] at heq0
      refine ⟨st3', exitsWithin_mono (by simp [hcf]) (exitsWithin_nil st3' rfl hh3), ?_⟩
      simp [Pcond, radiusCaptureAlg_def, hcf, h3Ans]
    · have hct : isConnectedBool I = true := by
        have hv : st3'.reg rConnected = if isConnectedBool I then 1 else 0 := by
          simpa [st3', hconn_eq] using h3Conn
        rw [h3Zero] at hne0
        cases hb : isConnectedBool I with
        | false => rw [hb] at hv; simp [hv] at hne0
        | true => rfl
      let InvK : ℕ → RAMState → Prop := fun k s ↦
        s.reg rN = n ∧ s.reg rN2 = n * n ∧ s.reg rDistBase = n * n ∧
        s.reg rWinBase = 2 * (n * n) ∧ s.reg rRobBase = 3 * (n * n) ∧
        s.reg rNextBase = 4 * (n * n) ∧ s.reg rZero = 0 ∧
        MemTable s.mem 0 n adj ∧
        (match findFirstWinAdj n adj k 0 with
          | some m => s.reg rFound = 1 ∧ s.reg rAns = m + 1
          | none => s.reg rFound = 0 ∧ s.reg rAns = 0)
      have hinvK0 : InvK 0 { st3' with reg := Function.update st3'.reg rK 0 } := by
        dsimp only [InvK]
        refine ⟨by simp [h3N], by simp [h3N2], by simp [h3Dist], by simp [h3Win],
          by simp [h3Rob], by simp [h3Next], by simp [h3Zero], by simpa using h3adj, ?_⟩
        simp [findFirstWinAdj_zero, h3Found, h3Ans]
      have hstepK : ∀ k < n, ∀ s, s.pc = 0 → s.halted = false →
          s.reg rK = k → s.reg rN = n → InvK k s →
          ∃ s', ExitsWithin rcSearchBody s s' (rcSearchStepCost n adj k) ∧
            s'.reg rK = k ∧ s'.reg rN = n ∧ InvK (k + 1) { s' with pc := 0 } := by
        intro k hk s hspc shh hsK hsN
          ⟨_, hsN2, hsDist, hsWin, hsRob, hsNext, hsZero, hsAdj, hsMatch⟩
        let Pk : RAMState → Prop := fun s' ↦
          s'.reg rK = k ∧ s'.reg rN = n ∧ InvK (k + 1) s'
        have hif : ∃ s', ExitsWithin rcSearchBody s s'
            ((if (findFirstWinAdj n adj k 0).isSome then 0 else winCheckTime n + 9) + 2) ∧
            Pk { s' with pc := 0 } := by
          refine ifRegEq_exitsWithin hspc shh (fun heqf ↦ ?_) (fun hnef ↦ ?_)
          · have hnone : findFirstWinAdj n adj k 0 = none := by
              rw [hsZero] at heqf
              cases hm : findFirstWinAdj n adj k 0 with
              | none => rfl
              | some m =>
                simp only [hm] at hsMatch
                omega
            rcases winCheckBlock_exitsWithin n k adj s hspc shh hsK hsN hsN2 hsDist hsWin hsRob
              hsNext hsZero hsAdj with ⟨s1, hex1', h1WF, h1out, h1Pres⟩
            let s1' := { s1 with pc := 0 }
            have hs1hh : s1'.halted = false := by rcases hex1' with ⟨_, _, _, _, _, h⟩; exact h
            have h1K : s1'.reg rK = k := by simpa [s1'] using (h1Pres rK (by decide)).trans hsK
            have h1N : s1'.reg rN = n := by simpa [s1'] using (h1Pres rN (by decide)).trans hsN
            have h1N2 : s1'.reg rN2 = n * n := by
              simpa [s1'] using (h1Pres rN2 (by decide)).trans hsN2
            have h1Dist : s1'.reg rDistBase = n * n := by
              simpa [s1'] using (h1Pres rDistBase (by decide)).trans hsDist
            have h1Win : s1'.reg rWinBase = 2 * (n * n) := by
              simpa [s1'] using (h1Pres rWinBase (by decide)).trans hsWin
            have h1Rob : s1'.reg rRobBase = 3 * (n * n) := by
              simpa [s1'] using (h1Pres rRobBase (by decide)).trans hsRob
            have h1Next : s1'.reg rNextBase = 4 * (n * n) := by
              simpa [s1'] using (h1Pres rNextBase (by decide)).trans hsNext
            have h1Zero : s1'.reg rZero = 0 := by
              simpa [s1'] using (h1Pres rZero (by decide)).trans hsZero
            have hsMatchNone := hsMatch
            rw [hnone] at hsMatchNone
            dsimp only at hsMatchNone
            have h1Found : s1'.reg rFound = 0 := by
              simpa [s1'] using (h1Pres rFound (by decide)).trans hsMatchNone.1
            have h1Ans : s1'.reg rAns = 0 := by
              simpa [s1'] using (h1Pres rAns (by decide)).trans hsMatchNone.2
            have h1Adj : MemTable s1'.mem 0 n adj :=
              memTable_congr hsAdj fun idx hidx ↦ by simpa [s1'] using h1out idx (Or.inl hidx)
            let Pbranch : RAMState → Prop := fun s2 ↦
              s2.reg rK = k ∧ s2.reg rN = n ∧ InvK (k + 1) s2
            have hbranch : ∃ s2, ExitsWithin
                (ifRegEqProg rWinFlag rZero [] [.addConst rAns rK 1, .loadConst rFound 1])
                s1' s2 (2 + 2) ∧ Pbranch { s2 with pc := 0 } := by
              refine ifRegEq_exitsWithin rfl hs1hh (fun heqw ↦ ?_) (fun hnew ↦ ?_)
              · have hwf : isRadiusCaptureWinAdj n adj k = false := by
                  have hv : s1'.reg rWinFlag = if isRadiusCaptureWinAdj n adj k then 1 else 0 := by
                    simpa [s1'] using h1WF
                  rw [h1Zero] at heqw
                  cases hb : isRadiusCaptureWinAdj n adj k with
                  | false => rfl
                  | true => rw [hb] at hv; simp [hv] at heqw
                refine ⟨s1', exitsWithin_mono (by decide) (exitsWithin_nil s1' rfl hs1hh),
                  h1K, h1N, ⟨h1N, h1N2, h1Dist, h1Win, h1Rob, h1Next, h1Zero, h1Adj, ?_⟩⟩
                rw [findFirstWinAdj_append_one, hnone]
                simp [hwf, h1Found, h1Ans]
              · have hwt : isRadiusCaptureWinAdj n adj k = true := by
                  have hv : s1'.reg rWinFlag = if isRadiusCaptureWinAdj n adj k then 1 else 0 := by
                    simpa [s1'] using h1WF
                  rw [h1Zero] at hnew
                  cases hb : isRadiusCaptureWinAdj n adj k with
                  | false => rw [hb] at hv; simp [hv] at hnew
                  | true => rfl
                let upd : RAMProgram := [.addConst rAns rK 1, .loadConst rFound 1]
                let s2 := upd.foldl (fun z i ↦ i.exec z) s1'
                refine ⟨s2, exitsWithin_mono (by decide)
                  (exitsWithin_linear_list upd (by decide) s1' rfl hs1hh), ?_⟩
                dsimp only [Pbranch, InvK]
                refine ⟨by simp [s2, upd, h1K], by simp [s2, upd, h1N], by simp [s2, upd, h1N],
                  by simp [s2, upd, h1N2], by simp [s2, upd, h1Dist], by simp [s2, upd, h1Win],
                  by simp [s2, upd, h1Rob], by simp [s2, upd, h1Next], by simp [s2, upd, h1Zero],
                  by simpa [s2, upd] using h1Adj, ?_⟩
                rw [findFirstWinAdj_append_one, hnone]
                simp [hwt, s2, upd, h1K]
            rcases hbranch with ⟨s2, hex2', h2K', h2N', h2Inv'⟩
            refine ⟨s2.shiftPC winCheckBlock.length,
              exitsWithin_mono ?_ (exitsWithin_seq hex1' hex2'),
              by simpa [RAMState.shiftPC_reg] using h2K',
              by simpa [RAMState.shiftPC_reg] using h2N',
              by simpa [shiftPC_with_pc_zero] using h2Inv'⟩
            simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, winCheckTime]
            omega
          · have hsome : ∃ m, findFirstWinAdj n adj k 0 = some m := by
              rw [hsZero] at hnef
              cases hm : findFirstWinAdj n adj k 0 with
              | none =>
                simp only [hm] at hsMatch
                exact (hnef hsMatch.1).elim
              | some m => exact ⟨m, rfl⟩
            rcases hsome with ⟨m, hm⟩
            refine ⟨s, exitsWithin_mono (by simp [hm]) (exitsWithin_nil s hspc shh),
              hsK, hsN, ⟨hsN, hsN2, hsDist, hsWin, hsRob, hsNext, hsZero, hsAdj, ?_⟩⟩
            rw [findFirstWinAdj_append_one, hm]
            simpa [hm] using hsMatch
        rcases hif with ⟨s', hs'ex, hs'K, hs'N, hs'Inv⟩
        exact ⟨s', exitsWithin_mono (by simp only [rcSearchStepCost]; split_ifs <;> omega) hs'ex,
          hs'K, hs'N, hs'Inv⟩
      rcases forRange_exitsWithin_cost (by decide : rK ≠ rN) InvK st3' rfl hh3 h3N hinvK0 hstepK
        (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
          ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4],
           by simp [h5], by simp [h6], by simp [h7], h8,
           by simpa [Function.update_of_ne (by decide : rFound ≠ rK),
             Function.update_of_ne (by decide : rAns ≠ rK)] using h9⟩)
        with ⟨st4, hex4, _, _, ⟨_, _, _, _, _, _, _, _, h4Match⟩⟩
      dsimp only at h4Match
      refine ⟨st4, exitsWithin_mono (by simp [hct]) hex4, ?_⟩
      simp only [Pcond, radiusCaptureAlg_def, hct, ↓reduceIte]
      cases hm : findFirstWinAdj n adj n 0 with
      | none =>
        simp only [hm] at h4Match
        simp [h4Match.2]
      | some m =>
        simp only [hm] at h4Match
        simp [h4Match.2]
  rcases hcond with ⟨st4, hex4, h4Ans⟩
  let st4' := { st4 with pc := 0 }
  have hh4 : st4'.halted = false := by rcases hex4 with ⟨_, _, _, _, _, h⟩; exact h
  let post : RAMProgram := [.mov 0 rAns]
  let st5 := post.foldl (fun s i ↦ i.exec s) st4'
  have hex5 : ExitsWithin post st4' st5 1 :=
    exitsWithin_linear_list post (by decide) st4' rfl hh4
  have hexFull := exitsWithin_seq hex1
    (exitsWithin_seq hex2 (exitsWithin_seq hex3 (exitsWithin_seq hex4 hex5)))
  refine ⟨_, exitsWithin_mono ?_ hexFull, ?_⟩
  · cases hb : isConnectedBool I with
    | true =>
      dsimp only [n, adj]
      simp only [↓reduceIte]
      omega
    | false =>
      dsimp only [n]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
  · rw [← radiusCaptureAlg_eq I]
    simpa [st5, post, st4', Pcond] using h4Ans

/-- Exact correctness, $O(n^6)$ halting bound, and adaptive `radiusCaptureOps` bound for
`radiusCaptureRAMProg`. -/
theorem radiusCaptureRAMProg_spec (I : FinGraph) :
    radiusCaptureRAMProg.HaltsIn (RAMState.ofList (encodeFinGraphRAM I))
      (300 * I.1 ^ 6 + 50) ∧
    radiusCaptureRAMProg.evalOutput (RAMState.ofList (encodeFinGraphRAM I)) =
      encodeENatNat (radiusCaptureNumber I.2) := by
  rcases radiusCaptureRAMProg_core_spec I with ⟨st_end, hex, hreg⟩
  have hcost_le : ∀ k, rcSearchStepCost I.1 (encodeFinGraph I) k + 1 ≤ winCheckTime I.1 + 12 := by
    intro k
    simp only [rcSearchStepCost]
    split_ifs <;> omega
  have hsum := sumCost_le_const (fun k ↦ rcSearchStepCost I.1 (encodeFinGraph I) k + 1)
    (winCheckTime I.1 + 12) 0 I.1 hcost_le
  have hbound : (if isConnectedBool I then
      3 + (6 * I.1 + 10) +
        (14 * (I.1 * I.1 * I.1 * I.1) + 18 * (I.1 * I.1 * I.1) +
          27 * (I.1 * I.1) + 13 * I.1 + 13) +
        (sumCost (fun k ↦ rcSearchStepCost I.1 (encodeFinGraph I) k + 1) 0 I.1 + 4) + 1
    else
      3 + (6 * I.1 + 10) +
        (14 * (I.1 * I.1 * I.1 * I.1) + 18 * (I.1 * I.1 * I.1) +
          27 * (I.1 * I.1) + 13 * I.1 + 13) + 3 + 1) + 1 ≤ 300 * I.1 ^ 6 + 50 := by
    have hp := radiusCapture_poly_le I.1
    simp only [winCheckTime] at hsum
    split_ifs <;> omega
  rcases halt_of_exitsWithin hex with ⟨hhalt, heval⟩
  rw [radiusCaptureRAMProg_def]
  exact ⟨hhalt.mono hbound, heval.trans hreg⟩

/-- Corollary 5 (`main.tex:145–148`): determining $\mathrm{rc}(G)$
(`encodeENatNat ∘ radiusCaptureNumber`) belongs to
`ComputesInTime encodeFinGraphRAM (fun I : FinGraph ↦ I.1) (fun n ↦ 300 * n ^ 6 + 50)` on the
formal unit-cost RAM model. -/
theorem computesInTime_radiusCaptureNumber_O_n6 :
    ComputesInTime encodeFinGraphRAM (fun I : FinGraph ↦ I.1) (fun n ↦ 300 * n ^ 6 + 50)
      (fun I ↦ encodeENatNat (radiusCaptureNumber I.2)) :=
  computesInTime_iff.mpr
    ⟨radiusCaptureRAMProg, RAMProgram.computesInTime_iff.mpr radiusCaptureRAMProg_spec⟩

/-- Operational link to `radiusCaptureOps` for nonempty graphs (`1 ≤ I.1`): the actual halting
time `radiusCaptureRAMProg.evalTime` on `RAMState.ofList (encodeFinGraphRAM I)` is bounded by
`105 * radiusCaptureOps I`. -/
theorem radiusCaptureRAMProg_evalTime_le_radiusCaptureOps_of_pos (I : FinGraph) (hn : 1 ≤ I.1) :
    radiusCaptureRAMProg.evalTime (RAMState.ofList (encodeFinGraphRAM I)) ≤
      105 * radiusCaptureOps I := by
  rcases radiusCaptureRAMProg_core_spec I with ⟨st_end, hex, _⟩
  rcases halt_of_exitsWithin hex with ⟨hhalt, _⟩
  rw [radiusCaptureRAMProg_def]
  refine (RAMProgram.evalTime_le_of_haltsIn hhalt).trans ?_
  have hconn := isConnectedRAM_le_ops hn
  rw [radiusCaptureOps_def]
  cases hc : isConnectedBool I with
  | true =>
    have hsum := sumCost_rcSearch_le_ops I.1 hn (encodeFinGraph I) I.1 0
      (by simp [findFirstWinAdj_zero])
    simp only [↓reduceIte]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega

/-- Uniform operational link to `radiusCaptureOps` for all graphs `I : FinGraph` (including
`I.1 = 0`): `radiusCaptureRAMProg.evalTime ≤ 105 * radiusCaptureOps I + 60`. -/
theorem radiusCaptureRAMProg_evalTime_le_radiusCaptureOps (I : FinGraph) :
    radiusCaptureRAMProg.evalTime (RAMState.ofList (encodeFinGraphRAM I)) ≤
      105 * radiusCaptureOps I + 60 := by
  rcases Nat.eq_zero_or_pos I.1 with hn0 | hn
  · rcases radiusCaptureRAMProg_spec I with ⟨hhalt, _⟩
    have hle := RAMProgram.evalTime_le_of_haltsIn hhalt
    rw [hn0] at hle
    omega
  · exact (radiusCaptureRAMProg_evalTime_le_radiusCaptureOps_of_pos I hn).trans (by omega)

end RadiusCaptureRAM

end Papers.arxiv_2502_10136
