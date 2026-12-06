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

public import Papers.arxiv_2502_10136.ComplexityRAMCore
public import Papers.arxiv_2502_10136.ComplexityRAMBFS

import Mathlib.Tactic.Ring

/-!
# Unit-Cost RAM Retro-Analysis Blocks

Constructs and verifies the unit-cost Random-Access Machine (`PaperLib.Computability.RAMProgram`)
retro-analysis step blocks supporting Corollary 5 (`main.tex:145–148`) under standard Lean axioms:

* `Papers.arxiv_2502_10136.robSafeBlock`: Pass 1 (`robSafeTable`) in $O(n^3)$ steps.
* `Papers.arxiv_2502_10136.copWinNextBlock`: Pass 2 (`copWinNextTable`) in $O(n^3)$ steps.
* `Papers.arxiv_2502_10136.winStepBlock`: combined 2-pass retro-analysis round (`winStepTable`)
  in $O(n^3)$ steps.

Top-level programs `winCheckBlock`, `isRadiusCaptureWinRAMProg` ($O(n^5)$), and
`radiusCaptureRAMProg` ($O(n^6)$ and linear in `radiusCaptureOps`) are built on top of these
blocks in `Papers/arxiv_2502_10136/ComplexityRAMMain.lean`.

## Main declarations

* `Papers.arxiv_2502_10136.robSafeBlock`, `Papers.arxiv_2502_10136.robSafeBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.copWinNextBlock`, `Papers.arxiv_2502_10136.copWinNextBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.winStepBlock`, `Papers.arxiv_2502_10136.winStepBlock_exitsWithin`.

## Source correspondence

* Section 3 (Bounds and complexity, `main.tex`, lines 143–152):
  Retro-analysis subroutine blocks for Corollary 5 (completed in `ComplexityRAMMain.lean`).

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.Computability

namespace Papers.arxiv_2502_10136

/-! ### 1. Retro-Analysis Step Blocks (`robSafeTable`, `copWinNextTable`, `winStepTable`) -/

section RetroAnalysisBlocks

/-- Inner `w`-loop body of `robSafeBlock` checking robber safety at neighbor `w`. -/
def robSafeWBody : RAMProgram :=
  RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp2]
    (RAMProgram.seq (ifRegEqProg rTmp3 rZero
        (ifRegEqProg rJ rW [.loadConst rFlag 0]
          (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp1]
            (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 0])))
        [])
      [.addConst rTmp1 rTmp1 1, .addConst rTmp2 rTmp2 1])

/-- Inner `j`-loop body of `robSafeBlock` updating `robSafeTable[i, j]`. -/
def robSafeJBody : RAMProgram :=
  RAMProgram.seq [.loadConst rFlag 1, .mov rTmp1 rRowJ, .add rTmp2 rWinBase rRowI]
    (RAMProgram.seq (forRangeProg rW rN robSafeWBody)
      (RAMProgram.seq
        (RAMProgram.seq [.add rTmp1 rDistBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
          (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1]))
        [.add rTmp1 rRobBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag,
          .add rRowJ rRowJ rN]))

/-- Pass 1 of retro-analysis: writes `robSafeTable n adj distTbl curWin` into `rRobBase`. -/
def robSafeBlock : RAMProgram :=
  RAMProgram.seq [RAMInstr.loadConst rRowI 0]
    (forRangeProg rI rN
      (RAMProgram.seq [RAMInstr.loadConst rRowJ 0]
        ((forRangeProg rJ rN robSafeJBody).seq [.add rRowI rRowI rN])))

/-- Definitional equality for `robSafeBlock`. -/
lemma robSafeBlock_def :
    robSafeBlock =
      RAMProgram.seq [RAMInstr.loadConst rRowI 0]
        (forRangeProg rI rN
          (RAMProgram.seq [RAMInstr.loadConst rRowJ 0]
            ((forRangeProg rJ rN robSafeJBody).seq [.add rRowI rRowI rN]))) := by
  rfl

lemma robSafeBlock_exitsWithin (n : ℕ) (adjBits distTbl curWin : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrDist : st.reg rDistBase = n * n)
    (hrWin : st.reg rWinBase = 2 * (n * n)) (hrRob : st.reg rRobBase = 3 * (n * n))
    (hrZero : st.reg rZero = 0)
    (hadj : MemTable st.mem 0 n adjBits)
    (hdist : MemTable st.mem (n * n) n distTbl)
    (hwin : MemTable st.mem (2 * (n * n)) n curWin) :
    ∃ st', ExitsWithin robSafeBlock st st' (14 * (n * n * n) + 18 * (n * n) + 7 * n + 3) ∧
      MemTable st'.mem (3 * (n * n)) n (robSafeTable n adjBits distTbl curWin) ∧
      (∀ a, a < 3 * (n * n) ∨ 4 * (n * n) ≤ a → st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] →
        st'.reg r = st.reg r) := by
  let st1 := (RAMInstr.loadConst rRowI 0).exec st
  have h1 : ExitsWithin [RAMInstr.loadConst rRowI 0] st st1 1 :=
    exitsWithin_instr (.loadConst rRowI 0) st hpc hh
      ⟨by simp [RAMInstr.exec_loadConst, hpc], by simp [RAMInstr.exec_loadConst, hh]⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, RAMInstr.exec_loadConst, hh]
  have hrN1 : st1'.reg rN = n := by simp [st1', st1, RAMInstr.exec_loadConst, hrN]
  let InvI : ℕ → RAMState → Prop := fun c' s ↦
    s.reg rRowI = c' * n ∧ s.reg rDistBase = n * n ∧
    s.reg rWinBase = 2 * (n * n) ∧ s.reg rRobBase = 3 * (n * n) ∧ s.reg rZero = 0 ∧
    (∀ u < c', ∀ v < n, s.mem (3 * (n * n) + (u * n + v)) =
      if (robSafeTable n adjBits distTbl curWin).getD (u * n + v) false then 1 else 0) ∧
    (∀ a, a < 3 * (n * n) ∨ 4 * (n * n) ≤ a → s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] → s.reg r = st.reg r)
  have hinvI0 : InvI 0 { st1' with reg := Function.update st1'.reg rI 0 } := by
    refine ⟨by simp [st1', st1, RAMInstr.exec_loadConst],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrDist],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrWin],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrRob],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrZero],
      fun u hu ↦ by simp at hu,
      fun _ _ ↦ by simp [st1', st1, RAMInstr.exec_loadConst], fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [st1', st1, RAMInstr.exec_loadConst, Function.update_of_ne hr.1,
      Function.update_of_ne hr.2.2.2.1]
  have hstepI : ∀ c' < n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rI = c' → s.reg rN = n → InvI c' s →
      ∃ s', ExitsWithin (RAMProgram.seq [RAMInstr.loadConst rRowJ 0]
          ((forRangeProg rJ rN robSafeJBody).seq [.add rRowI rRowI rN])) s s'
          (14 * (n * n) + 18 * n + 4) ∧
        s'.reg rI = c' ∧ s'.reg rN = n ∧ InvI (c' + 1) { s' with pc := 0 } := by
    intro c' hc' s hspc shh hsI hsN
      ⟨hsRowI, hsDist, hsWin, hsRob, hsZero, hmemI, hmemOut, hpres⟩
    let s1 := (RAMInstr.loadConst rRowJ 0).exec s
    have hs1ex : ExitsWithin [RAMInstr.loadConst rRowJ 0] s s1 1 :=
      exitsWithin_instr (.loadConst rRowJ 0) s hspc shh
        ⟨by simp [RAMInstr.exec_loadConst, hspc], by simp [RAMInstr.exec_loadConst, shh]⟩
    let s1' := { s1 with pc := 0 }
    have hs1hh : s1'.halted = false := by simp [s1', s1, RAMInstr.exec_loadConst, shh]
    have hs1N : s1'.reg rN = n := by simp [s1', s1, RAMInstr.exec_loadConst, hsN]
    let InvJ : ℕ → RAMState → Prop := fun r u ↦
      u.reg rI = c' ∧ u.reg rRowI = c' * n ∧ u.reg rRowJ = r * n ∧
      u.reg rDistBase = n * n ∧ u.reg rWinBase = 2 * (n * n) ∧
      u.reg rRobBase = 3 * (n * n) ∧ u.reg rZero = 0 ∧
      (∀ u₀ < c', ∀ v < n, u.mem (3 * (n * n) + (u₀ * n + v)) =
        if (robSafeTable n adjBits distTbl curWin).getD (u₀ * n + v) false then 1 else 0) ∧
      (∀ v < r, u.mem (3 * (n * n) + (c' * n + v)) =
        if (robSafeTable n adjBits distTbl curWin).getD (c' * n + v) false then 1 else 0) ∧
      (∀ a, a < 3 * (n * n) ∨ 4 * (n * n) ≤ a → u.mem a = st.mem a) ∧
      (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] →
        u.reg reg = st.reg reg)
    have hinvJ0 : InvJ 0 { s1' with reg := Function.update s1'.reg rJ 0 } := by
      refine ⟨by simp [s1', s1, RAMInstr.exec_loadConst, hsI],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsRowI],
        by simp [s1', s1, RAMInstr.exec_loadConst],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsDist],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsWin],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsRob],
        by simp [s1', s1, RAMInstr.exec_loadConst, hsZero],
        by simpa [s1', s1, RAMInstr.exec_loadConst] using hmemI,
        fun _ hv ↦ by simp at hv,
        by simpa [s1', s1, RAMInstr.exec_loadConst] using hmemOut, fun reg hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [s1', s1, RAMInstr.exec_loadConst, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2.2.2.1]
      exact hpres reg (by simp [hr.1, hr.2.1, hr.2.2])
    have hstepJ : ∀ r < n, ∀ u, u.pc = 0 → u.halted = false →
        u.reg rJ = r → u.reg rN = n → InvJ r u →
        ∃ u', ExitsWithin robSafeJBody u u' (14 * n + 15) ∧
          u'.reg rJ = r ∧ u'.reg rN = n ∧ InvJ (r + 1) { u' with pc := 0 } := by
      intro r hr u hupc uhh huJ huN ⟨huI, huRowI, huRowJ, huDist, huWin, huRob, huZero,
        humemI, humemJ, humemOut, hupres⟩
      let jpre : RAMProgram := [.loadConst rFlag 1, .mov rTmp1 rRowJ, .add rTmp2 rWinBase rRowI]
      let u1 := jpre.foldl (fun z i ↦ i.exec z) u
      have hjpre : ExitsWithin jpre u u1 3 :=
        exitsWithin_linear_list jpre (by decide) u hupc uhh
      have hhu1 : u1.halted = false := by rcases hjpre with ⟨_, _, _, _, _, h⟩; exact h
      have hu1N : u1.reg rN = n := by
        simp [u1, jpre, RAMInstr.exec_loadConst, RAMInstr.exec_mov, RAMInstr.exec_add,
          Function.update_of_ne, huN]
      let InvW : ℕ → RAMState → Prop := fun w z ↦
        z.reg rI = c' ∧ z.reg rJ = r ∧ z.reg rRowI = c' * n ∧ z.reg rRowJ = r * n ∧
        z.reg rN = n ∧ z.reg rDistBase = n * n ∧ z.reg rWinBase = 2 * (n * n) ∧
        z.reg rRobBase = 3 * (n * n) ∧ z.reg rZero = 0 ∧
        z.reg rTmp1 = r * n + w ∧ z.reg rTmp2 = 2 * (n * n) + (c' * n + w) ∧
        z.reg rFlag = (if ∀ r' < w, (r = r' ∨ adjBits.getD (r * n + r') false = true) →
          curWin.getD (c' * n + r') false = true then 1 else 0) ∧
        z.mem = u.mem ∧
        (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] →
          z.reg reg = st.reg reg)
      have hinvW0 : InvW 0 { { u1 with pc := 0 } with
          reg := Function.update ({ u1 with pc := 0 }).reg rW 0 } := by
        dsimp only [InvW]
        refine ⟨by simp [u1, jpre, huI], by simp [u1, jpre, huJ],
          by simp [u1, jpre, huRowI], by simp [u1, jpre, huRowJ], by simp [u1, jpre, huN],
          by simp [u1, jpre, huDist], by simp [u1, jpre, huWin],
          by simp [u1, jpre, huRob], by simp [u1, jpre, huZero],
          by simp [u1, jpre, huRowJ], by simp [u1, jpre, huWin, huRowI],
          by simp [u1, jpre], by simp [u1, jpre], fun reg hr' ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [u1, jpre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst,
          RAMInstr.exec_mov, RAMInstr.exec_add, Function.update_of_ne hr'.2.2.1,
          Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
          Function.update_of_ne hr'.2.2.2.2.2.1, Function.update_of_ne hr'.2.2.2.2.2.2.1]
        exact hupres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
      have hstepW : ∀ w < n, ∀ z, z.pc = 0 → z.halted = false →
          z.reg rW = w → z.reg rN = n → InvW w z →
          ∃ z', ExitsWithin robSafeWBody z z' 11 ∧
            z'.reg rW = w ∧ z'.reg rN = n ∧ InvW (w + 1) { z' with pc := 0 } := by
        intro w hw z hzpc hzhh hzW hzN
          ⟨hzI, hzJ, hzRowI, hzRowJ, _, hzDist, hzWin, hzRob, hzZero, hzT1, hzT2, hzFlag,
            hzMem, hzPres⟩
        let z1 := (RAMInstr.loadMem rTmp3 rTmp2).exec z
        have hz1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp2] z z1 1 :=
          exitsWithin_instr (.loadMem rTmp3 rTmp2) z hzpc hzhh
            ⟨by simp [RAMInstr.exec_loadMem, hzpc], by simp [RAMInstr.exec_loadMem, hzhh]⟩
        let z1' := { z1 with pc := 0 }
        have hz1hh : z1'.halted = false := by simp [z1', z1, RAMInstr.exec_loadMem, hzhh]
        have hwin_w : z.mem (2 * (n * n) + (c' * n + w)) =
            if curWin.getD (c' * n + w) false then 1 else 0 := by
          have hlt1 : 2 * (n * n) + (c' * n + w) < 3 * (n * n) := by
            have h1 := idx_lt_sq hc' hw
            rw [show (3 : ℕ) * (n * n) = 2 * (n * n) + n * n by ring]
            exact Nat.add_lt_add_left h1 _
          rw [hzMem, humemOut _ (Or.inl hlt1)]
          exact hwin (c' * n + w) (idx_lt_sq hc' hw)
        have hadj_w : z.mem (r * n + w) =
            if adjBits.getD (r * n + w) false then 1 else 0 := by
          have hlt2 : r * n + w < 3 * (n * n) := by
            calc r * n + w < n * n := idx_lt_sq hr hw
              _ = 1 * (n * n) := (one_mul _).symm
              _ ≤ 3 * (n * n) := Nat.mul_le_mul_right _ (by decide)
          rw [hzMem, humemOut _ (Or.inl hlt2)]
          have h0 := hadj (r * n + w) (idx_lt_sq hr hw)
          rwa [Nat.zero_add] at h0
        let Q := ∀ r' < w, (r = r' ∨ adjBits.getD (r * n + r') false = true) →
          curWin.getD (c' * n + r') false = true
        let Q' := ∀ r' < w + 1, (r = r' ∨ adjBits.getD (r * n + r') false = true) →
          curWin.getD (c' * n + r') false = true
        let innerCond := ifRegEqProg rTmp3 rZero
          (ifRegEqProg rJ rW [.loadConst rFlag 0]
            (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp1]
              (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 0]))) []
        let Pinner : RAMState → Prop := fun p ↦
          p.reg rI = c' ∧ p.reg rJ = r ∧ p.reg rW = w ∧ p.reg rRowI = c' * n ∧
          p.reg rRowJ = r * n ∧ p.reg rN = n ∧ p.reg rDistBase = n * n ∧
          p.reg rWinBase = 2 * (n * n) ∧ p.reg rRobBase = 3 * (n * n) ∧
          p.reg rZero = 0 ∧ p.reg rTmp1 = r * n + w ∧
          p.reg rTmp2 = 2 * (n * n) + (c' * n + w) ∧
          p.reg rFlag = (if Q' then 1 else 0) ∧ p.mem = u.mem ∧
          (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] →
            p.reg reg = st.reg reg)
        have hcond : ∃ p, ExitsWithin innerCond z1' p 8 ∧ Pinner { p with pc := 0 } := by
          refine ifRegEq_exitsWithin rfl hz1hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
          · have hwfalse : curWin.getD (c' * n + w) false = false := by
              have hv : z1'.reg rTmp3 = if curWin.getD (c' * n + w) false then 1 else 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, hzT2, hwin_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
              rw [hzr] at heq0
              cases hb : curWin.getD (c' * n + w) false with
              | false => rfl
              | true => rw [hb] at hv; simp [hv] at heq0
            refine ifRegEq_exitsWithin rfl hz1hh (fun heqrw ↦ ?_) (fun hnerw ↦ ?_)
            · have hrw : r = w := by
                simpa [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzJ, hzW] using heqrw
              have hnotQ' : ¬ Q' := fun h ↦ by
                have := h w (Nat.lt_succ_self w) (Or.inl hrw)
                rw [hwfalse] at this
                cases this
              let p := (RAMInstr.loadConst rFlag 0).exec z1'
              refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ z1' rfl hz1hh
                ⟨by simp [RAMInstr.exec_loadConst, z1'],
                 by simp [RAMInstr.exec_loadConst, hz1hh]⟩), ?_⟩
              dsimp only [Pinner]
              refine ⟨by simp [p, z1', z1, hzI], by simp [p, z1', z1, hzJ],
                by simp [p, z1', z1, hzW], by simp [p, z1', z1, hzRowI],
                by simp [p, z1', z1, hzRowJ], by simp [p, z1', z1, hzN],
                by simp [p, z1', z1, hzDist], by simp [p, z1', z1, hzWin],
                by simp [p, z1', z1, hzRob], by simp [p, z1', z1, hzZero],
                by simp [p, z1', z1, hzT1], by simp [p, z1', z1, hzT2],
                by simp [p, hnotQ'], by simp [p, z1', z1, hzMem], fun reg hr' ↦ ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
              simp only [p, z1', z1, RAMInstr.exec_loadConst, RAMInstr.exec_loadMem,
                Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
                Function.update_of_ne hr'.2.2.2.2.2.2.2.1]
              exact hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
            · have hrw : r ≠ w := by
                simpa [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzJ, hzW] using hnerw
              let q1 := (RAMInstr.loadMem rTmp3 rTmp1).exec z1'
              have hq1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp1] z1' q1 1 :=
                exitsWithin_instr (.loadMem rTmp3 rTmp1) z1' rfl hz1hh
                  ⟨by simp [RAMInstr.exec_loadMem, z1'],
                   by simp [RAMInstr.exec_loadMem, hz1hh]⟩
              let q1' := { q1 with pc := 0 }
              have hq1hh : q1'.halted = false := by simp [q1', q1, RAMInstr.exec_loadMem, hz1hh]
              have hq1cond : ∃ p, ExitsWithin (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 0])
                  q1' p 3 ∧ Pinner { p with pc := 0 } := by
                refine ifRegEq_exitsWithin rfl hq1hh (fun heqadj0 ↦ ?_) (fun hneadj0 ↦ ?_)
                · have hadjf : adjBits.getD (r * n + w) false = false := by
                    have hv : q1'.reg rTmp3 = if adjBits.getD (r * n + w) false then 1 else 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzT1,
                        hadj_w]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
                    rw [hzr] at heqadj0
                    cases hb : adjBits.getD (r * n + w) false with
                    | false => rfl
                    | true => rw [hb] at hv; simp [hv] at heqadj0
                  have hQQ' : Q' ↔ Q := by
                    simp only [Q', Q]
                    constructor
                    · exact fun h r' hr' hs ↦ h r' (Nat.lt_succ_of_lt hr') hs
                    · intro h r' hr' hs
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
                      · exact h r' hlt hs
                      · rcases hs with rfl | hadjt
                        · exact (hrw rfl).elim
                        · rw [List.getD_eq_getElem?_getD] at hadjf
                          simp [hadjf] at hadjt
                  refine ⟨q1', exitsWithin_mono (by decide) (exitsWithin_nil q1' rfl hq1hh), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [q1', q1, z1', z1, hzI], by simp [q1', q1, z1', z1, hzJ],
                    by simp [q1', q1, z1', z1, hzW], by simp [q1', q1, z1', z1, hzRowI],
                    by simp [q1', q1, z1', z1, hzRowJ], by simp [q1', q1, z1', z1, hzN],
                    by simp [q1', q1, z1', z1, hzDist], by simp [q1', q1, z1', z1, hzWin],
                    by simp [q1', q1, z1', z1, hzRob], by simp [q1', q1, z1', z1, hzZero],
                    by simp [q1', q1, z1', z1, hzT1], by simp [q1', q1, z1', z1, hzT2],
                    ?_, by simp [q1', q1, z1', z1, hzMem], fun reg hr' ↦ ?_⟩
                  · rw [show q1'.reg rFlag = z.reg rFlag by simp [q1', q1, z1', z1], hzFlag]
                    exact if_congr hQQ'.symm rfl rfl
                  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
                    simp only [q1', q1, z1', z1, RAMInstr.exec_loadMem,
                      Function.update_of_ne hr'.2.2.2.2.2.2.2.1]
                    exact hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
                · have hadjt : adjBits.getD (r * n + w) false = true := by
                    have hv : q1'.reg rTmp3 = if adjBits.getD (r * n + w) false then 1 else 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzT1,
                        hadj_w]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
                    rw [hzr] at hneadj0
                    cases hb : adjBits.getD (r * n + w) false with
                    | false => rw [hb] at hv; simp [hv] at hneadj0
                    | true => rfl
                  have hnotQ' : ¬ Q' := fun h ↦ by
                    have := h w (Nat.lt_succ_self w) (Or.inr hadjt)
                    rw [hwfalse] at this
                    cases this
                  let p := (RAMInstr.loadConst rFlag 0).exec q1'
                  refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ q1' rfl hq1hh
                    ⟨by simp [RAMInstr.exec_loadConst, q1'],
                     by simp [RAMInstr.exec_loadConst, hq1hh]⟩), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [p, q1', q1, z1', z1, hzI], by simp [p, q1', q1, z1', z1, hzJ],
                    by simp [p, q1', q1, z1', z1, hzW], by simp [p, q1', q1, z1', z1, hzRowI],
                    by simp [p, q1', q1, z1', z1, hzRowJ], by simp [p, q1', q1, z1', z1, hzN],
                    by simp [p, q1', q1, z1', z1, hzDist], by simp [p, q1', q1, z1', z1, hzWin],
                    by simp [p, q1', q1, z1', z1, hzRob], by simp [p, q1', q1, z1', z1, hzZero],
                    by simp [p, q1', q1, z1', z1, hzT1], by simp [p, q1', q1, z1', z1, hzT2],
                    by simp [p, hnotQ'], by simp [p, q1', q1, z1', z1, hzMem], fun reg hr' ↦ ?_⟩
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
                  simp only [p, q1', q1, z1', z1, RAMInstr.exec_loadConst, RAMInstr.exec_loadMem,
                    Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
                    Function.update_of_ne hr'.2.2.2.2.2.2.2.1]
                  exact hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
              rcases hq1cond with ⟨p, hpex, hpin⟩
              exact ⟨p.shiftPC 1, exitsWithin_mono (by decide) (exitsWithin_seq hq1 hpex),
                by simpa [shiftPC_with_pc_zero] using hpin⟩
          · have hwtrue : curWin.getD (c' * n + w) false = true := by
              have hv : z1'.reg rTmp3 = if curWin.getD (c' * n + w) false then 1 else 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, hzT2, hwin_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
              rw [hzr] at hne0
              cases hb : curWin.getD (c' * n + w) false with
              | false => rw [hb] at hv; simp [hv] at hne0
              | true => rfl
            have hQQ' : Q' ↔ Q := by
              simp only [Q', Q]
              constructor
              · exact fun h r' hr' hs ↦ h r' (Nat.lt_succ_of_lt hr') hs
              · intro h r' hr' hs
                rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
                · exact h r' hlt hs
                · exact hwtrue
            refine ⟨z1', exitsWithin_mono (by decide) (exitsWithin_nil z1' rfl hz1hh), ?_⟩
            dsimp only [Pinner]
            refine ⟨by simp [z1', z1, hzI], by simp [z1', z1, hzJ], by simp [z1', z1, hzW],
              by simp [z1', z1, hzRowI], by simp [z1', z1, hzRowJ], by simp [z1', z1, hzN],
              by simp [z1', z1, hzDist], by simp [z1', z1, hzWin], by simp [z1', z1, hzRob],
              by simp [z1', z1, hzZero], by simp [z1', z1, hzT1], by simp [z1', z1, hzT2],
              ?_, by simp [z1', z1, hzMem], fun reg hr' ↦ ?_⟩
            · rw [show z1'.reg rFlag = z.reg rFlag by simp [z1', z1], hzFlag]
              exact if_congr hQQ'.symm rfl rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
              simp only [z1', z1, RAMInstr.exec_loadMem,
                Function.update_of_ne hr'.2.2.2.2.2.2.2.1]
              exact hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
        rcases hcond with ⟨p, hpex, hpI, hpJ, hpW, hpRowI, hpRowJ, hpN, hpDist, hpWin, hpRob,
          hpZero, hpT1, hpT2, hpFlag, hpMem, hpPres⟩
        dsimp only at hpI hpJ hpW hpRowI hpRowJ hpN hpDist hpWin
        dsimp only at hpRob hpZero hpT1 hpT2 hpFlag hpMem hpPres
        have hphh : p.halted = false := by rcases hpex with ⟨_, _, _, _, _, h⟩; exact h
        let tail : RAMProgram := [.addConst rTmp1 rTmp1 1, .addConst rTmp2 rTmp2 1]
        let p' := tail.foldl (fun a instr ↦ instr.exec a) { p with pc := 0 }
        have htail : ExitsWithin tail { p with pc := 0 } p' 2 :=
          exitsWithin_linear_list tail (by decide) { p with pc := 0 } rfl hphh
        have h12 := exitsWithin_seq hz1 (exitsWithin_seq hpex htail)
        refine ⟨_, exitsWithin_mono (by decide) h12, ?_, ?_, ?_⟩
        · simp only [RAMState.shiftPC_reg]; simp [p', tail, RAMInstr.exec_addConst, hpW]
        · simp only [RAMState.shiftPC_reg]; simp [p', tail, RAMInstr.exec_addConst, hpN]
        · dsimp only [InvW]
          simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
          refine ⟨by simp [p', tail, hpI], by simp [p', tail, hpJ], by simp [p', tail, hpRowI],
            by simp [p', tail, hpRowJ], by simp [p', tail, hpN], by simp [p', tail, hpDist],
            by simp [p', tail, hpWin], by simp [p', tail, hpRob], by simp [p', tail, hpZero],
            by simp [p', tail, hpT1]; omega, by simp [p', tail, hpT2]; omega,
            by rw [show p'.reg rFlag = p.reg rFlag by simp [p', tail], hpFlag],
            by simp [p', tail, hpMem], fun reg hr' ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [p', tail, List.foldl_cons, List.foldl_nil, RAMInstr.exec_addConst,
            Function.update_of_ne hr'.2.2.2.2.2.2.1, Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hpPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
      rcases forRange_exitsWithin (by decide : rW ≠ rN) InvW { u1 with pc := 0 } rfl hhu1 hu1N
        hinvW0 hstepW
        (fun k z v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
          ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
           by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h10],
           by simp [h11], by simp [h12], h13,
           fun reg hr' ↦ by
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
             simp [Function.update_of_ne hr'.2.2.1,
               h14 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩)
        with ⟨u2, hu2ex, _, _, ⟨hu2I, hu2J, hu2RowI, hu2RowJ, hu2N, hu2Dist,
          hu2Win, hu2Rob, hu2Zero, _, _, hu2Flag, hu2Mem, hu2Pres⟩⟩
      dsimp only at hu2I hu2J hu2RowI hu2RowJ hu2N hu2Dist
      dsimp only at hu2Win hu2Rob hu2Zero hu2Flag hu2Mem hu2Pres
      have hu2hh : u2.halted = false := by rcases hu2ex with ⟨_, _, _, _, _, h⟩; exact h
      let midPre : RAMProgram :=
        [.add rTmp1 rDistBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
      let u3 := midPre.foldl (fun z i ↦ i.exec z) { u2 with pc := 0 }
      have hmidPre : ExitsWithin midPre { u2 with pc := 0 } u3 3 :=
        exitsWithin_linear_list midPre (by decide) { u2 with pc := 0 } rfl hu2hh
      let u3' := { u3 with pc := 0 }
      have hu3hh : u3'.halted = false := by
        simp [u3', u3, midPre, RAMInstr.exec_add, RAMInstr.exec_loadMem, hu2hh]
      have hdist_cr : u3'.mem (n * n + (c' * n + r)) =
          if distTbl.getD (c' * n + r) false then 1 else 0 := by
        have hlt_sq := idx_lt_sq hc' hr
        simp only [u3', u3, midPre, List.foldl_cons, List.foldl_nil,
          RAMInstr.exec_add, RAMInstr.exec_loadMem, hu2Mem]
        rw [humemOut _ (Or.inl (by omega))]
        exact hdist (c' * n + r) hlt_sq
      let Rrob := distTbl.getD (c' * n + r) false = true ∨
        ∀ r' < n, (r = r' ∨ adjBits.getD (r * n + r') false = true) →
          curWin.getD (c' * n + r') false = true
      let Pmid : RAMState → Prop := fun u4 ↦
        u4.reg rFlag = (if Rrob then 1 else 0) ∧
        u4.reg rI = c' ∧ u4.reg rJ = r ∧ u4.reg rRowI = c' * n ∧ u4.reg rRowJ = r * n ∧
        u4.reg rN = n ∧ u4.reg rDistBase = n * n ∧ u4.reg rWinBase = 2 * (n * n) ∧
        u4.reg rRobBase = 3 * (n * n) ∧ u4.reg rZero = 0 ∧ u4.mem = u.mem ∧
        (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rRowJ, rTmp1, rTmp2, rTmp3, rFlag] →
          u4.reg reg = st.reg reg)
      have hmidCond : ∃ u4, ExitsWithin (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])
          u3' u4 3 ∧ Pmid { u4 with pc := 0 } := by
        refine ifRegEq_exitsWithin rfl hu3hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
        · have hdf : distTbl.getD (c' * n + r) false = false := by
            have hv : u3'.reg rTmp3 = if distTbl.getD (c' * n + r) false then 1 else 0 := by
              rw [← hdist_cr]
              simp [u3', u3, midPre, hu2Dist, hu2RowI, hu2J, Nat.add_assoc]
            have hzr : u3'.reg rZero = 0 := by
              simp [u3', u3, midPre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne, hu2Zero]
            rw [hzr] at heq0
            cases hb : distTbl.getD (c' * n + r) false with
            | false => rfl
            | true => rw [hb] at hv; simp [hv] at heq0
          have hRR : Rrob ↔ ∀ r' < n, (r = r' ∨ adjBits.getD (r * n + r') false = true) →
              curWin.getD (c' * n + r') false = true := by
            simp only [Rrob, hdf, Bool.false_eq_true, false_or]
          refine ⟨u3', exitsWithin_mono (by decide) (exitsWithin_nil u3' rfl hu3hh), ?_⟩
          dsimp only [Pmid]
          refine ⟨(by
              rw [show u3'.reg rFlag = u2.reg rFlag by simp [u3', u3, midPre], hu2Flag]
              exact if_congr hRR.symm rfl rfl),
            by simp [u3', u3, midPre, hu2I], by simp [u3', u3, midPre, hu2J],
            by simp [u3', u3, midPre, hu2RowI], by simp [u3', u3, midPre, hu2RowJ],
            by simp [u3', u3, midPre, hu2N], by simp [u3', u3, midPre, hu2Dist],
            by simp [u3', u3, midPre, hu2Win], by simp [u3', u3, midPre, hu2Rob],
            by simp [u3', u3, midPre, hu2Zero], by simp [u3', u3, midPre, hu2Mem],
            fun reg hr' ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [u3', u3, midPre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
            RAMInstr.exec_loadMem, Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hu2Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
        · have hdt : distTbl.getD (c' * n + r) false = true := by
            have hv : u3'.reg rTmp3 = if distTbl.getD (c' * n + r) false then 1 else 0 := by
              rw [← hdist_cr]
              simp [u3', u3, midPre, hu2Dist, hu2RowI, hu2J, Nat.add_assoc]
            have hzr : u3'.reg rZero = 0 := by
              simp [u3', u3, midPre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne, hu2Zero]
            rw [hzr] at hne0
            cases hb : distTbl.getD (c' * n + r) false with
            | false => rw [hb] at hv; simp [hv] at hne0
            | true => rfl
          have hRt : Rrob := Or.inl hdt
          let u4 := (RAMInstr.loadConst rFlag 1).exec u3'
          refine ⟨u4, exitsWithin_mono (by decide) (exitsWithin_instr _ u3' rfl hu3hh
            ⟨by simp [RAMInstr.exec_loadConst, u3'],
             by simp [RAMInstr.exec_loadConst, hu3hh]⟩), ?_⟩
          dsimp only [Pmid]
          refine ⟨by simp [u4, hRt],
            by simp [u4, u3', u3, midPre, hu2I], by simp [u4, u3', u3, midPre, hu2J],
            by simp [u4, u3', u3, midPre, hu2RowI], by simp [u4, u3', u3, midPre, hu2RowJ],
            by simp [u4, u3', u3, midPre, hu2N], by simp [u4, u3', u3, midPre, hu2Dist],
            by simp [u4, u3', u3, midPre, hu2Win], by simp [u4, u3', u3, midPre, hu2Rob],
            by simp [u4, u3', u3, midPre, hu2Zero], by simp [u4, u3', u3, midPre, hu2Mem],
            fun reg hr' ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [u4, u3', u3, midPre, List.foldl_cons, List.foldl_nil,
            RAMInstr.exec_loadConst, RAMInstr.exec_add, RAMInstr.exec_loadMem,
            Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
            Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hu2Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
      rcases hmidCond with ⟨u4, hu4ex, hu4Flag, hu4I, hu4J, hu4RowI, hu4RowJ, hu4N,
        hu4Dist, hu4Win, hu4Rob, hu4Zero, hu4Mem, hu4Pres⟩
      dsimp only at hu4Flag hu4I hu4J hu4RowI hu4RowJ hu4N hu4Dist hu4Win
      dsimp only at hu4Rob hu4Zero hu4Mem hu4Pres
      have hu4hh : u4.halted = false := by rcases hu4ex with ⟨_, _, _, _, _, h⟩; exact h
      let jpost : RAMProgram :=
        [.add rTmp1 rRobBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag,
          .add rRowJ rRowJ rN]
      let u5 := jpost.foldl (fun z i ↦ i.exec z) { u4 with pc := 0 }
      have hjpost : ExitsWithin jpost { u4 with pc := 0 } u5 4 :=
        exitsWithin_linear_list jpost (by decide) { u4 with pc := 0 } rfl hu4hh
      have hfull := exitsWithin_seq hjpre (exitsWithin_seq hu2ex
        (exitsWithin_seq (exitsWithin_seq hmidPre hu4ex)
          (by simpa [shiftPC_with_pc_zero] using hjpost)))
      refine ⟨_, exitsWithin_mono (by ring_nf; omega) hfull, ?_, ?_, ?_⟩
      · simp only [RAMState.shiftPC_reg]; simp [u5, jpost, hu4J]
      · simp only [RAMState.shiftPC_reg]; simp [u5, jpost, hu4N]
      · dsimp only [InvJ]
        simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
        have hu5mem :
            u5.mem = Function.update u4.mem (3 * (n * n) + (c' * n + r)) (u4.reg rFlag) := by
          simp [u5, jpost, hu4Rob, hu4RowI, hu4J, Nat.add_assoc]
        refine ⟨by simp [u5, jpost, hu4I], by simp [u5, jpost, hu4RowI],
          by simp [u5, jpost, hu4RowJ, hu4N]; ring, by simp [u5, jpost, hu4Dist],
          by simp [u5, jpost, hu4Win], by simp [u5, jpost, hu4Rob], by simp [u5, jpost, hu4Zero],
          fun u₀ hu₀ v hv ↦ ?_, fun v hv ↦ ?_, fun a ha ↦ ?_, fun reg hr' ↦ ?_⟩
        · rw [hu5mem]
          have hne : 3 * (n * n) + (c' * n + r) ≠ 3 * (n * n) + (u₀ * n + v) := by
            intro h
            have h1 : c' * n + r = u₀ * n + v := Nat.add_left_cancel h
            have hdiv := congrArg (· / n) h1
            rw [(idx_div_mod hr).1, (idx_div_mod hv).1] at hdiv
            exact Nat.ne_of_lt hu₀ hdiv.symm
          rw [Function.update_of_ne hne.symm, hu4Mem]
          exact humemI u₀ hu₀ v hv
        · rw [hu5mem]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
          · have hne : 3 * (n * n) + (c' * n + v) ≠ 3 * (n * n) + (c' * n + r) :=
              Nat.ne_of_lt (Nat.add_lt_add_left (Nat.add_lt_add_left hvlt _) _)
            rw [Function.update_of_ne hne, hu4Mem]
            exact humemJ v hvlt
          · rw [Function.update_self, hu4Flag]
            have hiff := getD_robSafeTable_iff adjBits distTbl curWin hc' hr
            by_cases hrob :
                (robSafeTable n adjBits distTbl curWin).getD (c' * n + v) false = true
            · have hRt := hiff.mp hrob
              split_ifs with hR
              · rfl
              · exact (hR hRt).elim
            · have hnRt : ¬ Rrob := by dsimp only [Rrob]; rw [← hiff]; exact hrob
              split_ifs; rfl
        · rw [hu5mem]
          have hlt_sq := idx_lt_sq hc' hr
          have hne : 3 * (n * n) + (c' * n + r) ≠ a := by
            rcases ha with h1' | h2'
            · exact Nat.ne_of_gt (lt_of_lt_of_le h1' (Nat.le_add_right _ _))
            · have hlt4 : 3 * (n * n) + (c' * n + r) < 4 * (n * n) := by
                rw [show 4 * (n * n) = 3 * (n * n) + n * n by ring]
                exact Nat.add_lt_add_left hlt_sq _
              exact Nat.ne_of_lt (lt_of_lt_of_le hlt4 h2')
          rw [Function.update_of_ne hne.symm, hu4Mem]
          exact humemOut a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [u5, jpost, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
            RAMInstr.exec_storeMem, Function.update_of_ne hr'.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hu4Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
    rcases forRange_exitsWithin (by decide : rJ ≠ rN) InvJ s1' rfl hs1hh hs1N hinvJ0 hstepJ
      (fun k u v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
        ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
         by simp [h6], by simp [h7], h8, h9, h10,
         fun reg hr' ↦ by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
           simp [Function.update_of_ne hr'.2.1, h11 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩)
      with ⟨s2, hs2ex, _, hs2N, ⟨hs2I, hs2RowI, _, hs2Dist, hs2Win, hs2Rob, hs2Zero, hs2memI,
        hs2memJ, hs2memOut, hs2pres⟩⟩
    dsimp only at hs2I hs2RowI hs2Dist hs2Win hs2Rob hs2Zero hs2memI hs2memJ hs2memOut hs2pres
    have hs2hh : s2.halted = false := by rcases hs2ex with ⟨_, _, _, _, _, h⟩; exact h
    let incRow := ([RAMInstr.add rRowI rRowI rN] : RAMProgram)
    let s3 := incRow.foldl (fun z i ↦ i.exec z) { s2 with pc := 0 }
    have hinc : ExitsWithin incRow { s2 with pc := 0 } s3 1 :=
      exitsWithin_linear_list incRow (by decide) { s2 with pc := 0 } rfl hs2hh
    have hseq := exitsWithin_seq hs1ex (exitsWithin_seq hs2ex hinc)
    refine ⟨_, exitsWithin_mono (by ring_nf; omega) hseq, ?_, ?_, ?_⟩
    · simp only [RAMState.shiftPC_reg]; simp [s3, incRow, RAMInstr.exec_add, hs2I]
    · simp only [RAMState.shiftPC_reg]; simp [s3, incRow, RAMInstr.exec_add, hs2N]
    · dsimp only [InvI]
      simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
      refine ⟨by simp [s3, incRow, hs2RowI, hs2N]; ring, by simp [s3, incRow, hs2Dist],
        by simp [s3, incRow, hs2Win], by simp [s3, incRow, hs2Rob], by simp [s3, incRow, hs2Zero],
        fun u₀ hu₀ v hv ↦ ?_,
        fun a ha ↦ by simpa [s3, incRow] using hs2memOut a ha, fun reg hr' ↦ ?_⟩
      · simp only [s3, incRow, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu₀ with hult | rfl
        · exact hs2memI u₀ hult v hv
        · exact hs2memJ v hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [s3, incRow, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
          Function.update_of_ne hr'.2.2.2.1]
        exact hs2pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
  rcases forRange_exitsWithin (by decide : rI ≠ rN) InvI st1' rfl hh1 hrN1 hinvI0 hstepI
    (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], h6, h7,
       fun reg hr' ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
         simp [Function.update_of_ne hr'.1, h8 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩) with
    ⟨st2, hex2, _, _, ⟨_, _, _, _, _, h2mem, h2memOut, h2pres⟩⟩
  dsimp only at h2mem h2memOut h2pres
  refine ⟨st2.shiftPC 1, exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq h1 hex2),
    fun idx hidx ↦ ?_, by simpa [RAMState.shiftPC_mem] using h2memOut,
    by simpa [RAMState.shiftPC_reg] using h2pres⟩
  let u := idx / n
  let v := idx % n
  have hu : u < n := Nat.div_lt_of_lt_mul hidx
  have hv : v < n := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)
  have hdiv : u * n + v = idx := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod idx n
  rw [RAMState.shiftPC_mem]
  simpa [hdiv] using h2mem u hu v hv

/-- Inner `w`-loop body of `copWinNextBlock` checking cop-win transitions via neighbor `w`. -/
def copWinWBody : RAMProgram :=
  RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp2]
    (RAMProgram.seq (ifRegEqProg rTmp3 rZero []
        (ifRegEqProg rI rW [.loadConst rFlag 1]
          (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp1]
            (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1]))))
      [.addConst rTmp1 rTmp1 1, .add rTmp2 rTmp2 rN])

/-- Inner `j`-loop body of `copWinNextBlock` updating `copWinNextTable[i, j]`. -/
def copWinJBody : RAMProgram :=
  RAMProgram.seq [.loadConst rFlag 0, .mov rTmp1 rRowI, .add rTmp2 rRobBase rJ]
    (RAMProgram.seq (forRangeProg rW rN copWinWBody)
      (RAMProgram.seq
        (RAMProgram.seq [.add rTmp1 rWinBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
          (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1]))
        [.add rTmp1 rNextBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag]))

/-- Pass 2 of retro-analysis: updates `curWin` at `rWinBase` to
`copWinNextTable n adj curWin robSafe`. -/
def copWinNextBlock : RAMProgram :=
  RAMProgram.seq
    (RAMProgram.seq [RAMInstr.loadConst rRowI 0]
      (forRangeProg rI rN
        ((forRangeProg rJ rN copWinJBody).seq [.add rRowI rRowI rN])))
    (copyMemBlock rNextBase rWinBase)

/-- Definitional equality for `copWinNextBlock`. -/
lemma copWinNextBlock_def :
    copWinNextBlock =
      RAMProgram.seq
        (RAMProgram.seq [RAMInstr.loadConst rRowI 0]
          (forRangeProg rI rN
            ((forRangeProg rJ rN copWinJBody).seq [.add rRowI rRowI rN])))
        (copyMemBlock rNextBase rWinBase) := by
  rfl

lemma copWinNextBlock_exitsWithin (n : ℕ) (adjBits curWin robSafe : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrWin : st.reg rWinBase = 2 * (n * n)) (hrRob : st.reg rRobBase = 3 * (n * n))
    (hrNext : st.reg rNextBase = 4 * (n * n)) (hrZero : st.reg rZero = 0)
    (hadj : MemTable st.mem 0 n adjBits)
    (hwin : MemTable st.mem (2 * (n * n)) n curWin)
    (hrob : MemTable st.mem (3 * (n * n)) n robSafe) :
    ∃ st', ExitsWithin copWinNextBlock st st' (14 * (n * n * n) + 24 * (n * n) + 6 * n + 5) ∧
      MemTable st'.mem (2 * (n * n)) n (copWinNextTable n adjBits curWin robSafe) ∧
      (∀ a, a < 2 * (n * n) ∨ (3 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
        st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
        st'.reg r = st.reg r) := by
  let st1 := (RAMInstr.loadConst rRowI 0).exec st
  have h1 : ExitsWithin [RAMInstr.loadConst rRowI 0] st st1 1 :=
    exitsWithin_instr (.loadConst rRowI 0) st hpc hh ⟨by simp [hpc], by simp [hh]⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, hh]
  have hrN1 : st1'.reg rN = n := by simp [st1', st1, hrN]
  let InvI : ℕ → RAMState → Prop := fun c s ↦
    s.reg rRowI = c * n ∧ s.reg rN2 = n * n ∧
    s.reg rWinBase = 2 * (n * n) ∧ s.reg rRobBase = 3 * (n * n) ∧
    s.reg rNextBase = 4 * (n * n) ∧ s.reg rZero = 0 ∧
    (∀ u < c, ∀ v < n, s.mem (4 * (n * n) + (u * n + v)) =
      if (copWinNextTable n adjBits curWin robSafe).getD (u * n + v) false then 1 else 0) ∧
    (∀ a, a < 4 * (n * n) ∨ 5 * (n * n) ≤ a → s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] → s.reg r = st.reg r)
  have hinvI0 : InvI 0 { st1' with reg := Function.update st1'.reg rI 0 } := by
    refine ⟨by simp [st1', st1], by simp [st1', st1, hrN2],
      by simp [st1', st1, hrWin], by simp [st1', st1, hrRob],
      by simp [st1', st1, hrNext], by simp [st1', st1, hrZero],
      fun u hu ↦ by simp at hu, fun _ _ ↦ by simp [st1', st1], fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [st1', st1, Function.update_of_ne hr.1, Function.update_of_ne hr.2.2.2.1]
  have hstepI : ∀ c < n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rI = c → s.reg rN = n → InvI c s →
      ∃ s', ExitsWithin ((forRangeProg rJ rN copWinJBody).seq [.add rRowI rRowI rN]) s s'
          (14 * (n * n) + 17 * n + 3) ∧
        s'.reg rI = c ∧ s'.reg rN = n ∧ InvI (c + 1) { s' with pc := 0 } := by
    intro c hc s hspc shh hsI hsN
      ⟨hsRowI, hsN2, hsWin, hsRob, hsNext, hsZero, hmemI, hmemOut, hpres⟩
    let InvJ : ℕ → RAMState → Prop := fun r u ↦
      u.reg rI = c ∧ u.reg rRowI = c * n ∧ u.reg rN2 = n * n ∧
      u.reg rWinBase = 2 * (n * n) ∧ u.reg rRobBase = 3 * (n * n) ∧
      u.reg rNextBase = 4 * (n * n) ∧ u.reg rZero = 0 ∧
      (∀ u₀ < c, ∀ v < n, u.mem (4 * (n * n) + (u₀ * n + v)) =
        if (copWinNextTable n adjBits curWin robSafe).getD (u₀ * n + v) false then 1 else 0) ∧
      (∀ v < r, u.mem (4 * (n * n) + (c * n + v)) =
        if (copWinNextTable n adjBits curWin robSafe).getD (c * n + v) false then 1 else 0) ∧
      (∀ a, a < 4 * (n * n) ∨ 5 * (n * n) ≤ a → u.mem a = st.mem a) ∧
      (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
        u.reg reg = st.reg reg)
    have hinvJ0 : InvJ 0 { s with reg := Function.update s.reg rJ 0 } := by
      refine ⟨by simp [hsI], by simp [hsRowI], by simp [hsN2], by simp [hsWin],
        by simp [hsRob], by simp [hsNext], by simp [hsZero], hmemI,
        fun _ hv ↦ by simp at hv, hmemOut, fun reg hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Function.update_of_ne hr.2.1, hpres reg (by simp [hr.1, hr.2.1, hr.2.2])]
    have hstepJ : ∀ r < n, ∀ u, u.pc = 0 → u.halted = false →
        u.reg rJ = r → u.reg rN = n → InvJ r u →
        ∃ u', ExitsWithin copWinJBody u u' (14 * n + 14) ∧
          u'.reg rJ = r ∧ u'.reg rN = n ∧ InvJ (r + 1) { u' with pc := 0 } := by
      intro r hr u hupc uhh huJ huN ⟨huI, huRowI, huN2, huWin, huRob, huNext, huZero,
        humemI, humemJ, humemOut, hupres⟩
      let jpre : RAMProgram := [.loadConst rFlag 0, .mov rTmp1 rRowI, .add rTmp2 rRobBase rJ]
      let u1 := jpre.foldl (fun z i ↦ i.exec z) u
      have hjpre : ExitsWithin jpre u u1 3 :=
        exitsWithin_linear_list jpre (by decide) u hupc uhh
      have hhu1 : u1.halted = false := by rcases hjpre with ⟨_, _, _, _, _, h⟩; exact h
      have hu1N : u1.reg rN = n := by simp [u1, jpre, Function.update_of_ne, huN]
      let InvW : ℕ → RAMState → Prop := fun w z ↦
        z.reg rI = c ∧ z.reg rJ = r ∧ z.reg rRowI = c * n ∧ z.reg rN = n ∧
        z.reg rN2 = n * n ∧ z.reg rWinBase = 2 * (n * n) ∧
        z.reg rRobBase = 3 * (n * n) ∧ z.reg rNextBase = 4 * (n * n) ∧
        z.reg rZero = 0 ∧ z.reg rTmp1 = c * n + w ∧ z.reg rTmp2 = 3 * (n * n) + (w * n + r) ∧
        z.reg rFlag = (if ∃ c' < w, (c = c' ∨ adjBits.getD (c * n + c') false = true) ∧
          robSafe.getD (c' * n + r) false = true then 1 else 0) ∧
        z.mem = u.mem ∧
        (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
          z.reg reg = st.reg reg)
      have hinvW0 : InvW 0 { { u1 with pc := 0 } with
          reg := Function.update ({ u1 with pc := 0 }).reg rW 0 } := by
        dsimp only [InvW]
        refine ⟨by simp [u1, jpre, huI], by simp [u1, jpre, huJ],
          by simp [u1, jpre, huRowI], by simp [u1, jpre, huN], by simp [u1, jpre, huN2],
          by simp [u1, jpre, huWin], by simp [u1, jpre, huRob],
          by simp [u1, jpre, huNext], by simp [u1, jpre, huZero],
          by simp [u1, jpre, huRowI], by simp [u1, jpre, huRob, huJ],
          by simp [u1, jpre], by simp [u1, jpre], fun reg hr' ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [u1, jpre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst,
          RAMInstr.exec_mov, RAMInstr.exec_add, Function.update_of_ne hr'.2.2.1,
          Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
          Function.update_of_ne hr'.2.2.2.2.2.1, Function.update_of_ne hr'.2.2.2.2.2.2.1]
        exact hupres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
      have hstepW : ∀ w < n, ∀ z, z.pc = 0 → z.halted = false →
          z.reg rW = w → z.reg rN = n → InvW w z →
          ∃ z', ExitsWithin copWinWBody z z' 11 ∧
            z'.reg rW = w ∧ z'.reg rN = n ∧ InvW (w + 1) { z' with pc := 0 } := by
        intro w hw z hzpc hzhh hzW hzN
          ⟨hzI, hzJ, hzRowI, _, hzN2, hzWin, hzRob, hzNext, hzZero, hzT1, hzT2, hzFlag,
            hzMem, hzPres⟩
        let z1 := (RAMInstr.loadMem rTmp3 rTmp2).exec z
        have hz1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp2] z z1 1 :=
          exitsWithin_instr (.loadMem rTmp3 rTmp2) z hzpc hzhh
            ⟨by simp [hzpc], by simp [hzhh]⟩
        let z1' := { z1 with pc := 0 }
        have hz1hh : z1'.halted = false := by simp [z1', z1, hzhh]
        have hrob_w : z.mem (3 * (n * n) + (w * n + r)) =
            if robSafe.getD (w * n + r) false then 1 else 0 := by
          have hlt1 : 3 * (n * n) + (w * n + r) < 4 * (n * n) := by
            calc 3 * (n * n) + (w * n + r) < 3 * (n * n) + n * n :=
                  Nat.add_lt_add_left (idx_lt_sq hw hr) _
              _ = 4 * (n * n) := by ring
          rw [hzMem, humemOut _ (Or.inl hlt1)]
          exact hrob (w * n + r) (idx_lt_sq hw hr)
        have hadj_w : z.mem (c * n + w) =
            if adjBits.getD (c * n + w) false then 1 else 0 := by
          have hlt2 : c * n + w < 4 * (n * n) := by
            calc c * n + w < n * n := idx_lt_sq hc hw
              _ = 1 * (n * n) := (one_mul _).symm
              _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by decide)
          rw [hzMem, humemOut _ (Or.inl hlt2)]
          have h0 := hadj (c * n + w) (idx_lt_sq hc hw)
          rwa [Nat.zero_add] at h0
        let Q := ∃ c' < w, (c = c' ∨ adjBits.getD (c * n + c') false = true) ∧
          robSafe.getD (c' * n + r) false = true
        let Q' := ∃ c' < w + 1, (c = c' ∨ adjBits.getD (c * n + c') false = true) ∧
          robSafe.getD (c' * n + r) false = true
        let innerCond := ifRegEqProg rTmp3 rZero []
          (ifRegEqProg rI rW [.loadConst rFlag 1]
            (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp1]
              (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])))
        let Pinner : RAMState → Prop := fun p ↦
          p.reg rI = c ∧ p.reg rJ = r ∧ p.reg rW = w ∧ p.reg rRowI = c * n ∧
          p.reg rN = n ∧ p.reg rN2 = n * n ∧ p.reg rWinBase = 2 * (n * n) ∧
          p.reg rRobBase = 3 * (n * n) ∧ p.reg rNextBase = 4 * (n * n) ∧
          p.reg rZero = 0 ∧ p.reg rTmp1 = c * n + w ∧
          p.reg rTmp2 = 3 * (n * n) + (w * n + r) ∧
          p.reg rFlag = (if Q' then 1 else 0) ∧ p.mem = u.mem ∧
          (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
            p.reg reg = st.reg reg)
        have hcond : ∃ p, ExitsWithin innerCond z1' p 8 ∧ Pinner { p with pc := 0 } := by
          refine ifRegEq_exitsWithin rfl hz1hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
          · have hrfalse : robSafe.getD (w * n + r) false = false := by
              have hv : z1'.reg rTmp3 = if robSafe.getD (w * n + r) false then 1 else 0 := by
                simp [z1', z1, hzT2, hrob_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, Function.update_of_ne, hzZero]
              rw [hzr] at heq0
              cases hb : robSafe.getD (w * n + r) false with
              | false => rfl
              | true => rw [hb] at hv; simp [hv] at heq0
            have hQQ' : Q' ↔ Q := by
              simp only [Q', Q]
              constructor
              · rintro ⟨c', hc', hst', hrt⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
                · exact ⟨c', hlt, hst', hrt⟩
                · rw [List.getD_eq_getElem?_getD] at hrfalse
                  simp [hrfalse] at hrt
              · rintro ⟨c', hc', hst', hrt⟩
                exact ⟨c', Nat.lt_succ_of_lt hc', hst', hrt⟩
            have hfl : z1'.reg rFlag = if Q' then 1 else 0 := by
              rw [show z1'.reg rFlag = z.reg rFlag by simp [z1', z1], hzFlag]
              exact if_congr hQQ'.symm rfl rfl
            have hpr : ∀ reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                z1'.reg reg = st.reg reg := fun reg hr' ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
              simp [z1', z1, Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
                hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
            refine ⟨z1', exitsWithin_mono (by decide) (exitsWithin_nil z1' rfl hz1hh), ?_⟩
            dsimp only [Pinner]
            refine ⟨by simp [z1', z1, hzI], by simp [z1', z1, hzJ], by simp [z1', z1, hzW],
              by simp [z1', z1, hzRowI], by simp [z1', z1, hzN], by simp [z1', z1, hzN2],
              by simp [z1', z1, hzWin], by simp [z1', z1, hzRob], by simp [z1', z1, hzNext],
              by simp [z1', z1, hzZero], by simp [z1', z1, hzT1], by simp [z1', z1, hzT2],
              hfl, by simp [z1', z1, hzMem], hpr⟩
          · have hrtrue : robSafe.getD (w * n + r) false = true := by
              have hv : z1'.reg rTmp3 = if robSafe.getD (w * n + r) false then 1 else 0 := by
                simp [z1', z1, hzT2, hrob_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, Function.update_of_ne, hzZero]
              rw [hzr] at hne0
              cases hb : robSafe.getD (w * n + r) false with
              | false => rw [hb] at hv; simp [hv] at hne0
              | true => rfl
            refine ifRegEq_exitsWithin rfl hz1hh (fun heqcw ↦ ?_) (fun hnecw ↦ ?_)
            · have hcw : c = w := by simpa [z1', z1, Function.update_of_ne, hzI, hzW] using heqcw
              have hQt : Q' := ⟨w, Nat.lt_succ_self w, Or.inl hcw, hrtrue⟩
              let p := (RAMInstr.loadConst rFlag 1).exec z1'
              have hpr : ∀ reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                  p.reg reg = st.reg reg := fun reg hr' ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
                simp [p, z1', z1, Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
                  Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
                  hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
              refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ z1' rfl hz1hh
                ⟨by simp [z1'], by simp [hz1hh]⟩), ?_⟩
              dsimp only [Pinner]
              refine ⟨by simp [p, z1', z1, hzI], by simp [p, z1', z1, hzJ],
                by simp [p, z1', z1, hzW], by simp [p, z1', z1, hzRowI],
                by simp [p, z1', z1, hzN], by simp [p, z1', z1, hzN2],
                by simp [p, z1', z1, hzWin], by simp [p, z1', z1, hzRob],
                by simp [p, z1', z1, hzNext], by simp [p, z1', z1, hzZero],
                by simp [p, z1', z1, hzT1], by simp [p, z1', z1, hzT2],
                by simp [p, hQt], by simp [p, z1', z1, hzMem], hpr⟩
            · have hcw : c ≠ w := by simpa [z1', z1, Function.update_of_ne, hzI, hzW] using hnecw
              let q1 := (RAMInstr.loadMem rTmp3 rTmp1).exec z1'
              have hq1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp1] z1' q1 1 :=
                exitsWithin_instr (.loadMem rTmp3 rTmp1) z1' rfl hz1hh
                  ⟨by simp [z1'], by simp [hz1hh]⟩
              let q1' := { q1 with pc := 0 }
              have hq1hh : q1'.halted = false := by simp [q1', q1, hz1hh]
              have hq1cond : ∃ p, ExitsWithin (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])
                  q1' p 3 ∧ Pinner { p with pc := 0 } := by
                refine ifRegEq_exitsWithin rfl hq1hh (fun heqadj0 ↦ ?_) (fun hneadj0 ↦ ?_)
                · have hadjf : adjBits.getD (c * n + w) false = false := by
                    have hv : q1'.reg rTmp3 = if adjBits.getD (c * n + w) false then 1 else 0 := by
                      rw [← hadj_w]
                      simp [q1', q1, z1', z1, Function.update_of_ne, hzT1]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, Function.update_of_ne, hzZero]
                    rw [hzr] at heqadj0
                    cases hb : adjBits.getD (c * n + w) false with
                    | false => rfl
                    | true => rw [hb] at hv; simp [hv] at heqadj0
                  have hQQ' : Q' ↔ Q := by
                    simp only [Q', Q]
                    constructor
                    · rintro ⟨c', hc', hst', hrt⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
                      · exact ⟨c', hlt, hst', hrt⟩
                      · rcases hst' with rfl | hadjt
                        · exact (hcw rfl).elim
                        · rw [List.getD_eq_getElem?_getD] at hadjf
                          simp [hadjf] at hadjt
                    · rintro ⟨c', hc', hst', hrt⟩
                      exact ⟨c', Nat.lt_succ_of_lt hc', hst', hrt⟩
                  have hfl : q1'.reg rFlag = if Q' then 1 else 0 := by
                    rw [show q1'.reg rFlag = z.reg rFlag by simp [q1', q1, z1', z1], hzFlag]
                    exact if_congr hQQ'.symm rfl rfl
                  have hpr : ∀ reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                      q1'.reg reg = st.reg reg := fun reg hr' ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
                    simp [q1', q1, z1', z1, Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
                      hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
                  refine ⟨q1', exitsWithin_mono (by decide) (exitsWithin_nil q1' rfl hq1hh), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [q1', q1, z1', z1, hzI], by simp [q1', q1, z1', z1, hzJ],
                    by simp [q1', q1, z1', z1, hzW], by simp [q1', q1, z1', z1, hzRowI],
                    by simp [q1', q1, z1', z1, hzN], by simp [q1', q1, z1', z1, hzN2],
                    by simp [q1', q1, z1', z1, hzWin], by simp [q1', q1, z1', z1, hzRob],
                    by simp [q1', q1, z1', z1, hzNext], by simp [q1', q1, z1', z1, hzZero],
                    by simp [q1', q1, z1', z1, hzT1], by simp [q1', q1, z1', z1, hzT2],
                    hfl, by simp [q1', q1, z1', z1, hzMem], hpr⟩
                · have hadjt : adjBits.getD (c * n + w) false = true := by
                    have hv : q1'.reg rTmp3 = if adjBits.getD (c * n + w) false then 1 else 0 := by
                      rw [← hadj_w]
                      simp [q1', q1, z1', z1, Function.update_of_ne, hzT1]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, Function.update_of_ne, hzZero]
                    rw [hzr] at hneadj0
                    cases hb : adjBits.getD (c * n + w) false with
                    | false => rw [hb] at hv; simp [hv] at hneadj0
                    | true => rfl
                  have hQt : Q' := ⟨w, Nat.lt_succ_self w, Or.inr hadjt, hrtrue⟩
                  let p := (RAMInstr.loadConst rFlag 1).exec q1'
                  have hpr : ∀ reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                      p.reg reg = st.reg reg := fun reg hr' ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
                    simp [p, q1', q1, z1', z1, Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
                      Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
                      hzPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
                  refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ q1' rfl hq1hh
                    ⟨by simp [q1'], by simp [hq1hh]⟩), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [p, q1', q1, z1', z1, hzI], by simp [p, q1', q1, z1', z1, hzJ],
                    by simp [p, q1', q1, z1', z1, hzW], by simp [p, q1', q1, z1', z1, hzRowI],
                    by simp [p, q1', q1, z1', z1, hzN], by simp [p, q1', q1, z1', z1, hzN2],
                    by simp [p, q1', q1, z1', z1, hzWin], by simp [p, q1', q1, z1', z1, hzRob],
                    by simp [p, q1', q1, z1', z1, hzNext], by simp [p, q1', q1, z1', z1, hzZero],
                    by simp [p, q1', q1, z1', z1, hzT1], by simp [p, q1', q1, z1', z1, hzT2],
                    by simp [p, hQt], by simp [p, q1', q1, z1', z1, hzMem], hpr⟩
              rcases hq1cond with ⟨p, hpex, hpin⟩
              exact ⟨p.shiftPC 1, exitsWithin_mono (by decide) (exitsWithin_seq hq1 hpex),
                by simpa [shiftPC_with_pc_zero] using hpin⟩
        rcases hcond with ⟨p, hpex, hpI, hpJ, hpW, hpRowI, hpN, hpN2, hpWin, hpRob, hpNext,
          hpZero, hpT1, hpT2, hpFlag, hpMem, hpPres⟩
        dsimp only at hpI hpJ hpW hpRowI hpN hpN2 hpWin hpRob
        dsimp only at hpNext hpZero hpT1 hpT2 hpFlag hpMem hpPres
        have hphh : p.halted = false := by rcases hpex with ⟨_, _, _, _, _, h⟩; exact h
        let tail : RAMProgram := [.addConst rTmp1 rTmp1 1, .add rTmp2 rTmp2 rN]
        let p' := tail.foldl (fun a instr ↦ instr.exec a) { p with pc := 0 }
        have htail : ExitsWithin tail { p with pc := 0 } p' 2 :=
          exitsWithin_linear_list tail (by decide) { p with pc := 0 } rfl hphh
        have h12 := exitsWithin_seq hz1 (exitsWithin_seq hpex htail)
        have hp'pres : ∀ reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
            p'.reg reg = st.reg reg := fun reg hr' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp [p', tail, Function.update_of_ne hr'.2.2.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1, hpPres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
        refine ⟨_, exitsWithin_mono (by decide) h12, ?_, ?_, ?_⟩
        · simp only [RAMState.shiftPC_reg]; simp [p', tail, hpW]
        · simp only [RAMState.shiftPC_reg]; simp [p', tail, hpN]
        · dsimp only [InvW]
          simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
          refine ⟨by simp [p', tail, hpI], by simp [p', tail, hpJ], by simp [p', tail, hpRowI],
            by simp [p', tail, hpN], by simp [p', tail, hpN2], by simp [p', tail, hpWin],
            by simp [p', tail, hpRob], by simp [p', tail, hpNext], by simp [p', tail, hpZero],
            by simp [p', tail, hpT1]; omega, by simp [p', tail, hpT2, hpN]; ring,
            by rw [show p'.reg rFlag = p.reg rFlag by simp [p', tail], hpFlag],
            by simp [p', tail, hpMem], hp'pres⟩
      rcases forRange_exitsWithin (by decide : rW ≠ rN) InvW { u1 with pc := 0 } rfl hhu1 hu1N
        hinvW0 hstepW
        (fun k z v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ ↦
          ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
           by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h10],
           by simp [h11], h12, h13,
           fun reg hr' ↦ by
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
             simp [Function.update_of_ne hr'.2.2.1,
               h14 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩)
        with ⟨u2, hu2ex, _, _, ⟨hu2I, hu2J, hu2RowI, hu2N, hu2N2, hu2Win,
          hu2Rob, hu2Next, hu2Zero, _, _, hu2Flag, hu2Mem, hu2Pres⟩⟩
      dsimp only at hu2I hu2J hu2RowI hu2N hu2N2 hu2Win
      dsimp only at hu2Rob hu2Next hu2Zero hu2Flag hu2Mem hu2Pres
      have hu2hh : u2.halted = false := by rcases hu2ex with ⟨_, _, _, _, _, h⟩; exact h
      let midPre : RAMProgram :=
        [.add rTmp1 rWinBase rRowI, .add rTmp1 rTmp1 rJ, .loadMem rTmp3 rTmp1]
      let u3 := midPre.foldl (fun z i ↦ i.exec z) { u2 with pc := 0 }
      have hmidPre : ExitsWithin midPre { u2 with pc := 0 } u3 3 :=
        exitsWithin_linear_list midPre (by decide) { u2 with pc := 0 } rfl hu2hh
      let u3' := { u3 with pc := 0 }
      have hu3hh : u3'.halted = false := by simp [u3', u3, midPre, hu2hh]
      have hwin_cr : u3'.mem (2 * (n * n) + (c * n + r)) =
          if curWin.getD (c * n + r) false then 1 else 0 := by
        have hlt_sq := idx_lt_sq hc hr
        have hlt3 : 2 * (n * n) + (c * n + r) < 4 * (n * n) := by
          calc 2 * (n * n) + (c * n + r) < 2 * (n * n) + n * n := Nat.add_lt_add_left hlt_sq _
            _ = 3 * (n * n) := by ring
            _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by decide)
        simp only [u3', u3, midPre, List.foldl_cons, List.foldl_nil,
          RAMInstr.exec_add, RAMInstr.exec_loadMem, hu2Mem]
        rw [humemOut _ (Or.inl hlt3)]
        exact hwin (c * n + r) hlt_sq
      let Rcop := curWin.getD (c * n + r) false = true ∨
        ∃ c' < n, (c = c' ∨ adjBits.getD (c * n + c') false = true) ∧
          robSafe.getD (c' * n + r) false = true
      let Pmid : RAMState → Prop := fun u4 ↦
        u4.reg rFlag = (if Rcop then 1 else 0) ∧
        u4.reg rI = c ∧ u4.reg rJ = r ∧ u4.reg rRowI = c * n ∧ u4.reg rN = n ∧
        u4.reg rN2 = n * n ∧ u4.reg rWinBase = 2 * (n * n) ∧ u4.reg rRobBase = 3 * (n * n) ∧
        u4.reg rNextBase = 4 * (n * n) ∧ u4.reg rZero = 0 ∧ u4.mem = u.mem ∧
        (∀ reg, reg ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
          u4.reg reg = st.reg reg)
      have hmidCond : ∃ u4, ExitsWithin (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])
          u3' u4 3 ∧ Pmid { u4 with pc := 0 } := by
        refine ifRegEq_exitsWithin rfl hu3hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
        · have hwf : curWin.getD (c * n + r) false = false := by
            have hv : u3'.reg rTmp3 = if curWin.getD (c * n + r) false then 1 else 0 := by
              rw [← hwin_cr]
              simp [u3', u3, midPre, hu2Win, hu2RowI, hu2J, Nat.add_assoc]
            have hzr : u3'.reg rZero = 0 := by
              simp [u3', u3, midPre, Function.update_of_ne, hu2Zero]
            rw [hzr] at heq0
            cases hb : curWin.getD (c * n + r) false with
            | false => rfl
            | true => rw [hb] at hv; simp [hv] at heq0
          have hRR : Rcop ↔ ∃ c' < n, (c = c' ∨ adjBits.getD (c * n + c') false = true) ∧
              robSafe.getD (c' * n + r) false = true := by
            simp only [Rcop, hwf, Bool.false_eq_true, false_or]
          refine ⟨u3', exitsWithin_mono (by decide) (exitsWithin_nil u3' rfl hu3hh), ?_⟩
          dsimp only [Pmid]
          refine ⟨(by
              rw [show u3'.reg rFlag = u2.reg rFlag by simp [u3', u3, midPre], hu2Flag]
              exact if_congr hRR.symm rfl rfl),
            by simp [u3', u3, midPre, hu2I], by simp [u3', u3, midPre, hu2J],
            by simp [u3', u3, midPre, hu2RowI], by simp [u3', u3, midPre, hu2N],
            by simp [u3', u3, midPre, hu2N2], by simp [u3', u3, midPre, hu2Win],
            by simp [u3', u3, midPre, hu2Rob], by simp [u3', u3, midPre, hu2Next],
            by simp [u3', u3, midPre, hu2Zero], by simp [u3', u3, midPre, hu2Mem],
            fun reg hr' ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [u3', u3, midPre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
            RAMInstr.exec_loadMem, Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hu2Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
        · have hwt : curWin.getD (c * n + r) false = true := by
            have hv : u3'.reg rTmp3 = if curWin.getD (c * n + r) false then 1 else 0 := by
              rw [← hwin_cr]
              simp [u3', u3, midPre, hu2Win, hu2RowI, hu2J, Nat.add_assoc]
            have hzr : u3'.reg rZero = 0 := by
              simp [u3', u3, midPre, Function.update_of_ne, hu2Zero]
            rw [hzr] at hne0
            cases hb : curWin.getD (c * n + r) false with
            | false => rw [hb] at hv; simp [hv] at hne0
            | true => rfl
          have hRt : Rcop := Or.inl hwt
          let u4 := (RAMInstr.loadConst rFlag 1).exec u3'
          refine ⟨u4, exitsWithin_mono (by decide) (exitsWithin_instr _ u3' rfl hu3hh
            ⟨by simp [u3'], by simp [hu3hh]⟩), ?_⟩
          dsimp only [Pmid]
          refine ⟨by simp [u4, hRt],
            by simp [u4, u3', u3, midPre, hu2I], by simp [u4, u3', u3, midPre, hu2J],
            by simp [u4, u3', u3, midPre, hu2RowI], by simp [u4, u3', u3, midPre, hu2N],
            by simp [u4, u3', u3, midPre, hu2N2], by simp [u4, u3', u3, midPre, hu2Win],
            by simp [u4, u3', u3, midPre, hu2Rob], by simp [u4, u3', u3, midPre, hu2Next],
            by simp [u4, u3', u3, midPre, hu2Zero], by simp [u4, u3', u3, midPre, hu2Mem],
            fun reg hr' ↦ ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp only [u4, u3', u3, midPre, List.foldl_cons, List.foldl_nil,
            RAMInstr.exec_loadConst, RAMInstr.exec_add, RAMInstr.exec_loadMem,
            Function.update_of_ne hr'.2.2.2.2.2.2.2.2,
            Function.update_of_ne hr'.2.2.2.2.2.2.2.1,
            Function.update_of_ne hr'.2.2.2.2.2.1]
          exact hu2Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])
      rcases hmidCond with ⟨u4, hu4ex, hu4Flag, hu4I, hu4J, hu4RowI, hu4N, hu4N2,
        hu4Win, hu4Rob, hu4Next, hu4Zero, hu4Mem, hu4Pres⟩
      dsimp only at hu4Flag hu4I hu4J hu4RowI hu4N hu4N2
      dsimp only at hu4Win hu4Rob hu4Next hu4Zero hu4Mem hu4Pres
      have hu4hh : u4.halted = false := by rcases hu4ex with ⟨_, _, _, _, _, h⟩; exact h
      let jpost : RAMProgram :=
        [.add rTmp1 rNextBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag]
      let u5 := jpost.foldl (fun z i ↦ i.exec z) { u4 with pc := 0 }
      have hjpost : ExitsWithin jpost { u4 with pc := 0 } u5 3 :=
        exitsWithin_linear_list jpost (by decide) { u4 with pc := 0 } rfl hu4hh
      have hfull := exitsWithin_seq hjpre (exitsWithin_seq hu2ex
        (exitsWithin_seq (exitsWithin_seq hmidPre hu4ex)
          (by simpa [shiftPC_with_pc_zero] using hjpost)))
      refine ⟨_, exitsWithin_mono (by ring_nf; omega) hfull, ?_, ?_, ?_⟩
      · simp only [RAMState.shiftPC_reg]; simp [u5, jpost, hu4J]
      · simp only [RAMState.shiftPC_reg]; simp [u5, jpost, hu4N]
      · dsimp only [InvJ]
        simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
        have hu5mem :
            u5.mem = Function.update u4.mem (4 * (n * n) + (c * n + r)) (u4.reg rFlag) := by
          simp [u5, jpost, hu4Next, hu4RowI, hu4J, Nat.add_assoc]
        refine ⟨by simp [u5, jpost, hu4I], by simp [u5, jpost, hu4RowI],
          by simp [u5, jpost, hu4N2], by simp [u5, jpost, hu4Win],
          by simp [u5, jpost, hu4Rob], by simp [u5, jpost, hu4Next],
          by simp [u5, jpost, hu4Zero],
          fun u₀ hu₀ v hv ↦ ?_, fun v hv ↦ ?_, fun a ha ↦ ?_, fun reg hr' ↦ ?_⟩
        · rw [hu5mem]
          have hne : 4 * (n * n) + (c * n + r) ≠ 4 * (n * n) + (u₀ * n + v) := by
            intro h
            have h1 : c * n + r = u₀ * n + v := Nat.add_left_cancel h
            have hdiv := congrArg (· / n) h1
            rw [(idx_div_mod hr).1, (idx_div_mod hv).1] at hdiv
            exact Nat.ne_of_lt hu₀ hdiv.symm
          rw [Function.update_of_ne hne.symm, hu4Mem]
          exact humemI u₀ hu₀ v hv
        · rw [hu5mem]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
          · have hne : 4 * (n * n) + (c * n + v) ≠ 4 * (n * n) + (c * n + r) :=
              Nat.ne_of_lt (Nat.add_lt_add_left (Nat.add_lt_add_left hvlt _) _)
            rw [Function.update_of_ne hne, hu4Mem]
            exact humemJ v hvlt
          · rw [Function.update_self, hu4Flag]
            have hiff := getD_copWinNextTable_iff adjBits curWin robSafe hc hr
            by_cases hcop :
                (copWinNextTable n adjBits curWin robSafe).getD (c * n + v) false = true
            · have hRt := hiff.mp hcop
              split_ifs with hR
              · rfl
              · exact (hR hRt).elim
            · have hnRt : ¬ Rcop := by dsimp only [Rcop]; rw [← hiff]; exact hcop
              split_ifs; rfl
        · rw [hu5mem]
          have hlt_sq := idx_lt_sq hc hr
          have hne : 4 * (n * n) + (c * n + r) ≠ a := by
            rcases ha with h1' | h2'
            · exact Nat.ne_of_gt (lt_of_lt_of_le h1' (Nat.le_add_right _ _))
            · have hlt5 : 4 * (n * n) + (c * n + r) < 5 * (n * n) := by
                rw [show 5 * (n * n) = 4 * (n * n) + n * n by ring]
                exact Nat.add_lt_add_left hlt_sq _
              exact Nat.ne_of_lt (lt_of_lt_of_le hlt5 h2')
          rw [Function.update_of_ne hne.symm, hu4Mem]
          exact humemOut a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
          simp [u5, jpost, Function.update_of_ne hr'.2.2.2.2.2.1,
            hu4Pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
    rcases forRange_exitsWithin (by decide : rJ ≠ rN) InvJ s hspc shh hsN hinvJ0 hstepJ
      (fun k u v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
        ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
         by simp [h6], by simp [h7], h8, h9, h10,
         fun reg hr' ↦ by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
           simp [Function.update_of_ne hr'.2.1, h11 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩) with
      ⟨s', hex', _, hs'N, ⟨hs'I, hs'RowI, hs'N2, hs'Win, hs'Rob, hs'Next, hs'Zero, hs'memI,
        hs'memJ, hs'memOut, hs'pres⟩⟩
    dsimp only at hs'I hs'RowI hs'N2 hs'Win hs'Rob
    dsimp only at hs'Next hs'Zero hs'memI hs'memJ hs'memOut hs'pres
    have hs'hh : s'.halted = false := by rcases hex' with ⟨_, _, _, _, _, h⟩; exact h
    let incRow := ([RAMInstr.add rRowI rRowI rN] : RAMProgram)
    let s'' := incRow.foldl (fun z i ↦ i.exec z) { s' with pc := 0 }
    have hinc : ExitsWithin incRow { s' with pc := 0 } s'' 1 :=
      exitsWithin_linear_list incRow (by decide) { s' with pc := 0 } rfl hs'hh
    refine ⟨s''.shiftPC (forRangeProg rJ rN copWinJBody).length,
      exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq hex' hinc), ?_, ?_, ?_⟩
    · simp [s'', incRow, hs'I]
    · simp [s'', incRow, hs'N]
    · dsimp only [InvI]
      have hs''mem : s''.mem = s'.mem := by simp [s'', incRow]
      refine ⟨by simp [s'', incRow, hs'RowI, hs'N]; ring,
        by simp [s'', incRow, hs'N2], by simp [s'', incRow, hs'Win],
        by simp [s'', incRow, hs'Rob], by simp [s'', incRow, hs'Next],
        by simp [s'', incRow, hs'Zero],
        fun u₀ hu₀ v hv ↦ ?_, fun a ha ↦ ?_, fun reg hr' ↦ ?_⟩
      · rw [RAMState.shiftPC_mem, hs''mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu₀ with hult | rfl
        · exact hs'memI u₀ hult v hv
        · exact hs'memJ v hv
      · rw [RAMState.shiftPC_mem, hs''mem]
        exact hs'memOut a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp [s'', incRow, Function.update_of_ne hr'.2.2.2.1,
          hs'pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]
  rcases forRange_exitsWithin (by decide : rI ≠ rN) InvI st1' rfl hh1 hrN1 hinvI0 hstepI
    (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
       by simp [h6], h7, h8,
       fun reg hr' ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
         simp [Function.update_of_ne hr'.1, h9 reg (by simp [hr'.1, hr'.2.1, hr'.2.2])]⟩) with
    ⟨st2, hex2, _, _, ⟨_, h2N2, h2Win, _, h2Next, _, h2mem, h2memOut, h2pres⟩⟩
  dsimp only at h2N2 h2Win h2Next h2mem h2memOut h2pres
  have h12 := exitsWithin_seq h1 hex2
  let st2' := { st2.shiftPC 1 with pc := 0 }
  have hh2 : st2'.halted = false := by rcases h12 with ⟨_, _, _, _, _, h⟩; exact h
  rcases copyMemBlock_exitsWithin rNextBase rWinBase (by decide) (by decide) n st2' rfl hh2
    (by simpa [st2'] using h2N2) (4 * (n * n)) (2 * (n * n))
    (by simpa [st2'] using h2Next) (by simpa [st2'] using h2Win) (Or.inr (by omega)) with
    ⟨st3, hex3, h3mem, h3memOut, h3pres⟩
  refine ⟨st3.shiftPC _, exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq h12 hex3),
    fun idx hidx ↦ ?_, fun a ha ↦ ?_, fun reg hr' ↦ ?_⟩
  · let u := idx / n
    let v := idx % n
    have hu : u < n := Nat.div_lt_of_lt_mul hidx
    have hv : v < n := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)
    have hdiv : u * n + v = idx := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod idx n
    simp only [RAMState.shiftPC_mem]
    rw [h3mem idx hidx]
    simpa [st2', hdiv] using h2mem u hu v hv
  · simp only [RAMState.shiftPC_mem]
    rw [h3memOut a (by
      rcases ha with h1' | ⟨h2', _⟩ | h3'
      · exact Or.inl h1'
      · exact Or.inr (by rw [show 2 * (n * n) + n * n = 3 * (n * n) by ring]; exact h2')
      · exact Or.inr (by
          rw [show 2 * (n * n) + n * n = 3 * (n * n) by ring]
          exact le_trans (Nat.mul_le_mul_right (n * n) (show 3 ≤ 5 by decide)) h3'))]
    simp only [st2', RAMState.shiftPC_mem]
    exact h2memOut a (by
      rcases ha with h1' | ⟨_, h2'⟩ | h3'
      · exact Or.inl (lt_of_lt_of_le h1' (Nat.mul_le_mul_right (n * n) (show 2 ≤ 4 by decide)))
      · exact Or.inl h2'
      · exact Or.inr h3')
  · simp only [RAMState.shiftPC_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [h3pres reg (by simp [hr'.2.2.2.2.1, hr'.2.2.2.2.2.1, hr'.2.2.2.2.2.2.1,
      hr'.2.2.2.2.2.2.2.1])]
    simp only [st2', RAMState.shiftPC_reg]
    exact h2pres reg (by simp [hr'.1, hr'.2.1, hr'.2.2])

/-- Combined 2-pass retro-analysis round (`winStepTable`). -/
def winStepBlock : RAMProgram :=
  robSafeBlock.seq copWinNextBlock

/-- Definitional equality for `winStepBlock`. -/
lemma winStepBlock_def : winStepBlock = robSafeBlock.seq copWinNextBlock := by rfl

lemma winStepBlock_exitsWithin (n : ℕ) (adjBits distTbl curWin : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrDist : st.reg rDistBase = n * n) (hrWin : st.reg rWinBase = 2 * (n * n))
    (hrRob : st.reg rRobBase = 3 * (n * n)) (hrNext : st.reg rNextBase = 4 * (n * n))
    (hrZero : st.reg rZero = 0)
    (hadj : MemTable st.mem 0 n adjBits)
    (hdist : MemTable st.mem (n * n) n distTbl)
    (hwin : MemTable st.mem (2 * (n * n)) n curWin) :
    ∃ st', ExitsWithin winStepBlock st st' (28 * (n * n * n) + 42 * (n * n) + 13 * n + 8) ∧
      MemTable st'.mem (2 * (n * n)) n (winStepTable n adjBits distTbl curWin) ∧
      (∀ a, a < 2 * (n * n) ∨ 5 * (n * n) ≤ a → st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rRowJ, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
        st'.reg r = st.reg r) := by
  rcases robSafeBlock_exitsWithin n adjBits distTbl curWin st hpc hh hrN hrDist hrWin hrRob
    hrZero hadj hdist hwin with ⟨st1, hex1, h1rob, h1out, h1pres⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by rcases hex1 with ⟨_, _, _, _, _, h⟩; exact h
  have h1adj : MemTable st1'.mem 0 n adjBits :=
    memTable_congr hadj fun idx hidx ↦ by
      rw [Nat.zero_add]
      exact h1out idx (Or.inl (lt_of_lt_of_le hidx (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))))
  have h1win : MemTable st1'.mem (2 * (n * n)) n curWin :=
    memTable_congr hwin fun idx hidx ↦ h1out _ (Or.inl (by
      calc 2 * (n * n) + idx < 2 * (n * n) + n * n := Nat.add_lt_add_left hidx _
        _ = 3 * (n * n) := by ring))
  rcases copWinNextBlock_exitsWithin n adjBits curWin (robSafeTable n adjBits distTbl curWin)
    st1' rfl hh1 (by simpa [st1'] using (h1pres rN (by decide)).trans hrN)
    (by simpa [st1'] using (h1pres rN2 (by decide)).trans hrN2)
    (by simpa [st1'] using (h1pres rWinBase (by decide)).trans hrWin)
    (by simpa [st1'] using (h1pres rRobBase (by decide)).trans hrRob)
    (by simpa [st1'] using (h1pres rNextBase (by decide)).trans hrNext)
    (by simpa [st1'] using (h1pres rZero (by decide)).trans hrZero)
    h1adj h1win h1rob with ⟨st2, hex2, h2win, h2out, h2pres⟩
  refine ⟨st2.shiftPC _, exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq hex1 hex2),
    by simpa [RAMState.shiftPC_mem, winStepTable_def] using h2win,
    fun a ha ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [RAMState.shiftPC_mem]
    rw [h2out a (by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))]
    exact h1out a (by
      rcases ha with h | h
      · exact Or.inl (lt_of_lt_of_le h (Nat.mul_le_mul_right (n * n) (show 2 ≤ 3 by decide)))
      · exact Or.inr (le_trans (Nat.mul_le_mul_right (n * n) (show 4 ≤ 5 by decide)) h))
  · simp only [RAMState.shiftPC_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h2pres r (by simp [hr.1, hr.2.1, hr.2.2])]
    exact h1pres r (by simp [hr.1, hr.2.1, hr.2.2])

end RetroAnalysisBlocks

end Papers.arxiv_2502_10136
