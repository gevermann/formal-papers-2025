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

import Mathlib.Tactic.Ring

/-!
# Unit-Cost RAM Blocks for Setup, All-Pairs BFS, and Connectivity

Constructs and verifies the unit-cost `RAMProgram` blocks for:
* `Papers.arxiv_2502_10136.initSetupBlock`: computing vertex count `n` from `n * n` and setting
  table base offsets in $O(n)$ steps.
* `Papers.arxiv_2502_10136.copyMemBlock`: copying an $n \times n$ table in $O(n^2)$ steps.
* `Papers.arxiv_2502_10136.initDistZeroBlock`: initializing `distZeroTable n` in $O(n^2)$ steps.
* `Papers.arxiv_2502_10136.bfsStepBlock`: one `bfsStepTable` round in $O(n^3)$ steps.
* `Papers.arxiv_2502_10136.reachTableBlock`: `reachTable n adj m` (`m ≤ n`) in $O(n^4)$ steps.
* `Papers.arxiv_2502_10136.isConnectedBlock`: `isConnectedAdj n adj` in $O(n^4)$ steps.

## Main declarations

* `Papers.arxiv_2502_10136.initSetupBlock`, `initSetupBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.copyMemBlock`, `copyMemBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.initDistZeroBlock`, `initDistZeroBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.bfsStepBlock`, `bfsStepBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.reachTableBlock`, `reachTableBlock_exitsWithin`.
* `Papers.arxiv_2502_10136.isConnectedBlock`, `isConnectedBlock_exitsWithin`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.Computability

namespace Papers.arxiv_2502_10136

/-! ### 1. Setup, Memory Copy, and `distZeroTable` -/

section SetupAndCopy

/-- Setup block: assuming `reg rN2 = n * n`, computes `n` into `rN` and sets `rDistBase = n^2`,
`rWinBase = 2*n^2`, `rRobBase = 3*n^2`, `rNextBase = 4*n^2`. -/
def initSetupBlock : RAMProgram :=
  RAMProgram.seq [.loadConst rN 0, .loadConst rSq 0, .loadConst rStep 1]
    (RAMProgram.seq (whileLtProg rSq rN2
      [.add rSq rSq rStep, .addConst rStep rStep 2, .addConst rN rN 1])
      [.mov rDistBase rN2, .add rWinBase rN2 rN2, .add rRobBase rWinBase rN2,
        .add rNextBase rRobBase rN2])

lemma initSetupBlock_def :
    initSetupBlock =
      RAMProgram.seq [.loadConst rN 0, .loadConst rSq 0, .loadConst rStep 1]
        (RAMProgram.seq (whileLtProg rSq rN2
          [.add rSq rSq rStep, .addConst rStep rStep 2, .addConst rN rN 1])
          [.mov rDistBase rN2, .add rWinBase rN2 rN2, .add rRobBase rWinBase rN2,
            .add rNextBase rRobBase rN2]) := by
  rfl

lemma initSetupBlock_exitsWithin (n : ℕ) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false) (hrN2 : st.reg rN2 = n * n) :
    ∃ st', ExitsWithin initSetupBlock st st' (6 * n + 10) ∧
      st'.reg rN = n ∧ st'.reg rN2 = n * n ∧
      st'.reg rDistBase = n * n ∧ st'.reg rWinBase = 2 * (n * n) ∧
      st'.reg rRobBase = 3 * (n * n) ∧ st'.reg rNextBase = 4 * (n * n) ∧
      (∀ r, r ∉ [rN, rSq, rStep, rDistBase, rWinBase, rRobBase, rNextBase] →
        st'.reg r = st.reg r) ∧
      st'.mem = st.mem := by
  let b1 : RAMProgram := [.loadConst rN 0, .loadConst rSq 0, .loadConst rStep 1]
  let body := ([.add rSq rSq rStep, .addConst rStep rStep 2, .addConst rN rN 1] : RAMProgram)
  let b3 : RAMProgram := [.mov rDistBase rN2, .add rWinBase rN2 rN2,
    .add rRobBase rWinBase rN2, .add rNextBase rRobBase rN2]
  have hb1 : ExitsWithin b1 st (b1.foldl (fun s i ↦ i.exec s) st) 3 :=
    exitsWithin_linear_list b1 (by decide) st hpc hh
  let st1 := { b1.foldl (fun s i ↦ i.exec s) st with pc := 0 }
  let Inv : ℕ → RAMState → Prop := fun m s ↦
    s.reg rN + m = n ∧ s.reg rSq = s.reg rN * s.reg rN ∧ s.reg rStep = 2 * s.reg rN + 1 ∧
      s.reg rN2 = n * n ∧
      (∀ r, r ∉ [rN, rSq, rStep] → s.reg r = st.reg r) ∧ s.mem = st.mem
  have hinv0 : Inv n st1 := by
    simp only [Inv, st1, b1, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst]
    refine ⟨by simp, by simp, by simp, ?_, fun r hr ↦ ?_, trivial⟩
    · simpa [Function.update_of_ne] using hrN2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2]
  have hstep : ∀ m s, s.pc = 0 → s.halted = false → s.reg rSq < s.reg rN2 → Inv (m + 1) s →
      ∃ s', ExitsWithin body s s' 3 ∧ Inv m { s' with pc := 0 } := by
    intro m s hspc shh _ ⟨hm, hsq, hst, hsN2, hpres, hmem⟩
    refine ⟨body.foldl (fun u i ↦ i.exec u) s, exitsWithin_linear_list body (by decide) s hspc shh,
      ?_⟩
    simp only [Inv, body, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
      RAMInstr.exec_addConst]
    have hsq' : s.reg rSq + s.reg rStep = (s.reg rN + 1) * (s.reg rN + 1) := by
      rw [hsq, hst]; ring
    refine ⟨?_, ?_, ?_, ?_, fun r hr ↦ ?_, hmem⟩
    · simp; omega
    · simp [Function.update_of_ne, hsq']
    · simp [Function.update_of_ne, hst]; omega
    · simpa [Function.update_of_ne] using hsN2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2]
      exact hpres r (by simp [hr.1, hr.2.1, hr.2.2])
  have hh1 : st1.halted = false := by
    rcases hb1 with ⟨_, _, _, hrun, _, hhh⟩
    simpa [st1, hrun] using hhh
  rcases whileLt_exitsWithin Inv hstep
    (fun m s ⟨hm, hsq, _, hsN2, _⟩ ↦ by rw [hsq, hsN2]; exact Nat.mul_self_lt_mul_self (by omega))
    (fun s ⟨hm, hsq, _, hsN2, _⟩ ↦ by rw [hsq, hsN2, show s.reg rN = n by omega]; exact lt_irrefl _)
    n st1 rfl hh1 hinv0 with ⟨st2, hb2, ⟨hm2, _, _, hrN2_2, hpres2, hmem2⟩⟩
  dsimp only at hrN2_2 hpres2 hmem2
  have hh2 : st2.halted = false := by rcases hb2 with ⟨_, _, _, _, _, h⟩; exact h
  let st2' := { st2 with pc := 0 }
  have hb3 : ExitsWithin b3 st2' (b3.foldl (fun s i ↦ i.exec s) st2') 4 :=
    exitsWithin_linear_list b3 (by decide) st2' rfl hh2
  have h23 := exitsWithin_seq hb2 hb3
  have h123 := exitsWithin_seq hb1 h23
  refine ⟨_, exitsWithin_mono (by ring_nf; omega) h123, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_,
    ?_⟩
  all_goals simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem, st2', b3, List.foldl_cons,
    List.foldl_nil, RAMInstr.exec_mov, RAMInstr.exec_add, Function.update_self]
  · simp [Function.update_of_ne]; omega
  · simp [Function.update_of_ne, hrN2_2]
  · simp [Function.update_of_ne, hrN2_2]
  · simp [Function.update_of_ne, hrN2_2]; ring
  · simp [Function.update_of_ne, hrN2_2]; ring
  · simp [Function.update_of_ne, hrN2_2]; ring
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [Function.update_of_ne hr.2.2.2.2.2.2, Function.update_of_ne hr.2.2.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.1]
    exact hpres2 r (by simp [hr.1, hr.2.1, hr.2.2.1])
  · exact hmem2

/-- Copy block: copies `reg rN2` words from `mem[reg rSrc ..]` to `mem[reg rDst ..]`. -/
def copyMemBlock (rSrc rDst : ℕ) : RAMProgram :=
  forRangeProg rIdx rN2
    [.add rTmp1 rSrc rIdx, .loadMem rTmp3 rTmp1, .add rTmp2 rDst rIdx, .storeMem rTmp2 rTmp3]

lemma copyMemBlock_def (rSrc rDst : ℕ) :
    copyMemBlock rSrc rDst =
      forRangeProg rIdx rN2
        [.add rTmp1 rSrc rIdx, .loadMem rTmp3 rTmp1, .add rTmp2 rDst rIdx,
          .storeMem rTmp2 rTmp3] := by
  rfl

lemma copyMemBlock_exitsWithin (rSrc rDst : ℕ)
    (hSrc : rSrc ∉ [rN2, rIdx, rTmp1, rTmp2, rTmp3])
    (hDst : rDst ∉ [rN2, rIdx, rTmp1, rTmp2, rTmp3])
    (n : ℕ) (st : RAMState) (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN2 : st.reg rN2 = n * n) (srcBase dstBase : ℕ)
    (hsrc : st.reg rSrc = srcBase) (hdst : st.reg rDst = dstBase)
    (hdisj : srcBase + n * n ≤ dstBase ∨ dstBase + n * n ≤ srcBase) :
    ∃ st', ExitsWithin (copyMemBlock rSrc rDst) st st' (7 * (n * n) + 2) ∧
      (∀ idx < n * n, st'.mem (dstBase + idx) = st.mem (srcBase + idx)) ∧
      (∀ a, a < dstBase ∨ dstBase + n * n ≤ a → st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rIdx, rTmp1, rTmp2, rTmp3] → st'.reg r = st.reg r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hSrc hDst
  let body : RAMProgram :=
    [.add rTmp1 rSrc rIdx, .loadMem rTmp3 rTmp1, .add rTmp2 rDst rIdx, .storeMem rTmp2 rTmp3]
  let Inv : ℕ → RAMState → Prop := fun k s ↦
    s.reg rSrc = srcBase ∧ s.reg rDst = dstBase ∧
      (∀ idx < k, s.mem (dstBase + idx) = st.mem (srcBase + idx)) ∧
      (∀ a, a < dstBase ∨ dstBase + n * n ≤ a → s.mem a = st.mem a) ∧
      (∀ r, r ∉ [rIdx, rTmp1, rTmp2, rTmp3] → s.reg r = st.reg r)
  have hinv0 : Inv 0 { st with reg := Function.update st.reg rIdx 0 } := by
    refine ⟨by simp [Function.update_of_ne hSrc.2.1, hsrc],
      by simp [Function.update_of_ne hDst.2.1, hdst], fun _ hk ↦ by simp at hk,
      fun _ _ ↦ rfl, fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [Function.update_of_ne hr.1]
  have hstep : ∀ i < n * n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rIdx = i → s.reg rN2 = n * n → Inv i s →
      ∃ s', ExitsWithin body s s' 4 ∧
        s'.reg rIdx = i ∧ s'.reg rN2 = n * n ∧ Inv (i + 1) { s' with pc := 0 } := by
    intro i hi s hspc shh sidx sN2 ⟨hssrc, hsdst, hmem_lt, hmem_out, hpres⟩
    refine ⟨body.foldl (fun u instr ↦ instr.exec u) s,
      exitsWithin_linear_list body (fun instr hin ↦ by
        simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hin
        rcases hin with rfl | rfl | rfl | rfl <;> rfl) s hspc shh, ?_, ?_, ?_⟩
    · simp [body, Function.update_of_ne, sidx]
    · simp [body, Function.update_of_ne, sN2]
    · simp only [Inv, body, List.foldl_cons, List.foldl_nil, RAMInstr.exec_add,
        RAMInstr.exec_loadMem, RAMInstr.exec_storeMem]
      have hsrc_mem : s.mem (srcBase + i) = st.mem (srcBase + i) :=
        hmem_out (srcBase + i) (by rcases hdisj with h1 | h2 <;> [left; right] <;> omega)
      refine ⟨?_, ?_, fun idx hidx ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
      · simpa [Function.update_of_ne hSrc.2.2.1, Function.update_of_ne hSrc.2.2.2.1,
          Function.update_of_ne hSrc.2.2.2.2] using hssrc
      · simpa [Function.update_of_ne hDst.2.2.1, Function.update_of_ne hDst.2.2.2.1,
          Function.update_of_ne hDst.2.2.2.2] using hsdst
      · simp only [Function.update_self, Function.update_of_ne (by decide : rTmp3 ≠ rTmp2),
          Function.update_of_ne (by decide : rIdx ≠ rTmp3),
          Function.update_of_ne (by decide : rIdx ≠ rTmp1),
          Function.update_of_ne hDst.2.2.2.2, Function.update_of_ne hDst.2.2.1,
          sidx, hssrc, hsdst, hsrc_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · rw [Function.update_of_ne (by omega)]; exact hmem_lt idx hlt
        · rw [Function.update_self]
      · simp only [Function.update_self, Function.update_of_ne (by decide : rTmp3 ≠ rTmp2),
          Function.update_of_ne (by decide : rIdx ≠ rTmp3),
          Function.update_of_ne (by decide : rIdx ≠ rTmp1),
          Function.update_of_ne hDst.2.2.2.2, Function.update_of_ne hDst.2.2.1,
          sidx, hsdst]
        rw [Function.update_of_ne (by rcases ha with h1 | h2 <;> omega)]
        exact hmem_out a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2,
          Function.update_of_ne hr.2.1]
        exact hpres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
  rcases forRange_exitsWithin (by decide : rIdx ≠ rN2) Inv st hpc hh hrN2 hinv0 hstep
    (fun k s v ⟨hs1, hs2, hs3, hs4, hs5⟩ ↦
      ⟨by simp [Function.update_of_ne hSrc.2.1, hs1],
       by simp [Function.update_of_ne hDst.2.1, hs2], hs3, hs4,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.1, hs5 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st_end, hex, _, _, ⟨_, _, hmem_lt, hmem_out, hpres⟩⟩
  exact ⟨st_end, exitsWithin_mono (by ring_nf; omega) hex, hmem_lt, hmem_out, hpres⟩

/-- Initialize `distTable` at `rDistBase` to `distZeroTable n`. -/
def initDistZeroBlock : RAMProgram :=
  RAMProgram.seq [RAMInstr.mov rIdx rDistBase]
    (forRangeProg rI rN
      (forRangeProg rJ rN
        ((ifRegEqProg rI rJ [.loadConst rTmp1 1] [.loadConst rTmp1 0]).seq
          [.storeMem rIdx rTmp1, .addConst rIdx rIdx 1])))

lemma initDistZeroBlock_def :
    initDistZeroBlock =
      RAMProgram.seq [RAMInstr.mov rIdx rDistBase]
        (forRangeProg rI rN
          (forRangeProg rJ rN
            ((ifRegEqProg rI rJ [.loadConst rTmp1 1] [.loadConst rTmp1 0]).seq
              [.storeMem rIdx rTmp1, .addConst rIdx rIdx 1]))) := by
  rfl

lemma initDistZeroBlock_exitsWithin (n : ℕ) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrDist : st.reg rDistBase = n * n) :
    ∃ st', ExitsWithin initDistZeroBlock st st' (12 * (n * n) + 5 * n + 3) ∧
      MemTable st'.mem (n * n) n (distZeroTable n) ∧
      (∀ a, a < n * n ∨ 2 * (n * n) ≤ a → st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rIdx, rTmp1] → st'.reg r = st.reg r) := by
  let st1 := (RAMInstr.mov rIdx rDistBase).exec st
  have h1 : ExitsWithin [RAMInstr.mov rIdx rDistBase] st st1 1 :=
    exitsWithin_instr (.mov rIdx rDistBase) st hpc hh
      ⟨by simp [RAMInstr.exec_mov, hpc], by simp [RAMInstr.exec_mov, hh]⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, RAMInstr.exec_mov, hh]
  have hrN1 : st1'.reg rN = n := by simp [st1', st1, RAMInstr.exec_mov, hrN]
  let innerBody : RAMProgram :=
    (ifRegEqProg rI rJ [.loadConst rTmp1 1] [.loadConst rTmp1 0]).seq
      [.storeMem rIdx rTmp1, .addConst rIdx rIdx 1]
  let middleLoop := forRangeProg rJ rN innerBody
  let InvI : ℕ → RAMState → Prop := fun i s ↦
    s.reg rIdx = n * n + i * n ∧
    (∀ u < i, ∀ v < n, s.mem (n * n + (u * n + v)) = if u = v then 1 else 0) ∧
    (∀ a, a < n * n ∨ 2 * (n * n) ≤ a → s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rIdx, rTmp1] → s.reg r = st.reg r)
  have hinvI0 : InvI 0 { st1' with reg := Function.update st1'.reg rI 0 } := by
    refine ⟨by simp [st1', st1, RAMInstr.exec_mov, hrDist], fun u hu ↦ by simp at hu,
      fun _ _ ↦ by simp [st1', st1, RAMInstr.exec_mov], fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [st1', st1, RAMInstr.exec_mov, Function.update_of_ne hr.1, Function.update_of_ne hr.2.2.1]
  have hstepI : ∀ i < n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rI = i → s.reg rN = n → InvI i s →
      ∃ s', ExitsWithin middleLoop s s' (n * 12 + 2) ∧
        s'.reg rI = i ∧ s'.reg rN = n ∧ InvI (i + 1) { s' with pc := 0 } := by
    intro i hi s hspc shh hsI hsN ⟨hsIdx, hmemI, hmemOut, hpres⟩
    let InvJ : ℕ → RAMState → Prop := fun j u ↦
      u.reg rI = i ∧ u.reg rIdx = n * n + (i * n + j) ∧
      (∀ u₀ < i, ∀ v < n, u.mem (n * n + (u₀ * n + v)) = if u₀ = v then 1 else 0) ∧
      (∀ v < j, u.mem (n * n + (i * n + v)) = if i = v then 1 else 0) ∧
      (∀ a, a < n * n ∨ 2 * (n * n) ≤ a → u.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rIdx, rTmp1] → u.reg r = st.reg r)
    have hinvJ0 : InvJ 0 { s with reg := Function.update s.reg rJ 0 } := by
      refine ⟨by simp [hsI], by simp [hsIdx], hmemI, fun _ hv ↦ by simp at hv, hmemOut,
        fun r hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Function.update_of_ne hr.2.1, hpres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])]
    have hstepJ : ∀ j < n, ∀ u, u.pc = 0 → u.halted = false →
        u.reg rJ = j → u.reg rN = n → InvJ j u →
        ∃ u', ExitsWithin innerBody u u' 9 ∧
          u'.reg rJ = j ∧ u'.reg rN = n ∧ InvJ (j + 1) { u' with pc := 0 } := by
      intro j hj u hupc uhh huJ huN ⟨huI, huIdx, humemI, humemJ, humemOut, hupres⟩
      let condProg := ifRegEqProg rI rJ [.loadConst rTmp1 1] [.loadConst rTmp1 0]
      let Pcond : RAMState → Prop := fun w ↦
        w.reg rTmp1 = (if i = j then 1 else 0) ∧
        w.reg rI = i ∧ w.reg rJ = j ∧ w.reg rIdx = n * n + (i * n + j) ∧
        w.reg rN = n ∧ w.mem = u.mem ∧
        (∀ r, r ∉ [rI, rJ, rIdx, rTmp1] → w.reg r = st.reg r)
      have hcond : ∃ w, ExitsWithin condProg u w 3 ∧ Pcond { w with pc := 0 } := by
        refine ifRegEq_exitsWithin hupc uhh (fun heq ↦ ?_) (fun hne ↦ ?_)
        · let w := (RAMInstr.loadConst rTmp1 1).exec u
          refine ⟨w, exitsWithin_mono (by decide) (exitsWithin_instr _ u hupc uhh
            ⟨by simp [RAMInstr.exec_loadConst, hupc],
             by simp [RAMInstr.exec_loadConst, uhh]⟩), ?_⟩
          have hij : i = j := by rw [← huI, ← huJ, heq]
          simp only [Pcond, w, RAMInstr.exec_loadConst, Function.update_self,
            Function.update_of_ne (by decide : rI ≠ rTmp1),
            Function.update_of_ne (by decide : rJ ≠ rTmp1),
            Function.update_of_ne (by decide : rIdx ≠ rTmp1),
            Function.update_of_ne (by decide : rN ≠ rTmp1),
            huI, huJ, huIdx, huN, hij, ↓reduceIte, true_and]
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [Function.update_of_ne hr.2.2.2]
          exact hupres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
        · let w := (RAMInstr.loadConst rTmp1 0).exec u
          refine ⟨w, exitsWithin_mono (by decide) (exitsWithin_instr _ u hupc uhh
            ⟨by simp [RAMInstr.exec_loadConst, hupc],
             by simp [RAMInstr.exec_loadConst, uhh]⟩), ?_⟩
          have hij : i ≠ j := by rw [← huI, ← huJ]; exact hne
          simp only [Pcond, w, RAMInstr.exec_loadConst, Function.update_self,
            Function.update_of_ne (by decide : rI ≠ rTmp1),
            Function.update_of_ne (by decide : rJ ≠ rTmp1),
            Function.update_of_ne (by decide : rIdx ≠ rTmp1),
            Function.update_of_ne (by decide : rN ≠ rTmp1),
            huI, huJ, huIdx, huN, hij, ↓reduceIte, true_and]
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [Function.update_of_ne hr.2.2.2]
          exact hupres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
      rcases hcond with ⟨w, hwc, ⟨hwTmp, hwI, hwJ, hwIdx, hwN, hwMem, hwPres⟩⟩
      have hwhh : w.halted = false := by rcases hwc with ⟨_, _, _, _, _, h⟩; exact h
      let tailProg : RAMProgram := [.storeMem rIdx rTmp1, .addConst rIdx rIdx 1]
      let w' := tailProg.foldl (fun z instr ↦ instr.exec z) { w with pc := 0 }
      have htail : ExitsWithin tailProg { w with pc := 0 } w' 2 :=
        exitsWithin_linear_list tailProg (by decide) { w with pc := 0 } rfl hwhh
      refine ⟨w'.shiftPC condProg.length, exitsWithin_mono (by decide) (exitsWithin_seq hwc htail),
        ?_, ?_, ?_⟩
      · simpa [w', tailProg, hwJ]
      · simpa [w', tailProg, hwN]
      · have hwI' : w.reg rI = i := hwI
        have hwIdx' : w.reg rIdx = n * n + (i * n + j) := hwIdx
        have hwMem' : w.mem = u.mem := hwMem
        have hwTmp' : w.reg rTmp1 = if i = j then 1 else 0 := hwTmp
        simp only [InvJ, shiftPC_with_pc_zero, w', tailProg, List.foldl_cons, List.foldl_nil,
          RAMInstr.exec_storeMem, RAMInstr.exec_addConst, Function.update_self,
          Function.update_of_ne (by decide : rI ≠ rIdx), hwI', hwIdx', hwMem', hwTmp']
        refine ⟨trivial, by omega,
          fun u₀ hu₀ v hv ↦ ?_, fun v hv ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
        · have hne : n * n + (i * n + j) ≠ n * n + (u₀ * n + v) := by
            intro h
            have h1 : i * n + j = u₀ * n + v := by omega
            have hdiv := congrArg (· / n) h1
            rw [(idx_div_mod hj).1, (idx_div_mod hv).1] at hdiv
            omega
          rw [Function.update_of_ne hne.symm]
          exact humemI u₀ hu₀ v hv
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
          · rw [Function.update_of_ne (by omega)]
            exact humemJ v hvlt
          · rw [Function.update_self]
        · have hlt_sq := idx_lt_sq hi hj
          rw [Function.update_of_ne (by rcases ha with h1 | h2 <;> omega)]
          exact humemOut a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          rw [Function.update_of_ne hr.2.2.1]
          exact hwPres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])
    rcases forRange_exitsWithin (by decide : rJ ≠ rN) InvJ s hspc shh hsN hinvJ0 hstepJ
      (fun k u v ⟨h1, h2, h3, h4, h5, h6⟩ ↦
        ⟨by simp [h1], by simp [h2], h3, h4, h5,
         fun r hr ↦ by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
           simp [Function.update_of_ne hr.2.1, h6 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
      ⟨s', hex', _, hs'N, ⟨hs'I, hs'Idx, hs'memI, hs'memJ, hs'memOut, hs'pres⟩⟩
    refine ⟨s', exitsWithin_mono (by ring_nf; omega) hex', hs'I, hs'N, ?_⟩
    refine ⟨by rw [hs'Idx]; ring_nf, fun u₀ hu₀ v hv ↦ ?_, hs'memOut, hs'pres⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu₀ with hult | rfl
    · exact hs'memI u₀ hult v hv
    · exact hs'memJ v hv
  rcases forRange_exitsWithin (by decide : rI ≠ rN) InvI st1' rfl hh1 hrN1 hinvI0 hstepI
    (fun k s v ⟨h1, h2, h3, h4⟩ ↦
      ⟨by simp [h1], h2, h3,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.1, h4 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st2, hex2, _, _, ⟨_, hmem2, hmemOut2, hpres2⟩⟩
  refine ⟨st2.shiftPC 1, exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq h1 hex2),
    fun idx hidx ↦ ?_, by simpa [RAMState.shiftPC_mem] using hmemOut2,
    by simpa [RAMState.shiftPC_reg] using hpres2⟩
  let u := idx / n
  let v := idx % n
  have hu : u < n := Nat.div_lt_of_lt_mul hidx
  have hv : v < n := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx)
  have hdiv : u * n + v = idx := by simpa [u, v, Nat.mul_comm] using Nat.div_add_mod idx n
  rw [RAMState.shiftPC_mem, ← hdiv, hmem2 u hu v hv]
  by_cases heq : u = v
  · have htrue : (distZeroTable n).getD (u * n + v) false = true :=
      (getD_distZeroTable_iff hu hv).mpr heq
    rw [htrue]
    simp only [heq, ↓reduceIte]
  · have hfalse : (distZeroTable n).getD (u * n + v) false = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, getD_distZeroTable_iff hu hv]; exact heq)
    simp only [heq, ↓reduceIte, hfalse, Bool.false_eq_true]

end SetupAndCopy

/-! ### 2. BFS Step, `reachTable`, and Connectivity Blocks -/

section BFSAndConnectivity

/-- Inner `w`-loop body of a single BFS expansion step. -/
def bfsWBody : RAMProgram :=
  RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp1]
    (RAMProgram.seq (ifRegEqProg rTmp3 rZero []
        (ifRegEqProg rW rJ [.loadConst rFlag 1]
          (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp2]
            (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1]))))
      [.addConst rTmp1 rTmp1 1, .add rTmp2 rTmp2 rN])

/-- Inner `j`-loop body of a single BFS expansion step. -/
def bfsJBody : RAMProgram :=
  RAMProgram.seq [.loadConst rFlag 0, .add rTmp1 rDistBase rRowI, .mov rTmp2 rJ]
    (RAMProgram.seq (forRangeProg rW rN bfsWBody)
      [.add rTmp1 rNextBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag])

/-- Single BFS expansion step: updates `distTable` at `rDistBase` to `bfsStepTable n adj prev`. -/
def bfsStepBlock : RAMProgram :=
  RAMProgram.seq
    (RAMProgram.seq [RAMInstr.loadConst rRowI 0]
      (forRangeProg rI rN ((forRangeProg rJ rN bfsJBody).seq [.add rRowI rRowI rN])))
    (copyMemBlock rNextBase rDistBase)

lemma bfsStepBlock_def :
    bfsStepBlock =
      RAMProgram.seq
        (RAMProgram.seq [RAMInstr.loadConst rRowI 0]
          (forRangeProg rI rN ((forRangeProg rJ rN bfsJBody).seq [.add rRowI rRowI rN])))
        (copyMemBlock rNextBase rDistBase) := by
  rfl

lemma bfsStepBlock_exitsWithin (n : ℕ) (adjBits prev : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrDist : st.reg rDistBase = n * n) (hrNext : st.reg rNextBase = 4 * (n * n))
    (hrZero : st.reg rZero = 0)
    (hadj : MemTable st.mem 0 n adjBits)
    (hprev : MemTable st.mem (n * n) n prev) :
    ∃ st', ExitsWithin bfsStepBlock st st' (14 * (n * n * n) + 18 * (n * n) + 6 * n + 5) ∧
      MemTable st'.mem (n * n) n (bfsStepTable n adjBits prev) ∧
      (∀ a, a < n * n ∨ (2 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
        st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] →
        st'.reg r = st.reg r) := by
  let st1 := (RAMInstr.loadConst rRowI 0).exec st
  have h1 : ExitsWithin [RAMInstr.loadConst rRowI 0] st st1 1 :=
    exitsWithin_instr (.loadConst rRowI 0) st hpc hh
      ⟨by simp [RAMInstr.exec_loadConst, hpc], by simp [RAMInstr.exec_loadConst, hh]⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by simp [st1', st1, RAMInstr.exec_loadConst, hh]
  have hrN1 : st1'.reg rN = n := by simp [st1', st1, RAMInstr.exec_loadConst, hrN]
  let InvI : ℕ → RAMState → Prop := fun i s ↦
    s.reg rRowI = i * n ∧ s.reg rN2 = n * n ∧
    s.reg rDistBase = n * n ∧ s.reg rNextBase = 4 * (n * n) ∧ s.reg rZero = 0 ∧
    (∀ u < i, ∀ v < n, s.mem (4 * (n * n) + (u * n + v)) =
      if (bfsStepTable n adjBits prev).getD (u * n + v) false then 1 else 0) ∧
    (∀ a, a < 4 * (n * n) ∨ 5 * (n * n) ≤ a → s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] → s.reg r = st.reg r)
  have hinvI0 : InvI 0 { st1' with reg := Function.update st1'.reg rI 0 } := by
    refine ⟨by simp [st1', st1, RAMInstr.exec_loadConst],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrN2],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrDist],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrNext],
      by simp [st1', st1, RAMInstr.exec_loadConst, hrZero],
      fun u hu ↦ by simp at hu, fun _ _ ↦ by simp [st1', st1, RAMInstr.exec_loadConst],
      fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [st1', st1, RAMInstr.exec_loadConst, Function.update_of_ne hr.1,
      Function.update_of_ne hr.2.2.2.1]
  have hstepI : ∀ i < n, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rI = i → s.reg rN = n → InvI i s →
      ∃ s', ExitsWithin ((forRangeProg rJ rN bfsJBody).seq [.add rRowI rRowI rN]) s s'
          (14 * (n * n) + 11 * n + 3) ∧
        s'.reg rI = i ∧ s'.reg rN = n ∧ InvI (i + 1) { s' with pc := 0 } := by
    intro i hi s hspc shh hsI hsN ⟨hsRowI, hsN2, hsDist, hsNext, hsZero, hmemI, hmemOut, hpres⟩
    let InvJ : ℕ → RAMState → Prop := fun j u ↦
      u.reg rI = i ∧ u.reg rRowI = i * n ∧ u.reg rN2 = n * n ∧
      u.reg rDistBase = n * n ∧ u.reg rNextBase = 4 * (n * n) ∧ u.reg rZero = 0 ∧
      (∀ u₀ < i, ∀ v < n, u.mem (4 * (n * n) + (u₀ * n + v)) =
        if (bfsStepTable n adjBits prev).getD (u₀ * n + v) false then 1 else 0) ∧
      (∀ v < j, u.mem (4 * (n * n) + (i * n + v)) =
        if (bfsStepTable n adjBits prev).getD (i * n + v) false then 1 else 0) ∧
      (∀ a, a < 4 * (n * n) ∨ 5 * (n * n) ≤ a → u.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] → u.reg r = st.reg r)
    have hinvJ0 : InvJ 0 { s with reg := Function.update s.reg rJ 0 } := by
      refine ⟨by simp [hsI], by simp [hsRowI], by simp [hsN2], by simp [hsDist],
        by simp [hsNext], by simp [hsZero], hmemI, fun _ hv ↦ by simp at hv, hmemOut,
        fun r hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Function.update_of_ne hr.2.1, hpres r (by simp [hr.1, hr.2.1, hr.2.2])]
    have hstepJ : ∀ j < n, ∀ u, u.pc = 0 → u.halted = false →
        u.reg rJ = j → u.reg rN = n → InvJ j u →
        ∃ u', ExitsWithin bfsJBody u u' (14 * n + 8) ∧
          u'.reg rJ = j ∧ u'.reg rN = n ∧ InvJ (j + 1) { u' with pc := 0 } := by
      intro j hj u hupc uhh huJ huN
        ⟨huI, huRowI, huN2, huDist, huNext, huZero, humemI, humemJ, humemOut, hupres⟩
      let jpre : RAMProgram := [.loadConst rFlag 0, .add rTmp1 rDistBase rRowI, .mov rTmp2 rJ]
      let u1 := jpre.foldl (fun z instr ↦ instr.exec z) u
      have hjpre : ExitsWithin jpre u u1 3 :=
        exitsWithin_linear_list jpre (by decide) u hupc uhh
      have hhu1 : u1.halted = false := by rcases hjpre with ⟨_, _, _, _, _, h⟩; exact h
      have hu1N : u1.reg rN = n := by
        simp [u1, jpre, RAMInstr.exec_loadConst, RAMInstr.exec_add, RAMInstr.exec_mov,
          Function.update_of_ne, huN]
      let InvW : ℕ → RAMState → Prop := fun w z ↦
        z.reg rI = i ∧ z.reg rJ = j ∧ z.reg rRowI = i * n ∧ z.reg rN = n ∧
        z.reg rN2 = n * n ∧ z.reg rDistBase = n * n ∧ z.reg rNextBase = 4 * (n * n) ∧
        z.reg rZero = 0 ∧ z.reg rTmp1 = n * n + (i * n + w) ∧ z.reg rTmp2 = w * n + j ∧
        z.reg rFlag = (if ∃ w₀ < w, prev.getD (i * n + w₀) false = true ∧
            (w₀ = j ∨ adjBits.getD (w₀ * n + j) false = true) then 1 else 0) ∧
        z.mem = u.mem ∧
        (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] → z.reg r = st.reg r)
      have hinvW0 : InvW 0 { { u1 with pc := 0 } with
          reg := Function.update ({ u1 with pc := 0 }).reg rW 0 } := by
        simp only [InvW, u1, jpre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst,
          RAMInstr.exec_add, RAMInstr.exec_mov]
        refine ⟨by simpa [Function.update_of_ne] using huI,
          by simpa [Function.update_of_ne] using huJ,
          by simpa [Function.update_of_ne] using huRowI,
          by simpa [Function.update_of_ne] using huN,
          by simpa [Function.update_of_ne] using huN2,
          by simpa [Function.update_of_ne] using huDist,
          by simpa [Function.update_of_ne] using huNext,
          by simpa [Function.update_of_ne] using huZero,
          by simp [Function.update_of_ne, huDist, huRowI],
          by simp [Function.update_of_ne, huJ],
          by simp, trivial, fun r hr ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.2.2,
          Function.update_of_ne hr.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.1]
        exact hupres r (by simp [hr.1, hr.2.1, hr.2.2])
      have hstepW : ∀ w < n, ∀ z, z.pc = 0 → z.halted = false →
          z.reg rW = w → z.reg rN = n → InvW w z →
          ∃ z', ExitsWithin bfsWBody z z' 11 ∧
            z'.reg rW = w ∧ z'.reg rN = n ∧ InvW (w + 1) { z' with pc := 0 } := by
        intro w hw z hzpc hzhh hzW hzN
          ⟨hzI, hzJ, hzRowI, _, hzN2, hzDist, hzNext, hzZero, hzT1, hzT2, hzFlag, hzMem, hzPres⟩
        let z1 := (RAMInstr.loadMem rTmp3 rTmp1).exec z
        have hz1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp1] z z1 1 :=
          exitsWithin_instr (.loadMem rTmp3 rTmp1) z hzpc hzhh
            ⟨by simp [RAMInstr.exec_loadMem, hzpc], by simp [RAMInstr.exec_loadMem, hzhh]⟩
        let z1' := { z1 with pc := 0 }
        have hz1hh : z1'.halted = false := by simp [z1', z1, RAMInstr.exec_loadMem, hzhh]
        have hprev_w : z.mem (n * n + (i * n + w)) =
            if prev.getD (i * n + w) false then 1 else 0 := by
          have hlt1 : n * n + (i * n + w) < 4 * (n * n) := by
            calc n * n + (i * n + w) < n * n + n * n :=
                Nat.add_lt_add_left (idx_lt_sq hi hw) (n * n)
              _ = 2 * (n * n) := (two_mul _).symm
              _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by decide)
          rw [hzMem, humemOut _ (Or.inl hlt1)]
          exact hprev (i * n + w) (idx_lt_sq hi hw)
        have hadj_w : z.mem (w * n + j) =
            if adjBits.getD (w * n + j) false then 1 else 0 := by
          have hlt2 : w * n + j < 4 * (n * n) := by
            calc w * n + j < n * n := idx_lt_sq hw hj
              _ = 1 * (n * n) := (one_mul _).symm
              _ ≤ 4 * (n * n) := Nat.mul_le_mul_right _ (by decide)
          rw [hzMem, humemOut _ (Or.inl hlt2)]
          have h0 := hadj (w * n + j) (idx_lt_sq hw hj)
          rwa [Nat.zero_add] at h0
        let Q := (∃ w₀ < w, prev.getD (i * n + w₀) false = true ∧
          (w₀ = j ∨ adjBits.getD (w₀ * n + j) false = true))
        let Q' := (∃ w₀ < w + 1, prev.getD (i * n + w₀) false = true ∧
          (w₀ = j ∨ adjBits.getD (w₀ * n + j) false = true))
        let innerCond := ifRegEqProg rTmp3 rZero []
          (ifRegEqProg rW rJ [.loadConst rFlag 1]
            (RAMProgram.seq [RAMInstr.loadMem rTmp3 rTmp2]
              (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])))
        let Pinner : RAMState → Prop := fun p ↦
          p.reg rI = i ∧ p.reg rJ = j ∧ p.reg rW = w ∧ p.reg rRowI = i * n ∧
          p.reg rN = n ∧ p.reg rN2 = n * n ∧ p.reg rDistBase = n * n ∧
          p.reg rNextBase = 4 * (n * n) ∧ p.reg rZero = 0 ∧
          p.reg rTmp1 = n * n + (i * n + w) ∧ p.reg rTmp2 = w * n + j ∧
          p.reg rFlag = (if Q' then 1 else 0) ∧ p.mem = u.mem ∧
          (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag] → p.reg r = st.reg r)
        have hcond : ∃ p, ExitsWithin innerCond z1' p 8 ∧ Pinner { p with pc := 0 } := by
          refine ifRegEq_exitsWithin rfl hz1hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
          · have hpfalse : prev.getD (i * n + w) false = false := by
              have hval : z1'.reg rTmp3 = if prev.getD (i * n + w) false then 1 else 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, hzT1, hprev_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
              rw [hzr] at heq0
              cases hb : prev.getD (i * n + w) false with
              | false => rfl
              | true => rw [hb] at hval; simp [hval] at heq0
            have hQQ' : Q' ↔ Q := by
              simp only [Q', Q]
              constructor
              · rintro ⟨w₀, hw₀, hp0, hst0⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hw₀ with hlt | rfl
                · exact ⟨w₀, hlt, hp0, hst0⟩
                · rw [List.getD_eq_getElem?_getD] at hpfalse
                  simp [hpfalse] at hp0
              · rintro ⟨w₀, hw₀, hp0, hst0⟩
                exact ⟨w₀, Nat.lt_succ_of_lt hw₀, hp0, hst0⟩
            have hfl : z1'.reg rFlag = if Q' then 1 else 0 := by
              rw [show z1'.reg rFlag = z.reg rFlag by simp [z1', z1], hzFlag]
              exact if_congr hQQ'.symm rfl rfl
            have hpr : ∀ r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                z1'.reg r = st.reg r := fun r hr ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              simp [z1', z1, Function.update_of_ne hr.2.2.2.2.2.2.2.1,
                hzPres r (by simp [hr.1, hr.2.1, hr.2.2])]
            refine ⟨z1', exitsWithin_mono (by decide) (exitsWithin_nil z1' rfl hz1hh), ?_⟩
            dsimp only [Pinner]
            refine ⟨by simp [z1', z1, hzI], by simp [z1', z1, hzJ], by simp [z1', z1, hzW],
              by simp [z1', z1, hzRowI], by simp [z1', z1, hzN], by simp [z1', z1, hzN2],
              by simp [z1', z1, hzDist], by simp [z1', z1, hzNext], by simp [z1', z1, hzZero],
              by simp [z1', z1, hzT1], by simp [z1', z1, hzT2], hfl, by simp [z1', z1, hzMem],
              hpr⟩
          · have hptrue : prev.getD (i * n + w) false = true := by
              have hval : z1'.reg rTmp3 = if prev.getD (i * n + w) false then 1 else 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, hzT1, hprev_w]
              have hzr : z1'.reg rZero = 0 := by
                simp [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzZero]
              rw [hzr] at hne0
              cases hb : prev.getD (i * n + w) false with
              | false => rw [hb] at hval; simp [hval] at hne0
              | true => rfl
            refine ifRegEq_exitsWithin rfl hz1hh (fun heqwj ↦ ?_) (fun hnewj ↦ ?_)
            · have hwj : w = j := by
                simpa [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzW, hzJ] using heqwj
              have hQtrue : Q' := ⟨w, Nat.lt_succ_self w, hptrue, Or.inl hwj⟩
              let p := (RAMInstr.loadConst rFlag 1).exec z1'
              have hpr : ∀ r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                  p.reg r = st.reg r := fun r hr ↦ by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                simp [p, z1', z1, Function.update_of_ne hr.2.2.2.2.2.2.2.2,
                  Function.update_of_ne hr.2.2.2.2.2.2.2.1,
                  hzPres r (by simp [hr.1, hr.2.1, hr.2.2])]
              refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ z1' rfl hz1hh
                ⟨by simp [RAMInstr.exec_loadConst, z1'],
                 by simp [RAMInstr.exec_loadConst, hz1hh]⟩), ?_⟩
              dsimp only [Pinner]
              refine ⟨by simp [p, z1', z1, hzI], by simp [p, z1', z1, hzJ],
                by simp [p, z1', z1, hzW], by simp [p, z1', z1, hzRowI],
                by simp [p, z1', z1, hzN], by simp [p, z1', z1, hzN2],
                by simp [p, z1', z1, hzDist], by simp [p, z1', z1, hzNext],
                by simp [p, z1', z1, hzZero], by simp [p, z1', z1, hzT1],
                by simp [p, z1', z1, hzT2], by simp [p, hQtrue],
                by simp [p, z1', z1, hzMem], hpr⟩
            · have hwj : w ≠ j := by
                simpa [z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne, hzW, hzJ] using hnewj
              let q1 := (RAMInstr.loadMem rTmp3 rTmp2).exec z1'
              have hq1 : ExitsWithin [RAMInstr.loadMem rTmp3 rTmp2] z1' q1 1 :=
                exitsWithin_instr (.loadMem rTmp3 rTmp2) z1' rfl hz1hh
                  ⟨by simp [RAMInstr.exec_loadMem, z1'], by simp [RAMInstr.exec_loadMem, hz1hh]⟩
              let q1' := { q1 with pc := 0 }
              have hq1hh : q1'.halted = false := by simp [q1', q1, RAMInstr.exec_loadMem, hz1hh]
              have hq1cond : ∃ p, ExitsWithin (ifRegEqProg rTmp3 rZero [] [.loadConst rFlag 1])
                  q1' p 3 ∧ Pinner { p with pc := 0 } := by
                refine ifRegEq_exitsWithin rfl hq1hh (fun heqadj0 ↦ ?_) (fun hneadj0 ↦ ?_)
                · have hadjf : adjBits.getD (w * n + j) false = false := by
                    have hval : q1'.reg rTmp3 =
                        if adjBits.getD (w * n + j) false then 1 else 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne,
                        hzT2, hadj_w]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne,
                        hzZero]
                    rw [hzr] at heqadj0
                    cases hb : adjBits.getD (w * n + j) false with
                    | false => rfl
                    | true => rw [hb] at hval; simp [hval] at heqadj0
                  have hQQ' : Q' ↔ Q := by
                    simp only [Q', Q]
                    constructor
                    · rintro ⟨w₀, hw₀, hp0, hst0⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hw₀ with hlt | rfl
                      · exact ⟨w₀, hlt, hp0, hst0⟩
                      · rcases hst0 with rfl | hadjt
                        · exact (hwj rfl).elim
                        · rw [List.getD_eq_getElem?_getD] at hadjf
                          simp [hadjf] at hadjt
                    · rintro ⟨w₀, hw₀, hp0, hst0⟩
                      exact ⟨w₀, Nat.lt_succ_of_lt hw₀, hp0, hst0⟩
                  have hfl : q1'.reg rFlag = if Q' then 1 else 0 := by
                    rw [show q1'.reg rFlag = z.reg rFlag by simp [q1', q1, z1', z1], hzFlag]
                    exact if_congr hQQ'.symm rfl rfl
                  have hpr : ∀ r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                      q1'.reg r = st.reg r := fun r hr ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                    simp [q1', q1, z1', z1, Function.update_of_ne hr.2.2.2.2.2.2.2.1,
                      hzPres r (by simp [hr.1, hr.2.1, hr.2.2])]
                  refine ⟨q1', exitsWithin_mono (by decide) (exitsWithin_nil q1' rfl hq1hh), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [q1', q1, z1', z1, hzI], by simp [q1', q1, z1', z1, hzJ],
                    by simp [q1', q1, z1', z1, hzW], by simp [q1', q1, z1', z1, hzRowI],
                    by simp [q1', q1, z1', z1, hzN], by simp [q1', q1, z1', z1, hzN2],
                    by simp [q1', q1, z1', z1, hzDist], by simp [q1', q1, z1', z1, hzNext],
                    by simp [q1', q1, z1', z1, hzZero], by simp [q1', q1, z1', z1, hzT1],
                    by simp [q1', q1, z1', z1, hzT2], hfl, by simp [q1', q1, z1', z1, hzMem], hpr⟩
                · have hadjt : adjBits.getD (w * n + j) false = true := by
                    have hval : q1'.reg rTmp3 =
                        if adjBits.getD (w * n + j) false then 1 else 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne,
                        hzT2, hadj_w]
                    have hzr : q1'.reg rZero = 0 := by
                      simp [q1', q1, z1', z1, RAMInstr.exec_loadMem, Function.update_of_ne,
                        hzZero]
                    rw [hzr] at hneadj0
                    cases hb : adjBits.getD (w * n + j) false with
                    | false => rw [hb] at hval; simp [hval] at hneadj0
                    | true => rfl
                  have hQtrue : Q' := ⟨w, Nat.lt_succ_self w, hptrue, Or.inr hadjt⟩
                  let p := (RAMInstr.loadConst rFlag 1).exec q1'
                  have hpr : ∀ r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
                      p.reg r = st.reg r := fun r hr ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                    simp [p, q1', q1, z1', z1, Function.update_of_ne hr.2.2.2.2.2.2.2.2,
                      Function.update_of_ne hr.2.2.2.2.2.2.2.1,
                      hzPres r (by simp [hr.1, hr.2.1, hr.2.2])]
                  refine ⟨p, exitsWithin_mono (by decide) (exitsWithin_instr _ q1' rfl hq1hh
                    ⟨by simp [RAMInstr.exec_loadConst, q1'],
                     by simp [RAMInstr.exec_loadConst, hq1hh]⟩), ?_⟩
                  dsimp only [Pinner]
                  refine ⟨by simp [p, q1', q1, z1', z1, hzI], by simp [p, q1', q1, z1', z1, hzJ],
                    by simp [p, q1', q1, z1', z1, hzW], by simp [p, q1', q1, z1', z1, hzRowI],
                    by simp [p, q1', q1, z1', z1, hzN], by simp [p, q1', q1, z1', z1, hzN2],
                    by simp [p, q1', q1, z1', z1, hzDist], by simp [p, q1', q1, z1', z1, hzNext],
                    by simp [p, q1', q1, z1', z1, hzZero], by simp [p, q1', q1, z1', z1, hzT1],
                    by simp [p, q1', q1, z1', z1, hzT2], by simp [p, hQtrue],
                    by simp [p, q1', q1, z1', z1, hzMem], hpr⟩
              rcases hq1cond with ⟨p, hpex, hpin⟩
              exact ⟨p.shiftPC 1, exitsWithin_mono (by decide) (exitsWithin_seq hq1 hpex),
                by simpa [shiftPC_with_pc_zero] using hpin⟩
        rcases hcond with ⟨p, hpex, hpI, hpJ, hpW, hpRowI, hpN, hpN2, hpDist, hpNext, hpZero,
          hpT1, hpT2, hpFlag, hpMem, hpPres⟩
        dsimp only at hpI hpJ hpW hpRowI hpN hpN2 hpDist hpNext
        dsimp only at hpZero hpT1 hpT2 hpFlag hpMem hpPres
        have hphh : p.halted = false := by rcases hpex with ⟨_, _, _, _, _, h⟩; exact h
        let tail : RAMProgram := [.addConst rTmp1 rTmp1 1, .add rTmp2 rTmp2 rN]
        let p' := tail.foldl (fun a instr ↦ instr.exec a) { p with pc := 0 }
        have htail : ExitsWithin tail { p with pc := 0 } p' 2 :=
          exitsWithin_linear_list tail (by decide) { p with pc := 0 } rfl hphh
        have h12 := exitsWithin_seq hz1 (exitsWithin_seq hpex htail)
        have hp'pres : ∀ r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag],
            p'.reg r = st.reg r := fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [p', tail, Function.update_of_ne hr.2.2.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.1, hpPres r (by simp [hr.1, hr.2.1, hr.2.2])]
        refine ⟨_, exitsWithin_mono (by decide) h12, ?_, ?_, ?_⟩
        · simp only [RAMState.shiftPC_reg]
          simp [p', tail, hpW]
        · simp only [RAMState.shiftPC_reg]
          simp [p', tail, hpN]
        · dsimp only [InvW]
          simp only [RAMState.shiftPC_reg, RAMState.shiftPC_mem]
          refine ⟨by simp [p', tail, hpI], by simp [p', tail, hpJ], by simp [p', tail, hpRowI],
            by simp [p', tail, hpN], by simp [p', tail, hpN2], by simp [p', tail, hpDist],
            by simp [p', tail, hpNext], by simp [p', tail, hpZero],
            by simp [p', tail, hpT1]; omega, by simp [p', tail, hpT2, hpN]; ring,
            by rw [show p'.reg rFlag = p.reg rFlag by simp [p', tail], hpFlag],
            by simp [p', tail, hpMem], hp'pres⟩
      rcases forRange_exitsWithin (by decide : rW ≠ rN) InvW { u1 with pc := 0 } rfl hhu1 hu1N
        hinvW0 hstepW
        (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ ↦
          ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
           by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h10],
           by simp [h11], h12,
           fun r hr ↦ by
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
             simp [Function.update_of_ne hr.2.2.1, h13 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩)
        with ⟨u2, hu2ex, _, _, ⟨hu2I, hu2J, hu2RowI, hu2N, hu2N2, hu2Dist,
          hu2Next, hu2Zero, _, _, hu2Flag, hu2Mem, hu2Pres⟩⟩
      dsimp only at hu2I hu2J hu2RowI hu2N hu2N2 hu2Dist hu2Next hu2Zero hu2Flag hu2Mem hu2Pres
      have hu2hh : u2.halted = false := by rcases hu2ex with ⟨_, _, _, _, _, h⟩; exact h
      let jpost : RAMProgram :=
        [.add rTmp1 rNextBase rRowI, .add rTmp1 rTmp1 rJ, .storeMem rTmp1 rFlag]
      let u3 := jpost.foldl (fun z instr ↦ instr.exec z) { u2 with pc := 0 }
      have hjpost : ExitsWithin jpost { u2 with pc := 0 } u3 3 :=
        exitsWithin_linear_list jpost (by decide) { u2 with pc := 0 } rfl hu2hh
      have hfull := exitsWithin_seq hjpre (exitsWithin_seq hu2ex hjpost)
      refine ⟨_, exitsWithin_mono (by ring_nf; omega) hfull, ?_, ?_, ?_⟩
      · simp [u3, jpost, hu2J]
      · simp [u3, jpost, hu2N]
      · dsimp only [InvJ]
        have hu3mem :
            u3.mem = Function.update u2.mem (4 * (n * n) + (i * n + j)) (u2.reg rFlag) := by
          simp [u3, jpost, hu2Next, hu2RowI, hu2J, Nat.add_assoc]
        refine ⟨by simp [u3, jpost, hu2I], by simp [u3, jpost, hu2RowI],
          by simp [u3, jpost, hu2N2], by simp [u3, jpost, hu2Dist],
          by simp [u3, jpost, hu2Next], by simp [u3, jpost, hu2Zero],
          fun u₀ hu₀ v hv ↦ ?_, fun v hv ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
        · rw [RAMState.shiftPC_mem, RAMState.shiftPC_mem, hu3mem]
          have hne : 4 * (n * n) + (i * n + j) ≠ 4 * (n * n) + (u₀ * n + v) := by
            intro h
            have h1 : i * n + j = u₀ * n + v := Nat.add_left_cancel h
            have hdiv := congrArg (· / n) h1
            rw [(idx_div_mod hj).1, (idx_div_mod hv).1] at hdiv
            exact Nat.ne_of_lt hu₀ hdiv.symm
          rw [Function.update_of_ne hne.symm, hu2Mem]
          exact humemI u₀ hu₀ v hv
        · rw [RAMState.shiftPC_mem, RAMState.shiftPC_mem, hu3mem]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
          · have hne : 4 * (n * n) + (i * n + v) ≠ 4 * (n * n) + (i * n + j) :=
              Nat.ne_of_lt (Nat.add_lt_add_left (Nat.add_lt_add_left hvlt _) _)
            rw [Function.update_of_ne hne, hu2Mem]
            exact humemJ v hvlt
          · rw [Function.update_self, hu2Flag]
            by_cases hbfs : (bfsStepTable n adjBits prev).getD (i * n + v) false = true
            · have hex : ∃ w₀ < n, prev.getD (i * n + w₀) false = true ∧
                  (w₀ = v ∨ adjBits.getD (w₀ * n + v) false = true) :=
                (getD_bfsStepTable_iff adjBits prev hi hj).mp hbfs
              split_ifs; rfl
            · have hnex : ¬ ∃ w₀ < n, prev.getD (i * n + w₀) false = true ∧
                  (w₀ = v ∨ adjBits.getD (w₀ * n + v) false = true) := by
                rw [← getD_bfsStepTable_iff adjBits prev hi hj]; exact hbfs
              split_ifs; rfl
        · rw [RAMState.shiftPC_mem, RAMState.shiftPC_mem, hu3mem]
          have hlt_sq := idx_lt_sq hi hj
          have hne : 4 * (n * n) + (i * n + j) ≠ a := by
            rcases ha with h1 | h2
            · exact Nat.ne_of_gt (lt_of_lt_of_le h1 (Nat.le_add_right _ _))
            · have hlt5 : 4 * (n * n) + (i * n + j) < 5 * (n * n) := by
                rw [show 5 * (n * n) = 4 * (n * n) + n * n by ring]
                exact Nat.add_lt_add_left hlt_sq _
              exact Nat.ne_of_lt (lt_of_lt_of_le hlt5 h2)
          rw [Function.update_of_ne hne.symm, hu2Mem]
          exact humemOut a ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [u3, jpost, Function.update_of_ne hr.2.2.2.2.2.1,
            hu2Pres r (by simp [hr.1, hr.2.1, hr.2.2])]
    rcases forRange_exitsWithin (by decide : rJ ≠ rN) InvJ s hspc shh hsN hinvJ0 hstepJ
      (fun k u v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦
        ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
         by simp [h6], h7, h8, h9,
         fun r hr ↦ by
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
           simp [Function.update_of_ne hr.2.1, h10 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
      ⟨s', hex', _, hs'N, ⟨hs'I, hs'RowI, hs'N2, hs'Dist, hs'Next, hs'Zero, hs'memI,
        hs'memJ, hs'memOut, hs'pres⟩⟩
    dsimp only at hs'I hs'RowI hs'N2 hs'Dist hs'Next hs'Zero hs'memI hs'memJ hs'memOut hs'pres
    have hs'hh : s'.halted = false := by rcases hex' with ⟨_, _, _, _, _, h⟩; exact h
    let incRow := ([RAMInstr.add rRowI rRowI rN] : RAMProgram)
    let s'' := incRow.foldl (fun z instr ↦ instr.exec z) { s' with pc := 0 }
    have hinc : ExitsWithin incRow { s' with pc := 0 } s'' 1 :=
      exitsWithin_linear_list incRow (by decide) { s' with pc := 0 } rfl hs'hh
    refine ⟨s''.shiftPC (forRangeProg rJ rN bfsJBody).length,
      exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq hex' hinc), ?_, ?_, ?_⟩
    · simp [s'', incRow, RAMInstr.exec_add, hs'I]
    · simp [s'', incRow, RAMInstr.exec_add, hs'N]
    · dsimp only [InvI]
      have hs''mem : s''.mem = s'.mem := by simp [s'', incRow]
      refine ⟨by simp [s'', incRow, hs'RowI, hs'N]; ring,
        by simp [s'', incRow, hs'N2], by simp [s'', incRow, hs'Dist],
        by simp [s'', incRow, hs'Next], by simp [s'', incRow, hs'Zero],
        fun u₀ hu₀ v hv ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
      · rw [RAMState.shiftPC_mem, hs''mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu₀ with hult | rfl
        · exact hs'memI u₀ hult v hv
        · exact hs'memJ v hv
      · rw [RAMState.shiftPC_mem, hs''mem]
        exact hs'memOut a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [s'', incRow, Function.update_of_ne hr.2.2.2.1,
          hs'pres r (by simp [hr.1, hr.2.1, hr.2.2])]
  rcases forRange_exitsWithin (by decide : rI ≠ rN) InvI st1' rfl hh1 hrN1 hinvI0 hstepI
    (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], h6, h7,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.1, h8 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩) with
    ⟨st2, hex2, _, _, ⟨_, h2N2, h2Dist, h2Next, _, h2mem, h2memOut, h2pres⟩⟩
  dsimp only at h2N2 h2Dist h2Next h2mem h2memOut h2pres
  have h12 := exitsWithin_seq h1 hex2
  let st2' := { st2.shiftPC 1 with pc := 0 }
  have hh2 : st2'.halted = false := by rcases h12 with ⟨_, _, _, _, _, h⟩; exact h
  rcases copyMemBlock_exitsWithin rNextBase rDistBase (by decide) (by decide) n st2' rfl hh2
    (by simpa [st2'] using h2N2) (4 * (n * n)) (n * n)
    (by simpa [st2'] using h2Next) (by simpa [st2'] using h2Dist) (Or.inr (by omega)) with
    ⟨st3, hex3, h3mem, h3memOut, h3pres⟩
  refine ⟨st3.shiftPC _, exitsWithin_mono (by ring_nf; omega) (exitsWithin_seq h12 hex3),
    fun idx hidx ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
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
      · rw [two_mul] at h2'; exact Or.inr h2'
      · exact Or.inr (by rw [← two_mul]; exact le_trans (Nat.mul_le_mul_right (n * n)
          (show 2 ≤ 5 by decide)) h3'))]
    simp only [st2', RAMState.shiftPC_mem]
    exact h2memOut a (by
      rcases ha with h1' | ⟨_, h2'⟩ | h3'
      · exact Or.inl (lt_of_lt_of_le h1' (Nat.le_mul_of_pos_left _ (by decide)))
      · exact Or.inl h2'
      · exact Or.inr h3')
  · simp only [RAMState.shiftPC_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h3pres r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.1])]
    simp only [st2', RAMState.shiftPC_reg]
    exact h2pres r (by simp [hr.1, hr.2.1, hr.2.2])

/-- Compute `reachTable n adj m` into `rDistBase` where `reg rLimit = m ≤ n`. -/
def reachTableBlock : RAMProgram :=
  initDistZeroBlock.seq (forRangeProg rRound rLimit bfsStepBlock)

lemma reachTableBlock_def :
    reachTableBlock =
      initDistZeroBlock.seq (forRangeProg rRound rLimit bfsStepBlock) := by
  rfl

lemma reachTableBlock_exitsWithin (n m : ℕ) (hm : m ≤ n) (adjBits : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrDist : st.reg rDistBase = n * n) (hrNext : st.reg rNextBase = 4 * (n * n))
    (hrZero : st.reg rZero = 0) (hrLimit : st.reg rLimit = m)
    (hadj : MemTable st.mem 0 n adjBits) :
    ∃ st', ExitsWithin reachTableBlock st st'
        (14 * (n * n * n * n) + 18 * (n * n * n) + 18 * (n * n) + 13 * n + 5) ∧
      MemTable st'.mem (n * n) n (reachTable n adjBits m) ∧
      (∀ a, a < n * n ∨ (2 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
        st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound] →
        st'.reg r = st.reg r) := by
  rcases initDistZeroBlock_exitsWithin n st hpc hh hrN hrDist with
    ⟨st1, hex1, h1dist, h1out, h1pres⟩
  let st1' := { st1 with pc := 0 }
  have hh1 : st1'.halted = false := by rcases hex1 with ⟨_, _, _, _, _, h⟩; exact h
  have h1Limit : st1'.reg rLimit = m := by
    simpa [st1'] using (h1pres rLimit (by decide)).trans hrLimit
  let Inv : ℕ → RAMState → Prop := fun k s ↦
    s.reg rN = n ∧ s.reg rN2 = n * n ∧ s.reg rDistBase = n * n ∧
    s.reg rNextBase = 4 * (n * n) ∧ s.reg rZero = 0 ∧
    MemTable s.mem 0 n adjBits ∧
    MemTable s.mem (n * n) n (reachTable n adjBits k) ∧
    (∀ a, a < n * n ∨ (2 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
      s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound] → s.reg r = st.reg r)
  have hinv0 : Inv 0 { st1' with reg := Function.update st1'.reg rRound 0 } := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
    · simpa [st1', Function.update_of_ne] using (h1pres rN (by decide)).trans hrN
    · simpa [st1', Function.update_of_ne] using (h1pres rN2 (by decide)).trans hrN2
    · simpa [st1', Function.update_of_ne] using (h1pres rDistBase (by decide)).trans hrDist
    · simpa [st1', Function.update_of_ne] using (h1pres rNextBase (by decide)).trans hrNext
    · simpa [st1', Function.update_of_ne] using (h1pres rZero (by decide)).trans hrZero
    · exact memTable_congr hadj fun idx hidx ↦ by
        simpa [st1'] using h1out idx (Or.inl hidx)
    · simpa [st1', reachTable_def] using h1dist
    · intro a ha
      simpa [st1'] using
        h1out a (by rcases ha with h1' | ⟨h2', _⟩ | h3' <;> [left; right; right] <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [st1', Function.update_of_ne hr.2.2.2.2.2.2.2.2.2]
      exact h1pres r (by simp [hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1])
  have hstep : ∀ k < m, ∀ s, s.pc = 0 → s.halted = false →
      s.reg rRound = k → s.reg rLimit = m → Inv k s →
      ∃ s', ExitsWithin bfsStepBlock s s' (14 * (n * n * n) + 18 * (n * n) + 6 * n + 5) ∧
        s'.reg rRound = k ∧ s'.reg rLimit = m ∧ Inv (k + 1) { s' with pc := 0 } := by
    intro k hk s hspc shh hsRnd hsLim
      ⟨hsN, hsN2, hsDist, hsNext, hsZero, hsAdj, hsReach, hsOut, hsPres⟩
    rcases bfsStepBlock_exitsWithin n adjBits (reachTable n adjBits k) s hspc shh hsN hsN2
      hsDist hsNext hsZero hsAdj hsReach with ⟨s', hex', hs'dist, hs'out, hs'pres⟩
    refine ⟨s', hex', (hs'pres rRound (by decide)).trans hsRnd,
      (hs'pres rLimit (by decide)).trans hsLim, ?_⟩
    refine ⟨(hs'pres rN (by decide)).trans hsN, (hs'pres rN2 (by decide)).trans hsN2,
      (hs'pres rDistBase (by decide)).trans hsDist, (hs'pres rNextBase (by decide)).trans hsNext,
      (hs'pres rZero (by decide)).trans hsZero, ?_, ?_, ?_, fun r hr ↦ ?_⟩
    · exact memTable_congr hsAdj fun idx hidx ↦ by simpa using hs'out idx (Or.inl hidx)
    · simpa [reachTable_def, Function.iterate_succ_apply'] using hs'dist
    · intro a ha
      exact (hs'out a ha).trans (hsOut a ha)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hs'pres r (by simp [hr.1, hr.2.1, hr.2.2])]
      exact hsPres r (by simp [hr.1, hr.2.1, hr.2.2])
  rcases forRange_exitsWithin (by decide : rRound ≠ rLimit) Inv st1' rfl hh1 h1Limit hinv0 hstep
    (fun k s v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦
      ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], h6, h7, h8,
       fun r hr ↦ by
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp [Function.update_of_ne hr.2.2.2.2.2.2.2.2.2, h9 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩)
    with ⟨st2, hex2, _, _, ⟨_, _, _, _, _, _, h2reach, h2out, h2pres⟩⟩
  have hbound : (12 * (n * n) + 5 * n + 3) +
      (m * ((14 * (n * n * n) + 18 * (n * n) + 6 * n + 5) + 3) + 2) ≤
      14 * (n * n * n * n) + 18 * (n * n * n) + 18 * (n * n) + 13 * n + 5 := by
    have hmul : m * (14 * (n * n * n) + 18 * (n * n) + 6 * n + 8) ≤
        n * (14 * (n * n * n) + 18 * (n * n) + 6 * n + 8) :=
      Nat.mul_le_mul_right _ hm
    have hring : n * (14 * (n * n * n) + 18 * (n * n) + 6 * n + 8) =
        14 * (n * n * n * n) + 18 * (n * n * n) + 6 * (n * n) + 8 * n := by ring
    have h53 : 14 * (n * n * n) + 18 * (n * n) + 6 * n + 5 + 3 =
        14 * (n * n * n) + 18 * (n * n) + 6 * n + 8 := by omega
    rw [h53]
    omega
  refine ⟨st2.shiftPC _, exitsWithin_mono hbound (exitsWithin_seq hex1 hex2), ?_, ?_, ?_⟩
  · simpa [RAMState.shiftPC_mem] using h2reach
  · simpa [RAMState.shiftPC_mem] using h2out
  · simpa [RAMState.shiftPC_reg] using h2pres

/-- Connectivity decision block:
sets `reg rConnected := if isConnectedAdj n adjBits then 1 else 0`. -/
def isConnectedBlock : RAMProgram :=
  ifRegEqProg rN rZero [.loadConst rConnected 0]
    (RAMProgram.seq [.subConst rLimit rN 1]
      (reachTableBlock.seq
        (RAMProgram.seq [RAMInstr.loadConst rConnected 1]
          (forRangeProg rIdx rN2
            (RAMProgram.seq [.add rTmp1 rDistBase rIdx, .loadMem rTmp3 rTmp1]
              (ifRegEqProg rTmp3 rZero [.loadConst rConnected 0] []))))))

lemma isConnectedBlock_def :
    isConnectedBlock =
      ifRegEqProg rN rZero [.loadConst rConnected 0]
        (RAMProgram.seq [.subConst rLimit rN 1]
          (reachTableBlock.seq
            (RAMProgram.seq [RAMInstr.loadConst rConnected 1]
              (forRangeProg rIdx rN2
                (RAMProgram.seq [.add rTmp1 rDistBase rIdx, .loadMem rTmp3 rTmp1]
                  (ifRegEqProg rTmp3 rZero [.loadConst rConnected 0] [])))))) := by
  rfl

lemma isConnectedBlock_exitsWithin (n : ℕ) (adjBits : List Bool) (st : RAMState)
    (hpc : st.pc = 0) (hh : st.halted = false)
    (hrN : st.reg rN = n) (hrN2 : st.reg rN2 = n * n)
    (hrDist : st.reg rDistBase = n * n) (hrNext : st.reg rNextBase = 4 * (n * n))
    (hrZero : st.reg rZero = 0) (hadj : MemTable st.mem 0 n adjBits) :
    ∃ st', ExitsWithin isConnectedBlock st st'
        (14 * (n * n * n * n) + 18 * (n * n * n) + 27 * (n * n) + 13 * n + 13) ∧
      st'.reg rConnected = (if isConnectedAdj n adjBits then 1 else 0) ∧
      (∀ a, a < n * n ∨ (2 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
        st'.mem a = st.mem a) ∧
      (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound, rLimit, rConnected] →
        st'.reg r = st.reg r) := by
  let Pout : RAMState → Prop := fun s ↦
    s.reg rConnected = (if isConnectedAdj n adjBits then 1 else 0) ∧
    (∀ a, a < n * n ∨ (2 * (n * n) ≤ a ∧ a < 4 * (n * n)) ∨ 5 * (n * n) ≤ a →
      s.mem a = st.mem a) ∧
    (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound, rLimit, rConnected] →
      s.reg r = st.reg r)
  have hcond : ∃ st', ExitsWithin isConnectedBlock st st'
      ((14 * (n * n * n * n) + 18 * (n * n * n) + 27 * (n * n) + 13 * n + 11) + 2) ∧
      Pout { st' with pc := 0 } := by
    refine ifRegEq_exitsWithin hpc hh (fun heq0 ↦ ?_) (fun hne0 ↦ ?_)
    · have hn0 : n = 0 := by rw [← hrN, ← hrZero, heq0]
      have hconnf : isConnectedAdj n adjBits = false := by subst hn0; simp [isConnectedAdj_def]
      let st1 := (RAMInstr.loadConst rConnected 0).exec st
      refine ⟨st1, exitsWithin_mono (by omega) (exitsWithin_instr _ st hpc hh
        ⟨by simp [RAMInstr.exec_loadConst, hpc], by simp [RAMInstr.exec_loadConst, hh]⟩), ?_⟩
      simp only [Pout, st1, RAMInstr.exec_loadConst, Function.update_self, hconnf,
        Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨fun _ _ ↦ trivial, fun r hr ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.2 _ _
    · have hnpos : 0 < n := Nat.pos_of_ne_zero (by rw [← hrN, ← hrZero]; exact hne0)
      let st1 := (RAMInstr.subConst rLimit rN 1).exec st
      have hex1 : ExitsWithin [.subConst rLimit rN 1] st st1 1 :=
        exitsWithin_instr (.subConst rLimit rN 1) st hpc hh
          ⟨by simp [RAMInstr.exec_subConst, hpc], by simp [RAMInstr.exec_subConst, hh]⟩
      let st1' := { st1 with pc := 0 }
      have hh1 : st1'.halted = false := by simp [st1', st1, RAMInstr.exec_subConst, hh]
      have hst1'_N2 : st1'.reg rN2 = n * n := by
        simp [st1', st1, RAMInstr.exec_subConst, hrN2]
      have hst1'_Dist : st1'.reg rDistBase = n * n := by
        simp [st1', st1, RAMInstr.exec_subConst, hrDist]
      have hst1'_Zero : st1'.reg rZero = 0 := by
        simp [st1', st1, RAMInstr.exec_subConst, hrZero]
      rcases reachTableBlock_exitsWithin n (n - 1) (Nat.sub_le n 1) adjBits st1' rfl hh1
        (by simp [st1', st1, RAMInstr.exec_subConst, hrN])
        hst1'_N2 hst1'_Dist
        (by simp [st1', st1, RAMInstr.exec_subConst, hrNext])
        hst1'_Zero
        (by simp [st1', st1, RAMInstr.exec_subConst, hrN])
        (by simpa [st1', st1, RAMInstr.exec_subConst] using hadj) with
        ⟨st2, hex2, h2reach, h2out, h2pres⟩
      let st2' := { st2 with pc := 0 }
      have hh2 : st2'.halted = false := by rcases hex2 with ⟨_, _, _, _, _, h⟩; exact h
      let st3 := (RAMInstr.loadConst rConnected 1).exec st2'
      have hex3 : ExitsWithin [.loadConst rConnected 1] st2' st3 1 :=
        exitsWithin_instr (.loadConst rConnected 1) st2' rfl hh2
          ⟨by simp [RAMInstr.exec_loadConst, st2'], by simp [RAMInstr.exec_loadConst, hh2]⟩
      let st3' := { st3 with pc := 0 }
      have hh3 : st3'.halted = false := by simp [st3', st3, RAMInstr.exec_loadConst, hh2]
      have h3N2 : st3'.reg rN2 = n * n := by
        simpa [st3', st3, RAMInstr.exec_loadConst, Function.update_of_ne, st2'] using
          (h2pres rN2 (by decide)).trans hst1'_N2
      let loopBody : RAMProgram :=
        RAMProgram.seq [.add rTmp1 rDistBase rIdx, .loadMem rTmp3 rTmp1]
          (ifRegEqProg rTmp3 rZero [.loadConst rConnected 0] [])
      let InvScan : ℕ → RAMState → Prop := fun k s ↦
        s.reg rDistBase = n * n ∧ s.reg rZero = 0 ∧ s.mem = st3'.mem ∧
        s.reg rConnected = (if ∀ idx < k, (reachTable n adjBits (n - 1)).getD idx false = true
          then 1 else 0) ∧
        (∀ r, r ∉ [rI, rJ, rW, rRowI, rIdx, rTmp1, rTmp2, rTmp3, rFlag, rRound, rLimit,
            rConnected] →
          s.reg r = st.reg r)
      have hinvS0 : InvScan 0 { st3' with reg := Function.update st3'.reg rIdx 0 } := by
        refine ⟨?_, ?_, rfl, ?_, fun r hr ↦ ?_⟩
        · simpa [st3', st3, RAMInstr.exec_loadConst, Function.update_of_ne, st2'] using
            (h2pres rDistBase (by decide)).trans hst1'_Dist
        · simpa [st3', st3, RAMInstr.exec_loadConst, Function.update_of_ne, st2'] using
            (h2pres rZero (by decide)).trans hst1'_Zero
        · simp [st3', st3, RAMInstr.exec_loadConst]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp only [st3', st3, RAMInstr.exec_loadConst, Function.update_of_ne hr.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.2]
          exact (h2pres r (by simp [hr.1, hr.2.1, hr.2.2])).trans (by
            simp [st1', st1, RAMInstr.exec_subConst,
              Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.1])
      have hstepS : ∀ k < n * n, ∀ s, s.pc = 0 → s.halted = false →
          s.reg rIdx = k → s.reg rN2 = n * n → InvScan k s →
          ∃ s', ExitsWithin loopBody s s' 5 ∧
            s'.reg rIdx = k ∧ s'.reg rN2 = n * n ∧ InvScan (k + 1) { s' with pc := 0 } := by
        intro k hk s hspc shh hsIdx hsN2 ⟨hsDist, hsZero, hsMem, hsConn, hsPres⟩
        let pre : RAMProgram := [.add rTmp1 rDistBase rIdx, .loadMem rTmp3 rTmp1]
        let s1 := pre.foldl (fun z i ↦ i.exec z) s
        have hpre : ExitsWithin pre s s1 2 :=
          exitsWithin_linear_list pre (by decide) s hspc shh
        let s1' := { s1 with pc := 0 }
        have hs1hh : s1'.halted = false := by
          simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem, shh]
        have hkreach : s1'.mem (n * n + k) =
            if (reachTable n adjBits (n - 1)).getD k false then 1 else 0 := by
          have := h2reach k hk
          simpa [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem, hsMem, st3', st3,
            RAMInstr.exec_loadConst, st2'] using this
        let Pscan : RAMState → Prop := fun s2 ↦
          s2.reg rIdx = k ∧ s2.reg rN2 = n * n ∧ InvScan (k + 1) s2
        have hcondS : ∃ s2, ExitsWithin (ifRegEqProg rTmp3 rZero [.loadConst rConnected 0] [])
            s1' s2 3 ∧ Pscan { s2 with pc := 0 } := by
          refine ifRegEq_exitsWithin rfl hs1hh (fun heq ↦ ?_) (fun hne ↦ ?_)
          · have hfalse : (reachTable n adjBits (n - 1)).getD k false = false := by
              have hv : s1'.reg rTmp3 =
                  if (reachTable n adjBits (n - 1)).getD k false then 1 else 0 := by
                simpa [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem, hsDist, hsIdx]
                  using hkreach
              have hzr : s1'.reg rZero = 0 := by
                simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                  Function.update_of_ne, hsZero]
              rw [hzr] at heq
              cases hb : (reachTable n adjBits (n - 1)).getD k false with
              | false => rfl
              | true => rw [hb] at hv; simp [hv] at heq
            have hnotAll : ¬ ∀ idx < k + 1, (reachTable n adjBits (n - 1)).getD idx false = true :=
              fun h ↦ by
                have := h k (Nat.lt_succ_self k)
                rw [hfalse] at this
                cases this
            let s2 := (RAMInstr.loadConst rConnected 0).exec s1'
            refine ⟨s2, exitsWithin_mono (by decide) (exitsWithin_instr _ s1' rfl hs1hh
              ⟨by simp [RAMInstr.exec_loadConst, s1'], by simp [RAMInstr.exec_loadConst, hs1hh]⟩),
              ?_, ?_, ?_⟩
            · simp [s2, s1', s1, pre, RAMInstr.exec_loadConst, RAMInstr.exec_add,
                RAMInstr.exec_loadMem, Function.update_of_ne, hsIdx]
            · simp [s2, s1', s1, pre, RAMInstr.exec_loadConst, RAMInstr.exec_add,
                RAMInstr.exec_loadMem, Function.update_of_ne, hsN2]
            · refine ⟨by simp [s2, s1', s1, pre, RAMInstr.exec_loadConst, RAMInstr.exec_add,
                  RAMInstr.exec_loadMem, Function.update_of_ne, hsDist],
                by simp [s2, s1', s1, pre, RAMInstr.exec_loadConst, RAMInstr.exec_add,
                  RAMInstr.exec_loadMem, Function.update_of_ne, hsZero],
                by simp [s2, s1', s1, pre, RAMInstr.exec_loadConst, RAMInstr.exec_add,
                  RAMInstr.exec_loadMem, hsMem],
                by simp only [s2, RAMInstr.exec_loadConst, Function.update_self, hnotAll,
                  ↓reduceIte], fun r hr ↦ ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              simp only [s2, s1', s1, pre, List.foldl_cons, List.foldl_nil, RAMInstr.exec_loadConst,
                RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne hr.2.2.2.2.2.2.2.2.2.2.2,
                Function.update_of_ne hr.2.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1]
              exact hsPres r (by simp [hr.1, hr.2.1, hr.2.2])
          · have htrue : (reachTable n adjBits (n - 1)).getD k false = true := by
              have hv : s1'.reg rTmp3 =
                  if (reachTable n adjBits (n - 1)).getD k false then 1 else 0 := by
                simpa [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem, hsDist, hsIdx]
                  using hkreach
              have hzr : s1'.reg rZero = 0 := by
                simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                  Function.update_of_ne, hsZero]
              rw [hzr] at hne
              cases hb : (reachTable n adjBits (n - 1)).getD k false with
              | false => rw [hb] at hv; simp [hv] at hne
              | true => rfl
            have heqAll : (∀ idx < k + 1, (reachTable n adjBits (n - 1)).getD idx false = true) ↔
                (∀ idx < k, (reachTable n adjBits (n - 1)).getD idx false = true) :=
              ⟨fun h idx hi ↦ h idx (Nat.lt_succ_of_lt hi),
               fun h idx hi ↦ by
                 rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                 · exact h idx hlt
                 · exact htrue⟩
            refine ⟨s1', exitsWithin_mono (by decide) (exitsWithin_nil s1' rfl hs1hh), ?_, ?_, ?_⟩
            · simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne, hsIdx]
            · simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne, hsN2]
            · refine ⟨by simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                  Function.update_of_ne, hsDist],
                by simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem,
                  Function.update_of_ne, hsZero],
                by simp [s1', s1, pre, RAMInstr.exec_add, RAMInstr.exec_loadMem, hsMem],
                (by rw [show s1'.reg rConnected = s.reg rConnected by simp [s1', s1, pre],
                      hsConn]
                    exact if_congr heqAll.symm rfl rfl),
                fun r hr ↦ ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              simp only [s1', s1, pre, List.foldl_cons, List.foldl_nil,
                RAMInstr.exec_add, RAMInstr.exec_loadMem,
                Function.update_of_ne hr.2.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1]
              exact hsPres r (by simp [hr.1, hr.2.1, hr.2.2])
        rcases hcondS with ⟨s2, hs2ex, hs2idx, hs2N2, hs2inv⟩
        exact ⟨s2.shiftPC pre.length, exitsWithin_seq hpre hs2ex,
          by simpa [RAMState.shiftPC_reg] using hs2idx,
          by simpa [RAMState.shiftPC_reg] using hs2N2,
          by simpa [shiftPC_with_pc_zero] using hs2inv⟩
      rcases forRange_exitsWithin (by decide : rIdx ≠ rN2) InvScan st3' rfl hh3 h3N2 hinvS0 hstepS
        (fun k s v ⟨h1, h2, h3, h4, h5⟩ ↦
          ⟨by simp [h1], by simp [h2], h3, by simp [h4],
           fun r hr ↦ by
             simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
             simp [Function.update_of_ne hr.2.2.2.2.1, h5 r (by simp [hr.1, hr.2.1, hr.2.2])]⟩)
        with ⟨st4, hex4, _, _, ⟨_, _, h4mem, h4conn, h4pres⟩⟩
      dsimp only at h4mem h4conn h4pres
      have h34 := exitsWithin_seq hex3 hex4
      have h234 := exitsWithin_seq hex2 h34
      have h1234 := exitsWithin_seq hex1 h234
      refine ⟨_, exitsWithin_mono (by ring_nf; omega) h1234, ?_, ?_, ?_⟩
      · simp only [RAMState.shiftPC_reg, h4conn, isConnectedAdj_eq_true_iff, hnpos, true_and]
      · intro a ha
        simp only [RAMState.shiftPC_mem]
        rw [h4mem]
        simpa [st3', st3, RAMInstr.exec_loadConst, st2'] using
          (h2out a ha).trans (by simp [st1', st1, RAMInstr.exec_subConst])
      · simpa [RAMState.shiftPC_reg] using h4pres
  rcases hcond with ⟨st', hex', hp1, hp2, hp3⟩
  exact ⟨st', hex', hp1, hp2, hp3⟩

end BFSAndConnectivity

end Papers.arxiv_2502_10136
