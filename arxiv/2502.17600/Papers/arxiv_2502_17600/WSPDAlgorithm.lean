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

public import Papers.arxiv_2502_17600.WSPDAlgorithmPairs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Callahan–Kosaraju `O(n log n + s^d n)` Real-RAM WSPD Algorithm (`arXiv:2502.17600`)

This module composes Stages 1–3 (`wspdSortAllCoordsCode`, `wspdBuildTreeCode`, `wspdFindPairsCode`)
into the complete compiled Real-RAM program `wspdComputeProg` and proves Lemma `callahan`
(`main.tex:440-442`): for every fixed dimension `d ≥ 1`, every finite set `S` of `n` points in
`ℝ^d`, and every separation ratio `s > 1`, `wspdComputeProg` computes a well-separated pair
decomposition `W` of `S` with separation ratio `s` and `O_d(s^d * n)` pairs in
`O_d(n * log(n + 2) + s^d * n + 1)` Real-RAM steps.

## Main definitions

- `wspdSetupAddrsCode`: computes all 15 disjoint Real-RAM buffer base addresses from `(n, d)`.
- `wspdComputeCode`, `wspdComputeProg`: structured and compiled flat Real-RAM WSPD program.

## Main results

- `lemma_callahan`: Lemma `callahan` (`main.tex:440-442`) on the compiled Real RAM.
- `exists_nondegenerate_callahan_r2`: joint non-degenerate satisfiability witness in `ℝ^2`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Memory-layout initialization and full WSPD program -/

/-- First half of buffer-address initialization (`rwDN` through `rwSubCur`). -/
@[expose] def wspdSetupAddrsPart1 : RCode rWSPD :=
  .seq (rNatMul rwDN rwD rwN)
  (.seq (rCopy rwOrd rwDN)
  (.seq (rNatAdd rwOrdNext rwOrd rwDN)
  (.seq (rNatAdd rwPrev rwOrdNext rwDN)
  (.seq (rNatAdd rwNext rwPrev rwDN)
  (.seq (rNatAdd rwHead rwNext rwDN)
  (.seq (rNatAdd rwTail rwHead rwD)
  (.seq (rNatAdd rwSmallBuf rwTail rwD)
  (.seq (rNatAdd rwPtBkt rwSmallBuf rwN)
  (.seq (rNatAdd rwBktArr rwPtBkt rwN)
  (.seq (rConstNat rtTmp 4)
  (.seq (rNatMul rtAddr rwN rtTmp)
        (rNatAdd rwSubCur rwBktArr rtAddr))))))))))))

/-- Second half of buffer-address initialization (`rwSubNext` through `rwOutPairs`). -/
@[expose] def wspdSetupAddrsPart2 : RCode rWSPD :=
  .seq (rConstNat rtTmp 3)
  (.seq (rNatMul rtAddr rwN rtTmp)
  (.seq (rNatAdd rwSubNext rwSubCur rtAddr)
  (.seq (rNatAdd rwTreeNode rwSubNext rtAddr)
  (.seq (rConstNat rtTmp 8)
  (.seq (rNatMul rtAddr rwN rtTmp)
  (.seq (rNatAdd rwTreeCtr rwTreeNode rtAddr)
  (.seq (rNatAdd rtAddr rwDN rwDN)
  (.seq (rNatAdd rwStack rwTreeCtr rtAddr)
  (.seq (rConstNat rtTmp 4)
  (.seq (rNatMul rtAddr rwN rtTmp)
  (.seq (rNatAdd rwOutPairs rwStack rtAddr)
  (.seq (rConstNat rtTmp 8)
        (rNatAdd rwOutPairs rwOutPairs rtTmp)))))))))))))

/-- Compute all 15 disjoint internal buffer base addresses from `(rwN, rwD)` in 27 steps. -/
@[expose] def wspdSetupAddrsCode : RCode rWSPD :=
  .seq wspdSetupAddrsPart1 wspdSetupAddrsPart2

/-- Complete structured Real-RAM Callahan–Kosaraju WSPD program (`main.tex:440-442`). -/
@[expose] def wspdComputeCode : RCode rWSPD :=
  .seq wspdSetupAddrsCode
  (.seq (rConstNat rtTmp 2)
        (.branch (tNatLt rwN rtTmp)
          (rConstNat rwOutCnt 0)
          (.seq wspdSortAllCoordsCode
          (.seq wspdBuildTreeCode
                wspdFindPairsCode))))

/-- Compiled flat `Cslib.GenericRAM.Program` for Lemma `callahan`, halting with `rwOutCnt`. -/
noncomputable def wspdComputeProg : Cslib.GenericRAM.Program realRAM rWSPD :=
  compileRCode wspdComputeCode rwOutCnt

/-! ### Part 2: Setup execution and analytic/combinatorial bridge lemmas -/

private theorem exec_wspdSetupAddrsCode {d n : ℕ} {s : ℝ} {x : RData rWSPD}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d) (hS : x.regs rwS = .inr s) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdSetupAddrsCode x y 27 ∧
      y.regs rwN = .inl n ∧ y.regs rwD = .inl d ∧ y.regs rwS = .inr s ∧
      y.regs rwDN = .inl (d * n) ∧
      y.regs rwOrd = .inl (d * n) ∧
      y.regs rwOrdNext = .inl (2 * d * n) ∧
      y.regs rwPrev = .inl (3 * d * n) ∧
      y.regs rwNext = .inl (4 * d * n) ∧
      y.regs rwHead = .inl (5 * d * n) ∧
      y.regs rwTail = .inl (5 * d * n + d) ∧
      y.regs rwSmallBuf = .inl (5 * d * n + 2 * d) ∧
      y.regs rwPtBkt = .inl (5 * d * n + 2 * d + n) ∧
      y.regs rwBktArr = .inl (5 * d * n + 2 * d + 2 * n) ∧
      y.regs rwSubCur = .inl (5 * d * n + 2 * d + 6 * n) ∧
      y.regs rwSubNext = .inl (5 * d * n + 2 * d + 9 * n) ∧
      y.regs rwTreeNode = .inl (5 * d * n + 2 * d + 12 * n) ∧
      y.regs rwTreeCtr = .inl (5 * d * n + 2 * d + 20 * n) ∧
      y.regs rwStack = .inl (7 * d * n + 2 * d + 20 * n) ∧
      y.regs rwOutPairs = .inl (7 * d * n + 2 * d + 24 * n + 8) ∧
      y.mem = x.mem := by
  have h4n : n * 4 = 4 * n := Nat.mul_comm _ _
  have h3n : n * 3 = 3 * n := Nat.mul_comm _ _
  have h8n : n * 8 = 8 * n := Nat.mul_comm _ _
  -- Part 1 (13 steps).
  let a1 := x.set rwDN (.inl (d * n))
  let a2 := a1.set rwOrd (.inl (d * n))
  let a3 := a2.set rwOrdNext (.inl (2 * d * n))
  let a4 := a3.set rwPrev (.inl (3 * d * n))
  let a5 := a4.set rwNext (.inl (4 * d * n))
  let a6 := a5.set rwHead (.inl (5 * d * n))
  let a7 := a6.set rwTail (.inl (5 * d * n + d))
  let a8 := a7.set rwSmallBuf (.inl (5 * d * n + 2 * d))
  let a9 := a8.set rwPtBkt (.inl (5 * d * n + 2 * d + n))
  let a10 := a9.set rwBktArr (.inl (5 * d * n + 2 * d + 2 * n))
  let a11 := a10.set rtTmp (.inl 4)
  let a12 := a11.set rtAddr (.inl (4 * n))
  let a13 := a12.set rwSubCur (.inl (5 * d * n + 2 * d + 6 * n))
  have e1 := exec_rNatMul (d := rwDN) hD hN
  have e2 : RExecWithin rWSPD (rCopy rwOrd rwDN) a1 a2 1 := by
    simpa [a2, a1, rdata_set_regs_self] using exec_rCopy rwOrd rwDN a1
  have e3 : RExecWithin rWSPD (rNatAdd rwOrdNext rwOrd rwDN) a2 a3 1 := by
    have hdn : a2.regs rwDN = .inl (d * n) := by
      dsimp [a2]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    have heq : d * n + d * n = 2 * d * n := by ring
    simpa [a3, heq] using exec_rNatAdd (d := rwOrdNext) (rdata_set_regs_self _ _ _) hdn
  have e4 : RExecWithin rWSPD (rNatAdd rwPrev rwOrdNext rwDN) a3 a4 1 := by
    have hdn : a3.regs rwDN = .inl (d * n) := by
      dsimp [a3, a2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 2 * d * n + d * n = 3 * d * n := by ring
    simpa [a4, heq] using exec_rNatAdd (d := rwPrev) (rdata_set_regs_self _ _ _) hdn
  have e5 : RExecWithin rWSPD (rNatAdd rwNext rwPrev rwDN) a4 a5 1 := by
    have hdn : a4.regs rwDN = .inl (d * n) := by
      dsimp [a4, a3, a2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 3 * d * n + d * n = 4 * d * n := by ring
    simpa [a5, heq] using exec_rNatAdd (d := rwNext) (rdata_set_regs_self _ _ _) hdn
  have e6 : RExecWithin rWSPD (rNatAdd rwHead rwNext rwDN) a5 a6 1 := by
    have hdn : a5.regs rwDN = .inl (d * n) := by
      dsimp [a5, a4, a3, a2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 4 * d * n + d * n = 5 * d * n := by ring
    simpa [a6, heq] using exec_rNatAdd (d := rwHead) (rdata_set_regs_self _ _ _) hdn
  have e7 : RExecWithin rWSPD (rNatAdd rwTail rwHead rwD) a6 a7 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _)
      (by dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hD)
  have e8 : RExecWithin rWSPD (rNatAdd rwSmallBuf rwTail rwD) a7 a8 1 := by
    have hd7 : a7.regs rwD = .inl d := by
      dsimp [a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hD
    have heq : 5 * d * n + d + d = 5 * d * n + 2 * d := by ring
    simpa [a8, heq] using exec_rNatAdd (d := rwSmallBuf) (rdata_set_regs_self _ _ _) hd7
  have e9 : RExecWithin rWSPD (rNatAdd rwPtBkt rwSmallBuf rwN) a8 a9 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _)
      (by dsimp [a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hN)
  have e10 : RExecWithin rWSPD (rNatAdd rwBktArr rwPtBkt rwN) a9 a10 1 := by
    have hn9 : a9.regs rwN = .inl n := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hN
    have heq : 5 * d * n + 2 * d + n + n = 5 * d * n + 2 * d + 2 * n := by ring
    simpa [a10, heq] using exec_rNatAdd (d := rwBktArr) (rdata_set_regs_self _ _ _) hn9
  have e11 := exec_rConstNat rtTmp 4 a10
  have e12 : RExecWithin rWSPD (rNatMul rtAddr rwN rtTmp) a11 a12 1 := by
    have hn11 : a11.regs rwN = .inl n := by
      dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hN
    simpa [a12, h4n] using exec_rNatMul (d := rtAddr) hn11 (rdata_set_regs_self _ _ _)
  have e13 : RExecWithin rWSPD (rNatAdd rwSubCur rwBktArr rtAddr) a12 a13 1 := by
    have hb12 : a12.regs rwBktArr = .inl (5 * d * n + 2 * d + 2 * n) := by
      dsimp [a12, a11]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 5 * d * n + 2 * d + 2 * n + 4 * n = 5 * d * n + 2 * d + 6 * n := by ring
    simpa [a13, heq] using exec_rNatAdd (d := rwSubCur) hb12 (rdata_set_regs_self _ _ _)
  have ePart1 : RExecWithin rWSPD wspdSetupAddrsPart1 x a13 13 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq (e12.seq e13)))))))))))
  have ha13N : a13.regs rwN = .inl n := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hN
  have ha13D : a13.regs rwD = .inl d := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hD
  have ha13S : a13.regs rwS = .inr s := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hS
  have ha13DN : a13.regs rwDN = .inl (d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13Ord : a13.regs rwOrd = .inl (d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13OrdN : a13.regs rwOrdNext = .inl (2 * d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13Prev : a13.regs rwPrev = .inl (3 * d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13Next : a13.regs rwNext = .inl (4 * d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7, a6]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13Head : a13.regs rwHead = .inl (5 * d * n) := by
    dsimp [a13, a12, a11, a10, a9, a8, a7]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13Tail : a13.regs rwTail = .inl (5 * d * n + d) := by
    dsimp [a13, a12, a11, a10, a9, a8]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13SB : a13.regs rwSmallBuf = .inl (5 * d * n + 2 * d) := by
    dsimp [a13, a12, a11, a10, a9]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13PB : a13.regs rwPtBkt = .inl (5 * d * n + 2 * d + n) := by
    dsimp [a13, a12, a11, a10]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13BA : a13.regs rwBktArr = .inl (5 * d * n + 2 * d + 2 * n) := by
    dsimp [a13, a12, a11]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha13SC : a13.regs rwSubCur = .inl (5 * d * n + 2 * d + 6 * n) := rdata_set_regs_self _ _ _
  have ha13Mem : a13.mem = x.mem := rfl
  clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  -- Part 2 (14 steps).
  let b1 := a13.set rtTmp (.inl 3)
  let b2 := b1.set rtAddr (.inl (3 * n))
  let b3 := b2.set rwSubNext (.inl (5 * d * n + 2 * d + 9 * n))
  let b4 := b3.set rwTreeNode (.inl (5 * d * n + 2 * d + 12 * n))
  let b5 := b4.set rtTmp (.inl 8)
  let b6 := b5.set rtAddr (.inl (8 * n))
  let b7 := b6.set rwTreeCtr (.inl (5 * d * n + 2 * d + 20 * n))
  let b8 := b7.set rtAddr (.inl (2 * d * n))
  let b9 := b8.set rwStack (.inl (7 * d * n + 2 * d + 20 * n))
  let b10 := b9.set rtTmp (.inl 4)
  let b11 := b10.set rtAddr (.inl (4 * n))
  let b12 := b11.set rwOutPairs (.inl (7 * d * n + 2 * d + 24 * n))
  let b13 := b12.set rtTmp (.inl 8)
  let b14 := b13.set rwOutPairs (.inl (7 * d * n + 2 * d + 24 * n + 8))
  have f1 := exec_rConstNat rtTmp 3 a13
  have f2 : RExecWithin rWSPD (rNatMul rtAddr rwN rtTmp) b1 b2 1 := by
    have hn1 : b1.regs rwN = .inl n := by
      dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha13N]
    simpa [b2, h3n] using exec_rNatMul (d := rtAddr) hn1 (rdata_set_regs_self _ _ _)
  have f3 : RExecWithin rWSPD (rNatAdd rwSubNext rwSubCur rtAddr) b2 b3 1 := by
    have hsc2 : b2.regs rwSubCur = .inl (5 * d * n + 2 * d + 6 * n) := by
      dsimp [b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact ha13SC
    have heq : 5 * d * n + 2 * d + 6 * n + 3 * n = 5 * d * n + 2 * d + 9 * n := by ring
    simpa [b3, heq] using exec_rNatAdd (d := rwSubNext) hsc2 (rdata_set_regs_self _ _ _)
  have f4 : RExecWithin rWSPD (rNatAdd rwTreeNode rwSubNext rtAddr) b3 b4 1 := by
    have ha3 : b3.regs rtAddr = .inl (3 * n) := by
      dsimp [b3]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    have heq : 5 * d * n + 2 * d + 9 * n + 3 * n = 5 * d * n + 2 * d + 12 * n := by ring
    simpa [b4, heq] using exec_rNatAdd (d := rwTreeNode) (rdata_set_regs_self _ _ _) ha3
  have f5 := exec_rConstNat rtTmp 8 b4
  have f6 : RExecWithin rWSPD (rNatMul rtAddr rwN rtTmp) b5 b6 1 := by
    have hn5 : b5.regs rwN = .inl n := by
      dsimp [b5, b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact ha13N
    simpa [b6, h8n] using exec_rNatMul (d := rtAddr) hn5 (rdata_set_regs_self _ _ _)
  have f7 : RExecWithin rWSPD (rNatAdd rwTreeCtr rwTreeNode rtAddr) b6 b7 1 := by
    have htn6 : b6.regs rwTreeNode = .inl (5 * d * n + 2 * d + 12 * n) := by
      dsimp [b6, b5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 5 * d * n + 2 * d + 12 * n + 8 * n = 5 * d * n + 2 * d + 20 * n := by ring
    simpa [b7, heq] using exec_rNatAdd (d := rwTreeCtr) htn6 (rdata_set_regs_self _ _ _)
  have f8 : RExecWithin rWSPD (rNatAdd rtAddr rwDN rwDN) b7 b8 1 := by
    have hdn7 : b7.regs rwDN = .inl (d * n) := by
      dsimp [b7, b6, b5, b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact ha13DN
    have heq : d * n + d * n = 2 * d * n := by ring
    simpa [b8, heq] using exec_rNatAdd (d := rtAddr) hdn7 hdn7
  have f9 : RExecWithin rWSPD (rNatAdd rwStack rwTreeCtr rtAddr) b8 b9 1 := by
    have htc8 : b8.regs rwTreeCtr = .inl (5 * d * n + 2 * d + 20 * n) := by
      dsimp [b8]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    have heq : 5 * d * n + 2 * d + 20 * n + 2 * d * n = 7 * d * n + 2 * d + 20 * n := by ring
    simpa [b9, heq] using exec_rNatAdd (d := rwStack) htc8 (rdata_set_regs_self _ _ _)
  have f10 := exec_rConstNat rtTmp 4 b9
  have f11 : RExecWithin rWSPD (rNatMul rtAddr rwN rtTmp) b10 b11 1 := by
    have hn10 : b10.regs rwN = .inl n := by
      dsimp [b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact ha13N
    simpa [b11, h4n] using exec_rNatMul (d := rtAddr) hn10 (rdata_set_regs_self _ _ _)
  have f12 : RExecWithin rWSPD (rNatAdd rwOutPairs rwStack rtAddr) b11 b12 1 := by
    have hstk11 : b11.regs rwStack = .inl (7 * d * n + 2 * d + 20 * n) := by
      dsimp [b11, b10]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have heq : 7 * d * n + 2 * d + 20 * n + 4 * n = 7 * d * n + 2 * d + 24 * n := by ring
    simpa [b12, heq] using exec_rNatAdd (d := rwOutPairs) hstk11 (rdata_set_regs_self _ _ _)
  have f13 := exec_rConstNat rtTmp 8 b12
  have f14 : RExecWithin rWSPD (rNatAdd rwOutPairs rwOutPairs rtTmp) b13 b14 1 :=
    exec_rNatAdd
      (by dsimp [b13]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _)
      (rdata_set_regs_self _ _ _)
  have ePart2 : RExecWithin rWSPD wspdSetupAddrsPart2 a13 b14 14 :=
    f1.seq (f2.seq (f3.seq (f4.seq (f5.seq (f6.seq (f7.seq (f8.seq (f9.seq (f10.seq
      (f11.seq (f12.seq (f13.seq f14))))))))))))
  refine ⟨b14, (ePart1.seq ePart2).mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha13Mem⟩
  all_goals
    first
      | exact rdata_set_regs_self _ _ _
      | (dsimp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
         repeat rw [rdata_set_regs_of_ne _ (by decide)]
         first
           | exact ha13N | exact ha13D | exact ha13S | exact ha13DN | exact ha13Ord
           | exact ha13OrdN | exact ha13Prev | exact ha13Next | exact ha13Head | exact ha13Tail
           | exact ha13SB | exact ha13PB | exact ha13BA | exact ha13SC
           | exact rdata_set_regs_self _ _ _)

private theorem idxPtsSet_range_eq_toFinset {d : ℕ} (pts : List (Point d)) :
    idxPtsSet pts (List.range pts.length) = pts.toFinset := by
  classical
  ext q
  rw [mem_idxPtsSet_iff (fun p hp ↦ List.mem_range.mp hp), List.mem_toFinset,
    List.mem_iff_getElem]
  constructor
  · rintro ⟨i, _, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.mpr hi, hi, rfl⟩

private theorem nat_log2_le_two_real_log (n : ℕ) :
    (Nat.log 2 (n + 2) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 (n + 2))]

private theorem one_le_real_log_add_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 ≤ (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private theorem perm_flatMap {α β : Type*} (f : α → List β) {L₁ L₂ : List α}
    (h : List.Perm L₁ L₂) : List.Perm (L₁.flatMap f) (L₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simpa [List.flatMap_cons] using ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### Part 3: Lemma `callahan` (`main.tex:440-442`) and non-degenerate witness -/

/-- **Lemma `callahan` (Callahan and Kosaraju, `main.tex:440-442`)**:
For every fixed dimension `d ≥ 1`, there exist constants `C_pairs, C_time > 0` (depending only on
`d`) such that for every duplicate-free list `pts` of `n` points in `ℝ^d` and every separation
ratio `s > 1`, the compiled Real-RAM program `wspdComputeProg` computes a well-separated pair
decomposition `W` of `pts.toFinset` with separation ratio `s` and at most `C_pairs * s^d * n`
pairs in at most `C_time * (n * log(n + 2) + s^d * n + 1)` Real-RAM steps, outputting the
finalized fair split tree in `(rwTreeNode, rwTreeCtr)` and the well-separated node-index pairs
in `rwOutPairs`. -/
theorem lemma_callahan (d : ℕ) (hd : 0 < d) :
    ∃ C_pairs C_time : ℝ, 0 < C_pairs ∧ 0 < C_time ∧
      ∀ (pts : List (Point d)), pts.Nodup →
      ∀ (s : ℝ), 1 < s →
      ∀ (x₀ : RData rWSPD),
        x₀.regs rwN = .inl pts.length →
        x₀.regs rwD = .inl d →
        x₀.regs rwS = .inr s →
        WSPDPtsAt x₀.mem 0 pts →
        ∃ (y : RData rWSPD) (steps : ℕ) (W : WSPD pts.toFinset s)
          (subTree : ℕ → SplitTree d) (treeNodeBase treeCtrBase outPairsBase : ℕ),
          Cslib.GenericRAM.Runs () wspdComputeProg ⟨0, x₀⟩ ⟨wspdComputeCode.size, y⟩ steps ∧
          Cslib.GenericRAM.Executes () wspdComputeProg ⟨0, x₀⟩ (.inl W.pairs.length) (steps + 1) ∧
          y.regs rwTreeNode = .inl treeNodeBase ∧
          y.regs rwTreeCtr = .inl treeCtrBase ∧
          y.regs rwOutPairs = .inl outPairsBase ∧
          (2 ≤ pts.length →
            WSPDTreeMemAt hd y.mem treeNodeBase treeCtrBase (2 * pts.length - 1) subTree ∧
            ∀ (k : ℕ) (hk : k < W.pairs.length),
              ∃ u v : ℕ, u < 2 * pts.length - 1 ∧ v < 2 * pts.length - 1 ∧
                y.mem (outPairsBase + 2 * k) = .inl u ∧
                y.mem (outPairsBase + 2 * k + 1) = .inl v ∧
                W.pairs[k]'hk = ((subTree u).pts, (subTree v).pts)) ∧
          (W.pairs.length : ℝ) ≤ C_pairs * s ^ d * (pts.length : ℝ) ∧
          (steps + 1 : ℝ) ≤
            C_time * ((pts.length : ℝ) * Real.log ((pts.length : ℝ) + 2) +
              s ^ d * (pts.length : ℝ) + 1) := by
  classical
  obtain ⟨Cp, hCpPos, hCpBound⟩ := wspdPackingConst_le_mul_pow d
  let Ct : ℝ := (22 * (d : ℝ) + 120) * Cp + 650 * (d : ℝ) + 1300
  have hCtPos : 0 < Ct := by dsimp [Ct]; positivity
  refine ⟨Cp, Ct, hCpPos, hCtPos, fun pts hPtsNd s hs x₀ hN hD hS hPts ↦ ?_⟩
  set n := pts.length
  obtain ⟨x1, eSetup, hx1N, hx1D, hx1S, _, hx1Ord, hx1OrdN, hx1Prev, hx1Next, hx1Head, hx1Tail,
    hx1SB, hx1PB, hx1BA, hx1SC, hx1SN, hx1TN, hx1TC, hx1Stk, hx1OutP, hx1Mem⟩ :=
    exec_wspdSetupAddrsCode hN hD hS
  let x2 := x1.set rtTmp (.inl 2)
  have eTwo := exec_rConstNat rtTmp 2 x1
  have hx2N : x2.regs rwN = .inl n := by
    dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1N]
  have hx2Tmp : x2.regs rtTmp = .inl 2 := rdata_set_regs_self _ _ _
  have hx2Mem : x2.mem = x₀.mem := hx1Mem
  by_cases hn2 : n < 2
  · -- Small case `n ≤ 1`: `WSPD` is empty, runs in ≤ 31 steps.
    have hH : (realRAMIS rWSPD).Holds (tNatLt rwN rtTmp) x2 := (holds_tNatLt hx2N hx2Tmp).mpr hn2
    let y := x2.set rwOutCnt (.inl 0)
    have eZero := exec_rConstNat rwOutCnt 0 x2
    have eAll : RExecWithin rWSPD wspdComputeCode x₀ y 31 :=
      (eSetup.seq (eTwo.seq (Cslib.Program.ExecWithin.branch_pos hH eZero))).mono (by omega)
    obtain ⟨steps, hStepsLe, hRuns, _, hExec⟩ := eAll.toGenericRAM_state rwOutCnt
    let W : WSPD pts.toFinset s :=
      { pairs := []
        left_subset := by simp
        right_subset := by simp
        well_separated := by simp
        covers_unique := fun p hp q hq hpq ↦ by
          exfalso
          have h2le : 2 ≤ pts.toFinset.card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
          have hle : pts.toFinset.card ≤ pts.length := List.toFinset_card_le pts
          omega }
    have hyOC : y.regs rwOutCnt = .inl W.pairs.length := rdata_set_regs_self _ _ _
    rw [hyOC] at hExec
    have hLog0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hsd0 : 0 ≤ s ^ d := by positivity
    refine ⟨y, steps, W, fun _ ↦ .leaf 0 (OuterBox.univ d),
      5 * d * n + 2 * d + 12 * n, 5 * d * n + 2 * d + 20 * n, 7 * d * n + 2 * d + 24 * n + 8,
      hRuns, hExec,
      by dsimp [y, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact hx1TN,
      by dsimp [y, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact hx1TC,
      by dsimp [y, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact hx1OutP,
      fun h ↦ by omega,
      by simp only [W, List.length_nil, Nat.cast_zero]; positivity, ?_⟩
    have hSt : (steps + 1 : ℝ) ≤ 32 := by exact_mod_cast Nat.add_le_add_right hStepsLe 1
    have hCtGe : 32 ≤ Ct := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      dsimp [Ct]; nlinarith
    have hRhs : 1 ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) + s ^ d * (n : ℝ) + 1 := by
      have : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg _) hLog0
      have : 0 ≤ s ^ d * (n : ℝ) := mul_nonneg hsd0 (Nat.cast_nonneg _)
      linarith
    nlinarith
  · -- Main case `n ≥ 2`: execute Stages 1, 2, and 3!
    have hnGe2 : 2 ≤ n := by omega
    have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rwN rtTmp) x2 := by
      rw [holds_tNatLt hx2N hx2Tmp]; exact hn2
    -- Set buffer bases for readability.
    set ordBase := d * n
    set ordNextBase := 2 * d * n
    set prevBase := 3 * d * n
    set nextBase := 4 * d * n
    set headBase := 5 * d * n
    set tailBase := 5 * d * n + d
    set smallBufBase := 5 * d * n + 2 * d
    set ptBktBase := 5 * d * n + 2 * d + n
    set bktArrBase := 5 * d * n + 2 * d + 2 * n
    set subCurBase := 5 * d * n + 2 * d + 6 * n
    set subNextBase := 5 * d * n + 2 * d + 9 * n
    set treeNodeBase := 5 * d * n + 2 * d + 12 * n
    set treeCtrBase := 5 * d * n + 2 * d + 20 * n
    set stackBase := 7 * d * n + 2 * d + 20 * n
    set outPairsBase := 7 * d * n + 2 * d + 24 * n + 8
    have hMulC : pts.length * d = d * n := Nat.mul_comm _ _
    have hMulC2 : d * pts.length = d * n := rfl
    have h2dn : 2 * d * n = 2 * (d * n) := by ring
    have h3dn : 3 * d * n = 3 * (d * n) := by ring
    have h4dn : 4 * d * n = 4 * (d * n) := by ring
    have h5dn : 5 * d * n = 5 * (d * n) := by ring
    have h7dn : 7 * d * n = 7 * (d * n) := by ring
    -- Stage 1: Coordinate merge sort (`wspdSortAllCoordsCode`).
    obtain ⟨z1, ords, eSort, hz1Fr, hz1Mem, hz1OrdsAt, hz1OrdsPerm, hz1OrdsSorted⟩ :=
      exec_wspdSortAllCoordsCode hx2N
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1D])
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Ord])
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1OrdN])
        (hx2Mem ▸ hPts) (by dsimp [ordBase]; omega) (by dsimp [ordBase, ordNextBase]; omega)
    have hz1Pts : WSPDPtsAt z1.mem 0 pts :=
      hPts.agree fun a _ ha2 ↦ (hz1Mem a (Or.inl (by dsimp [ordBase]; omega))
        (Or.inl (by dsimp [ordNextBase]; omega))).trans (congrFun hx2Mem a)
    have hLayout : WSPDTreeLayoutDisj d pts.length ordBase ordNextBase prevBase nextBase headBase
        tailBase smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase
        treeCtrBase := by
      dsimp only [ordBase, ordNextBase, prevBase, nextBase, headBase, tailBase, smallBufBase,
        ptBktBase, bktArrBase, subCurBase, subNextBase, treeNodeBase, treeCtrBase]
      exact ⟨by omega, by omega, Or.inl (by omega), by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega),
        by omega, by omega, by omega⟩
    -- Stage 2: Top-down fair split tree construction (`wspdBuildTreeCode`).
    obtain ⟨z2, nmeta, eTree, hz2Fr, hz2NN, hRootP, _, _, _, hz2Fin⟩ :=
      exec_wspdBuildTreeCode hd hPtsNd hnGe2
        ((hz1Fr rwN (by decide)).trans hx2N)
        ((hz1Fr rwD (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1D]))
        ((hz1Fr rwOrd (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Ord]))
        ((hz1Fr rwOrdNext (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1OrdN]))
        ((hz1Fr rwPrev (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Prev]))
        ((hz1Fr rwNext (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Next]))
        ((hz1Fr rwHead (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Head]))
        ((hz1Fr rwTail (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Tail]))
        ((hz1Fr rwSmallBuf (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1SB]))
        ((hz1Fr rwPtBkt (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1PB]))
        ((hz1Fr rwBktArr (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1BA]))
        ((hz1Fr rwSubCur (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1SC]))
        ((hz1Fr rwSubNext (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1SN]))
        ((hz1Fr rwTreeNode (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1TN]))
        ((hz1Fr rwTreeCtr (by decide)).trans
          (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1TC]))
        hz1Pts hz1OrdsAt hz1OrdsPerm hz1OrdsSorted hLayout
    -- Decode finalized tree memory into `subTree : ℕ → SplitTree d`.
    obtain ⟨subTree, hSub0Pts, hSub0WF, hz2Tree, hSubPtsSub, hIntPerm⟩ :=
      extractSplitTree hd hPtsNd hnGe2 hRootP hz2Fin
    have hSub0Eq : (subTree 0).pts = pts.toFinset :=
      hSub0Pts.trans (idxPtsSet_range_eq_toFinset pts)
    have hDepthAll : ∀ u < 2 * n - 1, (subTree u).depth ≤ n := fun u hu ↦ by
      have hwfU := (hz2Tree u hu).choose
      have h1 := (subTree u).depth_le_internalCount
      have h2 := hwfU.internalCount_eq
      have h3 : (subTree u).pts.card ≤ (subTree 0).pts.card :=
        Finset.card_le_card (hSubPtsSub u hu)
      have h4 : (subTree 0).pts.card = n := by
        rw [hSub0Eq, List.toFinset_card_of_nodup hPtsNd]
      omega
    have hStage3Disj : treeNodeBase + 4 * (2 * n - 1) ≤ treeCtrBase ∧
        treeCtrBase + (2 * n - 1) * d ≤ stackBase ∧
        stackBase + 4 * n + 8 ≤ outPairsBase := by
      have hmul : (2 * n - 1) * d ≤ 2 * d * n := by
        have h1 : (2 * n - 1) * d ≤ (2 * n) * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (2 * n) * d = 2 * d * n := Nat.mul_right_comm 2 n d
        omega
      dsimp only [treeNodeBase, treeCtrBase, stackBase, outPairsBase]
      omega
    -- Stage 3: Iterative DFS pair generation (`wspdFindPairsCode`).
    have hz2D : z2.regs rwD = .inl d :=
      (hz2Fr rwD (by decide)).trans ((hz1Fr rwD (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1D]))
    have hz2S : z2.regs rwS = .inr s :=
      (hz2Fr rwS (by decide)).trans ((hz1Fr rwS (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1S]))
    have hz2TN : z2.regs rwTreeNode = .inl treeNodeBase :=
      (hz2Fr rwTreeNode (by decide)).trans ((hz1Fr rwTreeNode (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1TN]))
    have hz2TC : z2.regs rwTreeCtr = .inl treeCtrBase :=
      (hz2Fr rwTreeCtr (by decide)).trans ((hz1Fr rwTreeCtr (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1TC]))
    have hz2Stk : z2.regs rwStack = .inl stackBase :=
      (hz2Fr rwStack (by decide)).trans ((hz1Fr rwStack (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1Stk]))
    have hz2OutP : z2.regs rwOutPairs = .inl outPairsBase :=
      (hz2Fr rwOutPairs (by decide)).trans ((hz1Fr rwOutPairs (by decide)).trans
        (by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), hx1OutP]))
    obtain ⟨y, outPairs, ePairs, hyFr, hyOC, hyMemLo, hyOutAt, hyOutBnd, hyPairsEq⟩ :=
      exec_wspdFindPairsCode hd (by linarith) hnGe2 hz2D hz2S hz2TN hz2TC hz2Stk hz2OutP hz2NN
        hz2Tree hDepthAll hStage3Disj
    -- Build the exact `WSPD pts.toFinset s` from `outPairs`.
    obtain ⟨W0, hW0Eq, hW0Len⟩ := wspd_of_splitTree hd (subTree 0) hSub0WF (by linarith)
    have hPermOut : List.Perm (outPairs.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts))
        W0.pairs := by
      rw [hW0Eq, allPairs_eq_flatMap_internalChildren hd s (subTree 0), hyPairsEq]
      have hMapFlat : (((List.range (2 * n - 1)).filter fun u ↦
            decide (z2.mem (treeNodeBase + 4 * u) = .inl 1)).flatMap fun u ↦
          findPairs hd s (subTree (treeLeftIdx z2.mem treeNodeBase u))
            (subTree (treeRightIdx z2.mem treeNodeBase u))) =
          ((((List.range (2 * n - 1)).filter fun u ↦
              decide (z2.mem (treeNodeBase + 4 * u) = .inl 1)).map fun u ↦
            (subTree (treeLeftIdx z2.mem treeNodeBase u),
              subTree (treeRightIdx z2.mem treeNodeBase u))).flatMap fun lr ↦
            findPairs hd s lr.1 lr.2) := by
        rw [List.flatMap_map]
      rw [hMapFlat]
      exact perm_flatMap (fun lr ↦ findPairs hd s lr.1 lr.2) hIntPerm
    let W1 : WSPD (subTree 0).pts s := W0.ofPerm hPermOut
    let W : WSPD pts.toFinset s :=
      { pairs := W1.pairs
        left_subset := fun ab hab ↦ hSub0Eq ▸ W1.left_subset ab hab
        right_subset := fun ab hab ↦ hSub0Eq ▸ W1.right_subset ab hab
        well_separated := W1.well_separated
        covers_unique := fun p hp q hq hpq ↦
          W1.covers_unique p (hSub0Eq.symm ▸ hp) q (hSub0Eq.symm ▸ hq) hpq }
    have hWPairsEq : W.pairs = outPairs.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts) := by
      simp [W, W1]
    have hWLenEq : W.pairs.length = outPairs.length := by
      rw [hWPairsEq, List.length_map]
    have hWLenLe : W.pairs.length ≤ wspdPackingConst d s * n := by
      have hP : W.pairs.length = W0.pairs.length := by
        rw [hWPairsEq]; exact hPermOut.length_eq
      have hCard : (subTree 0).pts.card = n := by
        rw [hSub0Eq, List.toFinset_card_of_nodup hPtsNd]
      rw [hP, ← hCard]; exact hW0Len
    -- Total structured execution and compilation to flat `wspdComputeProg`.
    have eAll : RExecWithin rWSPD wspdComputeCode x₀ y
        (30 + (d * ((55 * n + 35) * (Nat.log 2 (n + 2) + 1)) + 4) +
          (((130 * d + 320) * n + 20) * (Nat.log 2 (n + 2) + 1) + 20) +
          ((22 * d + 120) * outPairs.length + 24 * (2 * n - 1) + 4 * d + 20)) :=
      (eSetup.seq (eTwo.seq (Cslib.Program.ExecWithin.branch_neg hNH
        (eSort.seq (eTree.seq ePairs))))).mono (by dsimp only [n]; omega)
    obtain ⟨steps, hStepsLe, hRuns, _, hExec⟩ := eAll.toGenericRAM_state rwOutCnt
    rw [hyOC, ← hWLenEq] at hExec
    have hyTree : WSPDTreeMemAt hd y.mem treeNodeBase treeCtrBase (2 * n - 1) subTree :=
      hz2Tree.agree
        (fun u hu t ht ↦ hyMemLo _ (by omega))
        (fun u hu j ↦ hyMemLo _ (by
          have h1 : (u + 1) * d ≤ (2 * n - 1) * d := Nat.mul_le_mul_right d hu
          rw [Nat.add_mul, Nat.one_mul] at h1; omega))
    -- Asymptotic pair-count and step-count bounds in `ℝ`.
    have hPackR : (wspdPackingConst d s : ℝ) ≤ Cp * s ^ d := hCpBound s (le_of_lt hs)
    have hPairsBound : (W.pairs.length : ℝ) ≤ Cp * s ^ d * (n : ℝ) := by
      have h1 : (W.pairs.length : ℝ) ≤ (wspdPackingConst d s : ℝ) * (n : ℝ) := by
        exact_mod_cast hWLenLe
      exact le_trans h1 (mul_le_mul_of_nonneg_right hPackR (Nat.cast_nonneg n))
    have hLog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := one_le_real_log_add_two hnGe2
    have hNatLog : (Nat.log 2 (n + 2) : ℝ) + 1 ≤ 3 * Real.log ((n : ℝ) + 2) := by
      linarith [nat_log2_le_two_real_log n]
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnGe2
    have hTimeBound : (steps + 1 : ℝ) ≤
        Ct * ((n : ℝ) * Real.log ((n : ℝ) + 2) + s ^ d * (n : ℝ) + 1) := by
      have hStN : (steps + 1 : ℝ) ≤
          (31 : ℝ) + ((d : ℝ) * ((55 * (n : ℝ) + 35) * ((Nat.log 2 (n + 2) : ℝ) + 1)) + 4) +
            (((130 * (d : ℝ) + 320) * (n : ℝ) + 20) * ((Nat.log 2 (n + 2) : ℝ) + 1) + 20) +
            ((22 * (d : ℝ) + 120) * (outPairs.length : ℝ) + 48 * (n : ℝ) + 4 * (d : ℝ) + 20) := by
        have hSub : 24 * (2 * n - 1) ≤ 48 * n := by omega
        have hStNat : steps + 1 ≤
            31 + (d * ((55 * n + 35) * (Nat.log 2 (n + 2) + 1)) + 4) +
              (((130 * d + 320) * n + 20) * (Nat.log 2 (n + 2) + 1) + 20) +
              ((22 * d + 120) * outPairs.length + 48 * n + 4 * d + 20) := by omega
        exact_mod_cast hStNat
      have hOutR : (outPairs.length : ℝ) ≤ Cp * s ^ d * (n : ℝ) := by
        rw [← hWLenEq]; exact hPairsBound
      have hTerm1 : (d : ℝ) * ((55 * (n : ℝ) + 35) * ((Nat.log 2 (n + 2) : ℝ) + 1)) ≤
          225 * (d : ℝ) * ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
        have h1 : 55 * (n : ℝ) + 35 ≤ 75 * (n : ℝ) := by linarith
        have h2 : (55 * (n : ℝ) + 35) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤
            (75 * (n : ℝ)) * (3 * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul h1 hNatLog (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (d : ℝ))
        linarith
      have hTerm2 : ((130 * (d : ℝ) + 320) * (n : ℝ) + 20) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤
          (390 * (d : ℝ) + 990) * ((n : ℝ) * Real.log ((n : ℝ) + 2)) := by
        have h1 : (130 * (d : ℝ) + 320) * (n : ℝ) + 20 ≤ (130 * (d : ℝ) + 330) * (n : ℝ) := by
          linarith
        have h2 : ((130 * (d : ℝ) + 320) * (n : ℝ) + 20) * ((Nat.log 2 (n + 2) : ℝ) + 1) ≤
            ((130 * (d : ℝ) + 330) * (n : ℝ)) * (3 * Real.log ((n : ℝ) + 2)) :=
          mul_le_mul h1 hNatLog (by positivity) (by positivity)
        linarith
      have hTerm3 : (22 * (d : ℝ) + 120) * (outPairs.length : ℝ) ≤
          ((22 * (d : ℝ) + 120) * Cp) * (s ^ d * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hOutR (by positivity : (0 : ℝ) ≤ 22 * (d : ℝ) + 120)
        linarith
      have hTerm4 : 48 * (n : ℝ) + 4 * (d : ℝ) + 75 ≤
          (4 * (d : ℝ) + 123) * ((n : ℝ) * Real.log ((n : ℝ) + 2) + 1) := by
        have hnl : (n : ℝ) ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) := by nlinarith
        nlinarith
      have hNL0 : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) := by positivity
      have hSN0 : 0 ≤ s ^ d * (n : ℝ) := by positivity
      have hPartA : (619 * (d : ℝ) + 1113) * ((n : ℝ) * Real.log ((n : ℝ) + 2)) +
          (4 * (d : ℝ) + 123) ≤
          (650 * (d : ℝ) + 1300) * ((n : ℝ) * Real.log ((n : ℝ) + 2) + 1) := by nlinarith
      have hExtra : 0 ≤ (22 * (d : ℝ) + 120) * Cp * ((n : ℝ) * Real.log ((n : ℝ) + 2) + 1) +
          (650 * (d : ℝ) + 1300) * (s ^ d * (n : ℝ)) := by positivity
      have hExp : Ct * ((n : ℝ) * Real.log ((n : ℝ) + 2) + s ^ d * (n : ℝ) + 1) =
          (650 * (d : ℝ) + 1300) * ((n : ℝ) * Real.log ((n : ℝ) + 2) + 1) +
          (22 * (d : ℝ) + 120) * Cp * (s ^ d * (n : ℝ)) +
          ((22 * (d : ℝ) + 120) * Cp * ((n : ℝ) * Real.log ((n : ℝ) + 2) + 1) +
            (650 * (d : ℝ) + 1300) * (s ^ d * (n : ℝ))) := by
        dsimp only [Ct]; ring
      linarith
    refine ⟨y, steps, W, subTree, treeNodeBase, treeCtrBase, outPairsBase, hRuns, hExec,
      (hyFr rwTreeNode (by decide)).trans hz2TN,
      (hyFr rwTreeCtr (by decide)).trans hz2TC,
      (hyFr rwOutPairs (by decide)).trans hz2OutP,
      fun _ ↦ ⟨hyTree, fun k hk ↦ ?_⟩, hPairsBound, hTimeBound⟩
    have hk' : k < outPairs.length := by rw [← hWLenEq]; exact hk
    obtain ⟨h0, h1⟩ := hyOutAt k hk'
    have hBnd := hyOutBnd (outPairs[k]'hk') (List.getElem_mem hk')
    refine ⟨(outPairs[k]'hk').1, (outPairs[k]'hk').2, hBnd.1, hBnd.2, h0, h1, ?_⟩
    simp only [hWPairsEq, List.getElem_map]

/-- Joint non-degenerate satisfiability witness in `ℝ^2` for all hypotheses of `lemma_callahan`
(`d = 2`, two distinct points `(0, 0)` and `(1, 0)`, separation ratio `s = 2`). -/
theorem exists_nondegenerate_callahan_r2 :
    ∃ (pts : List (Point 2)) (s : ℝ) (x₀ : RData rWSPD),
      2 ≤ pts.length ∧ pts.Nodup ∧ 1 < s ∧
      x₀.regs rwN = .inl pts.length ∧ x₀.regs rwD = .inl 2 ∧ x₀.regs rwS = .inr s ∧
      WSPDPtsAt x₀.mem 0 pts := by
  let p₀ : Point 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let p₁ : Point 2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  have hne : p₀ ≠ p₁ := by
    intro h
    have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
    simp [p₀, p₁] at h0
  let pts : List (Point 2) := [p₀, p₁]
  let regs : Fin rWSPD → realRAM.Value := fun r ↦
    if r = rwN then .inl 2
    else if r = rwD then .inl 2
    else if r = rwS then .inr (2 : ℝ)
    else .inl 0
  let mem : ℕ → realRAM.Value := fun a ↦
    if a = 0 then .inr (0 : ℝ)
    else if a = 1 then .inr (0 : ℝ)
    else if a = 2 then .inr (1 : ℝ)
    else if a = 3 then .inr (0 : ℝ)
    else .inl 0
  refine ⟨pts, 2, ⟨regs, mem⟩, by simp [pts], by simp [pts, hne], by norm_num,
    by dsimp only [regs, pts]; rfl, by dsimp only [regs]; rfl,
    by dsimp only [regs]; rfl, fun i hi j ↦ ?_⟩
  have hi2 : i < 2 := hi
  fin_cases j <;> (interval_cases i <;> simp [pts, p₀, p₁, mem])

end Papers.arxiv_2502_17600
