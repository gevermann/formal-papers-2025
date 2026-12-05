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

public import Papers.arxiv_2502_17600.WSPDAlgorithmSubStep

import Mathlib.Tactic.Linarith

/-!
# Partial-Split-Tree Phase on the Real RAM (`arXiv:2502.17600`)

This module implements `wspdPartialSplitCode`, the `O(d * m)` partial-split-tree phase of the
Callahan–Kosaraju fair split-tree algorithm (Lemma `callahan`, `main.tex:440-442`), which builds
the `d` doubly-linked lists on a subproblem of size `m ≥ 2`, repeatedly splits off smaller halves
via `wspdPartialSplitStepCode` until at most `m / 2` points remain, and records the resulting
partition into disjoint buckets of size `1 .. m / 2`.

## Main definitions

- `wspdPartialSplitCode`: `RCode rWSPD` running the full partial-split phase on one subproblem.

## Main results

- `exec_wspdPartialSplitCode`: correctness and `(78 * d + 190) * m + 40` step bound.
-/

public section

namespace Papers.arxiv_2502_17600

/-- Run the partial-split-tree phase on subproblem `(rtCurNode, rtOff, rtLen)` (`rtLen ≥ 2`):
builds the `d` DLLs, splits repeatedly while `rtRem > rtLen / 2`, unlinks each smaller half,
tags every point with its bucket ID in `rwPtBkt`, and writes `rtBktCnt` bucket records into
`rwBktArr` partitioning `[rtOff, rtOff + rtLen)` into pieces of size `1 .. rtLen / 2`. -/
def wspdPartialSplitCode : RCode rWSPD :=
  .seq wspdBuildDLLCode
  (.seq (rNatDiv2 rtHalf rtLen)
  (.seq (rCopy rtRem rtLen)
  (.seq (rCopy rtWriteOff rtOff)
  (.seq (rConstNat rtBktCnt 0)
  (.seq (.loop (tNatLt rtHalf rtRem) wspdPartialSplitStepCode)
  (.seq (wspdWriteBucketCode rtCurNode rtRem)
  (.seq (rLoad rtPt rwHead)
  (.seq (rConstNat rtI 0)
  (.seq (rConstNat rtTmp 1)
  (.seq (.loop (tNatLt rtI rtRem)
    (.seq (rNatAdd rtAddr rwPtBkt rtPt)
    (.seq (rStore rtAddr rtBktCnt)
    (.seq (rNatAdd rtAddr rwNext rtPt)
    (.seq (rLoad rtPt rtAddr)
          (rNatAdd rtI rtI rtTmp))))))
        (rNatAdd rtBktCnt rtBktCnt rtTmp)))))))))))

/-- Final-bucket tagging loop: walks `L0` from `head[0]` via `next[0, ·]` and sets
`ptBkt[p] := bktId` for all `rem'` points of `L0`. -/
private theorem exec_wspdTagLastBucketLoop {x y2 y5 : RData rWSPD}
    {n nextBase ptBktBase nn rem' bktId : ℕ} {L0 : List ℕ}
    (hNext : x.regs rwNext = .inl nextBase) (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hNextLtPB : nextBase + n ≤ ptBktBase)
    (hL0len : L0.length = rem') (hL0nd : L0.Nodup) (hL0bnd : ∀ p ∈ L0, p < n)
    (hL0links : ∀ (k : ℕ) (hk : k < L0.length),
      y2.mem (nextBase + L0[k]'hk) =
        .inl (if hk1 : k + 1 = L0.length then n else L0[k + 1]'(by omega)))
    (hy5Mem : y5.mem = y2.mem)
    (hy5Fr : ∀ reg, reg ∉ splitScratchRegs → y5.regs reg = x.regs reg)
    (hy5NN : y5.regs rwNextNode = .inl nn) (hy5Rem : y5.regs rtRem = .inl rem')
    (hy5BC : y5.regs rtBktCnt = .inl bktId) (hy5Tmp : y5.regs rtTmp = .inl 1)
    (hy5I : y5.regs rtI = .inl 0)
    (hy5Pt : ∀ (h0 : 0 < rem'), y5.regs rtPt = .inl (L0[0]'(by omega))) :
    ∃ y6 : RData rWSPD,
      RExecWithin rWSPD
        (.loop (tNatLt rtI rtRem)
          (.seq (rNatAdd rtAddr rwPtBkt rtPt)
          (.seq (rStore rtAddr rtBktCnt)
          (.seq (rNatAdd rtAddr rwNext rtPt)
          (.seq (rLoad rtPt rtAddr)
                (rNatAdd rtI rtI rtTmp))))))
        y5 y6 (rem' * 7 + 2) ∧
      (∀ reg, reg ∉ splitScratchRegs → y6.regs reg = x.regs reg) ∧
      y6.regs rwNextNode = .inl nn ∧
      y6.regs rtBktCnt = .inl bktId ∧
      y6.regs rtTmp = .inl 1 ∧
      (∀ a, a < ptBktBase ∨ ptBktBase + n ≤ a → y6.mem a = y2.mem a) ∧
      (∀ (k : ℕ) (hk : k < rem'), y6.mem (ptBktBase + L0[k]'(by omega)) = .inl bktId) ∧
      (∀ p, p < n → p ∉ L0.take rem' → y6.mem (ptBktBase + p) = y2.mem (ptBktBase + p)) := by
  let QF : RData rWSPD → Prop := fun z ↦
    (∀ reg, reg ∉ splitScratchRegs → z.regs reg = x.regs reg) ∧
    z.regs rwNextNode = .inl nn ∧
    z.regs rtRem = .inl rem' ∧
    z.regs rtBktCnt = .inl bktId ∧
    z.regs rtTmp = .inl 1 ∧
    (∀ a, a < ptBktBase ∨ ptBktBase + n ≤ a → z.mem a = y2.mem a) ∧
    ∃ (i : ℕ) (hiLe : i ≤ rem'),
      z.regs rtI = .inl i ∧
      (∀ (hi : i < rem'), z.regs rtPt = .inl (L0[i]'(by omega))) ∧
      (∀ (k : ℕ) (hk : k < i), z.mem (ptBktBase + L0[k]'(by omega)) = .inl bktId) ∧
      (∀ p, p < n → p ∉ L0.take i → z.mem (ptBktBase + p) = y2.mem (ptBktBase + p))
  let νF : RData rWSPD → ℕ := fun z ↦
    match z.regs rtI with
    | .inl i => rem' - i
    | _ => 0
  have hQy5 : QF y5 :=
    ⟨hy5Fr, hy5NN, hy5Rem, hy5BC, hy5Tmp, fun _ _ ↦ by rw [hy5Mem], 0, Nat.zero_le _,
      hy5I, hy5Pt, fun _ h ↦ by omega, fun _ _ _ ↦ by rw [hy5Mem]⟩
  have hνy5 : νF y5 = rem' := by simp [νF, hy5I]
  have hFBody : ∀ z, QF z → (realRAMIS rWSPD).Holds (tNatLt rtI rtRem) z →
      ∃ z', RExecWithin rWSPD
        (.seq (rNatAdd rtAddr rwPtBkt rtPt)
        (.seq (rStore rtAddr rtBktCnt)
        (.seq (rNatAdd rtAddr rwNext rtPt)
        (.seq (rLoad rtPt rtAddr)
              (rNatAdd rtI rtI rtTmp))))) z z' 5 ∧ QF z' ∧ νF z' < νF z := by
    intro z hQF hT
    rcases hQF with ⟨hzFr, hzNN, hzRem, hzBC, hzTmp, hzMemO, i, hiLe, hzI, hzPtFn, hzTag, hzUntag⟩
    have hiLt : i < rem' := (holds_tNatLt hzI hzRem).mp hT
    have hzPt := hzPtFn hiLt
    set pi := L0[i]'(by omega)
    have hpiLt : pi < n := hL0bnd pi (List.getElem_mem _)
    set nxt : ℕ := if hl : i + 1 = L0.length then n else L0[i + 1]'(by omega)
    let u1 := z.set rtAddr (.inl (ptBktBase + pi))
    let u2 := u1.write (ptBktBase + pi) (.inl bktId)
    let u3 := u2.set rtAddr (.inl (nextBase + pi))
    let u4 := u3.set rtPt (.inl nxt)
    let u5 := u4.set rtI (.inl (i + 1))
    have eu1 : RExecWithin rWSPD (rNatAdd rtAddr rwPtBkt rtPt) z u1 1 :=
      exec_rNatAdd (d := rtAddr) ((hzFr rwPtBkt (by decide)).trans hPB) hzPt
    have eu2 : RExecWithin rWSPD (rStore rtAddr rtBktCnt) u1 u2 1 := by
      have hbc : u1.regs rtBktCnt = .inl bktId := by
        dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hzBC]
      simpa [u2, hbc] using
        exec_rStore (a := rtAddr) (s := rtBktCnt) (x := u1) (rdata_set_regs_self _ _ _)
    have eu3 : RExecWithin rWSPD (rNatAdd rtAddr rwNext rtPt) u2 u3 1 :=
      exec_rNatAdd
        (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hzFr rwNext (by decide)).trans hNext)
        (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide), hzPt])
    have eu4 : RExecWithin rWSPD (rLoad rtPt rtAddr) u3 u4 1 := by
      have hm : u3.mem (nextBase + pi) = .inl nxt := by
        dsimp [u3, u2, u1]
        rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, hzMemO _ (Or.inl (by omega))]
        exact hL0links i (by omega)
      simpa [u4, hm] using
        exec_rLoad (d := rtPt) (a := rtAddr) (x := u3) (rdata_set_regs_self _ _ _)
    have eu5 : RExecWithin rWSPD (rNatAdd rtI rtI rtTmp) u4 u5 1 :=
      exec_rNatAdd
        (by dsimp [u4, u3, u2, u1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hzI)
        (by dsimp [u4, u3, u2, u1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hzTmp)
    refine ⟨u5, (eu1.seq (eu2.seq (eu3.seq (eu4.seq eu5)))).mono (by linarith), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [u5, u4, u3, u2, u1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hzFr reg hreg,
        by dsimp [u5, u4, u3, u2, u1]
           repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
           exact hzNN,
        by dsimp [u5, u4, u3, u2, u1]
           repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
           exact hzRem,
        by dsimp [u5, u4, u3, u2, u1]
           repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
           exact hzBC,
        by dsimp [u5, u4, u3, u2, u1]
           repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
           exact hzTmp,
        fun a ha ↦ by
          dsimp [u5, u4, u3, u2, u1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact hzMemO a ha,
        i + 1, hiLt, rdata_set_regs_self _ _ _,
        fun hi1 ↦ by
          dsimp [u5]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
          have hnl : ¬ (i + 1 = L0.length) := by omega
          simp [nxt, hnl],
        fun k hk ↦ by
          dsimp [u5, u4, u3, u2, u1]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hne : L0[k]'(by omega) ≠ pi := fun h ↦ by
              have := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hL0nd
                (a₁ := ⟨k, by omega⟩) (a₂ := ⟨i, by omega⟩) h); omega
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact hzTag k hlt
          · exact rdata_write_mem_self _ _ _,
        fun p hp hpNot ↦ by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
            List.mem_append, List.mem_singleton, not_or] at hpNot
          dsimp [u5, u4, u3, u2, u1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact hzUntag p hp hpNot.1⟩
    · simp only [νF, hzI, u5, rdata_set_regs_self]; omega
  obtain ⟨y6, eFLoop, ⟨hy6Fr, hy6NN, hy6Rem, hy6BC, hy6Tmp, hy6MemO, iF, _, hy6I, _, hy6Tag,
    hy6Untag⟩, hFExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) QF νF hFBody hQy5
  have hiFEq : iF = rem' := by
    have : ¬ iF < rem' := fun h ↦ hFExit ((holds_tNatLt hy6I hy6Rem).mpr h)
    omega
  subst iF
  exact ⟨y6, eFLoop.mono (by rw [hνy5]), hy6Fr, hy6NN, hy6BC, hy6Tmp, hy6MemO, hy6Tag, hy6Untag⟩

/-- Correctness and `O(d * m)` step bound for `wspdPartialSplitCode`. -/
theorem exec_wspdPartialSplitCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {ordBase prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase curNode0 off m nextNode0 : ℕ}
    {lists0 : Fin d → List ℕ} {nmeta0 : ℕ → NodeMeta hd}
    (hN : x.regs rwN = .inl pts.length) (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hNN : x.regs rwNextNode = .inl nextNode0)
    (hCur : x.regs rtCurNode = .inl curNode0)
    (hOff : x.regs rtOff = .inl off) (hLen : x.regs rtLen = .inl m)
    (hm2 : 2 ≤ m) (hOffLe : off + m ≤ pts.length)
    (hCurLt : curNode0 < nextNode0)
    (hNNBound : nextNode0 + 2 * (m - 1) ≤ 2 * pts.length)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hSlice : ∀ j : Fin d, NatArrAt x.mem (ordBase + j.val * pts.length + off) (lists0 j))
    (hLens : ∀ j : Fin d, (lists0 j).length = m)
    (hNds : ∀ j : Fin d, (lists0 j).Nodup)
    (hBnds : ∀ j : Fin d, ∀ p ∈ lists0 j, p < pts.length)
    (hSame : ∀ j : Fin d, (lists0 j).toFinset = (lists0 ⟨0, hd⟩).toFinset)
    (hSorts : ∀ j : Fin d, (lists0 j).Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) j else 0) ≤
      (if h : b < pts.length then (pts[b]'h) j else 0))
    (hMetaCur : (nmeta0 curNode0).P = idxPtsSet pts (lists0 ⟨0, hd⟩))
    (hDisj : pts.length * d ≤ ordBase ∧
      ordBase + d * pts.length ≤ prevBase ∧
      prevBase + d * pts.length ≤ nextBase ∧
      nextBase + d * pts.length ≤ headBase ∧
      headBase + d ≤ tailBase ∧
      tailBase + d ≤ smallBufBase ∧
      smallBufBase + pts.length ≤ ptBktBase ∧
      ptBktBase + pts.length ≤ bktArrBase ∧
      bktArrBase + 4 * pts.length ≤ treeNodeBase ∧
      treeNodeBase + 8 * pts.length ≤ treeCtrBase) :
    ∃ (y : RData rWSPD) (nextNode1 : ℕ) (nmeta1 : ℕ → NodeMeta hd)
      (bkts : List WSPDBucket) (newInternals : List ℕ),
      RExecWithin rWSPD wspdPartialSplitCode x y ((78 * d + 190) * m + 40) ∧
      (∀ reg, reg ∉ splitScratchRegs → y.regs reg = x.regs reg) ∧
      (∀ a, a < prevBase ∨
        (bktArrBase + 4 * pts.length ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
      (∀ u < nextNode0, u ≠ curNode0 →
        (∀ (k : ℕ), k < 4 → y.mem (treeNodeBase + 4 * u + k) = x.mem (treeNodeBase + 4 * u + k)) ∧
        (∀ j : Fin d,
          y.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
      nextNode1 = nextNode0 + 2 * (bkts.length - 1) ∧
      nextNode1 ≤ nextNode0 + 2 * (m - 1) ∧
      y.regs rwNextNode = .inl nextNode1 ∧
      y.regs rtBktCnt = .inl bkts.length ∧
      (∀ u < nextNode0, nmeta1 u = nmeta0 u) ∧
      newInternals.length + 1 = bkts.length ∧
      newInternals.Nodup ∧
      (∀ u ∈ newInternals, u = curNode0 ∨ (nextNode0 ≤ u ∧ u < nextNode1)) ∧
      (∀ u ∈ newInternals, NodeFinalized hd y.mem treeNodeBase treeCtrBase pts nextNode1 nmeta1 u) ∧
      curNode0 ∈ newInternals ∧
      1 ≤ bkts.length ∧ bkts.length ≤ m ∧
      BucketsAt y.mem bktArrBase bkts ∧
      (∀ (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        1 ≤ bk.len ∧ bk.len ≤ m / 2 ∧
        bk.idxs.card = bk.len ∧
        bk.node < nextNode1 ∧
        nextNode0 ≤ bk.node ∧
        bk.node ∉ newInternals ∧
        (nmeta1 bk.node).P = idxPtsSet pts bk.idxs.toList ∧
        (∀ p ∈ bk.idxs, p < pts.length ∧ y.mem (ptBktBase + p) = .inl k)) ∧
      (∀ (k₁ k₂ : ℕ) (h1 : k₁ < bkts.length) (h2 : k₂ < bkts.length), k₁ ≠ k₂ →
        (bkts[k₁]'h1).node ≠ (bkts[k₂]'h2).node ∧
        Disjoint (bkts[k₁]'h1).idxs (bkts[k₂]'h2).idxs ∧
        ((bkts[k₁]'h1).off + (bkts[k₁]'h1).len ≤ (bkts[k₂]'h2).off ∨
          (bkts[k₂]'h2).off + (bkts[k₂]'h2).len ≤ (bkts[k₁]'h1).off)) ∧
      (∀ (k : ℕ) (hk : k < bkts.length), off ≤ (bkts[k]'hk).off ∧
        (bkts[k]'hk).off + (bkts[k]'hk).len ≤ off + m) ∧
      (∀ p, p ∈ lists0 ⟨0, hd⟩ ↔ ∃ (k : ℕ) (hk : k < bkts.length), p ∈ (bkts[k]'hk).idxs) ∧
      (∀ v, nextNode0 ≤ v → v < nextNode1 →
        v ∈ newInternals ∨ ∃ (k : ℕ) (hk : k < bkts.length), (bkts[k]'hk).node = v) ∧
      (∀ u₁ ∈ newInternals, ∀ u₂ ∈ newInternals, u₁ ≠ u₂ →
        ∀ a b c e,
          y.mem (treeNodeBase + 4 * u₁ + 1) = .inl a →
          y.mem (treeNodeBase + 4 * u₁ + 2) = .inl b →
          y.mem (treeNodeBase + 4 * u₂ + 1) = .inl c →
          y.mem (treeNodeBase + 4 * u₂ + 2) = .inl e →
          a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e) ∧
      (∀ u ∈ newInternals, ∀ a b,
        y.mem (treeNodeBase + 4 * u + 1) = .inl a →
        y.mem (treeNodeBase + 4 * u + 2) = .inl b →
        nextNode0 ≤ a ∧ nextNode0 ≤ b) ∧
      (∀ v, nextNode0 ≤ v → v < nextNode1 →
        ∃ u ∈ newInternals,
          y.mem (treeNodeBase + 4 * u + 1) = .inl v ∨
          y.mem (treeNodeBase + 4 * u + 2) = .inl v) := by
  classical
  set n := pts.length
  have hDisj0 := hDisj.1
  have hDisj1 := hDisj.2.1
  have hDisj2 := hDisj.2.2.1
  have hDisj3 := hDisj.2.2.2.1
  have hDisj4 := hDisj.2.2.2.2.1
  have hDisj5 := hDisj.2.2.2.2.2.1
  have hDisj6 := hDisj.2.2.2.2.2.2.1
  have hDisj7 := hDisj.2.2.2.2.2.2.2.1
  have hDisj8 := hDisj.2.2.2.2.2.2.2.2.1
  have hDisj9 := hDisj.2.2.2.2.2.2.2.2.2
  -- Step 1: Build DLLs and initialize loop registers.
  obtain ⟨s0, eDLL, hs0Fr, hs0Mem, hs0DLL⟩ :=
    exec_wspdBuildDLLCode hN hD hOrd hPrev hNext hHead hTail hOff hLen (by omega) hOffLe
      hSlice hLens hNds hBnds hDisj1 hDisj2 hDisj3 hDisj4
  let s1 := s0.set rtHalf (.inl (m / 2))
  let s2 := s1.set rtRem (.inl m)
  let s3 := s2.set rtWriteOff (.inl off)
  let s4 := s3.set rtBktCnt (.inl 0)
  have es1 : RExecWithin rWSPD (rNatDiv2 rtHalf rtLen) s0 s1 1 :=
    exec_rNatDiv2 ((hs0Fr rtLen (by decide)).trans hLen)
  have es2 : RExecWithin rWSPD (rCopy rtRem rtLen) s1 s2 1 := by
    have hl : s1.regs rtLen = .inl m := by
      dsimp [s1]; rw [rdata_set_regs_of_ne _ (by decide), hs0Fr rtLen (by decide), hLen]
    simpa [s2, hl] using exec_rCopy rtRem rtLen s1
  have es3 : RExecWithin rWSPD (rCopy rtWriteOff rtOff) s2 s3 1 := by
    have ho : s2.regs rtOff = .inl off := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
        hs0Fr rtOff (by decide), hOff]
    simpa [s3, ho] using exec_rCopy rtWriteOff rtOff s2
  have es4 : RExecWithin rWSPD (rConstNat rtBktCnt 0) s3 s4 1 := exec_rConstNat rtBktCnt 0 s3
  -- Initial invariant at `s4` with `rem = m`.
  have hInv4 : SplitInv hd x pts prevBase nextBase headBase tailBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase curNode0 off m nextNode0 lists0 nmeta0 s4 m := by
    refine ⟨fun reg hreg ↦ by
        dsimp [s4, s3, s2, s1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)]
        exact hs0Fr reg (fun hm ↦ hreg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)),
      by dsimp [s4, s3, s2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      by dsimp [s4, s3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      by omega, le_rfl,
      fun a ha ↦ hs0Mem a (by rcases ha with h1 | ⟨h2, _⟩ | h3 <;> omega),
      curNode0, nextNode0, nmeta0, lists0, [], [],
      by dsimp [s4, s3, s2, s1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact (hs0Fr rtCurNode (by decide)).trans hCur,
      by dsimp [s4, s3, s2, s1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact (hs0Fr rwNextNode (by decide)).trans hNN,
      by dsimp [s4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]; simp,
      rdata_set_regs_self _ _ _, by simp, by simp, hCurLt, Or.inl rfl, by simp,
      Or.inl ⟨rfl, rfl⟩,
      fun _ _ ↦ rfl, fun u _ _ ↦ ⟨fun k hk ↦ hs0Mem _ (Or.inr (by omega)),
        fun j ↦ hs0Mem _ (Or.inr (by omega))⟩,
      hs0DLL, hLens, hSame, hSorts, hMetaCur, rfl, List.nodup_nil, by simp, by simp, by simp,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun p ↦ by simp,
      fun v h1 h2 ↦ by omega, fun u h ↦ by simp at h, fun u h ↦ by simp at h,
      fun v h1 h2 ↦ by omega⟩
  -- Prove the partial-split `while rtHalf < rtRem` loop by strong induction on `rem`.
  have hLoop : ∀ (rem : ℕ) (st : RData rWSPD),
      SplitInv hd x pts prevBase nextBase headBase tailBase ptBktBase bktArrBase
        treeNodeBase treeCtrBase curNode0 off m nextNode0 lists0 nmeta0 st rem →
      ∃ (y1 : RData rWSPD) (rem' : ℕ),
        RExecWithin rWSPD (.loop (tNatLt rtHalf rtRem) wspdPartialSplitStepCode) st y1
          ((50 * d + 150) * (rem - rem') + 2) ∧
        rem' ≤ m / 2 ∧ rem' ≤ rem ∧
        SplitInv hd x pts prevBase nextBase headBase tailBase ptBktBase bktArrBase
          treeNodeBase treeCtrBase curNode0 off m nextNode0 lists0 nmeta0 y1 rem' := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro st hInv
      have hHalf : st.regs rtHalf = .inl (m / 2) := hInv.2.1
      have hRem : st.regs rtRem = .inl rem := hInv.2.2.1
      by_cases hGt : m / 2 < rem
      · have hHold : (realRAMIS rWSPD).Holds (tNatLt rtHalf rtRem) st :=
          (holds_tNatLt hHalf hRem).mpr hGt
        obtain ⟨st', cnt, hcnt1, hcntLt, eStep, hInv'⟩ :=
          exec_wspdPartialSplitStepCode hd hPtsNd hN hD hPrev hNext hHead hTail hSB hPB hBA hTN hTC
            hm2 hOffLe hCurLt hNNBound hPts
            ⟨le_trans hDisj0 (le_trans (Nat.le_add_right _ _) hDisj1),
              hDisj2, hDisj3, hDisj4, hDisj5, hDisj6, hDisj7, hDisj8, hDisj9⟩
            hInv hGt
        obtain ⟨y1, rem', eRest, hrem'Half, hrem'Le, hInvY1⟩ :=
          ih (rem - cnt) (by omega) st' hInv'
        refine ⟨y1, rem', ?_, hrem'Half, by omega, hInvY1⟩
        refine (Cslib.Program.ExecWithin.loop_iter hHold eStep eRest).mono ?_
        have hGe2 : 2 ≤ (50 * d + 150) * cnt := by nlinarith
        have hdiff : rem - rem' = cnt + (rem - cnt - rem') := by omega
        rw [hdiff, Nat.mul_add]; omega
      · have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rtHalf rtRem) st := by
          rw [holds_tNatLt hHalf hRem]; exact hGt
        exact ⟨st, rem, (Cslib.Program.ExecWithin.loop_exit hNH).mono (by omega),
          by omega, le_rfl, hInv⟩
  -- Run the partial-split loop from `s4`.
  obtain ⟨y1, rem', eSplitLoop, hrem'Half, hrem'Le,
    hFr1, _, hRem1, hrem'Pos, _, hMemOut1,
    curNode, nn, nmeta, lists, bkts, newInt,
    hCur1, hNN1, hWO1, hBC1, hNN1eq, hBktRem1, hCurLtNN1, hCurRange1, hCurNotInt1, hCur0In1,
    hMetaEq01, hOldTree1, hDLL1, hLLens1, hLSame1, _, hMetaCur1,
    hIntLen1, hIntNd1, hIntRange1, _, hIntFin1, hBktsAt1, hBktSpec1, hBktDisj1, hBktOff1,
    hBktDisjAct1, hPart1, hCovV1, hChildDisj1, hChildGe1, hChildCov1⟩ := hLoop m s4 hInv4
  -- Because `m ≥ 2` and `rem' ≤ m / 2 < m`, at least 1 split happened, so `curNode ≥ nextNode0`.
  have hSplitHappened : 1 ≤ bkts.length := by
    by_contra h0
    have hbe : bkts.length = 0 := by omega
    have hremEq : rem' = m := by
      have hsub : (lists ⟨0, hd⟩).toFinset = (lists0 ⟨0, hd⟩).toFinset := by
        ext p; simp only [List.mem_toFinset, hPart1]; constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨k, hk, _⟩)
          · exact h
          · omega
      have hc1 := congrArg Finset.card hsub
      rw [List.toFinset_card_of_nodup (hDLL1 ⟨0, hd⟩).2.1,
        List.toFinset_card_of_nodup (hNds ⟨0, hd⟩), hLLens1 ⟨0, hd⟩, hLens ⟨0, hd⟩] at hc1
      exact hc1
    omega
  have hCurGeNN0 : nextNode0 ≤ curNode := by
    rcases hCurRange1 with rfl | hge
    · exfalso
      rcases hCur0In1 with ⟨h0, _⟩ | ⟨_, hIn⟩
      · omega
      · exact hCurNotInt1 hIn
    · exact hge
  -- Step 2: Record final bucket `(curNode, off + (m - rem'), rem')` and tag remaining `rem'` pts.
  obtain ⟨y2, ey2, hy2Fr, _, hy2MemO, hy2B0, hy2B1, hy2B2, hy2B3⟩ :=
    exec_wspdWriteBucketCode (x := y1) (rNode := rtCurNode) (rLen := rtRem)
      (by decide) (by decide) (by decide) (by decide)
      ((hFr1 rwBktArr (by decide)).trans hBA) hBC1 hWO1 hCur1 hRem1
  set L0 := lists ⟨0, hd⟩
  obtain ⟨hL0ne, hL0nd, hL0bnd, hL0h, _, hL0links⟩ := hDLL1 ⟨0, hd⟩
  have hL0len : L0.length = rem' := hLLens1 ⟨0, hd⟩
  let y3 := y2.set rtPt (.inl (L0[0]'(by omega)))
  let y4 := y3.set rtI (.inl 0)
  let y5 := y4.set rtTmp (.inl 1)
  have ey3 : RExecWithin rWSPD (rLoad rtPt rwHead) y2 y3 1 := by
    have hh : y2.regs rwHead = .inl headBase :=
      (hy2Fr rwHead (by decide)).trans ((hFr1 rwHead (by decide)).trans hHead)
    have hm : y2.mem headBase = .inl (L0[0]'(by omega)) := by
      rw [hy2MemO _ (Or.inl (by omega))]
      simpa [List.head_eq_getElem hL0ne] using hL0h
    simpa [y3, hm] using exec_rLoad (d := rtPt) (a := rwHead) (x := y2) hh
  have ey4 : RExecWithin rWSPD (rConstNat rtI 0) y3 y4 1 := exec_rConstNat rtI 0 y3
  have ey5 : RExecWithin rWSPD (rConstNat rtTmp 1) y4 y5 1 := exec_rConstNat rtTmp 1 y4
  obtain ⟨y6, eFLoop, hy6Fr, hy6NN, hy6BC, hy6Tmp, hy6MemO, hy6Tag, hy6Untag⟩ :=
    exec_wspdTagLastBucketLoop (x := x) (y2 := y2) (y5 := y5) hNext hPB
      (by have h1 : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
          rw [Nat.one_mul] at h1; omega)
      hL0len hL0nd hL0bnd
      (fun k hk ↦ by
        rw [hy2MemO _ (Or.inl (by
          have h1 : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
          rw [Nat.one_mul] at h1
          have := hL0bnd _ (List.getElem_mem hk); omega))]
        simpa using (hL0links k hk).2)
      rfl
      (fun reg hreg ↦ by
        dsimp [y5, y4, y3]
        repeat rw [rdata_set_of_not_mem hreg (by decide)]
        rw [hy2Fr reg (fun hm ↦ hreg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> decide))]
        exact hFr1 reg hreg)
      (by dsimp [y5, y4, y3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          rw [hy2Fr rwNextNode (by decide), hNN1])
      (by dsimp [y5, y4, y3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          rw [hy2Fr rtRem (by decide), hRem1])
      (by dsimp [y5, y4, y3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          rw [hy2Fr rtBktCnt (by decide), hBC1])
      (rdata_set_regs_self _ _ _)
      (by dsimp [y5]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (fun _ ↦ by
        dsimp [y5, y4]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _)
  let y7 := y6.set rtBktCnt (.inl (bkts.length + 1))
  have ey7 : RExecWithin rWSPD (rNatAdd rtBktCnt rtBktCnt rtTmp) y6 y7 1 :=
    exec_rNatAdd hy6BC hy6Tmp
  -- Assemble final bucket list `bktsFinal = bkts ++ [lastBk]`.
  let lastBk : WSPDBucket := ⟨curNode, off + (m - rem'), rem', L0.toFinset⟩
  let bktsFinal := bkts ++ [lastBk]
  have hL0Take : L0.take rem' = L0 := List.take_of_length_le (by omega)
  have eTail := (eSplitLoop.seq (ey2.seq (ey3.seq (ey4.seq (ey5.seq (eFLoop.seq ey7)))))).mono
    (T₂ := ((50 * d + 150) * (m - rem') + 2) + 12 + 3 + (rem' * 7 + 2) + 1)
    (by omega)
  have eAll : RExecWithin rWSPD wspdPartialSplitCode x y7 ((78 * d + 190) * m + 40) :=
    (eDLL.seq (es1.seq (es2.seq (es3.seq (es4.seq eTail))))).mono (by
      have h1 : (50 * d + 150) * (m - rem') ≤ (50 * d + 150) * m :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith)
  have hy7Fr : ∀ reg, reg ∉ splitScratchRegs → y7.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [y7]; rw [rdata_set_of_not_mem hreg (by decide)]; exact hy6Fr reg hreg
  have hy7NN : y7.regs rwNextNode = .inl nn := by
    dsimp [y7]; rw [rdata_set_regs_of_ne _ (by decide), hy6NN]
  have hy7BC : y7.regs rtBktCnt = .inl bktsFinal.length := by simp [y7, bktsFinal]
  have hy7Mem : y7.mem = y6.mem := rfl
  clear_value s1 s2 s3 s4 y3 y4 y5 y7
  refine ⟨y7, nn, nmeta, bktsFinal, newInt, eAll, hy7Fr,
    fun a ha ↦ hy7Mem ▸ (hy6MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)).trans
      ((hy2MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega)).trans (hMemOut1 a ha)),
    fun u hu hne ↦ ⟨fun k hk ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans
        ((hy2MemO _ (Or.inr (by omega))).trans ((hOldTree1 u hu hne).1 k hk)),
      fun j ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans
        ((hy2MemO _ (Or.inr (by omega))).trans ((hOldTree1 u hu hne).2 j))⟩,
    by simp [bktsFinal, hNN1eq], by omega, hy7NN, hy7BC, hMetaEq01,
    by simp [bktsFinal, hIntLen1], hIntNd1, hIntRange1,
    fun u hu ↦ (hIntFin1 u hu).mono le_rfl (fun _ _ ↦ rfl)
      (by rcases hIntRange1 u hu with rfl | ⟨_, h2⟩ <;> omega)
      (fun k hk ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inr (by omega))))
      (fun j ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inr (by omega)))),
    by rcases hCur0In1 with ⟨h0, _⟩ | ⟨_, hIn⟩
       · omega
       · exact hIn,
    by simp [bktsFinal], by simp [bktsFinal]; omega,
    fun k hk ↦ by
      simp only [bktsFinal, List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        have hp := hBktsAt1 k hlt
        have hPres : ∀ (t : ℕ), t < 4 →
            y7.mem (bktArrBase + 4 * k + t) = y1.mem (bktArrBase + 4 * k + t) :=
          fun t ht ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inl (by omega)))
        exact ⟨(hPres 0 (by omega)).trans hp.1, (hPres 1 (by omega)).trans hp.2.1,
          (hPres 2 (by omega)).trans hp.2.2.1, (hPres 3 (by omega)).trans hp.2.2.2⟩
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, lastBk]
        have hPres : ∀ (t : ℕ), t < 4 → y7.mem (bktArrBase + 4 * bkts.length + t) =
            y2.mem (bktArrBase + 4 * bkts.length + t) :=
          fun t ht ↦ hy7Mem ▸ hy6MemO _ (Or.inr (by omega))
        exact ⟨(hPres 0 (by omega)).trans hy2B0, (hPres 1 (by omega)).trans hy2B1,
          (hPres 2 (by omega)).trans hy2B2, (hPres 3 (by omega)).trans hy2B3⟩,
    fun k hk ↦ by
      simp only [bktsFinal, List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9⟩ := hBktSpec1 k hlt
        refine ⟨h1, h2, h3, h4, h5, h7, h8, fun p hp ↦ ⟨(h9 p hp).1, ?_⟩⟩
        have hpNotL0 : p ∉ L0.take rem' := by
          rw [hL0Take]
          intro hm; exact Finset.disjoint_left.mp (hBktDisjAct1 k hlt) hp (List.mem_toFinset.mpr hm)
        have hpLt := (h9 p hp).1
        exact hy7Mem ▸ (hy6Untag p hpLt hpNotL0).trans
          ((hy2MemO _ (Or.inl (by omega))).trans (h9 p hp).2)
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, lastBk]
        refine ⟨hrem'Pos, hrem'Half, by rw [List.toFinset_card_of_nodup hL0nd, hL0len],
          hCurLtNN1, hCurGeNN0, hCurNotInt1, ?_, fun p hp ↦ ?_⟩
        · rw [hMetaCur1]
          exact idxPtsSet_eq_of_toFinset hL0bnd
            (fun q hq ↦ hL0bnd q (List.mem_toFinset.mp (Finset.mem_toList.mp hq)))
            (by ext q; simp)
        · have hpL := List.mem_toFinset.mp hp
          rcases List.getElem_of_mem hpL with ⟨t, ht, rfl⟩
          exact ⟨hL0bnd _ hpL, hy7Mem ▸ hy6Tag t (by omega)⟩,
    fun k₁ k₂ h1 h2 hne ↦ by
      simp only [bktsFinal, List.length_append, List.length_singleton] at h1 h2
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h1lt | rfl <;>
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2lt | rfl
      · rw [List.getElem_append_left h1lt, List.getElem_append_left h2lt]
        exact hBktDisj1 k₁ k₂ h1lt h2lt hne
      · rw [List.getElem_append_left h1lt, List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, lastBk]
        exact ⟨(hBktSpec1 k₁ h1lt).2.2.2.2.2.1, hBktDisjAct1 k₁ h1lt, Or.inl (hBktOff1 k₁ h1lt).2⟩
      · rw [List.getElem_append_right le_rfl, List.getElem_append_left h2lt]
        simp only [Nat.sub_self, List.getElem_singleton, lastBk]
        exact ⟨Ne.symm (hBktSpec1 k₂ h2lt).2.2.2.2.2.1, (hBktDisjAct1 k₂ h2lt).symm,
          Or.inr (hBktOff1 k₂ h2lt).2⟩
      · exact absurd rfl hne,
    fun k hk ↦ by
      simp only [bktsFinal, List.length_append, List.length_singleton] at hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · rw [List.getElem_append_left hlt]; have := hBktOff1 k hlt; exact ⟨this.1, by omega⟩
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, lastBk]; omega,
    fun p ↦ by
      rw [hPart1 p]
      constructor
      · rintro (hL | ⟨k, hk, hBk⟩)
        · refine ⟨bkts.length, by simp [bktsFinal], ?_⟩
          rw [List.getElem_append_right le_rfl]; simpa [lastBk] using hL
        · refine ⟨k, by simp [bktsFinal]; omega, ?_⟩
          rw [List.getElem_append_left hk]; exact hBk
      · rintro ⟨k, hk, hBk⟩
        simp only [bktsFinal, List.length_append, List.length_singleton] at hk
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
        · right; rw [List.getElem_append_left hlt] at hBk; exact ⟨k, hlt, hBk⟩
        · left; rw [List.getElem_append_right le_rfl] at hBk
          simpa [lastBk] using hBk,
    fun v hv1 hv2 ↦ by
      rcases hCovV1 v hv1 hv2 with rfl | hIn | ⟨k, hk, hEq⟩
      · right; refine ⟨bkts.length, by simp [bktsFinal], ?_⟩
        rw [List.getElem_append_right le_rfl]; simp [lastBk]
      · exact Or.inl hIn
      · right; refine ⟨k, by simp [bktsFinal]; omega, ?_⟩
        rw [List.getElem_append_left hk]; exact hEq,
    fun u₁ h1 u₂ h2 hne a b c e ha hb hc he ↦ by
      have hP : ∀ u, ∀ (t : ℕ), t < 4 →
          y7.mem (treeNodeBase + 4 * u + t) = y1.mem (treeNodeBase + 4 * u + t) :=
        fun u t _ ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inr (by omega)))
      rw [hP u₁ 1 (by omega)] at ha; rw [hP u₁ 2 (by omega)] at hb
      rw [hP u₂ 1 (by omega)] at hc; rw [hP u₂ 2 (by omega)] at he
      exact hChildDisj1 u₁ h1 u₂ h2 hne a b c e ha hb hc he,
    fun u hu a b ha hb ↦ by
      have hP : ∀ (t : ℕ), t < 4 →
          y7.mem (treeNodeBase + 4 * u + t) = y1.mem (treeNodeBase + 4 * u + t) :=
        fun t _ ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inr (by omega)))
      rw [hP 1 (by omega)] at ha; rw [hP 2 (by omega)] at hb
      exact hChildGe1 u hu a b ha hb,
    fun v hv1 hv2 ↦ by
      obtain ⟨u, huIn, huCh⟩ := hChildCov1 v hv1 hv2
      have hP : ∀ (t : ℕ), t < 4 →
          y7.mem (treeNodeBase + 4 * u + t) = y1.mem (treeNodeBase + 4 * u + t) :=
        fun t _ ↦ hy7Mem ▸ (hy6MemO _ (Or.inr (by omega))).trans (hy2MemO _ (Or.inr (by omega)))
      refine ⟨u, huIn, ?_⟩
      rcases huCh with h1 | h2
      · left; rw [hP 1 (by omega)]; exact h1
      · right; rw [hP 2 (by omega)]; exact h2⟩

end Papers.arxiv_2502_17600
