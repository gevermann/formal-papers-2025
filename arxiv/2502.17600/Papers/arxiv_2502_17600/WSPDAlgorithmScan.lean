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

public import Papers.arxiv_2502_17600.WSPDAlgorithmDLL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Longest-Axis Selection and Alternating Lockstep Scan (`arXiv:2502.17600`)

This module implements the bounding-box longest-axis finder and alternating lockstep scanner used
in Stage 2 of the Callahan–Kosaraju `O_d(n log n + s^d n)` WSPD algorithm (Lemma `callahan`,
`main.tex:440-442`).

## Main definitions

- `wspdFindLongestAxisCode`: finds the longest bounding-box axis `j*`, writes `bboxCenter` and
  `bboxMaxSide`, and returns `(j*, mid)` in `O(d)` steps.
- `wspdLockstepScanCode`: runs the alternating lockstep scan from `head[j*]` and `tail[j*]` to
  identify and copy the smaller half of size `1 ≤ cnt ≤ m / 2` into `smallBuf` in `O(cnt)` steps.

## Main results

- `exec_wspdFindLongestAxisCode`, `exec_wspdLockstepScanCode`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Subroutine 3: `wspdFindLongestAxisCode` (`O(d)`) -/

/-- Find the longest bounding-box axis `rtBestJ` and midpoint `rtBestMid` of the current active
set represented by `(rwHead, rwTail)`, and store `bboxCenter` at `rwTreeCtr + rtCurNode * d + j`
and `bboxMaxSide` at `rwTreeNode + 4 * rtCurNode + 3`. -/
def wspdFindLongestAxisCode : RCode rWSPD :=
  .seq (rConstNat rtJ 0)
  (.seq (rConstInt rtSzSmall (-1))
  (.seq (rConstNat rtBestJ 0)
  (.seq (rConstInt rtBestMid 0)
  (.seq (rConstInt rtPt 2)
  (.seq (rConstNat rtR 1)
  (.seq (rNatMul rtRow rtCurNode rwD)
  (.seq (rNatAdd rtRow rwTreeCtr rtRow)
  (.seq (.loop (tNatLt rtJ rwD)
    (.seq (rNatAdd rtAddr rwHead rtJ)
    (.seq (rLoad rtI rtAddr)
    (.seq (rNatMul rtAddr rtI rwD)
    (.seq (rNatAdd rtAddr rtAddr rtJ)
    (.seq (rLoad rtVal1 rtAddr)
    (.seq (rNatAdd rtAddr rwTail rtJ)
    (.seq (rLoad rtI rtAddr)
    (.seq (rNatMul rtAddr rtI rwD)
    (.seq (rNatAdd rtAddr rtAddr rtJ)
    (.seq (rLoad rtVal2 rtAddr)
    (.seq (rRealAdd rtTmp rtVal1 rtVal2)
    (.seq (rRealDiv rtTmp rtTmp rtPt)
    (.seq (rNatAdd rtAddr rtRow rtJ)
    (.seq (rStore rtAddr rtTmp)
    (.seq (rRealSub rtVal2 rtVal2 rtVal1)
    (.seq (.branch (tRealLt rtSzSmall rtVal2)
            (.seq (rCopy rtSzSmall rtVal2)
            (.seq (rCopy rtBestJ rtJ)
                  (rCopy rtBestMid rtTmp)))
            .skip)
          (rNatAdd rtJ rtJ rtR))))))))))))))))))
  (.seq (rConstNat rtI 4)
  (.seq (rNatMul rtAddr rtCurNode rtI)
  (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
  (.seq (rConstNat rtI 3)
  (.seq (rNatAdd rtAddr rtAddr rtI)
        (rStore rtAddr rtSzSmall))))))))))))))

theorem exec_wspdFindLongestAxisCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {pts : List (Point d)} {headBase tailBase treeNodeBase treeCtrBase curNode : ℕ}
    {Pset : Finset (Point d)} (hPne : Pset.Nonempty)
    {lists : Fin d → List ℕ}
    (hD : x.regs rwD = .inl d)
    (hHead : x.regs rwHead = .inl headBase)
    (hTail : x.regs rwTail = .inl tailBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hCur : x.regs rtCurNode = .inl curNode)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hHeads : ∀ j : Fin d, ∃ hne : lists j ≠ [],
      x.mem (headBase + j.val) = .inl ((lists j).head hne) ∧
      x.mem (tailBase + j.val) = .inl ((lists j).getLast hne) ∧
      (∀ idx ∈ lists j, idx < pts.length) ∧
      idxPtsSet pts (lists j) = Pset ∧
      (lists j).Pairwise fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0))
    (hDisjPtsTN : pts.length * d ≤ treeNodeBase)
    (hDisjHeadTN : headBase + d ≤ treeNodeBase)
    (hDisjTailTN : tailBase + d ≤ treeNodeBase)
    (hDisjTNTC : treeNodeBase + 4 * curNode + 4 ≤ treeCtrBase) :
    ∃ (y : RData rWSPD) (jBest : Fin d),
      RExecWithin rWSPD wspdFindLongestAxisCode x y (23 * d + 18) ∧
      (∀ reg, reg ∉ ([rtBestJ, rtBestMid, rtSzSmall, rtPt, rtJ, rtI, rtR, rtRow,
        rtAddr, rtTmp, rtVal1, rtVal2] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, a ≠ treeNodeBase + 4 * curNode + 3 →
        (a < treeCtrBase + curNode * d ∨ treeCtrBase + curNode * d + d ≤ a) →
        y.mem a = x.mem a) ∧
      y.regs rtBestJ = .inl jBest.val ∧
      y.regs rtBestMid = .inr ((bboxLo Pset hPne jBest + bboxHi Pset hPne jBest) / 2) ∧
      bboxSide Pset hPne jBest = bboxMaxSide hd Pset hPne ∧
      y.mem (treeNodeBase + 4 * curNode + 3) = .inr (bboxMaxSide hd Pset hPne) ∧
      (∀ j : Fin d, y.mem (treeCtrBase + curNode * d + j.val) = .inr (bboxCenter Pset hPne j)) := by
  let S : List (Fin rWSPD) :=
    [rtBestJ, rtBestMid, rtSzSmall, rtPt, rtJ, rtI, rtR, rtRow, rtAddr, rtTmp, rtVal1, rtVal2]
  have hBBox : ∀ j : Fin d,
      ∃ (pLo pHi : ℕ) (hLoLt : pLo < pts.length) (hHiLt : pHi < pts.length),
        x.mem (headBase + j.val) = .inl pLo ∧
        x.mem (tailBase + j.val) = .inl pHi ∧
        (pts[pLo]'hLoLt) j = bboxLo Pset hPne j ∧
        (pts[pHi]'hHiLt) j = bboxHi Pset hPne j := by
    intro j
    obtain ⟨hne, hh, ht, hbnd, hset, hsort⟩ := hHeads j
    have hLo := bboxLo_eq_head hne hbnd j hsort
    have hHi := bboxHi_eq_getLast hne hbnd j hsort
    refine ⟨(lists j).head hne, (lists j).getLast hne,
      hbnd _ (List.head_mem hne), hbnd _ (List.getLast_mem hne), hh, ht, ?_, ?_⟩
    · simpa [hset] using hLo.symm
    · simpa [hset] using hHi.symm
  let x1 := x.set rtJ (.inl 0)
  let x2 := x1.set rtSzSmall (.inr (-1 : ℝ))
  let x3 := x2.set rtBestJ (.inl 0)
  let x4 := x3.set rtBestMid (.inr (0 : ℝ))
  let x5 := x4.set rtPt (.inr (2 : ℝ))
  let x6 := x5.set rtR (.inl 1)
  let x7 := x6.set rtRow (.inl (curNode * d))
  let x8 := x7.set rtRow (.inl (treeCtrBase + curNode * d))
  have e1 := exec_rConstNat rtJ 0 x
  have e2 : RExecWithin rWSPD (rConstInt rtSzSmall (-1)) x1 x2 1 := by
    simpa [x2] using exec_rConstInt rtSzSmall (-1) x1
  have e3 := exec_rConstNat rtBestJ 0 x2
  have e4 : RExecWithin rWSPD (rConstInt rtBestMid 0) x3 x4 1 := by
    simpa [x4] using exec_rConstInt rtBestMid 0 x3
  have e5 : RExecWithin rWSPD (rConstInt rtPt 2) x4 x5 1 := by
    simpa [x5] using exec_rConstInt rtPt 2 x4
  have e6 := exec_rConstNat rtR 1 x5
  have e7 : RExecWithin rWSPD (rNatMul rtRow rtCurNode rwD) x6 x7 1 :=
    exec_rNatMul
      (by dsimp [x6, x5, x4, x3, x2,
        x1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hCur)
      (by dsimp [x6, x5, x4, x3, x2, x1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hD)
  have e8 : RExecWithin rWSPD (rNatAdd rtRow rwTreeCtr rtRow) x7 x8 1 :=
    exec_rNatAdd
      (by dsimp [x7, x6, x5, x4, x3, x2, x1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hTC)
      (rdata_set_regs_self _ _ _)
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rtPt = .inr (2 : ℝ) ∧
    st.regs rtR = .inl 1 ∧
    st.regs rtRow = .inl (treeCtrBase + curNode * d) ∧
    (∀ a, a < treeCtrBase + curNode * d ∨ treeCtrBase + curNode * d + d ≤ a →
      st.mem a = x.mem a) ∧
    ∃ c ≤ d,
      st.regs rtJ = .inl c ∧
      (∀ j : Fin d, j.val < c →
        st.mem (treeCtrBase + curNode * d + j.val) = .inr (bboxCenter Pset hPne j)) ∧
      ((c = 0 ∧ st.regs rtSzSmall = .inr (-1 : ℝ)) ∨
        (0 < c ∧ ∃ (jB : Fin d), jB.val < c ∧
          st.regs rtBestJ = .inl jB.val ∧
          st.regs rtBestMid = .inr ((bboxLo Pset hPne jB + bboxHi Pset hPne jB) / 2) ∧
          st.regs rtSzSmall = .inr (bboxSide Pset hPne jB) ∧
          ∀ j : Fin d, j.val < c → bboxSide Pset hPne j ≤ bboxSide Pset hPne jB))
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rtJ with
    | .inl c => d - c
    | _ => 0
  have hPx8 : P x8 :=
    ⟨fun reg hreg ↦ by
        dsimp [x8, x7, x6, x5, x4, x3, x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      by dsimp [x8, x7, x6, x5]
         repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      by dsimp [x8, x7, x6]
         repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      rdata_set_regs_self _ _ _, fun _ _ ↦ rfl, 0, Nat.zero_le d,
      by dsimp [x8, x7, x6, x5, x4, x3, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      fun _ h ↦ by omega,
      Or.inl ⟨rfl, by dsimp [x8, x7, x6, x5, x4, x3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                      exact rdata_set_regs_self _ _ _⟩⟩
  have hμx8 : μ x8 = d := by
    have hj : x8.regs rtJ = .inl 0 := by
      dsimp [x8, x7, x6, x5, x4, x3, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    simp [μ, hj]
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rtJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rtAddr rwHead rtJ)
        (.seq (rLoad rtI rtAddr)
        (.seq (rNatMul rtAddr rtI rwD)
        (.seq (rNatAdd rtAddr rtAddr rtJ)
        (.seq (rLoad rtVal1 rtAddr)
        (.seq (rNatAdd rtAddr rwTail rtJ)
        (.seq (rLoad rtI rtAddr)
        (.seq (rNatMul rtAddr rtI rwD)
        (.seq (rNatAdd rtAddr rtAddr rtJ)
        (.seq (rLoad rtVal2 rtAddr)
        (.seq (rRealAdd rtTmp rtVal1 rtVal2)
        (.seq (rRealDiv rtTmp rtTmp rtPt)
        (.seq (rNatAdd rtAddr rtRow rtJ)
        (.seq (rStore rtAddr rtTmp)
        (.seq (rRealSub rtVal2 rtVal2 rtVal1)
        (.seq (.branch (tRealLt rtSzSmall rtVal2)
                (.seq (rCopy rtSzSmall rtVal2)
                (.seq (rCopy rtBestJ rtJ)
                      (rCopy rtBestMid rtTmp)))
                .skip)
              (rNatAdd rtJ rtJ rtR))))))))))))))))) st st' 21 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hPt2, hR1, hRow, hMemOut, c, hcLe, hJ_st, hCtr, hBest⟩ hTest
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hHead_st : st.regs rwHead = .inl headBase := (hFr rwHead (by decide)).trans hHead
    have hTail_st : st.regs rwTail = .inl tailBase := (hFr rwTail (by decide)).trans hTail
    have hcLt : c < d := (holds_tNatLt hJ_st hD_st).mp hTest
    let jc : Fin d := ⟨c, hcLt⟩
    obtain ⟨pLo, pHi, hLoLt, hHiLt, hLoMem, hHiMem, hLoEq, hHiEq⟩ := hBBox jc
    set loV : ℝ := bboxLo Pset hPne jc
    set hiV : ℝ := bboxHi Pset hPne jc
    set ctrV : ℝ := (loV + hiV) / 2
    set sideV : ℝ := bboxSide Pset hPne jc
    have hSideEq : hiV - loV = sideV := (bboxSide_eq Pset hPne jc).symm
    have hCtrEq : ctrV = bboxCenter Pset hPne jc := (bboxCenter_apply Pset hPne jc).symm
    have hPtsSt : WSPDPtsAt st.mem 0 pts :=
      hPts.agree fun a _ ha2 ↦ hMemOut a (Or.inl (by omega))
    let a1 := st.set rtAddr (.inl (headBase + c))
    let a2 := a1.set rtI (.inl pLo)
    let a3 := a2.set rtAddr (.inl (pLo * d))
    let a4 := a3.set rtAddr (.inl (pLo * d + c))
    let a5 := a4.set rtVal1 (.inr loV)
    let a6 := a5.set rtAddr (.inl (tailBase + c))
    let a7 := a6.set rtI (.inl pHi)
    let a8 := a7.set rtAddr (.inl (pHi * d))
    let a9 := a8.set rtAddr (.inl (pHi * d + c))
    let a10 := a9.set rtVal2 (.inr hiV)
    let a11 := a10.set rtTmp (.inr (loV + hiV))
    let a12 := a11.set rtTmp (.inr ctrV)
    let a13 := a12.set rtAddr (.inl (treeCtrBase + curNode * d + c))
    let a14 := a13.write (treeCtrBase + curNode * d + c) (.inr ctrV)
    let a15 := a14.set rtVal2 (.inr sideV)
    have ea1 : RExecWithin rWSPD (rNatAdd rtAddr rwHead rtJ) st a1 1 :=
      exec_rNatAdd hHead_st hJ_st
    have ea2 : RExecWithin rWSPD (rLoad rtI rtAddr) a1 a2 1 := by
      have hm : a1.mem (headBase + c) = .inl pLo := by
        rw [show a1.mem = st.mem from rfl, hMemOut _ (Or.inl (by omega))]; exact hLoMem
      simpa [a2, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x := a1) (rdata_set_regs_self _ _ _)
    have ea3 : RExecWithin rWSPD (rNatMul rtAddr rtI rwD) a2 a3 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hD_st)
    have ea4 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtJ) a3 a4 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea5 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) a4 a5 1 := by
      have hm : a4.mem (pLo * d + c) = .inr loV := by
        rw [show a4.mem = st.mem from rfl]
        simpa [loV, jc, ← hLoEq] using hPtsSt pLo hLoLt jc
      simpa [a5, hm] using exec_rLoad (d := rtVal1) (a := rtAddr) (x :=
        a4) (rdata_set_regs_self _ _ _)
    have ea6 : RExecWithin rWSPD (rNatAdd rtAddr rwTail rtJ) a5 a6 1 :=
      exec_rNatAdd
        (by dsimp [a5, a4, a3, a2,
          a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hTail_st)
        (by dsimp [a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea7 : RExecWithin rWSPD (rLoad rtI rtAddr) a6 a7 1 := by
      have hm : a6.mem (tailBase + c) = .inl pHi := by
        rw [show a6.mem = st.mem from rfl, hMemOut _ (Or.inl (by omega))]; exact hHiMem
      simpa [a7, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x := a6) (rdata_set_regs_self _ _ _)
    have ea8 : RExecWithin rWSPD (rNatMul rtAddr rtI rwD) a7 a8 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [a7, a6, a5, a4, a3, a2,
          a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hD_st)
    have ea9 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtJ) a8 a9 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a8, a7, a6, a5, a4, a3, a2,
          a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea10 : RExecWithin rWSPD (rLoad rtVal2 rtAddr) a9 a10 1 := by
      have hm : a9.mem (pHi * d + c) = .inr hiV := by
        rw [show a9.mem = st.mem from rfl]
        simpa [hiV, jc, ← hHiEq] using hPtsSt pHi hHiLt jc
      simpa [a10, hm] using exec_rLoad (d := rtVal2) (a := rtAddr) (x :=
        a9) (rdata_set_regs_self _ _ _)
    have ha10V1 : a10.regs rtVal1 = .inr loV := by
      dsimp [a10, a9, a8, a7, a6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ea11 : RExecWithin rWSPD (rRealAdd rtTmp rtVal1 rtVal2) a10 a11 1 :=
      exec_rRealAdd ha10V1 (rdata_set_regs_self _ _ _)
    have ea12 : RExecWithin rWSPD (rRealDiv rtTmp rtTmp rtPt) a11 a12 1 :=
      exec_rRealDiv (rdata_set_regs_self _ _ _)
        (by dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hPt2)
        (by norm_num)
    have ea13 : RExecWithin rWSPD (rNatAdd rtAddr rtRow rtJ) a12 a13 1 :=
      exec_rNatAdd
        (by dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hRow)
        (by dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea14 : RExecWithin rWSPD (rStore rtAddr rtTmp) a13 a14 1 := by
      have ht : a13.regs rtTmp = .inr ctrV := by
        dsimp [a13]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [a14, ht] using exec_rStore (a := rtAddr) (s := rtTmp) (x :=
        a13) (rdata_set_regs_self _ _ _)
    have ea15 : RExecWithin rWSPD (rRealSub rtVal2 rtVal2 rtVal1) a14 a15 1 := by
      have hv2 : a14.regs rtVal2 = .inr hiV := by
        dsimp [a14, a13, a12, a11]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have hv1 : a14.regs rtVal1 = .inr loV := by
        dsimp [a14, a13, a12, a11, a10, a9, a8, a7, a6]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      simpa [a15, hSideEq] using exec_rRealSub (d := rtVal2) hv2 hv1
    have ha15Fr : ∀ reg, reg ∉ S → a15.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
                | rw [rdata_write_regs]
                | rw [rdata_set_of_not_mem hreg (by decide)])
      exact hFr reg hreg
    have ha15Keep : ∀ reg ∈ ([rtBestJ, rtBestMid, rtSzSmall, rtPt, rtJ, rtR,
      rtRow] : List (Fin rWSPD)),
        a15.regs reg = st.regs reg := fun reg hm ↦ by
      dsimp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    have ha15Tmp : a15.regs rtTmp = .inr ctrV := by
      dsimp [a15, a14, a13]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs,
        rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    have ha15Val2 : a15.regs rtVal2 = .inr sideV := rdata_set_regs_self _ _ _
    have ha15Mem : a15.mem =
      Function.update st.mem (treeCtrBase + curNode * d + c) (.inr ctrV) := by
      simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
        Cslib.GenericRAM.Data.write]
    clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    -- Branch on `rtSzSmall < rtVal2`.
    have hSideNonneg : 0 ≤ sideV := bboxSide_nonneg hPne jc
    have hBr : ∃ (b : RData rWSPD) (jB' : Fin d),
        RExecWithin rWSPD
          (.branch (tRealLt rtSzSmall rtVal2)
            (.seq (rCopy rtSzSmall rtVal2)
            (.seq (rCopy rtBestJ rtJ)
                  (rCopy rtBestMid rtTmp)))
            .skip) a15 b 5 ∧
        b.mem = a15.mem ∧
        (∀ reg, reg ∉ S → b.regs reg = x.regs reg) ∧
        b.regs rtPt = .inr (2 : ℝ) ∧ b.regs rtR = .inl 1 ∧
        b.regs rtRow = .inl (treeCtrBase + curNode * d) ∧ b.regs rtJ = .inl c ∧
        jB'.val < c + 1 ∧
        b.regs rtBestJ = .inl jB'.val ∧
        b.regs rtBestMid = .inr ((bboxLo Pset hPne jB' + bboxHi Pset hPne jB') / 2) ∧
        b.regs rtSzSmall = .inr (bboxSide Pset hPne jB') ∧
        (∀ j : Fin d, j.val < c + 1 → bboxSide Pset hPne j ≤ bboxSide Pset hPne jB') := by
      have hDoTake : ∀ {curBest : ℝ}, a15.regs rtSzSmall = .inr curBest → curBest < sideV →
          ∃ b : RData rWSPD,
            RExecWithin rWSPD
              (.branch (tRealLt rtSzSmall rtVal2)
                (.seq (rCopy rtSzSmall rtVal2)
                (.seq (rCopy rtBestJ rtJ)
                      (rCopy rtBestMid rtTmp)))
                .skip) a15 b 5 ∧
            b.mem = a15.mem ∧
            (∀ reg, reg ∉ S → b.regs reg = x.regs reg) ∧
            b.regs rtPt = .inr (2 : ℝ) ∧ b.regs rtR = .inl 1 ∧
            b.regs rtRow = .inl (treeCtrBase + curNode * d) ∧ b.regs rtJ = .inl c ∧
            b.regs rtBestJ = .inl c ∧ b.regs rtBestMid = .inr ctrV ∧
            b.regs rtSzSmall = .inr sideV := by
        intro curBest hSz hLt
        have hHold := (holds_tRealLt hSz ha15Val2).mpr hLt
        let u1 := a15.set rtSzSmall (.inr sideV)
        let u2 := u1.set rtBestJ (.inl c)
        let u3 := u2.set rtBestMid (.inr ctrV)
        have eu1 : RExecWithin rWSPD (rCopy rtSzSmall rtVal2) a15 u1 1 := by
          simpa [u1, ha15Val2] using exec_rCopy rtSzSmall rtVal2 a15
        have eu2 : RExecWithin rWSPD (rCopy rtBestJ rtJ) u1 u2 1 := by
          have hj : u1.regs rtJ = .inl c := by
            dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), ha15Keep rtJ (by simp), hJ_st]
          simpa [u2, hj] using exec_rCopy rtBestJ rtJ u1
        have eu3 : RExecWithin rWSPD (rCopy rtBestMid rtTmp) u2 u3 1 := by
          have ht : u2.regs rtTmp = .inr ctrV := by
            dsimp [u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha15Tmp
          simpa [u3, ht] using exec_rCopy rtBestMid rtTmp u2
        exact ⟨u3,
          (Cslib.Program.ExecWithin.branch_pos hHold (eu1.seq (eu2.seq eu3))).mono (by omega),
          rfl, fun reg hreg ↦ by
            dsimp [u3, u2, u1]
            repeat rw [rdata_set_of_not_mem hreg (by decide)]
            exact ha15Fr reg hreg,
          by dsimp [u3, u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             rw [ha15Keep rtPt (by simp), hPt2],
          by dsimp [u3, u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             rw [ha15Keep rtR (by simp), hR1],
          by dsimp [u3, u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             rw [ha15Keep rtRow (by simp), hRow],
          by dsimp [u3, u2, u1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             rw [ha15Keep rtJ (by simp), hJ_st],
          by dsimp [u3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
          rdata_set_regs_self _ _ _,
          by dsimp [u3, u2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             exact rdata_set_regs_self _ _ _⟩
      rcases hBest with ⟨rfl, hSz0⟩ | ⟨hcPos, jB, hjBLt, hjBReg, hjBMid, hjBSz, hjBMax⟩
      · have hSz15 : a15.regs rtSzSmall = .inr (-1 : ℝ) := by
          rw [ha15Keep rtSzSmall (by simp), hSz0]
        obtain ⟨b, eb, hbMem, hbFr, hbPt, hbR, hbRow, hbJ, hbBJ, hbBM, hbBS⟩ :=
          hDoTake hSz15 (by linarith)
        refine ⟨b, jc, eb, hbMem, hbFr, hbPt, hbR, hbRow, hbJ, by simp [jc], hbBJ, hbBM, hbBS,
          fun j hj ↦ ?_⟩
        have heq : j = jc := Fin.ext (by simp [jc]; omega)
        subst heq; exact le_rfl
      · have hSz15 : a15.regs rtSzSmall = .inr (bboxSide Pset hPne jB) := by
          rw [ha15Keep rtSzSmall (by simp), hjBSz]
        by_cases hlt : bboxSide Pset hPne jB < sideV
        · obtain ⟨b, eb, hbMem, hbFr, hbPt, hbR, hbRow, hbJ, hbBJ, hbBM, hbBS⟩ := hDoTake hSz15 hlt
          refine ⟨b, jc, eb, hbMem, hbFr, hbPt, hbR, hbRow, hbJ, by simp [jc], hbBJ, hbBM, hbBS,
            fun j hj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjLt | hjEq
          · exact le_trans (hjBMax j hjLt) (le_of_lt hlt)
          · have heq : j = jc := Fin.ext hjEq; subst heq; exact le_rfl
        · have hNHold : ¬ (realRAMIS rWSPD).Holds (tRealLt rtSzSmall rtVal2) a15 := by
            rw [holds_tRealLt hSz15 ha15Val2]; exact hlt
          refine ⟨a15, jB,
            (Cslib.Program.ExecWithin.branch_neg hNHold (.skip (T := 0))).mono (by omega),
            rfl, ha15Fr, (ha15Keep rtPt (by simp)).trans hPt2,
            (ha15Keep rtR (by simp)).trans hR1, (ha15Keep rtRow (by simp)).trans hRow,
            (ha15Keep rtJ (by simp)).trans hJ_st, Nat.lt_succ_of_lt hjBLt,
            (ha15Keep rtBestJ (by simp)).trans hjBReg,
            (ha15Keep rtBestMid (by simp)).trans hjBMid, hSz15, fun j hj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjLt | hjEq
          · exact hjBMax j hjLt
          · have heq : j = jc := Fin.ext hjEq; subst heq; exact not_lt.mp hlt
    obtain ⟨b, jB', eb, hbMem, hbFr, hbPt, hbR, hbRow, hbJ, hjB'Lt, hbBJ, hbBM, hbBS, hjB'Max⟩ :=
      hBr
    let bNext := b.set rtJ (.inl (c + 1))
    have eStep := exec_rNatAdd (d := rtJ) hbJ hbR
    have eMid := (ea9.seq (ea10.seq (ea11.seq (ea12.seq (ea13.seq (ea14.seq (ea15.seq
      (eb.seq eStep)))))))).mono (T₂ := 13) (by omega)
    refine ⟨bNext, (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq
      (ea8.seq eMid)))))))).mono (T₂ := 21) (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [bNext]
          rw [rdata_set_of_not_mem hreg (by decide)]
          exact hbFr reg hreg,
        by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbPt],
        by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbR],
        by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbRow],
        fun a ha ↦ by
          change b.mem a = x.mem a
          have hne : a ≠ treeCtrBase + curNode * d + c := by omega
          rw [hbMem, ha15Mem, Function.update_of_ne hne]
          exact hMemOut a ha,
        c + 1, hcLt, rdata_set_regs_self _ _ _, fun j hj ↦ ?_,
        Or.inr ⟨Nat.succ_pos c, jB', hjB'Lt,
          by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbBJ],
          by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbBM],
          by dsimp [bNext]; rw [rdata_set_regs_of_ne _ (by decide), hbBS], hjB'Max⟩⟩
      change b.mem _ = _
      rw [hbMem, ha15Mem]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · have hne : treeCtrBase + curNode * d + j.val ≠ treeCtrBase + curNode * d + c := by omega
        rw [Function.update_of_ne hne]; exact hCtr j hlt
      · have hjEq : j = jc := Fin.ext heq; subst j
        rw [Function.update_self, hCtrEq]
    · simp only [μ, hJ_st, bNext, rdata_set_regs_self]; omega
  obtain ⟨y0, eLoop, ⟨hFr0, _, _, _, hMem0, c, hcLe, hJ0, hCtr0, hBest0⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx8
  have hD0 : y0.regs rwD = .inl d := (hFr0 rwD (by decide)).trans hD
  have hcEq : c = d := by
    have : ¬ c < d := fun h ↦ hExit ((holds_tNatLt hJ0 hD0).mpr h)
    omega
  subst c
  rcases hBest0 with ⟨h0, _⟩ | ⟨_, jBest, _, hBJ0, hBM0, hBS0, hMax0⟩
  · omega
  have hSideEqMax : bboxSide Pset hPne jBest = bboxMaxSide hd Pset hPne := by
    apply le_antisymm (bboxSide_le_bboxMaxSide hd hPne jBest)
    obtain ⟨j', hj'⟩ := exists_axis_bboxMaxSide hd hPne
    rw [← hj']; exact hMax0 j' j'.isLt
  -- Write `bboxMaxSide` to `mem[treeNodeBase + 4 * curNode + 3]`.
  let z1 := y0.set rtI (.inl 4)
  let z2 := z1.set rtAddr (.inl (curNode * 4))
  let z3 := z2.set rtAddr (.inl (treeNodeBase + curNode * 4))
  let z4 := z3.set rtI (.inl 3)
  let z5 := z4.set rtAddr (.inl (treeNodeBase + curNode * 4 + 3))
  let z6 := z5.write (treeNodeBase + curNode * 4 + 3) (.inr (bboxSide Pset hPne jBest))
  have ez1 := exec_rConstNat rtI 4 y0
  have ez2 : RExecWithin rWSPD (rNatMul rtAddr rtCurNode rtI) z1 z2 1 :=
    exec_rNatMul
      (by dsimp [z1]; rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hFr0 rtCurNode (by decide)).trans hCur)
      (rdata_set_regs_self _ _ _)
  have ez3 : RExecWithin rWSPD (rNatAdd rtAddr rwTreeNode rtAddr) z2 z3 1 :=
    exec_rNatAdd
      (by dsimp [z2, z1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hFr0 rwTreeNode (by decide)).trans hTN)
      (rdata_set_regs_self _ _ _)
  have ez4 := exec_rConstNat rtI 3 z3
  have ez5 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) z4 z5 1 :=
    exec_rNatAdd (by dsimp [z4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (rdata_set_regs_self _ _ _)
  have ez6 : RExecWithin rWSPD (rStore rtAddr rtSzSmall) z5 z6 1 := by
    have hs : z5.regs rtSzSmall = .inr (bboxSide Pset hPne jBest) := by
      dsimp [z5, z4, z3, z2, z1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hBS0
    simpa [z6, hs] using exec_rStore (a := rtAddr) (s := rtSzSmall) (x :=
      z5) (rdata_set_regs_self _ _ _)
  have h4eq : curNode * 4 = 4 * curNode := Nat.mul_comm _ _
  refine ⟨z6, jBest, ?_, fun reg hreg ↦ by
      dsimp [z6, z5, z4, z3, z2, z1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hFr0 reg hreg,
    fun a ha1 ha2 ↦ by
      dsimp [z6, z5, z4, z3, z2, z1]
      rw [rdata_write_mem_of_ne _ (by omega)]
      exact hMem0 a ha2,
    by dsimp [z6, z5, z4, z3, z2, z1]
       repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact hBJ0,
    by dsimp [z6, z5, z4, z3, z2, z1]
       repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact hBM0,
    hSideEqMax,
    by dsimp [z6]; rw [← h4eq, rdata_write_mem_self, hSideEqMax],
    fun j ↦ by
      dsimp [z6, z5, z4, z3, z2, z1]
      rw [rdata_write_mem_of_ne _ (by omega)]
      exact hCtr0 j j.isLt⟩
  have eTail := (eLoop.seq (ez1.seq (ez2.seq (ez3.seq (ez4.seq (ez5.seq ez6)))))).mono
    (T₂ := d * 23 + 8) (by rw [hμx8])
  exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq eTail)))))))).mono
    (by omega)

/-! ### Subroutine 4: `wspdLockstepScanCode` (`O(szSmall)`) -/

/-- Alternating lockstep scan from `head[rtBestJ]` and `tail[rtBestJ]` at threshold `rtBestMid`.
Outputs `rtSzSmall = cnt` (`1 ≤ cnt ≤ m / 2`), `rtLeftSmall ∈ {0, 1}`, and stores the `cnt` point
indices of the smaller side into `mem[rwSmallBuf .. rwSmallBuf + cnt)`. -/
def wspdLockstepScanCode : RCode rWSPD :=
  .seq (rNatMul rtRow rtBestJ rwN)
  (.seq (rNatAdd rtAddr rwHead rtBestJ)
  (.seq (rLoad rtI rtAddr)
  (.seq (rNatAdd rtAddr rwTail rtBestJ)
  (.seq (rLoad rtR rtAddr)
  (.seq (rConstNat rtSzSmall 0)
  (.seq (rConstNat rtPt 1)
  (.seq (rConstNat rtLeftSmall 1)
  (.seq (.loop (tNatEq rtLeftSmall rtPt)
    (.seq (rNatMul rtAddr rtI rwD)
    (.seq (rNatAdd rtAddr rtAddr rtBestJ)
    (.seq (rLoad rtVal1 rtAddr)
    (.seq (rNatMul rtAddr rtR rwD)
    (.seq (rNatAdd rtAddr rtAddr rtBestJ)
    (.seq (rLoad rtVal2 rtAddr)
    (.branch (tRealLt rtVal1 rtBestMid)
      (.branch (tRealLe rtBestMid rtVal2)
        (.seq (rNatAdd rtAddr rwNext rtRow)
        (.seq (rNatAdd rtAddr rtAddr rtI)
        (.seq (rLoad rtI rtAddr)
        (.seq (rNatAdd rtAddr rwPrev rtRow)
        (.seq (rNatAdd rtAddr rtAddr rtR)
        (.seq (rLoad rtR rtAddr)
              (rNatAdd rtSzSmall rtSzSmall rtPt)))))))
        (rConstNat rtLeftSmall 0))
      (rConstNat rtLeftSmall 0)))))))))
  (.seq (rNatMul rtAddr rtI rwD)
  (.seq (rNatAdd rtAddr rtAddr rtBestJ)
  (.seq (rLoad rtVal1 rtAddr)
  (.branch (tRealLt rtVal1 rtBestMid)
    -- Right side is smaller (`leftSmall = 0`): copy `cnt` elements from `tail[j*]` via `prev`.
    (.seq (rConstNat rtLeftSmall 0)
    (.seq (rNatAdd rtAddr rwTail rtBestJ)
    (.seq (rLoad rtR rtAddr)
    (.seq (rConstNat rtI 0)
    (.loop (tNatLt rtI rtSzSmall)
      (.seq (rNatAdd rtAddr rwSmallBuf rtI)
      (.seq (rStore rtAddr rtR)
      (.seq (rNatAdd rtAddr rwPrev rtRow)
      (.seq (rNatAdd rtAddr rtAddr rtR)
      (.seq (rLoad rtR rtAddr)
            (rNatAdd rtI rtI rtPt)))))))))))
    -- Left side is smaller (`leftSmall = 1`): copy `cnt` elements from `head[j*]` via `next`.
    (.seq (rConstNat rtLeftSmall 1)
    (.seq (rNatAdd rtAddr rwHead rtBestJ)
    (.seq (rLoad rtR rtAddr)
    (.seq (rConstNat rtI 0)
    (.loop (tNatLt rtI rtSzSmall)
      (.seq (rNatAdd rtAddr rwSmallBuf rtI)
      (.seq (rStore rtAddr rtR)
      (.seq (rNatAdd rtAddr rwNext rtRow)
      (.seq (rNatAdd rtAddr rtAddr rtR)
      (.seq (rLoad rtR rtAddr)
            (rNatAdd rtI rtI rtPt)))))))))))))))))))))))

theorem exec_wspdLockstepScanCode {d : ℕ} {x : RData rWSPD} {pts : List (Point d)}
    {n prevBase nextBase headBase tailBase smallBufBase : ℕ}
    {jBest : Fin d} {mid : ℝ} {L : List ℕ}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase)
    (hJ : x.regs rtBestJ = .inl jBest.val)
    (hMid : x.regs rtBestMid = .inr mid)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDLL : OneDLLAt x.mem prevBase nextBase headBase tailBase n jBest.val L)
    (hBound : ∀ p ∈ L, p < pts.length)
    (hSort : L.Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) jBest else 0) ≤
      (if h : b < pts.length then (pts[b]'h) jBest else 0))
    (hStrictLo : ∀ hne : L ≠ [], (pts[L.head hne]'(hBound _ (List.head_mem hne))) jBest < mid)
    (hStrictHi : ∀ hne : L ≠ [], mid < (pts[L.getLast hne]'(hBound _ (List.getLast_mem hne))) jBest)
    (hDisjSB : pts.length * d ≤ smallBufBase ∧ prevBase + d * n ≤ smallBufBase ∧
      nextBase + d * n ≤ smallBufBase ∧ headBase + d ≤ smallBufBase ∧
      tailBase + d ≤ smallBufBase) :
    ∃ (y : RData rWSPD) (cnt : ℕ) (leftIsSmall : Bool) (small : List ℕ),
      RExecWithin rWSPD wspdLockstepScanCode x y (30 * cnt + 45) ∧
      (∀ reg, reg ∉ ([rtSzSmall, rtLeftSmall, rtPt, rtI, rtR, rtRow, rtAddr,
        rtVal1, rtVal2] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < smallBufBase ∨ smallBufBase + cnt ≤ a → y.mem a = x.mem a) ∧
      1 ≤ cnt ∧ 2 * cnt ≤ L.length ∧
      y.regs rtSzSmall = .inl cnt ∧
      y.regs rtLeftSmall = .inl (if leftIsSmall then 1 else 0) ∧
      NatArrAt y.mem smallBufBase small ∧
      small.length = cnt ∧
      small.Nodup ∧
      (∀ p ∈ small, p ∈ L) ∧
      (if leftIsSmall then
        (∀ p ∈ L, ∀ hp : p < pts.length, p ∈ small ↔ (pts[p]'hp) jBest < mid)
      else
        (∀ p ∈ L, ∀ hp : p < pts.length, p ∈ small ↔ mid ≤ (pts[p]'hp) jBest)) := by
  let S : List (Fin rWSPD) :=
    [rtSzSmall, rtLeftSmall, rtPt, rtI, rtR, rtRow, rtAddr, rtVal1, rtVal2]
  obtain ⟨hLne, hLnd, hLbnd, hLh, hLt, hLinks⟩ := hDLL
  have hLlenPos : 0 < L.length := List.length_pos_of_ne_nil hLne
  -- Count `cL = #{p ∈ L | pts[p] jBest < mid}` and `cR = L.length - cL`.
  let isLt : ℕ → Bool := fun p ↦ by
    classical
    exact decide (∃ h : p < pts.length, (pts[p]'h) jBest < mid)
  have hKeyLt : ∀ (i : ℕ) (hi : i < L.length),
      (pts[L[i]'hi]'(hBound _ (List.getElem_mem hi))) jBest < mid ↔
        (if h : L[i]'hi < pts.length then (pts[L[i]'hi]'h) jBest else 0) < mid := fun i hi ↦ by
    rw [dite_eq_left (hBound _ (List.getElem_mem hi))]
  have hMono : ∀ (i₁ i₂ : ℕ) (h1 : i₁ < L.length) (h2 : i₂ < L.length), i₁ ≤ i₂ →
      (pts[L[i₁]'h1]'(hBound _ (List.getElem_mem h1))) jBest ≤
      (pts[L[i₂]'h2]'(hBound _ (List.getElem_mem h2))) jBest := fun i₁ i₂ h1 h2 hle ↦ by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hpw := List.pairwise_iff_getElem.mp hSort i₁ i₂ h1 h2 hlt
      rwa [dite_eq_left (hBound _ (List.getElem_mem h1)),
        dite_eq_left (hBound _ (List.getElem_mem h2))] at hpw
    · exact le_rfl
  -- Define `kSplit` = first index with `mid ≤ pts[L[k]] jBest`.
  have hExGe : ∃ i, ∃ hi : i < L.length, mid ≤
    (pts[L[i]'hi]'(hBound _ (List.getElem_mem hi))) jBest := by
    refine ⟨L.length - 1, by omega, ?_⟩
    have hEq := List.getLast_eq_getElem hLne
    have h1 : pts[L[L.length - 1]'(by omega)]'(hBound _ (List.getElem_mem _)) =
        pts[L.getLast hLne]'(hBound _ (List.getLast_mem hLne)) := by congr 1; exact hEq.symm
    rw [h1]
    exact le_of_lt (hStrictHi hLne)
  classical
  set kSplit : ℕ := Nat.find hExGe
  have hkSplitSpec := Nat.find_spec hExGe
  have hkSplitLt : kSplit < L.length := hkSplitSpec.1
  have hkSplitGe : mid ≤ (pts[L[kSplit]'hkSplitLt]'(hBound _ (List.getElem_mem hkSplitLt))) jBest :=
    hkSplitSpec.2
  have hBeforeSplit : ∀ (i : ℕ) (hi : i < L.length), i < kSplit →
      (pts[L[i]'hi]'(hBound _ (List.getElem_mem hi))) jBest < mid := fun i hi hilt ↦ by
    by_contra hge
    exact Nat.find_min hExGe hilt ⟨hi, not_lt.mp hge⟩
  have hAfterSplit : ∀ (i : ℕ) (hi : i < L.length), kSplit ≤ i →
      mid ≤ (pts[L[i]'hi]'(hBound _ (List.getElem_mem hi))) jBest := fun i hi hle ↦
    le_trans hkSplitGe (hMono kSplit i hkSplitLt hi hle)
  have hkSplitPos : 1 ≤ kSplit := by
    by_contra h0
    have heq : kSplit = 0 := by omega
    have hEq := List.head_eq_getElem hLne
    have h1 : pts[L[0]'hLlenPos]'(hBound _ (List.getElem_mem _)) =
        pts[L.head hLne]'(hBound _ (List.head_mem hLne)) := by congr 1; exact hEq.symm
    have hlo : (pts[L[0]'hLlenPos]'(hBound _ (List.getElem_mem _))) jBest < mid := by
      rw [h1]; exact hStrictLo hLne
    have hge0 := hkSplitGe
    simp only [heq] at hge0
    linarith
  set cnt : ℕ := min kSplit (L.length - kSplit)
  have hcntPos : 1 ≤ cnt := by omega
  have h2cnt : 2 * cnt ≤ L.length := by omega
  -- Initial 8 instructions before the lockstep while loop.
  let x1 := x.set rtRow (.inl (jBest.val * n))
  let x2 := x1.set rtAddr (.inl (headBase + jBest.val))
  let x3 := x2.set rtI (.inl (L[0]'hLlenPos))
  let x4 := x3.set rtAddr (.inl (tailBase + jBest.val))
  let x5 := x4.set rtR (.inl (L[L.length - 1]'(by omega)))
  let x6 := x5.set rtSzSmall (.inl 0)
  let x7 := x6.set rtPt (.inl 1)
  let x8 := x7.set rtLeftSmall (.inl 1)
  have e1 := exec_rNatMul (d := rtRow) hJ hN
  have e2 : RExecWithin rWSPD (rNatAdd rtAddr rwHead rtBestJ) x1 x2 1 :=
    exec_rNatAdd (by dsimp [x1]; rw [rdata_set_regs_of_ne _ (by decide), hHead])
      (by dsimp [x1]; rw [rdata_set_regs_of_ne _ (by decide), hJ])
  have e3 : RExecWithin rWSPD (rLoad rtI rtAddr) x2 x3 1 := by
    have hm : x2.mem (headBase + jBest.val) = .inl (L[0]'hLlenPos) := by
      change x.mem (headBase + jBest.val) = _
      simpa [List.head_eq_getElem hLne] using hLh
    simpa [x3, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x := x2) (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin rWSPD (rNatAdd rtAddr rwTail rtBestJ) x3 x4 1 :=
    exec_rNatAdd
      (by dsimp [x3, x2, x1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hTail)
      (by dsimp [x3, x2, x1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ)
  have e5 : RExecWithin rWSPD (rLoad rtR rtAddr) x4 x5 1 := by
    have hm : x4.mem (tailBase + jBest.val) = .inl (L[L.length - 1]'(by omega)) := by
      change x.mem (tailBase + jBest.val) = _
      simpa [List.getLast_eq_getElem hLne] using hLt
    simpa [x5, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x := x4) (rdata_set_regs_self _ _ _)
  have e6 := exec_rConstNat rtSzSmall 0 x5
  have e7 := exec_rConstNat rtPt 1 x6
  have e8 := exec_rConstNat rtLeftSmall 1 x7
  -- Phase 1: lockstep while loop (`cnt + 1` iterations total: `cnt` advancing + 1 stopping).
  let P1 : RData rWSPD → Prop := fun st ↦
    st.mem = x.mem ∧
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rtRow = .inl (jBest.val * n) ∧
    st.regs rtPt = .inl 1 ∧
    ∃ (t go : ℕ) (htLe : t ≤ cnt),
      (go = 0 ∨ go = 1) ∧ (go = 0 → t = cnt) ∧
      st.regs rtSzSmall = .inl t ∧
      st.regs rtLeftSmall = .inl go ∧
      st.regs rtI = .inl (L[t]'(by omega)) ∧
      st.regs rtR = .inl (L[L.length - 1 - t]'(by omega))
  let μ1 : RData rWSPD → ℕ := fun st ↦
    match st.regs rtSzSmall, st.regs rtLeftSmall with
    | .inl t, .inl go => (cnt - t) + go
    | _, _ => 0
  have hPx8 : P1 x8 :=
    ⟨rfl, fun reg hreg ↦ by
        dsimp [x8, x7, x6, x5, x4, x3, x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      by dsimp [x8, x7, x6, x5, x4, x3, x2, x1]
         repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      by dsimp [x8]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      0, 1, Nat.zero_le _, Or.inr rfl, fun h ↦ by omega,
      by dsimp [x8, x7]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      rdata_set_regs_self _ _ _,
      by dsimp [x8, x7, x6, x5, x4]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      by dsimp [x8, x7, x6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _⟩
  have hμx8 : μ1 x8 = cnt + 1 := by
    have h1 : x8.regs rtSzSmall = .inl 0 := by
      dsimp [x8, x7]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    simp [μ1, h1, x8]
  have hbody1 : ∀ st, P1 st → (realRAMIS rWSPD).Holds (tNatEq rtLeftSmall rtPt) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatMul rtAddr rtI rwD)
        (.seq (rNatAdd rtAddr rtAddr rtBestJ)
        (.seq (rLoad rtVal1 rtAddr)
        (.seq (rNatMul rtAddr rtR rwD)
        (.seq (rNatAdd rtAddr rtAddr rtBestJ)
        (.seq (rLoad rtVal2 rtAddr)
        (.branch (tRealLt rtVal1 rtBestMid)
          (.branch (tRealLe rtBestMid rtVal2)
            (.seq (rNatAdd rtAddr rwNext rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtI)
            (.seq (rLoad rtI rtAddr)
            (.seq (rNatAdd rtAddr rwPrev rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR)
            (.seq (rLoad rtR rtAddr)
                  (rNatAdd rtSzSmall rtSzSmall rtPt)))))))
            (rConstNat rtLeftSmall 0))
          (rConstNat rtLeftSmall 0)))))))) st st' 17 ∧ P1 st' ∧ μ1 st' < μ1 st := by
    intro st hP1 hTest
    rcases hP1 with ⟨hMem, hFr, hRow, hPt1, t, go, htLe, hgo01, hgo0, hSz, hGo, hI, hR⟩
    have hgoEq : go = 1 := (holds_tNatEq hGo hPt1).mp hTest
    subst hgoEq
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hJ_st : st.regs rtBestJ = .inl jBest.val := (hFr rtBestJ (by decide)).trans hJ
    have hMid_st : st.regs rtBestMid = .inr mid := (hFr rtBestMid (by decide)).trans hMid
    set pL := L[t]'(by omega)
    set pR := L[L.length - 1 - t]'(by omega)
    have hpLLt : pL < pts.length := hBound pL (List.getElem_mem _)
    have hpRLt : pR < pts.length := hBound pR (List.getElem_mem _)
    set vL : ℝ := (pts[pL]'hpLLt) jBest
    set vR : ℝ := (pts[pR]'hpRLt) jBest
    let a1 := st.set rtAddr (.inl (pL * d))
    let a2 := a1.set rtAddr (.inl (pL * d + jBest.val))
    let a3 := a2.set rtVal1 (.inr vL)
    let a4 := a3.set rtAddr (.inl (pR * d))
    let a5 := a4.set rtAddr (.inl (pR * d + jBest.val))
    let a6 := a5.set rtVal2 (.inr vR)
    have ea1 := exec_rNatMul (d := rtAddr) hI hD_st
    have ea2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtBestJ) a1 a2 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hJ_st])
    have ea3 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) a2 a3 1 := by
      have hm : a2.mem (pL * d + jBest.val) = .inr vL := by
        rw [show a2.mem = x.mem from hMem]; simpa [vL] using hPts pL hpLLt jBest
      simpa [a3, hm] using exec_rLoad (d := rtVal1) (a := rtAddr) (x :=
        a2) (rdata_set_regs_self _ _ _)
    have ea4 : RExecWithin rWSPD (rNatMul rtAddr rtR rwD) a3 a4 1 :=
      exec_rNatMul
        (by dsimp [a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hR)
        (by dsimp [a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hD_st)
    have ea5 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtBestJ) a4 a5 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ_st)
    have ea6 : RExecWithin rWSPD (rLoad rtVal2 rtAddr) a5 a6 1 := by
      have hm : a5.mem (pR * d + jBest.val) = .inr vR := by
        rw [show a5.mem = x.mem from hMem]; simpa [vR] using hPts pR hpRLt jBest
      simpa [a6, hm] using exec_rLoad (d := rtVal2) (a := rtAddr) (x :=
        a5) (rdata_set_regs_self _ _ _)
    have ha6Fr : ∀ reg, reg ∉ S → a6.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hFr reg hreg
    have ha6Row : a6.regs rtRow = .inl (jBest.val * n) := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hRow
    have ha6Pt : a6.regs rtPt = .inl 1 := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hPt1
    have ha6Sz : a6.regs rtSzSmall = .inl t := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hSz
    have ha6Go : a6.regs rtLeftSmall = .inl 1 := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hGo
    have ha6I : a6.regs rtI = .inl pL := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hI
    have ha6R : a6.regs rtR = .inl pR := by
      dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hR
    have ha6V1 : a6.regs rtVal1 = .inr vL := by
      dsimp [a6, a5, a4]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha6V2 : a6.regs rtVal2 = .inr vR := rdata_set_regs_self _ _ _
    have ha6Mid : a6.regs rtBestMid = .inr mid := (ha6Fr rtBestMid (by decide)).trans hMid
    have ha6Mem : a6.mem = x.mem := hMem
    clear_value a6
    by_cases htLt : t < cnt
    · -- Both `vL < mid` and `mid ≤ vR` hold!
      have hvL : vL < mid := hBeforeSplit t (by omega) (by omega)
      have hvR : mid ≤ vR := hAfterSplit (L.length - 1 - t) (by omega) (by omega)
      have hH1 : (realRAMIS rWSPD).Holds (tRealLt rtVal1 rtBestMid) a6 :=
        (holds_tRealLt ha6V1 ha6Mid).mpr hvL
      have hH2 : (realRAMIS rWSPD).Holds (tRealLe rtBestMid rtVal2) a6 :=
        (holds_tRealLe ha6Mid ha6V2).mpr hvR
      have hNextL : x.mem (nextBase + jBest.val * n + pL) = .inl (L[t + 1]'(by omega)) := by
        have h1 := (hLinks t (by omega)).2
        have hnl : ¬ (t + 1 = L.length) := by omega
        simpa [pL, hnl] using h1
      have hPrevR : x.mem (prevBase + jBest.val * n + pR) =
          .inl (L[L.length - 1 - (t + 1)]'(by omega)) := by
        have h1 := (hLinks (L.length - 1 - t) (by omega)).1
        have h0 : L.length - 1 - t ≠ 0 := by omega
        have hsub : L.length - 1 - t - 1 = L.length - 1 - (t + 1) := by omega
        simpa [pR, h0, hsub] using h1
      let b1 := a6.set rtAddr (.inl (nextBase + jBest.val * n))
      let b2 := b1.set rtAddr (.inl (nextBase + jBest.val * n + pL))
      let b3 := b2.set rtI (.inl (L[t + 1]'(by omega)))
      let b4 := b3.set rtAddr (.inl (prevBase + jBest.val * n))
      let b5 := b4.set rtAddr (.inl (prevBase + jBest.val * n + pR))
      let b6 := b5.set rtR (.inl (L[L.length - 1 - (t + 1)]'(by omega)))
      let b7 := b6.set rtSzSmall (.inl (t + 1))
      have eb1 := exec_rNatAdd (d := rtAddr) ((ha6Fr rwNext (by decide)).trans hNext) ha6Row
      have eb2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) b1 b2 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6I])
      have eb3 : RExecWithin rWSPD (rLoad rtI rtAddr) b2 b3 1 := by
        have hm : b2.mem (nextBase + jBest.val * n + pL) = .inl (L[t + 1]'(by omega)) := by
          rw [show b2.mem = x.mem from ha6Mem]; exact hNextL
        simpa [b3, hm] using exec_rLoad (d := rtI) (a := rtAddr) (x :=
          b2) (rdata_set_regs_self _ _ _)
      have eb4 : RExecWithin rWSPD (rNatAdd rtAddr rwPrev rtRow) b3 b4 1 :=
        exec_rNatAdd
          (by dsimp [b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact (ha6Fr rwPrev (by decide)).trans hPrev)
          (by dsimp [b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Row)
      have eb5 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtR) b4 b5 1 :=
        exec_rNatAdd (rdata_set_regs_self _ _ _)
          (by dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6R)
      have eb6 : RExecWithin rWSPD (rLoad rtR rtAddr) b5 b6 1 := by
        have hm : b5.mem (prevBase + jBest.val * n + pR) =
            .inl (L[L.length - 1 - (t + 1)]'(by omega)) := by
          rw [show b5.mem = x.mem from ha6Mem]; exact hPrevR
        simpa [b6, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
          b5) (rdata_set_regs_self _ _ _)
      have eb7 : RExecWithin rWSPD (rNatAdd rtSzSmall rtSzSmall rtPt) b6 b7 1 :=
        exec_rNatAdd
          (by dsimp [b6, b5, b4, b3, b2,
            b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Sz)
          (by dsimp [b6, b5, b4, b3, b2,
            b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Pt)
      have eBr := Cslib.Program.ExecWithin.branch_pos (neg := rConstNat rtLeftSmall 0) hH1
        (Cslib.Program.ExecWithin.branch_pos (neg := rConstNat rtLeftSmall 0) hH2
          (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq eb7)))))))
      refine ⟨b7, (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq eBr)))))).mono (by omega),
        ⟨ha6Mem, fun reg hreg ↦ by
            dsimp [b7, b6, b5, b4, b3, b2, b1]
            repeat rw [rdata_set_of_not_mem hreg (by decide)]
            exact ha6Fr reg hreg,
          by dsimp [b7, b6, b5, b4, b3, b2, b1]
             repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Row,
          by dsimp [b7, b6, b5, b4, b3, b2, b1]
             repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Pt,
          t + 1, 1, htLt, Or.inr rfl, fun h ↦ by omega, rdata_set_regs_self _ _ _,
          by dsimp [b7, b6, b5, b4, b3, b2, b1]
             repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Go,
          by dsimp [b7, b6, b5, b4]
             repeat rw [rdata_set_regs_of_ne _ (by decide)]
             dsimp [b3]; exact rdata_set_regs_self _ _ _,
          by dsimp [b7]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]⟩,
        by have hgo7 : b7.regs rtLeftSmall = .inl 1 := by
             dsimp [b7, b6, b5, b4, b3, b2, b1]
             repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha6Go
           simp only [μ1, hSz, hGo, b7, rdata_set_regs_self, hgo7]; omega⟩
    · -- `t = cnt`: at least one side has crossed `mid`, so `go` becomes `0`!
      have htEq : t = cnt := by omega
      let b1 := a6.set rtLeftSmall (.inl 0)
      have eb1 := exec_rConstNat rtLeftSmall 0 a6
      have eBr : RExecWithin rWSPD
          (.branch (tRealLt rtVal1 rtBestMid)
            (.branch (tRealLe rtBestMid rtVal2)
              (.seq (rNatAdd rtAddr rwNext rtRow)
              (.seq (rNatAdd rtAddr rtAddr rtI)
              (.seq (rLoad rtI rtAddr)
              (.seq (rNatAdd rtAddr rwPrev rtRow)
              (.seq (rNatAdd rtAddr rtAddr rtR)
              (.seq (rLoad rtR rtAddr)
                    (rNatAdd rtSzSmall rtSzSmall rtPt)))))))
              (rConstNat rtLeftSmall 0))
            (rConstNat rtLeftSmall 0)) a6 b1 5 := by
        by_cases hltL : vL < mid
        · have hH1 := (holds_tRealLt ha6V1 ha6Mid).mpr hltL
          have hvRlt : vR < mid := by
            have hkGt : t < kSplit := by
              by_contra hge
              have := hAfterSplit t (by omega) (by omega)
              linarith
            have hidxR : L.length - 1 - t < kSplit := by omega
            exact hBeforeSplit (L.length - 1 - t) (by omega) hidxR
          have hNH2 : ¬ (realRAMIS rWSPD).Holds (tRealLe rtBestMid rtVal2) a6 := by
            rw [holds_tRealLe ha6Mid ha6V2]; linarith
          exact (Cslib.Program.ExecWithin.branch_pos hH1
            (Cslib.Program.ExecWithin.branch_neg hNH2 eb1)).mono (by omega)
        · have hNH1 : ¬ (realRAMIS rWSPD).Holds (tRealLt rtVal1 rtBestMid) a6 := by
            rw [holds_tRealLt ha6V1 ha6Mid]; exact hltL
          exact (Cslib.Program.ExecWithin.branch_neg hNH1 eb1).mono (by omega)
      refine ⟨b1, (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq eBr)))))).mono (by omega),
        ⟨ha6Mem, fun reg hreg ↦ by
            dsimp [b1]
            rw [rdata_set_of_not_mem hreg (by decide)]
            exact ha6Fr reg hreg,
          by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6Row],
          by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6Pt],
          t, 0, htLe, Or.inl rfl, fun _ ↦ htEq,
          by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6Sz],
          rdata_set_regs_self _ _ _,
          by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6I],
          by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6R]⟩,
        by have hsz1 : b1.regs rtSzSmall = .inl t := by
             dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), ha6Sz]
           simp only [μ1, hSz, hGo, hsz1, b1, rdata_set_regs_self]; omega⟩
  obtain ⟨y1, eLoop1, ⟨hMem1, hFr1, hRow1, hPt1, t1, go1, _, hgo01, hgo0, hSz1, hGo1, hI1, _⟩,
    hExit1⟩ := Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P1 μ1 hbody1 hPx8
  have hgo1Zero : go1 = 0 := by
    rcases hgo01 with rfl | rfl
    · rfl
    · exact absurd ((holds_tNatEq hGo1 hPt1).mpr rfl) hExit1
  have ht1Eq : t1 = cnt := hgo0 hgo1Zero
  subst ht1Eq
  -- Reload `pts[L[cnt]][jBest]` to decide whether left (`kSplit ≤ L.length - kSplit`) is smaller.
  set pC := L[cnt]'(by omega)
  have hpCLt : pC < pts.length := hBound pC (List.getElem_mem _)
  set vC : ℝ := (pts[pC]'hpCLt) jBest
  let c1 := y1.set rtAddr (.inl (pC * d))
  let c2 := c1.set rtAddr (.inl (pC * d + jBest.val))
  let c3 := c2.set rtVal1 (.inr vC)
  have ec1 := exec_rNatMul (d := rtAddr) hI1 ((hFr1 rwD (by decide)).trans hD)
  have ec2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtBestJ) c1 c2 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _)
      (by dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hFr1 rtBestJ (by decide)).trans hJ)
  have ec3 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) c2 c3 1 := by
    have hm : c2.mem (pC * d + jBest.val) = .inr vC := by
      rw [show c2.mem = x.mem from hMem1]; simpa [vC] using hPts pC hpCLt jBest
    simpa [c3, hm] using exec_rLoad (d := rtVal1) (a := rtAddr) (x :=
      c2) (rdata_set_regs_self _ _ _)
  have hc3Fr : ∀ reg, reg ∉ S → c3.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [c3, c2, c1]
    repeat rw [rdata_set_of_not_mem hreg (by decide)]
    exact hFr1 reg hreg
  have hc3Row : c3.regs rtRow = .inl (jBest.val * n) := by
    dsimp [c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hRow1
  have hc3Pt : c3.regs rtPt = .inl 1 := by
    dsimp [c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hPt1
  have hc3Sz : c3.regs rtSzSmall = .inl cnt := by
    dsimp [c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hSz1
  have hc3V1 : c3.regs rtVal1 = .inr vC := rdata_set_regs_self _ _ _
  have hc3Mid : c3.regs rtBestMid = .inr mid := (hc3Fr rtBestMid (by decide)).trans hMid
  have hc3Mem : c3.mem = x.mem := hMem1
  clear_value c3
  -- Phase 2: copy the smaller side (`cnt` points) into `smallBuf[0..cnt)`.
  have hCopyPhase : ∃ (y : RData rWSPD) (leftIsSmall : Bool) (small : List ℕ),
      RExecWithin rWSPD
        (.branch (tRealLt rtVal1 rtBestMid)
          (.seq (rConstNat rtLeftSmall 0)
          (.seq (rNatAdd rtAddr rwTail rtBestJ)
          (.seq (rLoad rtR rtAddr)
          (.seq (rConstNat rtI 0)
          (.loop (tNatLt rtI rtSzSmall)
            (.seq (rNatAdd rtAddr rwSmallBuf rtI)
            (.seq (rStore rtAddr rtR)
            (.seq (rNatAdd rtAddr rwPrev rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR)
            (.seq (rLoad rtR rtAddr)
                  (rNatAdd rtI rtI rtPt)))))))))))
          (.seq (rConstNat rtLeftSmall 1)
          (.seq (rNatAdd rtAddr rwHead rtBestJ)
          (.seq (rLoad rtR rtAddr)
          (.seq (rConstNat rtI 0)
          (.loop (tNatLt rtI rtSzSmall)
            (.seq (rNatAdd rtAddr rwSmallBuf rtI)
            (.seq (rStore rtAddr rtR)
            (.seq (rNatAdd rtAddr rwNext rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR)
            (.seq (rLoad rtR rtAddr)
                  (rNatAdd rtI rtI rtPt)))))))))))) c3 y (8 * cnt + 10) ∧
      (∀ reg, reg ∉ S → y.regs reg = x.regs reg) ∧
      (∀ a, a < smallBufBase ∨ smallBufBase + cnt ≤ a → y.mem a = x.mem a) ∧
      y.regs rtSzSmall = .inl cnt ∧
      y.regs rtLeftSmall = .inl (if leftIsSmall then 1 else 0) ∧
      NatArrAt y.mem smallBufBase small ∧
      small.length = cnt ∧ small.Nodup ∧ (∀ p ∈ small, p ∈ L) ∧
      (if leftIsSmall then
        (∀ p ∈ L, ∀ hp : p < pts.length, p ∈ small ↔ (pts[p]'hp) jBest < mid)
      else
        (∀ p ∈ L, ∀ hp : p < pts.length, p ∈ small ↔ mid ≤ (pts[p]'hp) jBest)) := by
    by_cases hltC : vC < mid
    · -- Right side is strictly smaller: `cnt = L.length - kSplit < kSplit`.
      have hcntEqR : cnt = L.length - kSplit := by
        have hkGt : cnt < kSplit := by
          by_contra hge
          have := hAfterSplit cnt (by omega) (by omega)
          linarith
        omega
      have hH := (holds_tRealLt hc3V1 hc3Mid).mpr hltC
      let d1 := c3.set rtLeftSmall (.inl 0)
      let d2 := d1.set rtAddr (.inl (tailBase + jBest.val))
      let d3 := d2.set rtR (.inl (L[L.length - 1]'(by omega)))
      let d4 := d3.set rtI (.inl 0)
      have ed1 := exec_rConstNat rtLeftSmall 0 c3
      have ed2 : RExecWithin rWSPD (rNatAdd rtAddr rwTail rtBestJ) d1 d2 1 :=
        exec_rNatAdd
          (by dsimp [d1]; rw [rdata_set_regs_of_ne _ (by decide)]
              exact (hc3Fr rwTail (by decide)).trans hTail)
          (by dsimp [d1]; rw [rdata_set_regs_of_ne _ (by decide)]
              exact (hc3Fr rtBestJ (by decide)).trans hJ)
      have ed3 : RExecWithin rWSPD (rLoad rtR rtAddr) d2 d3 1 := by
        have hm : d2.mem (tailBase + jBest.val) = .inl (L[L.length - 1]'(by omega)) := by
          rw [show d2.mem = x.mem from hc3Mem]; simpa [List.getLast_eq_getElem hLne] using hLt
        simpa [d3, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
          d2) (rdata_set_regs_self _ _ _)
      have ed4 := exec_rConstNat rtI 0 d3
      let small : List ℕ := (L.drop kSplit).reverse
      have hSmallLen : small.length = cnt := by simp [small, hcntEqR]
      have hSmallGet : ∀ (i : ℕ) (hi : i < cnt),
          small[i]'(by omega) = L[L.length - 1 - i]'(by omega) := fun i hi ↦ by
        simp only [small, List.getElem_reverse, List.length_drop, List.getElem_drop]
        congr 1; omega
      let Q : RData rWSPD → Prop := fun st ↦
        (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
        st.regs rtRow = .inl (jBest.val * n) ∧ st.regs rtPt = .inl 1 ∧
        st.regs rtSzSmall = .inl cnt ∧ st.regs rtLeftSmall = .inl 0 ∧
        ∃ (i : ℕ) (hiLe : i ≤ cnt),
          st.regs rtI = .inl i ∧
          (i < cnt → st.regs rtR = .inl (L[L.length - 1 - i]'(by omega))) ∧
          (∀ a, a < smallBufBase ∨ smallBufBase + i ≤ a → st.mem a = x.mem a) ∧
          (∀ k (hk : k < i), st.mem (smallBufBase + k) = .inl (small[k]'(by omega)))
      let ν : RData rWSPD → ℕ := fun st ↦
        match st.regs rtI with
        | .inl i => cnt - i
        | _ => 0
      have hQd4 : Q d4 :=
        ⟨fun reg hreg ↦ by
            dsimp [d4, d3, d2, d1]
            repeat rw [rdata_set_of_not_mem hreg (by decide)]
            exact hc3Fr reg hreg,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Row,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Pt,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Sz,
          by dsimp [d4, d3, d2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             exact rdata_set_regs_self _ _ _,
          0, Nat.zero_le _, rdata_set_regs_self _ _ _,
          fun _ ↦ by dsimp [d4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
          fun a _ ↦ congrFun hc3Mem a, fun _ h ↦ by omega⟩
      have hQbody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtI rtSzSmall) st →
          ∃ st', RExecWithin rWSPD
            (.seq (rNatAdd rtAddr rwSmallBuf rtI)
            (.seq (rStore rtAddr rtR)
            (.seq (rNatAdd rtAddr rwPrev rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR)
            (.seq (rLoad rtR rtAddr)
                  (rNatAdd rtI rtI rtPt)))))) st st' 6 ∧ Q st' ∧ ν st' < ν st := by
        intro st hQ hT
        rcases hQ with ⟨hFr, hRow, hPt, hSz, hLS, i, hiLe, hI, hRfn, hMemO, hWr⟩
        have hiLt : i < cnt := (holds_tNatLt hI hSz).mp hT
        have hR : st.regs rtR = .inl (L[L.length - 1 - i]'(by omega)) := hRfn hiLt
        set cur := L[L.length - 1 - i]'(by omega)
        set nxt : ℕ := if h0 : L.length - 1 - i = 0 then n else L[L.length - 1 - i - 1]'(by omega)
        have hPrevCur : x.mem (prevBase + jBest.val * n + cur) = .inl nxt :=
          (hLinks (L.length - 1 - i) (by omega)).1
        have hcurLt : cur < n := hLbnd cur (List.getElem_mem _)
        let u1 := st.set rtAddr (.inl (smallBufBase + i))
        let u2 := u1.write (smallBufBase + i) (.inl cur)
        let u3 := u2.set rtAddr (.inl (prevBase + jBest.val * n))
        let u4 := u3.set rtAddr (.inl (prevBase + jBest.val * n + cur))
        let u5 := u4.set rtR (.inl nxt)
        let u6 := u5.set rtI (.inl (i + 1))
        have eu1 := exec_rNatAdd (d := rtAddr) ((hFr rwSmallBuf (by decide)).trans hSB) hI
        have eu2 : RExecWithin rWSPD (rStore rtAddr rtR) u1 u2 1 := by
          have hr : u1.regs rtR = .inl cur := by
            dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hR]
          simpa [u2, hr] using exec_rStore (a := rtAddr) (s := rtR) (x :=
            u1) (rdata_set_regs_self _ _ _)
        have eu3 : RExecWithin rWSPD (rNatAdd rtAddr rwPrev rtRow) u2 u3 1 :=
          exec_rNatAdd
            (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide)]
                exact (hFr rwPrev (by decide)).trans hPrev)
            (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide), hRow])
        have eu4 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtR) u3 u4 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _)
            (by dsimp [u3, u2, u1]
                rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs,
                  rdata_set_regs_of_ne _ (by decide), hR])
        have eu5 : RExecWithin rWSPD (rLoad rtR rtAddr) u4 u5 1 := by
          have hcn1 : (jBest.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n jBest.isLt
          rw [Nat.add_mul, Nat.one_mul] at hcn1
          have hm : u4.mem (prevBase + jBest.val * n + cur) = .inl nxt := by
            dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, hMemO _ (Or.inl (by omega))]
            exact hPrevCur
          simpa [u5, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
            u4) (rdata_set_regs_self _ _ _)
        have eu6 : RExecWithin rWSPD (rNatAdd rtI rtI rtPt) u5 u6 1 :=
          exec_rNatAdd
            (by dsimp [u5, u4, u3, u2, u1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact hI)
            (by dsimp [u5, u4, u3, u2, u1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact hPt)
        refine ⟨u6, (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq eu6))))).mono (by linarith), ?_,
          ?_⟩
        · refine ⟨fun reg hreg ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              repeat (first
                | rw [rdata_write_regs]
                | rw [rdata_set_of_not_mem hreg (by decide)])
              exact hFr reg hreg,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hRow,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hPt,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hSz,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hLS,
            i + 1, hiLt, rdata_set_regs_self _ _ _, fun hi1 ↦ by
              dsimp [u6]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
              have h0 : L.length - 1 - i ≠ 0 := by omega
              have hsub : L.length - 1 - i - 1 = L.length - 1 - (i + 1) := by omega
              simp [nxt, h0, hsub],
            fun a ha ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
              exact hMemO a (by omega),
            fun k hk ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
              · rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem]; exact hWr k hlt
              · rw [rdata_write_mem_self, hSmallGet k hiLt]⟩
        · simp only [ν, hI, u6, rdata_set_regs_self]; omega
      obtain ⟨y, eCp, ⟨hFrY, _, _, hSzY, hLSY, iEnd, hiLe, hIY, _, hMemY, hWrY⟩, hExY⟩ :=
        Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hQbody hQd4
      have hiEq : iEnd = cnt := by
        have : ¬ iEnd < cnt := fun h ↦ hExY ((holds_tNatLt hIY hSzY).mpr h)
        omega
      subst hiEq
      refine ⟨y, false, small, ?_, hFrY, hMemY, hSzY, hLSY,
        fun k hk ↦ hWrY k (by omega), hSmallLen,
        List.nodup_reverse.mpr (hLnd.drop : (L.drop kSplit).Nodup),
        fun p hp ↦ List.mem_of_mem_drop (List.mem_reverse.mp hp), ?_⟩
      · have hνd4 : ν d4 = cnt := by simp [ν, d4]
        exact (Cslib.Program.ExecWithin.branch_pos hH
          (ed1.seq (ed2.seq (ed3.seq (ed4.seq eCp))))).mono (by rw [hνd4]; omega)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hpL hpPts
        rw [show p ∈ small ↔ p ∈ L.drop kSplit from List.mem_reverse]
        rcases List.getElem_of_mem hpL with ⟨idx, hidx, rfl⟩
        constructor
        · intro hmem
          rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
          rw [List.getElem_drop] at heq
          have hIdxEq : idx = kSplit + k :=
            Fin.mk.inj (List.nodup_iff_injective_getElem.mp hLnd
              (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨kSplit + k, by simp at hk; omega⟩) heq.symm)
          exact hAfterSplit idx hidx (by omega)
        · intro hge
          have hidxGe : kSplit ≤ idx := by
            by_contra hlt; linarith [hBeforeSplit idx hidx (not_le.mp hlt)]
          refine List.mem_iff_getElem.mpr ⟨idx - kSplit, by simp; omega, ?_⟩
          rw [List.getElem_drop]; congr 1; omega
    · -- Left side is smaller (or tied): `cnt = kSplit ≤ L.length - kSplit`.
      have hcntEqL : cnt = kSplit := by
        have hge : kSplit ≤ cnt := by
          by_contra hlt; exact hltC (hBeforeSplit cnt (by omega) (by omega))
        omega
      have hNH : ¬ (realRAMIS rWSPD).Holds (tRealLt rtVal1 rtBestMid) c3 := by
        rw [holds_tRealLt hc3V1 hc3Mid]; exact hltC
      let d1 := c3.set rtLeftSmall (.inl 1)
      let d2 := d1.set rtAddr (.inl (headBase + jBest.val))
      let d3 := d2.set rtR (.inl (L[0]'hLlenPos))
      let d4 := d3.set rtI (.inl 0)
      have ed1 := exec_rConstNat rtLeftSmall 1 c3
      have ed2 : RExecWithin rWSPD (rNatAdd rtAddr rwHead rtBestJ) d1 d2 1 :=
        exec_rNatAdd
          (by dsimp [d1]; rw [rdata_set_regs_of_ne _ (by decide)]
              exact (hc3Fr rwHead (by decide)).trans hHead)
          (by dsimp [d1]; rw [rdata_set_regs_of_ne _ (by decide)]
              exact (hc3Fr rtBestJ (by decide)).trans hJ)
      have ed3 : RExecWithin rWSPD (rLoad rtR rtAddr) d2 d3 1 := by
        have hm : d2.mem (headBase + jBest.val) = .inl (L[0]'hLlenPos) := by
          rw [show d2.mem = x.mem from hc3Mem]; simpa [List.head_eq_getElem hLne] using hLh
        simpa [d3, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
          d2) (rdata_set_regs_self _ _ _)
      have ed4 := exec_rConstNat rtI 0 d3
      let small : List ℕ := L.take kSplit
      have hSmallLen : small.length = cnt := by simp [small, hcntEqL]; omega
      have hSmallGet : ∀ (i : ℕ) (hi : i < cnt), small[i]'(by omega) = L[i]'(by omega) :=
        fun i hi ↦ by simp [small]
      let Q : RData rWSPD → Prop := fun st ↦
        (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
        st.regs rtRow = .inl (jBest.val * n) ∧ st.regs rtPt = .inl 1 ∧
        st.regs rtSzSmall = .inl cnt ∧ st.regs rtLeftSmall = .inl 1 ∧
        ∃ (i : ℕ) (hiLe : i ≤ cnt),
          st.regs rtI = .inl i ∧
          (i < cnt → st.regs rtR = .inl (L[i]'(by omega))) ∧
          (∀ a, a < smallBufBase ∨ smallBufBase + i ≤ a → st.mem a = x.mem a) ∧
          (∀ k (hk : k < i), st.mem (smallBufBase + k) = .inl (small[k]'(by omega)))
      let ν : RData rWSPD → ℕ := fun st ↦
        match st.regs rtI with
        | .inl i => cnt - i
        | _ => 0
      have hQd4 : Q d4 :=
        ⟨fun reg hreg ↦ by
            dsimp [d4, d3, d2, d1]
            repeat rw [rdata_set_of_not_mem hreg (by decide)]
            exact hc3Fr reg hreg,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Row,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Pt,
          by dsimp [d4, d3, d2, d1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hc3Sz,
          by dsimp [d4, d3, d2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
             exact rdata_set_regs_self _ _ _,
          0, Nat.zero_le _, rdata_set_regs_self _ _ _,
          fun _ ↦ by dsimp [d4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
          fun a _ ↦ congrFun hc3Mem a, fun _ h ↦ by omega⟩
      have hQbody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtI rtSzSmall) st →
          ∃ st', RExecWithin rWSPD
            (.seq (rNatAdd rtAddr rwSmallBuf rtI)
            (.seq (rStore rtAddr rtR)
            (.seq (rNatAdd rtAddr rwNext rtRow)
            (.seq (rNatAdd rtAddr rtAddr rtR)
            (.seq (rLoad rtR rtAddr)
                  (rNatAdd rtI rtI rtPt)))))) st st' 6 ∧ Q st' ∧ ν st' < ν st := by
        intro st hQ hT
        rcases hQ with ⟨hFr, hRow, hPt, hSz, hLS, i, hiLe, hI, hRfn, hMemO, hWr⟩
        have hiLt : i < cnt := (holds_tNatLt hI hSz).mp hT
        have hR : st.regs rtR = .inl (L[i]'(by omega)) := hRfn hiLt
        set cur := L[i]'(by omega)
        set nxt : ℕ := if hl : i + 1 = L.length then n else L[i + 1]'(by omega)
        have hNextCur : x.mem (nextBase + jBest.val * n + cur) = .inl nxt :=
          (hLinks i (by omega)).2
        have hcurLt : cur < n := hLbnd cur (List.getElem_mem _)
        let u1 := st.set rtAddr (.inl (smallBufBase + i))
        let u2 := u1.write (smallBufBase + i) (.inl cur)
        let u3 := u2.set rtAddr (.inl (nextBase + jBest.val * n))
        let u4 := u3.set rtAddr (.inl (nextBase + jBest.val * n + cur))
        let u5 := u4.set rtR (.inl nxt)
        let u6 := u5.set rtI (.inl (i + 1))
        have eu1 := exec_rNatAdd (d := rtAddr) ((hFr rwSmallBuf (by decide)).trans hSB) hI
        have eu2 : RExecWithin rWSPD (rStore rtAddr rtR) u1 u2 1 := by
          have hr : u1.regs rtR = .inl cur := by
            dsimp [u1]; rw [rdata_set_regs_of_ne _ (by decide), hR]
          simpa [u2, hr] using exec_rStore (a := rtAddr) (s := rtR) (x :=
            u1) (rdata_set_regs_self _ _ _)
        have eu3 : RExecWithin rWSPD (rNatAdd rtAddr rwNext rtRow) u2 u3 1 :=
          exec_rNatAdd
            (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide)]
                exact (hFr rwNext (by decide)).trans hNext)
            (by dsimp [u2, u1]; rw [rdata_set_regs_of_ne _ (by decide), hRow])
        have eu4 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtR) u3 u4 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _)
            (by dsimp [u3, u2, u1]
                rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs,
                  rdata_set_regs_of_ne _ (by decide), hR])
        have eu5 : RExecWithin rWSPD (rLoad rtR rtAddr) u4 u5 1 := by
          have hcn1 : (jBest.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n jBest.isLt
          rw [Nat.add_mul, Nat.one_mul] at hcn1
          have hm : u4.mem (nextBase + jBest.val * n + cur) = .inl nxt := by
            dsimp [u4, u3, u2, u1]
            rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, hMemO _ (Or.inl (by omega))]
            exact hNextCur
          simpa [u5, hm] using exec_rLoad (d := rtR) (a := rtAddr) (x :=
            u4) (rdata_set_regs_self _ _ _)
        have eu6 : RExecWithin rWSPD (rNatAdd rtI rtI rtPt) u5 u6 1 :=
          exec_rNatAdd
            (by dsimp [u5, u4, u3, u2, u1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact hI)
            (by dsimp [u5, u4, u3, u2, u1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact hPt)
        refine ⟨u6, (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq eu6))))).mono (by linarith), ?_,
          ?_⟩
        · refine ⟨fun reg hreg ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              repeat (first
                | rw [rdata_write_regs]
                | rw [rdata_set_of_not_mem hreg (by decide)])
              exact hFr reg hreg,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hRow,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hPt,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hSz,
            by dsimp [u6, u5, u4, u3, u2, u1]
               repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
               exact hLS,
            i + 1, hiLt, rdata_set_regs_self _ _ _, fun hi1 ↦ by
              dsimp [u6]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
              have hnl : ¬ (i + 1 = L.length) := by omega
              simp [nxt, hnl],
            fun a ha ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
              exact hMemO a (by omega),
            fun k hk ↦ by
              dsimp [u6, u5, u4, u3, u2, u1]
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
              · rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem]; exact hWr k hlt
              · rw [rdata_write_mem_self, hSmallGet k hiLt]⟩
        · simp only [ν, hI, u6, rdata_set_regs_self]; omega
      obtain ⟨y, eCp, ⟨hFrY, _, _, hSzY, hLSY, iEnd, hiLe, hIY, _, hMemY, hWrY⟩, hExY⟩ :=
        Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hQbody hQd4
      have hiEq : iEnd = cnt := by
        have : ¬ iEnd < cnt := fun h ↦ hExY ((holds_tNatLt hIY hSzY).mpr h)
        omega
      subst hiEq
      refine ⟨y, true, small, ?_, hFrY, hMemY, hSzY, hLSY,
        fun k hk ↦ hWrY k (by omega), hSmallLen, (hLnd.take : (L.take kSplit).Nodup),
        fun p hp ↦ List.mem_of_mem_take hp, ?_⟩
      · have hνd4 : ν d4 = cnt := by simp [ν, d4]
        exact (Cslib.Program.ExecWithin.branch_neg hNH
          (ed1.seq (ed2.seq (ed3.seq (ed4.seq eCp))))).mono (by rw [hνd4]; omega)
      · simp only [↓reduceIte]
        intro p hpL hpPts
        rcases List.getElem_of_mem hpL with ⟨idx, hidx, rfl⟩
        constructor
        · intro hmem
          rcases List.getElem_of_mem hmem with ⟨k, hk, heq⟩
          rw [List.getElem_take] at heq
          have hIdxEq : idx = k :=
            Fin.mk.inj (List.nodup_iff_injective_getElem.mp hLnd
              (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨k, by simp [small] at hk; omega⟩) heq.symm)
          simp only [small, List.length_take] at hk
          exact hBeforeSplit idx hidx (by omega)
        · intro hlt
          have hidxLt : idx < kSplit := by
            by_contra hge; linarith [hAfterSplit idx hidx (not_lt.mp hge)]
          refine List.mem_iff_getElem.mpr ⟨idx, by simp [small]; omega, by simp [small]⟩
  obtain ⟨y, leftIsSmall, small, eCp, hFrY, hMemY, hSzY, hLSY, hAtY, hLenY, hNdY, hSubY, hPartY⟩ :=
    hCopyPhase
  refine ⟨y, cnt, leftIsSmall, small, ?_, hFrY, hMemY, hcntPos, h2cnt, hSzY, hLSY,
    hAtY, hLenY, hNdY, hSubY, hPartY⟩
  have eTail := (eLoop1.seq (ec1.seq (ec2.seq (ec3.seq eCp)))).mono
    (T₂ := (cnt + 1) * 19 + 2 + 3 + (8 * cnt + 10)) (by rw [hμx8]; omega)
  exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq eTail)))))))).mono
    (by omega)

end Papers.arxiv_2502_17600
