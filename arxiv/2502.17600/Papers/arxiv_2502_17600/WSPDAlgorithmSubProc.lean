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

public import Papers.arxiv_2502_17600.WSPDAlgorithmSubDist

import Mathlib.Tactic.Linarith

/-!
# Bucket Finalization and Subproblem Processing on the Real RAM (`arXiv:2502.17600`)

This module implements bucket finalization (`wspdFinalizeBucketsCode`) and the combined single-
subproblem processor (`wspdProcessSubCode`) for Stage 2 of the Callahan–Kosaraju fair split-tree
algorithm (Lemma `callahan`, `main.tex:440-442`).

## Main definitions

- `wspdCopyLeafCoordsCode`, `wspdFinalizeBucketsCode`, `wspdProcessSubCode`.

## Main results

- `exec_wspdFinalizeBucketsCode`: correctness and `(8 * d + 34) * bkts.length + 5` step bound.
- `exec_wspdProcessSubCode`: correctness and `(130 * d + 245) * m + 60` step bound.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 2: Bucket finalization `wspdFinalizeBucketsCode` (`O(d * m)`) -/

/-- Copy `d` coordinates of `pts[rtPt]` from `mem[rtR ..]` into `treeCtr[rtRow ..]`. -/
@[expose] def wspdCopyLeafCoordsCode : RCode rWSPD :=
  .seq (rConstNat rtJ 0)
  (.loop (tNatLt rtJ rwD)
    (.seq (rNatAdd rtAddr rtR rtJ)
    (.seq (rLoad rtVal1 rtAddr)
    (.seq (rNatAdd rtAddr rtRow rtJ)
    (.seq (rStore rtAddr rtVal1)
    (.seq (rConstNat rtTmp 1)
          (rNatAdd rtJ rtJ rtTmp)))))))

/-- Finalize all `rtBktCnt` buckets: write leaves (`len = 1`) into `(rwTreeNode, rwTreeCtr)` and
append active child subproblems (`len ≥ 2`) to `rwSubNext[3 * rtNextK ..]`. -/
def wspdFinalizeBucketsCode : RCode rWSPD :=
  .seq (rConstNat rtI 0)
  (.loop (tNatLt rtI rtBktCnt)
    (.seq (rConstNat rtTmp 4)
    (.seq (rNatMul rtAddr rtI rtTmp)
    (.seq (rNatAdd rtAddr rwBktArr rtAddr)
    (.seq (rLoad rtCurNode rtAddr)
    (.seq (rConstNat rtTmp 1)
    (.seq (rNatAdd rtAddr rtAddr rtTmp)
    (.seq (rLoad rtOff rtAddr)
    (.seq (rNatAdd rtAddr rtAddr rtTmp)
    (.seq (rLoad rtLen rtAddr)
    (.seq (.branch (tNatEq rtLen rtTmp)
            (.seq (rNatAdd rtAddr rwOrdNext rtOff)
            (.seq (rLoad rtPt rtAddr)
            (.seq (rConstNat rtTmp 4)
            (.seq (rNatMul rtAddr rtCurNode rtTmp)
            (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
            (.seq (rConstNat rtTmp 0)
            (.seq (rStore rtAddr rtTmp)
            (.seq (rConstNat rtTmp 1)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtPt)
            (.seq (rConstNat rtTmp 2)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rConstInt rtVal1 0)
            (.seq (rStore rtAddr rtVal1)
            (.seq (rNatMul rtRow rtCurNode rwD)
            (.seq (rNatAdd rtRow rwTreeCtr rtRow)
            (.seq (rNatMul rtR rtPt rwD)
                  wspdCopyLeafCoordsCode)))))))))))))))))
            (.seq (rConstNat rtTmp 3)
            (.seq (rNatMul rtAddr rtNextK rtTmp)
            (.seq (rNatAdd rtAddr rwSubNext rtAddr)
            (.seq (rStore rtAddr rtCurNode)
            (.seq (rConstNat rtTmp 1)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtOff)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtLen)
                  (rNatAdd rtNextK rtNextK rtTmp)))))))))))
    (.seq (rConstNat rtTmp 1)
          (rNatAdd rtI rtI rtTmp)))))))))))))

private theorem exec_wspdCopyLeafCoordsCode {d : ℕ} {x : RData rWSPD}
    {pts : List (Point d)} {treeCtrBase node pIdx : ℕ} (hp : pIdx < pts.length)
    (hD : x.regs rwD = .inl d)
    (hRow : x.regs rtRow = .inl (treeCtrBase + node * d))
    (hR : x.regs rtR = .inl (pIdx * d))
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDisj : pts.length * d ≤ treeCtrBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdCopyLeafCoordsCode x y (8 * d + 3) ∧
      (∀ reg, reg ∉ ([rtJ, rtAddr, rtVal1, rtTmp] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < treeCtrBase + node * d ∨ treeCtrBase + node * d + d ≤ a → y.mem a = x.mem a) ∧
      (∀ j : Fin d, y.mem (treeCtrBase + node * d + j.val) = .inr ((pts[pIdx]'hp) j)) := by
  let S : List (Fin rWSPD) := [rtJ, rtAddr, rtVal1, rtTmp]
  let x1 := x.set rtJ (.inl 0)
  have ex1 : RExecWithin rWSPD (rConstNat rtJ 0) x x1 1 := exec_rConstNat rtJ 0 x
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < treeCtrBase + node * d ∨ treeCtrBase + node * d + d ≤ a → st.mem a = x.mem a) ∧
    ∃ (c : ℕ) (hcLe : c ≤ d),
      st.regs rtJ = .inl c ∧
      (∀ j : Fin d, j.val < c → st.mem (treeCtrBase + node * d + j.val) = .inr ((pts[pIdx]'hp) j))
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rtJ with
    | .inl c => d - c
    | _ => 0
  have hQx1 : Q x1 :=
    ⟨fun reg hreg ↦ rdata_set_of_not_mem hreg (by decide),
      fun _ _ ↦ rfl, 0, Nat.zero_le _, rdata_set_regs_self _ _ _, fun _ h ↦ by omega⟩
  have hνx1 : ν x1 = d := by simp [ν, x1]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rtAddr rtR rtJ)
        (.seq (rLoad rtVal1 rtAddr)
        (.seq (rNatAdd rtAddr rtRow rtJ)
        (.seq (rStore rtAddr rtVal1)
        (.seq (rConstNat rtTmp 1)
              (rNatAdd rtJ rtJ rtTmp)))))) st st' 6 ∧ Q st' ∧ ν st' < ν st := by
    intro st hQ hT
    rcases hQ with ⟨hFr, hMemO, c, hcLe, hJ, hDone⟩
    have hcLt : c < d := (holds_tNatLt hJ ((hFr rwD (by decide)).trans hD)).mp hT
    let jc : Fin d := ⟨c, hcLt⟩
    have hMulP : (pIdx + 1) * d ≤ pts.length * d := Nat.mul_le_mul_right d hp
    rw [Nat.add_mul, Nat.one_mul] at hMulP
    let a1 := st.set rtAddr (.inl (pIdx * d + c))
    let a2 := a1.set rtVal1 (.inr ((pts[pIdx]'hp) jc))
    let a3 := a2.set rtAddr (.inl (treeCtrBase + node * d + c))
    let a4 := a3.write (treeCtrBase + node * d + c) (.inr ((pts[pIdx]'hp) jc))
    let a5 := a4.set rtTmp (.inl 1)
    let a6 := a5.set rtJ (.inl (c + 1))
    have e1 : RExecWithin rWSPD (rNatAdd rtAddr rtR rtJ) st a1 1 :=
      exec_rNatAdd ((hFr rtR (by decide)).trans hR) hJ
    have e2 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) a1 a2 1 := by
      have hm : a1.mem (pIdx * d + c) = .inr ((pts[pIdx]'hp) jc) := by
        dsimp [a1]; rw [hMemO _ (Or.inl (by omega))]
        simpa [jc] using hPts pIdx hp jc
      simpa [a2, hm] using
        exec_rLoad (d := rtVal1) (a := rtAddr) (x := a1) (rdata_set_regs_self _ _ _)
    have e3 : RExecWithin rWSPD (rNatAdd rtAddr rtRow rtJ) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rtRow (by decide)).trans hRow)
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact hJ)
    have e4 : RExecWithin rWSPD (rStore rtAddr rtVal1) a3 a4 1 := by
      have hv : a3.regs rtVal1 = .inr ((pts[pIdx]'hp) jc) := by
        dsimp [a3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [a4, hv] using
        exec_rStore (a := rtAddr) (s := rtVal1) (x := a3) (rdata_set_regs_self _ _ _)
    have e5 : RExecWithin rWSPD (rConstNat rtTmp 1) a4 a5 1 := exec_rConstNat rtTmp 1 a4
    have e6 : RExecWithin rWSPD (rNatAdd rtJ rtJ rtTmp) a5 a6 1 :=
      exec_rNatAdd
        (by dsimp [a5, a4, a3, a2, a1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hJ)
        (rdata_set_regs_self _ _ _)
    refine ⟨a6, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono (by omega),
      ⟨fun reg hreg ↦ by
          dsimp [a6, a5, a4, a3, a2, a1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hFr reg hreg,
        fun a ha ↦ by
          dsimp [a6, a5, a4, a3, a2, a1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact hMemO a ha,
        c + 1, hcLt, rdata_set_regs_self _ _ _, fun j hj ↦ by
          dsimp [a6, a5, a4, a3, a2, a1]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact hDone j hlt
          · have hjEq : j = jc := Fin.ext heq; subst hjEq
            exact rdata_write_mem_self _ _ _⟩,
      by simp only [ν, hJ, a6, rdata_set_regs_self]; omega⟩
  obtain ⟨y, eLoop, ⟨hFrY, hMemY, cEnd, _, hJY, hDoneY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx1
  have hcEq : cEnd = d := by
    have : ¬ cEnd < d := fun h ↦
      hExit ((holds_tNatLt hJY ((hFrY rwD (by decide)).trans hD)).mpr h)
    omega
  subst hcEq
  exact ⟨y, (ex1.seq eLoop).mono (by rw [hνx1]; omega), hFrY, hMemY, fun j ↦ hDoneY j j.isLt⟩

/-- Correctness and `O(d * bkts.length)` step bound for `wspdFinalizeBucketsCode`. -/
theorem exec_wspdFinalizeBucketsCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {pts : List (Point d)}
    {ordNextBase bktArrBase subNextBase treeNodeBase treeCtrBase nextNode nextK0 : ℕ}
    {bkts : List WSPDBucket} {nmeta : ℕ → NodeMeta hd}
    (hD : x.regs rwD = .inl d)
    (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hSN : x.regs rwSubNext = .inl subNextBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hBC : x.regs rtBktCnt = .inl bkts.length)
    (hNK : x.regs rtNextK = .inl nextK0)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hBkt012 : ∀ (k : ℕ) (hk : k < bkts.length),
      x.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
      x.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
      x.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len)
    (hBktSpec : ∀ (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      1 ≤ bk.len ∧ bk.idxs.card = bk.len ∧ bk.node < nextNode ∧
      (nmeta bk.node).P = idxPtsSet pts bk.idxs.toList ∧
      (bk.len = 1 → ∃ pIdx < pts.length,
        bk.off < pts.length ∧ bk.idxs = {pIdx} ∧ x.mem (ordNextBase + bk.off) = .inl pIdx))
    (hBktNodup : ∀ (k₁ k₂ : ℕ) (h1 : k₁ < bkts.length) (h2 : k₂ < bkts.length), k₁ ≠ k₂ →
      (bkts[k₁]'h1).node ≠ (bkts[k₂]'h2).node)
    (hNNLe : nextNode ≤ 2 * pts.length)
    (hNKBound : nextK0 + bkts.length ≤ pts.length)
    (hDisj : pts.length * d ≤ ordNextBase ∧
      ordNextBase + d * pts.length ≤ bktArrBase ∧
      bktArrBase + 4 * pts.length ≤ subNextBase ∧
      subNextBase + 3 * pts.length ≤ treeNodeBase ∧
      treeNodeBase + 8 * pts.length ≤ treeCtrBase) :
    let newSubs : List WSPDSubProb :=
      (bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ ⟨bk.node, bk.off, bk.len, bk.idxs⟩
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdFinalizeBucketsCode x y ((8 * d + 34) * bkts.length + 5) ∧
      (∀ reg, reg ∉ finScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rtNextK = .inl (nextK0 + newSubs.length) ∧
      (∀ a, a < subNextBase + 3 * nextK0 ∨
        (subNextBase + 3 * (nextK0 + newSubs.length) ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
      (∀ u < nextNode, (∀ (k : ℕ) (hk : k < bkts.length),
          (bkts[k]'hk).len = 1 → (bkts[k]'hk).node ≠ u) →
        (∀ (t : ℕ), t < 4 → y.mem (treeNodeBase + 4 * u + t) = x.mem (treeNodeBase + 4 * u + t)) ∧
        (∀ j : Fin d,
          y.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
      (∀ (k : ℕ) (hk : k < bkts.length), (bkts[k]'hk).len = 1 →
        NodeFinalized hd y.mem treeNodeBase treeCtrBase pts nextNode nmeta (bkts[k]'hk).node) ∧
      SubProbsAt y.mem (subNextBase + 3 * nextK0) newSubs := by
  classical
  set n := pts.length
  have hMulComm : pts.length * d = d * n := Nat.mul_comm _ _
  have hDisj0 : pts.length * d ≤ ordNextBase := hDisj.1
  have hDisj1 : ordNextBase + d * n ≤ bktArrBase := hDisj.2.1
  have hDisj2 : bktArrBase + 4 * n ≤ subNextBase := hDisj.2.2.1
  have hDisj3 : subNextBase + 3 * n ≤ treeNodeBase := hDisj.2.2.2.1
  have hDisj4 : treeNodeBase + 8 * n ≤ treeCtrBase := hDisj.2.2.2.2
  let subsPref : ℕ → List WSPDSubProb := fun i ↦
    ((bkts.take i).filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦
      ⟨bk.node, bk.off, bk.len, bk.idxs⟩
  have hSubsLen : ∀ i, (subsPref i).length ≤ i := fun i ↦ by
    dsimp [subsPref]; rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (List.length_take_le _ _)
  have hSubsSucc : ∀ (i : ℕ) (hi : i < bkts.length),
      subsPref (i + 1) =
        if 2 ≤ (bkts[i]'hi).len then
          subsPref i ++ [⟨(bkts[i]'hi).node, (bkts[i]'hi).off, (bkts[i]'hi).len,
            (bkts[i]'hi).idxs⟩]
        else subsPref i := fun i hi ↦ by
    dsimp only [subsPref]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.filter_append, List.filter_cons, List.filter_nil]
    by_cases h2 : 2 ≤ (bkts[i]'hi).len <;> simp [h2]
  let x1 := x.set rtI (.inl 0)
  have ex1 : RExecWithin rWSPD (rConstNat rtI 0) x x1 1 := exec_rConstNat rtI 0 x
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ finScratchRegs → st.regs reg = x.regs reg) ∧
    ∃ (i : ℕ) (hiLe : i ≤ bkts.length),
      st.regs rtI = .inl i ∧
      st.regs rtNextK = .inl (nextK0 + (subsPref i).length) ∧
      (∀ a, a < subNextBase + 3 * nextK0 ∨
        (subNextBase + 3 * (nextK0 + (subsPref i).length) ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * n ≤ a → st.mem a = x.mem a) ∧
      (∀ u < nextNode, (∀ (k : ℕ) (hk : k < i),
          (bkts[k]'(by omega)).len = 1 → (bkts[k]'(by omega)).node ≠ u) →
        (∀ (t : ℕ), t < 4 → st.mem (treeNodeBase + 4 * u + t) = x.mem (treeNodeBase + 4 * u + t)) ∧
        (∀ j : Fin d,
          st.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
      (∀ (k : ℕ) (hk : k < i), (bkts[k]'(by omega)).len = 1 →
        NodeFinalized hd st.mem treeNodeBase treeCtrBase pts nextNode nmeta
          (bkts[k]'(by omega)).node) ∧
      SubProbsAt st.mem (subNextBase + 3 * nextK0) (subsPref i)
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rtI with
    | .inl i => bkts.length - i
    | _ => 0
  have hQx1 : Q x1 :=
    ⟨fun reg hreg ↦ rdata_set_of_not_mem hreg (by decide),
      0, Nat.zero_le _, rdata_set_regs_self _ _ _,
      by dsimp [x1, subsPref]; rw [rdata_set_regs_of_ne _ (by decide), hNK]; simp,
      fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ h ↦ by omega, fun _ h ↦ by simp [subsPref] at h⟩
  have hνx1 : ν x1 = bkts.length := by simp [ν, x1]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtI rtBktCnt) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rConstNat rtTmp 4)
        (.seq (rNatMul rtAddr rtI rtTmp)
        (.seq (rNatAdd rtAddr rwBktArr rtAddr)
        (.seq (rLoad rtCurNode rtAddr)
        (.seq (rConstNat rtTmp 1)
        (.seq (rNatAdd rtAddr rtAddr rtTmp)
        (.seq (rLoad rtOff rtAddr)
        (.seq (rNatAdd rtAddr rtAddr rtTmp)
        (.seq (rLoad rtLen rtAddr)
        (.seq (.branch (tNatEq rtLen rtTmp)
                (.seq (rNatAdd rtAddr rwOrdNext rtOff)
                (.seq (rLoad rtPt rtAddr)
                (.seq (rConstNat rtTmp 4)
                (.seq (rNatMul rtAddr rtCurNode rtTmp)
                (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
                (.seq (rConstNat rtTmp 0)
                (.seq (rStore rtAddr rtTmp)
                (.seq (rConstNat rtTmp 1)
                (.seq (rNatAdd rtAddr rtAddr rtTmp)
                (.seq (rStore rtAddr rtPt)
                (.seq (rConstNat rtTmp 2)
                (.seq (rNatAdd rtAddr rtAddr rtTmp)
                (.seq (rConstInt rtVal1 0)
                (.seq (rStore rtAddr rtVal1)
                (.seq (rNatMul rtRow rtCurNode rwD)
                (.seq (rNatAdd rtRow rwTreeCtr rtRow)
                (.seq (rNatMul rtR rtPt rwD)
                      wspdCopyLeafCoordsCode)))))))))))))))))
                (.seq (rConstNat rtTmp 3)
                (.seq (rNatMul rtAddr rtNextK rtTmp)
                (.seq (rNatAdd rtAddr rwSubNext rtAddr)
                (.seq (rStore rtAddr rtCurNode)
                (.seq (rConstNat rtTmp 1)
                (.seq (rNatAdd rtAddr rtAddr rtTmp)
                (.seq (rStore rtAddr rtOff)
                (.seq (rNatAdd rtAddr rtAddr rtTmp)
                (.seq (rStore rtAddr rtLen)
                      (rNatAdd rtNextK rtNextK rtTmp)))))))))))
        (.seq (rConstNat rtTmp 1)
              (rNatAdd rtI rtI rtTmp)))))))))))) st st' (8 * d + 32) ∧ Q st' ∧ ν st' < ν st := by
    intro st hQ hT
    rcases hQ with ⟨hFr, i, hiLe, hI, hNKst, hMemO, hOldTree, hFinDone, hSubsAt⟩
    have hiLt : i < bkts.length := (holds_tNatLt hI ((hFr rtBktCnt (by decide)).trans hBC)).mp hT
    set bk := bkts[i]'hiLt
    have hSp := hBktSpec i hiLt
    have hSubILe : (subsPref i).length ≤ i := hSubsLen i
    have h4i : i * 4 = 4 * i := Nat.mul_comm _ _
    let a1 := st.set rtTmp (.inl 4)
    let a2 := a1.set rtAddr (.inl (4 * i))
    let a3 := a2.set rtAddr (.inl (bktArrBase + 4 * i))
    let a4 := a3.set rtCurNode (.inl bk.node)
    let a5 := a4.set rtTmp (.inl 1)
    let a6 := a5.set rtAddr (.inl (bktArrBase + 4 * i + 1))
    let a7 := a6.set rtOff (.inl bk.off)
    let a8 := a7.set rtAddr (.inl (bktArrBase + 4 * i + 2))
    let a9 := a8.set rtLen (.inl bk.len)
    have e1 : RExecWithin rWSPD (rConstNat rtTmp 4) st a1 1 := exec_rConstNat rtTmp 4 st
    have e2 : RExecWithin rWSPD (rNatMul rtAddr rtI rtTmp) a1 a2 1 := by
      have hi1 : a1.regs rtI = .inl i := by
        dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hI]
      simpa [a2, h4i] using exec_rNatMul (d := rtAddr) hi1 (rdata_set_regs_self _ _ _)
    have e3 : RExecWithin rWSPD (rNatAdd rtAddr rwBktArr rtAddr) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rwBktArr (by decide)).trans hBA)
        (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin rWSPD (rLoad rtCurNode rtAddr) a3 a4 1 := by
      have hm : a3.mem (bktArrBase + 4 * i) = .inl bk.node :=
        (hMemO _ (Or.inl (by omega))).trans (hBkt012 i hiLt).1
      simpa [a4, hm] using
        exec_rLoad (d := rtCurNode) (a := rtAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have e5 : RExecWithin rWSPD (rConstNat rtTmp 1) a4 a5 1 := exec_rConstNat rtTmp 1 a4
    have e6 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a5 a6 1 :=
      exec_rNatAdd
        (by dsimp [a5, a4]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
        (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin rWSPD (rLoad rtOff rtAddr) a6 a7 1 := by
      have hm : a6.mem (bktArrBase + 4 * i + 1) = .inl bk.off :=
        (hMemO _ (Or.inl (by omega))).trans (hBkt012 i hiLt).2.1
      simpa [a7, hm] using
        exec_rLoad (d := rtOff) (a := rtAddr) (x := a6) (rdata_set_regs_self _ _ _)
    have e8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a7 a8 1 := by
      have ha : a7.regs rtAddr = .inl (bktArrBase + 4 * i + 1) := by
        dsimp [a7]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      have h1 : a7.regs rtTmp = .inl 1 := by
        dsimp [a7, a6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have heq : bktArrBase + 4 * i + 1 + 1 = bktArrBase + 4 * i + 2 := by omega
      simpa [a8, heq] using exec_rNatAdd (d := rtAddr) ha h1
    have e9 : RExecWithin rWSPD (rLoad rtLen rtAddr) a8 a9 1 := by
      have hm : a8.mem (bktArrBase + 4 * i + 2) = .inl bk.len :=
        (hMemO _ (Or.inl (by omega))).trans (hBkt012 i hiLt).2.2
      simpa [a9, hm] using
        exec_rLoad (d := rtLen) (a := rtAddr) (x := a8) (rdata_set_regs_self _ _ _)
    have ha9Mem : a9.mem = st.mem := rfl
    have ha9Fr : ∀ reg, reg ∉ finScratchRegs → a9.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hFr reg hreg
    have ha9I : a9.regs rtI = .inl i := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hI
    have ha9NK : a9.regs rtNextK = .inl (nextK0 + (subsPref i).length) := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hNKst
    have ha9Node : a9.regs rtCurNode = .inl bk.node := by
      dsimp [a9, a8, a7, a6, a5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha9Off : a9.regs rtOff = .inl bk.off := by
      dsimp [a9, a8]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha9Len : a9.regs rtLen = .inl bk.len := rdata_set_regs_self _ _ _
    have ha9Tmp : a9.regs rtTmp = .inl 1 := by
      dsimp [a9, a8, a7, a6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9
    -- Branch on `bk.len = 1` vs `2 ≤ bk.len`.
    have hBranch : ∃ bOut : RData rWSPD,
        RExecWithin rWSPD
          (.branch (tNatEq rtLen rtTmp)
            (.seq (rNatAdd rtAddr rwOrdNext rtOff)
            (.seq (rLoad rtPt rtAddr)
            (.seq (rConstNat rtTmp 4)
            (.seq (rNatMul rtAddr rtCurNode rtTmp)
            (.seq (rNatAdd rtAddr rwTreeNode rtAddr)
            (.seq (rConstNat rtTmp 0)
            (.seq (rStore rtAddr rtTmp)
            (.seq (rConstNat rtTmp 1)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtPt)
            (.seq (rConstNat rtTmp 2)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rConstInt rtVal1 0)
            (.seq (rStore rtAddr rtVal1)
            (.seq (rNatMul rtRow rtCurNode rwD)
            (.seq (rNatAdd rtRow rwTreeCtr rtRow)
            (.seq (rNatMul rtR rtPt rwD)
                  wspdCopyLeafCoordsCode)))))))))))))))))
            (.seq (rConstNat rtTmp 3)
            (.seq (rNatMul rtAddr rtNextK rtTmp)
            (.seq (rNatAdd rtAddr rwSubNext rtAddr)
            (.seq (rStore rtAddr rtCurNode)
            (.seq (rConstNat rtTmp 1)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtOff)
            (.seq (rNatAdd rtAddr rtAddr rtTmp)
            (.seq (rStore rtAddr rtLen)
                  (rNatAdd rtNextK rtNextK rtTmp)))))))))))
          a9 bOut (8 * d + 21) ∧
        (∀ reg, reg ∉ finScratchRegs → bOut.regs reg = x.regs reg) ∧
        bOut.regs rtI = .inl i ∧
        bOut.regs rtNextK = .inl (nextK0 + (subsPref (i + 1)).length) ∧
        (∀ a, a < subNextBase + 3 * nextK0 ∨
          (subNextBase + 3 * (nextK0 + (subsPref (i + 1)).length) ≤ a ∧ a < treeNodeBase) ∨
          treeCtrBase + 2 * d * n ≤ a → bOut.mem a = x.mem a) ∧
        (∀ u < nextNode, (∀ (k : ℕ) (hk : k < i + 1),
            (bkts[k]'(by omega)).len = 1 → (bkts[k]'(by omega)).node ≠ u) →
          (∀ (t : ℕ), t < 4 →
            bOut.mem (treeNodeBase + 4 * u + t) = x.mem (treeNodeBase + 4 * u + t)) ∧
          (∀ j : Fin d,
            bOut.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
        (∀ (k : ℕ) (hk : k < i + 1), (bkts[k]'(by omega)).len = 1 →
          NodeFinalized hd bOut.mem treeNodeBase treeCtrBase pts nextNode nmeta
            (bkts[k]'(by omega)).node) ∧
        SubProbsAt bOut.mem (subNextBase + 3 * nextK0) (subsPref (i + 1)) := by
      by_cases hLen1 : bk.len = 1
      · have hH : (realRAMIS rWSPD).Holds (tNatEq rtLen rtTmp) a9 :=
          (holds_tNatEq ha9Len ha9Tmp).mpr hLen1
        have hNot2 : ¬ (2 ≤ bk.len) := by omega
        have hSubsEq : subsPref (i + 1) = subsPref i := by
          rw [hSubsSucc i hiLt]; simp [bk, hNot2]
        obtain ⟨pIdx, hp, hBkOffLt, hBkSingle, hOrdP⟩ := hSp.2.2.2.2 hLen1
        have hBkNodeLt : bk.node < nextNode := hSp.2.2.1
        have h4nd : bk.node * 4 = 4 * bk.node := Nat.mul_comm _ _
        have hNdMul : (bk.node + 1) * d ≤ 2 * d * n := by
          have h1 : (bk.node + 1) * d ≤ (2 * n) * d := Nat.mul_le_mul_right d (by omega)
          have h2 : (2 * n) * d = 2 * d * n := Nat.mul_right_comm 2 n d
          omega
        rw [Nat.add_mul, Nat.one_mul] at hNdMul
        let b1 := a9.set rtAddr (.inl (ordNextBase + bk.off))
        let b2 := b1.set rtPt (.inl pIdx)
        let b3 := b2.set rtTmp (.inl 4)
        let b4 := b3.set rtAddr (.inl (4 * bk.node))
        let b5 := b4.set rtAddr (.inl (treeNodeBase + 4 * bk.node))
        let b6 := b5.set rtTmp (.inl 0)
        let b7 := b6.write (treeNodeBase + 4 * bk.node) (.inl 0)
        let b8 := b7.set rtTmp (.inl 1)
        let b9 := b8.set rtAddr (.inl (treeNodeBase + 4 * bk.node + 1))
        let b10 := b9.write (treeNodeBase + 4 * bk.node + 1) (.inl pIdx)
        let b11 := b10.set rtTmp (.inl 2)
        let b12 := b11.set rtAddr (.inl (treeNodeBase + 4 * bk.node + 3))
        let b13 := b12.set rtVal1 (.inr (0 : ℝ))
        let b14 := b13.write (treeNodeBase + 4 * bk.node + 3) (.inr (0 : ℝ))
        let b15 := b14.set rtRow (.inl (bk.node * d))
        let b16 := b15.set rtRow (.inl (treeCtrBase + bk.node * d))
        let b17 := b16.set rtR (.inl (pIdx * d))
        have eb1 : RExecWithin rWSPD (rNatAdd rtAddr rwOrdNext rtOff) a9 b1 1 :=
          exec_rNatAdd ((ha9Fr rwOrdNext (by decide)).trans hOrdNext) ha9Off
        have eb2 : RExecWithin rWSPD (rLoad rtPt rtAddr) b1 b2 1 := by
          have hm : b1.mem (ordNextBase + bk.off) = .inl pIdx := by
            dsimp [b1]; rw [ha9Mem]
            have hltB : ordNextBase + bk.off < subNextBase + 3 * nextK0 := by
              have hBkOffLt' : bk.off < n := hBkOffLt
              have h1 : 1 * n ≤ d * n := Nat.mul_le_mul_right n hd
              rw [Nat.one_mul] at h1
              omega
            exact (hMemO _ (Or.inl hltB)).trans hOrdP
          simpa [b2, hm] using
            exec_rLoad (d := rtPt) (a := rtAddr) (x := b1) (rdata_set_regs_self _ _ _)
        have eb3 : RExecWithin rWSPD (rConstNat rtTmp 4) b2 b3 1 := exec_rConstNat rtTmp 4 b2
        have eb4 : RExecWithin rWSPD (rNatMul rtAddr rtCurNode rtTmp) b3 b4 1 := by
          have hnd : b3.regs rtCurNode = .inl bk.node := by
            dsimp [b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha9Node
          simpa [b4, h4nd] using exec_rNatMul (d := rtAddr) hnd (rdata_set_regs_self _ _ _)
        have eb5 : RExecWithin rWSPD (rNatAdd rtAddr rwTreeNode rtAddr) b4 b5 1 :=
          exec_rNatAdd
            (by dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                exact (ha9Fr rwTreeNode (by decide)).trans hTN)
            (rdata_set_regs_self _ _ _)
        have eb6 : RExecWithin rWSPD (rConstNat rtTmp 0) b5 b6 1 := exec_rConstNat rtTmp 0 b5
        have eb7 : RExecWithin rWSPD (rStore rtAddr rtTmp) b6 b7 1 := by
          have ha : b6.regs rtAddr = .inl (treeNodeBase + 4 * bk.node) := by
            dsimp [b6]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
          have hv : b6.regs rtTmp = .inl 0 := rdata_set_regs_self _ _ _
          simpa [b7, hv] using exec_rStore (a := rtAddr) (s := rtTmp) (x := b6) ha
        have eb8 : RExecWithin rWSPD (rConstNat rtTmp 1) b7 b8 1 := exec_rConstNat rtTmp 1 b7
        have eb9 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) b8 b9 1 :=
          exec_rNatAdd
            (by dsimp [b8, b7, b6]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact rdata_set_regs_self _ _ _)
            (rdata_set_regs_self _ _ _)
        have eb10 : RExecWithin rWSPD (rStore rtAddr rtPt) b9 b10 1 := by
          have hp2 : b9.regs rtPt = .inl pIdx := by
            dsimp [b9, b8, b7, b6, b5, b4, b3]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _
          simpa [b10, hp2] using
            exec_rStore (a := rtAddr) (s := rtPt) (x := b9) (rdata_set_regs_self _ _ _)
        have eb11 : RExecWithin rWSPD (rConstNat rtTmp 2) b10 b11 1 := exec_rConstNat rtTmp 2 b10
        have eb12 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) b11 b12 1 := by
          have ha : b11.regs rtAddr = .inl (treeNodeBase + 4 * bk.node + 1) := by
            dsimp [b11, b10]; rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs]
            exact rdata_set_regs_self _ _ _
          have heq : treeNodeBase + 4 * bk.node + 1 + 2 = treeNodeBase + 4 * bk.node + 3 := by omega
          simpa [b12, heq] using exec_rNatAdd (d := rtAddr) ha (rdata_set_regs_self _ _ _)
        have eb13 : RExecWithin rWSPD (rConstInt rtVal1 0) b12 b13 1 := by
          simpa [b13] using exec_rConstInt rtVal1 0 b12
        have eb14 : RExecWithin rWSPD (rStore rtAddr rtVal1) b13 b14 1 := by
          have ha : b13.regs rtAddr = .inl (treeNodeBase + 4 * bk.node + 3) := by
            dsimp [b13]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
          have hv : b13.regs rtVal1 = .inr (0 : ℝ) := rdata_set_regs_self _ _ _
          simpa [b14, hv] using
            exec_rStore (a := rtAddr) (s := rtVal1) (x := b13) ha
        have eb15 : RExecWithin rWSPD (rNatMul rtRow rtCurNode rwD) b14 b15 1 :=
          exec_rNatMul
            (by dsimp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact ha9Node)
            (by dsimp [b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact (ha9Fr rwD (by decide)).trans hD)
        have eb16 : RExecWithin rWSPD (rNatAdd rtRow rwTreeCtr rtRow) b15 b16 1 :=
          exec_rNatAdd
            (by dsimp [b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact (ha9Fr rwTreeCtr (by decide)).trans hTC)
            (rdata_set_regs_self _ _ _)
        have eb17 : RExecWithin rWSPD (rNatMul rtR rtPt rwD) b16 b17 1 :=
          exec_rNatMul
            (by dsimp [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact rdata_set_regs_self _ _ _)
            (by dsimp [b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact (ha9Fr rwD (by decide)).trans hD)
        have hb17MemOther : ∀ a, a < treeNodeBase + 4 * bk.node ∨
            treeNodeBase + 4 * bk.node + 4 ≤ a → b17.mem a = st.mem a := fun a ha ↦ by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact ha9Mem ▸ rfl
        have hb17TN0 : b17.mem (treeNodeBase + 4 * bk.node) = .inl 0 := by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7]
          repeat (first
            | rw [rdata_set_mem]
            | rw [rdata_write_mem_of_ne _ (by omega)]
            | rw [rdata_write_mem_self])
        have hb17TN1 : b17.mem (treeNodeBase + 4 * bk.node + 1) = .inl pIdx := by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10]
          repeat (first
            | rw [rdata_set_mem]
            | rw [rdata_write_mem_of_ne _ (by omega)]
            | rw [rdata_write_mem_self])
        have hb17TN3 : b17.mem (treeNodeBase + 4 * bk.node + 3) = .inr (0 : ℝ) := by
          dsimp [b17, b16, b15, b14]
          exact rdata_write_mem_self _ _ _
        have hb17Fr : ∀ reg, reg ∉ finScratchRegs → b17.regs reg = x.regs reg := fun reg hreg ↦ by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact ha9Fr reg hreg
        have hb17I : b17.regs rtI = .inl i := by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact ha9I
        have hb17NK : b17.regs rtNextK = .inl (nextK0 + (subsPref i).length) := by
          dsimp [b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact ha9NK
        have hb17Row : b17.regs rtRow = .inl (treeCtrBase + bk.node * d) := by
          dsimp [b17]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
        have hb17R : b17.regs rtR = .inl (pIdx * d) := rdata_set_regs_self _ _ _
        clear_value b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17
        obtain ⟨b18, eb18, hb18Fr, hb18MemO, hb18Ctr⟩ :=
          exec_wspdCopyLeafCoordsCode hp ((hb17Fr rwD (by decide)).trans hD) hb17Row hb17R
            (hPts.agree fun a _ ha2 ↦ (hb17MemOther a (Or.inl (by omega))).trans
              (hMemO a (Or.inl (by omega))))
            (by omega)
        have eLeafTail := (eb9.seq (eb10.seq (eb11.seq (eb12.seq (eb13.seq (eb14.seq
          (eb15.seq (eb16.seq (eb17.seq eb18))))))))).mono (T₂ := 9 + (8 * d + 3)) (by omega)
        have eLeaf := (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq
          (eb8.seq eLeafTail)))))))).mono (T₂ := 8 * d + 20) (by omega)
        refine ⟨b18, (Cslib.Program.ExecWithin.branch_pos hH eLeaf).mono (by omega),
          fun reg hreg ↦ (hb18Fr reg (fun hm ↦ hreg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> decide))).trans (hb17Fr reg hreg),
          (hb18Fr rtI (by decide)).trans hb17I,
          by rw [hSubsEq]; exact (hb18Fr rtNextK (by decide)).trans hb17NK,
          fun a ha ↦ by
            rw [hSubsEq] at ha
            exact (hb18MemO a (by rcases ha with h | ⟨_, h⟩ | h <;> omega)).trans
              ((hb17MemOther a (by rcases ha with h | ⟨_, h⟩ | h <;> omega)).trans (hMemO a ha)),
          fun u hu hNotLeaf ↦ ?_,
          fun k hk hKL1 ↦ ?_,
          by rw [hSubsEq]; intro k hk
             have hKLt : k < bkts.length := by omega
             have hp := hSubsAt k hk
             have hP : ∀ (t : ℕ), t < 3 → b18.mem (subNextBase + 3 * nextK0 + 3 * k + t) =
                 st.mem (subNextBase + 3 * nextK0 + 3 * k + t) := fun t ht ↦
               (hb18MemO _ (Or.inl (by omega))).trans (hb17MemOther _ (Or.inl (by omega)))
             exact ⟨(hP 0 (by omega)).trans hp.1, (hP 1 (by omega)).trans hp.2.1,
               (hP 2 (by omega)).trans hp.2.2⟩⟩
        · have hneBk : u ≠ bk.node := fun heq ↦ hNotLeaf i (by omega) hLen1 heq.symm
          have hOld := hOldTree u hu (fun k hk hL ↦ hNotLeaf k (by omega) hL)
          refine ⟨fun t ht ↦ ?_, fun j ↦ ?_⟩
          · rw [hb18MemO _ (Or.inl (by omega)), hb17MemOther _ (by
              by_cases hlt : u < bk.node
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
            exact hOld.1 t ht
          · rw [hb18MemO _ (by
              by_cases hlt : u < bk.node
              · left; have : (u + 1) * d ≤ bk.node * d := Nat.mul_le_mul_right d hlt
                rw [Nat.add_mul, Nat.one_mul] at this; omega
              · right; have : (bk.node + 1) * d ≤ u * d := Nat.mul_le_mul_right d (by omega)
                rw [Nat.add_mul, Nat.one_mul] at this; omega),
              hb17MemOther _ (Or.inr (by omega))]
            exact hOld.2 j
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hneBk : (bkts[k]'(by omega)).node ≠ bk.node :=
              hBktNodup k i (by omega) hiLt (by omega)
            have hkuLt : (bkts[k]'(by omega)).node < nextNode := (hBktSpec k (by omega)).2.2.1
            exact (hFinDone k hlt hKL1).mono le_rfl (fun _ _ ↦ rfl) hkuLt
              (fun t ht ↦ (hb18MemO _ (Or.inl (by omega))).trans (hb17MemOther _ (by
                by_cases hl : (bkts[k]'(by omega)).node < bk.node
                · exact Or.inl (by omega)
                · exact Or.inr (by omega))))
              (fun j ↦ (hb18MemO _ (by
                by_cases hl : (bkts[k]'(by omega)).node < bk.node
                · left; have : ((bkts[k]'(by omega)).node + 1) * d ≤ bk.node * d :=
                    Nat.mul_le_mul_right d hl
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                · right; have : (bk.node + 1) * d ≤ (bkts[k]'(by omega)).node * d :=
                    Nat.mul_le_mul_right d (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at this; omega)).trans
                (hb17MemOther _ (Or.inr (by omega))))
          · -- Newly finalized leaf `bk.node`!
            left
            dsimp only
            have hPeq : (nmeta bk.node).P = {pts[pIdx]'hp} := by
              rw [hSp.2.2.2.1, hBkSingle]
              ext q
              rw [mem_idxPtsSet_iff (fun r hr ↦ by simp at hr; omega)]
              simp only [Finset.mem_singleton, Finset.mem_toList, Finset.mem_singleton,
                exists_eq_left]
              exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hp, h.symm⟩⟩
            exact ⟨by rw [hPeq, Finset.card_singleton], pIdx, hp, hPeq,
              (hb18MemO _ (Or.inl (by omega))).trans hb17TN0,
              (hb18MemO _ (Or.inl (by omega))).trans hb17TN1,
              (hb18MemO _ (Or.inl (by omega))).trans hb17TN3, hb18Ctr⟩
      · -- Active bucket (`2 ≤ bk.len`): append `(bk.node, bk.off, bk.len)` to `subNext`.
        have hNH : ¬ (realRAMIS rWSPD).Holds (tNatEq rtLen rtTmp) a9 := by
          rw [holds_tNatEq ha9Len ha9Tmp]; exact hLen1
        have hGe2 : 2 ≤ bk.len := by have h1 : 1 ≤ bk.len := hSp.1; omega
        have hSubsEq : subsPref (i + 1) =
            subsPref i ++ [⟨bk.node, bk.off, bk.len, bk.idxs⟩] := by
          rw [hSubsSucc i hiLt]; simp [bk, hGe2]
        set kCur := nextK0 + (subsPref i).length
        have h3k : kCur * 3 = 3 * kCur := Nat.mul_comm _ _
        let c1 := a9.set rtTmp (.inl 3)
        let c2 := c1.set rtAddr (.inl (3 * kCur))
        let c3 := c2.set rtAddr (.inl (subNextBase + 3 * kCur))
        let c4 := c3.write (subNextBase + 3 * kCur) (.inl bk.node)
        let c5 := c4.set rtTmp (.inl 1)
        let c6 := c5.set rtAddr (.inl (subNextBase + 3 * kCur + 1))
        let c7 := c6.write (subNextBase + 3 * kCur + 1) (.inl bk.off)
        let c8 := c7.set rtAddr (.inl (subNextBase + 3 * kCur + 2))
        let c9 := c8.write (subNextBase + 3 * kCur + 2) (.inl bk.len)
        let c10 := c9.set rtNextK (.inl (kCur + 1))
        have ec1 : RExecWithin rWSPD (rConstNat rtTmp 3) a9 c1 1 := exec_rConstNat rtTmp 3 a9
        have ec2 : RExecWithin rWSPD (rNatMul rtAddr rtNextK rtTmp) c1 c2 1 := by
          have hk1 : c1.regs rtNextK = .inl kCur := by
            dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide), ha9NK]
          simpa [c2, h3k] using exec_rNatMul (d := rtAddr) hk1 (rdata_set_regs_self _ _ _)
        have ec3 : RExecWithin rWSPD (rNatAdd rtAddr rwSubNext rtAddr) c2 c3 1 :=
          exec_rNatAdd
            (by dsimp [c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                exact (ha9Fr rwSubNext (by decide)).trans hSN)
            (rdata_set_regs_self _ _ _)
        have ec4 : RExecWithin rWSPD (rStore rtAddr rtCurNode) c3 c4 1 := by
          have hn : c3.regs rtCurNode = .inl bk.node := by
            dsimp [c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]; exact ha9Node
          simpa [c4, hn] using
            exec_rStore (a := rtAddr) (s := rtCurNode) (x := c3) (rdata_set_regs_self _ _ _)
        have ec5 : RExecWithin rWSPD (rConstNat rtTmp 1) c4 c5 1 := exec_rConstNat rtTmp 1 c4
        have ec6 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) c5 c6 1 :=
          exec_rNatAdd
            (by dsimp [c5, c4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_write_regs]
                exact rdata_set_regs_self _ _ _)
            (rdata_set_regs_self _ _ _)
        have ec7 : RExecWithin rWSPD (rStore rtAddr rtOff) c6 c7 1 := by
          have ho : c6.regs rtOff = .inl bk.off := by
            dsimp [c6, c5, c4, c3, c2, c1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact ha9Off
          simpa [c7, ho] using
            exec_rStore (a := rtAddr) (s := rtOff) (x := c6) (rdata_set_regs_self _ _ _)
        have ec8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) c7 c8 1 := by
          have ha : c7.regs rtAddr = .inl (subNextBase + 3 * kCur + 1) := by
            dsimp [c7]; exact rdata_set_regs_self _ _ _
          have h1 : c7.regs rtTmp = .inl 1 := by
            dsimp [c7, c6]; rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _
          have heq : subNextBase + 3 * kCur + 1 + 1 = subNextBase + 3 * kCur + 2 := by omega
          simpa [c8, heq] using exec_rNatAdd (d := rtAddr) ha h1
        have ec9 : RExecWithin rWSPD (rStore rtAddr rtLen) c8 c9 1 := by
          have hl : c8.regs rtLen = .inl bk.len := by
            dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact ha9Len
          simpa [c9, hl] using
            exec_rStore (a := rtAddr) (s := rtLen) (x := c8) (rdata_set_regs_self _ _ _)
        have ec10 : RExecWithin rWSPD (rNatAdd rtNextK rtNextK rtTmp) c9 c10 1 :=
          exec_rNatAdd
            (by dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact ha9NK)
            (by dsimp [c9, c8, c7, c6]
                repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
                exact rdata_set_regs_self _ _ _)
        have hc10MemO : ∀ a, a < subNextBase + 3 * kCur ∨ subNextBase + 3 * kCur + 3 ≤ a →
            c10.mem a = st.mem a := fun a ha ↦ by
          dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact ha9Mem ▸ rfl
        have hc10W0 : c10.mem (subNextBase + 3 * kCur) = .inl bk.node := by
          dsimp [c10, c9, c8, c7, c6, c5, c4]
          repeat (first
            | rw [rdata_set_mem]
            | rw [rdata_write_mem_of_ne _ (by omega)]
            | rw [rdata_write_mem_self])
        have hc10W1 : c10.mem (subNextBase + 3 * kCur + 1) = .inl bk.off := by
          dsimp [c10, c9, c8, c7]
          repeat (first
            | rw [rdata_set_mem]
            | rw [rdata_write_mem_of_ne _ (by omega)]
            | rw [rdata_write_mem_self])
        have hc10W2 : c10.mem (subNextBase + 3 * kCur + 2) = .inl bk.len := by
          dsimp [c10, c9]; exact rdata_write_mem_self _ _ _
        refine ⟨c10,
          (Cslib.Program.ExecWithin.branch_neg hNH
            (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq (ec8.seq
              (ec9.seq ec10)))))))))).mono (by omega),
          fun reg hreg ↦ by
            dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
            exact ha9Fr reg hreg,
          by dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
             repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
             exact ha9I,
          by rw [hSubsEq, List.length_append, List.length_singleton]
             simp [c10, kCur, Nat.add_assoc],
          fun a ha ↦ by
            rw [hSubsEq, List.length_append, List.length_singleton] at ha
            exact (hc10MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> dsimp [kCur] <;> omega)).trans
              (hMemO a (by rcases ha with h | ⟨h1, h2⟩ | h
                           · exact Or.inl h
                           · exact Or.inr (Or.inl ⟨by dsimp [kCur] at *; omega, h2⟩)
                           · exact Or.inr (Or.inr h))),
          fun u hu hNotLeaf ↦
            ⟨fun t ht ↦ (hc10MemO _ (Or.inr (by dsimp [kCur]; omega))).trans
                ((hOldTree u hu (fun k hk hL ↦ hNotLeaf k (by omega) hL)).1 t ht),
              fun j ↦ (hc10MemO _ (Or.inr (by dsimp [kCur]; omega))).trans
                ((hOldTree u hu (fun k hk hL ↦ hNotLeaf k (by omega) hL)).2 j)⟩,
          fun k hk hKL1 ↦ by
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
            · exact (hFinDone k hlt hKL1).mono le_rfl (fun _ _ ↦ rfl) (hBktSpec k (by omega)).2.2.1
                (fun t _ ↦ hc10MemO _ (Or.inr (by dsimp [kCur]; omega)))
                (fun j ↦ hc10MemO _ (Or.inr (by dsimp [kCur]; omega)))
            · exact absurd hKL1 hLen1,
          fun k hk ↦ by
            have hk' : k < (subsPref i).length + 1 := by
              rw [hSubsEq, List.length_append, List.length_singleton] at hk; exact hk
            simp only [hSubsEq]
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk') with hlt | rfl
            · rw [List.getElem_append_left hlt]
              have hp := hSubsAt k hlt
              exact ⟨(hc10MemO _ (Or.inl (by dsimp [kCur]; omega))).trans hp.1,
                (hc10MemO _ (Or.inl (by dsimp [kCur]; omega))).trans hp.2.1,
                (hc10MemO _ (Or.inl (by dsimp [kCur]; omega))).trans hp.2.2⟩
            · rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
              have hEqAddr : subNextBase + 3 * nextK0 + 3 * (subsPref i).length =
                  subNextBase + 3 * kCur := by dsimp [kCur]; omega
              rw [hEqAddr]; exact ⟨hc10W0, hc10W1, hc10W2⟩⟩
    obtain ⟨bOut, eBr, hbFr, hbI, hbNK, hbMemO, hbOldTree, hbFin, hbSubs⟩ := hBranch
    let b1 := bOut.set rtTmp (.inl 1)
    let b2 := b1.set rtI (.inl (i + 1))
    have eInc1 : RExecWithin rWSPD (rConstNat rtTmp 1) bOut b1 1 := exec_rConstNat rtTmp 1 bOut
    have eInc2 : RExecWithin rWSPD (rNatAdd rtI rtI rtTmp) b1 b2 1 :=
      exec_rNatAdd (by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), hbI])
        (rdata_set_regs_self _ _ _)
    have eTail := (eBr.seq (eInc1.seq eInc2)).mono (T₂ := 8 * d + 23) (by omega)
    refine ⟨b2,
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq eTail))))))))).mono (by omega),
      ⟨fun reg hreg ↦ by
          dsimp [b2, b1]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact hbFr reg hreg,
        i + 1, hiLt, rdata_set_regs_self _ _ _,
        by dsimp [b2, b1]
           repeat rw [rdata_set_regs_of_ne _ (by decide)]
           exact hbNK,
        hbMemO, hbOldTree, hbFin, hbSubs⟩,
      by simp only [ν, hI, b2, rdata_set_regs_self]; omega⟩
  obtain ⟨y, eLoop, ⟨hFrY, iEnd, _, hIY, hNKY, hMemY, hOldY, hFinY, hSubsY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx1
  have hiEq : iEnd = bkts.length := by
    have : ¬ iEnd < bkts.length := fun h ↦
      hExit ((holds_tNatLt hIY ((hFrY rtBktCnt (by decide)).trans hBC)).mpr h)
    omega
  subst hiEq
  have hTakeAll : bkts.take bkts.length = bkts := List.take_length
  dsimp only [subsPref] at hNKY hMemY hSubsY
  rw [hTakeAll] at hNKY hMemY hSubsY
  exact ⟨y, (ex1.seq eLoop).mono (by rw [hνx1]; nlinarith),
    hFrY, hNKY, hMemY, hOldY, hFinY, hSubsY⟩

/-! ### Part 3: Combined subproblem processor `wspdProcessSubCode` (`O(d * m)`) -/

private theorem sum_bucket_len_of_partition {L : List WSPDBucket} {U : Finset ℕ}
    (hCard : ∀ (k : ℕ) (hk : k < L.length), (L[k]'hk).idxs.card = (L[k]'hk).len)
    (hDisj : ∀ (k₁ k₂ : ℕ) (h1 : k₁ < L.length) (h2 : k₂ < L.length), k₁ ≠ k₂ →
      Disjoint (L[k₁]'h1).idxs (L[k₂]'h2).idxs)
    (hPart : ∀ p, p ∈ U ↔ ∃ (k : ℕ) (hk : k < L.length), p ∈ (L[k]'hk).idxs) :
    (L.map fun bk ↦ bk.len).sum = U.card := by
  induction L generalizing U with
  | nil =>
    have hU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      rcases (hPart p).mp hp with ⟨_, hk, _⟩; simp at hk
    simp [hU]
  | cons bk tl ih =>
    have hSub : bk.idxs ⊆ U := fun p hp ↦ (hPart p).mpr ⟨0, by simp, hp⟩
    have hPartTl : ∀ p, p ∈ U \ bk.idxs ↔ ∃ (k : ℕ) (hk : k < tl.length), p ∈ (tl[k]'hk).idxs := by
      intro p
      rw [Finset.mem_sdiff, hPart p]
      constructor
      · rintro ⟨⟨k, hk, hpk⟩, hnot⟩
        cases k with
        | zero => exact absurd hpk hnot
        | succ k' => exact ⟨k', by simpa using hk, hpk⟩
      · rintro ⟨k, hk, hpk⟩
        refine ⟨⟨k + 1, by simp; omega, hpk⟩, fun h0 ↦ ?_⟩
        exact Finset.disjoint_left.mp (hDisj 0 (k + 1) (by simp) (by simp; omega) (by omega)) h0 hpk
    have hTl := ih
      (fun k hk ↦ hCard (k + 1) (by simp; omega))
      (fun k₁ k₂ h1 h2 hne ↦
        hDisj (k₁ + 1) (k₂ + 1) (by simp; omega) (by simp; omega) (by omega))
      hPartTl
    have h0 : bk.idxs.card = bk.len := hCard 0 (by simp)
    have hUcard : (U \ bk.idxs).card + bk.idxs.card = U.card :=
      Finset.card_sdiff_add_card_eq_card hSub
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_bucket_sub_one {L : List WSPDBucket} (hPos : ∀ bk ∈ L, 1 ≤ bk.len) :
    (L.map fun bk ↦ bk.len - 1).sum + L.length = (L.map fun bk ↦ bk.len).sum ∧
    ((L.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.len - 1).sum =
      (L.map fun bk ↦ bk.len - 1).sum ∧
    ((L.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.len).sum ≤
      (L.map fun bk ↦ bk.len).sum := by
  induction L with
  | nil => simp
  | cons bk tl ih =>
    have h1 := hPos bk List.mem_cons_self
    obtain ⟨ih1, ih2, ih3⟩ := ih fun b hb ↦ hPos b (List.mem_cons_of_mem _ hb)
    by_cases h2 : 2 ≤ bk.len <;> simp [h2] <;> omega

/-- Process one active subproblem `(rtCurNode, rtOff, rtLen)` (`rtLen ≥ 2`): partial split,
distribute all `d` sorted arrays into `rwOrdNext`, and finalize leaves / enqueue child subproblems
into `rwSubNext`. -/
def wspdProcessSubCode : RCode rWSPD :=
  .seq wspdPartialSplitCode
  (.seq wspdDistributeBucketsCode
        wspdFinalizeBucketsCode)

/-- Correctness and `O(d * m)` step bound for `wspdProcessSubCode`. -/
theorem exec_wspdProcessSubCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {ordBase ordNextBase prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      subNextBase treeNodeBase treeCtrBase curNode0 off m nextNode0 nextK0 : ℕ}
    {lists0 : Fin d → List ℕ} {nmeta0 : ℕ → NodeMeta hd}
    (hN : x.regs rwN = .inl pts.length) (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase) (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hSN : x.regs rwSubNext = .inl subNextBase)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hNN : x.regs rwNextNode = .inl nextNode0)
    (hNK : x.regs rtNextK = .inl nextK0)
    (hCur : x.regs rtCurNode = .inl curNode0)
    (hOff : x.regs rtOff = .inl off) (hLen : x.regs rtLen = .inl m)
    (hm2 : 2 ≤ m) (hOffLe : off + m ≤ pts.length)
    (hCurLt : curNode0 < nextNode0)
    (hNNBound : nextNode0 + 2 * (m - 1) ≤ 2 * pts.length)
    (hNKBound : nextK0 + m ≤ pts.length)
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
    (hDisj : pts.length * d ≤ ordBase ∧ pts.length * d ≤ ordNextBase ∧
      (ordBase + d * pts.length ≤ ordNextBase ∨ ordNextBase + d * pts.length ≤ ordBase) ∧
      ordBase + d * pts.length ≤ prevBase ∧ ordNextBase + d * pts.length ≤ prevBase ∧
      prevBase + d * pts.length ≤ nextBase ∧
      nextBase + d * pts.length ≤ headBase ∧
      headBase + d ≤ tailBase ∧
      tailBase + d ≤ smallBufBase ∧
      smallBufBase + pts.length ≤ ptBktBase ∧
      ptBktBase + pts.length ≤ bktArrBase ∧
      bktArrBase + 4 * pts.length ≤ subNextBase ∧
      subNextBase + 3 * pts.length ≤ treeNodeBase ∧
      treeNodeBase + 8 * pts.length ≤ treeCtrBase) :
    ∃ (y : RData rWSPD) (nextNode1 : ℕ) (nmeta1 : ℕ → NodeMeta hd)
      (newFin : List ℕ) (newSubs : List WSPDSubProb),
      RExecWithin rWSPD wspdProcessSubCode x y ((130 * d + 245) * m + 60) ∧
      (∀ reg, reg ∉ procSubScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rwNextNode = .inl nextNode1 ∧
      y.regs rtNextK = .inl (nextK0 + newSubs.length) ∧
      nextNode0 ≤ nextNode1 ∧ nextNode1 ≤ nextNode0 + 2 * (m - 1) ∧
      (newSubs.map fun sb ↦ sb.len).sum ≤ m ∧
      nextNode1 + 2 * (newSubs.map fun sb ↦ sb.len - 1).sum = nextNode0 + 2 * (m - 1) ∧
      (∀ u < nextNode0, nmeta1 u = nmeta0 u) ∧
      -- Untouched memory outside `[ordNextBase + j*n + off .. +m)`, scratch `[prev..bktArr+4n)`,
      -- `subNext[3*nextK0 .. 3*(nextK0+newSubs.length))`, and finalized tree nodes
      (∀ a, a < prevBase →
        (∀ j : Fin d, a < ordNextBase + j.val * pts.length + off ∨
          ordNextBase + j.val * pts.length + off + m ≤ a) → y.mem a = x.mem a) ∧
      (∀ a, (bktArrBase + 4 * pts.length ≤ a ∧ a < subNextBase + 3 * nextK0) ∨
        (subNextBase + 3 * (nextK0 + newSubs.length) ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
      (∀ u < nextNode0, u ≠ curNode0 →
        (∀ (t : ℕ), t < 4 → y.mem (treeNodeBase + 4 * u + t) = x.mem (treeNodeBase + 4 * u + t)) ∧
        (∀ j : Fin d,
          y.mem (treeCtrBase + u * d + j.val) = x.mem (treeCtrBase + u * d + j.val))) ∧
      -- Finalized nodes (internals + leaf buckets)
      (∀ u ∈ newFin, u = curNode0 ∨ (nextNode0 ≤ u ∧ u < nextNode1)) ∧
      (∀ u ∈ newFin, NodeFinalized hd y.mem treeNodeBase treeCtrBase pts nextNode1 nmeta1 u) ∧
      curNode0 ∈ newFin ∧
      -- Child subproblems (`2 ≤ len ≤ m / 2`)
      SubProbsAt y.mem (subNextBase + 3 * nextK0) newSubs ∧
      newSubs.length ≤ m ∧
      (∀ (k : ℕ) (hk : k < newSubs.length),
        let sb := newSubs[k]'hk
        2 ≤ sb.len ∧ sb.len ≤ m / 2 ∧ sb.idxs.card = sb.len ∧
        nextNode0 ≤ sb.node ∧ sb.node < nextNode1 ∧ sb.node ∉ newFin ∧
        off ≤ sb.off ∧ sb.off + sb.len ≤ off + m ∧
        (nmeta1 sb.node).P = idxPtsSet pts sb.idxs.toList ∧
        (∀ p ∈ sb.idxs, p < pts.length) ∧
        (∀ j : Fin d,
          let subL := (lists0 j).filter fun p ↦ decide (p ∈ sb.idxs)
          NatArrAt y.mem (ordNextBase + j.val * pts.length + sb.off) subL ∧
          subL.length = sb.len ∧ subL.Nodup ∧
          (∀ p ∈ subL, p < pts.length) ∧
          subL.toFinset = sb.idxs ∧
          subL.Pairwise fun a b ↦
            (if h : a < pts.length then (pts[a]'h) j else 0) ≤
            (if h : b < pts.length then (pts[b]'h) j else 0))) ∧
      (∀ (k₁ k₂ : ℕ) (h1 : k₁ < newSubs.length) (h2 : k₂ < newSubs.length), k₁ ≠ k₂ →
        (newSubs[k₁]'h1).node ≠ (newSubs[k₂]'h2).node ∧
        Disjoint (newSubs[k₁]'h1).idxs (newSubs[k₂]'h2).idxs ∧
        ((newSubs[k₁]'h1).off + (newSubs[k₁]'h1).len ≤ (newSubs[k₂]'h2).off ∨
          (newSubs[k₂]'h2).off + (newSubs[k₂]'h2).len ≤ (newSubs[k₁]'h1).off)) ∧
      -- Every fresh node `v ∈ [nextNode0, nextNode1)` is either finalized or in `newSubs`
      (∀ v, nextNode0 ≤ v → v < nextNode1 →
        v ∈ newFin ∨ ∃ (k : ℕ) (hk : k < newSubs.length), (newSubs[k]'hk).node = v) := by
  classical
  set n := pts.length
  have hMulC : n * d = d * n := Nat.mul_comm _ _
  have hMulC2 : pts.length * d = n * d := rfl
  have hMulC3 : d * pts.length = d * n := rfl
  rcases hDisj with ⟨hD0a, hD0b, hDord, hD1a, hD1b, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9, hD10⟩
  -- Stage 1: Partial split.
  obtain ⟨y1, nn1, nmeta1, bkts, newInt, eSplit, hy1Fr, hy1MemO, hy1OldTree, hnn1Eq, hnn1Le,
    hy1NN, hy1BC, hMetaEq, hIntLen, _, hIntRange, hIntFin, hCurInNewInt, hBkt1, hBktLeM,
    hy1BktsAt, hBktSpec, hBktDisj, hBktOff, hPart, hCovV, _, _, _⟩ :=
    exec_wspdPartialSplitCode hd hPtsNd hN hD hOrd hPrev hNext hHead hTail hSB hPB hBA hTN hTC
      hNN hCur hOff hLen hm2 hOffLe hCurLt hNNBound hPts hSlice hLens hNds hBnds hSame hSorts
      hMetaCur ⟨hD0a, hD1a, hD2, hD3, hD4, hD5, hD6, hD7, by omega, hD10⟩
  -- Stage 2: Distribute buckets across all `d` coordinates.
  obtain ⟨y2, eDist, hy2Fr, hy2MemO, hy2B012, hy2Arr⟩ :=
    exec_wspdDistributeBucketsCode hd
      ((hy1Fr rwN (by decide)).trans hN) ((hy1Fr rwD (by decide)).trans hD)
      ((hy1Fr rwOrd (by decide)).trans hOrd) ((hy1Fr rwOrdNext (by decide)).trans hOrdNext)
      ((hy1Fr rwPtBkt (by decide)).trans hPB) ((hy1Fr rwBktArr (by decide)).trans hBA)
      ((hy1Fr rtOff (by decide)).trans hOff) ((hy1Fr rtLen (by decide)).trans hLen)
      hy1BC hBktLeM hOffLe
      (fun j ↦ (hSlice j).agree fun a ha1 ha2 ↦ by
        have hLenJ := hLens j
        have hj : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hj
        exact hy1MemO a (Or.inl (by omega)))
      hLens hNds hSame hy1BktsAt
      (fun k hk ↦ ⟨(hBktSpec k hk).2.2.1, (hBktOff k hk).1, (hBktOff k hk).2,
        (hBktSpec k hk).2.2.2.2.2.2.2⟩)
      (fun k₁ k₂ h1 h2 hne ↦ ⟨(hBktDisj k₁ k₂ h1 h2 hne).2.1, (hBktDisj k₁ k₂ h1 h2 hne).2.2⟩)
      hPart ⟨hDord, by omega, by omega, hD7⟩
  -- Helper properties for each bucket's filtered list along coordinate `j`.
  have hFiltSpec : ∀ (j : Fin d) (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      let subL := (lists0 j).filter fun p ↦ decide (p ∈ bk.idxs)
      subL.length = bk.len ∧ subL.Nodup ∧ (∀ p ∈ subL, p < n) ∧
      subL.toFinset = bk.idxs ∧
      (subL.Pairwise fun a b ↦
        (if h : a < n then (pts[a]'h) j else 0) ≤
        (if h : b < n then (pts[b]'h) j else 0)) := fun j k hk ↦ by
    set bk := bkts[k]'hk
    set subL := (lists0 j).filter fun p ↦ decide (p ∈ bk.idxs)
    have hnd : subL.Nodup := (hNds j).filter _
    have hfs : subL.toFinset = bk.idxs := by
      ext p; simp only [subL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨fun h ↦ h.2, fun hp ↦ ⟨?_, hp⟩⟩
      rw [← List.mem_toFinset, hSame j, List.mem_toFinset]
      exact (hPart p).mpr ⟨k, hk, hp⟩
    have hlen : subL.length = bk.len := by
      rw [← List.toFinset_card_of_nodup hnd, hfs, (hBktSpec k hk).2.2.1]
    exact ⟨hlen, hnd, fun p hp ↦ hBnds j p (List.mem_filter.mp hp).1, hfs, (hSorts j).filter _⟩
  -- Stage 3: Finalize leaves and enqueue active child subproblems.
  have hY2BktSpec : ∀ (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      1 ≤ bk.len ∧ bk.idxs.card = bk.len ∧ bk.node < nn1 ∧
      (nmeta1 bk.node).P = idxPtsSet pts bk.idxs.toList ∧
      (bk.len = 1 → ∃ pIdx < n,
        bk.off < n ∧ bk.idxs = {pIdx} ∧ y2.mem (ordNextBase + bk.off) = .inl pIdx) := fun k hk ↦ by
    have hSp := hBktSpec k hk
    have hOffK := hBktOff k hk
    refine ⟨hSp.1, hSp.2.2.1, hSp.2.2.2.1, hSp.2.2.2.2.2.2.1, fun h1 ↦ ?_⟩
    obtain ⟨hlen, _, hbnd, hfs, _⟩ := hFiltSpec ⟨0, hd⟩ k hk
    set subL := (lists0 ⟨0, hd⟩).filter fun p ↦ decide (p ∈ (bkts[k]'hk).idxs)
    rcases List.length_eq_one_iff.mp (show subL.length = 1 by omega) with ⟨p0, hp0Eq⟩
    have hp0 : p0 < n := hbnd p0 (by rw [hp0Eq]; exact List.mem_cons_self)
    have hSingle : (bkts[k]'hk).idxs = {p0} := by rw [← hfs, hp0Eq]; simp
    have hArr0 := hy2Arr ⟨0, hd⟩ k hk 0 (by change 0 < subL.length; omega)
    simp only [Nat.zero_mul, Nat.add_zero] at hArr0
    have hGet0 : ((lists0 ⟨0, hd⟩).filter fun p ↦ decide (p ∈ (bkts[k]'hk).idxs))[0]'(by
        change 0 < subL.length; omega) = p0 := by
      change subL[0]'(by omega) = p0; simp [hp0Eq]
    rw [hGet0] at hArr0
    exact ⟨p0, hp0, by omega, hSingle, hArr0⟩
  have hY2Pts : WSPDPtsAt y2.mem 0 pts :=
    hPts.agree fun a _ ha2 ↦ by
      rw [hy2MemO a (fun j ↦ Or.inl (by omega)) (Or.inl (by omega)),
        hy1MemO a (Or.inl (by omega))]
  obtain ⟨y3, eFin, hy3Fr, hy3NK, hy3MemO, hy3OldTree, hy3LeafFin, hy3SubsAt⟩ :=
    exec_wspdFinalizeBucketsCode hd (nextNode := nn1) (nmeta := nmeta1)
      ((hy2Fr rwD (by decide)).trans ((hy1Fr rwD (by decide)).trans hD))
      ((hy2Fr rwOrdNext (by decide)).trans ((hy1Fr rwOrdNext (by decide)).trans hOrdNext))
      ((hy2Fr rwBktArr (by decide)).trans ((hy1Fr rwBktArr (by decide)).trans hBA))
      ((hy2Fr rwSubNext (by decide)).trans ((hy1Fr rwSubNext (by decide)).trans hSN))
      ((hy2Fr rwTreeNode (by decide)).trans ((hy1Fr rwTreeNode (by decide)).trans hTN))
      ((hy2Fr rwTreeCtr (by decide)).trans ((hy1Fr rwTreeCtr (by decide)).trans hTC))
      ((hy2Fr rtBktCnt (by decide)).trans hy1BC)
      ((hy2Fr rtNextK (by decide)).trans ((hy1Fr rtNextK (by decide)).trans hNK))
      hY2Pts hy2B012 hY2BktSpec
      (fun k₁ k₂ h1 h2 hne ↦ (hBktDisj k₁ k₂ h1 h2 hne).1)
      (by omega) (by omega) ⟨hD0b, by omega, hD8, hD9, hD10⟩
  -- Assemble combined results.
  let leafNodes : List ℕ :=
    (bkts.filter fun bk ↦ decide (bk.len = 1)).map fun bk ↦ bk.node
  let newFin : List ℕ := newInt ++ leafNodes
  let newSubs : List WSPDSubProb :=
    (bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ ⟨bk.node, bk.off, bk.len, bk.idxs⟩
  have hNewSubsLe : newSubs.length ≤ m := by
    dsimp [newSubs]; rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) hBktLeM
  have hY2TreePres : ∀ a, bktArrBase + 4 * n ≤ a → y2.mem a = y1.mem a := fun a ha ↦
    hy2MemO a (fun j ↦ by
      have hj : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
      rw [Nat.add_mul, Nat.one_mul] at hj
      exact Or.inr (by omega)) (Or.inr (by omega))
  -- Map each element of `newSubs` back to a unique index `k < bkts.length`.
  have hSubBack : ∀ (i : ℕ) (hi : i < newSubs.length),
      ∃ (k : ℕ) (hk : k < bkts.length),
        newSubs[i]'hi = ⟨(bkts[k]'hk).node, (bkts[k]'hk).off, (bkts[k]'hk).len, (bkts[k]'hk).idxs⟩ ∧
        2 ≤ (bkts[k]'hk).len := fun i hi ↦ by
    have hmem : newSubs[i]'hi ∈ newSubs := List.getElem_mem hi
    rcases List.mem_map.mp hmem with ⟨bk, hbkF, hEq⟩
    rcases List.mem_filter.mp hbkF with ⟨hbkM, h2⟩
    rcases List.getElem_of_mem hbkM with ⟨k, hk, rfl⟩
    exact ⟨k, hk, hEq.symm, of_decide_eq_true h2⟩
  have hNewSubsNd : ∀ (i₁ i₂ : ℕ) (h1 : i₁ < newSubs.length) (h2 : i₂ < newSubs.length),
      i₁ ≠ i₂ → (newSubs[i₁]'h1).node ≠ (newSubs[i₂]'h2).node := by
    have hNdBkt : (bkts.map fun bk ↦ bk.node).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      simp only [List.getElem_map] at hab
      by_contra hne
      exact hBktDisj a.val b.val (by simpa using a.isLt) (by simpa using b.isLt)
        (fun h ↦ hne (Fin.ext h)) |>.1 hab
    have hNdF : ((bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.node).Nodup :=
      hNdBkt.sublist (List.Sublist.map _ (List.filter_sublist))
    have hEqMap : (newSubs.map fun sb ↦ sb.node) =
        (bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.node := by
      simp [newSubs, List.map_map, Function.comp_def]
    rw [← hEqMap, List.nodup_iff_injective_getElem] at hNdF
    intro i₁ i₂ h1 h2 hne heq
    have := hNdF (a₁ := ⟨i₁, by simpa using h1⟩) (a₂ := ⟨i₂, by simpa using h2⟩)
      (by simpa using heq)
    exact hne (Fin.mk.inj this)
  have hBktLenSum : (bkts.map fun bk ↦ bk.len).sum = m := by
    have hU := sum_bucket_len_of_partition (L := bkts) (U := (lists0 ⟨0, hd⟩).toFinset)
      (fun k hk ↦ (hBktSpec k hk).2.2.1)
      (fun k₁ k₂ h1 h2 hne ↦ (hBktDisj k₁ k₂ h1 h2 hne).2.1)
      (fun p ↦ by rw [List.mem_toFinset]; exact hPart p)
    rw [List.toFinset_card_of_nodup (hNds ⟨0, hd⟩), hLens ⟨0, hd⟩] at hU
    exact hU
  obtain ⟨hSub1, hSub2, hSub3⟩ := sum_bucket_sub_one (L := bkts) fun bk hbk ↦ by
    rcases List.getElem_of_mem hbk with ⟨k, hk, rfl⟩; exact (hBktSpec k hk).1
  have hMapLen : (newSubs.map fun sb ↦ sb.len) =
      (bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.len := by
    simp [newSubs, List.map_map, Function.comp_def]
  have hMapSub : (newSubs.map fun sb ↦ sb.len - 1) =
      (bkts.filter fun bk ↦ decide (2 ≤ bk.len)).map fun bk ↦ bk.len - 1 := by
    simp [newSubs, List.map_map, Function.comp_def]
  refine ⟨y3, nn1, nmeta1, newFin, newSubs,
    (eSplit.seq (eDist.seq eFin)).mono (by nlinarith),
    fun reg hreg ↦ by
      have hSubF : ∀ r ∈ finScratchRegs, r ∈ procSubScratchRegs := by decide
      have hSubD : ∀ r ∈ distScratchRegs, r ∈ procSubScratchRegs := by decide
      have hSubS : ∀ r ∈ splitScratchRegs, r ∈ procSubScratchRegs := by decide
      rw [hy3Fr reg (fun hm ↦ hreg (hSubF reg hm)),
        hy2Fr reg (fun hm ↦ hreg (hSubD reg hm)),
        hy1Fr reg (fun hm ↦ hreg (hSubS reg hm))],
    (hy3Fr rwNextNode (by decide)).trans ((hy2Fr rwNextNode (by decide)).trans hy1NN),
    hy3NK, by omega, hnn1Le,
    by rw [hMapLen]; omega,
    by rw [hMapSub, hSub2]; omega,
    hMetaEq,
    fun a ha1 ha2 ↦ (hy3MemO a (Or.inl (by omega))).trans
      ((hy2MemO a ha2 (Or.inl (by omega))).trans (hy1MemO a (Or.inl ha1))),
    fun a ha ↦ by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
      · exact (hy3MemO a (Or.inl h2)).trans
          ((hY2TreePres a h1).trans (hy1MemO a (Or.inr (Or.inl ⟨h1, by omega⟩))))
      · exact (hy3MemO a (Or.inr (Or.inl ⟨h1, h2⟩))).trans
          ((hY2TreePres a (by omega)).trans (hy1MemO a (Or.inr (Or.inl ⟨by omega, h2⟩))))
      · exact (hy3MemO a (Or.inr (Or.inr h3))).trans
          ((hY2TreePres a (by omega)).trans (hy1MemO a (Or.inr (Or.inr h3)))),
    fun u hu hne ↦ by
      have hOld3 := hy3OldTree u (by omega) (fun k hk _ heq ↦ by
        have := (hBktSpec k hk).2.2.2.2.1; omega)
      refine ⟨fun t ht ↦ (hOld3.1 t ht).trans
          ((hY2TreePres _ (by omega)).trans ((hy1OldTree u hu hne).1 t ht)),
        fun j ↦ (hOld3.2 j).trans
          ((hY2TreePres _ (by omega)).trans ((hy1OldTree u hu hne).2 j))⟩,
    fun u hu ↦ by
      simp only [newFin, List.mem_append] at hu
      rcases hu with hI | hL
      · exact hIntRange u hI
      · rcases List.mem_map.mp hL with ⟨bk, hbkF, rfl⟩
        rcases List.getElem_of_mem (List.mem_filter.mp hbkF).1 with ⟨k, hk, rfl⟩
        exact Or.inr ⟨(hBktSpec k hk).2.2.2.2.1, (hBktSpec k hk).2.2.2.1⟩,
    fun u hu ↦ by
      simp only [newFin, List.mem_append] at hu
      rcases hu with hI | hL
      · have huLt : u < nn1 := by rcases hIntRange u hI with rfl | ⟨_, h2⟩ <;> omega
        have hOld3 := hy3OldTree u huLt (fun k hk _ heq ↦ (hBktSpec k hk).2.2.2.2.2.1 (heq ▸ hI))
        exact (hIntFin u hI).mono le_rfl (fun _ _ ↦ rfl) huLt
          (fun t ht ↦ (hOld3.1 t ht).trans (hY2TreePres _ (by omega)))
          (fun j ↦ (hOld3.2 j).trans (hY2TreePres _ (by omega)))
      · rcases List.mem_map.mp hL with ⟨bk, hbkF, rfl⟩
        rcases List.mem_filter.mp hbkF with ⟨hbkM, h1⟩
        rcases List.getElem_of_mem hbkM with ⟨k, hk, rfl⟩
        exact hy3LeafFin k hk (of_decide_eq_true h1),
    List.mem_append.mpr (Or.inl hCurInNewInt),
    hy3SubsAt, hNewSubsLe,
    fun i hi ↦ by
      obtain ⟨k, hk, hEq, h2⟩ := hSubBack i hi
      rw [hEq]
      have hSp := hBktSpec k hk
      have hOff := hBktOff k hk
      refine ⟨h2, hSp.2.1, hSp.2.2.1, hSp.2.2.2.2.1, hSp.2.2.2.1, ?_, hOff.1, hOff.2,
        hSp.2.2.2.2.2.2.1, fun p hp ↦ (hSp.2.2.2.2.2.2.2 p hp).1, fun j ↦ ?_⟩
      · intro hm
        simp only [newFin, List.mem_append] at hm
        rcases hm with hI | hL
        · exact hSp.2.2.2.2.2.1 hI
        · rcases List.mem_map.mp hL with ⟨bk', hbk'F, hNodeEq⟩
          rcases List.mem_filter.mp hbk'F with ⟨hbk'M, h1'⟩
          rcases List.getElem_of_mem hbk'M with ⟨k', hk', rfl⟩
          by_cases hkeq : k' = k
          · subst hkeq; have := of_decide_eq_true h1'; omega
          · exact (hBktDisj k' k hk' hk hkeq).1 hNodeEq
      · obtain ⟨hlen, hnd, hbnd, hfs, hpw⟩ := hFiltSpec j k hk
        refine ⟨(hy2Arr j k hk).agree fun a ha1 ha2 ↦ ?_, hlen, hnd, hbnd, hfs, hpw⟩
        have hj : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hj
        exact hy3MemO a (Or.inl (by omega)),
    fun i₁ i₂ h1 h2 hne ↦ by
      obtain ⟨k₁, hk₁, hEq₁, _⟩ := hSubBack i₁ h1
      obtain ⟨k₂, hk₂, hEq₂, _⟩ := hSubBack i₂ h2
      have hNodeNe := hNewSubsNd i₁ i₂ h1 h2 hne
      rw [hEq₁, hEq₂] at hNodeNe ⊢
      have hkNe : k₁ ≠ k₂ := fun h ↦ hNodeNe (by subst h; rfl)
      exact hBktDisj k₁ k₂ hk₁ hk₂ hkNe,
    fun v hv1 hv2 ↦ by
      rcases hCovV v hv1 hv2 with hI | ⟨k, hk, hEq⟩
      · exact Or.inl (List.mem_append.mpr (Or.inl hI))
      · by_cases h1 : (bkts[k]'hk).len = 1
        · left; refine List.mem_append.mpr (Or.inr ?_)
          exact List.mem_map.mpr ⟨bkts[k]'hk,
            List.mem_filter.mpr ⟨List.getElem_mem hk, decide_eq_true h1⟩, hEq⟩
        · right
          have h2 : 2 ≤ (bkts[k]'hk).len := by have := (hBktSpec k hk).1; omega
          have hMem : (⟨(bkts[k]'hk).node, (bkts[k]'hk).off, (bkts[k]'hk).len,
              (bkts[k]'hk).idxs⟩ : WSPDSubProb) ∈ newSubs :=
            List.mem_map.mpr ⟨bkts[k]'hk,
              List.mem_filter.mpr ⟨List.getElem_mem hk, decide_eq_true h2⟩, rfl⟩
          rcases List.getElem_of_mem hMem with ⟨idx, hidx, hGet⟩
          exact ⟨idx, hidx, by rw [hGet]; exact hEq⟩⟩

end Papers.arxiv_2502_17600
