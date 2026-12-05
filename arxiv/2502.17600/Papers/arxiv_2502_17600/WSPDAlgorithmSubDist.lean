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

public import Papers.arxiv_2502_17600.WSPDAlgorithmSubSplit

import Mathlib.Tactic.Linarith

/-!
# Bucket Distribution on the Real RAM (`arXiv:2502.17600`)

This module implements `wspdDistributeBucketsCode`, the `O(d * m)` coordinate-distribution stage
for one subproblem in Stage 2 of the Callahan–Kosaraju fair split-tree algorithm (Lemma `callahan`,
`main.tex:440-442`): scattering all `d` sorted index slices `[off, off + m)` from `rwOrd` into
`rwOrdNext` according to `rwPtBkt` while preserving sortedness along every coordinate axis.

## Main definitions

- `WSPDSubProb`, `SubProbsAt`, `distScratchRegs`, `finScratchRegs`, `procSubScratchRegs`.
- `wspdResetCursorsCode`, `wspdScatterCoordCode`, `wspdDistributeBucketsCode`.

## Main results

- `exec_wspdDistributeBucketsCode`: correctness and `(35 * m + 15) * d + 5` step bound.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Subproblem records and scratch register sets -/

/-- An active subproblem `(node, off, len, idxs)` queued for the next level of tree building. -/
structure WSPDSubProb where
  /-- Tree node index represented by this subproblem. -/
  node : ℕ
  /-- Starting offset inside `[0, n)` in the coordinate-order arrays. -/
  off : ℕ
  /-- Number of points in this subproblem (`2 ≤ len`). -/
  len : ℕ
  /-- Exact finset of point indices (`< n`) in this subproblem. -/
  idxs : Finset ℕ

/-- Subproblem array at `subBase` stores `subs` as 3-word records `(node, off, len)`. -/
@[expose] def SubProbsAt (mem : ℕ → realRAM.Value) (subBase : ℕ) (subs : List WSPDSubProb) :
    Prop :=
  ∀ (k : ℕ) (hk : k < subs.length),
    mem (subBase + 3 * k) = .inl (subs[k]'hk).node ∧
    mem (subBase + 3 * k + 1) = .inl (subs[k]'hk).off ∧
    mem (subBase + 3 * k + 2) = .inl (subs[k]'hk).len

/-- Scratch registers clobbered by `wspdDistributeBucketsCode`. -/
@[expose] def distScratchRegs : List (Fin rWSPD) :=
  [rtJ, rtI, rtR, rtRow, rtPt, rtAddr, rtTmp, rtVal1, rtVal2]

/-- Scratch registers clobbered by `wspdFinalizeBucketsCode`. -/
@[expose] def finScratchRegs : List (Fin rWSPD) :=
  [rtNextK, rtCurNode, rtOff, rtLen, rtPt, rtJ, rtI, rtR, rtRow, rtAddr, rtTmp, rtVal1, rtVal2]

/-- Scratch registers clobbered by `wspdProcessSubCode`. -/
@[expose] def procSubScratchRegs : List (Fin rWSPD) :=
  [rwNextNode, rtNextK, rtWriteOff, rtCurNode, rtOff, rtLen, rtHalf, rtRem, rtBktCnt,
    rtBestJ, rtBestMid, rtSzSmall, rtLeftSmall, rtPt, rtJ, rtI, rtR, rtRow, rtAddr, rtTmp,
    rtVal1, rtVal2]

/-! ### Part 1: Bucket distribution `wspdDistributeBucketsCode` (`O(d * m)`) -/

/-- Reset bucket cursor `bktArr[4*k + 3] := bktArr[4*k + 1]` for `k = 0 .. rtBktCnt - 1`. -/
@[expose] def wspdResetCursorsCode : RCode rWSPD :=
  .seq (rConstNat rtI 0)
  (.loop (tNatLt rtI rtBktCnt)
    (.seq (rConstNat rtTmp 4)
    (.seq (rNatMul rtAddr rtI rtTmp)
    (.seq (rNatAdd rtAddr rwBktArr rtAddr)
    (.seq (rConstNat rtTmp 1)
    (.seq (rNatAdd rtAddr rtAddr rtTmp)
    (.seq (rLoad rtVal1 rtAddr)
    (.seq (rConstNat rtTmp 2)
    (.seq (rNatAdd rtAddr rtAddr rtTmp)
    (.seq (rStore rtAddr rtVal1)
    (.seq (rConstNat rtTmp 1)
          (rNatAdd rtI rtI rtTmp))))))))))))

/-- Scatter `ord[rtRow + rtOff .. rtRow + rtOff + rtLen)` into `ordNext` using `rwPtBkt` and
the cursors at `bktArr[4*bk + 3]`. -/
@[expose] def wspdScatterCoordCode : RCode rWSPD :=
  .seq (rConstNat rtI 0)
  (.loop (tNatLt rtI rtLen)
    (.seq (rNatAdd rtAddr rtRow rtOff)
    (.seq (rNatAdd rtAddr rtAddr rtI)
    (.seq (rNatAdd rtAddr rwOrd rtAddr)
    (.seq (rLoad rtPt rtAddr)
    (.seq (rNatAdd rtAddr rwPtBkt rtPt)
    (.seq (rLoad rtR rtAddr)
    (.seq (rConstNat rtTmp 4)
    (.seq (rNatMul rtVal1 rtR rtTmp)
    (.seq (rNatAdd rtVal1 rwBktArr rtVal1)
    (.seq (rConstNat rtTmp 3)
    (.seq (rNatAdd rtVal1 rtVal1 rtTmp)
    (.seq (rLoad rtVal2 rtVal1)
    (.seq (rNatAdd rtAddr rtRow rtVal2)
    (.seq (rNatAdd rtAddr rwOrdNext rtAddr)
    (.seq (rStore rtAddr rtPt)
    (.seq (rConstNat rtTmp 1)
    (.seq (rNatAdd rtVal2 rtVal2 rtTmp)
    (.seq (rStore rtVal1 rtVal2)
          (rNatAdd rtI rtI rtTmp))))))))))))))))))))

/-- Distribute all `d` sorted coordinate arrays `[rtOff, rtOff + rtLen)` from `rwOrd` into
`rwOrdNext`, preserving sorted order within each bucket. -/
def wspdDistributeBucketsCode : RCode rWSPD :=
  .seq (rConstNat rtJ 0)
  (.loop (tNatLt rtJ rwD)
    (.seq wspdResetCursorsCode
    (.seq (rNatMul rtRow rtJ rwN)
    (.seq wspdScatterCoordCode
    (.seq (rConstNat rtTmp 1)
          (rNatAdd rtJ rtJ rtTmp))))))

private theorem exec_wspdResetCursorsCode {x : RData rWSPD}
    {bktArrBase : ℕ} {bkts : List WSPDBucket}
    (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hBC : x.regs rtBktCnt = .inl bkts.length)
    (hBkt012 : ∀ (k : ℕ) (hk : k < bkts.length),
      x.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
      x.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
      x.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdResetCursorsCode x y (13 * bkts.length + 3) ∧
      (∀ reg, reg ∉ ([rtI, rtAddr, rtTmp, rtVal1] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a → y.mem a = x.mem a) ∧
      BucketsAt y.mem bktArrBase bkts := by
  let S : List (Fin rWSPD) := [rtI, rtAddr, rtTmp, rtVal1]
  let x1 := x.set rtI (.inl 0)
  have ex1 : RExecWithin rWSPD (rConstNat rtI 0) x x1 1 := exec_rConstNat rtI 0 x
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a → st.mem a = x.mem a) ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      st.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
      st.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
      st.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) ∧
    ∃ (i : ℕ) (hiLe : i ≤ bkts.length),
      st.regs rtI = .inl i ∧
      (∀ (k : ℕ) (hk : k < i), st.mem (bktArrBase + 4 * k + 3) = .inl (bkts[k]'(by omega)).off)
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rtI with
    | .inl i => bkts.length - i
    | _ => 0
  have hQx1 : Q x1 :=
    ⟨fun reg hreg ↦ rdata_set_of_not_mem hreg (by decide),
      fun _ _ ↦ rfl, hBkt012, 0, Nat.zero_le _, rdata_set_regs_self _ _ _, fun _ h ↦ by omega⟩
  have hνx1 : ν x1 = bkts.length := by simp [ν, x1]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtI rtBktCnt) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rConstNat rtTmp 4)
        (.seq (rNatMul rtAddr rtI rtTmp)
        (.seq (rNatAdd rtAddr rwBktArr rtAddr)
        (.seq (rConstNat rtTmp 1)
        (.seq (rNatAdd rtAddr rtAddr rtTmp)
        (.seq (rLoad rtVal1 rtAddr)
        (.seq (rConstNat rtTmp 2)
        (.seq (rNatAdd rtAddr rtAddr rtTmp)
        (.seq (rStore rtAddr rtVal1)
        (.seq (rConstNat rtTmp 1)
              (rNatAdd rtI rtI rtTmp))))))))))) st st' 11 ∧ Q st' ∧ ν st' < ν st := by
    intro st hQ hT
    rcases hQ with ⟨hFr, hMemO, h012, i, hiLe, hI, hCur⟩
    have hiLt : i < bkts.length := (holds_tNatLt hI ((hFr rtBktCnt (by decide)).trans hBC)).mp hT
    set bk := bkts[i]'hiLt
    have h4i : i * 4 = 4 * i := Nat.mul_comm _ _
    let a1 := st.set rtTmp (.inl 4)
    let a2 := a1.set rtAddr (.inl (4 * i))
    let a3 := a2.set rtAddr (.inl (bktArrBase + 4 * i))
    let a4 := a3.set rtTmp (.inl 1)
    let a5 := a4.set rtAddr (.inl (bktArrBase + 4 * i + 1))
    let a6 := a5.set rtVal1 (.inl bk.off)
    let a7 := a6.set rtTmp (.inl 2)
    let a8 := a7.set rtAddr (.inl (bktArrBase + 4 * i + 3))
    let a9 := a8.write (bktArrBase + 4 * i + 3) (.inl bk.off)
    let a10 := a9.set rtTmp (.inl 1)
    let a11 := a10.set rtI (.inl (i + 1))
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
    have e4 : RExecWithin rWSPD (rConstNat rtTmp 1) a3 a4 1 := exec_rConstNat rtTmp 1 a3
    have e5 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a4 a5 1 :=
      exec_rNatAdd (by dsimp [a4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
    have e6 : RExecWithin rWSPD (rLoad rtVal1 rtAddr) a5 a6 1 := by
      have hm : a5.mem (bktArrBase + 4 * i + 1) = .inl bk.off := (h012 i hiLt).2.1
      simpa [a6, hm] using
        exec_rLoad (d := rtVal1) (a := rtAddr) (x := a5) (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin rWSPD (rConstNat rtTmp 2) a6 a7 1 := exec_rConstNat rtTmp 2 a6
    have e8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a7 a8 1 := by
      have ha : a7.regs rtAddr = .inl (bktArrBase + 4 * i + 1) := by
        dsimp [a7, a6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have heq : bktArrBase + 4 * i + 1 + 2 = bktArrBase + 4 * i + 3 := by omega
      simpa [a8, heq] using exec_rNatAdd (d := rtAddr) ha (rdata_set_regs_self _ _ _)
    have e9 : RExecWithin rWSPD (rStore rtAddr rtVal1) a8 a9 1 := by
      have hv : a8.regs rtVal1 = .inl bk.off := by
        dsimp [a8, a7]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      simpa [a9, hv] using
        exec_rStore (a := rtAddr) (s := rtVal1) (x := a8) (rdata_set_regs_self _ _ _)
    have e10 : RExecWithin rWSPD (rConstNat rtTmp 1) a9 a10 1 := exec_rConstNat rtTmp 1 a9
    have e11 : RExecWithin rWSPD (rNatAdd rtI rtI rtTmp) a10 a11 1 :=
      exec_rNatAdd
        (by dsimp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hI)
        (rdata_set_regs_self _ _ _)
    refine ⟨a11,
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
        (e10.seq e11)))))))))).mono (by omega),
      ⟨fun reg hreg ↦ by
          dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hFr reg hreg,
        fun a ha ↦ by
          dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
          exact hMemO a ha,
        fun k hk ↦ ⟨by
            dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact (h012 k hk).1,
          by dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact (h012 k hk).2.1,
          by dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
             repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
             exact (h012 k hk).2.2⟩,
        i + 1, hiLt, rdata_set_regs_self _ _ _, fun k hk ↦ by
          dsimp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact hCur k hlt
          · exact rdata_write_mem_self _ _ _⟩,
      by simp only [ν, hI, a11, rdata_set_regs_self]; omega⟩
  obtain ⟨y, eLoop, ⟨hFrY, hMemY, h012Y, iEnd, _, hIY, hCurY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx1
  have hiEq : iEnd = bkts.length := by
    have : ¬ iEnd < bkts.length := fun h ↦
      hExit ((holds_tNatLt hIY ((hFrY rtBktCnt (by decide)).trans hBC)).mpr h)
    omega
  subst hiEq
  refine ⟨y, (ex1.seq eLoop).mono (by rw [hνx1]; omega), hFrY, hMemY,
    fun k hk ↦ ⟨(h012Y k hk).1, (h012Y k hk).2.1, (h012Y k hk).2.2, hCurY k hk⟩⟩

/-- Scatter one coordinate `j`'s slice `L` from `ord[j*n + off ..)` into `ordNext`. -/
private theorem exec_wspdScatterCoordCode {x : RData rWSPD}
    {n ordBase ordNextBase ptBktBase bktArrBase off m jVal : ℕ}
    {L : List ℕ} {bkts : List WSPDBucket}
    (hOrd : x.regs rwOrd = .inl ordBase) (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase) (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hRow : x.regs rtRow = .inl (jVal * n)) (hOff : x.regs rtOff = .inl off)
    (hLen : x.regs rtLen = .inl m)
    (hLlen : L.length = m) (hLnd : L.Nodup)
    (hLAt : NatArrAt x.mem (ordBase + jVal * n + off) L)
    (hBktsAt : BucketsAt x.mem bktArrBase bkts)
    (hBktSpec : ∀ (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      bk.idxs.card = bk.len ∧
      off ≤ bk.off ∧ bk.off + bk.len ≤ off + m ∧
      (∀ p ∈ bk.idxs, p < n ∧ x.mem (ptBktBase + p) = .inl k))
    (hBktDisj : ∀ (k₁ k₂ : ℕ) (h1 : k₁ < bkts.length) (h2 : k₂ < bkts.length), k₁ ≠ k₂ →
      Disjoint (bkts[k₁]'h1).idxs (bkts[k₂]'h2).idxs ∧
      ((bkts[k₁]'h1).off + (bkts[k₁]'h1).len ≤ (bkts[k₂]'h2).off ∨
        (bkts[k₂]'h2).off + (bkts[k₂]'h2).len ≤ (bkts[k₁]'h1).off))
    (hPart : ∀ p, p ∈ L ↔ ∃ (k : ℕ) (hk : k < bkts.length), p ∈ (bkts[k]'hk).idxs)
    (hDisjOrd : ordBase + jVal * n + off + m ≤ ordNextBase + jVal * n + off ∨
      ordNextBase + jVal * n + off + m ≤ ordBase + jVal * n + off)
    (hDisjPB : ordNextBase + jVal * n + off + m ≤ ptBktBase)
    (hDisjBA : ptBktBase + n ≤ bktArrBase)
    (hOrdLtBA : ordBase + jVal * n + off + m ≤ bktArrBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdScatterCoordCode x y (21 * m + 3) ∧
      (∀ reg, reg ∉ ([rtI, rtPt, rtR, rtAddr, rtTmp, rtVal1, rtVal2] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, (a < ordNextBase + jVal * n + off ∨ ordNextBase + jVal * n + off + m ≤ a) ∧
        (a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ (k : ℕ) (hk : k < bkts.length),
        y.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
        y.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
        y.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) ∧
      (∀ (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        NatArrAt y.mem (ordNextBase + jVal * n + bk.off)
          (L.filter fun p ↦ decide (p ∈ bk.idxs))) := by
  classical
  let S : List (Fin rWSPD) := [rtI, rtPt, rtR, rtAddr, rtTmp, rtVal1, rtVal2]
  let subPref : ℕ → WSPDBucket → List ℕ := fun i bk ↦ (L.take i).filter fun p ↦ decide (p ∈ bk.idxs)
  have hSubPrefSucc : ∀ (i : ℕ) (hi : i < m) (bk : WSPDBucket),
      subPref (i + 1) bk =
        if L[i]'(by omega) ∈ bk.idxs then subPref i bk ++ [L[i]'(by omega)] else subPref i bk := by
    intro i hi bk
    dsimp only [subPref]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hm : L[i]'(by omega) ∈ bk.idxs <;> simp [hm]
  have hSubPrefLen : ∀ (i : ℕ) (hi : i ≤ m) (k : ℕ) (hk : k < bkts.length),
      (subPref i (bkts[k]'hk)).length ≤ (bkts[k]'hk).len ∧
      (∀ (hiLt : i < m), L[i]'(by omega) ∈ (bkts[k]'hk).idxs →
        (subPref i (bkts[k]'hk)).length < (bkts[k]'hk).len) := by
    intro i hi k hk
    set bk := bkts[k]'hk
    have hnd : (subPref i bk).Nodup := (hLnd.take : (L.take i).Nodup).filter _
    have hsub : (subPref i bk).toFinset ⊆ bk.idxs := fun p hp ↦ by
      rw [List.mem_toFinset] at hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    have hcard : (subPref i bk).length = (subPref i bk).toFinset.card :=
      (List.toFinset_card_of_nodup hnd).symm
    have hcardBk := (hBktSpec k hk).1
    refine ⟨by rw [hcard, ← hcardBk]; exact Finset.card_le_card hsub, fun hiLt hIn ↦ ?_⟩
    have hnotMem : L[i]'(by omega) ∉ (subPref i bk).toFinset := by
      intro hm
      have htk := (List.mem_filter.mp (List.mem_toFinset.mp hm)).1
      rcases List.getElem_of_mem htk with ⟨t, ht, heq⟩
      rw [List.getElem_take] at heq
      have := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hLnd
        (a₁ := ⟨t, by simp at ht; omega⟩) (a₂ := ⟨i, by omega⟩) heq)
      simp at ht; omega
    have hss : (subPref i bk).toFinset ⊂ bk.idxs :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnotMem (h ▸ hIn)⟩
    rw [hcard, ← hcardBk]; exact Finset.card_lt_card hss
  let x1 := x.set rtI (.inl 0)
  have ex1 : RExecWithin rWSPD (rConstNat rtI 0) x x1 1 := exec_rConstNat rtI 0 x
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, (a < ordNextBase + jVal * n + off ∨ ordNextBase + jVal * n + off + m ≤ a) ∧
      (a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a) → st.mem a = x.mem a) ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      st.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
      st.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
      st.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) ∧
    ∃ (i : ℕ) (hiLe : i ≤ m),
      st.regs rtI = .inl i ∧
      (∀ (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        st.mem (bktArrBase + 4 * k + 3) = .inl (bk.off + (subPref i bk).length) ∧
        NatArrAt st.mem (ordNextBase + jVal * n + bk.off) (subPref i bk))
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rtI with
    | .inl i => m - i
    | _ => 0
  have hQx1 : Q x1 :=
    ⟨fun reg hreg ↦ rdata_set_of_not_mem hreg (by decide),
      fun _ _ ↦ rfl,
      fun k hk ↦ ⟨(hBktsAt k hk).1, (hBktsAt k hk).2.1, (hBktsAt k hk).2.2.1⟩,
      0, Nat.zero_le _, rdata_set_regs_self _ _ _,
      fun k hk ↦ ⟨by simpa [x1, subPref] using (hBktsAt k hk).2.2.2,
        fun _ h ↦ by simp [subPref] at h⟩⟩
  have hνx1 : ν x1 = m := by simp [ν, x1]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtI rtLen) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rtAddr rtRow rtOff)
        (.seq (rNatAdd rtAddr rtAddr rtI)
        (.seq (rNatAdd rtAddr rwOrd rtAddr)
        (.seq (rLoad rtPt rtAddr)
        (.seq (rNatAdd rtAddr rwPtBkt rtPt)
        (.seq (rLoad rtR rtAddr)
        (.seq (rConstNat rtTmp 4)
        (.seq (rNatMul rtVal1 rtR rtTmp)
        (.seq (rNatAdd rtVal1 rwBktArr rtVal1)
        (.seq (rConstNat rtTmp 3)
        (.seq (rNatAdd rtVal1 rtVal1 rtTmp)
        (.seq (rLoad rtVal2 rtVal1)
        (.seq (rNatAdd rtAddr rtRow rtVal2)
        (.seq (rNatAdd rtAddr rwOrdNext rtAddr)
        (.seq (rStore rtAddr rtPt)
        (.seq (rConstNat rtTmp 1)
        (.seq (rNatAdd rtVal2 rtVal2 rtTmp)
        (.seq (rStore rtVal1 rtVal2)
              (rNatAdd rtI rtI rtTmp))))))))))))))))))) st st' 19 ∧ Q st' ∧ ν st' < ν st := by
    intro st hQ hT
    rcases hQ with ⟨hFr, hMemO, h012, i, hiLe, hI, hBktSt⟩
    have hiLt : i < m := (holds_tNatLt hI ((hFr rtLen (by decide)).trans hLen)).mp hT
    set p := L[i]'(by omega)
    obtain ⟨k0, hk0, hpIn0⟩ := (hPart p).mp (List.getElem_mem (by omega))
    set bk0 := bkts[k0]'hk0
    have hSpec0 := hBktSpec k0 hk0
    have hpLt : p < n := (hSpec0.2.2.2 p hpIn0).1
    have hpTag : x.mem (ptBktBase + p) = .inl k0 := (hSpec0.2.2.2 p hpIn0).2
    have hposLt : (subPref i bk0).length < bk0.len := (hSubPrefLen i hiLe k0 hk0).2 hiLt hpIn0
    set pos := bk0.off + (subPref i bk0).length
    have hposIn : off ≤ pos ∧ pos < off + m := by
      dsimp [pos, bk0] at hposLt ⊢; have := hSpec0.2.1; have := hSpec0.2.2.1; omega
    have h4k0 : k0 * 4 = 4 * k0 := Nat.mul_comm _ _
    let a1 := st.set rtAddr (.inl (jVal * n + off))
    let a2 := a1.set rtAddr (.inl (jVal * n + off + i))
    let a3 := a2.set rtAddr (.inl (ordBase + jVal * n + off + i))
    let a4 := a3.set rtPt (.inl p)
    let a5 := a4.set rtAddr (.inl (ptBktBase + p))
    let a6 := a5.set rtR (.inl k0)
    let a7 := a6.set rtTmp (.inl 4)
    let a8 := a7.set rtVal1 (.inl (4 * k0))
    let a9 := a8.set rtVal1 (.inl (bktArrBase + 4 * k0))
    let a10 := a9.set rtTmp (.inl 3)
    let a11 := a10.set rtVal1 (.inl (bktArrBase + 4 * k0 + 3))
    let a12 := a11.set rtVal2 (.inl pos)
    let a13 := a12.set rtAddr (.inl (jVal * n + pos))
    let a14 := a13.set rtAddr (.inl (ordNextBase + jVal * n + pos))
    let a15 := a14.write (ordNextBase + jVal * n + pos) (.inl p)
    let a16 := a15.set rtTmp (.inl 1)
    let a17 := a16.set rtVal2 (.inl (pos + 1))
    let a18 := a17.write (bktArrBase + 4 * k0 + 3) (.inl (pos + 1))
    let a19 := a18.set rtI (.inl (i + 1))
    have e1 : RExecWithin rWSPD (rNatAdd rtAddr rtRow rtOff) st a1 1 :=
      exec_rNatAdd ((hFr rtRow (by decide)).trans hRow) ((hFr rtOff (by decide)).trans hOff)
    have e2 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtI) a1 a2 1 :=
      exec_rNatAdd (rdata_set_regs_self _ _ _)
        (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hI])
    have e3 : RExecWithin rWSPD (rNatAdd rtAddr rwOrd rtAddr) a2 a3 1 := by
      have hro : a2.regs rwOrd = .inl ordBase := by
        dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact (hFr rwOrd (by decide)).trans hOrd
      have heq : ordBase + (jVal * n + off + i) = ordBase + jVal * n + off + i := by omega
      simpa [a3, heq] using
        exec_rNatAdd (d := rtAddr) (x := a2) hro (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin rWSPD (rLoad rtPt rtAddr) a3 a4 1 := by
      have hm : a3.mem (ordBase + jVal * n + off + i) = .inl p := by
        dsimp [a3, a2, a1]
        rw [hMemO _ ⟨by rcases hDisjOrd with h | h <;> omega, Or.inl (by omega)⟩]
        exact hLAt i (by omega)
      simpa [a4, hm] using
        exec_rLoad (d := rtPt) (a := rtAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have e5 : RExecWithin rWSPD (rNatAdd rtAddr rwPtBkt rtPt) a4 a5 1 :=
      exec_rNatAdd
        (by dsimp [a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rwPtBkt (by decide)).trans hPB)
        (rdata_set_regs_self _ _ _)
    have e6 : RExecWithin rWSPD (rLoad rtR rtAddr) a5 a6 1 := by
      have hm : a5.mem (ptBktBase + p) = .inl k0 := by
        dsimp [a5, a4, a3, a2, a1]
        rw [hMemO _ ⟨Or.inr (by omega), Or.inl (by omega)⟩]; exact hpTag
      simpa [a6, hm] using
        exec_rLoad (d := rtR) (a := rtAddr) (x := a5) (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin rWSPD (rConstNat rtTmp 4) a6 a7 1 := exec_rConstNat rtTmp 4 a6
    have e8 : RExecWithin rWSPD (rNatMul rtVal1 rtR rtTmp) a7 a8 1 := by
      have hr : a7.regs rtR = .inl k0 := by
        dsimp [a7]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [a8, h4k0] using exec_rNatMul (d := rtVal1) hr (rdata_set_regs_self _ _ _)
    have e9 : RExecWithin rWSPD (rNatAdd rtVal1 rwBktArr rtVal1) a8 a9 1 :=
      exec_rNatAdd
        (by dsimp [a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rwBktArr (by decide)).trans hBA)
        (rdata_set_regs_self _ _ _)
    have e10 : RExecWithin rWSPD (rConstNat rtTmp 3) a9 a10 1 := exec_rConstNat rtTmp 3 a9
    have e11 : RExecWithin rWSPD (rNatAdd rtVal1 rtVal1 rtTmp) a10 a11 1 :=
      exec_rNatAdd (by dsimp [a10]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
        (rdata_set_regs_self _ _ _)
    have e12 : RExecWithin rWSPD (rLoad rtVal2 rtVal1) a11 a12 1 := by
      have hm : a11.mem (bktArrBase + 4 * k0 + 3) = .inl pos := (hBktSt k0 hk0).1
      simpa [a12, hm] using
        exec_rLoad (d := rtVal2) (a := rtVal1) (x := a11) (rdata_set_regs_self _ _ _)
    have e13 : RExecWithin rWSPD (rNatAdd rtAddr rtRow rtVal2) a12 a13 1 :=
      exec_rNatAdd
        (by dsimp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rtRow (by decide)).trans hRow)
        (rdata_set_regs_self _ _ _)
    have e14 : RExecWithin rWSPD (rNatAdd rtAddr rwOrdNext rtAddr) a13 a14 1 := by
      have hron : a13.regs rwOrdNext = .inl ordNextBase := by
        dsimp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact (hFr rwOrdNext (by decide)).trans hOrdNext
      have heq : ordNextBase + (jVal * n + pos) = ordNextBase + jVal * n + pos := by omega
      simpa [a14, heq] using
        exec_rNatAdd (d := rtAddr) (x := a13) hron (rdata_set_regs_self _ _ _)
    have e15 : RExecWithin rWSPD (rStore rtAddr rtPt) a14 a15 1 := by
      have hp : a14.regs rtPt = .inl p := by
        dsimp [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      simpa [a15, hp] using
        exec_rStore (a := rtAddr) (s := rtPt) (x := a14) (rdata_set_regs_self _ _ _)
    have e16 : RExecWithin rWSPD (rConstNat rtTmp 1) a15 a16 1 := exec_rConstNat rtTmp 1 a15
    have e17 : RExecWithin rWSPD (rNatAdd rtVal2 rtVal2 rtTmp) a16 a17 1 :=
      exec_rNatAdd
        (by dsimp [a16, a15, a14, a13]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _)
        (rdata_set_regs_self _ _ _)
    have e18 : RExecWithin rWSPD (rStore rtVal1 rtVal2) a17 a18 1 := by
      have hv1 : a17.regs rtVal1 = .inl (bktArrBase + 4 * k0 + 3) := by
        dsimp [a17, a16, a15, a14, a13, a12]
        repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
        exact rdata_set_regs_self _ _ _
      have hv2 : a17.regs rtVal2 = .inl (pos + 1) := rdata_set_regs_self _ _ _
      simpa [a18, hv2] using exec_rStore (a := rtVal1) (s := rtVal2) (x := a17) hv1
    have e19 : RExecWithin rWSPD (rNatAdd rtI rtI rtTmp) a18 a19 1 :=
      exec_rNatAdd
        (by dsimp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hI)
        (by dsimp [a18, a17]; rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
    have ha19MemOther : ∀ a, a ≠ ordNextBase + jVal * n + pos → a ≠ bktArrBase + 4 * k0 + 3 →
        a19.mem a = st.mem a := fun a hne1 hne2 ↦ by
      dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat (first
        | rw [rdata_set_mem]
        | rw [rdata_write_mem_of_ne _ hne2]
        | rw [rdata_write_mem_of_ne _ hne1])
    have ha19MemOrd : a19.mem (ordNextBase + jVal * n + pos) = .inl p := by
      have hne : ordNextBase + jVal * n + pos ≠ bktArrBase + 4 * k0 + 3 := by omega
      dsimp [a19, a18, a17, a16, a15]
      rw [rdata_write_mem_of_ne _ hne, rdata_set_mem, rdata_set_mem, rdata_write_mem_self]
    have ha19MemCur : a19.mem (bktArrBase + 4 * k0 + 3) = .inl (pos + 1) := by
      dsimp [a19, a18]; exact rdata_write_mem_self _ _ _
    have hStep1 : RExecWithin rWSPD _ a10 a19 9 :=
      (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq e19)))))))).mono
        (by omega)
    have hStepAll : RExecWithin rWSPD _ st a19 19 :=
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq (e10.seq hStep1)))))))))).mono (by omega)
    refine ⟨a19, hStepAll,
      ⟨fun reg hreg ↦ by
          dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2,
            a1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hFr reg hreg,
        fun a ⟨ha1, ha2⟩ ↦ (ha19MemOther a (by omega) (by omega)).trans (hMemO a ⟨ha1, ha2⟩),
        fun k hk ↦ ⟨(ha19MemOther _ (by omega) (by omega)).trans (h012 k hk).1,
          (ha19MemOther _ (by omega) (by omega)).trans (h012 k hk).2.1,
          (ha19MemOther _ (by omega) (by omega)).trans (h012 k hk).2.2⟩,
        i + 1, hiLt, rdata_set_regs_self _ _ _, fun k hk ↦ ?_⟩,
      by simp only [ν, hI, a19, rdata_set_regs_self]; omega⟩
    dsimp only [bk0] at *
    rw [hSubPrefSucc i hiLt (bkts[k]'hk)]
    by_cases hkeq : k = k0
    · subst hkeq
      have hIn' : L[i]'(by omega) ∈ (bkts[k]'hk).idxs := hpIn0
      simp only [hIn', ↓reduceIte, List.length_append, List.length_singleton]
      refine ⟨by simpa [pos, bk0, Nat.add_assoc] using ha19MemCur, fun t ht ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · rw [List.getElem_append_left hlt]
        have hne1 : ordNextBase + jVal * n + (bkts[k]'hk).off + t ≠
            ordNextBase + jVal * n + pos := by
          dsimp [pos, bk0]; omega
        have hne2 : ordNextBase + jVal * n + (bkts[k]'hk).off + t ≠ bktArrBase + 4 * k + 3 := by
          have := hSpec0.2.2.1; omega
        exact (ha19MemOther _ hne1 hne2).trans ((hBktSt k hk).2 t hlt)
      · rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        simpa [pos, bk0, Nat.add_assoc] using ha19MemOrd
    · have hpNotK : L[i]'(by omega) ∉ (bkts[k]'hk).idxs := fun hm ↦
        Finset.disjoint_left.mp (hBktDisj k k0 hk hk0 hkeq).1 hm hpIn0
      simp only [hpNotK, ↓reduceIte]
      have hOffDisj := (hBktDisj k k0 hk hk0 hkeq).2
      have hSpecK := hBktSpec k hk
      refine ⟨(ha19MemOther _ (by omega) (by omega)).trans (hBktSt k hk).1, fun t ht ↦ ?_⟩
      have hLenK := (hSubPrefLen i hiLe k hk).1
      have hne1 : ordNextBase + jVal * n + (bkts[k]'hk).off + t ≠
          ordNextBase + jVal * n + pos := by
        dsimp [pos, bk0]; rcases hOffDisj with h1 | h2 <;> omega
      have hne2 : ordNextBase + jVal * n + (bkts[k]'hk).off + t ≠ bktArrBase + 4 * k0 + 3 := by
        have := hSpecK.2.2.1; omega
      exact (ha19MemOther _ hne1 hne2).trans ((hBktSt k hk).2 t ht)
  obtain ⟨y, eLoop, ⟨hFrY, hMemY, h012Y, iEnd, _, hIY, hBktY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx1
  have hiEq : iEnd = m := by
    have : ¬ iEnd < m := fun h ↦
      hExit ((holds_tNatLt hIY ((hFrY rtLen (by decide)).trans hLen)).mpr h)
    omega
  subst iEnd
  have hTakeAll : L.take m = L := List.take_of_length_le (by omega)
  refine ⟨y, (ex1.seq eLoop).mono (by rw [hνx1]; omega), hFrY, hMemY, h012Y, fun k hk ↦ ?_⟩
  simpa [subPref, hTakeAll] using (hBktY k hk).2

/-- Correctness and `O(d * m)` step bound for `wspdDistributeBucketsCode`. -/
theorem exec_wspdDistributeBucketsCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {n ordBase ordNextBase ptBktBase bktArrBase off m : ℕ}
    {lists0 : Fin d → List ℕ} {bkts : List WSPDBucket}
    (hN : x.regs rwN = .inl n) (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase) (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hPB : x.regs rwPtBkt = .inl ptBktBase) (hBA : x.regs rwBktArr = .inl bktArrBase)
    (hOff : x.regs rtOff = .inl off) (hLen : x.regs rtLen = .inl m)
    (hBC : x.regs rtBktCnt = .inl bkts.length)
    (hBktLeM : bkts.length ≤ m) (hOffLe : off + m ≤ n)
    (hSlice : ∀ j : Fin d, NatArrAt x.mem (ordBase + j.val * n + off) (lists0 j))
    (hLens : ∀ j : Fin d, (lists0 j).length = m)
    (hNds : ∀ j : Fin d, (lists0 j).Nodup)
    (hSame : ∀ j : Fin d, (lists0 j).toFinset = (lists0 ⟨0, hd⟩).toFinset)
    (hBktsAt : BucketsAt x.mem bktArrBase bkts)
    (hBktSpec : ∀ (k : ℕ) (hk : k < bkts.length),
      let bk := bkts[k]'hk
      bk.idxs.card = bk.len ∧
      off ≤ bk.off ∧ bk.off + bk.len ≤ off + m ∧
      (∀ p ∈ bk.idxs, p < n ∧ x.mem (ptBktBase + p) = .inl k))
    (hBktDisj : ∀ (k₁ k₂ : ℕ) (h1 : k₁ < bkts.length) (h2 : k₂ < bkts.length), k₁ ≠ k₂ →
      Disjoint (bkts[k₁]'h1).idxs (bkts[k₂]'h2).idxs ∧
      ((bkts[k₁]'h1).off + (bkts[k₁]'h1).len ≤ (bkts[k₂]'h2).off ∨
        (bkts[k₂]'h2).off + (bkts[k₂]'h2).len ≤ (bkts[k₁]'h1).off))
    (hPart : ∀ p, p ∈ lists0 ⟨0, hd⟩ ↔ ∃ (k : ℕ) (hk : k < bkts.length), p ∈ (bkts[k]'hk).idxs)
    (hDisj : (ordBase + d * n ≤ ordNextBase ∨ ordNextBase + d * n ≤ ordBase) ∧
      ordBase + d * n ≤ ptBktBase ∧ ordNextBase + d * n ≤ ptBktBase ∧
      ptBktBase + n ≤ bktArrBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdDistributeBucketsCode x y ((35 * m + 15) * d + 5) ∧
      (∀ reg, reg ∉ distScratchRegs → y.regs reg = x.regs reg) ∧
      (∀ a, (∀ j : Fin d, a < ordNextBase + j.val * n + off ∨
          ordNextBase + j.val * n + off + m ≤ a) →
        (a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ (k : ℕ) (hk : k < bkts.length),
        y.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
        y.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
        y.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) ∧
      (∀ (j : Fin d) (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        NatArrAt y.mem (ordNextBase + j.val * n + bk.off)
          ((lists0 j).filter fun p ↦ decide (p ∈ bk.idxs))) := by
  have hDisj0 := hDisj.1
  have hDisj1 := hDisj.2.1
  have hDisj2 := hDisj.2.2.1
  have hDisj3 := hDisj.2.2.2
  let x1 := x.set rtJ (.inl 0)
  have ex1 : RExecWithin rWSPD (rConstNat rtJ 0) x x1 1 := exec_rConstNat rtJ 0 x
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ distScratchRegs → st.regs reg = x.regs reg) ∧
    (∀ a, (∀ j : Fin d, a < ordNextBase + j.val * n + off ∨
        ordNextBase + j.val * n + off + m ≤ a) →
      (a < bktArrBase ∨ bktArrBase + 4 * bkts.length ≤ a) → st.mem a = x.mem a) ∧
    (∀ (k : ℕ) (hk : k < bkts.length),
      st.mem (bktArrBase + 4 * k) = .inl (bkts[k]'hk).node ∧
      st.mem (bktArrBase + 4 * k + 1) = .inl (bkts[k]'hk).off ∧
      st.mem (bktArrBase + 4 * k + 2) = .inl (bkts[k]'hk).len) ∧
    ∃ (c : ℕ) (hcLe : c ≤ d),
      st.regs rtJ = .inl c ∧
      (∀ (j : Fin d), j.val < c → ∀ (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        NatArrAt st.mem (ordNextBase + j.val * n + bk.off)
          ((lists0 j).filter fun p ↦ decide (p ∈ bk.idxs)))
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rtJ with
    | .inl c => d - c
    | _ => 0
  have hQx1 : Q x1 :=
    ⟨fun reg hreg ↦ rdata_set_of_not_mem hreg (by decide),
      fun _ _ _ ↦ rfl,
      fun k hk ↦ ⟨(hBktsAt k hk).1, (hBktsAt k hk).2.1, (hBktsAt k hk).2.2.1⟩,
      0, Nat.zero_le _, rdata_set_regs_self _ _ _, fun _ h ↦ by omega⟩
  have hνx1 : ν x1 = d := by simp [ν, x1]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rtJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq wspdResetCursorsCode
        (.seq (rNatMul rtRow rtJ rwN)
        (.seq wspdScatterCoordCode
        (.seq (rConstNat rtTmp 1)
              (rNatAdd rtJ rtJ rtTmp))))) st st' (34 * m + 10) ∧ Q st' ∧ ν st' < ν st := by
    intro st hQ hT
    rcases hQ with ⟨hFr, hMemO, h012, c, hcLe, hJ, hDone⟩
    have hcLt : c < d := (holds_tNatLt hJ ((hFr rwD (by decide)).trans hD)).mp hT
    let jc : Fin d := ⟨c, hcLt⟩
    have hMulBound : (c + 1) * n ≤ d * n := Nat.mul_le_mul_right n hcLt
    rw [Nat.add_mul, Nat.one_mul] at hMulBound
    obtain ⟨u1, eu1, hu1Fr, hu1Mem, hu1Bkts⟩ :=
      exec_wspdResetCursorsCode ((hFr rwBktArr (by decide)).trans hBA)
        ((hFr rtBktCnt (by decide)).trans hBC) h012
    let u2 := u1.set rtRow (.inl (c * n))
    have eu2 : RExecWithin rWSPD (rNatMul rtRow rtJ rwN) u1 u2 1 :=
      exec_rNatMul ((hu1Fr rtJ (by decide)).trans hJ)
        ((hu1Fr rwN (by decide)).trans ((hFr rwN (by decide)).trans hN))
    have hu2Fr : ∀ reg, reg ∉ distScratchRegs → u2.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [u2]
      rw [rdata_set_of_not_mem hreg (by decide),
        hu1Fr reg (fun hm ↦ hreg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;> decide))]
      exact hFr reg hreg
    have hu2Ord : NatArrAt u2.mem (ordBase + c * n + off) (lists0 jc) :=
      (hSlice jc).agree fun a ha1 ha2 ↦ by
        have hLenJc := hLens jc
        have hJcMul : jc.val * n = c * n := rfl
        dsimp [u2]
        rw [hu1Mem a (Or.inl (by omega))]
        refine hMemO a (fun j ↦ ?_) (Or.inl (by omega))
        have hj1 : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hj1
        rcases hDisj0 with h | h
        · left; omega
        · right; omega
    have hu2BktSpec : ∀ (k : ℕ) (hk : k < bkts.length),
        let bk := bkts[k]'hk
        bk.idxs.card = bk.len ∧ off ≤ bk.off ∧ bk.off + bk.len ≤ off + m ∧
        (∀ p ∈ bk.idxs, p < n ∧ u2.mem (ptBktBase + p) = .inl k) := fun k hk ↦ by
      have hs := hBktSpec k hk
      refine ⟨hs.1, hs.2.1, hs.2.2.1, fun p hp ↦ ⟨(hs.2.2.2 p hp).1, ?_⟩⟩
      have hpLt : p < n := (hs.2.2.2 p hp).1
      dsimp [u2]
      rw [hu1Mem _ (Or.inl (by omega))]
      have hpe := hMemO (ptBktBase + p) (fun j ↦ by
        have hj1 : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n j.isLt
        rw [Nat.add_mul, Nat.one_mul] at hj1
        exact Or.inr (by omega)) (Or.inl (by omega))
      exact hpe.trans (hs.2.2.2 p hp).2
    have hPartJc : ∀ p, p ∈ lists0 jc ↔
        ∃ (k : ℕ) (hk : k < bkts.length), p ∈ (bkts[k]'hk).idxs := fun p ↦ by
      rw [← List.mem_toFinset, hSame jc, List.mem_toFinset]; exact hPart p
    obtain ⟨u3, eu3, hu3Fr, hu3Mem, hu3B012, hu3Arr⟩ :=
      exec_wspdScatterCoordCode
        ((hu2Fr rwOrd (by decide)).trans hOrd) ((hu2Fr rwOrdNext (by decide)).trans hOrdNext)
        ((hu2Fr rwPtBkt (by decide)).trans hPB) ((hu2Fr rwBktArr (by decide)).trans hBA)
        (rdata_set_regs_self _ _ _)
        ((hu2Fr rtOff (by decide)).trans hOff) ((hu2Fr rtLen (by decide)).trans hLen)
        (hLens jc) (hNds jc) hu2Ord hu1Bkts hu2BktSpec hBktDisj hPartJc
        (by rcases hDisj0 with h | h <;> [left; right] <;> omega)
        (by omega) hDisj3 (by omega)
    let u4 := u3.set rtTmp (.inl 1)
    let u5 := u4.set rtJ (.inl (c + 1))
    have eu4 : RExecWithin rWSPD (rConstNat rtTmp 1) u3 u4 1 := exec_rConstNat rtTmp 1 u3
    have eu5 : RExecWithin rWSPD (rNatAdd rtJ rtJ rtTmp) u4 u5 1 :=
      exec_rNatAdd
        (by dsimp [u4]; rw [rdata_set_regs_of_ne _ (by decide), hu3Fr rtJ (by decide)]
            dsimp [u2]; rw [rdata_set_regs_of_ne _ (by decide), hu1Fr rtJ (by decide), hJ])
        (rdata_set_regs_self _ _ _)
    refine ⟨u5, (eu1.seq (eu2.seq (eu3.seq (eu4.seq eu5)))).mono (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [u5, u4]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          rw [hu3Fr reg (fun hm ↦ hreg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))]
          exact hu2Fr reg hreg,
        fun a ha1 ha2 ↦ by
          dsimp [u5, u4]
          rw [hu3Mem a ⟨ha1 jc, ha2⟩]; dsimp [u2]
          rw [hu1Mem a ha2]; exact hMemO a ha1 ha2,
        hu3B012, c + 1, hcLt, rdata_set_regs_self _ _ _, fun j hj k hk ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
      · refine (hDone j hlt k hk).agree fun a ha1 ha2 ↦ ?_
        have hlenF : ((lists0 j).filter fun p ↦ decide (p ∈ (bkts[k]'hk).idxs)).length ≤
            (bkts[k]'hk).len := by
          have hnd : ((lists0 j).filter fun p ↦ decide (p ∈ (bkts[k]'hk).idxs)).Nodup :=
            (hNds j).filter _
          have hsub : ((lists0 j).filter fun p ↦ decide (p ∈ (bkts[k]'hk).idxs)).toFinset ⊆
              (bkts[k]'hk).idxs := fun p hp ↦
            of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
          rw [← List.toFinset_card_of_nodup hnd, ← (hBktSpec k hk).1]
          exact Finset.card_le_card hsub
        have hSp := hBktSpec k hk
        have hMulJ : (j.val + 1) * n ≤ c * n := Nat.mul_le_mul_right n hlt
        rw [Nat.add_mul, Nat.one_mul] at hMulJ
        dsimp [u5, u4]
        rw [hu3Mem a ⟨Or.inl (by omega), Or.inl (by omega)⟩]; dsimp [u2]
        exact hu1Mem a (Or.inl (by omega))
      · have hjEq : j = jc := Fin.ext heq; subst hjEq
        exact hu3Arr k hk
    · simp only [ν, hJ, u5, rdata_set_regs_self]; omega
  obtain ⟨y, eLoop, ⟨hFrY, hMemY, h012Y, cEnd, _, hJY, hDoneY⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx1
  have hcEq : cEnd = d := by
    have : ¬ cEnd < d := fun h ↦
      hExit ((holds_tNatLt hJY ((hFrY rwD (by decide)).trans hD)).mpr h)
    omega
  subst hcEq
  refine ⟨y, (ex1.seq eLoop).mono (by rw [hνx1]; nlinarith), hFrY, hMemY, h012Y,
    fun j k hk ↦ hDoneY j j.isLt k hk⟩

end Papers.arxiv_2502_17600
