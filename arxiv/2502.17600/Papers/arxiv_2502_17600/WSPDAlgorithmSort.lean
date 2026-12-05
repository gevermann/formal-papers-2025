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

public import Papers.arxiv_2502_17600.WSPDAlgorithmMerge

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coordinate Merge Sort on the Real RAM for WSPD Construction (`arXiv:2502.17600`)

This module implements Stage 1 of the Callahan–Kosaraju `O_d(n log n + s^d n)` WSPD algorithm
(Lemma `callahan`, `main.tex:440-442`): bottom-up iterative merge sort along all `d` coordinates in
`O_d(n log(n + 2))` Real-RAM steps, building on `wspdMergeSliceCode`.

## Main definitions

- `wspdCopyArrCode`, `wspdMergePassCode`, `wspdSortCoordCode`, `wspdSortAllCoordsCode`.

## Main results

- `exec_wspdSortAllCoordsCode`: sorts point indices `0 .. n - 1` along every coordinate `j ∈ Fin d`
  into `ord0[j * n .. (j + 1) * n)` in `O_d(n * (Nat.log 2 (n + 2) + 1))` steps.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Stage 1b: Copy `n` words from `bBase` to `aBase` and one merge-sort pass -/

/-- Copy `n` words from `mem[rwOrdNext .. rwOrdNext + n)` into `mem[rmABase .. rmABase + n)`. -/
def wspdCopyArrCode : RCode rWSPD :=
  .seq (rConstNat rmI 0)
  (.seq (rConstNat rmOne 1)
  (.loop (tNatLt rmI rwN)
    (.seq (rNatAdd rmTmp rwOrdNext rmI)
    (.seq (rLoad rmP1 rmTmp)
    (.seq (rNatAdd rmTmp rmABase rmI)
    (.seq (rStore rmTmp rmP1)
          (rNatAdd rmI rmI rmOne)))))))

private theorem exec_wspdCopyArrCode {x : RData rWSPD} {aBase bBase : ℕ} {L : List ℕ}
    (hN : x.regs rwN = .inl L.length)
    (hA : x.regs rmABase = .inl aBase)
    (hB : x.regs rwOrdNext = .inl bBase)
    (hSrc : NatArrAt x.mem bBase L)
    (hDisj : aBase + L.length ≤ bBase ∨ bBase + L.length ≤ aBase) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdCopyArrCode x y (7 * L.length + 4) ∧
      (∀ reg, reg ∉ ([rmI, rmP1, rmTmp, rmOne] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < aBase ∨ aBase + L.length ≤ a → y.mem a = x.mem a) ∧
      NatArrAt y.mem aBase L := by
  let S : List (Fin rWSPD) := [rmI, rmP1, rmTmp, rmOne]
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rmOne = .inl 1 ∧
    ∃ (i : ℕ) (hi : i ≤ L.length),
      st.regs rmI = .inl i ∧
      (∀ a, a < aBase ∨ aBase + i ≤ a → st.mem a = x.mem a) ∧
      (∀ t (ht : t < i), st.mem (aBase + t) = .inl (L[t]'(by omega)))
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rmI with
    | .inl i => L.length - i
    | _ => 0
  let x1 := x.set rmI (.inl 0)
  let x2 := x1.set rmOne (.inl 1)
  have e1 := exec_rConstNat rmI 0 x
  have e2 := exec_rConstNat rmOne 1 x1
  have hPx2 : P x2 :=
    ⟨fun reg hreg ↦ by
        dsimp [x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rdata_set_regs_self _ _ _, 0, Nat.zero_le _,
      by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
  have hμx2 : μ x2 = L.length := by
    have hi : x2.regs rmI = .inl 0 := by
      dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    simp [μ, hi]
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rmI rwN) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rmTmp rwOrdNext rmI)
        (.seq (rLoad rmP1 rmTmp)
        (.seq (rNatAdd rmTmp rmABase rmI)
        (.seq (rStore rmTmp rmP1)
              (rNatAdd rmI rmI rmOne))))) st st' 5 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hOne, i, hiLe, hI, hMemOut, hCopied⟩ hTest
    have hN_st : st.regs rwN = .inl L.length := (hFr rwN (by decide)).trans hN
    have hA_st : st.regs rmABase = .inl aBase := (hFr rmABase (by decide)).trans hA
    have hB_st : st.regs rwOrdNext = .inl bBase := (hFr rwOrdNext (by decide)).trans hB
    have hiLt : i < L.length := (holds_tNatLt hI hN_st).mp hTest
    let t1 := st.set rmTmp (.inl (bBase + i))
    let t2 := t1.set rmP1 (.inl (L[i]'hiLt))
    let t3 := t2.set rmTmp (.inl (aBase + i))
    let t4 := t3.write (aBase + i) (.inl (L[i]'hiLt))
    let t5 := t4.set rmI (.inl (i + 1))
    have et1 : RExecWithin rWSPD (rNatAdd rmTmp rwOrdNext rmI) st t1 1 := exec_rNatAdd hB_st hI
    have et2 : RExecWithin rWSPD (rLoad rmP1 rmTmp) t1 t2 1 := by
      have hm : t1.mem (bBase + i) = .inl (L[i]'hiLt) := by
        rw [show t1.mem = st.mem from rfl,
          hMemOut (bBase + i) (by rcases hDisj with h1 | h2 <;> omega)]
        exact hSrc i hiLt
      simpa [t2, hm] using exec_rLoad (d := rmP1) (a := rmTmp) (x := t1) (rdata_set_regs_self _ _ _)
    have ht2A : t2.regs rmABase = .inl aBase := by
      dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
        hA_st]
    have ht2I : t2.regs rmI = .inl i := by
      dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
        hI]
    have et3 : RExecWithin rWSPD (rNatAdd rmTmp rmABase rmI) t2 t3 1 := exec_rNatAdd ht2A ht2I
    have et4 : RExecWithin rWSPD (rStore rmTmp rmP1) t3 t4 1 := by
      have hp : t3.regs rmP1 = .inl (L[i]'hiLt) := by
        dsimp [t3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      simpa [t4, hp] using exec_rStore (a := rmTmp) (s := rmP1) (x :=
        t3) (rdata_set_regs_self _ _ _)
    have ht4I : t4.regs rmI = .inl i := by
      dsimp [t4, t3]; rw [rdata_set_regs_of_ne _ (by decide), ht2I]
    have ht4One : t4.regs rmOne = .inl 1 := by
      dsimp [t4, t3, t2, t1]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
        rdata_set_regs_of_ne _ (by decide), hOne]
    have et5 : RExecWithin rWSPD (rNatAdd rmI rmI rmOne) t4 t5 1 := exec_rNatAdd ht4I ht4One
    refine ⟨t5, (et1.seq (et2.seq (et3.seq (et4.seq et5)))).mono (by linarith), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [t5, t4, t3, t2, t1]
          repeat (first
            | rw [rdata_write_regs]
            | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hFr reg hreg,
        by dsimp [t5]; rw [rdata_set_regs_of_ne _ (by decide), ht4One],
        i + 1, hiLt, rdata_set_regs_self _ _ _,
        fun a ha ↦ by
          dsimp [t5, t4, t3, t2, t1]
          rw [rdata_write_mem_of_ne _ (by omega)]
          exact hMemOut a (by omega),
        fun t ht ↦ by
          dsimp [t5, t4, t3, t2, t1]
          by_cases hlt : t < i
          · rw [rdata_write_mem_of_ne _ (by omega)]
            exact hCopied t hlt
          · have heq : t = i := by omega
            subst heq; rw [rdata_write_mem_self]⟩
    · simp only [μ, hI, t5, rdata_set_regs_self]; omega
  obtain ⟨y, hloop, hPy, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx2
  rcases hPy with ⟨hFrY, _, i, hiLe, hIY, hMemY, hCopY⟩
  have hNY : y.regs rwN = .inl L.length := (hFrY rwN (by decide)).trans hN
  have hnotLt : ¬ i < L.length := fun h ↦ hExit ((holds_tNatLt hIY hNY).mpr h)
  have hiEq : i = L.length := by omega
  subst hiEq
  refine ⟨y, ?_, hFrY, hMemY, hCopY⟩
  have eAll : RExecWithin rWSPD wspdCopyArrCode x y (2 + (μ x2 * (5 + 2) + 2)) :=
    (e1.seq (e2.seq hloop)).mono (by omega)
  rw [hμx2] at eAll
  exact eAll.mono (by omega)

/-- One bottom-up merge-sort pass with run size `rmWidth`, doubling sorted runs from `rmWidth`
to `2 * rmWidth`. -/
def wspdMergePassCode : RCode rWSPD :=
  .seq (rConstNat rmLo 0)
  (.seq (.loop (tNatLt rmLo rwN)
    (.seq (rNatAdd rmMid rmLo rmWidth)
    (.seq (.branch (tNatLt rwN rmMid) (rCopy rmMid rwN) .skip)
    (.seq (rNatAdd rmHi rmMid rmWidth)
    (.seq (.branch (tNatLt rwN rmHi) (rCopy rmHi rwN) .skip)
    (.seq wspdMergeSliceCode
          (rCopy rmLo rmHi)))))))
    wspdCopyArrCode)

/-- One iteration of the chunk-merging loop in `wspdMergePassCode`. -/
private theorem exec_wspdMergeChunkStep {d : ℕ} {x st : RData rWSPD} {pts : List (Point d)}
    {L acc : List ℕ} {aBase bBase width lo : ℕ} {j : Fin d}
    (hN : x.regs rwN = .inl pts.length)
    (hD : x.regs rwD = .inl d)
    (hB : x.regs rwOrdNext = .inl bBase)
    (hJ : x.regs rmJ = .inl j.val)
    (hA : x.regs rmABase = .inl aBase)
    (hW : x.regs rmWidth = .inl width)
    (hWpos : 1 ≤ width)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hArr : NatArrAt x.mem aBase L)
    (hLen : L.length = pts.length)
    (hBound : ∀ p ∈ L, p < pts.length)
    (hDisjPtsB : pts.length * d ≤ bBase)
    (hDisjAB : aBase + pts.length ≤ bBase ∨ bBase + pts.length ≤ aBase)
    (hBlocks : BlocksSorted L (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0) width)
    (hFr : ∀ reg, reg ∉ ([rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2,
      rmTmp, rmOne] : List (Fin rWSPD)) → st.regs reg = x.regs reg)
    (hLoSt : st.regs rmLo = .inl lo)
    (hlt : lo < pts.length)
    (hloDiv : lo = pts.length ∨ (2 * width) ∣ lo)
    (hAccLen : acc.length = lo)
    (hMemOut : ∀ a, a < bBase ∨ bBase + lo ≤ a → st.mem a = x.mem a)
    (hAccAt : NatArrAt st.mem bBase acc)
    (hPerm : acc.Perm (L.extract 0 lo))
    (hBlk : ∀ t, (t + 1) * (2 * width) ≤ lo ∨ lo = pts.length →
      SliceSorted acc (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0)
        (t * (2 * width)) ((t + 1) * (2 * width))) :
    let hi := min (min (lo + width) pts.length + width) pts.length
    ∃ (s6 : RData rWSPD) (M : List ℕ),
      RExecWithin rWSPD
        (.seq (rNatAdd rmMid rmLo rmWidth)
        (.seq (.branch (tNatLt rwN rmMid) (rCopy rmMid rwN) .skip)
        (.seq (rNatAdd rmHi rmMid rmWidth)
        (.seq (.branch (tNatLt rwN rmHi) (rCopy rmHi rwN) .skip)
        (.seq wspdMergeSliceCode (rCopy rmLo rmHi)))))) st s6 (24 * (hi - lo) + 15) ∧
      (∀ reg, reg ∉ ([rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2,
        rmTmp, rmOne] : List (Fin rWSPD)) → s6.regs reg = x.regs reg) ∧
      s6.regs rmLo = .inl hi ∧
      (hi = pts.length ∨ (2 * width) ∣ hi) ∧
      (acc ++ M).length = hi ∧
      (∀ a, a < bBase ∨ bBase + hi ≤ a → s6.mem a = x.mem a) ∧
      NatArrAt s6.mem bBase (acc ++ M) ∧
      (acc ++ M).Perm (L.extract 0 hi) ∧
      (∀ t, (t + 1) * (2 * width) ≤ hi ∨ hi = pts.length →
        SliceSorted (acc ++ M) (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0)
          (t * (2 * width)) ((t + 1) * (2 * width))) := by
  let key : ℕ → ℝ := fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0
  let S : List (Fin rWSPD) :=
    [rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  let SSlice : List (Fin rWSPD) := [rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  have hSubSlice : ∀ {reg : Fin rWSPD}, reg ∉ S → reg ∉ SSlice := fun h hm ↦ h (by
    simp only [S, SSlice, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [true_or, or_true])
  have hN_st : st.regs rwN = .inl pts.length := (hFr rwN (by decide)).trans hN
  have hW_st : st.regs rmWidth = .inl width := (hFr rmWidth (by decide)).trans hW
  have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
  have hB_st : st.regs rwOrdNext = .inl bBase := (hFr rwOrdNext (by decide)).trans hB
  have hJ_st : st.regs rmJ = .inl j.val := (hFr rmJ (by decide)).trans hJ
  have hA_st : st.regs rmABase = .inl aBase := (hFr rmABase (by decide)).trans hA
  obtain ⟨q, hq⟩ : ∃ q, lo = q * (2 * width) := by
    rcases hloDiv with hEq | ⟨q, hq⟩
    · omega
    · exact ⟨q, by rw [hq, Nat.mul_comm]⟩
  have hlo2q : lo = (2 * q) * width := by rw [hq]; ring
  have hq1 : (2 * q + 1) * width = lo + width := by rw [hlo2q]; ring
  have hq2 : (2 * q + 1 + 1) * width = lo + 2 * width := by rw [hlo2q]; ring
  have hqp1 : (q + 1) * (2 * width) = lo + 2 * width := by rw [hq]; ring
  set mid : ℕ := min (lo + width) pts.length
  set hi : ℕ := min (mid + width) pts.length
  have hloMid : lo ≤ mid := by omega
  have hmidHi : mid ≤ hi := by omega
  have hhiLe : hi ≤ pts.length := Nat.min_le_right _ _
  let s1 := st.set rmMid (.inl (lo + width))
  have es1 : RExecWithin rWSPD (rNatAdd rmMid rmLo rmWidth) st s1 1 := exec_rNatAdd hLoSt hW_st
  have hs1N : s1.regs rwN = .inl pts.length := by
    dsimp [s1]; rw [rdata_set_regs_of_ne _ (by decide), hN_st]
  let s2 := s1.set rmMid (.inl mid)
  have es2 : RExecWithin rWSPD (.branch (tNatLt rwN rmMid) (rCopy rmMid rwN) .skip) s1 s2 3 := by
    by_cases hc : pts.length < lo + width
    · have hH := (holds_tNatLt hs1N (rdata_set_regs_self _ _ _)).mpr hc
      have ecp : RExecWithin rWSPD (rCopy rmMid rwN) s1 s2 1 := by
        simpa [s2, mid, Nat.min_eq_right (Nat.le_of_lt hc), hs1N] using exec_rCopy rmMid rwN s1
      exact (Cslib.Program.ExecWithin.branch_pos hH ecp).mono (by omega)
    · have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rwN rmMid) s1 := by
        rw [holds_tNatLt hs1N (rdata_set_regs_self _ _ _)]; exact hc
      have heq : s1 = s2 := by
        ext r'
        · by_cases hr : r' = rmMid
          · subst hr; dsimp [s2, s1, mid]
            rw [rdata_set_regs_self, rdata_set_regs_self, Nat.min_eq_left (by omega)]
          · simp [s2, hr]
        · rfl
      rw [← heq]
      exact (Cslib.Program.ExecWithin.branch_neg hNH
        (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega)
  have hs2W : s2.regs rmWidth = .inl width := by
    dsimp [s2, s1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
      hW_st]
  let s3 := s2.set rmHi (.inl (mid + width))
  have es3 : RExecWithin rWSPD (rNatAdd rmHi rmMid rmWidth) s2 s3 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _) hs2W
  have hs3N : s3.regs rwN = .inl pts.length := by
    dsimp [s3, s2, s1]
    rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
      rdata_set_regs_of_ne _ (by decide), hN_st]
  let s4 := s3.set rmHi (.inl hi)
  have es4 : RExecWithin rWSPD (.branch (tNatLt rwN rmHi) (rCopy rmHi rwN) .skip) s3 s4 3 := by
    by_cases hc : pts.length < mid + width
    · have hH := (holds_tNatLt hs3N (rdata_set_regs_self _ _ _)).mpr hc
      have ecp : RExecWithin rWSPD (rCopy rmHi rwN) s3 s4 1 := by
        simpa [s4, hi, Nat.min_eq_right (Nat.le_of_lt hc), hs3N] using exec_rCopy rmHi rwN s3
      exact (Cslib.Program.ExecWithin.branch_pos hH ecp).mono (by omega)
    · have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rwN rmHi) s3 := by
        rw [holds_tNatLt hs3N (rdata_set_regs_self _ _ _)]; exact hc
      have heq : s3 = s4 := by
        ext r'
        · by_cases hr : r' = rmHi
          · subst hr; dsimp [s4, s3, hi]
            rw [rdata_set_regs_self, rdata_set_regs_self, Nat.min_eq_left (by omega)]
          · simp [s4, hr]
        · rfl
      rw [← heq]
      exact (Cslib.Program.ExecWithin.branch_neg hNH
        (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega)
  have hs4Fr : ∀ reg, reg ∉ S → s4.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [s4, s3, s2, s1]
    repeat rw [rdata_set_of_not_mem hreg (by decide)]
    exact hFr reg hreg
  have hs4Lo : s4.regs rmLo = .inl lo := by
    dsimp [s4, s3, s2, s1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hLoSt
  have hs4Mid : s4.regs rmMid = .inl mid := by
    dsimp [s4, s3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
      rdata_set_regs_self]
  have hs4Hi : s4.regs rmHi = .inl hi := rdata_set_regs_self _ _ _
  have hs4Mem : s4.mem = st.mem := rfl
  have hSort1 : SliceSorted L key lo mid := by
    have heq1 : L.extract lo mid = L.extract ((2 * q) * width) ((2 * q + 1) * width) := by
      apply List.ext_getElem
      · simp only [list_length_extract]; omega
      · intro i _ _; simp only [list_getElem_extract]; congr 1; omega
    change (L.extract lo mid).Pairwise _
    rw [heq1]; exact hBlocks (2 * q)
  have hSort2 : SliceSorted L key mid hi := by
    by_cases hmEq : mid = pts.length
    · exact sliceSorted_of_ge (by omega)
    · have hmDef : mid = (2 * q + 1) * width := by omega
      have heq2 : L.extract mid hi =
          L.extract ((2 * q + 1) * width) ((2 * q + 1 + 1) * width) := by
        apply List.ext_getElem
        · simp only [list_length_extract]; omega
        · intro i _ _; simp only [list_getElem_extract]; congr 1; omega
      change (L.extract mid hi).Pairwise _
      rw [heq2]; exact hBlocks (2 * q + 1)
  have hPts_s4 : WSPDPtsAt s4.mem 0 pts :=
    hPts.agree fun a _ ha2 ↦ by rw [hs4Mem]; exact hMemOut a (Or.inl (by omega))
  have hArr_s4 : NatArrAt s4.mem aBase L :=
    hArr.agree fun a ha1 ha2 ↦ by
      rw [hs4Mem]; exact hMemOut a (by rcases hDisjAB with h1 | h2 <;> omega)
  obtain ⟨s5, M, eMerge, hs5Fr, hs5Mem, hMAt, hMLen, hMPerm, hMPW⟩ :=
    exec_wspdMergeSliceCode
      ((hs4Fr rwD (by decide)).trans hD) ((hs4Fr rwOrdNext (by decide)).trans hB)
      ((hs4Fr rmJ (by decide)).trans hJ) ((hs4Fr rmABase (by decide)).trans hA)
      hs4Lo hs4Mid hs4Hi hPts_s4 hArr_s4 hLen hBound hloMid hmidHi hhiLe
      hDisjPtsB hDisjAB hSort1 hSort2
  have hs5Hi : s5.regs rmHi = .inl hi := (hs5Fr rmHi (by decide)).trans hs4Hi
  let s6 := s5.set rmLo (.inl hi)
  have es6 : RExecWithin rWSPD (rCopy rmLo rmHi) s5 s6 1 := by
    simpa [s6, hs5Hi] using exec_rCopy rmLo rmHi s5
  have hHiDiv : hi = pts.length ∨ (2 * width) ∣ hi := by
    by_cases hc : lo + 2 * width ≤ pts.length
    · right; refine ⟨q + 1, ?_⟩; rw [Nat.mul_comm, hqp1]; omega
    · left; omega
  refine ⟨s6, M, (es1.seq (es2.seq (es3.seq (es4.seq (eMerge.seq es6))))).mono (by omega),
    fun reg hreg ↦ by
      dsimp [s6]; rw [rdata_set_of_not_mem hreg (by decide)]
      exact (hs5Fr reg (hSubSlice hreg)).trans (hs4Fr reg hreg),
    rdata_set_regs_self _ _ _, hHiDiv, by simp [hAccLen, hMLen]; omega,
    fun a ha ↦ by
      dsimp [s6]
      exact (hs5Mem a (by omega)).trans (by rw [hs4Mem]; exact hMemOut a (by omega)),
    fun t ht ↦ by
      simp only [List.length_append] at ht; dsimp [s6]
      by_cases hlt' : t < acc.length
      · rw [List.getElem_append_left hlt']
        exact (hs5Mem (bBase + t) (Or.inl (by omega))).trans (by rw [hs4Mem]; exact hAccAt t hlt')
      · rw [List.getElem_append_right (by omega)]
        have haddr : bBase + t = bBase + lo + (t - acc.length) := by omega
        rw [haddr]; exact hMAt (t - acc.length) (by omega),
    by have heq : L.extract 0 hi = L.extract 0 lo ++ L.extract lo hi :=
         (extract_append_extract L (Nat.zero_le lo) (by omega)).symm
       rw [heq]; exact hPerm.append hMPerm,
    fun t ht ↦ by
      by_cases hltq : t < q
      · have heq : (acc ++ M).extract (t * (2 * width)) ((t + 1) * (2 * width)) =
            acc.extract (t * (2 * width)) ((t + 1) * (2 * width)) := by
          apply List.ext_getElem
          · simp only [list_length_extract, List.length_append]
            have : (t + 1) * (2 * width) ≤ q * (2 * width) := Nat.mul_le_mul_right (2 * width) hltq
            omega
          · intro idx h1 h2
            simp only [list_getElem_extract]
            rw [List.getElem_append_left (by simp only [list_length_extract] at h2; omega)]
        change ((acc ++ M).extract _ _).Pairwise _
        rw [heq]
        exact hBlk t (Or.inl (by
          have : (t + 1) * (2 * width) ≤ q * (2 * width) := Nat.mul_le_mul_right (2 * width) hltq
          omega))
      · by_cases hteq : t = q
        · subst t
          have heq : (acc ++ M).extract (q * (2 * width)) ((q + 1) * (2 * width)) = M := by
            apply List.ext_getElem
            · simp only [list_length_extract, List.length_append]
              have hhiLe' : hi ≤ (q + 1) * (2 * width) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            · intro idx h1 h2
              simp only [list_getElem_extract]
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
          change ((acc ++ M).extract _ _).Pairwise _
          rw [heq]; exact hMPW
        · have hge : (q + 1) * (2 * width) ≤ t * (2 * width) :=
            Nat.mul_le_mul_right (2 * width) (by omega)
          have hhiLe' : hi ≤ (q + 1) * (2 * width) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hemp : (acc ++ M).extract (t * (2 * width)) ((t + 1) * (2 * width)) = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [list_length_extract, List.length_append]; omega
          change ((acc ++ M).extract _ _).Pairwise _
          rw [hemp]; exact List.Pairwise.nil⟩

private theorem exec_wspdMergePassCode {d : ℕ} {x : RData rWSPD} {pts : List (Point d)}
    {L : List ℕ} {aBase bBase width : ℕ} {j : Fin d}
    (hN : x.regs rwN = .inl pts.length)
    (hD : x.regs rwD = .inl d)
    (hB : x.regs rwOrdNext = .inl bBase)
    (hJ : x.regs rmJ = .inl j.val)
    (hA : x.regs rmABase = .inl aBase)
    (hW : x.regs rmWidth = .inl width)
    (hWpos : 1 ≤ width)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hArr : NatArrAt x.mem aBase L)
    (hLen : L.length = pts.length)
    (hBound : ∀ p ∈ L, p < pts.length)
    (hDisjPtsB : pts.length * d ≤ bBase)
    (hDisjAB : aBase + pts.length ≤ bBase ∨ bBase + pts.length ≤ aBase)
    (hBlocks : BlocksSorted L (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0) width) :
    ∃ (y : RData rWSPD) (L' : List ℕ),
      RExecWithin rWSPD wspdMergePassCode x y (50 * pts.length + 10) ∧
      (∀ reg, reg ∉ ([rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2,
        rmTmp, rmOne] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, (a < aBase ∨ aBase + pts.length ≤ a) →
        (a < bBase ∨ bBase + pts.length ≤ a) → y.mem a = x.mem a) ∧
      NatArrAt y.mem aBase L' ∧
      L'.Perm L ∧
      BlocksSorted L' (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0) (2 * width) := by
  let key : ℕ → ℝ := fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0
  let S : List (Fin rWSPD) :=
    [rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  let Inv : RData rWSPD → List ℕ → ℕ → Prop := fun st acc lo ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rmLo = .inl lo ∧
    lo ≤ pts.length ∧
    (lo = pts.length ∨ (2 * width) ∣ lo) ∧
    acc.length = lo ∧
    (∀ a, a < bBase ∨ bBase + lo ≤ a → st.mem a = x.mem a) ∧
    NatArrAt st.mem bBase acc ∧
    acc.Perm (L.extract 0 lo) ∧
    (∀ t, (t + 1) * (2 * width) ≤ lo ∨ lo = pts.length →
      SliceSorted acc key (t * (2 * width)) ((t + 1) * (2 * width)))
  have hLoop : ∀ (rem : ℕ) (st : RData rWSPD) (acc : List ℕ) (lo : ℕ),
      pts.length - lo = rem → Inv st acc lo →
      ∃ (y0 : RData rWSPD) (L' : List ℕ),
        RExecWithin rWSPD
          (.loop (tNatLt rmLo rwN)
            (.seq (rNatAdd rmMid rmLo rmWidth)
            (.seq (.branch (tNatLt rwN rmMid) (rCopy rmMid rwN) .skip)
            (.seq (rNatAdd rmHi rmMid rmWidth)
            (.seq (.branch (tNatLt rwN rmHi) (rCopy rmHi rwN) .skip)
            (.seq wspdMergeSliceCode
                  (rCopy rmLo rmHi))))))) st y0 (42 * rem + 2) ∧
        (∀ reg, reg ∉ S → y0.regs reg = x.regs reg) ∧
        (∀ a, a < bBase ∨ bBase + pts.length ≤ a → y0.mem a = x.mem a) ∧
        NatArrAt y0.mem bBase L' ∧
        L'.Perm L ∧
        BlocksSorted L' key (2 * width) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro st acc lo hrem ⟨hFr, hLoSt, hloLe, hloDiv, hAccLen, hMemOut, hAccAt, hPerm, hBlk⟩
      have hN_st : st.regs rwN = .inl pts.length := (hFr rwN (by decide)).trans hN
      by_cases hlt : lo < pts.length
      · have hHold : (realRAMIS rWSPD).Holds (tNatLt rmLo rwN) st :=
          (holds_tNatLt hLoSt hN_st).mpr hlt
        set hi := min (min (lo + width) pts.length + width) pts.length
        have hhiLe : hi ≤ pts.length := Nat.min_le_right _ _
        have hstepPos : 1 ≤ hi - lo := by omega
        obtain ⟨s6, M, eBody, hs6Fr, hs6Lo, hHiDiv, hLen6, hs6Mem, hs6At, hs6Perm, hs6Blk⟩ :=
          exec_wspdMergeChunkStep hN hD hB hJ hA hW hWpos hPts hArr hLen hBound
            hDisjPtsB hDisjAB hBlocks hFr hLoSt hlt hloDiv hAccLen hMemOut hAccAt hPerm hBlk
        obtain ⟨y0, L', eRest, hy0Fr, hy0Mem, hy0At, hy0Perm, hy0Blk⟩ :=
          ih (pts.length - hi) (by omega) s6 (acc ++ M) hi rfl
            ⟨hs6Fr, hs6Lo, hhiLe, hHiDiv, hLen6, hs6Mem, hs6At, hs6Perm, hs6Blk⟩
        refine ⟨y0, L', ?_, hy0Fr, hy0Mem, hy0At, hy0Perm, hy0Blk⟩
        exact (Cslib.Program.ExecWithin.loop_iter hHold eBody eRest).mono (by omega)
      · have hNHold : ¬ (realRAMIS rWSPD).Holds (tNatLt rmLo rwN) st := by
          rw [holds_tNatLt hLoSt hN_st]; exact hlt
        have hloEq : lo = pts.length := by omega
        subst hloEq
        have hExtAll : L.extract 0 pts.length = L := by
          apply List.ext_getElem
          · simp [hLen]
          · intro i _ _; simp
        rw [hExtAll] at hPerm
        refine ⟨st, acc,
          (Cslib.Program.ExecWithin.loop_exit hNHold).mono (by omega),
          hFr, hMemOut, hAccAt, hPerm, fun t ↦ hBlk t (Or.inr rfl)⟩
  let x1 := x.set rmLo (.inl 0)
  have eInit : RExecWithin rWSPD (rConstNat rmLo 0) x x1 1 := exec_rConstNat rmLo 0 x
  have hInv1 : Inv x1 [] 0 :=
    ⟨fun reg hreg ↦ by
        dsimp [x1]
        rw [rdata_set_of_not_mem hreg (by decide)],
      rdata_set_regs_self _ _ _, Nat.zero_le _, Or.inr (dvd_zero _), rfl,
      fun _ _ ↦ rfl, fun _ h ↦ by simp at h, by simp,
      fun t ht ↦ by
        have hemp : ([] : List ℕ).extract (t * (2 * width)) ((t + 1) * (2 * width)) = [] := by simp
        change (([] : List ℕ).extract _ _).Pairwise _; rw [hemp]; exact List.Pairwise.nil⟩
  obtain ⟨y0, L', eL, hy0Fr, hy0Mem, hy0At, hy0Perm, hy0Blk⟩ :=
    hLoop pts.length x1 [] 0 (by omega) hInv1
  have hL'Len : L'.length = pts.length := by rw [hy0Perm.length_eq, hLen]
  obtain ⟨y, eCopy, hyFr, hyMem, hyAt⟩ :=
    exec_wspdCopyArrCode (x := y0) (aBase := aBase) (bBase := bBase) (L := L')
      (by rw [(hy0Fr rwN (by decide)).trans hN, hL'Len])
      ((hy0Fr rmABase (by decide)).trans hA)
      ((hy0Fr rwOrdNext (by decide)).trans hB)
      hy0At (by rw [hL'Len]; exact hDisjAB)
  have hSubCopy : ∀ {reg : Fin rWSPD}, reg ∉ S →
      reg ∉ ([rmI, rmP1, rmTmp, rmOne] : List (Fin rWSPD)) := fun h hm ↦ h (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨y, L', ?_, fun reg hreg ↦ (hyFr reg (hSubCopy hreg)).trans (hy0Fr reg hreg),
    fun a haA haB ↦ (hyMem a (by rw [hL'Len]; exact haA)).trans (hy0Mem a haB),
    hyAt, hy0Perm, hy0Blk⟩
  have eAll := eInit.seq (eL.seq eCopy)
  rw [hL'Len] at eAll
  exact eAll.mono (by omega)

/-! ### Stage 1c: Sort one coordinate and sort all `d` coordinates -/

/-- Initialize `mem[rmABase + i] := i` for `i = 0 .. n - 1` and run bottom-up merge sort along
coordinate `rmJ`. -/
def wspdSortCoordCode : RCode rWSPD :=
  .seq (rConstNat rmI 0)
  (.seq (rConstNat rmOne 1)
  (.seq (.loop (tNatLt rmI rwN)
    (.seq (rNatAdd rmTmp rmABase rmI)
    (.seq (rStore rmTmp rmI)
          (rNatAdd rmI rmI rmOne))))
  (.seq (rConstNat rmWidth 1)
  (.loop (tNatLt rmWidth rwN)
    (.seq wspdMergePassCode
          (rNatAdd rmWidth rmWidth rmWidth))))))

private theorem exec_wspdSortCoordCode {d : ℕ} {x : RData rWSPD} {pts : List (Point d)}
    {aBase bBase : ℕ} {j : Fin d}
    (hN : x.regs rwN = .inl pts.length)
    (hD : x.regs rwD = .inl d)
    (hB : x.regs rwOrdNext = .inl bBase)
    (hJ : x.regs rmJ = .inl j.val)
    (hA : x.regs rmABase = .inl aBase)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDisjPtsA : pts.length * d ≤ aBase)
    (hDisjPtsB : pts.length * d ≤ bBase)
    (hDisjAB : aBase + pts.length ≤ bBase ∨ bBase + pts.length ≤ aBase) :
    ∃ (y : RData rWSPD) (L : List ℕ),
      RExecWithin rWSPD wspdSortCoordCode x y
        ((55 * pts.length + 25) * (Nat.log 2 (pts.length + 2) + 1)) ∧
      (∀ reg, reg ∉ ([rmWidth, rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2,
        rmTmp, rmOne] : List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      (∀ a, (a < aBase ∨ aBase + pts.length ≤ a) →
        (a < bBase ∨ bBase + pts.length ≤ a) → y.mem a = x.mem a) ∧
      NatArrAt y.mem aBase L ∧
      L.Perm (List.range pts.length) ∧
      L.Pairwise (fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0)) := by
  let key : ℕ → ℝ := fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0
  let S : List (Fin rWSPD) :=
    [rmWidth, rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  let SPass : List (Fin rWSPD) :=
    [rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  have hSubPass : ∀ {reg : Fin rWSPD}, reg ∉ S → reg ∉ SPass := fun h hm ↦ h (by
    simp only [S, SPass, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  -- Phase 1: initialize `mem[aBase + i] := i` for `i < n`.
  let P1 : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ ([rmI, rmTmp, rmOne] : List (Fin rWSPD)) → st.regs reg = x.regs reg) ∧
    st.regs rmOne = .inl 1 ∧
    ∃ i ≤ pts.length,
      st.regs rmI = .inl i ∧
      (∀ a, a < aBase ∨ aBase + i ≤ a → st.mem a = x.mem a) ∧
      (∀ t, t < i → st.mem (aBase + t) = .inl t)
  let μ1 : RData rWSPD → ℕ := fun st ↦
    match st.regs rmI with
    | .inl i => pts.length - i
    | _ => 0
  let x1 := x.set rmI (.inl 0)
  let x2 := x1.set rmOne (.inl 1)
  have e1 := exec_rConstNat rmI 0 x
  have e2 := exec_rConstNat rmOne 1 x1
  have hPx2 : P1 x2 :=
    ⟨fun reg hreg ↦ by
        dsimp [x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rdata_set_regs_self _ _ _, 0, Nat.zero_le _,
      by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      fun _ _ ↦ rfl, fun _ h ↦ by omega⟩
  have hμx2 : μ1 x2 = pts.length := by
    have hi : x2.regs rmI = .inl 0 := by
      dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    simp [μ1, hi]
  have hbody1 : ∀ st, P1 st → (realRAMIS rWSPD).Holds (tNatLt rmI rwN) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rmTmp rmABase rmI)
        (.seq (rStore rmTmp rmI)
              (rNatAdd rmI rmI rmOne))) st st' 3 ∧ P1 st' ∧ μ1 st' < μ1 st := by
    intro st ⟨hFr, hOne, i, hiLe, hI, hMemOut, hInit⟩ hTest
    have hN_st : st.regs rwN = .inl pts.length := (hFr rwN (by decide)).trans hN
    have hA_st : st.regs rmABase = .inl aBase := (hFr rmABase (by decide)).trans hA
    have hiLt : i < pts.length := (holds_tNatLt hI hN_st).mp hTest
    let t1 := st.set rmTmp (.inl (aBase + i))
    let t2 := t1.write (aBase + i) (.inl i)
    let t3 := t2.set rmI (.inl (i + 1))
    have et1 := exec_rNatAdd (d := rmTmp) hA_st hI
    have et2 : RExecWithin rWSPD (rStore rmTmp rmI) t1 t2 1 := by
      have hi1 : t1.regs rmI = .inl i := by
        dsimp [t1]; rw [rdata_set_regs_of_ne _ (by decide), hI]
      simpa [t2, hi1] using exec_rStore (a := rmTmp) (s := rmI) (x :=
        t1) (rdata_set_regs_self _ _ _)
    have ht2I : t2.regs rmI = .inl i := by
      dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), hI]
    have ht2One : t2.regs rmOne = .inl 1 := by
      dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), hOne]
    have et3 := exec_rNatAdd (d := rmI) ht2I ht2One
    refine ⟨t3, (et1.seq (et2.seq et3)).mono (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [t3, t2, t1]
          repeat (first
            | rw [rdata_write_regs]
            | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hFr reg hreg,
        by dsimp [t3]; rw [rdata_set_regs_of_ne _ (by decide), ht2One],
        i + 1, hiLt, rdata_set_regs_self _ _ _,
        fun a ha ↦ by
          dsimp [t3, t2, t1]
          rw [rdata_write_mem_of_ne _ (by omega)]
          exact hMemOut a (by omega),
        fun t ht ↦ by
          dsimp [t3, t2, t1]
          by_cases hlt : t < i
          · rw [rdata_write_mem_of_ne _ (by omega)]; exact hInit t hlt
          · have heq : t = i := by omega
            subst heq; rw [rdata_write_mem_self]⟩
    · simp only [μ1, hI, t3, rdata_set_regs_self]; omega
  obtain ⟨y1, eLoop1, hPy1, hExit1⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P1 μ1 hbody1 hPx2
  rcases hPy1 with ⟨hFr1, _, i1, hi1Le, hI1, hMem1, hInit1⟩
  have hN1 : y1.regs rwN = .inl pts.length := (hFr1 rwN (by decide)).trans hN
  have hi1Eq : i1 = pts.length := by
    have : ¬ i1 < pts.length := fun h ↦ hExit1 ((holds_tNatLt hI1 hN1).mpr h)
    omega
  subst hi1Eq
  -- Phase 2: double `rmWidth` from `1` until `rmWidth ≥ n`.
  let z0 := y1.set rmWidth (.inl 1)
  have ez0 := exec_rConstNat rmWidth 1 y1
  let K : ℕ := Nat.log 2 (pts.length + 2) + 1
  let P2 : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    (∀ a, (a < aBase ∨ aBase + pts.length ≤ a) →
      (a < bBase ∨ bBase + pts.length ≤ a) → st.mem a = x.mem a) ∧
    ∃ (k : ℕ) (L : List ℕ),
      k ≤ K ∧
      st.regs rmWidth = .inl (2 ^ k) ∧
      NatArrAt st.mem aBase L ∧
      L.Perm (List.range pts.length) ∧
      BlocksSorted L key (2 ^ k)
  let μ2 : RData rWSPD → ℕ := fun st ↦
    match st.regs rmWidth with
    | .inl w => K - Nat.log 2 w
    | _ => 0
  have hPz0 : P2 z0 := by
    refine ⟨fun reg hreg ↦ by
        dsimp [z0]
        rw [rdata_set_of_not_mem hreg (by decide)]
        exact hFr1 reg (fun hm ↦ hreg (by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl | rfl <;> simp)),
      fun a haA _ ↦ hMem1 a haA,
      0, List.range pts.length, Nat.zero_le _, rdata_set_regs_self _ _ _,
      fun t ht ↦ by
        simp only [List.length_range] at ht
        simp only [List.getElem_range]; exact hInit1 t ht,
      List.Perm.refl _, fun t ↦ ?_⟩
    change ((List.range pts.length).extract (t * 1) ((t + 1) * 1)).Pairwise _
    by_cases ht : t < pts.length
    · rw [Nat.mul_one, Nat.mul_one, extract_singleton _ (by simp [ht])]
      exact List.pairwise_singleton _ _
    · have hemp : (List.range pts.length).extract (t * 1) ((t + 1) * 1) = [] := by
        apply List.eq_nil_of_length_eq_zero; simp; omega
      rw [hemp]; exact List.Pairwise.nil
  have hμz0 : μ2 z0 = K := by
    simp [μ2, z0, rdata_set_regs_self]
  have hbody2 : ∀ st, P2 st → (realRAMIS rWSPD).Holds (tNatLt rmWidth rwN) st →
      ∃ st', RExecWithin rWSPD (.seq wspdMergePassCode (rNatAdd rmWidth rmWidth rmWidth))
        st st' (50 * pts.length + 11) ∧ P2 st' ∧ μ2 st' < μ2 st := by
    intro st ⟨hFr, hMemOut, k, L, hkLe, hW_st, hArrSt, hPermSt, hBlkSt⟩ hTest
    have hN_st : st.regs rwN = .inl pts.length := (hFr rwN (by decide)).trans hN
    have hWlt : 2 ^ k < pts.length := (holds_tNatLt hW_st hN_st).mp hTest
    have hkLt : k < K := by
      have hlog : k ≤ Nat.log 2 (pts.length + 2) := by
        apply Nat.le_log_of_pow_le (by norm_num)
        omega
      omega
    have hLenL : L.length = pts.length := by rw [hPermSt.length_eq, List.length_range]
    have hBoundL : ∀ p ∈ L, p < pts.length := fun p hp ↦
      List.mem_range.mp (hPermSt.subset hp)
    have hPtsSt : WSPDPtsAt st.mem 0 pts :=
      hPts.agree fun a _ ha2 ↦ hMemOut a (Or.inl (by omega)) (Or.inl (by omega))
    obtain ⟨s1, L', ePass, hs1Fr, hs1Mem, hs1At, hs1Perm, hs1Blk⟩ :=
      exec_wspdMergePassCode hN_st ((hFr rwD (by decide)).trans hD)
        ((hFr rwOrdNext (by decide)).trans hB) ((hFr rmJ (by decide)).trans hJ)
        ((hFr rmABase (by decide)).trans hA) hW_st (Nat.one_le_pow k 2 (by norm_num))
        hPtsSt hArrSt hLenL hBoundL hDisjPtsB hDisjAB hBlkSt
    have hs1W : s1.regs rmWidth = .inl (2 ^ k) := (hs1Fr rmWidth (by decide)).trans hW_st
    let s2 := s1.set rmWidth (.inl (2 ^ (k + 1)))
    have es2 : RExecWithin rWSPD (rNatAdd rmWidth rmWidth rmWidth) s1 s2 1 := by
      have heq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      simpa [s2, heq] using exec_rNatAdd (d := rmWidth) hs1W hs1W
    refine ⟨s2, (ePass.seq es2).mono (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [s2]
          rw [rdata_set_of_not_mem hreg (by decide)]
          exact (hs1Fr reg (hSubPass hreg)).trans (hFr reg hreg),
        fun a haA haB ↦ (hs1Mem a haA haB).trans (hMemOut a haA haB),
        k + 1, L', hkLt, rdata_set_regs_self _ _ _, hs1At, hs1Perm.trans hPermSt, ?_⟩
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rwa [hpow] at hs1Blk
    · simp only [μ2, hW_st, s2, rdata_set_regs_self, Nat.log_pow (by norm_num : 1 < 2)]
      omega
  obtain ⟨y, eLoop2, hPy, hExit2⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P2 μ2 hbody2 hPz0
  rcases hPy with ⟨hFrY, hMemY, k, L, _, hWY, hArrY, hPermY, hBlkY⟩
  have hNY : y.regs rwN = .inl pts.length := (hFrY rwN (by decide)).trans hN
  have hGe : pts.length ≤ 2 ^ k := by
    have : ¬ 2 ^ k < pts.length := fun h ↦ hExit2 ((holds_tNatLt hWY hNY).mpr h)
    omega
  have hPW : L.Pairwise (fun a b ↦ key a ≤ key b) := by
    have h0 := hBlkY 0
    have hLenL : L.length = pts.length := by rw [hPermY.length_eq, List.length_range]
    have heq : L.extract (0 * 2 ^ k) ((0 + 1) * 2 ^ k) = L := by
      apply List.ext_getElem
      · simp; omega
      · intro i _ _; simp
    change (L.extract _ _).Pairwise _ at h0
    rwa [heq] at h0
  refine ⟨y, L, ?_, hFrY, hMemY, hArrY, hPermY, hPW⟩
  have eAll : RExecWithin rWSPD wspdSortCoordCode x y
      (2 + (μ1 x2 * (3 + 2) + 2) + 1 + (μ2 z0 * (50 * pts.length + 11 + 2) + 2)) :=
    (e1.seq (e2.seq (eLoop1.seq (ez0.seq eLoop2)))).mono (by omega)
  rw [hμx2, hμz0] at eAll
  refine eAll.mono ?_
  have hK1 : 1 ≤ K := by omega
  dsimp only [K] at hK1 ⊢
  nlinarith

/-- Sort point indices `0 .. n - 1` along every coordinate `j ∈ Fin d` into
`mem[rwOrd + j * n .. rwOrd + (j + 1) * n)` using `mem[rwOrdNext .. rwOrdNext + n)` as scratch. -/
def wspdSortAllCoordsCode : RCode rWSPD :=
  .seq (rConstNat rmJ 0)
  (.seq (rCopy rmABase rwOrd)
  (.loop (tNatLt rmJ rwD)
    (.seq wspdSortCoordCode
    (.seq (rConstNat rmOne 1)
    (.seq (rNatAdd rmJ rmJ rmOne)
          (rNatAdd rmABase rmABase rwN))))))

/-- **Stage 1 correctness (`O_d(n log(n + 2))` coordinate merge sort)**:
Given `n` points `pts` at `mem[0 .. d * n)`, `wspdSortAllCoordsCode` writes `d` sorted index
permutations `ords j` (`j : Fin d`) into `mem[ordBase + j * n .. ordBase + (j + 1) * n)` in at
most `d * ((55 * n + 35) * (Nat.log 2 (n + 2) + 1)) + 4` steps, preserving `pts` and all memory
outside `[ordBase, ordBase + d * n) ∪ [ordNextBase, ordNextBase + n)`. -/
theorem exec_wspdSortAllCoordsCode {d : ℕ} {x : RData rWSPD} {pts : List (Point d)}
    {ordBase ordNextBase : ℕ}
    (hN : x.regs rwN = .inl pts.length)
    (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase)
    (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hDisj1 : pts.length * d ≤ ordBase)
    (hDisj2 : ordBase + d * pts.length ≤ ordNextBase) :
    ∃ (y : RData rWSPD) (ords : Fin d → List ℕ),
      RExecWithin rWSPD wspdSortAllCoordsCode x y
        (d * ((55 * pts.length + 35) * (Nat.log 2 (pts.length + 2) + 1)) + 4) ∧
      (∀ reg, reg ∉ ([rmJ, rmABase, rmWidth, rmLo, rmMid, rmHi, rmI, rmK, rmOut,
        rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, (a < ordBase ∨ ordBase + d * pts.length ≤ a) →
        (a < ordNextBase ∨ ordNextBase + pts.length ≤ a) → y.mem a = x.mem a) ∧
      (∀ j : Fin d, NatArrAt y.mem (ordBase + j.val * pts.length) (ords j)) ∧
      (∀ j : Fin d, (ords j).Perm (List.range pts.length)) ∧
      (∀ j : Fin d, (ords j).Pairwise (fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0))) := by
  let S : List (Fin rWSPD) :=
    [rmJ, rmABase, rmWidth, rmLo, rmMid, rmHi, rmI, rmK, rmOut,
      rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  let SC : List (Fin rWSPD) :=
    [rmWidth, rmLo, rmMid, rmHi, rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  have hSubC : ∀ {reg : Fin rWSPD}, reg ∉ S → reg ∉ SC := fun h hm ↦ h (by
    simp only [S, SC, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp)
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    ∃ (c : ℕ), c ≤ d ∧
      st.regs rmJ = .inl c ∧
      st.regs rmABase = .inl (ordBase + c * pts.length) ∧
      (∀ a, (a < ordBase ∨ ordBase + c * pts.length ≤ a) →
        (a < ordNextBase ∨ ordNextBase + pts.length ≤ a) → st.mem a = x.mem a) ∧
      (∀ (j : Fin d), j.val < c →
        ∃ L : List ℕ,
          NatArrAt st.mem (ordBase + j.val * pts.length) L ∧
          L.Perm (List.range pts.length) ∧
          L.Pairwise (fun a b ↦
            (if h : a < pts.length then (pts[a]'h) j else 0) ≤
            (if h : b < pts.length then (pts[b]'h) j else 0)))
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rmJ with
    | .inl c => d - c
    | _ => 0
  let x1 := x.set rmJ (.inl 0)
  let x2 := x1.set rmABase (.inl ordBase)
  have e1 := exec_rConstNat rmJ 0 x
  have e2 : RExecWithin rWSPD (rCopy rmABase rwOrd) x1 x2 1 := by
    have ho : x1.regs rwOrd = .inl ordBase := by
      dsimp [x1]; rw [rdata_set_regs_of_ne _ (by decide), hOrd]
    simpa [x2, ho] using exec_rCopy rmABase rwOrd x1
  have hPx2 : P x2 :=
    ⟨fun reg hreg ↦ by
        dsimp [x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      0, Nat.zero_le d,
      by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      by simp [x2],
      fun _ _ _ ↦ rfl, fun _ h ↦ by omega⟩
  have hμx2 : μ x2 = d := by
    have hj : x2.regs rmJ = .inl 0 := by
      dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    simp [μ, hj]
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rmJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq wspdSortCoordCode
        (.seq (rConstNat rmOne 1)
        (.seq (rNatAdd rmJ rmJ rmOne)
              (rNatAdd rmABase rmABase rwN)))) st st'
        ((55 * pts.length + 25) * (Nat.log 2 (pts.length + 2) + 1) + 3) ∧
        P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, c, hcLe, hJ_st, hA_st, hMemOut, hDone⟩ hTest
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hN_st : st.regs rwN = .inl pts.length := (hFr rwN (by decide)).trans hN
    have hB_st : st.regs rwOrdNext = .inl ordNextBase := (hFr rwOrdNext (by decide)).trans hOrdNext
    have hcLt : c < d := (holds_tNatLt hJ_st hD_st).mp hTest
    let jc : Fin d := ⟨c, hcLt⟩
    have hPts_st : WSPDPtsAt st.mem 0 pts :=
      hPts.agree fun a _ ha2 ↦ hMemOut a (Or.inl (by omega)) (Or.inl (by omega))
    have hc1Le : (c + 1) * pts.length ≤ d * pts.length := Nat.mul_le_mul_right _ hcLt
    have hDisjAB : ordBase + c * pts.length + pts.length ≤ ordNextBase ∨
        ordNextBase + pts.length ≤ ordBase + c * pts.length :=
      Or.inl (by rw [Nat.add_mul, Nat.one_mul] at hc1Le; omega)
    obtain ⟨s1, Lc, eSort, hs1Fr, hs1Mem, hs1At, hs1Perm, hs1PW⟩ :=
      exec_wspdSortCoordCode (j := jc) hN_st hD_st hB_st hJ_st hA_st hPts_st
        (by omega) (by omega) hDisjAB
    have hs1J : s1.regs rmJ = .inl c := (hs1Fr rmJ (by decide)).trans hJ_st
    have hs1A : s1.regs rmABase = .inl (ordBase + c * pts.length) :=
      (hs1Fr rmABase (by decide)).trans hA_st
    have hs1N : s1.regs rwN = .inl pts.length := (hs1Fr rwN (by decide)).trans hN_st
    let s2 := s1.set rmOne (.inl 1)
    let s3 := s2.set rmJ (.inl (c + 1))
    let s4 := s3.set rmABase (.inl (ordBase + (c + 1) * pts.length))
    have es2 := exec_rConstNat rmOne 1 s1
    have hs2J : s2.regs rmJ = .inl c := by
      dsimp [s2]; rw [rdata_set_regs_of_ne _ (by decide), hs1J]
    have es3 := exec_rNatAdd (d := rmJ) hs2J (rdata_set_regs_self _ _ _)
    have hs3A : s3.regs rmABase = .inl (ordBase + c * pts.length) := by
      dsimp [s3, s2]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), hs1A]
    have hs3N : s3.regs rwN = .inl pts.length := by
      dsimp [s3, s2]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), hs1N]
    have es4 : RExecWithin rWSPD (rNatAdd rmABase rmABase rwN) s3 s4 1 := by
      have heq : ordBase + c * pts.length + pts.length = ordBase + (c + 1) * pts.length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      simpa [s4, heq] using exec_rNatAdd (d := rmABase) hs3A hs3N
    refine ⟨s4, (eSort.seq (es2.seq (es3.seq es4))).mono (by omega), ?_, ?_⟩
    · refine ⟨fun reg hreg ↦ by
          dsimp [s4, s3, s2]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact (hs1Fr reg (hSubC hreg)).trans (hFr reg hreg),
        c + 1, hcLt,
        by dsimp [s4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
        rdata_set_regs_self _ _ _,
        fun a ha1 ha2 ↦ by
          dsimp [s4, s3, s2]
          have h1 : a < ordBase + c * pts.length ∨ ordBase + c * pts.length + pts.length ≤ a := by
            rw [Nat.add_mul, Nat.one_mul] at ha1; omega
          have h2 : a < ordBase ∨ ordBase + c * pts.length ≤ a := by
            rw [Nat.add_mul, Nat.one_mul] at ha1; omega
          exact (hs1Mem a h1 ha2).trans (hMemOut a h2 ha2),
        fun j' hj' ↦ ?_⟩
      by_cases hlt' : j'.val < c
      · obtain ⟨Lj, hLjAt, hLjPerm, hLjPW⟩ := hDone j' hlt'
        have hLenLj : Lj.length = pts.length := by rw [hLjPerm.length_eq, List.length_range]
        refine ⟨Lj, hLjAt.agree fun a ha1 ha2 ↦ ?_, hLjPerm, hLjPW⟩
        have h1 : (j'.val + 1) * pts.length ≤ c * pts.length := Nat.mul_le_mul_right _ hlt'
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : (c + 1) * pts.length ≤ d * pts.length := hc1Le
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact hs1Mem a (Or.inl (by omega)) (Or.inl (by omega))
      · have heq : j' = jc := Fin.ext (by dsimp [jc]; omega)
        subst j'
        exact ⟨Lc, hs1At, hs1Perm, hs1PW⟩
    · simp only [μ, hJ_st, s4, s3, rdata_set_regs_of_ne _ (by decide : rmJ ≠ rmABase),
        rdata_set_regs_self]
      omega
  obtain ⟨y, hloop, hPy, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx2
  rcases hPy with ⟨hFrY, c, hcLe, hJY, _, hMemY, hDoneY⟩
  have hDY : y.regs rwD = .inl d := (hFrY rwD (by decide)).trans hD
  have hcEq : c = d := by
    have : ¬ c < d := fun h ↦ hExit ((holds_tNatLt hJY hDY).mpr h)
    omega
  subst c
  classical
  let ords : Fin d → List ℕ := fun j ↦ (hDoneY j j.isLt).choose
  refine ⟨y, ords, ?_, hFrY, hMemY,
    fun j ↦ (hDoneY j j.isLt).choose_spec.1,
    fun j ↦ (hDoneY j j.isLt).choose_spec.2.1,
    fun j ↦ (hDoneY j j.isLt).choose_spec.2.2⟩
  have eAll : RExecWithin rWSPD wspdSortAllCoordsCode x y
      (2 + (μ x2 * ((55 * pts.length + 25) * (Nat.log 2 (pts.length + 2) + 1) + 3 + 2) + 2)) :=
    (e1.seq (e2.seq hloop)).mono (by omega)
  rw [hμx2] at eAll
  refine eAll.mono ?_
  have hL1 : 1 ≤ Nat.log 2 (pts.length + 2) + 1 := Nat.succ_pos _
  nlinarith

end Papers.arxiv_2502_17600
