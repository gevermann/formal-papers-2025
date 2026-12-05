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

public import Papers.arxiv_2502_17600.RangeReportingSteps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Orthogonal Range Reporting on the Real RAM (`arXiv:2502.17600`, Section 4)

This module proves **Lemma `lem:range-report`** (`main.tex:937-939`, Mehlhorn 1984 / Smid) on our
`realRAM` machine (`Cslib.GenericRAM.Model`):

1. **`exec_rangeReportCode`**: Composable query theorem verifying `rangeReportCode` against
   `RRLayoutAt` and `BoxAt`, writing the exact duplicate-free matching point IDs to
   `[outBase, outBase + outLen)` in `O_{d,ε}(n^ε + |B ∩ S|)` steps while preserving memory outside
   `[outBase, outBase + outLen) ∪ [stackBase, ∞)`.
2. **`lemma_range_report`**: Standalone **Lemma `lem:range-report`** with `O_{d,ε}(n)` static space
   (`MemSupported`) and `O_{d,ε}(n^ε + |B ∩ S|)` `Cslib.GenericRAM` query time.
-/

public section

namespace Papers.arxiv_2502_17600

/-- **Composable query theorem**: `rangeReportCode` queries an `RRLayoutAt` structure on any box
`B` stored at `boxBase`, writing the exact duplicate-free list of matching point IDs to
`[outBase, outBase + outLen)`, preserving all memory outside
`[outBase, outBase + outLen) ∪ [stackBase, ∞)`, and halting in
`≤ 280 * (2 + 2 * rrBranch pts.length (rrHeight d ε) * rrHeight d ε) ^ d + 70 * outLen + 30`
Real-RAM steps. -/
theorem exec_rangeReportCode {r d : ℕ}
    {rRRBase rBoxBase rOutBase rStackBase rOutLen rZero rNodesBase rSp rTop rKind rArg1 rArg2
      rAddr rTmp rC rMn rMx rLo rHi : Fin r}
    (hDistinct :
      ([rRRBase, rBoxBase, rOutBase, rStackBase, rOutLen, rZero, rNodesBase, rSp, rTop, rKind,
        rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo, rHi] : List (Fin r)).Nodup)
    {x : RData r} {rrBase rrEnd boxBase outBase stackBase : ℕ}
    {pts : List (Point d)} {ε : ℝ} {B : Box d}
    (hRR : x.regs rRRBase = .inl rrBase)
    (hBox : x.regs rBoxBase = .inl boxBase)
    (hOut : x.regs rOutBase = .inl outBase)
    (hStack : x.regs rStackBase = .inl stackBase)
    (hLayout : RRLayoutAt x.mem rrBase rrEnd pts ε)
    (hBoxAt : BoxAt x.mem boxBase B)
    (hDisj1 : rrEnd ≤ outBase)
    (hDisj2 : boxBase + 2 * d ≤ outBase)
    (hDisj3 : outBase + pts.length + 1 ≤ stackBase) :
    ∃ (y : RData r) (reported : List ℕ),
      RExecWithin r
        (rangeReportCode rRRBase rBoxBase rOutBase rStackBase rOutLen rZero rNodesBase rSp rTop
          rKind rArg1 rArg2 rAddr rTmp rC rMn rMx rLo rHi)
        x y
        (280 * (2 + 2 * rrBranch pts.length (rrHeight d ε) * rrHeight d ε) ^ d +
          70 * reported.length + 30) ∧
      (∀ reg, reg ∉ ([rOutLen, rZero, rNodesBase, rSp, rTop, rKind, rArg1, rArg2, rAddr, rTmp,
        rC, rMn, rMx, rLo, rHi] : List (Fin r)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < outBase ∨ (outBase + reported.length ≤ a ∧ a < stackBase) →
        y.mem a = x.mem a) ∧
      y.regs rOutLen = .inl reported.length ∧
      (∀ i (hi : i < reported.length), y.mem (outBase + i) = .inl (reported[i]'hi)) ∧
      reported.Nodup ∧
      (∀ idx, idx ∈ reported ↔ ∃ h : idx < pts.length, memBox B (pts[idx]'h)) := by
  classical
  have hK0Sub : ([rBoxBase, rNodesBase, rSp, rTop, rKind, rArg1, rArg2, rAddr, rTmp, rC,
      rMn, rMx, rLo, rHi] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 19) (by simp)
      ([1, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List (Fin 19)) (by decide)
  have hK1Sub : ([rOutBase, rOutLen, rZero, rSp, rTop, rArg1, rArg2, rAddr, rTmp, rC] :
      List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 19) (by simp)
      ([2, 4, 5, 7, 8, 10, 11, 12, 13, 14] : List (Fin 19)) (by decide)
  have hK2Sub : ([rZero, rSp, rTop, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 19) (by simp)
      ([5, 7, 8, 9, 10, 11, 12, 14] : List (Fin 19)) (by decide)
  have hRRNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hBoxNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hOutNot := nodup_not_mem_erase_idx hDistinct ⟨2, by simp⟩ rfl
  have hStkNot := nodup_not_mem_erase_idx hDistinct ⟨3, by simp⟩ rfl
  have hOLNot := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hZNot := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hNBNot := nodup_not_mem_erase_idx hDistinct ⟨6, by simp⟩ rfl
  have hSpNot := nodup_not_mem_erase_idx hDistinct ⟨7, by simp⟩ rfl
  have hTopNot := nodup_not_mem_erase_idx hDistinct ⟨8, by simp⟩ rfl
  have hKindNot := nodup_not_mem_erase_idx hDistinct ⟨9, by simp⟩ rfl
  have hArg1Not := nodup_not_mem_erase_idx hDistinct ⟨10, by simp⟩ rfl
  have hArg2Not := nodup_not_mem_erase_idx hDistinct ⟨11, by simp⟩ rfl
  have hTmpNot := nodup_not_mem_erase_idx hDistinct ⟨13, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hRRNot hBoxNot hOutNot hStkNot hOLNot hZNot hNBNot
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hSpNot hTopNot hKindNot hArg1Not hArg2Not hTmpNot
  let S : List (Fin r) := [rOutLen, rZero, rNodesBase, rSp, rTop, rKind, rArg1, rArg2, rAddr,
    rTmp, rC, rMn, rMx, rLo, rHi]
  have hBoxNotS : rBoxBase ∉ S := fun hm ↦ hBoxNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp)
  have hOutNotS : rOutBase ∉ S := fun hm ↦ hOutNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp)
  have hStkNotS : rStackBase ∉ S := fun hm ↦ hStkNot (by
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp)
  rcases hLayout with ⟨hrr3, ⟨rfl, hHas0⟩ |
    ⟨hpts_ne, rootIdx, nodesBase, auxBase, fl, rootT, hHas1, hMemRoot, hMemNodes,
      hNodesLe, hAuxLe, hFlatMem, hRootMatch, hRootWF, hRootPerm⟩⟩
  · let s1 := x.set rOutLen (.inl 0)
    let s2 := s1.set rZero (.inl 0)
    let s3 := s2.set rKind (.inl 0)
    let s4 := s3.set rC (.inl 1)
    have e1 := exec_rConstNat rOutLen 0 x
    have e2 := exec_rConstNat rZero 0 s1
    have e3 : RExecWithin r (rLoad rKind rRRBase) s2 s3 1 := by
      have hrr : s2.regs rRRBase = .inl rrBase := by
        dsimp [s2, s1]
        repeat (first | rw [hRR] | rw [rdata_set_regs_of_not_mem (by simp) hRRNot])
      have hm : s2.mem rrBase = .inl 0 := hHas0
      simpa [s3, hm] using exec_rLoad (d := rKind) (a := rRRBase) hrr
    have e4 := exec_rConstNat rC 1 s3
    have hNEq1 : ¬ (realRAMIS r).Holds (tNatEq rKind rC) s4 := by
      have hk : s4.regs rKind = .inl 0 := by
        dsimp [s4]; rw [rdata_set_regs_of_not_mem (by simp) hKindNot, rdata_set_regs_self]
      rw [holds_tNatEq hk (rdata_set_regs_self _ _ _)]; omega
    refine ⟨s4, [],
      (e1.seq (e2.seq (e3.seq (e4.seq
        (Cslib.Program.ExecWithin.branch_neg hNEq1 (.skip (T := 0))))))).mono (by omega),
      fun reg hreg ↦ by
        dsimp [s4, s3, s2, s1]
        repeat first | rw [rdata_set_regs_of_not_mem (by simp) hreg],
      fun _ _ ↦ rfl,
      by dsimp [s4, s3, s2, s1]
         repeat (first
           | rw [rdata_set_regs_self]
           | rw [rdata_set_regs_of_not_mem (by simp) hOLNot]),
      fun i hi ↦ by simp at hi, List.nodup_nil, fun idx ↦ by simp⟩
  · set h := rrHeight d ε
    set b := rrBranch pts.length h
    set rep := rootT.report B
    have hrep_perm : rep.Perm
        (((indexedPts pts).filter fun p ↦ decide (memBox B p.1)).map Prod.snd) := by
      have hp1 := rootT.report_perm B hRootWF
      simp only [Nat.sub_self] at hp1
      have hfilt_eq :
          (rootT.pts.filter fun p ↦ by classical exact decide (memBoxFrom B 0 p.1)) =
          (rootT.pts.filter fun p ↦ decide (memBox B p.1)) := by
        apply List.filter_congr
        intro p _
        simp only [memBoxFrom_zero]
      rw [hfilt_eq] at hp1
      exact hp1.trans ((hRootPerm.filter _).map Prod.snd)
    have hrep_nodup : rep.Nodup :=
      hrep_perm.nodup_iff.mpr
        (((indexedPts_map_snd_nodup pts).sublist ((List.filter_sublist).map Prod.snd)))
    have hrep_len_le : rep.length ≤ pts.length := by
      rw [hrep_perm.length_eq, List.length_map]
      exact le_trans (List.length_filter_le _ _) (by rw [indexedPts_length])
    have hrep_mem : ∀ idx, idx ∈ rep ↔ ∃ hi : idx < pts.length, memBox B (pts[idx]'hi) := by
      intro idx
      rw [hrep_perm.mem_iff, List.mem_map]
      constructor
      · rintro ⟨⟨p, j⟩, hj, rfl⟩
        rcases List.mem_filter.mp hj with ⟨hjI, hjB⟩
        rcases mem_indexedPts.mp hjI with ⟨hjlt, hjp⟩
        exact ⟨hjlt, hjp ▸ of_decide_eq_true hjB⟩
      · rintro ⟨hlt, hB⟩
        refine ⟨(pts[idx]'hlt, idx), List.mem_filter.mpr ⟨mem_indexedPts.mpr ⟨hlt, rfl⟩,
          decide_eq_true hB⟩, rfl⟩
    let s1 := x.set rOutLen (.inl 0)
    let s2 := s1.set rZero (.inl 0)
    let s3 := s2.set rKind (.inl 1)
    let s4 := s3.set rC (.inl 1)
    let s5 := s4.set rTmp (.inl (rrBase + 1))
    let s6 := s5.set rArg1 (.inl rootIdx)
    let s7 := s6.set rC (.inl 2)
    let s8 := s7.set rTmp (.inl (rrBase + 2))
    let s9 := s8.set rNodesBase (.inl nodesBase)
    let s10 := s9.write stackBase (.inl 0)
    let s11 := s10.set rC (.inl 1)
    let s12 := s11.set rTmp (.inl (stackBase + 1))
    let s13 := s12.write (stackBase + 1) (.inl rootIdx)
    let s14 := s13.set rC (.inl 2)
    let s15 := s14.set rTmp (.inl (stackBase + 2))
    let s16 := s15.write (stackBase + 2) (.inl 0)
    let s17 := s16.set rSp (.inl 1)
    have e1 : RExecWithin r (rConstNat rOutLen 0) x s1 1 := exec_rConstNat rOutLen 0 x
    have e2 : RExecWithin r (rConstNat rZero 0) s1 s2 1 := exec_rConstNat rZero 0 s1
    have e3 : RExecWithin r (rLoad rKind rRRBase) s2 s3 1 := by
      have hrr : s2.regs rRRBase = .inl rrBase := by
        dsimp [s2, s1]
        repeat (first | rw [hRR] | rw [rdata_set_regs_of_not_mem (by simp) hRRNot])
      have hm : s2.mem rrBase = .inl 1 := hHas1
      simpa [s3, hm] using exec_rLoad (d := rKind) (a := rRRBase) hrr
    have e4 : RExecWithin r (rConstNat rC 1) s3 s4 1 := exec_rConstNat rC 1 s3
    have hEq1 : (realRAMIS r).Holds (tNatEq rKind rC) s4 := by
      have hk : s4.regs rKind = .inl 1 := by
        dsimp [s4]; rw [rdata_set_regs_of_not_mem (by simp) hKindNot, rdata_set_regs_self]
      exact (holds_tNatEq hk (rdata_set_regs_self _ _ _)).mpr rfl
    have e5 : RExecWithin r (rNatAdd rTmp rRRBase rC) s4 s5 1 :=
      exec_rNatAdd
        (by dsimp [s4, s3, s2, s1]
            repeat (first | rw [hRR] | rw [rdata_set_regs_of_not_mem (by simp) hRRNot]))
        (rdata_set_regs_self _ _ _)
    have e6 : RExecWithin r (rLoad rArg1 rTmp) s5 s6 1 := by
      have hm : s5.mem (rrBase + 1) = .inl rootIdx := hMemRoot
      simpa [s6, hm] using
        exec_rLoad (d := rArg1) (a := rTmp) (x := s5) (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin r (rConstNat rC 2) s6 s7 1 := exec_rConstNat rC 2 s6
    have e8 : RExecWithin r (rNatAdd rTmp rRRBase rC) s7 s8 1 :=
      exec_rNatAdd
        (by dsimp [s7, s6, s5, s4, s3, s2, s1]
            repeat (first | rw [hRR] | rw [rdata_set_regs_of_not_mem (by simp) hRRNot]))
        (rdata_set_regs_self _ _ _)
    have e9 : RExecWithin r (rLoad rNodesBase rTmp) s8 s9 1 := by
      have hm : s8.mem (rrBase + 2) = .inl nodesBase := hMemNodes
      simpa [s9, hm] using
        exec_rLoad (d := rNodesBase) (a := rTmp) (x := s8) (rdata_set_regs_self _ _ _)
    have e10 : RExecWithin r (rStore rStackBase rZero) s9 s10 1 := by
      have hstk : s9.regs rStackBase = .inl stackBase := by
        dsimp [s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first
          | rw [hStack]
          | rw [rdata_set_regs_of_not_mem (by simp) hStkNot])
      have hz : s9.regs rZero = .inl 0 := by
        dsimp [s9, s8, s7, s6, s5, s4, s3]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_set_regs_of_not_mem (by simp) hZNot])
      simpa [s10, hz] using exec_rStore (a := rStackBase) (s := rZero) hstk
    have e11 : RExecWithin r (rConstNat rC 1) s10 s11 1 := exec_rConstNat rC 1 s10
    have e12 : RExecWithin r (rNatAdd rTmp rStackBase rC) s11 s12 1 :=
      exec_rNatAdd
        (by dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hStack]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hStkNot]))
        (rdata_set_regs_self _ _ _)
    have e13 : RExecWithin r (rStore rTmp rArg1) s12 s13 1 := by
      have ha1 : s12.regs rArg1 = .inl rootIdx := by
        dsimp [s12, s11, s10, s9, s8, s7]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
      simpa [s13, ha1] using
        exec_rStore (a := rTmp) (s := rArg1) (x := s12) (rdata_set_regs_self _ _ _)
    have e14 : RExecWithin r (rConstNat rC 2) s13 s14 1 := exec_rConstNat rC 2 s13
    have e15 : RExecWithin r (rNatAdd rTmp rStackBase rC) s14 s15 1 :=
      exec_rNatAdd
        (by dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hStack]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hStkNot]))
        (rdata_set_regs_self _ _ _)
    have e16 : RExecWithin r (rStore rTmp rZero) s15 s16 1 := by
      have hz : s15.regs rZero = .inl 0 := by
        dsimp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hZNot])
      simpa [s16, hz] using
        exec_rStore (a := rTmp) (s := rZero) (x := s15) (rdata_set_regs_self _ _ _)
    have e17 : RExecWithin r (rConstNat rSp 1) s16 s17 1 := exec_rConstNat rSp 1 s16
    have mkRange : ∀ {tail st' T}, RExecWithin r tail s17 st' T →
        RExecWithin r
          (.seq (rConstNat rOutLen 0)
          (.seq (rConstNat rZero 0)
          (.seq (rLoad rKind rRRBase)
          (.seq (rConstNat rC 1)
          (.branch (tNatEq rKind rC)
            (.seq (rNatAdd rTmp rRRBase rC)
            (.seq (rLoad rArg1 rTmp)
            (.seq (rConstNat rC 2)
            (.seq (rNatAdd rTmp rRRBase rC)
            (.seq (rLoad rNodesBase rTmp)
            (.seq (rStore rStackBase rZero)
            (.seq (rConstNat rC 1)
            (.seq (rNatAdd rTmp rStackBase rC)
            (.seq (rStore rTmp rArg1)
            (.seq (rConstNat rC 2)
            (.seq (rNatAdd rTmp rStackBase rC)
            (.seq (rStore rTmp rZero)
            (.seq (rConstNat rSp 1) tail)))))))))))))
            .skip))))) x st' (19 + T) := fun htail ↦
      (e1.seq (e2.seq (e3.seq (e4.seq
        (Cslib.Program.ExecWithin.branch_pos hEq1
          (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq
            (e14.seq (e15.seq (e16.seq (e17.seq htail)))))))))))))))))).mono (by linarith)
    let ValidState : RData r → ℕ → Prop := fun st w ↦
      (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
      st.regs rZero = .inl 0 ∧
      st.regs rNodesBase = .inl nodesBase ∧
      ∃ (emitted : List ℕ) (frames : List (RRFrame d)),
        st.regs rOutLen = .inl emitted.length ∧
        st.regs rSp = .inl frames.length ∧
        (∀ a, a < outBase ∨ (outBase + emitted.length ≤ a ∧ a < stackBase) → st.mem a = x.mem a) ∧
        (∀ i (hi : i < emitted.length), st.mem (outBase + i) = .inl (emitted[i]'hi)) ∧
        RRStackAt st.mem stackBase rrEnd fl frames ∧
        (∀ f ∈ frames, FrameCoordsLt f) ∧
        emitted ++ rrStackReport B frames = rep ∧
        rrStackWork B frames = w
    let P' : RData r → Prop := fun st ↦ ∃ w, ValidState st w
    let μ' : RData r → ℕ := fun st ↦ if h : P' st then Nat.find h else 0
    have hVal17 : ValidState s17 (rootT.iterCount B) := by
      refine ⟨fun reg hreg ↦ by
          dsimp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
          repeat (first
            | rw [rdata_write_regs]
            | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]),
        by dsimp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
           repeat (first
             | rw [rdata_set_regs_self]
             | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hZNot]),
        by dsimp [s17, s16, s15, s14, s13, s12, s11, s10]
           repeat (first
             | rw [rdata_set_regs_self]
             | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hNBNot]),
        [], [.visit rootT rootIdx],
        by dsimp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
           repeat (first
             | rw [rdata_set_regs_self]
             | rw [rdata_write_regs]
             | rw [rdata_set_regs_of_not_mem (by simp) hOLNot]),
        rdata_set_regs_self _ _ _,
        fun a ha ↦ by
          dsimp [s17, s16, s15, s14, s13, s12, s11, s10]
          repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)],
        fun i hi ↦ by simp at hi,
        ⟨⟨by dsimp [s17, s16, s15, s14, s13, s12, s11, s10]
             repeat (first
               | rw [rdata_write_mem_self]
               | rw [rdata_set_mem]
               | rw [rdata_write_mem_of_ne _ (by omega)]),
          by dsimp [s17, s16, s15, s14, s13]
             repeat (first
               | rw [rdata_write_mem_self]
               | rw [rdata_set_mem]
               | rw [rdata_write_mem_of_ne _ (by omega)]),
          by dsimp [s17, s16]; exact rdata_write_mem_self _ _ _,
          hRootMatch⟩, trivial⟩,
        fun f hf' ↦ by
          simp only [List.mem_singleton] at hf'; subst hf'
          exact RTreeWF_allCoordsLt hRootWF,
        by simp [rep],
        by simp⟩
    have hPs17' : P' s17 := ⟨rootT.iterCount B, hVal17⟩
    have hμs17 : μ' s17 ≤ rootT.iterCount B := by
      dsimp only [μ']; rw [dite_eq_left hPs17']; exact Nat.find_min' hPs17' hVal17
    clear_value s17
    have hbody : ∀ st, P' st → (realRAMIS r).Holds (tNatLt rZero rSp) st →
        ∃ st',
          RExecWithin r
            (.seq (rConstNat rC 1)
            (.seq (rNatSub rTmp rSp rC)
            (.seq (rConstNat rC 3)
            (.seq (rNatMul rTmp rC rTmp)
            (.seq (rNatAdd rTop rStackBase rTmp)
            (.seq (rLoad rKind rTop)
            (.seq (rConstNat rC 1)
            (.seq (rNatAdd rAddr rTop rC)
            (.seq (rLoad rArg1 rAddr)
            (.seq (rConstNat rC 2)
            (.seq (rNatAdd rAddr rTop rC)
            (.seq (rLoad rArg2 rAddr)
            (.branch (tNatEq rKind rZero)
              (rrStepKind0Code rBoxBase rNodesBase rSp rTop rKind rArg1 rArg2 rAddr rTmp rC
                rMn rMx rLo rHi)
              (.seq (rConstNat rC 1)
              (.branch (tNatEq rKind rC)
                (rrStepKind1Code rOutBase rOutLen rZero rSp rTop rArg1 rArg2 rAddr rTmp rC)
                (rrStepKind2Code rZero rSp rTop rKind rArg1 rArg2 rAddr rC))))))))))))))))
            st st' 68 ∧
          P' st' ∧ μ' st' < μ' st := by
      intro st hPst hHold
      set w := Nat.find hPst
      have hw_spec : ValidState st w := Nat.find_spec hPst
      have hμ_eq : μ' st = w := by dsimp only [μ']; rw [dite_eq_left hPst]
      rcases hw_spec with ⟨hFr, hZ, hNB, em, frames, hOL, hSp, hMemOut, hOutAt, hStkAt,
        hCoords, hRepEq, hWkEq⟩
      have hSp_pos : 0 < frames.length := by
        rw [holds_tNatLt hZ hSp] at hHold; exact hHold
      have hem_le : em.length ≤ pts.length := by
        have := congrArg List.length hRepEq
        rw [List.length_append] at this; omega
      cases frames with
      | nil => simp at hSp_pos
      | cons top rest =>
        set sp := rest.length
        set topAddr := stackBase + 3 * sp
        have hSp' : st.regs rSp = .inl (sp + 1) := by simpa [sp] using hSp
        rcases hStkAt with ⟨hTopAt, hRestAt⟩
        have hTopCoord : FrameCoordsLt top := hCoords top (by simp)
        have hRestCoords : ∀ f ∈ rest, FrameCoordsLt f := fun f hf' ↦ hCoords f (by simp [hf'])
        have hTopVals : ∃ kVal a1Val a2Val : ℕ,
            st.mem topAddr = .inl kVal ∧ st.mem (topAddr + 1) = .inl a1Val ∧
            st.mem (topAddr + 2) = .inl a2Val := by
          cases top with
          | visit t idx => rcases hTopAt with ⟨a0, a1, a2, _⟩; exact ⟨0, idx, 0, a0, a1, a2⟩
          | reportIds ids cur =>
            rcases hTopAt with ⟨a0, a1, a2, _⟩; exact ⟨1, cur, ids.length, a0, a1, a2⟩
          | pushChildren chs cur =>
            rcases hTopAt with ⟨a0, a1, a2, _⟩; exact ⟨2, cur, chs.length, a0, a1, a2⟩
        rcases hTopVals with ⟨kVal, a1Val, a2Val, hmT0, hmT1, hmT2⟩
        let b1 := st.set rC (.inl 1)
        let b2 := b1.set rTmp (.inl sp)
        let b3 := b2.set rC (.inl 3)
        let b4 := b3.set rTmp (.inl (3 * sp))
        let b5 := b4.set rTop (.inl topAddr)
        let b6 := b5.set rKind (.inl kVal)
        let b7 := b6.set rC (.inl 1)
        let b8 := b7.set rAddr (.inl (topAddr + 1))
        let b9 := b8.set rArg1 (.inl a1Val)
        let b10 := b9.set rC (.inl 2)
        let b11 := b10.set rAddr (.inl (topAddr + 2))
        let b12 := b11.set rArg2 (.inl a2Val)
        have eb1 := exec_rConstNat rC 1 st
        have hb1Sp : b1.regs rSp = .inl (sp + 1) := by
          dsimp [b1]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hSp']
        have eb2 : RExecWithin r (rNatSub rTmp rSp rC) b1 b2 1 := by
          simpa [b2] using exec_rNatSub hb1Sp (rdata_set_regs_self _ _ _)
        have eb3 := exec_rConstNat rC 3 b2
        have eb4 : RExecWithin r (rNatMul rTmp rC rTmp) b3 b4 1 :=
          exec_rNatMul (rdata_set_regs_self _ _ _)
            (by dsimp [b3]; rw [rdata_set_regs_of_not_mem (by simp) hTmpNot, rdata_set_regs_self])
        have eb5 : RExecWithin r (rNatAdd rTop rStackBase rTmp) b4 b5 1 :=
          exec_rNatAdd
            (by dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_not_mem (by simp) hStkNot]
                exact (hFr rStackBase hStkNotS).trans hStack)
            (rdata_set_regs_self _ _ _)
        have eb6 : RExecWithin r (rLoad rKind rTop) b5 b6 1 := by
          have hm : b5.mem topAddr = .inl kVal := hmT0
          simpa [b6, hm] using
            exec_rLoad (d := rKind) (a := rTop) (x := b5) (rdata_set_regs_self _ _ _)
        have eb7 := exec_rConstNat rC 1 b6
        have eb8 : RExecWithin r (rNatAdd rAddr rTop rC) b7 b8 1 :=
          exec_rNatAdd
            (by dsimp [b7, b6]
                repeat (first
                  | rw [rdata_set_regs_self]
                  | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
            (rdata_set_regs_self _ _ _)
        have eb9 : RExecWithin r (rLoad rArg1 rAddr) b8 b9 1 := by
          have hm : b8.mem (topAddr + 1) = .inl a1Val := hmT1
          simpa [b9, hm] using
            exec_rLoad (d := rArg1) (a := rAddr) (x := b8) (rdata_set_regs_self _ _ _)
        have eb10 := exec_rConstNat rC 2 b9
        have eb11 : RExecWithin r (rNatAdd rAddr rTop rC) b10 b11 1 :=
          exec_rNatAdd
            (by dsimp [b10, b9, b8, b7, b6]
                repeat (first
                  | rw [rdata_set_regs_self]
                  | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
            (rdata_set_regs_self _ _ _)
        have eb12 : RExecWithin r (rLoad rArg2 rAddr) b11 b12 1 := by
          have hm : b11.mem (topAddr + 2) = .inl a2Val := hmT2
          simpa [b12, hm] using
            exec_rLoad (d := rArg2) (a := rAddr) (x := b11) (rdata_set_regs_self _ _ _)
        have hb12Fr : ∀ reg, reg ∉ S → b12.regs reg = x.regs reg := fun reg hreg ↦ by
          dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hFr reg hreg]
            | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg])
        have hb12Zero : b12.regs rZero = .inl 0 := by
          dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hZ]
            | rw [rdata_set_regs_of_not_mem (by simp) hZNot])
        have hb12NB : b12.regs rNodesBase = .inl nodesBase := by
          dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hNB]
            | rw [rdata_set_regs_of_not_mem (by simp) hNBNot])
        have hb12OL : b12.regs rOutLen = .inl em.length := by
          dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hOL]
            | rw [rdata_set_regs_of_not_mem (by simp) hOLNot])
        have hb12Sp : b12.regs rSp = .inl (sp + 1) := by
          dsimp [b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1]
          repeat (first
            | rw [hSp']
            | rw [rdata_set_regs_of_not_mem (by simp) hSpNot])
        have hb12Top : b12.regs rTop = .inl topAddr := by
          dsimp [b12, b11, b10, b9, b8, b7, b6]
          repeat (first
            | rw [rdata_set_regs_self]
            | rw [rdata_set_regs_of_not_mem (by simp) hTopNot])
        have hb12Kind : b12.regs rKind = .inl kVal := by
          dsimp [b12, b11, b10, b9, b8, b7]
          repeat (first
            | rw [rdata_set_regs_self]
            | rw [rdata_set_regs_of_not_mem (by simp) hKindNot])
        have hb12Arg1 : b12.regs rArg1 = .inl a1Val := by
          dsimp [b12, b11, b10]
          repeat (first
            | rw [rdata_set_regs_self]
            | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
        have hb12Arg2 : b12.regs rArg2 = .inl a2Val := rdata_set_regs_self _ _ _
        have mkBody : ∀ {tail st' T}, RExecWithin r tail b12 st' T →
            RExecWithin r
              (.seq (rConstNat rC 1) (.seq (rNatSub rTmp rSp rC) (.seq (rConstNat rC 3)
              (.seq (rNatMul rTmp rC rTmp) (.seq (rNatAdd rTop rStackBase rTmp)
              (.seq (rLoad rKind rTop) (.seq (rConstNat rC 1) (.seq (rNatAdd rAddr rTop rC)
              (.seq (rLoad rArg1 rAddr) (.seq (rConstNat rC 2) (.seq (rNatAdd rAddr rTop rC)
              (.seq (rLoad rArg2 rAddr) tail)))))))))))) st st' (12 + T) := fun htail ↦
          (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq (eb8.seq (eb9.seq
            (eb10.seq (eb11.seq (eb12.seq htail)))))))))))).mono (by omega)
        cases top with
        | visit t idx =>
          rcases hTopAt with ⟨ht0, ht1, ht2, htMatch⟩
          have hk0 : kVal = 0 := Sum.inl.inj (hmT0.symm.trans ht0)
          have ha1 : a1Val = idx := Sum.inl.inj (hmT1.symm.trans ht1)
          subst hk0; subst ha1
          have hEq0 : (realRAMIS r).Holds (tNatEq rKind rZero) b12 :=
            (holds_tNatEq hb12Kind hb12Zero).mpr rfl
          have hFlatSt : FlatRRAt b12.mem nodesBase auxBase fl :=
            hFlatMem.agree hNodesLe hAuxLe fun a ha ↦ hMemOut a (Or.inl (by omega))
          have hBoxSt : BoxAt b12.mem boxBase B :=
            hBoxAt.agree hDisj2 fun a ha ↦ hMemOut a (Or.inl (by omega))
          obtain ⟨st', newF, ey, hy_fr, hy_mem, hy_sp, hy_stk, hy_co, hy_rep, hy_wk⟩ :=
            exec_rrStepKind0Code hK0Sub ((hb12Fr rBoxBase hBoxNotS).trans hBox) hb12NB hb12Sp
              hb12Top hb12Arg1 ht0 ht2 hBoxSt hFlatSt htMatch hTopCoord hAuxLe (by omega)
          have hnotK0 : ∀ {reg : Fin r}, reg ∉ S →
              reg ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo, rHi] :
                List (Fin r)) := fun hnot hm ↦ hnot (by
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp)
          have hZNotK0 : rZero ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo,
              rHi] : List (Fin r)) := fun hm ↦ hZNot (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp)
          have hNBNotK0 : rNodesBase ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo,
              rHi] : List (Fin r)) := fun hm ↦ hNBNot (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp)
          have hOLNotK0 : rOutLen ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo,
              rHi] : List (Fin r)) := fun hm ↦ hOLNot (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp)
          have hValid' : ValidState st' (rrStackWork B (newF ++ rest)) := by
            refine ⟨fun reg hreg ↦ (hy_fr reg (hnotK0 hreg)).trans (hb12Fr reg hreg),
              (hy_fr rZero hZNotK0).trans hb12Zero,
              (hy_fr rNodesBase hNBNotK0).trans hb12NB,
              em, newF ++ rest,
              (hy_fr rOutLen hOLNotK0).trans hb12OL,
              by rw [hy_sp, List.length_append, add_comm],
              fun a ha ↦ (hy_mem a (Or.inl (by omega))).trans (hMemOut a ha),
              fun i hi ↦ (hy_mem (outBase + i) (Or.inl (by omega))).trans (hOutAt i hi),
              ?_, fun f hf' ↦ (List.mem_append.mp hf').elim (hy_co f) (hRestCoords f), ?_, rfl⟩
            · have hRest' : RRStackAt st'.mem stackBase rrEnd fl rest :=
                hRestAt.agree (fun a ha ↦ hy_mem a (Or.inl (by omega)))
                  (fun a ha1 ha2 ↦ hy_mem a (Or.inl (by omega)))
              rcases hy_stk with rfl | ⟨f, rfl, hfAt⟩
              · exact hRest'
              · exact ⟨hfAt, hRest'⟩
            · rw [rrStackReport_append, hy_rep]
              simpa using hRepEq
          have hPst' : P' st' := ⟨_, hValid'⟩
          have hμ_lt : μ' st' < μ' st := by
            rw [hμ_eq]; dsimp only [μ']; rw [dite_eq_left hPst']
            have hle := Nat.find_min' hPst' hValid'
            have hwk_eq : rrStackWork B (newF ++ rest) + 1 = w := by
              rw [← hWkEq]
              simp only [rrStackWork_append, rrStackWork_cons, RRFrame.work_visit] at hy_wk ⊢
              omega
            omega
          exact ⟨st', (mkBody (Cslib.Program.ExecWithin.branch_pos hEq0 ey)).mono (by omega),
            hPst', hμ_lt⟩
        | reportIds ids cur =>
          rcases hTopAt with ⟨ht0, ht1, ht2, hle_ids, hids⟩
          have hk1 : kVal = 1 := Sum.inl.inj (hmT0.symm.trans ht0)
          have ha1 : a1Val = cur := Sum.inl.inj (hmT1.symm.trans ht1)
          have ha2 : a2Val = ids.length := Sum.inl.inj (hmT2.symm.trans ht2)
          rw [hk1] at hb12Kind; rw [ha1] at hb12Arg1; rw [ha2] at hb12Arg2
          have hNEq0 : ¬ (realRAMIS r).Holds (tNatEq rKind rZero) b12 := by
            rw [holds_tNatEq hb12Kind hb12Zero]; omega
          let b13 := b12.set rC (.inl 1)
          have eb13 := exec_rConstNat rC 1 b12
          have hb13Kind : b13.regs rKind = .inl 1 := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hKindNot, hb12Kind]
          have hEq1' : (realRAMIS r).Holds (tNatEq rKind rC) b13 :=
            (holds_tNatEq hb13Kind (rdata_set_regs_self _ _ _)).mpr rfl
          have hb13Fr : ∀ reg, reg ∉ S → b13.regs reg = x.regs reg := fun reg hreg ↦ by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]; exact hb12Fr reg hreg
          have hb13Zero : b13.regs rZero = .inl 0 := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hZNot, hb12Zero]
          have hb13NB : b13.regs rNodesBase = .inl nodesBase := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hNBNot, hb12NB]
          have hb13OL : b13.regs rOutLen = .inl em.length := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hOLNot, hb12OL]
          have hb13Sp : b13.regs rSp = .inl (sp + 1) := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hb12Sp]
          have hb13Top : b13.regs rTop = .inl topAddr := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hTopNot, hb12Top]
          have hb13Arg1 : b13.regs rArg1 = .inl cur := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hArg1Not, hb12Arg1]
          have hb13Arg2 : b13.regs rArg2 = .inl ids.length := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hArg2Not, hb12Arg2]
          obtain ⟨st', em1, newF, ey, hy_fr, hy_mem, hy_ol, hy_out, hy_sp, hy_stk, hy_co,
            hy_rep, hy_wk⟩ :=
            exec_rrStepKind1Code (d := d) (fl := fl) (B := B) hK1Sub
              ((hb13Fr rOutBase hOutNotS).trans hOut) hb13OL hb13Zero hb13Sp hb13Top hb13Arg1
              hb13Arg2 ⟨ht0, ht1, ht2, hle_ids, hids⟩ hDisj1 (by omega)
          have hnotK1 : ∀ {reg : Fin r}, reg ∉ S →
              reg ∉ ([rOutLen, rSp, rArg1, rArg2, rAddr, rTmp, rC] : List (Fin r)) :=
            fun hnot hm ↦ hnot (by
              simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hZNotK1 : rZero ∉ ([rOutLen, rSp, rArg1, rArg2, rAddr, rTmp, rC] : List (Fin r)) :=
            fun hm ↦ hZNot (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hNBNotK1 : rNodesBase ∉
              ([rOutLen, rSp, rArg1, rArg2, rAddr, rTmp, rC] : List (Fin r)) := fun hm ↦ hNBNot (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hRepNew : (em ++ em1) ++ rrStackReport B (newF ++ rest) = rep := by
            rw [rrStackReport_append, List.append_assoc, ← List.append_assoc em1, hy_rep]
            simpa using hRepEq
          have hem1_le : em.length + em1.length ≤ pts.length := by
            have := congrArg List.length hRepNew
            rw [List.length_append, List.length_append] at this; omega
          have hValid' : ValidState st' (rrStackWork B (newF ++ rest)) := by
            refine ⟨fun reg hreg ↦ (hy_fr reg (hnotK1 hreg)).trans (hb13Fr reg hreg),
              (hy_fr rZero hZNotK1).trans hb13Zero,
              (hy_fr rNodesBase hNBNotK1).trans hb13NB,
              em ++ em1, newF ++ rest,
              by rw [hy_ol, List.length_append],
              by rw [hy_sp, List.length_append, add_comm],
              fun a ha ↦ by
                rw [List.length_append] at ha
                have h1 : a < outBase + em.length ∨ outBase + em.length + em1.length ≤ a := by
                  rcases ha with hlt | ⟨hge, _⟩
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega)
                have h2 : a < topAddr ∨ topAddr + 3 ≤ a := Or.inl (by omega)
                exact (hy_mem a h1 h2).trans (hMemOut a (by
                  rcases ha with hlt | ⟨hge, hlt'⟩
                  · exact Or.inl hlt
                  · exact Or.inr ⟨by omega, hlt'⟩)),
              fun i hi ↦ by
                rw [List.length_append] at hi
                by_cases hlt : i < em.length
                · rw [List.getElem_append_left hlt]
                  exact (hy_mem (outBase + i) (Or.inl (by omega)) (Or.inl (by omega))).trans
                    (hOutAt i hlt)
                · rw [List.getElem_append_right (by omega)]
                  have hidx_eq : outBase + i = outBase + em.length + (i - em.length) := by omega
                  rw [hidx_eq]
                  exact hy_out (i - em.length) (by omega),
              ?_, fun f hf' ↦ (List.mem_append.mp hf').elim (hy_co f) (hRestCoords f), hRepNew, rfl⟩
            have hRest' : RRStackAt st'.mem stackBase rrEnd fl rest :=
              hRestAt.agree
                (fun a ha ↦ hy_mem a (Or.inl (by omega)) (Or.inl (by omega)))
                (fun a ha1 ha2 ↦ hy_mem a (Or.inr (by omega)) (Or.inl (by omega)))
            rcases hy_stk with rfl | ⟨f, rfl, hfAt⟩
            · exact hRest'
            · exact ⟨hfAt, hRest'⟩
          have hPst' : P' st' := ⟨_, hValid'⟩
          have hμ_lt : μ' st' < μ' st := by
            rw [hμ_eq]; dsimp only [μ']; rw [dite_eq_left hPst']
            have hle := Nat.find_min' hPst' hValid'
            have hwk_eq : rrStackWork B (newF ++ rest) + 1 = w := by
              rw [← hWkEq]
              simp only [rrStackWork_append, rrStackWork_cons, RRFrame.work_reportIds] at hy_wk ⊢
              omega
            omega
          exact ⟨st',
            (mkBody (Cslib.Program.ExecWithin.branch_neg hNEq0
              (eb13.seq (Cslib.Program.ExecWithin.branch_pos hEq1' ey)))).mono (by omega),
            hPst', hμ_lt⟩
        | pushChildren chs cur =>
          rcases hTopAt with ⟨ht0, ht1, ht2, hle_chs, hchs⟩
          have hk2 : kVal = 2 := Sum.inl.inj (hmT0.symm.trans ht0)
          have ha1 : a1Val = cur := Sum.inl.inj (hmT1.symm.trans ht1)
          have ha2 : a2Val = chs.length := Sum.inl.inj (hmT2.symm.trans ht2)
          rw [hk2] at hb12Kind; rw [ha1] at hb12Arg1; rw [ha2] at hb12Arg2
          have hNEq0 : ¬ (realRAMIS r).Holds (tNatEq rKind rZero) b12 := by
            rw [holds_tNatEq hb12Kind hb12Zero]; omega
          let b13 := b12.set rC (.inl 1)
          have eb13 := exec_rConstNat rC 1 b12
          have hb13Kind : b13.regs rKind = .inl 2 := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hKindNot, hb12Kind]
          have hNEq1' : ¬ (realRAMIS r).Holds (tNatEq rKind rC) b13 := by
            rw [holds_tNatEq hb13Kind (rdata_set_regs_self _ _ _)]; omega
          have hb13Fr : ∀ reg, reg ∉ S → b13.regs reg = x.regs reg := fun reg hreg ↦ by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]; exact hb12Fr reg hreg
          have hb13Zero : b13.regs rZero = .inl 0 := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hZNot, hb12Zero]
          have hb13NB : b13.regs rNodesBase = .inl nodesBase := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hNBNot, hb12NB]
          have hb13OL : b13.regs rOutLen = .inl em.length := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hOLNot, hb12OL]
          have hb13Sp : b13.regs rSp = .inl (sp + 1) := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hb12Sp]
          have hb13Top : b13.regs rTop = .inl topAddr := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hTopNot, hb12Top]
          have hb13Arg1 : b13.regs rArg1 = .inl cur := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hArg1Not, hb12Arg1]
          have hb13Arg2 : b13.regs rArg2 = .inl chs.length := by
            dsimp [b13]; rw [rdata_set_regs_of_not_mem (by simp) hArg2Not, hb12Arg2]
          obtain ⟨st', newF, ey, hy_fr, hy_mem, hy_sp, hy_stk, hy_co, hy_rep, hy_wk⟩ :=
            exec_rrStepKind2Code (d := d) (B := B) hK2Sub hb13Zero hb13Sp hb13Top hb13Arg1
              hb13Arg2 ⟨ht0, ht1, ht2, hle_chs, hchs⟩ hTopCoord (by omega)
          have hnotK2 : ∀ {reg : Fin r}, reg ∉ S →
              reg ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)) := fun hnot hm ↦ hnot (by
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hZNotK2 : rZero ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)) :=
            fun hm ↦ hZNot (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hNBNotK2 : rNodesBase ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)) :=
            fun hm ↦ hNBNot (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hOLNotK2 : rOutLen ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)) :=
            fun hm ↦ hOLNot (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          have hValid' : ValidState st' (rrStackWork B (newF ++ rest)) := by
            refine ⟨fun reg hreg ↦ (hy_fr reg (hnotK2 hreg)).trans (hb13Fr reg hreg),
              (hy_fr rZero hZNotK2).trans hb13Zero,
              (hy_fr rNodesBase hNBNotK2).trans hb13NB,
              em, newF ++ rest,
              (hy_fr rOutLen hOLNotK2).trans hb13OL,
              by rw [hy_sp, List.length_append, add_comm],
              fun a ha ↦ (hy_mem a (Or.inl (by omega))).trans (hMemOut a ha),
              fun i hi ↦ (hy_mem (outBase + i) (Or.inl (by omega))).trans (hOutAt i hi),
              ?_, fun f hf' ↦ (List.mem_append.mp hf').elim (hy_co f) (hRestCoords f), ?_, rfl⟩
            · have hRest' : RRStackAt st'.mem stackBase rrEnd fl rest :=
                hRestAt.agree (fun a ha ↦ hy_mem a (Or.inl (by omega)))
                  (fun a ha1 ha2 ↦ hy_mem a (Or.inl (by omega)))
              rcases hy_stk with rfl | ⟨f1, f2, rfl, hf2, hf1⟩
              · exact hRest'
              · refine ⟨?_, hf2, hRest'⟩
                simpa [topAddr, sp, List.length_cons, Nat.mul_add, Nat.add_assoc] using hf1
            · rw [rrStackReport_append, hy_rep]
              simpa using hRepEq
          have hPst' : P' st' := ⟨_, hValid'⟩
          have hμ_lt : μ' st' < μ' st := by
            rw [hμ_eq]; dsimp only [μ']; rw [dite_eq_left hPst']
            have hle := Nat.find_min' hPst' hValid'
            have hwk_eq : rrStackWork B (newF ++ rest) + 1 = w := by
              rw [← hWkEq]
              simp only [rrStackWork_append, rrStackWork_cons,
                RRFrame.work_pushChildren] at hy_wk ⊢
              omega
            omega
          exact ⟨st',
            (mkBody (Cslib.Program.ExecWithin.branch_neg hNEq0
              (eb13.seq (Cslib.Program.ExecWithin.branch_neg hNEq1' ey)))).mono (by omega),
            hPst', hμ_lt⟩
    obtain ⟨stFin, hloop, hPfin, hExit⟩ :=
      Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P' μ' hbody hPs17'
    rcases hPfin with ⟨_, hFrF, hZF, _, emF, frF, hOLF, hSpF, hMemF, hOutF, _, _, hRepF, _⟩
    have hfr_nil : frF = [] := by
      have hnotlt : ¬ 0 < frF.length := fun hlt ↦ hExit ((holds_tNatLt hZF hSpF).mpr hlt)
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hfr_nil
    have hem_eq : emF = rep := by simpa using hRepF
    subst hem_eq
    have hIterBound : μ' s17 ≤ 4 * (2 + 2 * b * h) ^ d + rep.length := by
      have h1 := rootT.iterCount_le B
      have h2 := rootT.visitCount_le B hRootWF le_rfl
      dsimp only [rep]
      omega
    have hex : RExecWithin r
        (rangeReportCode rRRBase rBoxBase rOutBase rStackBase rOutLen rZero rNodesBase rSp rTop
          rKind rArg1 rArg2 rAddr rTmp rC rMn rMx rLo rHi)
        x stFin
        (280 * (2 + 2 * b * h) ^ d + 70 * rep.length + 30) :=
      (mkRange hloop).mono (by omega)
    exact ⟨stFin, rep, hex, hFrF, hMemF, hOLF, hOutF, hrep_nodup, hrep_mem⟩

/-- **Lemma `lem:range-report`** (`main.tex:937-939`, Mehlhorn 1984 / Smid):
for every fixed dimension `d ≥ 1` and real constant `ε > 0`, there exist constants `C_space` and
`C_time` (depending only on `d` and `ε`) such that any finite point set `S ⊆ ℝ^d` of size `n`
admits a Real-RAM data structure of size `O_{d,ε}(n)` (`MemSupported`) answering any orthogonal
range reporting query `B` in `O_{d,ε}(n^ε + |B ∩ S|)` steps, returning `|B ∩ S|` and writing the
exact duplicate-free list of indices of `B ∩ S` to `[outBase, outBase + |B ∩ S|)`. -/
theorem lemma_range_report {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C_space C_time : ℕ),
      ∀ (S : Finset (Point d)),
        ∃ (prog : Cslib.GenericRAM.Program realRAM 19)
          (mem : ℕ → realRAM.Value)
          (pts : List (Point d))
          (boxBase outBase : ℕ),
          pts.length = S.card ∧
          pts.Nodup ∧
          (∀ p, p ∈ pts ↔ p ∈ S) ∧
          MemSupported mem (C_space * S.card + 2 * d + 20) ∧
          ∀ (B : Box d),
            let memQ : ℕ → realRAM.Value := fun addr ↦
              if h : boxBase ≤ addr ∧ addr < boxBase + 2 * d then
                let c := (addr - boxBase) / 2
                let o := (addr - boxBase) % 2
                if o = 0 then .inr (B ⟨c, by omega⟩).1 else .inr (B ⟨c, by omega⟩).2
              else mem addr
            ∃ (sf : Cslib.GenericRAM.State realRAM 19) (n' outLen : ℕ),
              n' + 1 ≤ C_time * (Nat.ceil ((S.card : ℝ) ^ ε) + (boxPoints S B).card + 1) ∧
              Cslib.GenericRAM.Runs () prog ⟨0, ⟨fun _ ↦ rZero, memQ⟩⟩ sf n' ∧
              Cslib.GenericRAM.step () prog sf = .halt (.inl outLen) ∧
              Cslib.GenericRAM.Executes () prog ⟨0, ⟨fun _ ↦ rZero, memQ⟩⟩
                (.inl outLen) (n' + 1) ∧
              outLen = (boxPoints S B).card ∧
              ∃ (reported : List ℕ),
                reported.length = outLen ∧
                reported.Nodup ∧
                (∀ i (hi : i < reported.length),
                  sf.data.mem (outBase + i) = .inl (reported[i]'hi)) ∧
                (∀ idx, idx ∈ reported ↔
                  ∃ h : idx < pts.length, pts[idx]'h ∈ boxPoints S B) := by
  classical
  let h := rrHeight d ε
  let C_space := 10 * (h + 2) ^ d + 1
  let C_time := 280 * (6 * h) ^ d + 100
  refine ⟨C_space, C_time, fun S ↦ ?_⟩
  let pts := S.toList
  have hpts_len : pts.length = S.card := Finset.length_toList S
  have hpts_nodup : pts.Nodup := Finset.nodup_toList S
  have hpts_mem : ∀ p, p ∈ pts ↔ p ∈ S := fun p ↦ Finset.mem_toList
  obtain ⟨mem, rrSize, hrr_le, hmem_out, hLayout⟩ :=
    exists_rrLayout hd pts ε 0 (fun _ ↦ rZero)
  let boxBase := rrSize
  let outBase := boxBase + 2 * d
  let stackBase := outBase + pts.length + 1
  have hSupp : MemSupported mem (C_space * S.card + 2 * d + 20) := by
    intro addr haddr
    have hmul_le : 10 * (rrHeight d ε + 2) ^ d * pts.length ≤ C_space * S.card := by
      rw [hpts_len]; dsimp [C_space, h]; nlinarith
    have hout : addr < 0 ∨ 0 + rrSize ≤ addr := Or.inr (by omega)
    exact hmem_out addr hout
  let code : RCode 19 :=
    .seq (rConstNat 0 0)
    (.seq (rConstNat 1 boxBase)
    (.seq (rConstNat 2 outBase)
    (.seq (rConstNat 3 stackBase)
      (rangeReportCode 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18))))
  refine ⟨compileRCode code 4, mem, pts, boxBase, outBase, hpts_len, hpts_nodup, hpts_mem,
    hSupp, fun B ↦ ?_⟩
  let memQ : ℕ → realRAM.Value := fun addr ↦
    if h : boxBase ≤ addr ∧ addr < boxBase + 2 * d then
      let c := (addr - boxBase) / 2
      let o := (addr - boxBase) % 2
      if o = 0 then .inr (B ⟨c, by omega⟩).1 else .inr (B ⟨c, by omega⟩).2
    else mem addr
  have hAgreeRR : ∀ a < rrSize, memQ a = mem a := fun a ha ↦ by
    dsimp only [memQ, boxBase]; rw [dite_eq_right (by omega)]
  have hLayoutQ : RRLayoutAt memQ 0 rrSize pts ε := by
    rcases hLayout with ⟨h3, ⟨hnil, h0⟩ |
      ⟨hne, rootIdx, nodesBase, auxBase, fl, rootT, h1, h2, h2', hnl, hal, hfl, hm, hwf, hp⟩⟩
    · exact ⟨by simpa using h3, Or.inl ⟨hnil, (hAgreeRR 0 (by omega)).trans h0⟩⟩
    · refine ⟨by simpa using h3, Or.inr ⟨hne, rootIdx, nodesBase, auxBase, fl, rootT,
        (hAgreeRR 0 (by omega)).trans h1,
        (hAgreeRR 1 (by omega)).trans h2,
        (hAgreeRR 2 (by omega)).trans h2',
        by simpa using hnl, by simpa using hal,
        hfl.agree (by simpa using hnl) (by simpa using hal) hAgreeRR, hm, hwf, hp⟩⟩
  have hBoxQ : BoxAt memQ boxBase B := fun c ↦ by
    have hc := c.isLt
    constructor
    · dsimp only [memQ]
      rw [dite_eq_left ⟨by omega, by omega⟩]
      have hsub : boxBase + 2 * c.val - boxBase = 2 * c.val := by omega
      have hdiv : 2 * c.val / 2 = c.val := by omega
      have hmod : 2 * c.val % 2 = 0 := by omega
      simp [hsub, hdiv, hmod]
    · dsimp only [memQ]
      rw [dite_eq_left ⟨by omega, by omega⟩]
      have hsub : boxBase + 2 * c.val + 1 - boxBase = 2 * c.val + 1 := by omega
      have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
      have hmod : (2 * c.val + 1) % 2 = 1 := by omega
      simp [hsub, hdiv, hmod]
  let x0 : RData 19 := ⟨fun _ ↦ rZero, memQ⟩
  let x1 := x0.set 0 (.inl 0)
  let x2 := x1.set 1 (.inl boxBase)
  let x3 := x2.set 2 (.inl outBase)
  let x4 := x3.set 3 (.inl stackBase)
  have e1 := exec_rConstNat (r := 19) 0 0 x0
  have e2 := exec_rConstNat (r := 19) 1 boxBase x1
  have e3 := exec_rConstNat (r := 19) 2 outBase x2
  have e4 := exec_rConstNat (r := 19) 3 stackBase x3
  have hDist19 :
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List (Fin 19)).Nodup :=
    by decide
  obtain ⟨y, reported, ey, _, _, hyOL, hyOut, hrep_nd, hrep_mem⟩ :=
    exec_rangeReportCode hDist19 (x := x4) (rrBase := 0) (boxBase := boxBase) (outBase := outBase)
      (stackBase := stackBase)
      (by dsimp [x4, x3, x2, x1]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (by dsimp [x4, x3, x2]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_self])
      (by dsimp [x4, x3]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self])
      (rdata_set_regs_self _ _ _)
      hLayoutQ hBoxQ (by dsimp [outBase, boxBase]; omega) (by dsimp [outBase]; omega)
      (by dsimp [stackBase]; omega)
  have hrep_card : reported.length = (boxPoints S B).card := by
    have hbij : reported.toFinset.card = (boxPoints S B).card := by
      refine Finset.card_bij (fun idx hidx ↦
        pts[idx]'(by
          have := (hrep_mem idx).mp (List.mem_toFinset.mp hidx)
          exact this.1)) ?_ ?_ ?_
      · intro idx hidx
        have h := (hrep_mem idx).mp (List.mem_toFinset.mp hidx)
        exact mem_boxPoints.mpr ⟨(hpts_mem _).mp (List.getElem_mem h.1), h.2⟩
      · intro i hi j hj hij
        have hi' := (hrep_mem i).mp (List.mem_toFinset.mp hi)
        have hj' := (hrep_mem j).mp (List.mem_toFinset.mp hj)
        have hinj := List.nodup_iff_injective_getElem.mp hpts_nodup
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hi'.1⟩) (a₂ := ⟨j, hj'.1⟩) hij)
      · intro p hp
        rcases mem_boxPoints.mp hp with ⟨hpS, hpB⟩
        rcases List.getElem_of_mem ((hpts_mem p).mpr hpS) with ⟨idx, hidx, rfl⟩
        exact ⟨idx, List.mem_toFinset.mpr ((hrep_mem idx).mpr ⟨hidx, hpB⟩), rfl⟩
    rw [← List.toFinset_card_of_nodup hrep_nd, hbij]
  have hStepBound :
      4 + (280 * (2 + 2 * rrBranch pts.length h * h) ^ d + 70 * reported.length + 30) + 1 ≤
        C_time * (Nat.ceil ((S.card : ℝ) ^ ε) + (boxPoints S B).card + 1) := by
    set b := rrBranch pts.length h
    have hh : 1 ≤ h := rrHeight_pos d ε
    have hb : 2 ≤ b := rrBranch_ge_two pts.length h
    have hbase : 2 + 2 * b * h ≤ 3 * b * h := by nlinarith
    have hpow1 : (2 + 2 * b * h) ^ d ≤ (3 * h) ^ d * b ^ d := by
      calc (2 + 2 * b * h) ^ d ≤ (3 * b * h) ^ d := Nat.pow_le_pow_left hbase d
        _ = (3 * h * b) ^ d := by ring_nf
        _ = (3 * h) ^ d * b ^ d := Nat.mul_pow (3 * h) b d
    have hbd : b ^ d ≤ 2 ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) + 1) := by
      by_cases h0 : S.card = 0
      · have hb2 : b = 2 := by
          have hlen0 : pts.length = 0 := by omega
          simpa [b, hlen0] using rrBranch_zero hh
        rw [hb2]; nlinarith [Nat.one_le_pow d 2 (by omega)]
      · have hpos : 1 ≤ pts.length := by omega
        have hr := rrBranch_pow_le (d := d) hε hpos
        have hr' : (b : ℝ) ^ d ≤ (2 : ℝ) ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) : ℝ) := by
          calc (b : ℝ) ^ d ≤ (2 : ℝ) ^ d * (pts.length : ℝ) ^ ε := hr
            _ = (2 : ℝ) ^ d * (S.card : ℝ) ^ ε := by rw [hpts_len]
            _ ≤ (2 : ℝ) ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) : ℝ) := by
                gcongr; exact Nat.le_ceil _
        have hnat : b ^ d ≤ 2 ^ d * Nat.ceil ((S.card : ℝ) ^ ε) := by exact_mod_cast hr'
        nlinarith [Nat.one_le_pow d 2 (by omega)]
    have hpow2 : (2 + 2 * b * h) ^ d ≤ (6 * h) ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) + 1) := by
      calc (2 + 2 * b * h) ^ d ≤ (3 * h) ^ d * b ^ d := hpow1
        _ ≤ (3 * h) ^ d * (2 ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) + 1)) :=
            Nat.mul_le_mul_left _ hbd
        _ = ((3 * h) ^ d * 2 ^ d) * (Nat.ceil ((S.card : ℝ) ^ ε) + 1) := by ring
        _ = (6 * h) ^ d * (Nat.ceil ((S.card : ℝ) ^ ε) + 1) := by
            rw [← Nat.mul_pow]; ring_nf
    dsimp only [C_time]
    rw [hrep_card]
    nlinarith [Nat.one_le_pow d (6 * h) (by omega)]
  have hexAll : RExecWithin 19 code x0 y
      (4 + (280 * (2 + 2 * rrBranch pts.length h * h) ^ d + 70 * reported.length + 30)) :=
    (e1.seq (e2.seq (e3.seq (e4.seq ey)))).mono (by dsimp only [h]; omega)
  obtain ⟨n', hn', hruns, hhalt, hexec⟩ := hexAll.toGenericRAM_state 4
  rw [hyOL] at hhalt hexec
  refine ⟨⟨code.size, y⟩, n', reported.length, by omega, hruns, hhalt, hexec, hrep_card,
    reported, rfl, hrep_nd, hyOut, fun idx ↦ ?_⟩
  rw [hrep_mem]
  constructor
  · rintro ⟨hlt, hB⟩; exact ⟨hlt, mem_boxPoints.mpr ⟨(hpts_mem _).mp (List.getElem_mem hlt), hB⟩⟩
  · rintro ⟨hlt, hbp⟩; exact ⟨hlt, (mem_boxPoints.mp hbp).2⟩

end Papers.arxiv_2502_17600
