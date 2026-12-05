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

public import Papers.arxiv_2502_17600.RangeReportingLayout

import Mathlib.Tactic.Tauto

/-!
# Orthogonal Range Reporting: Step-Subroutine Verification (`arXiv:2502.17600`, Section 4)

This module verifies the three `O(1)`-step Real-RAM subroutines (`exec_rrStepKind0Code`,
`exec_rrStepKind1Code`, `exec_rrStepKind2Code`) executed inside the single `while` loop of
`rangeReportCode`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- Exact specification for one Kind-0 iteration (`≤ 48` steps). -/
theorem exec_rrStepKind0Code {r d : ℕ}
    {rBoxBase rNodesBase rSp rTop rKind rArg1 rArg2 rAddr rTmp rC rMn rMx rLo rHi : Fin r}
    (hDistinct : ([rBoxBase, rNodesBase, rSp, rTop, rKind, rArg1, rArg2, rAddr, rTmp, rC,
      rMn, rMx, rLo, rHi] : List (Fin r)).Nodup)
    {x : RData r} {boxBase nodesBase auxBase rrEnd sp topAddr idx : ℕ}
    {fl : FlatRR} {B : Box d} {t : RTree d}
    (hBoxReg : x.regs rBoxBase = .inl boxBase)
    (hNodesReg : x.regs rNodesBase = .inl nodesBase)
    (hSpReg : x.regs rSp = .inl (sp + 1))
    (hTopReg : x.regs rTop = .inl topAddr)
    (hArg1Reg : x.regs rArg1 = .inl idx)
    (hTop0 : x.mem topAddr = .inl 0)
    (hTop2 : x.mem (topAddr + 2) = .inl 0)
    (hBoxMem : BoxAt x.mem boxBase B)
    (hFlatMem : FlatRRAt x.mem nodesBase auxBase fl)
    (hMatch : FlatMatches fl idx t)
    (hAllLt : AllCoordsLt t)
    (hAuxLe : auxBase + fl.aux.length ≤ rrEnd)
    (hDisj : rrEnd ≤ topAddr) :
    ∃ (y : RData r) (newFrames : List (RRFrame d)),
      RExecWithin r
        (rrStepKind0Code rBoxBase rNodesBase rSp rTop rKind rArg1 rArg2 rAddr rTmp rC
          rMn rMx rLo rHi)
        x y 48 ∧
      (∀ reg, reg ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo, rHi] :
        List (Fin r)) → y.regs reg = x.regs reg) ∧
      (∀ a, a < topAddr ∨ topAddr + 3 ≤ a → y.mem a = x.mem a) ∧
      y.regs rSp = .inl (sp + newFrames.length) ∧
      (newFrames = [] ∨ ∃ f, newFrames = [f] ∧ RRFrameAt y.mem rrEnd fl topAddr f) ∧
      (∀ f ∈ newFrames, FrameCoordsLt f) ∧
      rrStackReport B newFrames = t.report B ∧
      rrStackWork B newFrames + 1 = t.iterCount B := by
  have hPartSub : ([rTop, rAddr, rArg1, rArg2, rTmp, rC] : List (Fin r)).Nodup :=
    nodup_of_map_getElem hDistinct (n := 14) (by simp) ([3, 7, 5, 6, 8, 9] : List (Fin 14))
      (by decide)
  have hBoxNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hNodesNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hSpNot := nodup_not_mem_erase_idx hDistinct ⟨2, by simp⟩ rfl
  have hTopNot := nodup_not_mem_erase_idx hDistinct ⟨3, by simp⟩ rfl
  have hKindNot := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hArg1Not := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hArg2Not := nodup_not_mem_erase_idx hDistinct ⟨6, by simp⟩ rfl
  have hAddrNot := nodup_not_mem_erase_idx hDistinct ⟨7, by simp⟩ rfl
  have hTmpNot := nodup_not_mem_erase_idx hDistinct ⟨8, by simp⟩ rfl
  have hCNot := nodup_not_mem_erase_idx hDistinct ⟨9, by simp⟩ rfl
  have hMnNot := nodup_not_mem_erase_idx hDistinct ⟨10, by simp⟩ rfl
  have hMxNot := nodup_not_mem_erase_idx hDistinct ⟨11, by simp⟩ rfl
  have hLoNot := nodup_not_mem_erase_idx hDistinct ⟨12, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hBoxNot hNodesNot hSpNot hTopNot hKindNot hArg1Not hArg2Not
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hAddrNot hTmpNot hCNot hMnNot hMxNot hLoNot
  let S : List (Fin r) := [rSp, rKind, rArg1, rArg2, rAddr, rTmp, rC, rMn, rMx, rLo, rHi]
  cases t with
  | node c mn mx pts ch assoc? =>
    rw [AllCoordsLt_node] at hAllLt
    rcases hAllLt with ⟨hCoordLt, hAllCh, hAllA⟩
    rw [FlatMatches_node] at hMatch
    rcases hMatch with ⟨hidx, hco, hmn, hmx, hdeg, hch_le, hch_m, hassoc⟩
    set nd := fl.nodes[idx]'hidx
    rcases hFlatMem.1 idx hidx with ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩
    set cFin : Fin d := ⟨c, hCoordLt⟩
    set lo := (B cFin).1
    set hi := (B cFin).2
    let s1 := x.set rC (.inl 8)
    let s2 := s1.set rTmp (.inl (8 * idx))
    let s3 := s2.set rAddr (.inl (nodesBase + 8 * idx))
    let s4 := s3.set rKind (.inl c)
    let s5 := s4.set rC (.inl 1)
    let s6 := s5.set rTmp (.inl (nodesBase + 8 * idx + 1))
    let s7 := s6.set rMn (.inr mn)
    let s8 := s7.set rC (.inl 2)
    let s9 := s8.set rTmp (.inl (nodesBase + 8 * idx + 2))
    let s10 := s9.set rMx (.inr mx)
    let s11 := s10.set rTmp (.inl (2 * c))
    let s12 := s11.set rTmp (.inl (boxBase + 2 * c))
    let s13 := s12.set rLo (.inr lo)
    let s14 := s13.set rC (.inl 1)
    let s15 := s14.set rTmp (.inl (boxBase + 2 * c + 1))
    let s16 := s15.set rHi (.inr hi)
    have e1 := exec_rConstNat rC 8 x
    have e2 : RExecWithin r (rNatMul rTmp rC rArg1) s1 s2 1 :=
      exec_rNatMul (rdata_set_regs_self _ _ _)
        (by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hArg1Not, hArg1Reg])
    have e3 : RExecWithin r (rNatAdd rAddr rNodesBase rTmp) s2 s3 1 :=
      exec_rNatAdd
        (by dsimp [s2, s1]; repeat rw [rdata_set_regs_of_not_mem (by simp) hNodesNot]
            exact hNodesReg)
        (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin r (rLoad rKind rAddr) s3 s4 1 := by
      have hm : s3.mem (nodesBase + 8 * idx) = .inl c := by rw [← hco]; exact hm0
      simpa [s4, hm] using
        exec_rLoad (d := rKind) (a := rAddr) (x := s3) (rdata_set_regs_self _ _ _)
    have e5 := exec_rConstNat rC 1 s4
    have e6 : RExecWithin r (rNatAdd rTmp rAddr rC) s5 s6 1 :=
      exec_rNatAdd
        (by dsimp [s5, s4]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot]))
        (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin r (rLoad rMn rTmp) s6 s7 1 := by
      have hm : s6.mem (nodesBase + 8 * idx + 1) = .inr mn := by rw [← hmn]; exact hm1
      simpa [s7, hm] using exec_rLoad (d := rMn) (a := rTmp) (x := s6) (rdata_set_regs_self _ _ _)
    have e8 := exec_rConstNat rC 2 s7
    have e9 : RExecWithin r (rNatAdd rTmp rAddr rC) s8 s9 1 :=
      exec_rNatAdd
        (by dsimp [s8, s7, s6, s5, s4]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot]))
        (rdata_set_regs_self _ _ _)
    have e10 : RExecWithin r (rLoad rMx rTmp) s9 s10 1 := by
      have hm : s9.mem (nodesBase + 8 * idx + 2) = .inr mx := by rw [← hmx]; exact hm2
      simpa [s10, hm] using
        exec_rLoad (d := rMx) (a := rTmp) (x := s9) (rdata_set_regs_self _ _ _)
    have e11 : RExecWithin r (rNatMul rTmp rC rKind) s10 s11 1 :=
      exec_rNatMul
        (by dsimp [s10, s9]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hCNot]))
        (by dsimp [s10, s9, s8, s7, s6, s5]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hKindNot]))
    have e12 : RExecWithin r (rNatAdd rTmp rBoxBase rTmp) s11 s12 1 :=
      exec_rNatAdd
        (by dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat rw [rdata_set_regs_of_not_mem (by simp) hBoxNot]
            exact hBoxReg)
        (rdata_set_regs_self _ _ _)
    have e13 : RExecWithin r (rLoad rLo rTmp) s12 s13 1 := by
      have hm : s12.mem (boxBase + 2 * c) = .inr lo := (hBoxMem cFin).1
      simpa [s13, hm] using
        exec_rLoad (d := rLo) (a := rTmp) (x := s12) (rdata_set_regs_self _ _ _)
    have e14 := exec_rConstNat rC 1 s13
    have e15 : RExecWithin r (rNatAdd rTmp rTmp rC) s14 s15 1 :=
      exec_rNatAdd
        (by dsimp [s14, s13]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hTmpNot]))
        (rdata_set_regs_self _ _ _)
    have e16 : RExecWithin r (rLoad rHi rTmp) s15 s16 1 := by
      have hm : s15.mem (boxBase + 2 * c + 1) = .inr hi := (hBoxMem cFin).2
      simpa [s16, hm] using
        exec_rLoad (d := rHi) (a := rTmp) (x := s15) (rdata_set_regs_self _ _ _)
    have hs16Mem : s16.mem = x.mem := rfl
    have hs16Fr : ∀ reg, reg ∉ S → s16.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat first | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg]
    have hs16Sp : s16.regs rSp = .inl (sp + 1) := by
      dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hSpNot]
      exact hSpReg
    have hs16Top : s16.regs rTop = .inl topAddr := by
      dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat rw [rdata_set_regs_of_not_mem (by simp) hTopNot]
      exact hTopReg
    have hs16Addr : s16.regs rAddr = .inl (nodesBase + 8 * idx) := by
      dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot])
    have hs16C : s16.regs rC = .inl 1 := by
      dsimp [s16, s15]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp) hCNot])
    have hs16Mn : s16.regs rMn = .inr mn := by
      dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp) hMnNot])
    have hs16Mx : s16.regs rMx = .inr mx := by
      dsimp [s16, s15, s14, s13, s12, s11]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp) hMxNot])
    have hs16Lo : s16.regs rLo = .inr lo := by
      dsimp [s16, s15, s14]
      repeat (first
        | rw [rdata_set_regs_self]
        | rw [rdata_set_regs_of_not_mem (by simp) hLoNot])
    have hs16Hi : s16.regs rHi = .inr hi := rdata_set_regs_self _ _ _
    have mkComb : ∀ {tail y T}, RExecWithin r tail s16 y T →
        RExecWithin r
          (.seq (rConstNat rC 8) (.seq (rNatMul rTmp rC rArg1) (.seq (rNatAdd rAddr rNodesBase rTmp)
          (.seq (rLoad rKind rAddr) (.seq (rConstNat rC 1) (.seq (rNatAdd rTmp rAddr rC)
          (.seq (rLoad rMn rTmp) (.seq (rConstNat rC 2) (.seq (rNatAdd rTmp rAddr rC)
          (.seq (rLoad rMx rTmp) (.seq (rNatMul rTmp rC rKind) (.seq (rNatAdd rTmp rBoxBase rTmp)
          (.seq (rLoad rLo rTmp) (.seq (rConstNat rC 1) (.seq (rNatAdd rTmp rTmp rC)
          (.seq (rLoad rHi rTmp) tail)))))))))))))))) x y (16 + T) := fun htail ↦
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
        (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq htail)))))))))))))))).mono (by omega)
    have hPartialExec : ¬(mx < lo ∨ hi < mn) → ¬(lo ≤ mn ∧ mx ≤ hi) →
        ∃ y : RData r,
          RExecWithin r (rrSetPartialCode rTop rAddr rArg1 rArg2 rTmp rC) s16 y 14 ∧
          (∀ reg, reg ∉ S → y.regs reg = x.regs reg) ∧
          (∀ a, a < topAddr ∨ topAddr + 3 ≤ a → y.mem a = x.mem a) ∧
          y.regs rSp = .inl (sp + 1) ∧
          RRFrameAt y.mem rrEnd fl topAddr (.pushChildren ch (auxBase + nd.chOff)) ∧
          rrStackReport B [.pushChildren ch (auxBase + nd.chOff)] =
            (RTree.node c mn mx pts ch assoc?).report B ∧
          rrStackWork B [.pushChildren ch (auxBase + nd.chOff)] + 1 =
            (RTree.node c mn mx pts ch assoc?).iterCount B := fun hndisj hncont ↦ by
      obtain ⟨y, ey, hy_fr, hy_mem, hy0, hy1, hy2⟩ :=
        exec_rrSetPartialCode (deg := ch.length) hPartSub hs16Top hs16Addr
          (by rw [hs16Mem, ← hdeg]; exact hm3) (by rw [hs16Mem]; exact hm4)
      have hnot4 : ∀ {reg : Fin r}, reg ∉ S → reg ∉ ([rArg1, rArg2, rTmp, rC] : List (Fin r)) :=
        fun hnot hm ↦ hnot (by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl <;> simp)
      have hSpNot4 : rSp ∉ ([rArg1, rArg2, rTmp, rC] : List (Fin r)) := fun hm ↦ hSpNot (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp)
      refine ⟨y, ey, fun reg hreg ↦ (hy_fr reg (hnot4 hreg)).trans (hs16Fr reg hreg),
        hy_mem, (hy_fr rSp hSpNot4).trans hs16Sp, ?_, ?_, ?_⟩
      · refine ⟨hy0, hy1, hy2, by omega, fun i hi ↦ ?_⟩
        refine ⟨fl.aux[nd.chOff + i]'(by omega), ?_, hch_m i hi⟩
        rw [hy_mem (auxBase + nd.chOff + i) (Or.inl (by omega)), hs16Mem, add_assoc]
        exact hFlatMem.2 (nd.chOff + i) (by omega)
      · rw [RTree.report_node, dite_eq_left hCoordLt]
        dsimp only
        rw [ite_eq_right hndisj, ite_eq_right hncont]
        simp only [rrStackReport_cons, rrStackReport_nil, List.append_nil,
          RRFrame.report_pushChildren]
      · rw [RTree.iterCount_node, dite_eq_left hCoordLt]
        dsimp only
        rw [ite_eq_right hndisj, ite_eq_right hncont]
        simp only [rrStackWork_cons, rrStackWork_nil, add_zero, RRFrame.work_pushChildren]
        omega
    by_cases h1 : mx < lo
    · have hH1 : (realRAMIS r).Holds (tRealLt rMx rLo) s16 := (holds_tRealLt hs16Mx hs16Lo).mpr h1
      let y := s16.set rSp (.inl sp)
      have ePop : RExecWithin r (rNatSub rSp rSp rC) s16 y 1 := by
        simpa [y] using exec_rNatSub hs16Sp hs16C
      refine ⟨y, [], (mkComb (Cslib.Program.ExecWithin.branch_pos hH1 ePop)).mono (by omega),
        fun reg hreg ↦ by
          dsimp [y]; rw [rdata_set_regs_of_not_mem (by simp) hreg]; exact hs16Fr reg hreg,
        fun _ _ ↦ rfl, rdata_set_regs_self _ _ _, Or.inl rfl, fun _ h ↦ by simp at h, ?_, ?_⟩
      · rw [RTree.report_node, dite_eq_left hCoordLt]; dsimp only
        rw [ite_eq_left (Or.inl h1), rrStackReport_nil]
      · rw [RTree.iterCount_node, dite_eq_left hCoordLt]; dsimp only
        rw [ite_eq_left (Or.inl h1), rrStackWork_nil]
    · have hNH1 : ¬ (realRAMIS r).Holds (tRealLt rMx rLo) s16 := by
        rw [holds_tRealLt hs16Mx hs16Lo]; exact h1
      by_cases h2 : hi < mn
      · have hH2 : (realRAMIS r).Holds (tRealLt rHi rMn) s16 :=
          (holds_tRealLt hs16Hi hs16Mn).mpr h2
        let y := s16.set rSp (.inl sp)
        have ePop : RExecWithin r (rNatSub rSp rSp rC) s16 y 1 := by
          simpa [y] using exec_rNatSub hs16Sp hs16C
        refine ⟨y, [],
          (mkComb (Cslib.Program.ExecWithin.branch_neg hNH1
            (Cslib.Program.ExecWithin.branch_pos hH2 ePop))).mono (by omega),
          fun reg hreg ↦ by
            dsimp [y]; rw [rdata_set_regs_of_not_mem (by simp) hreg]; exact hs16Fr reg hreg,
          fun _ _ ↦ rfl, rdata_set_regs_self _ _ _, Or.inl rfl, fun _ h ↦ by simp at h, ?_, ?_⟩
        · rw [RTree.report_node, dite_eq_left hCoordLt]; dsimp only
          rw [ite_eq_left (Or.inr h2), rrStackReport_nil]
        · rw [RTree.iterCount_node, dite_eq_left hCoordLt]; dsimp only
          rw [ite_eq_left (Or.inr h2), rrStackWork_nil]
      · have hNH2 : ¬ (realRAMIS r).Holds (tRealLt rHi rMn) s16 := by
          rw [holds_tRealLt hs16Hi hs16Mn]; exact h2
        have hndisj : ¬(mx < lo ∨ hi < mn) := by tauto
        by_cases h3 : lo ≤ mn
        · have hH3 : (realRAMIS r).Holds (tRealLe rLo rMn) s16 :=
            (holds_tRealLe hs16Lo hs16Mn).mpr h3
          by_cases h4 : mx ≤ hi
          · have hH4 : (realRAMIS r).Holds (tRealLe rMx rHi) s16 :=
              (holds_tRealLe hs16Mx hs16Hi).mpr h4
            have hcont : lo ≤ mn ∧ mx ≤ hi := ⟨h3, h4⟩
            let c1 := s16.set rC (.inl 5)
            let c2 := c1.set rTmp (.inl (nodesBase + 8 * idx + 5))
            let c3 := c2.set rKind (.inl (if nd.isLast then 1 else 0))
            let c4 := c3.set rC (.inl 6)
            let c5 := c4.set rTmp (.inl (nodesBase + 8 * idx + 6))
            let c6 := c5.set rArg1 (.inl (if nd.isLast then auxBase + nd.aux1 else nd.aux1))
            let c7 := c6.set rC (.inl 1)
            have ec1 := exec_rConstNat rC 5 s16
            have ec2 : RExecWithin r (rNatAdd rTmp rAddr rC) c1 c2 1 :=
              exec_rNatAdd
                (by dsimp [c1]; rw [rdata_set_regs_of_not_mem (by simp) hAddrNot, hs16Addr])
                (rdata_set_regs_self _ _ _)
            have ec3 : RExecWithin r (rLoad rKind rTmp) c2 c3 1 := by
              have hm : c2.mem (nodesBase + 8 * idx + 5) = .inl (if nd.isLast then 1 else 0) := hm5
              simpa [c3, hm] using
                exec_rLoad (d := rKind) (a := rTmp) (x := c2) (rdata_set_regs_self _ _ _)
            have ec4 := exec_rConstNat rC 6 c3
            have ec5 : RExecWithin r (rNatAdd rTmp rAddr rC) c4 c5 1 :=
              exec_rNatAdd
                (by dsimp [c4, c3, c2, c1]
                    repeat (first
                      | rw [hs16Addr]
                      | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot]))
                (rdata_set_regs_self _ _ _)
            have ec6 : RExecWithin r (rLoad rArg1 rTmp) c5 c6 1 := by
              have hm : c5.mem (nodesBase + 8 * idx + 6) =
                  .inl (if nd.isLast then auxBase + nd.aux1 else nd.aux1) := hm6
              simpa [c6, hm] using
                exec_rLoad (d := rArg1) (a := rTmp) (x := c5) (rdata_set_regs_self _ _ _)
            have ec7 : RExecWithin r (rConstNat rC 1) c6 c7 1 := exec_rConstNat rC 1 c6
            have hc7Kind : c7.regs rKind = .inl (if nd.isLast then 1 else 0) := by
              dsimp [c7, c6, c5, c4]
              repeat (first
                | rw [rdata_set_regs_self]
                | rw [rdata_set_regs_of_not_mem (by simp) hKindNot])
            have hc7Top : c7.regs rTop = .inl topAddr := by
              dsimp [c7, c6, c5, c4, c3, c2, c1]
              repeat (first
                | rw [hs16Top]
                | rw [rdata_set_regs_of_not_mem (by simp) hTopNot])
            have hc7Sp : c7.regs rSp = .inl (sp + 1) := by
              dsimp [c7, c6, c5, c4, c3, c2, c1]
              repeat (first
                | rw [hs16Sp]
                | rw [rdata_set_regs_of_not_mem (by simp) hSpNot])
            have hc7Addr : c7.regs rAddr = .inl (nodesBase + 8 * idx) := by
              dsimp [c7, c6, c5, c4, c3, c2, c1]
              repeat (first
                | rw [hs16Addr]
                | rw [rdata_set_regs_of_not_mem (by simp) hAddrNot])
            have hc7Arg1 : c7.regs rArg1 =
                .inl (if nd.isLast then auxBase + nd.aux1 else nd.aux1) := by
              dsimp [c7]; rw [rdata_set_regs_of_not_mem (by simp) hArg1Not, rdata_set_regs_self]
            have hc7C : c7.regs rC = .inl 1 := rdata_set_regs_self _ _ _
            have hc7Mem : ∀ a, c7.mem a = x.mem a := fun _ ↦ rfl
            have hc7Fr : ∀ reg, reg ∉ S → c7.regs reg = x.regs reg := fun reg hreg ↦ by
              dsimp [c7, c6, c5, c4, c3, c2, c1]
              repeat (first
                | rw [hs16Fr reg hreg]
                | rw [rdata_set_regs_of_not_mem (by simp [S]) hreg])
            clear_value c7
            cases assoc? with
            | none =>
              rcases hassoc with ⟨hlast, hlen_pts, haux_le, hids⟩
              change nd.aux1 + pts.length ≤ fl.aux.length at haux_le
              have hc7Kind1 : c7.regs rKind = .inl 1 := by simpa [nd, hlast] using hc7Kind
              have hc7Arg1' : c7.regs rArg1 = .inl (auxBase + nd.aux1) := by
                simpa [nd, hlast] using hc7Arg1
              have hEqL : (realRAMIS r).Holds (tNatEq rKind rC) c7 :=
                (holds_tNatEq hc7Kind1 hc7C).mpr rfl
              let d1 := c7.set rC (.inl 7)
              let d2 := d1.set rTmp (.inl (nodesBase + 8 * idx + 7))
              let d3 := d2.set rArg2 (.inl pts.length)
              let d4 := d3.set rC (.inl 1)
              let d5 := d4.write topAddr (.inl 1)
              let d6 := d5.set rTmp (.inl (topAddr + 1))
              let d7 := d6.write (topAddr + 1) (.inl (auxBase + nd.aux1))
              let d8 := d7.set rC (.inl 2)
              let d9 := d8.set rTmp (.inl (topAddr + 2))
              let d10 := d9.write (topAddr + 2) (.inl pts.length)
              have ed1 := exec_rConstNat rC 7 c7
              have ed2 : RExecWithin r (rNatAdd rTmp rAddr rC) d1 d2 1 :=
                exec_rNatAdd
                  (by dsimp [d1]; rw [rdata_set_regs_of_not_mem (by simp) hAddrNot, hc7Addr])
                  (rdata_set_regs_self _ _ _)
              have ed3 : RExecWithin r (rLoad rArg2 rTmp) d2 d3 1 := by
                have hm : d2.mem (nodesBase + 8 * idx + 7) = .inl pts.length := by
                  dsimp [d2, d1]; rw [hc7Mem, ← hlen_pts]; exact hm7
                simpa [d3, hm] using
                  exec_rLoad (d := rArg2) (a := rTmp) (x := d2) (rdata_set_regs_self _ _ _)
              have ed4 := exec_rConstNat rC 1 d3
              have hd4Top : d4.regs rTop = .inl topAddr := by
                dsimp [d4, d3, d2, d1]
                repeat (first
                  | rw [hc7Top]
                  | rw [rdata_set_regs_of_not_mem (by simp) hTopNot])
              have ed5 : RExecWithin r (rStore rTop rC) d4 d5 1 := by
                simpa [d5, d4] using exec_rStore (a := rTop) (s := rC) (x := d4) hd4Top
              have ed6 : RExecWithin r (rNatAdd rTmp rTop rC) d5 d6 1 :=
                exec_rNatAdd (by rw [rdata_write_regs]; exact hd4Top)
                  (by rw [rdata_write_regs]; exact rdata_set_regs_self _ _ _)
              have ed7 : RExecWithin r (rStore rTmp rArg1) d6 d7 1 := by
                have harg : d6.regs rArg1 = .inl (auxBase + nd.aux1) := by
                  dsimp [d6, d5, d4, d3, d2, d1]
                  repeat (first
                    | rw [hc7Arg1']
                    | rw [rdata_write_regs]
                    | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
                simpa [d7, harg] using
                  exec_rStore (a := rTmp) (s := rArg1) (x := d6) (rdata_set_regs_self _ _ _)
              have ed8 := exec_rConstNat rC 2 d7
              have ed9 : RExecWithin r (rNatAdd rTmp rTop rC) d8 d9 1 :=
                exec_rNatAdd
                  (by dsimp [d8, d7, d6, d5]
                      repeat (first
                        | rw [hd4Top]
                        | rw [rdata_write_regs]
                        | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
                  (rdata_set_regs_self _ _ _)
              have ed10 : RExecWithin r (rStore rTmp rArg2) d9 d10 1 := by
                have harg : d9.regs rArg2 = .inl pts.length := by
                  dsimp [d9, d8, d7, d6, d5, d4]
                  repeat (first
                    | rw [rdata_set_regs_self]
                    | rw [rdata_write_regs]
                    | rw [rdata_set_regs_of_not_mem (by simp) hArg2Not])
                simpa [d10, harg] using
                  exec_rStore (a := rTmp) (s := rArg2) (x := d9) (rdata_set_regs_self _ _ _)
              have hd10Sp : d10.regs rSp = .inl (sp + 1) := by
                dsimp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]
                repeat (first
                  | rw [hc7Sp]
                  | rw [rdata_write_regs]
                  | rw [rdata_set_regs_of_not_mem (by simp) hSpNot])
              have hd10MemOut : ∀ a, a < topAddr ∨ topAddr + 3 ≤ a → d10.mem a = x.mem a := by
                intro a ha
                dsimp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]
                repeat (first
                  | rw [hc7Mem]
                  | rw [rdata_set_mem]
                  | rw [rdata_write_mem_of_ne _ (by omega)])
              refine ⟨d10, [.reportIds (pts.map Prod.snd) (auxBase + nd.aux1)],
                (mkComb (Cslib.Program.ExecWithin.branch_neg hNH1
                  (Cslib.Program.ExecWithin.branch_neg hNH2
                    (Cslib.Program.ExecWithin.branch_pos hH3
                      (Cslib.Program.ExecWithin.branch_pos hH4
                        (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq
                          (Cslib.Program.ExecWithin.branch_pos hEqL
                            (ed1.seq (ed2.seq (ed3.seq (ed4.seq (ed5.seq (ed6.seq (ed7.seq
                              (ed8.seq (ed9.seq ed10)))))))))))))))))))))).mono (by omega),
                fun reg hreg ↦ by
                  dsimp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1]
                  repeat (first
                    | rw [hc7Fr reg hreg]
                    | rw [rdata_write_regs]
                    | rw [rdata_set_regs_of_not_mem (by simp) hreg]),
                hd10MemOut, by simpa using hd10Sp, Or.inr ⟨_, rfl, ?_⟩,
                fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; trivial, ?_, ?_⟩
              · refine ⟨by dsimp [d10, d9, d8, d7, d6, d5]
                           rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
                             rdata_write_mem_of_ne _ (by omega), rdata_set_mem,
                             rdata_write_mem_self],
                  by dsimp [d10, d9, d8, d7]
                     rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
                       rdata_write_mem_self],
                  by rw [List.length_map]
                     exact rdata_write_mem_self d9 (topAddr + 2) (.inl pts.length),
                  by simp only [List.length_map]; omega, fun i hi ↦ ?_⟩
                simp only [List.length_map] at hi
                rw [hd10MemOut (auxBase + nd.aux1 + i) (Or.inl (by omega)), add_assoc,
                  hFlatMem.2 (nd.aux1 + i) (by omega), hids i hi, List.getElem_map]
              · rw [RTree.report_node, dite_eq_left hCoordLt]
                dsimp only
                rw [ite_eq_right hndisj, ite_eq_left hcont]
                simp only [rrStackReport_cons, rrStackReport_nil, List.append_nil,
                  RRFrame.report_reportIds]
              · rw [RTree.iterCount_node, dite_eq_left hCoordLt]
                dsimp only
                rw [ite_eq_right hndisj, ite_eq_left hcont]
                simp only [rrStackWork_cons, rrStackWork_nil, add_zero, RRFrame.work_reportIds,
                  List.length_map]
                omega
            | some ta =>
              rcases hassoc with ⟨hlast, hta⟩
              have hc7Kind0 : c7.regs rKind = .inl 0 := by simpa [nd, hlast] using hc7Kind
              have hc7Arg1' : c7.regs rArg1 = .inl nd.aux1 := by simpa [nd, hlast] using hc7Arg1
              have hNEqL : ¬ (realRAMIS r).Holds (tNatEq rKind rC) c7 := by
                rw [holds_tNatEq hc7Kind0 hc7C]; omega
              let d1 := c7.set rTmp (.inl (topAddr + 1))
              let d2 := d1.write (topAddr + 1) (.inl nd.aux1)
              have ed1 : RExecWithin r (rNatAdd rTmp rTop rC) c7 d1 1 :=
                exec_rNatAdd hc7Top hc7C
              have ed2 : RExecWithin r (rStore rTmp rArg1) d1 d2 1 := by
                have harg : d1.regs rArg1 = .inl nd.aux1 := by
                  dsimp [d1]; rw [rdata_set_regs_of_not_mem (by simp) hArg1Not, hc7Arg1']
                simpa [d2, harg] using
                  exec_rStore (a := rTmp) (s := rArg1) (x := d1) (rdata_set_regs_self _ _ _)
              have hd2Sp : d2.regs rSp = .inl (sp + 1) := by
                dsimp [d2, d1]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hc7Sp]
              have hd2MemOut : ∀ a, a < topAddr ∨ topAddr + 3 ≤ a → d2.mem a = x.mem a := by
                intro a ha
                dsimp [d2, d1]
                repeat (first
                  | rw [hc7Mem]
                  | rw [rdata_set_mem]
                  | rw [rdata_write_mem_of_ne _ (by omega)])
              refine ⟨d2, [.visit ta nd.aux1],
                (mkComb (Cslib.Program.ExecWithin.branch_neg hNH1
                  (Cslib.Program.ExecWithin.branch_neg hNH2
                    (Cslib.Program.ExecWithin.branch_pos hH3
                      (Cslib.Program.ExecWithin.branch_pos hH4
                        (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq
                          (Cslib.Program.ExecWithin.branch_neg hNEqL
                            (ed1.seq ed2)))))))))))))).mono (by omega),
                fun reg hreg ↦ by
                  dsimp [d2, d1]
                  repeat (first
                    | rw [hc7Fr reg hreg]
                    | rw [rdata_set_regs_of_not_mem (by simp) hreg]),
                hd2MemOut, by simpa using hd2Sp, Or.inr ⟨_, rfl, ?_⟩,
                fun f hf ↦ by
                  simp only [List.mem_singleton] at hf; subst hf; exact hAllA ta rfl, ?_, ?_⟩
              · exact ⟨by dsimp [d2, d1]; rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem,
                    hc7Mem]; exact hTop0,
                  rdata_write_mem_self _ _ _,
                  by dsimp [d2, d1]; rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem,
                    hc7Mem]; exact hTop2, hta⟩
              · rw [RTree.report_node, dite_eq_left hCoordLt]
                dsimp only
                rw [ite_eq_right hndisj, ite_eq_left hcont]
                simp only [rrStackReport_cons, rrStackReport_nil, List.append_nil,
                  RRFrame.report_visit]
              · rw [RTree.iterCount_node, dite_eq_left hCoordLt]
                dsimp only
                rw [ite_eq_right hndisj, ite_eq_left hcont]
                simp only [rrStackWork_cons, rrStackWork_nil, add_zero, RRFrame.work_visit]
                omega
          · have hNH4 : ¬ (realRAMIS r).Holds (tRealLe rMx rHi) s16 := by
              rw [holds_tRealLe hs16Mx hs16Hi]; exact h4
            obtain ⟨y, ey, hy_fr, hy_mem, hy_sp, hy_f, hy_rep, hy_wk⟩ :=
              hPartialExec hndisj (fun h ↦ h4 h.2)
            exact ⟨y, [.pushChildren ch (auxBase + nd.chOff)],
              (mkComb (Cslib.Program.ExecWithin.branch_neg hNH1
                (Cslib.Program.ExecWithin.branch_neg hNH2
                  (Cslib.Program.ExecWithin.branch_pos hH3
                    (Cslib.Program.ExecWithin.branch_neg hNH4 ey))))).mono (by omega),
              hy_fr, hy_mem, by simpa using hy_sp, Or.inr ⟨_, rfl, hy_f⟩,
              fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; exact hAllCh,
              hy_rep, hy_wk⟩
        · have hNH3 : ¬ (realRAMIS r).Holds (tRealLe rLo rMn) s16 := by
            rw [holds_tRealLe hs16Lo hs16Mn]; exact h3
          obtain ⟨y, ey, hy_fr, hy_mem, hy_sp, hy_f, hy_rep, hy_wk⟩ :=
            hPartialExec hndisj (fun h ↦ h3 h.1)
          exact ⟨y, [.pushChildren ch (auxBase + nd.chOff)],
            (mkComb (Cslib.Program.ExecWithin.branch_neg hNH1
              (Cslib.Program.ExecWithin.branch_neg hNH2
                (Cslib.Program.ExecWithin.branch_neg hNH3 ey)))).mono (by omega),
            hy_fr, hy_mem, by simpa using hy_sp, Or.inr ⟨_, rfl, hy_f⟩,
            fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; exact hAllCh,
            hy_rep, hy_wk⟩

/-- Exact specification for one Kind-1 iteration (`≤ 16` steps). -/
theorem exec_rrStepKind1Code {r d : ℕ}
    {rOutBase rOutLen rZero rSp rTop rArg1 rArg2 rAddr rTmp rC : Fin r}
    (hDistinct : ([rOutBase, rOutLen, rZero, rSp, rTop, rArg1, rArg2, rAddr, rTmp, rC] :
      List (Fin r)).Nodup)
    {x : RData r} {outBase outLen sp topAddr curAddr auxEnd : ℕ}
    {fl : FlatRR} {B : Box d} {ids : List ℕ}
    (hOutBase : x.regs rOutBase = .inl outBase)
    (hOutLen : x.regs rOutLen = .inl outLen)
    (hZero : x.regs rZero = .inl 0)
    (hSp : x.regs rSp = .inl (sp + 1))
    (hTop : x.regs rTop = .inl topAddr)
    (hArg1 : x.regs rArg1 = .inl curAddr)
    (hArg2 : x.regs rArg2 = .inl ids.length)
    (hFrame : RRFrameAt (d := d) x.mem auxEnd fl topAddr (.reportIds ids curAddr))
    (hAuxLe : auxEnd ≤ outBase)
    (hOutLt : outBase + outLen < topAddr) :
    ∃ (y : RData r) (emitted : List ℕ) (newFrames : List (RRFrame d)),
      RExecWithin r
        (rrStepKind1Code rOutBase rOutLen rZero rSp rTop rArg1 rArg2 rAddr rTmp rC) x y 16 ∧
      (∀ reg, reg ∉ ([rOutLen, rSp, rArg1, rArg2, rAddr, rTmp, rC] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, (a < outBase + outLen ∨ outBase + outLen + emitted.length ≤ a) →
        (a < topAddr ∨ topAddr + 3 ≤ a) → y.mem a = x.mem a) ∧
      y.regs rOutLen = .inl (outLen + emitted.length) ∧
      (∀ i (hi : i < emitted.length), y.mem (outBase + outLen + i) = .inl (emitted[i]'hi)) ∧
      y.regs rSp = .inl (sp + newFrames.length) ∧
      (newFrames = [] ∨ ∃ f, newFrames = [f] ∧ RRFrameAt y.mem auxEnd fl topAddr f) ∧
      (∀ f ∈ newFrames, FrameCoordsLt f) ∧
      emitted ++ rrStackReport B newFrames = RRFrame.report B (.reportIds ids curAddr) ∧
      rrStackWork B newFrames + 1 = RRFrame.work B (.reportIds ids curAddr) := by
  have hOBNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hOLNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hSpNot := nodup_not_mem_erase_idx hDistinct ⟨3, by simp⟩ rfl
  have hTopNot := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hArg1Not := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hArg2Not := nodup_not_mem_erase_idx hDistinct ⟨6, by simp⟩ rfl
  have hTmpNot := nodup_not_mem_erase_idx hDistinct ⟨8, by simp⟩ rfl
  have hCNot := nodup_not_mem_erase_idx hDistinct ⟨9, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hOBNot hOLNot hSpNot hTopNot hArg1Not hArg2Not hTmpNot hCNot
  rcases hFrame with ⟨ht0, ht1, ht2, hle, hids⟩
  cases ids with
  | nil =>
    have hEq0 : (realRAMIS r).Holds (tNatEq rArg2 rZero) x :=
      (holds_tNatEq hArg2 hZero).mpr rfl
    let s1 := x.set rC (.inl 1)
    let s2 := s1.set rSp (.inl sp)
    have e1 := exec_rConstNat rC 1 x
    have hs1Sp : s1.regs rSp = .inl (sp + 1) := by
      dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hSp]
    have e2 : RExecWithin r (rNatSub rSp rSp rC) s1 s2 1 := by
      simpa [s2] using exec_rNatSub hs1Sp (rdata_set_regs_self _ _ _)
    refine ⟨s2, [], [],
      (Cslib.Program.ExecWithin.branch_pos hEq0 (e1.seq e2)).mono (by omega),
      fun reg hreg ↦ by
        dsimp [s2, s1]
        repeat first | rw [rdata_set_regs_of_not_mem (by simp) hreg],
      fun _ _ _ ↦ rfl,
      by dsimp [s2, s1]
         repeat first | exact hOutLen | rw [rdata_set_regs_of_not_mem (by simp) hOLNot],
      fun i hi ↦ by simp at hi, rdata_set_regs_self _ _ _, Or.inl rfl, fun _ h ↦ by simp at h,
      rfl, by simp⟩
  | cons pid rest =>
    have hNEq0 : ¬ (realRAMIS r).Holds (tNatEq rArg2 rZero) x := by
      rw [holds_tNatEq hArg2 hZero]; simp
    let s1 := x.set rTmp (.inl pid)
    let s2 := s1.set rAddr (.inl (outBase + outLen))
    let s3 := s2.write (outBase + outLen) (.inl pid)
    let s4 := s3.set rC (.inl 1)
    let s5 := s4.set rOutLen (.inl (outLen + 1))
    let s6 := s5.set rArg1 (.inl (curAddr + 1))
    let s7 := s6.set rArg2 (.inl rest.length)
    let s8 := s7.set rAddr (.inl (topAddr + 1))
    let s9 := s8.write (topAddr + 1) (.inl (curAddr + 1))
    let s10 := s9.set rC (.inl 2)
    let s11 := s10.set rAddr (.inl (topAddr + 2))
    let s12 := s11.write (topAddr + 2) (.inl rest.length)
    have e1 : RExecWithin r (rLoad rTmp rArg1) x s1 1 := by
      have hm : x.mem curAddr = .inl pid := by
        have h0 := hids 0 (by simp)
        simp only [add_zero, List.getElem_cons_zero] at h0
        exact h0
      simpa [s1, hm] using exec_rLoad (d := rTmp) (a := rArg1) hArg1
    have e2 : RExecWithin r (rNatAdd rAddr rOutBase rOutLen) s1 s2 1 :=
      exec_rNatAdd (by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hOBNot, hOutBase])
        (by dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hOLNot, hOutLen])
    have e3 : RExecWithin r (rStore rAddr rTmp) s2 s3 1 := by
      have htmp : s2.regs rTmp = .inl pid := by
        dsimp [s2]; rw [rdata_set_regs_of_not_mem (by simp) hTmpNot, rdata_set_regs_self]
      simpa [s3, htmp] using
        exec_rStore (a := rAddr) (s := rTmp) (x := s2) (rdata_set_regs_self _ _ _)
    have e4 := exec_rConstNat rC 1 s3
    have e5 : RExecWithin r (rNatAdd rOutLen rOutLen rC) s4 s5 1 :=
      exec_rNatAdd
        (by dsimp [s4, s3, s2, s1]
            repeat (first
              | rw [hOutLen]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hOLNot]))
        (rdata_set_regs_self _ _ _)
    have e6 : RExecWithin r (rNatAdd rArg1 rArg1 rC) s5 s6 1 :=
      exec_rNatAdd
        (by dsimp [s5, s4, s3, s2, s1]
            repeat (first
              | rw [hArg1]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not]))
        (by dsimp [s5]; rw [rdata_set_regs_of_not_mem (by simp) hCNot, rdata_set_regs_self])
    have e7 : RExecWithin r (rNatSub rArg2 rArg2 rC) s6 s7 1 := by
      have ha2 : s6.regs rArg2 = .inl (rest.length + 1) := by
        dsimp [s6, s5, s4, s3, s2, s1]
        repeat (first
          | rw [hArg2]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg2Not])
        rfl
      have hc1 : s6.regs rC = .inl 1 := by
        dsimp [s6, s5]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_set_regs_of_not_mem (by simp) hCNot])
      simpa [s7] using exec_rNatSub ha2 hc1
    have e8 : RExecWithin r (rNatAdd rAddr rTop rC) s7 s8 1 :=
      exec_rNatAdd
        (by dsimp [s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (by dsimp [s7, s6, s5]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hCNot]))
    have e9 : RExecWithin r (rStore rAddr rArg1) s8 s9 1 := by
      have ha1 : s8.regs rArg1 = .inl (curAddr + 1) := by
        dsimp [s8, s7]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
      simpa [s9, ha1] using
        exec_rStore (a := rAddr) (s := rArg1) (x := s8) (rdata_set_regs_self _ _ _)
    have e10 := exec_rConstNat rC 2 s9
    have e11 : RExecWithin r (rNatAdd rAddr rTop rC) s10 s11 1 :=
      exec_rNatAdd
        (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (rdata_set_regs_self _ _ _)
    have e12 : RExecWithin r (rStore rAddr rArg2) s11 s12 1 := by
      have ha2 : s11.regs rArg2 = .inl rest.length := by
        dsimp [s11, s10, s9, s8]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg2Not])
      simpa [s12, ha2] using
        exec_rStore (a := rAddr) (s := rArg2) (x := s11) (rdata_set_regs_self _ _ _)
    have hs12Mem : ∀ a, a ≠ outBase + outLen → (a < topAddr ∨ topAddr + 3 ≤ a) →
        s12.mem a = x.mem a := fun a ha1 ha2 ↦ by
      dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
      rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
        rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_set_mem,
        rdata_set_mem, rdata_set_mem, rdata_write_mem_of_ne _ ha1, rdata_set_mem, rdata_set_mem]
    refine ⟨s12, [pid], [.reportIds rest (curAddr + 1)],
      (Cslib.Program.ExecWithin.branch_neg hNEq0
        (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
          (e11.seq e12)))))))))))).mono (by omega),
      fun reg hreg ↦ by
        dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat first | rw [rdata_write_regs] | rw [rdata_set_regs_of_not_mem (by simp) hreg],
      fun a ha1 ha2 ↦ hs12Mem a (by simp only [List.length_singleton] at ha1; omega) ha2,
      by dsimp [s12, s11, s10, s9, s8, s7, s6]
         repeat (first
           | rw [rdata_set_regs_self]
           | rw [rdata_write_regs]
           | rw [rdata_set_regs_of_not_mem (by simp) hOLNot]),
      fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
        rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
          rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_set_mem,
          rdata_set_mem, rdata_set_mem, rdata_write_mem_self],
      by dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
         repeat (first
           | rw [hSp]
           | rw [rdata_write_regs]
           | rw [rdata_set_regs_of_not_mem (by simp) hSpNot]),
      Or.inr ⟨_, rfl, ?_⟩,
      fun f hf ↦ by simp only [List.mem_singleton] at hf; subst hf; trivial,
      by simp,
      by simp; omega⟩
    refine ⟨by dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
               rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
                 rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem, rdata_set_mem,
                 rdata_set_mem, rdata_set_mem, rdata_write_mem_of_ne _ (by omega)]; exact ht0,
      by dsimp [s12, s11, s10, s9]
         rw [rdata_write_mem_of_ne _ (by omega), rdata_set_mem, rdata_set_mem,
           rdata_write_mem_self],
      rdata_write_mem_self _ _ _, by simp only [List.length_cons] at hle; omega, fun i hi ↦ ?_⟩
    have hlt_aux : curAddr + 1 + i < auxEnd := by simp only [List.length_cons] at hle; omega
    rw [hs12Mem (curAddr + 1 + i) (by omega) (Or.inl (by omega))]
    have := hids (i + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Exact specification for one Kind-2 iteration (`≤ 24` steps). -/
theorem exec_rrStepKind2Code {r d : ℕ}
    {rZero rSp rTop rKind rArg1 rArg2 rAddr rC : Fin r}
    (hDistinct : ([rZero, rSp, rTop, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)).Nodup)
    {x : RData r} {sp topAddr curAddr auxEnd : ℕ}
    {fl : FlatRR} {B : Box d} {chs : List (RTree d)}
    (hZero : x.regs rZero = .inl 0)
    (hSp : x.regs rSp = .inl (sp + 1))
    (hTop : x.regs rTop = .inl topAddr)
    (hArg1 : x.regs rArg1 = .inl curAddr)
    (hArg2 : x.regs rArg2 = .inl chs.length)
    (hFrame : RRFrameAt (d := d) x.mem auxEnd fl topAddr (.pushChildren chs curAddr))
    (hAllCh : ∀ u ∈ chs, AllCoordsLt u)
    (hAuxLe : auxEnd ≤ topAddr) :
    ∃ (y : RData r) (newFrames : List (RRFrame d)),
      RExecWithin r (rrStepKind2Code rZero rSp rTop rKind rArg1 rArg2 rAddr rC) x y 24 ∧
      (∀ reg, reg ∉ ([rSp, rKind, rArg1, rArg2, rAddr, rC] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < topAddr ∨ topAddr + 6 ≤ a → y.mem a = x.mem a) ∧
      y.regs rSp = .inl (sp + newFrames.length) ∧
      (newFrames = [] ∨
       ∃ f1 f2, newFrames = [f1, f2] ∧
         RRFrameAt y.mem auxEnd fl topAddr f2 ∧
         RRFrameAt y.mem auxEnd fl (topAddr + 3) f1) ∧
      (∀ f ∈ newFrames, FrameCoordsLt f) ∧
      rrStackReport B newFrames = RRFrame.report B (.pushChildren chs curAddr) ∧
      rrStackWork B newFrames + 1 = RRFrame.work B (.pushChildren chs curAddr) := by
  have hZNot := nodup_not_mem_erase_idx hDistinct ⟨0, by simp⟩ rfl
  have hSpNot := nodup_not_mem_erase_idx hDistinct ⟨1, by simp⟩ rfl
  have hTopNot := nodup_not_mem_erase_idx hDistinct ⟨2, by simp⟩ rfl
  have hKindNot := nodup_not_mem_erase_idx hDistinct ⟨3, by simp⟩ rfl
  have hArg1Not := nodup_not_mem_erase_idx hDistinct ⟨4, by simp⟩ rfl
  have hArg2Not := nodup_not_mem_erase_idx hDistinct ⟨5, by simp⟩ rfl
  have hCNot := nodup_not_mem_erase_idx hDistinct ⟨7, by simp⟩ rfl
  simp only [List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getElem_cons_zero,
    List.getElem_cons_succ] at hZNot hSpNot hTopNot hKindNot hArg1Not hArg2Not hCNot
  rcases hFrame with ⟨ht0, ht1, ht2, hle, hchs⟩
  cases chs with
  | nil =>
    have hEq0 : (realRAMIS r).Holds (tNatEq rArg2 rZero) x :=
      (holds_tNatEq hArg2 hZero).mpr rfl
    let s1 := x.set rC (.inl 1)
    let s2 := s1.set rSp (.inl sp)
    have e1 := exec_rConstNat rC 1 x
    have hs1Sp : s1.regs rSp = .inl (sp + 1) := by
      dsimp [s1]; rw [rdata_set_regs_of_not_mem (by simp) hSpNot, hSp]
    have e2 : RExecWithin r (rNatSub rSp rSp rC) s1 s2 1 := by
      simpa [s2] using exec_rNatSub hs1Sp (rdata_set_regs_self _ _ _)
    refine ⟨s2, [], (Cslib.Program.ExecWithin.branch_pos hEq0 (e1.seq e2)).mono (by omega),
      fun reg hreg ↦ by
        dsimp [s2, s1]
        repeat rw [rdata_set_regs_of_not_mem (by simp) hreg],
      fun _ _ ↦ rfl, rdata_set_regs_self _ _ _, Or.inl rfl, fun _ h ↦ by simp at h, rfl,
      by simp⟩
  | cons u rest =>
    have hNEq0 : ¬ (realRAMIS r).Holds (tNatEq rArg2 rZero) x := by
      rw [holds_tNatEq hArg2 hZero]; simp
    rcases hchs 0 (by simp) with ⟨uIdx, huMem, huMatch⟩
    have huMem' : x.mem curAddr = .inl uIdx := by simpa using huMem
    let s1 := x.set rKind (.inl uIdx)
    let s2 := s1.set rC (.inl 1)
    let s3 := s2.set rArg1 (.inl (curAddr + 1))
    let s4 := s3.set rArg2 (.inl rest.length)
    let s5 := s4.set rAddr (.inl (topAddr + 1))
    let s6 := s5.write (topAddr + 1) (.inl (curAddr + 1))
    let s7 := s6.set rC (.inl 2)
    let s8 := s7.set rAddr (.inl (topAddr + 2))
    let s9 := s8.write (topAddr + 2) (.inl rest.length)
    let s10 := s9.set rC (.inl 3)
    let s11 := s10.set rAddr (.inl (topAddr + 3))
    let s12 := s11.write (topAddr + 3) (.inl 0)
    let s13 := s12.set rC (.inl 4)
    let s14 := s13.set rAddr (.inl (topAddr + 4))
    let s15 := s14.write (topAddr + 4) (.inl uIdx)
    let s16 := s15.set rC (.inl 5)
    let s17 := s16.set rAddr (.inl (topAddr + 5))
    let s18 := s17.write (topAddr + 5) (.inl 0)
    let s19 := s18.set rC (.inl 1)
    let s20 := s19.set rSp (.inl (sp + 2))
    have e1 : RExecWithin r (rLoad rKind rArg1) x s1 1 := by
      simpa [s1, huMem'] using exec_rLoad (d := rKind) (a := rArg1) hArg1
    have e2 := exec_rConstNat rC 1 s1
    have e3 : RExecWithin r (rNatAdd rArg1 rArg1 rC) s2 s3 1 :=
      exec_rNatAdd
        (by dsimp [s2, s1]
            repeat first | exact hArg1 | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
        (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin r (rNatSub rArg2 rArg2 rC) s3 s4 1 := by
      have ha2 : s3.regs rArg2 = .inl (rest.length + 1) := by
        dsimp [s3, s2, s1]
        repeat first | exact hArg2 | rw [rdata_set_regs_of_not_mem (by simp) hArg2Not]
      have hs3C : s3.regs rC = .inl 1 := by
        dsimp [s3]; rw [rdata_set_regs_of_not_mem (by simp) hCNot, rdata_set_regs_self]
      simpa [s4] using exec_rNatSub ha2 hs3C
    have e5 : RExecWithin r (rNatAdd rAddr rTop rC) s4 s5 1 :=
      exec_rNatAdd
        (by dsimp [s4, s3, s2, s1]
            repeat first | exact hTop | rw [rdata_set_regs_of_not_mem (by simp) hTopNot])
        (by dsimp [s4, s3]
            repeat (first
              | rw [rdata_set_regs_self]
              | rw [rdata_set_regs_of_not_mem (by simp) hCNot]))
    have e6 : RExecWithin r (rStore rAddr rArg1) s5 s6 1 := by
      have ha1 : s5.regs rArg1 = .inl (curAddr + 1) := by
        dsimp [s5, s4]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg1Not])
      simpa [s6, ha1] using
        exec_rStore (a := rAddr) (s := rArg1) (x := s5) (rdata_set_regs_self _ _ _)
    have e7 := exec_rConstNat rC 2 s6
    have e8 : RExecWithin r (rNatAdd rAddr rTop rC) s7 s8 1 :=
      exec_rNatAdd
        (by dsimp [s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (rdata_set_regs_self _ _ _)
    have e9 : RExecWithin r (rStore rAddr rArg2) s8 s9 1 := by
      have ha2 : s8.regs rArg2 = .inl rest.length := by
        dsimp [s8, s7, s6, s5]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hArg2Not])
      simpa [s9, ha2] using
        exec_rStore (a := rAddr) (s := rArg2) (x := s8) (rdata_set_regs_self _ _ _)
    have e10 := exec_rConstNat rC 3 s9
    have e11 : RExecWithin r (rNatAdd rAddr rTop rC) s10 s11 1 :=
      exec_rNatAdd
        (by dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (rdata_set_regs_self _ _ _)
    have e12 : RExecWithin r (rStore rAddr rZero) s11 s12 1 := by
      have hz : s11.regs rZero = .inl 0 := by
        dsimp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first
          | rw [hZero]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hZNot])
      simpa [s12, hz] using
        exec_rStore (a := rAddr) (s := rZero) (x := s11) (rdata_set_regs_self _ _ _)
    have e13 := exec_rConstNat rC 4 s12
    have e14 : RExecWithin r (rNatAdd rAddr rTop rC) s13 s14 1 :=
      exec_rNatAdd
        (by dsimp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (rdata_set_regs_self _ _ _)
    have e15 : RExecWithin r (rStore rAddr rKind) s14 s15 1 := by
      have hk : s14.regs rKind = .inl uIdx := by
        dsimp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
        repeat (first
          | rw [rdata_set_regs_self]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hKindNot])
      simpa [s15, hk] using
        exec_rStore (a := rAddr) (s := rKind) (x := s14) (rdata_set_regs_self _ _ _)
    have e16 := exec_rConstNat rC 5 s15
    have e17 : RExecWithin r (rNatAdd rAddr rTop rC) s16 s17 1 :=
      exec_rNatAdd
        (by dsimp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
            repeat (first
              | rw [hTop]
              | rw [rdata_write_regs]
              | rw [rdata_set_regs_of_not_mem (by simp) hTopNot]))
        (rdata_set_regs_self _ _ _)
    have e18 : RExecWithin r (rStore rAddr rZero) s17 s18 1 := by
      have hz : s17.regs rZero = .inl 0 := by
        dsimp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
        repeat (first
          | rw [hZero]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hZNot])
      simpa [s18, hz] using
        exec_rStore (a := rAddr) (s := rZero) (x := s17) (rdata_set_regs_self _ _ _)
    have e19 := exec_rConstNat rC 1 s18
    have e20 : RExecWithin r (rNatAdd rSp rSp rC) s19 s20 1 := by
      have hsp : s19.regs rSp = .inl (sp + 1) := by
        dsimp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3,
          s2, s1]
        repeat (first
          | rw [hSp]
          | rw [rdata_write_regs]
          | rw [rdata_set_regs_of_not_mem (by simp) hSpNot])
      simpa [s20] using exec_rNatAdd hsp (rdata_set_regs_self _ _ _)
    have hs20Mem : ∀ a, a < topAddr ∨ topAddr + 6 ≤ a → s20.mem a = x.mem a := fun a ha ↦ by
      dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2,
        s1]
      repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
    refine ⟨s20, [.visit u uIdx, .pushChildren rest (curAddr + 1)],
      (Cslib.Program.ExecWithin.branch_neg hNEq0
        (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
          (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq
            e20)))))))))))))))))))).mono (by omega),
      fun reg hreg ↦ by
        dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3,
          s2, s1]
        repeat first | rw [rdata_write_regs] | rw [rdata_set_regs_of_not_mem (by simp) hreg],
      hs20Mem, rdata_set_regs_self _ _ _, Or.inr ⟨_, _, rfl, ?_, ?_⟩,
      fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact hAllCh u (by simp)
        · exact fun v hv ↦ hAllCh v (by simp [hv]),
      by simp,
      by simp; omega⟩
    · refine ⟨by dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6]
                 repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
                 exact ht0,
        by dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6]
           repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
           exact rdata_write_mem_self _ _ _,
        by dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9]
           repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
           exact rdata_write_mem_self _ _ _,
        by simp only [List.length_cons] at hle; omega, fun i hi ↦ ?_⟩
      rcases hchs (i + 1) (by simp; omega) with ⟨idx', hmem', hm'⟩
      have hlt_aux : curAddr + 1 + i < auxEnd := by simp only [List.length_cons] at hle; omega
      refine ⟨idx', ?_, hm'⟩
      rw [hs20Mem (curAddr + 1 + i) (Or.inl (by omega))]
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hmem'
    · exact ⟨by dsimp [s20, s19, s18, s17, s16, s15, s14, s13, s12]
                repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
                exact rdata_write_mem_self _ _ _,
        by dsimp [s20, s19, s18, s17, s16, s15]
           repeat first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)]
           rw [show topAddr + 3 + 1 = topAddr + 4 by omega]
           exact rdata_write_mem_self _ _ _,
        by dsimp [s20, s19, s18]
           rw [show topAddr + 3 + 2 = topAddr + 5 by omega, rdata_write_mem_self],
        huMatch⟩

end Papers.arxiv_2502_17600
