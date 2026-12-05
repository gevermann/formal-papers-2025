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


public import Papers.arxiv_2502_17600.WSPDAlgorithmPairsStep

import Mathlib.Tactic.Linarith

/-!
# Stage 3 WSPD Pair-Generation Driver on the Real RAM (`arXiv:2502.17600`)

This module implements the Stage 3 outer loop `wspdFindPairsCode` for Lemma `callahan`
(`main.tex:440-442`), iterating over all internal nodes of the finalized fair split tree and
draining `wspdFindPairsDFSCode` to emit all well-separated pairs in `O(d * (|W| + n))` steps.
-/

public section

namespace Papers.arxiv_2502_17600

/-- One iteration of the Stage 3 outer loop over split-tree node `rpW`. -/
@[expose] def wspdFindPairsOuterBody : RCode rWSPD :=
  .seq (rConstNat rpTmp 4)
  (.seq (rNatMul rpAddr rpW rpTmp)
  (.seq (rNatAdd rpAddr rwTreeNode rpAddr)
  (.seq (rLoad rpU rpAddr)
  (.seq (rConstNat rpTmp 1)
  (.seq (.branch (tNatEq rpU rpTmp)
          (.seq (rNatAdd rpAddr rpAddr rpTmp)
          (.seq (rLoad rpC1 rpAddr)
          (.seq (rNatAdd rpAddr rpAddr rpTmp)
          (.seq (rLoad rpC2 rpAddr)
          (.seq (rStore rwStack rpC1)
          (.seq (rNatAdd rpAddr rwStack rpTmp)
          (.seq (rStore rpAddr rpC2)
          (.seq (rConstNat rpSP 1)
                wspdFindPairsDFSCode))))))))
          .skip)
  (.seq (rConstNat rpTmp 1)
        (rNatAdd rpW rpW rpTmp)))))))

/-- Full Stage 3 WSPD pair-generation program over all `rwNextNode` tree nodes. -/
def wspdFindPairsCode : RCode rWSPD :=
  .seq wspdComputeCoefCode
  (.seq (rConstNat rwOutCnt 0)
  (.seq (rConstNat rpW 0)
        (.loop (tNatLt rpW rwNextNode) wspdFindPairsOuterBody)))


/-- Drain the DFS stack `stk` completely in `(11 * d + 56) * dfsPops stk + 2` steps. -/
private theorem exec_wspdFindPairsDFSCode {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {treeNodeBase treeCtrBase stackBase outPairsBase nextNode maxD : ℕ}
    {subTree : ℕ → SplitTree d}
    (hDisj : treeNodeBase + 4 * nextNode ≤ treeCtrBase ∧
      treeCtrBase + nextNode * d ≤ stackBase ∧
      stackBase + 2 * (maxD + 2) ≤ outPairsBase) :
    ∀ (pops : ℕ) (x : RData rWSPD) (stk out0 : List (ℕ × ℕ)),
      pops = dfsPops hd s subTree stk →
      x.regs rwD = .inl d →
      x.regs rwTreeNode = .inl treeNodeBase →
      x.regs rwTreeCtr = .inl treeCtrBase →
      x.regs rwStack = .inl stackBase →
      x.regs rwOutPairs = .inl outPairsBase →
      x.regs rpCoef = .inr ((s + 2) * (s + 2) * (d : ℝ)) →
      x.regs rpFour = .inr (4 : ℝ) →
      x.regs rpZero = .inl 0 →
      x.regs rpSP = .inl stk.length →
      x.regs rwOutCnt = .inl out0.length →
      WSPDTreeMemAt hd x.mem treeNodeBase treeCtrBase nextNode subTree →
      StackAt x.mem stackBase stk →
      OutPairsAt x.mem outPairsBase out0 →
      (∀ uv ∈ stk, uv.1 < nextNode ∧ uv.2 < nextNode) →
      StackDepthBound subTree maxD stk →
      ∃ (y : RData rWSPD) (out1 : List (ℕ × ℕ)),
        RExecWithin rWSPD wspdFindPairsDFSCode x y ((11 * d + 58) * pops + 2) ∧
        (∀ reg, reg ∉ dfsScratchRegs → y.regs reg = x.regs reg) ∧
        y.regs rwOutCnt = .inl out1.length ∧
        (∀ a, a < stackBase ∨
          (stackBase + 2 * (maxD + 2) ≤ a ∧ a < outPairsBase + 2 * out0.length) ∨
          outPairsBase + 2 * out1.length ≤ a → y.mem a = x.mem a) ∧
        OutPairsAt y.mem outPairsBase out1 ∧
        (∀ uv ∈ out1, uv ∈ out0 ∨ (uv.1 < nextNode ∧ uv.2 < nextNode)) ∧
        out0.length ≤ out1.length ∧
        (out1.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) =
          (out0.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
            dfsExpectedPairs hd s subTree stk := by
  intro pops
  induction pops with
  | zero =>
    intro x stk out0 hpops _ _ _ _ _ _ _ hZero hSP hOC _ _ hOutAt _ _
    have hStkNil : stk = [] := by
      cases stk with
      | nil => rfl
      | cons uv tl =>
        have hPos := findPairs_length_pos hd s (subTree uv.1) (subTree uv.2)
        simp only [dfsPops_cons] at hpops
        omega
    subst hStkNil
    simp only [List.length_nil] at hSP
    have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rpZero rpSP) x := by
      rw [holds_tNatLt hZero hSP]; omega
    exact ⟨x, out0, (Cslib.Program.ExecWithin.loop_exit hNH).mono (by omega),
      fun _ _ ↦ rfl, hOC, fun _ _ ↦ rfl, hOutAt, fun _ h ↦ Or.inl h, le_rfl,
      by simp⟩
  | succ pops' ih =>
    intro x stk out0 hpops hD hTN hTC hStk hOutP hCoef hFour hZero hSP hOC hTree hStkAt hOutAt
      hInBnd hDepth
    have hNe : stk ≠ [] := by
      rintro rfl; simp at hpops
    have hEqApp : stk.dropLast ++ [stk.getLast hNe] = stk := List.dropLast_append_getLast hNe
    set init := stk.dropLast
    set top := stk.getLast hNe
    have hLenStk : stk.length = init.length + 1 := by
      rw [← hEqApp, List.length_append, List.length_singleton]
    have hH : (realRAMIS rWSPD).Holds (tNatLt rpZero rpSP) x := by
      rw [holds_tNatLt hZero hSP, hLenStk]; omega
    rw [← hEqApp] at hStkAt hInBnd hDepth hpops
    obtain ⟨y1, stk1, out1, eBody, hy1Fr, hy1SP, hy1OC, hy1MemO, hy1StkAt, hy1OutAt, hy1InBnd,
      hy1OutBnd, hOut0Le1, hy1Depth, hy1Pops, hy1Exp⟩ :=
      exec_wspdFindPairsDFSBody hd hs hD hTN hTC hStk hOutP hCoef hFour (hLenStk ▸ hSP) hOC
        hTree hStkAt hOutAt hInBnd hDepth hDisj
    have hTree1 : WSPDTreeMemAt hd y1.mem treeNodeBase treeCtrBase nextNode subTree :=
      hTree.agree
        (fun u hu t ht ↦ hy1MemO _ (Or.inl (by omega)))
        (fun u hu j ↦ hy1MemO _ (Or.inl (by
          have h1 : (u + 1) * d ≤ nextNode * d := Nat.mul_le_mul_right d hu
          rw [Nat.add_mul, Nat.one_mul] at h1; omega)))
    obtain ⟨y2, out2, eRest, hy2Fr, hy2OC, hy2MemO, hy2OutAt, hy2OutBnd, hy2LenLe, hy2Exp⟩ :=
      ih y1 stk1 out1 (by
        simp only [Prod.mk.eta] at hy1Pops
        dsimp only [init, top] at hpops hy1Pops
        omega)
        ((hy1Fr rwD (by decide)).trans hD) ((hy1Fr rwTreeNode (by decide)).trans hTN)
        ((hy1Fr rwTreeCtr (by decide)).trans hTC) ((hy1Fr rwStack (by decide)).trans hStk)
        ((hy1Fr rwOutPairs (by decide)).trans hOutP) ((hy1Fr rpCoef (by decide)).trans hCoef)
        ((hy1Fr rpFour (by decide)).trans hFour) ((hy1Fr rpZero (by decide)).trans hZero)
        hy1SP hy1OC hTree1 hy1StkAt hy1OutAt hy1InBnd hy1Depth
    have eLoop := Cslib.Program.ExecWithin.loop_iter hH eBody eRest
    refine ⟨y2, out2, eLoop.mono (by nlinarith),
      fun reg hreg ↦ (hy2Fr reg hreg).trans (hy1Fr reg hreg),
      hy2OC,
      fun a ha ↦ (hy2MemO a (by rcases ha with h | ⟨h1, h2⟩ | h
                                · exact Or.inl h
                                · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                                · exact Or.inr (Or.inr h))).trans
        (hy1MemO a (by rcases ha with h | ⟨h1, h2⟩ | h
                       · exact Or.inl h
                       · exact Or.inr (Or.inl ⟨h1, h2⟩)
                       · exact Or.inr (Or.inr (by omega)))),
      hy2OutAt,
      fun uv huv ↦ (hy2OutBnd uv huv).elim (fun h1 ↦ hy1OutBnd uv h1) Or.inr,
      le_trans hOut0Le1 hy2LenLe, ?_⟩
    rw [hy2Exp, hy1Exp, hEqApp]

/-- Scratch registers clobbered by the Stage 3 outer loop (preserves `rpCoef`, `rpFour`,
`rpZero`). -/
private def outerLoopScratchRegs : List (Fin rWSPD) :=
  rpW :: dfsScratchRegs

/-- Outer Stage 3 loop `while rpW < rwNextNode` by induction on `rem = nextNode - w`. -/
private theorem exec_wspdFindPairsLoop {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {treeNodeBase treeCtrBase stackBase outPairsBase nextNode maxD : ℕ}
    {subTree : ℕ → SplitTree d}
    (hDepthAll : ∀ u < nextNode, 2 * (subTree u).depth ≤ maxD)
    (hDisj : treeNodeBase + 4 * nextNode ≤ treeCtrBase ∧
      treeCtrBase + nextNode * d ≤ stackBase ∧
      stackBase + 2 * (maxD + 2) ≤ outPairsBase) :
    ∀ (rem w : ℕ) (x : RData rWSPD) (out0 : List (ℕ × ℕ)),
      rem = nextNode - w →
      w ≤ nextNode →
      x.regs rwD = .inl d →
      x.regs rwTreeNode = .inl treeNodeBase →
      x.regs rwTreeCtr = .inl treeCtrBase →
      x.regs rwStack = .inl stackBase →
      x.regs rwOutPairs = .inl outPairsBase →
      x.regs rwNextNode = .inl nextNode →
      x.regs rpCoef = .inr ((s + 2) * (s + 2) * (d : ℝ)) →
      x.regs rpFour = .inr (4 : ℝ) →
      x.regs rpZero = .inl 0 →
      x.regs rpW = .inl w →
      x.regs rwOutCnt = .inl out0.length →
      WSPDTreeMemAt hd x.mem treeNodeBase treeCtrBase nextNode subTree →
      OutPairsAt x.mem outPairsBase out0 →
      (∀ uv ∈ out0, uv.1 < nextNode ∧ uv.2 < nextNode) →
      ∃ (y : RData rWSPD) (out1 : List (ℕ × ℕ)),
        RExecWithin rWSPD (.loop (tNatLt rpW rwNextNode) wspdFindPairsOuterBody) x y
          ((22 * d + 116) * (out1.length - out0.length) + 22 * rem + 2) ∧
        (∀ reg, reg ∉ outerLoopScratchRegs → y.regs reg = x.regs reg) ∧
        y.regs rwOutCnt = .inl out1.length ∧
        (∀ a, a < stackBase → y.mem a = x.mem a) ∧
        OutPairsAt y.mem outPairsBase out1 ∧
        (∀ uv ∈ out1, uv.1 < nextNode ∧ uv.2 < nextNode) ∧
        out0.length ≤ out1.length ∧
        (out1.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) =
          (out0.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
            (((List.range' w rem).filter fun u ↦
                decide (x.mem (treeNodeBase + 4 * u) = .inl 1)).flatMap fun u ↦
              findPairs hd s (subTree (treeLeftIdx x.mem treeNodeBase u))
                (subTree (treeRightIdx x.mem treeNodeBase u))) := by
  intro rem
  induction rem with
  | zero =>
    intro w x out0 hrem hwLe _ _ _ _ _ hNN _ _ _ hW hOC _ hOutAt hOutBnd
    have hwEq : w = nextNode := by omega
    subst hwEq
    have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rpW rwNextNode) x := by
      rw [holds_tNatLt hW hNN]; omega
    exact ⟨x, out0, (Cslib.Program.ExecWithin.loop_exit hNH).mono (by omega),
      fun _ _ ↦ rfl, hOC, fun _ _ ↦ rfl, hOutAt, hOutBnd, le_rfl, by simp⟩
  | succ rem' ih =>
    intro w x out0 hrem hwLe hD hTN hTC hStk hOutP hNN hCoef hFour hZero hW hOC hTree hOutAt
      hOutBnd
    have hwLt : w < nextNode := by omega
    have hH : (realRAMIS rWSPD).Holds (tNatLt rpW rwNextNode) x := (holds_tNatLt hW hNN).mpr hwLt
    obtain ⟨hwfW, _, _, hMatchW⟩ := hTree w hwLt
    have h4w : w * 4 = 4 * w := Nat.mul_comm _ _
    let tagVal : realRAM.Value := x.mem (treeNodeBase + 4 * w)
    let a1 := x.set rpTmp (.inl 4)
    let a2 := a1.set rpAddr (.inl (4 * w))
    let a3 := a2.set rpAddr (.inl (treeNodeBase + 4 * w))
    let a4 := a3.set rpU tagVal
    let a5 := a4.set rpTmp (.inl 1)
    have e1 : RExecWithin rWSPD (rConstNat rpTmp 4) x a1 1 := exec_rConstNat rpTmp 4 x
    have e2 : RExecWithin rWSPD (rNatMul rpAddr rpW rpTmp) a1 a2 1 := by
      have hw1 : a1.regs rpW = .inl w := by
        dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hW]
      simpa [a2, h4w] using exec_rNatMul (d := rpAddr) hw1 (rdata_set_regs_self _ _ _)
    have e3 : RExecWithin rWSPD (rNatAdd rpAddr rwTreeNode rpAddr) a2 a3 1 :=
      exec_rNatAdd (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                       exact hTN)
        (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin rWSPD (rLoad rpU rpAddr) a3 a4 1 := by
      simpa [a4, a3, a2, a1, tagVal] using
        exec_rLoad (d := rpU) (a := rpAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have e5 : RExecWithin rWSPD (rConstNat rpTmp 1) a4 a5 1 := exec_rConstNat rpTmp 1 a4
    have ha5Mem : a5.mem = x.mem := rfl
    have ha5Fr : ∀ reg, reg ∉ ([rpU, rpAddr, rpTmp] : List (Fin rWSPD)) →
        a5.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a5, a4, a3, a2, a1]; repeat rw [rdata_set_of_not_mem hreg (by decide)]
    have ha5Addr : a5.regs rpAddr = .inl (treeNodeBase + 4 * w) := by
      dsimp [a5, a4]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha5U : a5.regs rpU = tagVal := by
      dsimp [a5]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    have ha5Tmp : a5.regs rpTmp = .inl 1 := rdata_set_regs_self _ _ _
    clear_value a1 a2 a3 a4 a5
    have hBranch : ∃ (bOut : RData rWSPD) (out1 : List (ℕ × ℕ)),
        RExecWithin rWSPD
          (.branch (tNatEq rpU rpTmp)
            (.seq (rNatAdd rpAddr rpAddr rpTmp)
            (.seq (rLoad rpC1 rpAddr)
            (.seq (rNatAdd rpAddr rpAddr rpTmp)
            (.seq (rLoad rpC2 rpAddr)
            (.seq (rStore rwStack rpC1)
            (.seq (rNatAdd rpAddr rwStack rpTmp)
            (.seq (rStore rpAddr rpC2)
            (.seq (rConstNat rpSP 1)
                  wspdFindPairsDFSCode))))))))
            .skip)
          a5 bOut ((22 * d + 116) * (out1.length - out0.length) + 12) ∧
        (∀ reg, reg ∉ dfsScratchRegs → bOut.regs reg = x.regs reg) ∧
        bOut.regs rpW = .inl w ∧
        bOut.regs rwOutCnt = .inl out1.length ∧
        (∀ a, a < stackBase → bOut.mem a = x.mem a) ∧
        OutPairsAt bOut.mem outPairsBase out1 ∧
        (∀ uv ∈ out1, uv.1 < nextNode ∧ uv.2 < nextNode) ∧
        out0.length ≤ out1.length ∧
        (out1.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) =
          (out0.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
            (if x.mem (treeNodeBase + 4 * w) = .inl 1 then
              findPairs hd s (subTree (treeLeftIdx x.mem treeNodeBase w))
                (subTree (treeRightIdx x.mem treeNodeBase w))
             else []) := by
      cases hSubW : subTree w with
      | leaf p B =>
        rw [hSubW] at hMatchW
        have hNot1 : ¬ x.mem (treeNodeBase + 4 * w) = .inl 1 := by rw [hMatchW]; simp
        have hNH : ¬ (realRAMIS rWSPD).Holds (tNatEq rpU rpTmp) a5 := by
          rw [holds_tNatEq (by rw [ha5U]; exact hMatchW) ha5Tmp]; omega
        refine ⟨a5, out0,
          (Cslib.Program.ExecWithin.branch_neg hNH
            (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega),
          fun reg hreg ↦ ha5Fr reg (fun hm ↦ hreg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> decide)),
          (ha5Fr rpW (by decide)).trans hW, (ha5Fr rwOutCnt (by decide)).trans hOC,
          fun a _ ↦ congrFun ha5Mem a, ha5Mem ▸ hOutAt, hOutBnd, le_rfl, by simp [hNot1]⟩
      | node Pw Bw lTree rTree =>
        rw [hSubW] at hMatchW
        obtain ⟨ul, ur, hulLt, hurLt, hTag1, hUlMem, hUrMem, hSubUl, hSubUr⟩ := hMatchW
        have hLidx : treeLeftIdx x.mem treeNodeBase w = ul := treeLeftIdx_of_mem hUlMem
        have hRidx : treeRightIdx x.mem treeNodeBase w = ur := treeRightIdx_of_mem hUrMem
        have hH1 : (realRAMIS rWSPD).Holds (tNatEq rpU rpTmp) a5 :=
          (holds_tNatEq (by rw [ha5U]; exact hTag1) ha5Tmp).mpr rfl
        let c1 := a5.set rpAddr (.inl (treeNodeBase + 4 * w + 1))
        let c2 := c1.set rpC1 (.inl ul)
        let c3 := c2.set rpAddr (.inl (treeNodeBase + 4 * w + 2))
        let c4 := c3.set rpC2 (.inl ur)
        let c5 := c4.write stackBase (.inl ul)
        let c6 := c5.set rpAddr (.inl (stackBase + 1))
        let c7 := c6.write (stackBase + 1) (.inl ur)
        let c8 := c7.set rpSP (.inl 1)
        have ec1 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) a5 c1 1 :=
          exec_rNatAdd (d := rpAddr) ha5Addr ha5Tmp
        have ec2 : RExecWithin rWSPD (rLoad rpC1 rpAddr) c1 c2 1 := by
          have hm : c1.mem (treeNodeBase + 4 * w + 1) = .inl ul := by
            dsimp [c1]; rw [ha5Mem]; exact hUlMem
          simpa [c2, hm] using
            exec_rLoad (d := rpC1) (a := rpAddr) (x := c1) (rdata_set_regs_self _ _ _)
        have ec3 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c2 c3 1 := by
          have ha : c2.regs rpAddr = .inl (treeNodeBase + 4 * w + 1) := by
            dsimp [c2]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
          have ht : c2.regs rpTmp = .inl 1 := by
            dsimp [c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact ha5Tmp
          have heq : treeNodeBase + 4 * w + 1 + 1 = treeNodeBase + 4 * w + 2 := by omega
          simpa [c3, heq] using exec_rNatAdd (d := rpAddr) ha ht
        have ec4 : RExecWithin rWSPD (rLoad rpC2 rpAddr) c3 c4 1 := by
          have hm : c3.mem (treeNodeBase + 4 * w + 2) = .inl ur := by
            dsimp [c3, c2, c1]; rw [ha5Mem]; exact hUrMem
          simpa [c4, hm] using
            exec_rLoad (d := rpC2) (a := rpAddr) (x := c3) (rdata_set_regs_self _ _ _)
        have ec5 : RExecWithin rWSPD (rStore rwStack rpC1) c4 c5 1 := by
          have ha : c4.regs rwStack = .inl stackBase := by
            dsimp [c4, c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (ha5Fr rwStack (by decide)).trans hStk
          have hv : c4.regs rpC1 = .inl ul := by
            dsimp [c4, c3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _
          simpa [c5, hv] using exec_rStore (a := rwStack) (s := rpC1) (x := c4) ha
        have ec6 : RExecWithin rWSPD (rNatAdd rpAddr rwStack rpTmp) c5 c6 1 :=
          exec_rNatAdd
            (by dsimp [c5, c4, c3, c2, c1]
                repeat rw [rdata_set_regs_of_ne _ (by decide)]
                exact (ha5Fr rwStack (by decide)).trans hStk)
            (by dsimp [c5, c4, c3, c2, c1]
                repeat rw [rdata_set_regs_of_ne _ (by decide)]
                exact ha5Tmp)
        have ec7 : RExecWithin rWSPD (rStore rpAddr rpC2) c6 c7 1 := by
          have hv : c6.regs rpC2 = .inl ur := by
            dsimp [c6, c5]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact rdata_set_regs_self _ _ _
          simpa [c7, hv] using
            exec_rStore (a := rpAddr) (s := rpC2) (x := c6) (rdata_set_regs_self _ _ _)
        have ec8 : RExecWithin rWSPD (rConstNat rpSP 1) c7 c8 1 := exec_rConstNat rpSP 1 c7
        have hc8MemO : ∀ a, a < stackBase ∨ stackBase + 2 ≤ a → c8.mem a = x.mem a :=
          fun a ha ↦ by
            dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact congrFun ha5Mem a
        have hc8W0 : c8.mem stackBase = .inl ul := by
          dsimp [c8, c7, c6, c5]
          repeat (first
            | rw [rdata_set_mem]
            | rw [rdata_write_mem_of_ne _ (by omega)]
            | rw [rdata_write_mem_self])
        have hc8W1 : c8.mem (stackBase + 1) = .inl ur := by
          dsimp [c8, c7]; exact rdata_write_mem_self _ _ _
        have hc8Fr : ∀ reg, reg ∉ dfsScratchRegs → c8.regs reg = x.regs reg := fun reg hreg ↦ by
          dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact ha5Fr reg (fun hm ↦ hreg (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> decide))
        have hc8OC : c8.regs rwOutCnt = .inl out0.length := by
          dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact (ha5Fr rwOutCnt (by decide)).trans hOC
        have hc8SP : c8.regs rpSP = .inl 1 := rdata_set_regs_self _ _ _
        clear_value c1 c2 c3 c4 c5 c6 c7 c8
        have hTreeC8 : WSPDTreeMemAt hd c8.mem treeNodeBase treeCtrBase nextNode subTree :=
          hTree.agree
            (fun u hu t ht ↦ hc8MemO _ (Or.inl (by omega)))
            (fun u hu j ↦ hc8MemO _ (Or.inl (by
              have h1 : (u + 1) * d ≤ nextNode * d := Nat.mul_le_mul_right d hu
              rw [Nat.add_mul, Nat.one_mul] at h1; omega)))
        have hStkC8 : StackAt c8.mem stackBase [(ul, ur)] := fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simpa using ⟨hc8W0, hc8W1⟩
        have hOutC8 : OutPairsAt c8.mem outPairsBase out0 := fun k hk ↦
          ⟨(hc8MemO _ (Or.inr (by omega))).trans (hOutAt k hk).1,
            (hc8MemO _ (Or.inr (by omega))).trans (hOutAt k hk).2⟩
        have hDepthC8 : StackDepthBound subTree maxD [(ul, ur)] := fun i hi ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          have hW := hDepthAll w hwLt
          rw [hSubW] at hW
          simp only [SplitTree.depth_node] at hW
          simp only [List.getElem_singleton, hSubUl, hSubUr]
          omega
        obtain ⟨yD, out1, eDFS, hyDFr, hyDOC, hyDMemO, hyDOutAt, hyDOutBnd, hyDLenLe, hyDExp⟩ :=
          exec_wspdFindPairsDFSCode hd hs hDisj (dfsPops hd s subTree [(ul, ur)]) c8 [(ul, ur)]
            out0 rfl
            ((hc8Fr rwD (by decide)).trans hD) ((hc8Fr rwTreeNode (by decide)).trans hTN)
            ((hc8Fr rwTreeCtr (by decide)).trans hTC) ((hc8Fr rwStack (by decide)).trans hStk)
            ((hc8Fr rwOutPairs (by decide)).trans hOutP) ((hc8Fr rpCoef (by decide)).trans hCoef)
            ((hc8Fr rpFour (by decide)).trans hFour) ((hc8Fr rpZero (by decide)).trans hZero)
            hc8SP hc8OC hTreeC8 hStkC8 hOutC8
            (fun uv huv ↦ by rw [List.mem_singleton] at huv; subst huv; exact ⟨hulLt, hurLt⟩)
            hDepthC8
        have hLenDiff : (findPairs hd s (subTree ul) (subTree ur)).length =
            out1.length - out0.length := by
          have hl := congrArg List.length hyDExp
          simp only [dfsExpectedPairs_singleton, List.length_append, List.length_map] at hl
          omega
        have hPopsLe : dfsPops hd s subTree [(ul, ur)] ≤ 2 * (out1.length - out0.length) := by
          simp only [dfsPops_cons, dfsPops_nil, add_zero, hLenDiff]
          omega
        have ePush := ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq
          (ec8.seq eDFS)))))))
        refine ⟨yD, out1, (Cslib.Program.ExecWithin.branch_pos hH1 ePush).mono (by nlinarith),
          fun reg hreg ↦ (hyDFr reg hreg).trans (hc8Fr reg hreg),
          (hyDFr rpW (by decide)).trans ((hc8Fr rpW (by decide)).trans hW),
          hyDOC,
          fun a ha ↦ (hyDMemO a (Or.inl ha)).trans (hc8MemO a (Or.inl ha)),
          hyDOutAt,
          fun uv huv ↦ (hyDOutBnd uv huv).elim (fun h0 ↦ hOutBnd uv h0) id,
          hyDLenLe,
          by simp only [hTag1, ↓reduceIte, hLidx, hRidx]
             simpa using hyDExp⟩
    obtain ⟨bOut, out1, eBr, hbFr, hbW, hbOC, hbMemLo, hbOutAt, hbOutBnd, hbLenLe, hbExp⟩ := hBranch
    let b1 := bOut.set rpTmp (.inl 1)
    let b2 := b1.set rpW (.inl (w + 1))
    have eInc1 := exec_rConstNat rpTmp 1 bOut
    have eInc2 : RExecWithin rWSPD (rNatAdd rpW rpW rpTmp) b1 b2 1 :=
      exec_rNatAdd (by dsimp [b1]; rw [rdata_set_regs_of_ne _ (by decide), hbW])
        (rdata_set_regs_self _ _ _)
    have hb2Fr : ∀ reg, reg ∉ outerLoopScratchRegs → b2.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [b2, b1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hbFr reg (fun hm ↦ hreg (List.mem_cons_of_mem _ hm))
    have hb2MemLo : ∀ a, a < stackBase → b2.mem a = x.mem a := hbMemLo
    have hTree2 : WSPDTreeMemAt hd b2.mem treeNodeBase treeCtrBase nextNode subTree :=
      hTree.agree
        (fun u hu t ht ↦ hb2MemLo _ (by omega))
        (fun u hu j ↦ hb2MemLo _ (by
          have h1 : (u + 1) * d ≤ nextNode * d := Nat.mul_le_mul_right d hu
          rw [Nat.add_mul, Nat.one_mul] at h1; omega))
    obtain ⟨y, out2, eRest, hyFr, hyOC, hyMemLo, hyOutAt, hyOutBnd, hyLenLe, hyExp⟩ :=
      ih (w + 1) b2 out1 (by omega) (by omega)
        ((hb2Fr rwD (by decide)).trans hD) ((hb2Fr rwTreeNode (by decide)).trans hTN)
        ((hb2Fr rwTreeCtr (by decide)).trans hTC) ((hb2Fr rwStack (by decide)).trans hStk)
        ((hb2Fr rwOutPairs (by decide)).trans hOutP) ((hb2Fr rwNextNode (by decide)).trans hNN)
        ((hb2Fr rpCoef (by decide)).trans hCoef) ((hb2Fr rpFour (by decide)).trans hFour)
        ((hb2Fr rpZero (by decide)).trans hZero)
        (rdata_set_regs_self _ _ _)
        (by dsimp [b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hbOC)
        hTree2 hbOutAt hbOutBnd
    have eBody : RExecWithin rWSPD wspdFindPairsOuterBody x b2
        ((22 * d + 116) * (out1.length - out0.length) + 19) :=
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (eBr.seq (eInc1.seq eInc2))))))).mono (by omega)
    have eLoop := Cslib.Program.ExecWithin.loop_iter hH eBody eRest
    have hSubAdd : (out1.length - out0.length) + (out2.length - out1.length) =
        out2.length - out0.length := by omega
    have hRngEq : List.range' w (rem' + 1) = w :: List.range' (w + 1) rem' := rfl
    have hRestMem : ∀ u ∈ List.range' (w + 1) rem',
        b2.mem (treeNodeBase + 4 * u) = x.mem (treeNodeBase + 4 * u) ∧
        treeLeftIdx b2.mem treeNodeBase u = treeLeftIdx x.mem treeNodeBase u ∧
        treeRightIdx b2.mem treeNodeBase u = treeRightIdx x.mem treeNodeBase u := fun u hu ↦ by
      rw [List.mem_range'] at hu
      have h0 := hb2MemLo (treeNodeBase + 4 * u) (by omega)
      have h1 := hb2MemLo (treeNodeBase + 4 * u + 1) (by omega)
      have h2 := hb2MemLo (treeNodeBase + 4 * u + 2) (by omega)
      exact ⟨h0, treeLeftIdx_congr h1, treeRightIdx_congr h2⟩
    refine ⟨y, out2,
      eLoop.mono (by
        have hM : (22 * d + 116) * (out1.length - out0.length) +
            (22 * d + 116) * (out2.length - out1.length) =
            (22 * d + 116) * (out2.length - out0.length) := by
          rw [← Nat.mul_add, hSubAdd]
        omega),
      fun reg hreg ↦ (hyFr reg hreg).trans (hb2Fr reg hreg),
      hyOC, fun a ha ↦ (hyMemLo a ha).trans (hb2MemLo a ha),
      hyOutAt, hyOutBnd, le_trans hbLenLe hyLenLe, ?_⟩
    rw [hyExp, hbExp, hRngEq]
    have hFiltRest : ((List.range' (w + 1) rem').filter fun u ↦
          decide (b2.mem (treeNodeBase + 4 * u) = .inl 1)).flatMap
        (fun u ↦ findPairs hd s (subTree (treeLeftIdx b2.mem treeNodeBase u))
          (subTree (treeRightIdx b2.mem treeNodeBase u))) =
        ((List.range' (w + 1) rem').filter fun u ↦
          decide (x.mem (treeNodeBase + 4 * u) = .inl 1)).flatMap
        (fun u ↦ findPairs hd s (subTree (treeLeftIdx x.mem treeNodeBase u))
          (subTree (treeRightIdx x.mem treeNodeBase u))) := by
      have hF : (List.range' (w + 1) rem').filter
          (fun u ↦ decide (b2.mem (treeNodeBase + 4 * u) = .inl 1)) =
        (List.range' (w + 1) rem').filter
          (fun u ↦ decide (x.mem (treeNodeBase + 4 * u) = .inl 1)) :=
        List.filter_congr fun u hu ↦ by rw [(hRestMem u hu).1]
      rw [hF]
      refine List.flatMap_congr fun u hu ↦ ?_
      have huR := (List.mem_filter.mp hu).1
      rw [(hRestMem u huR).2.1, (hRestMem u huR).2.2]
    rw [hFiltRest]
    by_cases h1 : x.mem (treeNodeBase + 4 * w) = .inl 1
    · simp only [h1, ↓reduceIte, decide_true, List.filter_cons_of_pos, List.flatMap_cons,
        List.append_assoc]
    · simp only [h1, ↓reduceIte, decide_false, Bool.false_eq_true, not_false_eq_true,
        List.filter_cons_of_neg, List.append_nil]

/-- **Stage 3 correctness (`O(d * (|W| + n))` pair generation)**:
Given a finalized fair split tree on `2 * n - 1` nodes (`n ≥ 2`), `wspdFindPairsCode` emits
node-index pairs `outPairs` at `outPairsBase` forming a permutation of `allPairs hd s (subTree 0)`
in `(22 * d + 120) * outPairs.length + 24 * (2 * n - 1) + 4 * d + 20` Real-RAM steps. -/
theorem exec_wspdFindPairsCode {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {x : RData rWSPD} {treeNodeBase treeCtrBase stackBase outPairsBase n : ℕ}
    {subTree : ℕ → SplitTree d}
    (hn2 : 2 ≤ n)
    (hD : x.regs rwD = .inl d) (hS : x.regs rwS = .inr s)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hStk : x.regs rwStack = .inl stackBase)
    (hOutP : x.regs rwOutPairs = .inl outPairsBase)
    (hNN : x.regs rwNextNode = .inl (2 * n - 1))
    (hTree : WSPDTreeMemAt hd x.mem treeNodeBase treeCtrBase (2 * n - 1) subTree)
    (hDepthAll : ∀ u < 2 * n - 1, (subTree u).depth ≤ n)
    (hDisj : treeNodeBase + 4 * (2 * n - 1) ≤ treeCtrBase ∧
      treeCtrBase + (2 * n - 1) * d ≤ stackBase ∧
      stackBase + 4 * n + 8 ≤ outPairsBase) :
    ∃ (y : RData rWSPD) (outPairs : List (ℕ × ℕ)),
      RExecWithin rWSPD wspdFindPairsCode x y
        ((22 * d + 120) * outPairs.length + 24 * (2 * n - 1) + 4 * d + 20) ∧
      (∀ reg, reg ∉ findPairsScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rwOutCnt = .inl outPairs.length ∧
      (∀ a, a < stackBase → y.mem a = x.mem a) ∧
      OutPairsAt y.mem outPairsBase outPairs ∧
      (∀ uv ∈ outPairs, uv.1 < 2 * n - 1 ∧ uv.2 < 2 * n - 1) ∧
      (outPairs.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) =
        (((List.range (2 * n - 1)).filter fun u ↦
            decide (x.mem (treeNodeBase + 4 * u) = .inl 1)).flatMap fun u ↦
          findPairs hd s (subTree (treeLeftIdx x.mem treeNodeBase u))
            (subTree (treeRightIdx x.mem treeNodeBase u))) := by
  obtain ⟨z0, eCoef, hz0Fr, hz0Coef, hz0Four, hz0Zero, hz0Mem⟩ := exec_wspdComputeCoefCode hD hS
  let z1 := z0.set rwOutCnt (.inl 0)
  let z2 := z1.set rpW (.inl 0)
  have ez1 := exec_rConstNat rwOutCnt 0 z0
  have ez2 := exec_rConstNat rpW 0 z1
  have hz2Mem : z2.mem = x.mem := hz0Mem
  have hz2Fr : ∀ reg, reg ∉ findPairsScratchRegs → z2.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [z2, z1]; repeat rw [rdata_set_of_not_mem hreg (by decide)]
    exact hz0Fr reg (fun hm ↦ hreg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have hDisj2 : treeNodeBase + 4 * (2 * n - 1) ≤ treeCtrBase ∧
      treeCtrBase + (2 * n - 1) * d ≤ stackBase ∧
      stackBase + 2 * (2 * n + 2) ≤ outPairsBase := ⟨hDisj.1, hDisj.2.1, by omega⟩
  obtain ⟨y, outPairs, eLoop, hyFr, hyOC, hyMemLo, hyOutAt, hyOutBnd, _, hyExp⟩ :=
    exec_wspdFindPairsLoop hd hs (maxD := 2 * n)
      (fun u hu ↦ by have := hDepthAll u hu; omega) hDisj2 (2 * n - 1) 0 z2 []
      (by omega) (Nat.zero_le _)
      ((hz2Fr rwD (by decide)).trans hD) ((hz2Fr rwTreeNode (by decide)).trans hTN)
      ((hz2Fr rwTreeCtr (by decide)).trans hTC) ((hz2Fr rwStack (by decide)).trans hStk)
      ((hz2Fr rwOutPairs (by decide)).trans hOutP) ((hz2Fr rwNextNode (by decide)).trans hNN)
      (by dsimp [z2, z1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hz0Coef)
      (by dsimp [z2, z1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hz0Four)
      (by dsimp [z2, z1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hz0Zero)
      (rdata_set_regs_self _ _ _)
      (by dsimp [z2]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _)
      (hz2Mem ▸ hTree) (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
  have hMulLe : (22 * d + 116) * outPairs.length ≤ (22 * d + 120) * outPairs.length :=
    Nat.mul_le_mul_right _ (by omega)
  have hSubO : ∀ r ∈ outerLoopScratchRegs, r ∈ findPairsScratchRegs := by decide
  refine ⟨y, outPairs, (eCoef.seq (ez1.seq (ez2.seq eLoop))).mono (by simp; omega),
    fun reg hreg ↦ (hyFr reg (fun hm ↦ hreg (hSubO reg hm))).trans
      (hz2Fr reg hreg),
    hyOC, fun a ha ↦ (hyMemLo a ha).trans (congrFun hz2Mem a), hyOutAt, hyOutBnd, ?_⟩
  rw [hyExp, hz2Mem]
  simp [List.range_eq_range']

end Papers.arxiv_2502_17600
