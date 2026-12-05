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


public import Papers.arxiv_2502_17600.WSPDAlgorithmPairsBase

import Mathlib.Tactic.Linarith

/-!
# Stage 3 Single DFS Pop-and-Split Step (`arXiv:2502.17600`)

This module defines the DFS body `wspdFindPairsDFSBody` and loop `wspdFindPairsDFSCode` for Stage 3
of the Callahan–Kosaraju WSPD algorithm (Lemma `callahan`, `main.tex:440-442`) and proves the
single-step correctness and `11 * d + 54` step bound `exec_wspdFindPairsDFSBody`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- First half of DFS prefix: pop `(rpU, rpV)` and load `rpLu`. -/
@[expose] def wspdFindPairsDFSPopU : RCode rWSPD :=
  .seq (rConstNat rpTmp 1)
  (.seq (rNatSub rpSP rpSP rpTmp)
  (.seq (rNatAdd rpAddr rpSP rpSP)
  (.seq (rNatAdd rpAddr rwStack rpAddr)
  (.seq (rLoad rpU rpAddr)
  (.seq (rNatAdd rpAddr rpAddr rpTmp)
  (.seq (rLoad rpV rpAddr)
  (.seq (rConstNat rpTmp 4)
  (.seq (rNatMul rpAddr rpU rpTmp)
  (.seq (rNatAdd rpAddr rwTreeNode rpAddr)
  (.seq (rConstNat rpTmp 3)
  (.seq (rNatAdd rpAddr rpAddr rpTmp)
        (rLoad rpLu rpAddr))))))))))))

/-- Second half of DFS prefix: load `rpLv`, compute `sqDist`, `maxL`, `rpLhs`, `rpVal1`. -/
@[expose] def wspdFindPairsDFSDist : RCode rWSPD :=
  .seq (rConstNat rpTmp 4)
  (.seq (rNatMul rpAddr rpV rpTmp)
  (.seq (rNatAdd rpAddr rwTreeNode rpAddr)
  (.seq (rConstNat rpTmp 3)
  (.seq (rNatAdd rpAddr rpAddr rpTmp)
  (.seq (rLoad rpLv rpAddr)
  (.seq (rNatMul rpRowU rpU rwD)
  (.seq (rNatAdd rpRowU rwTreeCtr rpRowU)
  (.seq (rNatMul rpRowV rpV rwD)
  (.seq (rNatAdd rpRowV rwTreeCtr rpRowV)
  (.seq wspdSqDistCode
  (.seq (.branch (tRealLe rpLv rpLu) (rCopy rpMaxL rpLu) (rCopy rpMaxL rpLv))
  (.seq (rRealMul rpLhs rpMaxL rpMaxL)
  (.seq (rRealMul rpLhs rpCoef rpLhs)
        (rRealMul rpVal1 rpFour rpSqD))))))))))))))

/-- Left-split branch of DFS: load children of `rpU` and push `(ur, v), (ul, v)`. -/
@[expose] def wspdFindPairsDFSSplitU : RCode rWSPD :=
  .seq
    (.seq (rConstNat rpTmp 4)
    (.seq (rNatMul rpAddr rpU rpTmp)
    (.seq (rNatAdd rpAddr rwTreeNode rpAddr)
    (.seq (rConstNat rpTmp 1)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rLoad rpC1 rpAddr)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rLoad rpC2 rpAddr)
    (.seq (rNatAdd rpAddr rpSP rpSP)
          (rNatAdd rpAddr rwStack rpAddr))))))))))
    (.seq (rStore rpAddr rpC2)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpV)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpC1)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpV)
    (.seq (rConstNat rpTmp 2)
          (rNatAdd rpSP rpSP rpTmp)))))))))

/-- Right-split branch of DFS: load children of `rpV` and push `(u, vr), (u, vl)`. -/
@[expose] def wspdFindPairsDFSSplitV : RCode rWSPD :=
  .seq
    (.seq (rConstNat rpTmp 4)
    (.seq (rNatMul rpAddr rpV rpTmp)
    (.seq (rNatAdd rpAddr rwTreeNode rpAddr)
    (.seq (rConstNat rpTmp 1)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rLoad rpC1 rpAddr)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rLoad rpC2 rpAddr)
    (.seq (rNatAdd rpAddr rpSP rpSP)
          (rNatAdd rpAddr rwStack rpAddr))))))))))
    (.seq (rStore rpAddr rpU)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpC2)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpU)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpC1)
    (.seq (rConstNat rpTmp 2)
          (rNatAdd rpSP rpSP rpTmp)))))))))

/-- Emit-or-split branch of DFS body. -/
@[expose] def wspdFindPairsDFSBranch : RCode rWSPD :=
  .branch (tRealLe rpLhs rpVal1)
    (.seq (rNatAdd rpAddr rwOutCnt rwOutCnt)
    (.seq (rNatAdd rpAddr rwOutPairs rpAddr)
    (.seq (rStore rpAddr rpU)
    (.seq (rConstNat rpTmp 1)
    (.seq (rNatAdd rpAddr rpAddr rpTmp)
    (.seq (rStore rpAddr rpV)
          (rNatAdd rwOutCnt rwOutCnt rpTmp)))))))
    (.branch (tRealLe rpLv rpLu) wspdFindPairsDFSSplitU wspdFindPairsDFSSplitV)

/-- One pop-and-process body step of the iterative DFS `wspdFindPairsDFSCode`. -/
@[expose] def wspdFindPairsDFSBody : RCode rWSPD :=
  .seq (.seq wspdFindPairsDFSPopU wspdFindPairsDFSDist) wspdFindPairsDFSBranch

/-- Iterative DFS pair-generation loop `while 0 < rpSP`. -/
@[expose] def wspdFindPairsDFSCode : RCode rWSPD :=
  .loop (tNatLt rpZero rpSP) wspdFindPairsDFSBody

/-- Exact number of DFS pops needed to drain stack `stk`. -/
@[expose] noncomputable def dfsPops {d : ℕ} (hd : 0 < d) (s : ℝ) (subTree : ℕ → SplitTree d)
    (stk : List (ℕ × ℕ)) : ℕ :=
  (stk.map fun uv ↦ 2 * (findPairs hd s (subTree uv.1) (subTree uv.2)).length - 1).sum

@[simp] theorem dfsPops_nil {d : ℕ} (hd : 0 < d) (s : ℝ) (subTree : ℕ → SplitTree d) :
    dfsPops hd s subTree [] = 0 := rfl

@[simp] theorem dfsPops_cons {d : ℕ} (hd : 0 < d) (s : ℝ) (subTree : ℕ → SplitTree d)
    (uv : ℕ × ℕ) (stk : List (ℕ × ℕ)) :
    dfsPops hd s subTree (uv :: stk) =
      (2 * (findPairs hd s (subTree uv.1) (subTree uv.2)).length - 1) +
        dfsPops hd s subTree stk := rfl

/-- Exact list of `(A, B)` pairs to be emitted by draining stack `stk` (top is last element). -/
@[expose] noncomputable def dfsExpectedPairs {d : ℕ} (hd : 0 < d) (s : ℝ)
    (subTree : ℕ → SplitTree d) (stk : List (ℕ × ℕ)) :
    List (Finset (Point d) × Finset (Point d)) :=
  (stk.reverse.map fun uv ↦ findPairs hd s (subTree uv.1) (subTree uv.2)).flatten

@[simp] theorem dfsExpectedPairs_nil {d : ℕ} (hd : 0 < d) (s : ℝ) (subTree : ℕ → SplitTree d) :
    dfsExpectedPairs hd s subTree [] = [] := rfl

@[simp] theorem dfsExpectedPairs_singleton {d : ℕ} (hd : 0 < d) (s : ℝ)
    (subTree : ℕ → SplitTree d) (uv : ℕ × ℕ) :
    dfsExpectedPairs hd s subTree [uv] = findPairs hd s (subTree uv.1) (subTree uv.2) := by
  simp [dfsExpectedPairs]

/-- Stack depth invariant guaranteeing `stk.length ≤ maxD + 1` throughout DFS. -/
@[expose] def StackDepthBound {d : ℕ} (subTree : ℕ → SplitTree d) (maxD : ℕ)
    (stk : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < stk.length),
    (subTree (stk[i]'hi).1).depth + (subTree (stk[i]'hi).2).depth + i ≤ maxD

/-- Execute one pop-and-process body step `wspdFindPairsDFSBody` on `stk = init ++ [(u, v)]`. -/
theorem exec_wspdFindPairsDFSBody {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {x : RData rWSPD} {treeNodeBase treeCtrBase stackBase outPairsBase nextNode maxD : ℕ}
    {subTree : ℕ → SplitTree d} {init : List (ℕ × ℕ)} {u v : ℕ} {out0 : List (ℕ × ℕ)}
    (hD : x.regs rwD = .inl d)
    (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hStk : x.regs rwStack = .inl stackBase)
    (hOutP : x.regs rwOutPairs = .inl outPairsBase)
    (hCoef : x.regs rpCoef = .inr ((s + 2) * (s + 2) * (d : ℝ)))
    (hFour : x.regs rpFour = .inr (4 : ℝ))
    (hSP : x.regs rpSP = .inl (init.length + 1))
    (hOC : x.regs rwOutCnt = .inl out0.length)
    (hTree : WSPDTreeMemAt hd x.mem treeNodeBase treeCtrBase nextNode subTree)
    (hStkAt : StackAt x.mem stackBase (init ++ [(u, v)]))
    (hOutAt : OutPairsAt x.mem outPairsBase out0)
    (hInBnd : ∀ uv ∈ init ++ [(u, v)], uv.1 < nextNode ∧ uv.2 < nextNode)
    (hDepth : StackDepthBound subTree maxD (init ++ [(u, v)]))
    (hDisj : treeNodeBase + 4 * nextNode ≤ treeCtrBase ∧
      treeCtrBase + nextNode * d ≤ stackBase ∧
      stackBase + 2 * (maxD + 2) ≤ outPairsBase) :
    ∃ (y : RData rWSPD) (stk1 out1 : List (ℕ × ℕ)),
      RExecWithin rWSPD wspdFindPairsDFSBody x y (11 * d + 56) ∧
      (∀ reg, reg ∉ dfsScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rpSP = .inl stk1.length ∧
      y.regs rwOutCnt = .inl out1.length ∧
      (∀ a, a < stackBase ∨ (stackBase + 2 * (maxD + 2) ≤ a ∧ a < outPairsBase + 2 * out0.length) ∨
        outPairsBase + 2 * out1.length ≤ a → y.mem a = x.mem a) ∧
      StackAt y.mem stackBase stk1 ∧
      OutPairsAt y.mem outPairsBase out1 ∧
      (∀ uv ∈ stk1, uv.1 < nextNode ∧ uv.2 < nextNode) ∧
      (∀ uv ∈ out1, uv ∈ out0 ∨ (uv.1 < nextNode ∧ uv.2 < nextNode)) ∧
      out0.length ≤ out1.length ∧
      StackDepthBound subTree maxD stk1 ∧
      dfsPops hd s subTree stk1 + 1 = dfsPops hd s subTree (init ++ [(u, v)]) ∧
      (out1.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
          dfsExpectedPairs hd s subTree stk1 =
        (out0.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
          dfsExpectedPairs hd s subTree (init ++ [(u, v)]) := by
  have huLt : u < nextNode := (hInBnd (u, v) (by simp)).1
  have hvLt : v < nextNode := (hInBnd (u, v) (by simp)).2
  obtain ⟨hwu, hLuMem, hCuMem, hMatchU⟩ := hTree u huLt
  obtain ⟨hwv, hLvMem, hCvMem, hMatchV⟩ := hTree v hvLt
  have hTopAt : x.mem (stackBase + 2 * init.length) = .inl u ∧
      x.mem (stackBase + 2 * init.length + 1) = .inl v := by
    have h := hStkAt init.length (by simp)
    simpa [List.getElem_append_right le_rfl] using h
  have hInitLenLe : init.length ≤ maxD := by
    have h := hDepth init.length (by simp)
    omega
  have h4u : u * 4 = 4 * u := Nat.mul_comm _ _
  have h4v : v * 4 = 4 * v := Nat.mul_comm _ _
  have h2sp : init.length + init.length = 2 * init.length := by omega
  -- Prefix: pop `(u, v)`, read `L_u`, `L_v`, compute `rowU, rowV`, run `wspdSqDistCode`.
  let a1 := x.set rpTmp (.inl 1)
  let a2 := a1.set rpSP (.inl init.length)
  let a3 := a2.set rpAddr (.inl (2 * init.length))
  let a4 := a3.set rpAddr (.inl (stackBase + 2 * init.length))
  let a5 := a4.set rpU (.inl u)
  let a6 := a5.set rpAddr (.inl (stackBase + 2 * init.length + 1))
  let a7 := a6.set rpV (.inl v)
  let a8 := a7.set rpTmp (.inl 4)
  let a9 := a8.set rpAddr (.inl (4 * u))
  let a10 := a9.set rpAddr (.inl (treeNodeBase + 4 * u))
  let a11 := a10.set rpTmp (.inl 3)
  let a12 := a11.set rpAddr (.inl (treeNodeBase + 4 * u + 3))
  let a13 := a12.set rpLu (.inr ((subTree u).maxSide hd))
  let a14 := a13.set rpTmp (.inl 4)
  let a15 := a14.set rpAddr (.inl (4 * v))
  let a16 := a15.set rpAddr (.inl (treeNodeBase + 4 * v))
  let a17 := a16.set rpTmp (.inl 3)
  let a18 := a17.set rpAddr (.inl (treeNodeBase + 4 * v + 3))
  let a19 := a18.set rpLv (.inr ((subTree v).maxSide hd))
  let a20 := a19.set rpRowU (.inl (u * d))
  let a21 := a20.set rpRowU (.inl (treeCtrBase + u * d))
  let a22 := a21.set rpRowV (.inl (v * d))
  let a23 := a22.set rpRowV (.inl (treeCtrBase + v * d))
  have e1 := exec_rConstNat rpTmp 1 x
  have e2 : RExecWithin rWSPD (rNatSub rpSP rpSP rpTmp) a1 a2 1 := by
    have hsp1 : a1.regs rpSP = .inl (init.length + 1) := by
      dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hSP]
    simpa [a2] using exec_rNatSub (d := rpSP) hsp1 (rdata_set_regs_self _ _ _)
  have e3 : RExecWithin rWSPD (rNatAdd rpAddr rpSP rpSP) a2 a3 1 := by
    simpa [a3, h2sp] using exec_rNatAdd (d := rpAddr) (x := a2) (rdata_set_regs_self _ _ _)
      (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin rWSPD (rNatAdd rpAddr rwStack rpAddr) a3 a4 1 :=
    exec_rNatAdd (by dsimp [a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                     exact hStk)
      (rdata_set_regs_self _ _ _)
  have e5 : RExecWithin rWSPD (rLoad rpU rpAddr) a4 a5 1 := by
    simpa [a5, a4, a3, a2, a1, hTopAt.1] using
      exec_rLoad (d := rpU) (a := rpAddr) (x := a4) (rdata_set_regs_self _ _ _)
  have e6 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) a5 a6 1 :=
    exec_rNatAdd
      (by dsimp [a5]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _)
      (by dsimp [a5, a4, a3, a2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _)
  have e7 : RExecWithin rWSPD (rLoad rpV rpAddr) a6 a7 1 := by
    simpa [a7, a6, a5, a4, a3, a2, a1, hTopAt.2] using
      exec_rLoad (d := rpV) (a := rpAddr) (x := a6) (rdata_set_regs_self _ _ _)
  have e8 := exec_rConstNat rpTmp 4 a7
  have e9 : RExecWithin rWSPD (rNatMul rpAddr rpU rpTmp) a8 a9 1 := by
    have hu8 : a8.regs rpU = .inl u := by
      dsimp [a8, a7, a6]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    simpa [a9, h4u] using exec_rNatMul (d := rpAddr) hu8 (rdata_set_regs_self _ _ _)
  have e10 : RExecWithin rWSPD (rNatAdd rpAddr rwTreeNode rpAddr) a9 a10 1 :=
    exec_rNatAdd (by dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
                     repeat rw [rdata_set_regs_of_ne _ (by decide)]
                     exact hTN)
      (rdata_set_regs_self _ _ _)
  have e11 := exec_rConstNat rpTmp 3 a10
  have e12 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) a11 a12 1 :=
    exec_rNatAdd
      (by dsimp [a11]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _)
      (rdata_set_regs_self _ _ _)
  have e13 : RExecWithin rWSPD (rLoad rpLu rpAddr) a12 a13 1 := by
    simpa [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, hLuMem] using
      exec_rLoad (d := rpLu) (a := rpAddr) (x := a12) (rdata_set_regs_self _ _ _)
  have e14 : RExecWithin rWSPD (rConstNat rpTmp 4) a13 a14 1 := exec_rConstNat rpTmp 4 a13
  have e15 : RExecWithin rWSPD (rNatMul rpAddr rpV rpTmp) a14 a15 1 := by
    have hv14 : a14.regs rpV = .inl v := by
      dsimp [a14, a13, a12, a11, a10, a9, a8]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    simpa [a15, h4v] using exec_rNatMul (d := rpAddr) hv14 (rdata_set_regs_self _ _ _)
  have e16 : RExecWithin rWSPD (rNatAdd rpAddr rwTreeNode rpAddr) a15 a16 1 :=
    exec_rNatAdd
      (by dsimp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hTN)
      (rdata_set_regs_self _ _ _)
  have e17 : RExecWithin rWSPD (rConstNat rpTmp 3) a16 a17 1 := exec_rConstNat rpTmp 3 a16
  have e18 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) a17 a18 1 :=
    exec_rNatAdd
      (by dsimp [a17]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _)
      (rdata_set_regs_self _ _ _)
  have e19 : RExecWithin rWSPD (rLoad rpLv rpAddr) a18 a19 1 := by
    simpa [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
      hLvMem] using
      exec_rLoad (d := rpLv) (a := rpAddr) (x := a18) (rdata_set_regs_self _ _ _)
  have e20 : RExecWithin rWSPD (rNatMul rpRowU rpU rwD) a19 a20 1 :=
    exec_rNatMul
      (by dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _)
      (by dsimp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3,
            a2, a1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hD)
  have e21 : RExecWithin rWSPD (rNatAdd rpRowU rwTreeCtr rpRowU) a20 a21 1 :=
    exec_rNatAdd
      (by dsimp [a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4,
            a3, a2, a1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hTC)
      (rdata_set_regs_self _ _ _)
  have e22 : RExecWithin rWSPD (rNatMul rpRowV rpV rwD) a21 a22 1 :=
    exec_rNatMul
      (by dsimp [a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _)
      (by dsimp [a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5,
            a4, a3, a2, a1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hD)
  have e23 : RExecWithin rWSPD (rNatAdd rpRowV rwTreeCtr rpRowV) a22 a23 1 :=
    exec_rNatAdd
      (by dsimp [a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6,
            a5, a4, a3, a2, a1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hTC)
      (rdata_set_regs_self _ _ _)
  have ha23Mem : a23.mem = x.mem := rfl
  have ha23Fr : ∀ reg, reg ∉ dfsScratchRegs → a23.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6,
      a5, a4, a3, a2, a1]
    repeat rw [rdata_set_of_not_mem hreg (by decide)]
  have ha23SP : a23.regs rpSP = .inl init.length := by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6,
      a5, a4, a3]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23OC : a23.regs rwOutCnt = .inl out0.length := by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6,
      a5, a4, a3, a2, a1]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hOC
  have ha23U : a23.regs rpU = .inl u := by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23V : a23.regs rpV = .inl v := by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23Lu : a23.regs rpLu = .inr ((subTree u).maxSide hd) := by
    dsimp [a23, a22, a21, a20, a19, a18, a17, a16, a15, a14]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23Lv : a23.regs rpLv = .inr ((subTree v).maxSide hd) := by
    dsimp [a23, a22, a21, a20]
    repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23RU : a23.regs rpRowU = .inl (treeCtrBase + u * d) := by
    dsimp [a23, a22]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact rdata_set_regs_self _ _ _
  have ha23RV : a23.regs rpRowV = .inl (treeCtrBase + v * d) := rdata_set_regs_self _ _ _
  have eA : RExecWithin rWSPD wspdFindPairsDFSPopU x a13 13 :=
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
      (e10.seq (e11.seq (e12.seq e13)))))))))))
  clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23
  -- Execute `wspdSqDistCode`.
  set sqD := ∑ j : Fin d,
    (bboxCenter (subTree u).pts hwu.nonempty j - bboxCenter (subTree v).pts hwv.nonempty j) *
    (bboxCenter (subTree u).pts hwu.nonempty j - bboxCenter (subTree v).pts hwv.nonempty j)
  obtain ⟨b0, eSq, hb0Fr, hb0SqD, hb0Mem⟩ :=
    exec_wspdSqDistCode ((ha23Fr rwD (by decide)).trans hD) ha23RU ha23RV
      (fun j ↦ ha23Mem ▸ hCuMem j) (fun j ↦ ha23Mem ▸ hCvMem j)
  have hb0Lu : b0.regs rpLu = .inr ((subTree u).maxSide hd) := (hb0Fr rpLu (by decide)).trans ha23Lu
  have hb0Lv : b0.regs rpLv = .inr ((subTree v).maxSide hd) := (hb0Fr rpLv (by decide)).trans ha23Lv
  -- Compute `rpMaxL := max Lu Lv`, `rpLhs`, `rpVal1`.
  set maxL := max ((subTree u).maxSide hd) ((subTree v).maxSide hd)
  let b1 := b0.set rpMaxL (.inr maxL)
  have eb1 : RExecWithin rWSPD
      (.branch (tRealLe rpLv rpLu) (rCopy rpMaxL rpLu) (rCopy rpMaxL rpLv)) b0 b1 3 := by
    by_cases hcmp : (subTree v).maxSide hd ≤ (subTree u).maxSide hd
    · have hH := (holds_tRealLe hb0Lv hb0Lu).mpr hcmp
      have hmx : maxL = (subTree u).maxSide hd := max_eq_left hcmp
      exact (Cslib.Program.ExecWithin.branch_pos hH
        (by simpa [b1, hmx, hb0Lu] using exec_rCopy rpMaxL rpLu b0)).mono (by omega)
    · have hNH : ¬ (realRAMIS rWSPD).Holds (tRealLe rpLv rpLu) b0 := by
        rw [holds_tRealLe hb0Lv hb0Lu]; exact hcmp
      have hmx : maxL = (subTree v).maxSide hd := max_eq_right (le_of_not_ge hcmp)
      exact (Cslib.Program.ExecWithin.branch_neg hNH
        (by simpa [b1, hmx, hb0Lv] using exec_rCopy rpMaxL rpLv b0)).mono (by omega)
  let b2 := b1.set rpLhs (.inr (maxL * maxL))
  let b3 := b2.set rpLhs (.inr ((s + 2) * (s + 2) * (d : ℝ) * (maxL * maxL)))
  let b4 := b3.set rpVal1 (.inr (4 * sqD))
  have eb2 : RExecWithin rWSPD (rRealMul rpLhs rpMaxL rpMaxL) b1 b2 1 :=
    exec_rRealMul (rdata_set_regs_self _ _ _) (rdata_set_regs_self _ _ _)
  have eb3 : RExecWithin rWSPD (rRealMul rpLhs rpCoef rpLhs) b2 b3 1 :=
    exec_rRealMul
      (by dsimp [b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hb0Fr rpCoef (by decide)).trans ((ha23Fr rpCoef (by decide)).trans hCoef))
      (rdata_set_regs_self _ _ _)
  have eb4 : RExecWithin rWSPD (rRealMul rpVal1 rpFour rpSqD) b3 b4 1 :=
    exec_rRealMul
      (by dsimp [b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hb0Fr rpFour (by decide)).trans ((ha23Fr rpFour (by decide)).trans hFour))
      (by dsimp [b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hb0SqD)
  have hb4Mem : b4.mem = x.mem := hb0Mem.trans ha23Mem
  have hb4Fr : ∀ reg, reg ∉ dfsScratchRegs → b4.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_of_not_mem hreg (by decide)]
    exact (hb0Fr reg (fun hm ↦ hreg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))).trans (ha23Fr reg hreg)
  have hb4SP : b4.regs rpSP = .inl init.length := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact (hb0Fr rpSP (by decide)).trans ha23SP
  have hb4OC : b4.regs rwOutCnt = .inl out0.length := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact (hb0Fr rwOutCnt (by decide)).trans ha23OC
  have hb4U : b4.regs rpU = .inl u := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact (hb0Fr rpU (by decide)).trans ha23U
  have hb4V : b4.regs rpV = .inl v := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact (hb0Fr rpV (by decide)).trans ha23V
  have hb4Lu : b4.regs rpLu = .inr ((subTree u).maxSide hd) := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hb0Lu
  have hb4Lv : b4.regs rpLv = .inr ((subTree v).maxSide hd) := by
    dsimp [b4, b3, b2, b1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
    exact hb0Lv
  have hb4Lhs : b4.regs rpLhs = .inr ((s + 2) * (s + 2) * (d : ℝ) * (maxL * maxL)) := by
    dsimp [b4]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
  have hb4V1 : b4.regs rpVal1 = .inr (4 * sqD) := rdata_set_regs_self _ _ _
  clear_value b1 b2 b3 b4
  have hPref : RExecWithin rWSPD (.seq wspdFindPairsDFSPopU wspdFindPairsDFSDist)
      x b4 (11 * d + 33) := by
    have eB : RExecWithin rWSPD wspdFindPairsDFSDist a13 b4 (11 * d + 20) :=
      (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (e20.seq (e21.seq
        (e22.seq (e23.seq (eSq.seq (eb1.seq (eb2.seq (eb3.seq eb4)))))))))))))).mono (by omega)
    exact (eA.seq eB).mono (by omega)
  -- Execute the separation / split branch.
  have hSepIff : isPairSeparated hd s (subTree u) (subTree v) ↔
      (s + 2) * (s + 2) * (d : ℝ) * (maxL * maxL) ≤ 4 * sqD :=
    isPairSeparated_iff_sq hd hs hwu hwv
  have hBranch : ∃ (y : RData rWSPD) (stk1 out1 : List (ℕ × ℕ)),
      RExecWithin rWSPD wspdFindPairsDFSBranch b4 y 23 ∧
      (∀ reg, reg ∉ dfsScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rpSP = .inl stk1.length ∧
      y.regs rwOutCnt = .inl out1.length ∧
      (∀ a, a < stackBase ∨ (stackBase + 2 * (maxD + 2) ≤ a ∧ a < outPairsBase + 2 * out0.length) ∨
        outPairsBase + 2 * out1.length ≤ a → y.mem a = x.mem a) ∧
      StackAt y.mem stackBase stk1 ∧
      OutPairsAt y.mem outPairsBase out1 ∧
      (∀ uv ∈ stk1, uv.1 < nextNode ∧ uv.2 < nextNode) ∧
      (∀ uv ∈ out1, uv ∈ out0 ∨ (uv.1 < nextNode ∧ uv.2 < nextNode)) ∧
      out0.length ≤ out1.length ∧
      StackDepthBound subTree maxD stk1 ∧
      dfsPops hd s subTree stk1 + 1 = dfsPops hd s subTree (init ++ [(u, v)]) ∧
      (out1.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
          dfsExpectedPairs hd s subTree stk1 =
        (out0.map fun uv ↦ ((subTree uv.1).pts, (subTree uv.2).pts)) ++
          dfsExpectedPairs hd s subTree (init ++ [(u, v)]) := by
    by_cases hSep : isPairSeparated hd s (subTree u) (subTree v)
    · -- Branch 1: separated — emit `(u, v)` to `outPairs`.
      have hH : (realRAMIS rWSPD).Holds (tRealLe rpLhs rpVal1) b4 :=
        (holds_tRealLe hb4Lhs hb4V1).mpr (hSepIff.mp hSep)
      have h2oc : out0.length + out0.length = 2 * out0.length := by omega
      let c1 := b4.set rpAddr (.inl (2 * out0.length))
      let c2 := c1.set rpAddr (.inl (outPairsBase + 2 * out0.length))
      let c3 := c2.write (outPairsBase + 2 * out0.length) (.inl u)
      let c4 := c3.set rpTmp (.inl 1)
      let c5 := c4.set rpAddr (.inl (outPairsBase + 2 * out0.length + 1))
      let c6 := c5.write (outPairsBase + 2 * out0.length + 1) (.inl v)
      let c7 := c6.set rwOutCnt (.inl (out0.length + 1))
      have ec1 : RExecWithin rWSPD (rNatAdd rpAddr rwOutCnt rwOutCnt) b4 c1 1 := by
        simpa [c1, h2oc] using exec_rNatAdd (d := rpAddr) hb4OC hb4OC
      have ec2 : RExecWithin rWSPD (rNatAdd rpAddr rwOutPairs rpAddr) c1 c2 1 :=
        exec_rNatAdd (by dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide)]
                         exact (hb4Fr rwOutPairs (by decide)).trans hOutP)
          (rdata_set_regs_self _ _ _)
      have ec3 : RExecWithin rWSPD (rStore rpAddr rpU) c2 c3 1 := by
        have hu2 : c2.regs rpU = .inl u := by
          dsimp [c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hb4U
        simpa [c3, hu2] using
          exec_rStore (a := rpAddr) (s := rpU) (x := c2) (rdata_set_regs_self _ _ _)
      have ec4 := exec_rConstNat rpTmp 1 c3
      have ec5 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c4 c5 1 :=
        exec_rNatAdd (by dsimp [c4, c3]; rw [rdata_set_regs_of_ne _ (by decide)]
                         dsimp [c2]; exact rdata_set_regs_self _ _ _)
          (rdata_set_regs_self _ _ _)
      have ec6 : RExecWithin rWSPD (rStore rpAddr rpV) c5 c6 1 := by
        have hv5 : c5.regs rpV = .inl v := by
          dsimp [c5, c4, c3, c2, c1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact hb4V
        simpa [c6, hv5] using
          exec_rStore (a := rpAddr) (s := rpV) (x := c5) (rdata_set_regs_self _ _ _)
      have ec7 : RExecWithin rWSPD (rNatAdd rwOutCnt rwOutCnt rpTmp) c6 c7 1 :=
        exec_rNatAdd
          (by dsimp [c6, c5, c4, c3, c2, c1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact hb4OC)
          (by dsimp [c6, c5]; rw [rdata_set_regs_of_ne _ (by decide)]
              exact rdata_set_regs_self _ _ _)
      have hc7MemO : ∀ a, a < outPairsBase + 2 * out0.length ∨
          outPairsBase + 2 * out0.length + 2 ≤ a → c7.mem a = x.mem a := fun a ha ↦ by
        dsimp [c7, c6, c5, c4, c3, c2, c1]
        repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
        exact congrFun hb4Mem a
      have hc7W0 : c7.mem (outPairsBase + 2 * out0.length) = .inl u := by
        dsimp [c7, c6, c5, c4, c3]
        repeat (first
          | rw [rdata_set_mem]
          | rw [rdata_write_mem_of_ne _ (by omega)]
          | rw [rdata_write_mem_self])
      have hc7W1 : c7.mem (outPairsBase + 2 * out0.length + 1) = .inl v := by
        dsimp [c7, c6]; exact rdata_write_mem_self _ _ _
      refine ⟨c7, init, out0 ++ [(u, v)],
        (Cslib.Program.ExecWithin.branch_pos hH
          (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq ec7))))))).mono (by omega),
        fun reg hreg ↦ by
          dsimp [c7, c6, c5, c4, c3, c2, c1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
          exact hb4Fr reg hreg,
        by dsimp [c7, c6, c5, c4, c3, c2, c1]
           repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
           exact hb4SP,
        by simp [c7],
        fun a ha ↦ hc7MemO a (by simp only [List.length_append, List.length_singleton] at ha
                                 rcases ha with h | ⟨_, h⟩ | h <;> omega),
        fun i hi ↦ by
          have hP := hStkAt i (by simp; omega)
          rw [List.getElem_append_left hi] at hP
          exact ⟨(hc7MemO _ (Or.inl (by omega))).trans hP.1,
            (hc7MemO _ (Or.inl (by omega))).trans hP.2⟩,
        fun k hk ↦ by
          simp only [List.length_append, List.length_singleton] at hk
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · rw [List.getElem_append_left hlt]
            exact ⟨(hc7MemO _ (Or.inl (by omega))).trans (hOutAt k hlt).1,
              (hc7MemO _ (Or.inl (by omega))).trans (hOutAt k hlt).2⟩
          · rw [List.getElem_append_right le_rfl]
            simpa using ⟨hc7W0, hc7W1⟩,
        fun uv huv ↦ hInBnd uv (List.mem_append_left _ huv),
        fun uv huv ↦ by
          rcases List.mem_append.mp huv with h0 | h1
          · exact Or.inl h0
          · rw [List.mem_singleton] at h1; subst h1; exact Or.inr ⟨huLt, hvLt⟩,
        by simp,
        fun i hi ↦ by
          have h := hDepth i (by simp; omega)
          simpa [List.getElem_append_left hi] using h,
        by simp only [dfsPops, List.map_append, List.map_singleton, List.sum_append,
             List.sum_singleton, findPairs_of_sep hd hSep, List.length_singleton],
        by simp only [dfsExpectedPairs, List.reverse_append, List.reverse_singleton,
             List.singleton_append, List.map_cons, List.map_nil, List.flatten_cons,
             List.map_append, findPairs_of_sep hd hSep, List.append_assoc]⟩
    · -- Branch 2: not separated — split whichever of `u, v` has larger `maxSide`.
      have hNH : ¬ (realRAMIS rWSPD).Holds (tRealLe rpLhs rpVal1) b4 := by
        rw [holds_tRealLe hb4Lhs hb4V1]; exact fun h ↦ hSep (hSepIff.mpr h)
      by_cases hCmp : (subTree v).maxSide hd ≤ (subTree u).maxSide hd
      · -- Split `u` (must be internal!).
        have hH2 : (realRAMIS rWSPD).Holds (tRealLe rpLv rpLu) b4 :=
          (holds_tRealLe hb4Lv hb4Lu).mpr hCmp
        cases hSubU : subTree u with
        | leaf p Bu =>
          exfalso
          cases hSubV : subTree v with
          | leaf q Bv =>
            rw [hSubU, hSubV] at hSep
            exact hSep (isPairSeparated_of_leaves hd)
          | node P B vl vr =>
            rw [hSubU, SplitTree.maxSide_leaf, hSubV] at hCmp
            rw [hSubV] at hwv
            have hpos := SplitTree.maxSide_pos_of_node hwv
            linarith
        | node Pu Bu ulTree urTree =>
          rw [hSubU] at hMatchU
          obtain ⟨ul, ur, hulLt, hurLt, _, hUlMem, hUrMem, hSubUl, hSubUr⟩ := hMatchU
          have hDepthU : (subTree u).depth = 1 + max ulTree.depth urTree.depth := by
            rw [hSubU]; rfl
          let c1 := b4.set rpTmp (.inl 4)
          let c2 := c1.set rpAddr (.inl (4 * u))
          let c3 := c2.set rpAddr (.inl (treeNodeBase + 4 * u))
          let c4 := c3.set rpTmp (.inl 1)
          let c5 := c4.set rpAddr (.inl (treeNodeBase + 4 * u + 1))
          let c6 := c5.set rpC1 (.inl ul)
          let c7 := c6.set rpAddr (.inl (treeNodeBase + 4 * u + 2))
          let c8 := c7.set rpC2 (.inl ur)
          let c9 := c8.set rpAddr (.inl (2 * init.length))
          let c10 := c9.set rpAddr (.inl (stackBase + 2 * init.length))
          let c11 := c10.write (stackBase + 2 * init.length) (.inl ur)
          let c12 := c11.set rpAddr (.inl (stackBase + 2 * init.length + 1))
          let c13 := c12.write (stackBase + 2 * init.length + 1) (.inl v)
          let c14 := c13.set rpAddr (.inl (stackBase + 2 * init.length + 2))
          let c15 := c14.write (stackBase + 2 * init.length + 2) (.inl ul)
          let c16 := c15.set rpAddr (.inl (stackBase + 2 * init.length + 3))
          let c17 := c16.write (stackBase + 2 * init.length + 3) (.inl v)
          let c18 := c17.set rpTmp (.inl 2)
          let c19 := c18.set rpSP (.inl (init.length + 2))
          have ec1 := exec_rConstNat rpTmp 4 b4
          have ec2 : RExecWithin rWSPD (rNatMul rpAddr rpU rpTmp) c1 c2 1 := by
            have hu1 : c1.regs rpU = .inl u := by
              dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide), hb4U]
            simpa [c2, h4u] using exec_rNatMul (d := rpAddr) hu1 (rdata_set_regs_self _ _ _)
          have ec3 : RExecWithin rWSPD (rNatAdd rpAddr rwTreeNode rpAddr) c2 c3 1 :=
            exec_rNatAdd (by dsimp [c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                             exact (hb4Fr rwTreeNode (by decide)).trans hTN)
              (rdata_set_regs_self _ _ _)
          have ec4 := exec_rConstNat rpTmp 1 c3
          have ec5 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c4 c5 1 :=
            exec_rNatAdd (by dsimp [c4]; rw [rdata_set_regs_of_ne _ (by decide)]
                             exact rdata_set_regs_self _ _ _)
              (rdata_set_regs_self _ _ _)
          have ec6 : RExecWithin rWSPD (rLoad rpC1 rpAddr) c5 c6 1 := by
            have hm : c5.mem (treeNodeBase + 4 * u + 1) = .inl ul := by
              dsimp [c5, c4, c3, c2, c1]; rw [hb4Mem]; exact hUlMem
            simpa [c6, hm] using
              exec_rLoad (d := rpC1) (a := rpAddr) (x := c5) (rdata_set_regs_self _ _ _)
          have ec7 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c6 c7 1 := by
            have ha : c6.regs rpAddr = .inl (treeNodeBase + 4 * u + 1) := by
              dsimp [c6]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
            have ht : c6.regs rpTmp = .inl 1 := by
              dsimp [c6, c5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact rdata_set_regs_self _ _ _
            have heq : treeNodeBase + 4 * u + 1 + 1 = treeNodeBase + 4 * u + 2 := by omega
            simpa [c7, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec8 : RExecWithin rWSPD (rLoad rpC2 rpAddr) c7 c8 1 := by
            have hm : c7.mem (treeNodeBase + 4 * u + 2) = .inl ur := by
              dsimp [c7, c6, c5, c4, c3, c2, c1]; rw [hb4Mem]; exact hUrMem
            simpa [c8, hm] using
              exec_rLoad (d := rpC2) (a := rpAddr) (x := c7) (rdata_set_regs_self _ _ _)
          have ec9 : RExecWithin rWSPD (rNatAdd rpAddr rpSP rpSP) c8 c9 1 := by
            have hsp8 : c8.regs rpSP = .inl init.length := by
              dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hb4SP
            simpa [c9, h2sp] using exec_rNatAdd (d := rpAddr) hsp8 hsp8
          have ec10 : RExecWithin rWSPD (rNatAdd rpAddr rwStack rpAddr) c9 c10 1 :=
            exec_rNatAdd (by dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
                             repeat rw [rdata_set_regs_of_ne _ (by decide)]
                             exact (hb4Fr rwStack (by decide)).trans hStk)
              (rdata_set_regs_self _ _ _)
          have ec11 : RExecWithin rWSPD (rStore rpAddr rpC2) c10 c11 1 := by
            have h2 : c10.regs rpC2 = .inl ur := by
              dsimp [c10, c9]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact rdata_set_regs_self _ _ _
            simpa [c11, h2] using
              exec_rStore (a := rpAddr) (s := rpC2) (x := c10) (rdata_set_regs_self _ _ _)
          have ec12 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c11 c12 1 :=
            exec_rNatAdd
              (by dsimp [c11]; exact rdata_set_regs_self _ _ _)
              (by dsimp [c11, c10, c9, c8, c7, c6, c5]
                  repeat rw [rdata_set_regs_of_ne _ (by decide)]
                  exact rdata_set_regs_self _ _ _)
          have ec13 : RExecWithin rWSPD (rStore rpAddr rpV) c12 c13 1 := by
            have hv12 : c12.regs rpV = .inl v := by
              dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hb4V
            simpa [c13, hv12] using
              exec_rStore (a := rpAddr) (s := rpV) (x := c12) (rdata_set_regs_self _ _ _)
          have ec14 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c13 c14 1 := by
            have ha : c13.regs rpAddr = .inl (stackBase + 2 * init.length + 1) := by
              dsimp [c13]; exact rdata_set_regs_self _ _ _
            have ht : c13.regs rpTmp = .inl 1 := by
              dsimp [c13, c12, c11, c10, c9, c8, c7, c6, c5]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            have heq : stackBase + 2 * init.length + 1 + 1 = stackBase + 2 * init.length + 2 := by
              omega
            simpa [c14, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec15 : RExecWithin rWSPD (rStore rpAddr rpC1) c14 c15 1 := by
            have h1 : c14.regs rpC1 = .inl ul := by
              dsimp [c14, c13, c12, c11, c10, c9, c8, c7]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            simpa [c15, h1] using
              exec_rStore (a := rpAddr) (s := rpC1) (x := c14) (rdata_set_regs_self _ _ _)
          have ec16 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c15 c16 1 := by
            have ha : c15.regs rpAddr = .inl (stackBase + 2 * init.length + 2) := by
              dsimp [c15]; exact rdata_set_regs_self _ _ _
            have ht : c15.regs rpTmp = .inl 1 := by
              dsimp [c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            have heq : stackBase + 2 * init.length + 2 + 1 = stackBase + 2 * init.length + 3 := by
              omega
            simpa [c16, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec17 : RExecWithin rWSPD (rStore rpAddr rpV) c16 c17 1 := by
            have hv16 : c16.regs rpV = .inl v := by
              dsimp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hb4V
            simpa [c17, hv16] using
              exec_rStore (a := rpAddr) (s := rpV) (x := c16) (rdata_set_regs_self _ _ _)
          have ec18 := exec_rConstNat rpTmp 2 c17
          have ec19 : RExecWithin rWSPD (rNatAdd rpSP rpSP rpTmp) c18 c19 1 :=
            exec_rNatAdd
              (by dsimp [c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
                    c2, c1]
                  repeat rw [rdata_set_regs_of_ne _ (by decide)]
                  exact hb4SP)
              (rdata_set_regs_self _ _ _)
          have hc19MemO : ∀ a, a < stackBase + 2 * init.length ∨
              stackBase + 2 * init.length + 4 ≤ a → c19.mem a = x.mem a := fun a ha ↦ by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
              c2, c1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact congrFun hb4Mem a
          have hc19W0 : c19.mem (stackBase + 2 * init.length) = .inl ur := by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W1 : c19.mem (stackBase + 2 * init.length + 1) = .inl v := by
            dsimp [c19, c18, c17, c16, c15, c14, c13]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W2 : c19.mem (stackBase + 2 * init.length + 2) = .inl ul := by
            dsimp [c19, c18, c17, c16, c15]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W3 : c19.mem (stackBase + 2 * init.length + 3) = .inl v := by
            dsimp [c19, c18, c17]; exact rdata_write_mem_self _ _ _
          have hc19Fr : ∀ reg, reg ∉ dfsScratchRegs → c19.regs reg = x.regs reg :=
            fun reg hreg ↦ by
              dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
                c2, c1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
              exact hb4Fr reg hreg
          have hc19SP : c19.regs rpSP = .inl (init.length + 2) := rdata_set_regs_self _ _ _
          have hc19OC : c19.regs rwOutCnt = .inl out0.length := by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
              c2, c1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hb4OC
          have eL1 := ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq (ec8.seq
            (ec9.seq ec10))))))))
          have eL2 := ec11.seq (ec12.seq (ec13.seq (ec14.seq (ec15.seq (ec16.seq (ec17.seq
            (ec18.seq ec19)))))))
          clear_value c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
          have hSplitEq : findPairs hd s (subTree u) (subTree v) =
              findPairs hd s (subTree ul) (subTree v) ++
                findPairs hd s (subTree ur) (subTree v) := by
            rw [hSubUl, hSubUr, hSubU]
            exact findPairs_of_split_left hd (hSubU ▸ hSep) (hSubU ▸ hCmp)
          have hPosL := findPairs_length_pos hd s (subTree ul) (subTree v)
          have hPosR := findPairs_length_pos hd s (subTree ur) (subTree v)
          refine ⟨c19, init ++ [(ur, v), (ul, v)], out0,
            (Cslib.Program.ExecWithin.branch_neg hNH
              (Cslib.Program.ExecWithin.branch_pos hH2 (eL1.seq eL2))).mono (by omega),
            hc19Fr, by simpa using hc19SP, hc19OC,
            fun a ha ↦ hc19MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega),
            fun i hi ↦ by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi
              by_cases hlt : i < init.length
              · rw [List.getElem_append_left hlt]
                have hP := hStkAt i (by simp; omega)
                rw [List.getElem_append_left hlt] at hP
                exact ⟨(hc19MemO _ (Or.inl (by omega))).trans hP.1,
                  (hc19MemO _ (Or.inl (by omega))).trans hP.2⟩
              · by_cases heq : i = init.length
                · subst heq
                  rw [List.getElem_append_right le_rfl]
                  simpa using ⟨hc19W0, hc19W1⟩
                · have heq2 : i = init.length + 1 := by omega
                  subst heq2
                  rw [List.getElem_append_right (by omega)]
                  have hAddr : stackBase + 2 * (init.length + 1) =
                      stackBase + 2 * init.length + 2 := by omega
                  have hAddr2 : stackBase + 2 * init.length + 2 + 1 =
                      stackBase + 2 * init.length + 3 := by omega
                  have hsub : init.length + 1 - init.length = 1 := by omega
                  rw [hAddr, hAddr2]
                  simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
                  exact ⟨hc19W2, hc19W3⟩,
            fun k hk ↦ ⟨(hc19MemO _ (Or.inr (by omega))).trans (hOutAt k hk).1,
              (hc19MemO _ (Or.inr (by omega))).trans (hOutAt k hk).2⟩,
            fun uv huv ↦ by
              rcases List.mem_append.mp huv with h0 | h1
              · exact hInBnd uv (List.mem_append_left _ h0)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl
                · exact ⟨hurLt, hvLt⟩
                · exact ⟨hulLt, hvLt⟩,
            fun uv huv ↦ Or.inl huv,
            le_rfl,
            fun i hi ↦ by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi
              have hTop := hDepth init.length (by simp)
              simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton] at hTop
              by_cases hlt : i < init.length
              · rw [List.getElem_append_left hlt]
                have hP := hDepth i (by simp; omega)
                simpa [List.getElem_append_left hlt] using hP
              · by_cases heq : i = init.length
                · subst heq
                  rw [List.getElem_append_right le_rfl]
                  simp only [Nat.sub_self, List.getElem_cons_zero, hSubUr]
                  omega
                · have heq2 : i = init.length + 1 := by omega
                  subst heq2
                  rw [List.getElem_append_right (by omega)]
                  have hsub : init.length + 1 - init.length = 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, hSubUl]
                  omega,
            by simp only [dfsPops, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                 List.sum_cons, List.sum_nil, hSplitEq, List.length_append]
               omega,
            by simp only [dfsExpectedPairs, List.reverse_append, List.reverse_cons,
                 List.reverse_nil, List.nil_append, List.cons_append,
                 List.map_cons, List.flatten_cons, hSplitEq, List.append_assoc]⟩
      · -- Split `v` (must be internal!).
        have hNH2 : ¬ (realRAMIS rWSPD).Holds (tRealLe rpLv rpLu) b4 := by
          rw [holds_tRealLe hb4Lv hb4Lu]; exact hCmp
        cases hSubV : subTree v with
        | leaf q Bv =>
          exfalso
          have hv0 : (subTree v).maxSide hd = 0 := by
            rw [hSubV]; exact SplitTree.maxSide_leaf hd q Bv
          have hu0 : 0 ≤ (subTree u).maxSide hd := by
            rw [SplitTree.maxSide_eq hd hwu.nonempty]; exact bboxMaxSide_nonneg hd hwu.nonempty
          linarith
        | node Pv Bv vlTree vrTree =>
          rw [hSubV] at hMatchV
          obtain ⟨vl, vr, hvlLt, hvrLt, _, hVlMem, hVrMem, hSubVl, hSubVr⟩ := hMatchV
          have hDepthV : (subTree v).depth = 1 + max vlTree.depth vrTree.depth := by
            rw [hSubV]; rfl
          let c1 := b4.set rpTmp (.inl 4)
          let c2 := c1.set rpAddr (.inl (4 * v))
          let c3 := c2.set rpAddr (.inl (treeNodeBase + 4 * v))
          let c4 := c3.set rpTmp (.inl 1)
          let c5 := c4.set rpAddr (.inl (treeNodeBase + 4 * v + 1))
          let c6 := c5.set rpC1 (.inl vl)
          let c7 := c6.set rpAddr (.inl (treeNodeBase + 4 * v + 2))
          let c8 := c7.set rpC2 (.inl vr)
          let c9 := c8.set rpAddr (.inl (2 * init.length))
          let c10 := c9.set rpAddr (.inl (stackBase + 2 * init.length))
          let c11 := c10.write (stackBase + 2 * init.length) (.inl u)
          let c12 := c11.set rpAddr (.inl (stackBase + 2 * init.length + 1))
          let c13 := c12.write (stackBase + 2 * init.length + 1) (.inl vr)
          let c14 := c13.set rpAddr (.inl (stackBase + 2 * init.length + 2))
          let c15 := c14.write (stackBase + 2 * init.length + 2) (.inl u)
          let c16 := c15.set rpAddr (.inl (stackBase + 2 * init.length + 3))
          let c17 := c16.write (stackBase + 2 * init.length + 3) (.inl vl)
          let c18 := c17.set rpTmp (.inl 2)
          let c19 := c18.set rpSP (.inl (init.length + 2))
          have ec1 := exec_rConstNat rpTmp 4 b4
          have ec2 : RExecWithin rWSPD (rNatMul rpAddr rpV rpTmp) c1 c2 1 := by
            have hv1 : c1.regs rpV = .inl v := by
              dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide), hb4V]
            simpa [c2, h4v] using exec_rNatMul (d := rpAddr) hv1 (rdata_set_regs_self _ _ _)
          have ec3 : RExecWithin rWSPD (rNatAdd rpAddr rwTreeNode rpAddr) c2 c3 1 :=
            exec_rNatAdd (by dsimp [c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
                             exact (hb4Fr rwTreeNode (by decide)).trans hTN)
              (rdata_set_regs_self _ _ _)
          have ec4 := exec_rConstNat rpTmp 1 c3
          have ec5 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c4 c5 1 :=
            exec_rNatAdd (by dsimp [c4]; rw [rdata_set_regs_of_ne _ (by decide)]
                             exact rdata_set_regs_self _ _ _)
              (rdata_set_regs_self _ _ _)
          have ec6 : RExecWithin rWSPD (rLoad rpC1 rpAddr) c5 c6 1 := by
            have hm : c5.mem (treeNodeBase + 4 * v + 1) = .inl vl := by
              dsimp [c5, c4, c3, c2, c1]; rw [hb4Mem]; exact hVlMem
            simpa [c6, hm] using
              exec_rLoad (d := rpC1) (a := rpAddr) (x := c5) (rdata_set_regs_self _ _ _)
          have ec7 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c6 c7 1 := by
            have ha : c6.regs rpAddr = .inl (treeNodeBase + 4 * v + 1) := by
              dsimp [c6]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
            have ht : c6.regs rpTmp = .inl 1 := by
              dsimp [c6, c5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact rdata_set_regs_self _ _ _
            have heq : treeNodeBase + 4 * v + 1 + 1 = treeNodeBase + 4 * v + 2 := by omega
            simpa [c7, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec8 : RExecWithin rWSPD (rLoad rpC2 rpAddr) c7 c8 1 := by
            have hm : c7.mem (treeNodeBase + 4 * v + 2) = .inl vr := by
              dsimp [c7, c6, c5, c4, c3, c2, c1]; rw [hb4Mem]; exact hVrMem
            simpa [c8, hm] using
              exec_rLoad (d := rpC2) (a := rpAddr) (x := c7) (rdata_set_regs_self _ _ _)
          have ec9 : RExecWithin rWSPD (rNatAdd rpAddr rpSP rpSP) c8 c9 1 := by
            have hsp8 : c8.regs rpSP = .inl init.length := by
              dsimp [c8, c7, c6, c5, c4, c3, c2, c1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hb4SP
            simpa [c9, h2sp] using exec_rNatAdd (d := rpAddr) hsp8 hsp8
          have ec10 : RExecWithin rWSPD (rNatAdd rpAddr rwStack rpAddr) c9 c10 1 :=
            exec_rNatAdd (by dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1]
                             repeat rw [rdata_set_regs_of_ne _ (by decide)]
                             exact (hb4Fr rwStack (by decide)).trans hStk)
              (rdata_set_regs_self _ _ _)
          have ec11 : RExecWithin rWSPD (rStore rpAddr rpU) c10 c11 1 := by
            have hu10 : c10.regs rpU = .inl u := by
              dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
              repeat rw [rdata_set_regs_of_ne _ (by decide)]
              exact hb4U
            simpa [c11, hu10] using
              exec_rStore (a := rpAddr) (s := rpU) (x := c10) (rdata_set_regs_self _ _ _)
          have ec12 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c11 c12 1 :=
            exec_rNatAdd
              (by dsimp [c11]; exact rdata_set_regs_self _ _ _)
              (by dsimp [c11, c10, c9, c8, c7, c6, c5]
                  repeat rw [rdata_set_regs_of_ne _ (by decide)]
                  exact rdata_set_regs_self _ _ _)
          have ec13 : RExecWithin rWSPD (rStore rpAddr rpC2) c12 c13 1 := by
            have h2 : c12.regs rpC2 = .inl vr := by
              dsimp [c12, c11, c10, c9]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            simpa [c13, h2] using
              exec_rStore (a := rpAddr) (s := rpC2) (x := c12) (rdata_set_regs_self _ _ _)
          have ec14 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c13 c14 1 := by
            have ha : c13.regs rpAddr = .inl (stackBase + 2 * init.length + 1) := by
              dsimp [c13]; exact rdata_set_regs_self _ _ _
            have ht : c13.regs rpTmp = .inl 1 := by
              dsimp [c13, c12, c11, c10, c9, c8, c7, c6, c5]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            have heq : stackBase + 2 * init.length + 1 + 1 = stackBase + 2 * init.length + 2 := by
              omega
            simpa [c14, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec15 : RExecWithin rWSPD (rStore rpAddr rpU) c14 c15 1 := by
            have hu14 : c14.regs rpU = .inl u := by
              dsimp [c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact hb4U
            simpa [c15, hu14] using
              exec_rStore (a := rpAddr) (s := rpU) (x := c14) (rdata_set_regs_self _ _ _)
          have ec16 : RExecWithin rWSPD (rNatAdd rpAddr rpAddr rpTmp) c15 c16 1 := by
            have ha : c15.regs rpAddr = .inl (stackBase + 2 * init.length + 2) := by
              dsimp [c15]; exact rdata_set_regs_self _ _ _
            have ht : c15.regs rpTmp = .inl 1 := by
              dsimp [c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            have heq : stackBase + 2 * init.length + 2 + 1 = stackBase + 2 * init.length + 3 := by
              omega
            simpa [c16, heq] using exec_rNatAdd (d := rpAddr) ha ht
          have ec17 : RExecWithin rWSPD (rStore rpAddr rpC1) c16 c17 1 := by
            have h1 : c16.regs rpC1 = .inl vl := by
              dsimp [c16, c15, c14, c13, c12, c11, c10, c9, c8, c7]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
              exact rdata_set_regs_self _ _ _
            simpa [c17, h1] using
              exec_rStore (a := rpAddr) (s := rpC1) (x := c16) (rdata_set_regs_self _ _ _)
          have ec18 := exec_rConstNat rpTmp 2 c17
          have ec19 : RExecWithin rWSPD (rNatAdd rpSP rpSP rpTmp) c18 c19 1 :=
            exec_rNatAdd
              (by dsimp [c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
                    c2, c1]
                  repeat rw [rdata_set_regs_of_ne _ (by decide)]
                  exact hb4SP)
              (rdata_set_regs_self _ _ _)
          have hc19MemO : ∀ a, a < stackBase + 2 * init.length ∨
              stackBase + 2 * init.length + 4 ≤ a → c19.mem a = x.mem a := fun a ha ↦ by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
              c2, c1]
            repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
            exact congrFun hb4Mem a
          have hc19W0 : c19.mem (stackBase + 2 * init.length) = .inl u := by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W1 : c19.mem (stackBase + 2 * init.length + 1) = .inl vr := by
            dsimp [c19, c18, c17, c16, c15, c14, c13]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W2 : c19.mem (stackBase + 2 * init.length + 2) = .inl u := by
            dsimp [c19, c18, c17, c16, c15]
            repeat (first
              | rw [rdata_set_mem]
              | rw [rdata_write_mem_of_ne _ (by omega)]
              | rw [rdata_write_mem_self])
          have hc19W3 : c19.mem (stackBase + 2 * init.length + 3) = .inl vl := by
            dsimp [c19, c18, c17]; exact rdata_write_mem_self _ _ _
          have hc19Fr : ∀ reg, reg ∉ dfsScratchRegs → c19.regs reg = x.regs reg :=
            fun reg hreg ↦ by
              dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
                c2, c1]
              repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
              exact hb4Fr reg hreg
          have hc19SP : c19.regs rpSP = .inl (init.length + 2) := rdata_set_regs_self _ _ _
          have hc19OC : c19.regs rwOutCnt = .inl out0.length := by
            dsimp [c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3,
              c2, c1]
            repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
            exact hb4OC
          have eR1 := ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq (ec8.seq
            (ec9.seq ec10))))))))
          have eR2 := ec11.seq (ec12.seq (ec13.seq (ec14.seq (ec15.seq (ec16.seq (ec17.seq
            (ec18.seq ec19)))))))
          clear_value c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
          have hSplitEq : findPairs hd s (subTree u) (subTree v) =
              findPairs hd s (subTree u) (subTree vl) ++
                findPairs hd s (subTree u) (subTree vr) := by
            rw [hSubVl, hSubVr, hSubV]
            exact findPairs_of_split_right hd (hSubV ▸ hSep) (hSubV ▸ hCmp)
          have hPosL := findPairs_length_pos hd s (subTree u) (subTree vl)
          have hPosR := findPairs_length_pos hd s (subTree u) (subTree vr)
          refine ⟨c19, init ++ [(u, vr), (u, vl)], out0,
            (Cslib.Program.ExecWithin.branch_neg hNH
              (Cslib.Program.ExecWithin.branch_neg hNH2 (eR1.seq eR2))).mono (by omega),
            hc19Fr, by simpa using hc19SP, hc19OC,
            fun a ha ↦ hc19MemO a (by rcases ha with h | ⟨h, _⟩ | h <;> omega),
            fun i hi ↦ by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi
              by_cases hlt : i < init.length
              · rw [List.getElem_append_left hlt]
                have hP := hStkAt i (by simp; omega)
                rw [List.getElem_append_left hlt] at hP
                exact ⟨(hc19MemO _ (Or.inl (by omega))).trans hP.1,
                  (hc19MemO _ (Or.inl (by omega))).trans hP.2⟩
              · by_cases heq : i = init.length
                · subst heq
                  rw [List.getElem_append_right le_rfl]
                  simpa using ⟨hc19W0, hc19W1⟩
                · have heq2 : i = init.length + 1 := by omega
                  subst heq2
                  rw [List.getElem_append_right (by omega)]
                  have hAddr : stackBase + 2 * (init.length + 1) =
                      stackBase + 2 * init.length + 2 := by omega
                  have hAddr2 : stackBase + 2 * init.length + 2 + 1 =
                      stackBase + 2 * init.length + 3 := by omega
                  have hsub : init.length + 1 - init.length = 1 := by omega
                  rw [hAddr, hAddr2]
                  simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
                  exact ⟨hc19W2, hc19W3⟩,
            fun k hk ↦ ⟨(hc19MemO _ (Or.inr (by omega))).trans (hOutAt k hk).1,
              (hc19MemO _ (Or.inr (by omega))).trans (hOutAt k hk).2⟩,
            fun uv huv ↦ by
              rcases List.mem_append.mp huv with h0 | h1
              · exact hInBnd uv (List.mem_append_left _ h0)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl
                · exact ⟨huLt, hvrLt⟩
                · exact ⟨huLt, hvlLt⟩,
            fun uv huv ↦ Or.inl huv,
            le_rfl,
            fun i hi ↦ by
              simp only [List.length_append, List.length_cons, List.length_nil] at hi
              have hTop := hDepth init.length (by simp)
              simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                List.getElem_singleton] at hTop
              by_cases hlt : i < init.length
              · rw [List.getElem_append_left hlt]
                have hP := hDepth i (by simp; omega)
                simpa [List.getElem_append_left hlt] using hP
              · by_cases heq : i = init.length
                · subst heq
                  rw [List.getElem_append_right le_rfl]
                  simp only [Nat.sub_self, List.getElem_cons_zero, hSubVr]
                  omega
                · have heq2 : i = init.length + 1 := by omega
                  subst heq2
                  rw [List.getElem_append_right (by omega)]
                  have hsub : init.length + 1 - init.length = 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, hSubVl]
                  omega,
            by simp only [dfsPops, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                 List.sum_cons, List.sum_nil, hSplitEq, List.length_append]
               omega,
            by simp only [dfsExpectedPairs, List.reverse_append, List.reverse_cons,
                 List.reverse_nil, List.nil_append, List.cons_append,
                 List.map_cons, List.flatten_cons, hSplitEq, List.append_assoc]⟩
  obtain ⟨y, stk1, out1, eBr, hRest⟩ := hBranch
  exact ⟨y, stk1, out1, (hPref.seq eBr).mono (by omega), hRest⟩


end Papers.arxiv_2502_17600
