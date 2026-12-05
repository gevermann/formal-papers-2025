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

public import Papers.arxiv_2502_17600.WSPDAlgorithmSubProc

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Top-Down Fair Split Tree Construction on the Real RAM (`arXiv:2502.17600`)

This module implements Stage 2 of the Callahan–Kosaraju `O_d(n log n + s^d n)` WSPD algorithm
(Lemma `callahan`, `main.tex:440-442`): driving `wspdProcessSubCode` level-by-level across dual
ping-pong coordinate/subproblem buffers in `O_d(n log(n + 2))` steps to build a complete fair
split tree in `(rwTreeNode, rwTreeCtr)` with exact node count `2 * n - 1`, and extracting the
corresponding well-formed `SplitTree d` together with the exact node-list permutation for Stage 3.

## Main definitions

- `levelScratchRegs`, `buildTreeScratchRegs`: scratch registers modified by Stage 2.
- `wspdProcessLevelCode`, `wspdBuildTreeCode`: Real-RAM Stage 2 fair split-tree builder.
- `WSPDTreeLayoutDisj`: symmetric disjointness of the Stage 2 ping-pong memory buffers.
- `WSPDTreeMemAt`: finalized flat-array tree representation read by Stage 3.
- `SplitTree.internalChildren`: preorder list of child pairs `(l, r)` of all internal nodes.

## Main results

- `exec_wspdBuildTreeCode`: executes `wspdBuildTreeCode` in
  `((130 * d + 320) * n + 20) * (Nat.log 2 (n + 2) + 1) + 20` steps and finalizes all
  `2 * n - 1` nodes.
- `extractSplitTree`: decodes the finalized flat memory into a well-formed `SplitTree d` with
  root point set `idxPtsSet pts (List.range n)`, exact `WSPDTreeMemAt` decoding, and a `List.Perm`
  relating the flat internal-node indices to `t.internalChildren`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Stage 2 driver programs -/

/-- Scratch registers clobbered by `wspdProcessLevelCode`. -/
@[expose] def levelScratchRegs : List (Fin rWSPD) :=
  rtB :: procSubScratchRegs

/-- Scratch registers clobbered by `wspdBuildTreeCode`. -/
@[expose] def buildTreeScratchRegs : List (Fin rWSPD) :=
  [rwOutCnt, rwOrd, rwOrdNext, rwSubCur, rwSubNext, rwK, rtB] ++ procSubScratchRegs

/-- Body of `wspdProcessLevelCode` handling one subproblem `rtB`. -/
@[expose] def wspdProcessLevelBody : RCode rWSPD :=
  .seq (rConstNat rtTmp 3)
  (.seq (rNatMul rtAddr rtB rtTmp)
  (.seq (rNatAdd rtAddr rwSubCur rtAddr)
  (.seq (rLoad rtCurNode rtAddr)
  (.seq (rConstNat rtTmp 1)
  (.seq (rNatAdd rtAddr rtAddr rtTmp)
  (.seq (rLoad rtOff rtAddr)
  (.seq (rNatAdd rtAddr rtAddr rtTmp)
  (.seq (rLoad rtLen rtAddr)
  (.seq wspdProcessSubCode
  (.seq (rConstNat rtTmp 1)
        (rNatAdd rtB rtB rtTmp)))))))))))

/-- Inner loop processing all `rwK` active subproblems at the current level. -/
@[expose] def wspdProcessLevelCode : RCode rWSPD :=
  .loop (tNatLt rtB rwK) wspdProcessLevelBody

/-- Stage 2 driver building the fair split tree for `n ≥ 2` points in `O_d(n log(n + 2))` steps. -/
def wspdBuildTreeCode : RCode rWSPD :=
  .seq (rConstNat rwOutCnt 0)
  (.seq (rConstNat rtTmp 0)
  (.seq (rStore rwSubCur rtTmp)
  (.seq (rConstNat rtTmp 1)
  (.seq (rNatAdd rtAddr rwSubCur rtTmp)
  (.seq (rConstNat rtTmp 0)
  (.seq (rStore rtAddr rtTmp)
  (.seq (rConstNat rtTmp 1)
  (.seq (rNatAdd rtAddr rtAddr rtTmp)
  (.seq (rStore rtAddr rwN)
  (.seq (rConstNat rwK 1)
  (.seq (rConstNat rwNextNode 1)
  (.loop (tNatLt rwOutCnt rwK)
    (.seq (rConstNat rtNextK 0)
    (.seq (rConstNat rtB 0)
    (.seq wspdProcessLevelCode
    (.seq (rCopy rtTmp rwOrd)
    (.seq (rCopy rwOrd rwOrdNext)
    (.seq (rCopy rwOrdNext rtTmp)
    (.seq (rCopy rtTmp rwSubCur)
    (.seq (rCopy rwSubCur rwSubNext)
    (.seq (rCopy rwSubNext rtTmp)
          (rCopy rwK rtNextK))))))))))))))))))))))

/-! ### Part 2: Level invariants and `O_d(n)` single-level execution -/

/-- Memory-layout disjointness predicate symmetric in `(ordBase, ordNextBase)` and
`(subCurBase, subNextBase)`. -/
@[expose] def WSPDTreeLayoutDisj (d n ordBase ordNextBase prevBase nextBase headBase tailBase
    smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase treeCtrBase : ℕ) :
    Prop :=
  n * d ≤ ordBase ∧ n * d ≤ ordNextBase ∧
  (ordBase + d * n ≤ ordNextBase ∨ ordNextBase + d * n ≤ ordBase) ∧
  ordBase + d * n ≤ prevBase ∧ ordNextBase + d * n ≤ prevBase ∧
  prevBase + d * n ≤ nextBase ∧ nextBase + d * n ≤ headBase ∧
  headBase + d ≤ tailBase ∧ tailBase + d ≤ smallBufBase ∧
  smallBufBase + n ≤ ptBktBase ∧ ptBktBase + n ≤ bktArrBase ∧
  bktArrBase + 4 * n ≤ subCurBase ∧ bktArrBase + 4 * n ≤ subNextBase ∧
  (subCurBase + 3 * n ≤ subNextBase ∨ subNextBase + 3 * n ≤ subCurBase) ∧
  subCurBase + 3 * n ≤ treeNodeBase ∧ subNextBase + 3 * n ≤ treeNodeBase ∧
  treeNodeBase + 8 * n ≤ treeCtrBase

private theorem WSPDTreeLayoutDisj.swap {d n ordBase ordNextBase prevBase nextBase headBase
    tailBase smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase
    treeCtrBase : ℕ}
    (h : WSPDTreeLayoutDisj d n ordBase ordNextBase prevBase nextBase headBase tailBase
      smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase treeCtrBase) :
    WSPDTreeLayoutDisj d n ordNextBase ordBase prevBase nextBase headBase tailBase
      smallBufBase ptBktBase bktArrBase subNextBase subCurBase treeNodeBase treeCtrBase := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  exact ⟨h2, h1, h3.symm, h5, h4, h6, h7, h8, h9, h10, h11, h13, h12, h14.symm, h16, h15, h17⟩

/-- Validity of a single active subproblem `sb` in `(mem, ordBase, pts, nextNode, maxLen)`. -/
private def SubProbValid {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value) (ordBase : ℕ)
    (pts : List (Point d)) (nextNode maxLen : ℕ) (nmeta : ℕ → NodeMeta hd)
    (sb : WSPDSubProb) : Prop :=
  2 ≤ sb.len ∧ sb.len ≤ maxLen ∧ sb.idxs.card = sb.len ∧
  sb.node < nextNode ∧ sb.off + sb.len ≤ pts.length ∧
  (nmeta sb.node).P = idxPtsSet pts sb.idxs.toList ∧
  (∀ p ∈ sb.idxs, p < pts.length) ∧
  ∃ lists : Fin d → List ℕ,
    ∀ j : Fin d,
      NatArrAt mem (ordBase + j.val * pts.length + sb.off) (lists j) ∧
      (lists j).length = sb.len ∧ (lists j).Nodup ∧
      (∀ p ∈ lists j, p < pts.length) ∧
      (lists j).toFinset = sb.idxs ∧
      (lists j).Pairwise fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0)

private theorem SubProbValid.mono {d : ℕ} {hd : 0 < d} {m₁ m₂ : ℕ → realRAM.Value} {ordBase : ℕ}
    {pts : List (Point d)} {nn₁ nn₂ maxLen : ℕ} {nmeta₁ nmeta₂ : ℕ → NodeMeta hd}
    {sb : WSPDSubProb}
    (h : SubProbValid hd m₁ ordBase pts nn₁ maxLen nmeta₁ sb)
    (hnn : nn₁ ≤ nn₂) (hnmeta : ∀ u < nn₁, nmeta₂ u = nmeta₁ u)
    (hMem : ∀ j : Fin d, ∀ a, ordBase + j.val * pts.length + sb.off ≤ a →
      a < ordBase + j.val * pts.length + sb.off + sb.len → m₂ a = m₁ a) :
    SubProbValid hd m₂ ordBase pts nn₂ maxLen nmeta₂ sb := by
  rcases h with ⟨h2, hml, hcard, hnd, hoff, hP, hbnd, lists, hlists⟩
  refine ⟨h2, hml, hcard, by omega, hoff, ?_, hbnd, lists, fun j ↦ ?_⟩
  · rw [hnmeta sb.node hnd]; exact hP
  · obtain ⟨hAt, hL, hNd, hB, hFs, hPW⟩ := hlists j
    exact ⟨hAt.agree (fun a ha1 ha2 ↦ hMem j a ha1 (by omega)), hL, hNd, hB, hFs, hPW⟩

/-- Pairwise node, index-set, and coordinate-interval disjointness of a subproblem list. -/
private def SubProbsPairwise (subs : List WSPDSubProb) : Prop :=
  ∀ (k₁ k₂ : ℕ) (h1 : k₁ < subs.length) (h2 : k₂ < subs.length), k₁ ≠ k₂ →
    (subs[k₁]'h1).node ≠ (subs[k₂]'h2).node ∧
    Disjoint (subs[k₁]'h1).idxs (subs[k₂]'h2).idxs ∧
    ((subs[k₁]'h1).off + (subs[k₁]'h1).len ≤ (subs[k₂]'h2).off ∨
      (subs[k₂]'h2).off + (subs[k₂]'h2).len ≤ (subs[k₁]'h1).off)

private theorem length_le_sum_len {L : List WSPDSubProb} (h2 : ∀ sb ∈ L, 2 ≤ sb.len) :
    L.length ≤ (L.map fun sb ↦ sb.len).sum := by
  induction L with
  | nil => simp
  | cons sb tl ih =>
    have hsb := h2 sb List.mem_cons_self
    have htl := ih fun s hs ↦ h2 s (List.mem_cons_of_mem _ hs)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem drop_map_sum_eq {α : Type*} (f : α → ℕ) (L : List α) {b : ℕ} (hb : b < L.length) :
    ((L.drop b).map f).sum = f (L[b]'hb) + ((L.drop (b + 1)).map f).sum := by
  rw [List.drop_eq_getElem_cons hb, List.map_cons, List.sum_cons]

/-- Execute `wspdProcessLevelCode` from subproblem index `b` to `subs.length` by direct induction
on `rem = subs.length - b`, giving an exact sum-of-lengths `O(d * ∑ len)` step bound. -/
private theorem exec_wspdProcessLevelLoop {d : ℕ} (hd : 0 < d)
    {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {ordBase ordNextBase prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      subCurBase subNextBase treeNodeBase treeCtrBase maxLen : ℕ}
    {subs : List WSPDSubProb}
    (hLayout : WSPDTreeLayoutDisj d pts.length ordBase ordNextBase prevBase nextBase headBase
      tailBase smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase treeCtrBase)
    (hSubsLenLe : subs.length ≤ pts.length)
    (hSubsPW : SubProbsPairwise subs) :
    ∀ (rem b : ℕ) (x : RData rWSPD) (nextNode0 : ℕ) (nmeta0 : ℕ → NodeMeta hd)
      (accSubs : List WSPDSubProb),
      rem = subs.length - b →
      ∀ (_hbLe : b ≤ subs.length),
      x.regs rwN = .inl pts.length →
      x.regs rwD = .inl d →
      x.regs rwOrd = .inl ordBase →
      x.regs rwOrdNext = .inl ordNextBase →
      x.regs rwPrev = .inl prevBase →
      x.regs rwNext = .inl nextBase →
      x.regs rwHead = .inl headBase →
      x.regs rwTail = .inl tailBase →
      x.regs rwSmallBuf = .inl smallBufBase →
      x.regs rwPtBkt = .inl ptBktBase →
      x.regs rwBktArr = .inl bktArrBase →
      x.regs rwSubCur = .inl subCurBase →
      x.regs rwSubNext = .inl subNextBase →
      x.regs rwTreeNode = .inl treeNodeBase →
      x.regs rwTreeCtr = .inl treeCtrBase →
      x.regs rwNextNode = .inl nextNode0 →
      x.regs rwK = .inl subs.length →
      x.regs rtB = .inl b →
      x.regs rtNextK = .inl accSubs.length →
      WSPDPtsAt x.mem 0 pts →
      SubProbsAt x.mem subCurBase subs →
      SubProbsAt x.mem subNextBase accSubs →
      (∀ (k : ℕ) (hk : k < subs.length), b ≤ k →
        SubProbValid hd x.mem ordBase pts nextNode0 maxLen nmeta0 (subs[k]'hk)) →
      (∀ sb' ∈ accSubs, SubProbValid hd x.mem ordNextBase pts nextNode0 (maxLen / 2) nmeta0 sb') →
      SubProbsPairwise accSubs →
      (∀ sb' ∈ accSubs, ∃ (k : ℕ) (hk : k < b),
        sb'.idxs ⊆ (subs[k]'(by omega)).idxs ∧
        (subs[k]'(by omega)).off ≤ sb'.off ∧
        sb'.off + sb'.len ≤ (subs[k]'(by omega)).off + (subs[k]'(by omega)).len) →
      (accSubs.map fun sb ↦ sb.len).sum + ((subs.drop b).map fun sb ↦ sb.len).sum ≤ pts.length →
      nextNode0 + 2 * (accSubs.map fun sb ↦ sb.len - 1).sum +
        2 * ((subs.drop b).map fun sb ↦ sb.len - 1).sum = 2 * pts.length - 1 →
      (∀ u < nextNode0,
        NodeFinalized hd x.mem treeNodeBase treeCtrBase pts nextNode0 nmeta0 u ∨
        (∃ (k : ℕ) (hk : k < subs.length), b ≤ k ∧ (subs[k]'hk).node = u) ∨
        (∃ sb' ∈ accSubs, sb'.node = u)) →
      ∃ (y : RData rWSPD) (nextNode1 : ℕ) (nmeta1 : ℕ → NodeMeta hd)
        (outSubs : List WSPDSubProb),
        RExecWithin rWSPD wspdProcessLevelCode x y
          ((130 * d + 245) * ((subs.drop b).map fun sb ↦ sb.len).sum + 74 * rem + 2) ∧
        (∀ reg, reg ∉ levelScratchRegs → y.regs reg = x.regs reg) ∧
        y.regs rwNextNode = .inl nextNode1 ∧
        y.regs rtNextK = .inl outSubs.length ∧
        nextNode0 ≤ nextNode1 ∧
        (∀ u < nextNode0, nmeta1 u = nmeta0 u) ∧
        WSPDPtsAt y.mem 0 pts ∧
        (∀ a, treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
        SubProbsAt y.mem subNextBase outSubs ∧
        (∀ sb' ∈ outSubs,
          SubProbValid hd y.mem ordNextBase pts nextNode1 (maxLen / 2) nmeta1 sb') ∧
        SubProbsPairwise outSubs ∧
        (outSubs.map fun sb ↦ sb.len).sum ≤ pts.length ∧
        nextNode1 + 2 * (outSubs.map fun sb ↦ sb.len - 1).sum = 2 * pts.length - 1 ∧
        (∀ u < nextNode1,
          NodeFinalized hd y.mem treeNodeBase treeCtrBase pts nextNode1 nmeta1 u ∨
          (∃ sb' ∈ outSubs, sb'.node = u)) := by
  intro rem
  induction rem with
  | zero =>
    intro b x nn0 nmeta0 accSubs hrem hbLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNN hK hB hNK
      hPts _ hAccAt _ hAccVal hAccPW _ hSumLe hNodeEq hCov
    have hbEq : b = subs.length := by omega
    subst hbEq
    have hDrop : subs.drop subs.length = [] := List.drop_length
    rw [hDrop] at hSumLe hNodeEq
    simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hSumLe hNodeEq
    have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rtB rwK) x := by
      rw [holds_tNatLt hB hK]; omega
    refine ⟨x, nn0, nmeta0, accSubs,
      (Cslib.Program.ExecWithin.loop_exit hNH).mono (by omega),
      fun _ _ ↦ rfl, hNN, hNK, le_rfl, fun _ _ ↦ rfl, hPts, fun _ _ ↦ rfl,
      hAccAt, hAccVal, hAccPW, hSumLe, hNodeEq, fun u hu ↦ ?_⟩
    rcases hCov u hu with hF | ⟨k, hk, hbk, _⟩ | hA
    · exact Or.inl hF
    · omega
    · exact Or.inr hA
  | succ rem' ih =>
    intro b x nn0 nmeta0 accSubs hrem hbLe hN hD hOrd hOrdNext hPrev hNext hHead hTail
      hSB hPB hBA hSC hSN hTN hTC hNN hK hB hNK hPts hSubCurAt hAccAt hRemVal hAccVal
      hAccPW hAccOrig hSumLe hNodeEq hCov
    have hbLt : b < subs.length := by omega
    have hH : (realRAMIS rWSPD).Holds (tNatLt rtB rwK) x := (holds_tNatLt hB hK).mpr hbLt
    set sb := subs[b]'hbLt
    have hSbOffEq : (subs[b]'hbLt).off = sb.off := rfl
    have hSbLenEq : (subs[b]'hbLt).len = sb.len := rfl
    have hSbAt := hSubCurAt b hbLt
    obtain ⟨hm2, hmMax, hSbCard, hSbNodeLt, hSbOffLe, hSbMeta, hSbBnd, lists0, hLists0⟩ :=
      hRemVal b hbLt le_rfl
    have h3b : b * 3 = 3 * b := Nat.mul_comm _ _
    -- Load `(rtCurNode, rtOff, rtLen) := subCur[3*b .. 3*b+2]`.
    let a1 := x.set rtTmp (.inl 3)
    let a2 := a1.set rtAddr (.inl (3 * b))
    let a3 := a2.set rtAddr (.inl (subCurBase + 3 * b))
    let a4 := a3.set rtCurNode (.inl sb.node)
    let a5 := a4.set rtTmp (.inl 1)
    let a6 := a5.set rtAddr (.inl (subCurBase + 3 * b + 1))
    let a7 := a6.set rtOff (.inl sb.off)
    let a8 := a7.set rtAddr (.inl (subCurBase + 3 * b + 2))
    let a9 := a8.set rtLen (.inl sb.len)
    have e1 : RExecWithin rWSPD (rConstNat rtTmp 3) x a1 1 := exec_rConstNat rtTmp 3 x
    have e2 : RExecWithin rWSPD (rNatMul rtAddr rtB rtTmp) a1 a2 1 := by
      have hb1 : a1.regs rtB = .inl b := by
        dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hB]
      simpa [a2, h3b] using exec_rNatMul (d := rtAddr) hb1 (rdata_set_regs_self _ _ _)
    have e3 : RExecWithin rWSPD (rNatAdd rtAddr rwSubCur rtAddr) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2, a1]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hSC)
        (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin rWSPD (rLoad rtCurNode rtAddr) a3 a4 1 := by
      simpa [a4, a3, a2, a1, hSbAt.1] using
        exec_rLoad (d := rtCurNode) (a := rtAddr) (x := a3) (rdata_set_regs_self _ _ _)
    have e5 : RExecWithin rWSPD (rConstNat rtTmp 1) a4 a5 1 := exec_rConstNat rtTmp 1 a4
    have e6 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a5 a6 1 :=
      exec_rNatAdd
        (by dsimp [a5, a4]
            repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
        (rdata_set_regs_self _ _ _)
    have e7 : RExecWithin rWSPD (rLoad rtOff rtAddr) a6 a7 1 := by
      simpa [a7, a6, a5, a4, a3, a2, a1, hSbAt.2.1] using
        exec_rLoad (d := rtOff) (a := rtAddr) (x := a6) (rdata_set_regs_self _ _ _)
    have e8 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) a7 a8 1 := by
      have ha : a7.regs rtAddr = .inl (subCurBase + 3 * b + 1) := by
        dsimp [a7]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
      have ht : a7.regs rtTmp = .inl 1 := by
        dsimp [a7, a6]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have heq : subCurBase + 3 * b + 1 + 1 = subCurBase + 3 * b + 2 := by omega
      simpa [a8, heq] using exec_rNatAdd (d := rtAddr) ha ht
    have e9 : RExecWithin rWSPD (rLoad rtLen rtAddr) a8 a9 1 := by
      simpa [a9, a8, a7, a6, a5, a4, a3, a2, a1, hSbAt.2.2] using
        exec_rLoad (d := rtLen) (a := rtAddr) (x := a8) (rdata_set_regs_self _ _ _)
    have ha9Mem : a9.mem = x.mem := rfl
    have ha9Fr : ∀ reg, reg ∉ procSubScratchRegs → a9.regs reg = x.regs reg := fun reg hreg ↦ by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
    have ha9NN : a9.regs rwNextNode = .inl nn0 := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hNN
    have ha9NK : a9.regs rtNextK = .inl accSubs.length := by
      dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hNK
    have ha9Cur : a9.regs rtCurNode = .inl sb.node := by
      dsimp [a9, a8, a7, a6, a5]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha9Off : a9.regs rtOff = .inl sb.off := by
      dsimp [a9, a8]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact rdata_set_regs_self _ _ _
    have ha9Len : a9.regs rtLen = .inl sb.len := rdata_set_regs_self _ _ _
    clear_value a1 a2 a3 a4 a5 a6 a7 a8 a9
    have hDropLen : ((subs.drop b).map fun s ↦ s.len).sum =
        sb.len + ((subs.drop (b + 1)).map fun s ↦ s.len).sum := drop_map_sum_eq _ subs hbLt
    have hDropSub : ((subs.drop b).map fun s ↦ s.len - 1).sum =
        (sb.len - 1) + ((subs.drop (b + 1)).map fun s ↦ s.len - 1).sum :=
      drop_map_sum_eq _ subs hbLt
    have hAccLenLe : accSubs.length ≤ (accSubs.map fun s ↦ s.len).sum :=
      length_le_sum_len fun s hs ↦ (hAccVal s hs).1
    have hNNBound : nn0 + 2 * (sb.len - 1) ≤ 2 * pts.length := by omega
    have hNKBound : accSubs.length + sb.len ≤ pts.length := by omega
    have hMetaCur : (nmeta0 sb.node).P = idxPtsSet pts (lists0 ⟨0, hd⟩) := by
      rw [hSbMeta]
      have hFs0 := (hLists0 ⟨0, hd⟩).2.2.2.2.1
      ext q
      rw [mem_idxPtsSet_iff (fun p hp ↦ hSbBnd p (Finset.mem_toList.mp hp)),
        mem_idxPtsSet_iff (hLists0 ⟨0, hd⟩).2.2.2.1]
      simp only [Finset.mem_toList, ← hFs0, List.mem_toFinset]
    have hSubDisj : pts.length * d ≤ ordBase ∧ pts.length * d ≤ ordNextBase ∧
        (ordBase + d * pts.length ≤ ordNextBase ∨ ordNextBase + d * pts.length ≤ ordBase) ∧
        ordBase + d * pts.length ≤ prevBase ∧ ordNextBase + d * pts.length ≤ prevBase ∧
        prevBase + d * pts.length ≤ nextBase ∧ nextBase + d * pts.length ≤ headBase ∧
        headBase + d ≤ tailBase ∧ tailBase + d ≤ smallBufBase ∧
        smallBufBase + pts.length ≤ ptBktBase ∧ ptBktBase + pts.length ≤ bktArrBase ∧
        bktArrBase + 4 * pts.length ≤ subNextBase ∧ subNextBase + 3 * pts.length ≤ treeNodeBase ∧
        treeNodeBase + 8 * pts.length ≤ treeCtrBase := by
      rcases hLayout with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, _, _, h16, h17⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h16, h17⟩
    -- Execute `wspdProcessSubCode` on subproblem `sb`.
    obtain ⟨y1, nn1, nmeta1, newFin, newSubs, eProc, hy1Fr, hy1NN, hy1NK, hnn0Le, _,
      hNewSumLe, hNewNodeEq, hMetaEq, hy1MemLo, hy1MemHi, hy1OldTree, _, hNewFinOk,
      hCurInFin, hy1NewSubsAt, hNewSubsLen, hNewSubsSpec, hNewSubsPW, hFreshCov⟩ :=
      exec_wspdProcessSubCode hd hPtsNd
        ((ha9Fr rwN (by decide)).trans hN) ((ha9Fr rwD (by decide)).trans hD)
        ((ha9Fr rwOrd (by decide)).trans hOrd) ((ha9Fr rwOrdNext (by decide)).trans hOrdNext)
        ((ha9Fr rwPrev (by decide)).trans hPrev) ((ha9Fr rwNext (by decide)).trans hNext)
        ((ha9Fr rwHead (by decide)).trans hHead) ((ha9Fr rwTail (by decide)).trans hTail)
        ((ha9Fr rwSmallBuf (by decide)).trans hSB) ((ha9Fr rwPtBkt (by decide)).trans hPB)
        ((ha9Fr rwBktArr (by decide)).trans hBA) ((ha9Fr rwSubNext (by decide)).trans hSN)
        ((ha9Fr rwTreeNode (by decide)).trans hTN) ((ha9Fr rwTreeCtr (by decide)).trans hTC)
        ha9NN ha9NK ha9Cur ha9Off ha9Len hm2 hSbOffLe hSbNodeLt hNNBound hNKBound
        (ha9Mem ▸ hPts) (fun j ↦ ha9Mem ▸ (hLists0 j).1) (fun j ↦ (hLists0 j).2.1)
        (fun j ↦ (hLists0 j).2.2.1) (fun j ↦ (hLists0 j).2.2.2.1)
        (fun j ↦ by rw [(hLists0 j).2.2.2.2.1, (hLists0 ⟨0, hd⟩).2.2.2.2.1])
        (fun j ↦ (hLists0 j).2.2.2.2.2) hMetaCur hSubDisj
    -- Increment `rtB`.
    let y2 := y1.set rtTmp (.inl 1)
    let y3 := y2.set rtB (.inl (b + 1))
    have eInc1 : RExecWithin rWSPD (rConstNat rtTmp 1) y1 y2 1 := exec_rConstNat rtTmp 1 y1
    have eInc2 : RExecWithin rWSPD (rNatAdd rtB rtB rtTmp) y2 y3 1 :=
      exec_rNatAdd
        (by dsimp [y2]; rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hy1Fr rtB (by decide)).trans ((ha9Fr rtB (by decide)).trans hB))
        (rdata_set_regs_self _ _ _)
    have hy3Mem : y3.mem = y1.mem := rfl
    have hy3Fr : ∀ reg, reg ∉ levelScratchRegs → y3.regs reg = x.regs reg := fun reg hreg ↦ by
      have hneB : reg ≠ rtB := fun heq ↦ hreg (heq ▸ List.mem_cons_self)
      have hNotP : reg ∉ procSubScratchRegs := fun hm ↦ hreg (List.mem_cons_of_mem _ hm)
      have hneT : reg ≠ rtTmp := fun heq ↦ hNotP (heq ▸ by decide)
      dsimp [y3, y2]
      rw [rdata_set_regs_of_ne _ hneB, rdata_set_regs_of_ne _ hneT]
      exact (hy1Fr reg hNotP).trans (ha9Fr reg hNotP)
    have hy3NN : y3.regs rwNextNode = .inl nn1 := by
      dsimp [y3, y2]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hy1NN
    have hy3NK : y3.regs rtNextK = .inl (accSubs ++ newSubs).length := by
      rw [List.length_append]
      dsimp [y3, y2]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hy1NK
    have hy3B : y3.regs rtB = .inl (b + 1) := rdata_set_regs_self _ _ _
    clear_value y2 y3
    have hy1MemLo' : ∀ a, a < prevBase →
        (∀ j : Fin d, a < ordNextBase + j.val * pts.length + sb.off ∨
          ordNextBase + j.val * pts.length + sb.off + sb.len ≤ a) → y1.mem a = x.mem a :=
      fun a h1 h2 ↦ (hy1MemLo a h1 h2).trans (congrFun ha9Mem a)
    have hy1MemHi' : ∀ a,
        (bktArrBase + 4 * pts.length ≤ a ∧ a < subNextBase + 3 * accSubs.length) ∨
        (subNextBase + 3 * (accSubs.length + newSubs.length) ≤ a ∧ a < treeNodeBase) ∨
        treeCtrBase + 2 * d * pts.length ≤ a → y1.mem a = x.mem a :=
      fun a ha ↦ (hy1MemHi a ha).trans (congrFun ha9Mem a)
    have hy1SubCurPres : ∀ a, subCurBase ≤ a → a < subCurBase + 3 * pts.length →
        y1.mem a = x.mem a := fun a ha1 ha2 ↦ by
      rcases hLayout with ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _, h14, h15, _, _⟩
      rcases h14 with hlt | hgt
      · exact hy1MemHi' a (Or.inl ⟨by omega, by omega⟩)
      · exact hy1MemHi' a (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hy1OrdPres : ∀ a, ordBase ≤ a → a < ordBase + d * pts.length →
        y1.mem a = x.mem a := fun a ha1 ha2 ↦ by
      rcases hLayout with ⟨_, _, hord, h4, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      refine hy1MemLo' a (by omega) fun j ↦ ?_
      have hj1 : (j.val + 1) * pts.length ≤ d * pts.length := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at hj1
      have hSbOffLe' : sb.off + sb.len ≤ pts.length := hSbOffLe
      rcases hord with hlt | hgt
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hPts3 : WSPDPtsAt y3.mem 0 pts := by
      rw [hy3Mem]
      exact hPts.agree fun a _ ha2 ↦
        hy1MemLo' a (by rcases hLayout with ⟨_, h2, _, _, h5, _⟩; omega) fun j ↦
          Or.inl (by rcases hLayout with ⟨_, h2, _⟩; omega)
    have hSubCur3 : SubProbsAt y3.mem subCurBase subs := by
      rw [hy3Mem]
      intro k hk
      have h0 := hy1SubCurPres (subCurBase + 3 * k) (by omega) (by omega)
      have h1 := hy1SubCurPres (subCurBase + 3 * k + 1) (by omega) (by omega)
      have h2 := hy1SubCurPres (subCurBase + 3 * k + 2) (by omega) (by omega)
      exact ⟨h0.trans (hSubCurAt k hk).1, h1.trans (hSubCurAt k hk).2.1,
        h2.trans (hSubCurAt k hk).2.2⟩
    have hAccNewAt : SubProbsAt y3.mem subNextBase (accSubs ++ newSubs) := by
      rw [hy3Mem]
      intro k hk
      rw [List.length_append] at hk
      by_cases hlt : k < accSubs.length
      · rw [List.getElem_append_left hlt]
        have hP : ∀ (t : ℕ), t < 3 → y1.mem (subNextBase + 3 * k + t) =
            x.mem (subNextBase + 3 * k + t) := fun t ht ↦
          hy1MemHi' _ (Or.inl ⟨by rcases hLayout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩
                                  omega, by omega⟩)
        exact ⟨(hP 0 (by omega)).trans (hAccAt k hlt).1,
          (hP 1 (by omega)).trans (hAccAt k hlt).2.1,
          (hP 2 (by omega)).trans (hAccAt k hlt).2.2⟩
      · have hge : accSubs.length ≤ k := Nat.not_lt.mp hlt
        rw [List.getElem_append_right hge]
        have hNew := hy1NewSubsAt (k - accSubs.length) (by omega)
        have hEqA : subNextBase + 3 * k = subNextBase + 3 * accSubs.length +
            3 * (k - accSubs.length) := by omega
        rw [hEqA]
        exact hNew
    have hRemVal3 : ∀ (k : ℕ) (hk : k < subs.length), b + 1 ≤ k →
        SubProbValid hd y3.mem ordBase pts nn1 maxLen nmeta1 (subs[k]'hk) := fun k hk hge ↦ by
      rw [hy3Mem]
      have hV := hRemVal k hk (by omega)
      have hOffK := hV.2.2.2.2.1
      refine hV.mono hnn0Le hMetaEq fun j a ha1 ha2 ↦ hy1OrdPres a (by omega) ?_
      have hj1 : (j.val + 1) * pts.length ≤ d * pts.length := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at hj1
      omega
    have hAccVal3 : ∀ sb' ∈ accSubs ++ newSubs,
        SubProbValid hd y3.mem ordNextBase pts nn1 (maxLen / 2) nmeta1 sb' := fun sb' hsb' ↦ by
      rw [hy3Mem]
      rcases List.mem_append.mp hsb' with hOld | hNew
      · obtain ⟨k, hk, _, hoff1, hoff2⟩ := hAccOrig sb' hOld
        have hDisjOff := (hSubsPW k b (by omega) hbLt (by omega)).2.2
        have hV := hAccVal sb' hOld
        have hOffSb' := hV.2.2.2.2.1
        refine hV.mono hnn0Le hMetaEq fun j a ha1 ha2 ↦ hy1MemLo' a ?_ fun j' ↦ ?_
        · have hj1 : (j.val + 1) * pts.length ≤ d * pts.length := Nat.mul_le_mul_right _ j.isLt
          rw [Nat.add_mul, Nat.one_mul] at hj1
          rcases hLayout with ⟨_, _, _, _, h5, _⟩
          omega
        · by_cases hjj : j.val < j'.val
          · left
            have h1 : (j.val + 1) * pts.length ≤ j'.val * pts.length :=
              Nat.mul_le_mul_right _ hjj
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          · by_cases hjj2 : j'.val < j.val
            · right
              have h1 : (j'.val + 1) * pts.length ≤ j.val * pts.length :=
                Nat.mul_le_mul_right _ hjj2
              rw [Nat.add_mul, Nat.one_mul] at h1
              have hSbOffLe' : sb.off + sb.len ≤ pts.length := hSbOffLe
              omega
            · have hjEq : j'.val = j.val := by omega
              rw [hjEq]
              rw [hSbOffEq, hSbLenEq] at hDisjOff
              rcases hDisjOff with hL | hR
              · exact Or.inl (by omega)
              · exact Or.inr (by omega)
      · rcases List.mem_iff_getElem.mp hNew with ⟨k, hk, rfl⟩
        obtain ⟨h2, hHalf, hCard, _, hNdLt, _, hOff1, hOff2, hP, hBnd, hArrs⟩ := hNewSubsSpec k hk
        have hSbOffLe' : sb.off + sb.len ≤ pts.length := hSbOffLe
        refine ⟨h2, le_trans hHalf (Nat.div_le_div_right hmMax), hCard, hNdLt, by omega, hP, hBnd,
          fun j ↦ (lists0 j).filter fun p ↦ decide (p ∈ (newSubs[k]'hk).idxs), hArrs⟩
    have hNewSubIdxs : ∀ (k : ℕ) (hk : k < newSubs.length),
        (newSubs[k]'hk).idxs ⊆ sb.idxs := fun k hk p hp ↦ by
      have hFs := ((hNewSubsSpec k hk).2.2.2.2.2.2.2.2.2.2 ⟨0, hd⟩).2.2.2.2.1
      rw [← hFs, List.mem_toFinset, List.mem_filter] at hp
      rw [← (hLists0 ⟨0, hd⟩).2.2.2.2.1, List.mem_toFinset]
      exact hp.1
    have hAccOrig3 : ∀ sb' ∈ accSubs ++ newSubs, ∃ (k : ℕ) (hk : k < b + 1),
        sb'.idxs ⊆ (subs[k]'(by omega)).idxs ∧
        (subs[k]'(by omega)).off ≤ sb'.off ∧
        sb'.off + sb'.len ≤ (subs[k]'(by omega)).off + (subs[k]'(by omega)).len := fun sb' hsb' ↦ by
      rcases List.mem_append.mp hsb' with hOld | hNew
      · obtain ⟨k, hk, h1, h2, h3⟩ := hAccOrig sb' hOld
        exact ⟨k, by omega, h1, h2, h3⟩
      · rcases List.mem_iff_getElem.mp hNew with ⟨k, hk, rfl⟩
        have hSp := hNewSubsSpec k hk
        exact ⟨b, by omega, hNewSubIdxs k hk, hSp.2.2.2.2.2.2.1, hSp.2.2.2.2.2.2.2.1⟩
    have hAccPW3 : SubProbsPairwise (accSubs ++ newSubs) := by
      intro k₁ k₂ h1 h2 hne
      rw [List.length_append] at h1 h2
      by_cases ha1 : k₁ < accSubs.length <;> by_cases ha2 : k₂ < accSubs.length
      · rw [List.getElem_append_left ha1, List.getElem_append_left ha2]
        exact hAccPW k₁ k₂ ha1 ha2 hne
      · rw [List.getElem_append_left ha1, List.getElem_append_right (Nat.not_lt.mp ha2)]
        have hNd1 : (accSubs[k₁]'ha1).node < nn0 := (hAccVal _ (List.getElem_mem ha1)).2.2.2.1
        have hSp2 := hNewSubsSpec (k₂ - accSubs.length) (by omega)
        obtain ⟨j1, hj1, hSub1, hOff1a, hOff1b⟩ := hAccOrig _ (List.getElem_mem ha1)
        have hPW := hSubsPW j1 b (by omega) hbLt (by omega)
        exact ⟨by omega,
          hPW.2.1.mono hSub1 (hNewSubIdxs (k₂ - accSubs.length) (by omega)),
          by have hPWo := hPW.2.2
             rw [hSbOffEq, hSbLenEq] at hPWo
             rcases hPWo with hL | hR
             · exact Or.inl (by have := hSp2.2.2.2.2.2.1; omega)
             · exact Or.inr (by have := hSp2.2.2.2.2.2.2.1; omega)⟩
      · rw [List.getElem_append_right (Nat.not_lt.mp ha1), List.getElem_append_left ha2]
        have hNd2 : (accSubs[k₂]'ha2).node < nn0 := (hAccVal _ (List.getElem_mem ha2)).2.2.2.1
        have hSp1 := hNewSubsSpec (k₁ - accSubs.length) (by omega)
        obtain ⟨j2, hj2, hSub2, hOff2a, hOff2b⟩ := hAccOrig _ (List.getElem_mem ha2)
        have hPW := hSubsPW b j2 hbLt (by omega) (by omega)
        exact ⟨by omega,
          hPW.2.1.mono (hNewSubIdxs (k₁ - accSubs.length) (by omega)) hSub2,
          by have hPWo := hPW.2.2
             rw [hSbOffEq, hSbLenEq] at hPWo
             rcases hPWo with hL | hR
             · exact Or.inl (by have := hSp1.2.2.2.2.2.2.1; omega)
             · exact Or.inr (by have := hSp1.2.2.2.2.2.1; omega)⟩
      · rw [List.getElem_append_right (Nat.not_lt.mp ha1),
          List.getElem_append_right (Nat.not_lt.mp ha2)]
        exact hNewSubsPW (k₁ - accSubs.length) (k₂ - accSubs.length) (by omega) (by omega)
          (by omega)
    have hSumLe3 : ((accSubs ++ newSubs).map fun s ↦ s.len).sum +
        ((subs.drop (b + 1)).map fun s ↦ s.len).sum ≤ pts.length := by
      rw [List.map_append, List.sum_append]; omega
    have hNodeEq3 : nn1 + 2 * ((accSubs ++ newSubs).map fun s ↦ s.len - 1).sum +
        2 * ((subs.drop (b + 1)).map fun s ↦ s.len - 1).sum = 2 * pts.length - 1 := by
      rw [List.map_append, List.sum_append]; omega
    have hCov3 : ∀ u < nn1,
        NodeFinalized hd y3.mem treeNodeBase treeCtrBase pts nn1 nmeta1 u ∨
        (∃ (k : ℕ) (hk : k < subs.length), b + 1 ≤ k ∧ (subs[k]'hk).node = u) ∨
        (∃ sb' ∈ accSubs ++ newSubs, sb'.node = u) := fun u hu ↦ by
      rw [hy3Mem]
      by_cases hu0 : u < nn0
      · by_cases hEqCur : u = sb.node
        · subst hEqCur
          exact Or.inl (hNewFinOk _ hCurInFin)
        · rcases hCov u hu0 with hF | ⟨k, hk, hbk, hEqK⟩ | ⟨sb', hsb', hEqA⟩
          · exact Or.inl (hF.mono hnn0Le hMetaEq hu0
              (fun t ht ↦ ((hy1OldTree u hu0 hEqCur).1 t ht).trans (congrFun ha9Mem _))
              (fun j ↦ ((hy1OldTree u hu0 hEqCur).2 j).trans (congrFun ha9Mem _)))
          · have hneB : k ≠ b := fun heq ↦ hEqCur (by subst heq; exact hEqK.symm)
            exact Or.inr (Or.inl ⟨k, hk, by omega, hEqK⟩)
          · exact Or.inr (Or.inr ⟨sb', List.mem_append_left _ hsb', hEqA⟩)
      · rcases hFreshCov u (by omega) hu with hInF | ⟨k, hk, hEqN⟩
        · exact Or.inl (hNewFinOk u hInF)
        · exact Or.inr (Or.inr ⟨newSubs[k]'hk, List.mem_append_right _ (List.getElem_mem hk), hEqN⟩)
    -- Apply IH for the remaining `rem'` iterations.
    obtain ⟨yOut, nnOut, nmetaOut, outSubs, eRest, hyOutFr, hyOutNN, hyOutNK, hnn1LeOut,
      hMetaOutEq, hyOutPts, hyOutHi, hyOutAt, hyOutVal, hyOutPW, hyOutSum, hyOutNodeEq,
      hyOutCov⟩ :=
      ih (b + 1) y3 nn1 nmeta1 (accSubs ++ newSubs) (by omega) (by omega)
        ((hy3Fr rwN (by decide)).trans hN) ((hy3Fr rwD (by decide)).trans hD)
        ((hy3Fr rwOrd (by decide)).trans hOrd) ((hy3Fr rwOrdNext (by decide)).trans hOrdNext)
        ((hy3Fr rwPrev (by decide)).trans hPrev) ((hy3Fr rwNext (by decide)).trans hNext)
        ((hy3Fr rwHead (by decide)).trans hHead) ((hy3Fr rwTail (by decide)).trans hTail)
        ((hy3Fr rwSmallBuf (by decide)).trans hSB) ((hy3Fr rwPtBkt (by decide)).trans hPB)
        ((hy3Fr rwBktArr (by decide)).trans hBA) ((hy3Fr rwSubCur (by decide)).trans hSC)
        ((hy3Fr rwSubNext (by decide)).trans hSN) ((hy3Fr rwTreeNode (by decide)).trans hTN)
        ((hy3Fr rwTreeCtr (by decide)).trans hTC) hy3NN
        ((hy3Fr rwK (by decide)).trans hK) hy3B hy3NK
        hPts3 hSubCur3 hAccNewAt hRemVal3 hAccVal3 hAccPW3 hAccOrig3 hSumLe3 hNodeEq3 hCov3
    have eBody : RExecWithin rWSPD wspdProcessLevelBody x y3 ((130 * d + 245) * sb.len + 71) :=
      (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
        (e9.seq (eProc.seq (eInc1.seq eInc2))))))))))).mono (by omega)
    have eLoop : RExecWithin rWSPD wspdProcessLevelCode x yOut
        ((130 * d + 245) * ((subs.drop b).map fun s ↦ s.len).sum + 74 * (rem' + 1) + 2) := by
      have hStep := Cslib.Program.ExecWithin.loop_iter hH eBody eRest
      refine hStep.mono ?_
      rw [hDropLen]
      have hMulD : (130 * d + 245) * (sb.len + ((subs.drop (b + 1)).map fun s ↦ s.len).sum) =
          (130 * d + 245) * sb.len +
            (130 * d + 245) * ((subs.drop (b + 1)).map fun s ↦ s.len).sum :=
        Nat.mul_add _ _ _
      omega
    exact ⟨yOut, nnOut, nmetaOut, outSubs, eLoop,
      fun reg hreg ↦ (hyOutFr reg hreg).trans (hy3Fr reg hreg),
      hyOutNN, hyOutNK, le_trans hnn0Le hnn1LeOut,
      fun u hu ↦ (hMetaOutEq u (by omega)).trans (hMetaEq u hu),
      hyOutPts, fun a ha ↦ (hyOutHi a ha).trans (hy3Mem ▸ hy1MemHi' a (Or.inr (Or.inr ha))),
      hyOutAt, hyOutVal, hyOutPW, hyOutSum, hyOutNodeEq, hyOutCov⟩

/-! ### Part 3: Full Stage 2 driver `exec_wspdBuildTreeCode` (`O_d(n log(n + 2))`) -/

/-- Execute the outer loop of `wspdBuildTreeCode` by strong induction on `maxLen`. -/
private theorem exec_wspdBuildTreeLoop {d : ℕ} (hd : 0 < d)
    {pts : List (Point d)} (hPtsNd : pts.Nodup)
    {prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      treeNodeBase treeCtrBase : ℕ} :
    ∀ (maxLen : ℕ) (ordBase ordNextBase subCurBase subNextBase : ℕ)
      (x : RData rWSPD) (nextNode0 : ℕ) (nmeta0 : ℕ → NodeMeta hd) (subs : List WSPDSubProb),
      WSPDTreeLayoutDisj d pts.length ordBase ordNextBase prevBase nextBase headBase tailBase
        smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase treeCtrBase →
      x.regs rwOutCnt = .inl 0 →
      x.regs rwN = .inl pts.length →
      x.regs rwD = .inl d →
      x.regs rwOrd = .inl ordBase →
      x.regs rwOrdNext = .inl ordNextBase →
      x.regs rwPrev = .inl prevBase →
      x.regs rwNext = .inl nextBase →
      x.regs rwHead = .inl headBase →
      x.regs rwTail = .inl tailBase →
      x.regs rwSmallBuf = .inl smallBufBase →
      x.regs rwPtBkt = .inl ptBktBase →
      x.regs rwBktArr = .inl bktArrBase →
      x.regs rwSubCur = .inl subCurBase →
      x.regs rwSubNext = .inl subNextBase →
      x.regs rwTreeNode = .inl treeNodeBase →
      x.regs rwTreeCtr = .inl treeCtrBase →
      x.regs rwNextNode = .inl nextNode0 →
      x.regs rwK = .inl subs.length →
      WSPDPtsAt x.mem 0 pts →
      SubProbsAt x.mem subCurBase subs →
      (∀ sb ∈ subs, SubProbValid hd x.mem ordBase pts nextNode0 maxLen nmeta0 sb) →
      SubProbsPairwise subs →
      (subs.map fun sb ↦ sb.len).sum ≤ pts.length →
      nextNode0 + 2 * (subs.map fun sb ↦ sb.len - 1).sum = 2 * pts.length - 1 →
      (∀ u < nextNode0,
        NodeFinalized hd x.mem treeNodeBase treeCtrBase pts nextNode0 nmeta0 u ∨
        (∃ sb ∈ subs, sb.node = u)) →
      ∃ (y : RData rWSPD) (nmeta1 : ℕ → NodeMeta hd),
        RExecWithin rWSPD
          (.loop (tNatLt rwOutCnt rwK)
            (.seq (rConstNat rtNextK 0)
            (.seq (rConstNat rtB 0)
            (.seq wspdProcessLevelCode
            (.seq (rCopy rtTmp rwOrd)
            (.seq (rCopy rwOrd rwOrdNext)
            (.seq (rCopy rwOrdNext rtTmp)
            (.seq (rCopy rtTmp rwSubCur)
            (.seq (rCopy rwSubCur rwSubNext)
            (.seq (rCopy rwSubNext rtTmp)
                  (rCopy rwK rtNextK)))))))))))
          x y (((130 * d + 320) * pts.length + 16) * Nat.log 2 maxLen + 2) ∧
        (∀ reg, reg ∉ buildTreeScratchRegs → y.regs reg = x.regs reg) ∧
        y.regs rwNextNode = .inl (2 * pts.length - 1) ∧
        (∀ u < nextNode0, nmeta1 u = nmeta0 u) ∧
        WSPDPtsAt y.mem 0 pts ∧
        (∀ a, treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
        (∀ u < 2 * pts.length - 1,
          NodeFinalized hd y.mem treeNodeBase treeCtrBase pts (2 * pts.length - 1) nmeta1 u) := by
  intro maxLen
  induction maxLen using Nat.strong_induction_on with
  | ind maxLen ih =>
    intro ordBase ordNextBase subCurBase subNextBase x nn0 nmeta0 subs hLayout hZero
      hN hD hOrd hOrdNext hPrev hNext hHead hTail hSB hPB hBA hSC hSN hTN hTC hNN hK
      hPts hSubAt hSubsVal hSubsPW hSumLe hNodeEq hCov
    by_cases hEmp : subs = []
    · subst hEmp
      simp only [List.length_nil] at hK
      simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hNodeEq
      have hNH : ¬ (realRAMIS rWSPD).Holds (tNatLt rwOutCnt rwK) x := by
        rw [holds_tNatLt hZero hK]; omega
      refine ⟨x, nmeta0, (Cslib.Program.ExecWithin.loop_exit hNH).mono (by omega),
        fun _ _ ↦ rfl, by rw [hNN, hNodeEq], fun _ _ ↦ rfl, hPts, fun _ _ ↦ rfl, fun u hu ↦ ?_⟩
      rw [← hNodeEq] at hu ⊢
      rcases hCov u hu with hF | ⟨sb, hsb, _⟩
      · exact hF
      · simp at hsb
    · have hKPos : 0 < subs.length := List.length_pos_iff.mpr hEmp
      have hH : (realRAMIS rWSPD).Holds (tNatLt rwOutCnt rwK) x := (holds_tNatLt hZero hK).mpr hKPos
      have hMaxGe2 : 2 ≤ maxLen := by
        rcases List.exists_mem_of_ne_nil subs hEmp with ⟨sb, hsb⟩
        have hv := hSubsVal sb hsb
        exact le_trans hv.1 hv.2.1
      have hHalfLt : maxLen / 2 < maxLen := Nat.div_lt_self (by omega) (by omega)
      have hLogEq : Nat.log 2 (maxLen / 2) + 1 = Nat.log 2 maxLen := by
        have h1 : 1 ≤ Nat.log 2 maxLen := Nat.le_log_of_pow_le (by omega) (by simpa using hMaxGe2)
        have h2 : Nat.log 2 (maxLen / 2) = Nat.log 2 maxLen - 1 := Nat.log_div_base 2 maxLen
        omega
      have hSubsLenLe : subs.length ≤ pts.length :=
        le_trans (length_le_sum_len fun sb hsb ↦ (hSubsVal sb hsb).1) hSumLe
      -- Set `rtNextK := 0`, `rtB := 0` and run `wspdProcessLevelCode`.
      let s1 := x.set rtNextK (.inl 0)
      let s2 := s1.set rtB (.inl 0)
      have es1 : RExecWithin rWSPD (rConstNat rtNextK 0) x s1 1 := exec_rConstNat rtNextK 0 x
      have es2 : RExecWithin rWSPD (rConstNat rtB 0) s1 s2 1 := exec_rConstNat rtB 0 s1
      have hs2Mem : s2.mem = x.mem := rfl
      have hs2Fr : ∀ reg, reg ≠ rtNextK → reg ≠ rtB → s2.regs reg = x.regs reg :=
        fun reg h1 h2 ↦ by dsimp [s2, s1]; rw [rdata_set_regs_of_ne _ h2, rdata_set_regs_of_ne _ h1]
      have hs2NK : s2.regs rtNextK = .inl 0 := by
        dsimp [s2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
      have hs2B : s2.regs rtB = .inl 0 := rdata_set_regs_self _ _ _
      obtain ⟨y1, nn1, nmeta1, outSubs, eLvl, hy1Fr, hy1NN, hy1NK, hnn0Le, hMetaEq1,
        hy1Pts, hy1Hi, hy1OutAt, hy1OutVal, hy1OutPW, hy1OutSum, hy1OutNodeEq, hy1OutCov⟩ :=
        exec_wspdProcessLevelLoop hd hPtsNd hLayout hSubsLenLe hSubsPW subs.length 0 s2 nn0 nmeta0
          [] (by omega) (Nat.zero_le _)
          ((hs2Fr rwN (by decide) (by decide)).trans hN)
          ((hs2Fr rwD (by decide) (by decide)).trans hD)
          ((hs2Fr rwOrd (by decide) (by decide)).trans hOrd)
          ((hs2Fr rwOrdNext (by decide) (by decide)).trans hOrdNext)
          ((hs2Fr rwPrev (by decide) (by decide)).trans hPrev)
          ((hs2Fr rwNext (by decide) (by decide)).trans hNext)
          ((hs2Fr rwHead (by decide) (by decide)).trans hHead)
          ((hs2Fr rwTail (by decide) (by decide)).trans hTail)
          ((hs2Fr rwSmallBuf (by decide) (by decide)).trans hSB)
          ((hs2Fr rwPtBkt (by decide) (by decide)).trans hPB)
          ((hs2Fr rwBktArr (by decide) (by decide)).trans hBA)
          ((hs2Fr rwSubCur (by decide) (by decide)).trans hSC)
          ((hs2Fr rwSubNext (by decide) (by decide)).trans hSN)
          ((hs2Fr rwTreeNode (by decide) (by decide)).trans hTN)
          ((hs2Fr rwTreeCtr (by decide) (by decide)).trans hTC)
          ((hs2Fr rwNextNode (by decide) (by decide)).trans hNN)
          ((hs2Fr rwK (by decide) (by decide)).trans hK)
          hs2B hs2NK (hs2Mem ▸ hPts) (hs2Mem ▸ hSubAt)
          (fun _ h ↦ by simp at h)
          (fun k hk _ ↦ hs2Mem ▸ hSubsVal _ (List.getElem_mem hk))
          (fun _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h) (fun _ h ↦ by simp at h)
          (by simpa using hSumLe) (by simpa using hNodeEq)
          (fun u hu ↦ by
            rw [hs2Mem]
            rcases hCov u hu with hF | ⟨sb, hsb, hEq⟩
            · exact Or.inl hF
            · rcases List.mem_iff_getElem.mp hsb with ⟨k, hk, rfl⟩
              exact Or.inr (Or.inl ⟨k, hk, Nat.zero_le _, hEq⟩))
      -- Swap `(rwOrd, rwOrdNext)`, `(rwSubCur, rwSubNext)`, and set `rwK := rtNextK`.
      let c1 := y1.set rtTmp (.inl ordBase)
      let c2 := c1.set rwOrd (.inl ordNextBase)
      let c3 := c2.set rwOrdNext (.inl ordBase)
      let c4 := c3.set rtTmp (.inl subCurBase)
      let c5 := c4.set rwSubCur (.inl subNextBase)
      let c6 := c5.set rwSubNext (.inl subCurBase)
      let c7 := c6.set rwK (.inl outSubs.length)
      have ec1 : RExecWithin rWSPD (rCopy rtTmp rwOrd) y1 c1 1 := by
        have h : y1.regs rwOrd = .inl ordBase :=
          (hy1Fr rwOrd (by decide)).trans ((hs2Fr rwOrd (by decide) (by decide)).trans hOrd)
        simpa [c1, h] using exec_rCopy rtTmp rwOrd y1
      have ec2 : RExecWithin rWSPD (rCopy rwOrd rwOrdNext) c1 c2 1 := by
        have h : c1.regs rwOrdNext = .inl ordNextBase := by
          dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hy1Fr rwOrdNext (by decide)).trans
            ((hs2Fr rwOrdNext (by decide) (by decide)).trans hOrdNext)
        simpa [c2, h] using exec_rCopy rwOrd rwOrdNext c1
      have ec3 : RExecWithin rWSPD (rCopy rwOrdNext rtTmp) c2 c3 1 := by
        have h : c2.regs rtTmp = .inl ordBase := by
          dsimp [c2]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
        simpa [c3, h] using exec_rCopy rwOrdNext rtTmp c2
      have ec4 : RExecWithin rWSPD (rCopy rtTmp rwSubCur) c3 c4 1 := by
        have h : c3.regs rwSubCur = .inl subCurBase := by
          dsimp [c3, c2, c1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hy1Fr rwSubCur (by decide)).trans
            ((hs2Fr rwSubCur (by decide) (by decide)).trans hSC)
        simpa [c4, h] using exec_rCopy rtTmp rwSubCur c3
      have ec5 : RExecWithin rWSPD (rCopy rwSubCur rwSubNext) c4 c5 1 := by
        have h : c4.regs rwSubNext = .inl subNextBase := by
          dsimp [c4, c3, c2, c1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact (hy1Fr rwSubNext (by decide)).trans
            ((hs2Fr rwSubNext (by decide) (by decide)).trans hSN)
        simpa [c5, h] using exec_rCopy rwSubCur rwSubNext c4
      have ec6 : RExecWithin rWSPD (rCopy rwSubNext rtTmp) c5 c6 1 := by
        have h : c5.regs rtTmp = .inl subCurBase := by
          dsimp [c5]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
        simpa [c6, h] using exec_rCopy rwSubNext rtTmp c5
      have ec7 : RExecWithin rWSPD (rCopy rwK rtNextK) c6 c7 1 := by
        have h : c6.regs rtNextK = .inl outSubs.length := by
          dsimp [c6, c5, c4, c3, c2, c1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hy1NK
        simpa [c7, h] using exec_rCopy rwK rtNextK c6
      have hc7Mem : c7.mem = y1.mem := rfl
      have hc7Fr : ∀ reg, reg ∉ buildTreeScratchRegs → c7.regs reg = x.regs reg :=
        fun reg hreg ↦ by
          have hNotL : reg ∉ levelScratchRegs := fun hm ↦ hreg (by
            simp only [buildTreeScratchRegs, levelScratchRegs,
              List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with rfl | hm2
            · exact Or.inl (by simp)
            · exact Or.inr hm2)
          have hneNK : reg ≠ rtNextK := fun heq ↦ hNotL (heq ▸ by decide)
          have hneB : reg ≠ rtB := fun heq ↦ hNotL (heq ▸ by decide)
          dsimp [c7, c6, c5, c4, c3, c2, c1]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact (hy1Fr reg hNotL).trans (hs2Fr reg hneNK hneB)
      have hc7Zero : c7.regs rwOutCnt = .inl 0 := by
        dsimp [c7, c6, c5, c4, c3, c2, c1]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact (hy1Fr rwOutCnt (by decide)).trans
          ((hs2Fr rwOutCnt (by decide) (by decide)).trans hZero)
      have hc7Ord : c7.regs rwOrd = .inl ordNextBase := by
        dsimp [c7, c6, c5, c4, c3]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have hc7OrdN : c7.regs rwOrdNext = .inl ordBase := by
        dsimp [c7, c6, c5, c4]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have hc7SC : c7.regs rwSubCur = .inl subNextBase := by
        dsimp [c7, c6]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact rdata_set_regs_self _ _ _
      have hc7SN : c7.regs rwSubNext = .inl subCurBase := by
        dsimp [c7]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
      have hc7NN : c7.regs rwNextNode = .inl nn1 := by
        dsimp [c7, c6, c5, c4, c3, c2, c1]
        repeat rw [rdata_set_regs_of_ne _ (by decide)]
        exact hy1NN
      have hc7K : c7.regs rwK = .inl outSubs.length := rdata_set_regs_self _ _ _
      clear_value c1 c2 c3 c4 c5 c6 c7 s1 s2
      -- Apply strong IH with `maxLen / 2 < maxLen` and swapped buffers.
      obtain ⟨yOut, nmetaOut, eRest, hyOutFr, hyOutNN, hMetaOutEq, hyOutPts, hyOutHi, hyOutFin⟩ :=
        ih (maxLen / 2) hHalfLt ordNextBase ordBase subNextBase subCurBase c7 nn1 nmeta1 outSubs
          hLayout.swap hc7Zero
          ((hc7Fr rwN (by decide)).trans hN) ((hc7Fr rwD (by decide)).trans hD)
          hc7Ord hc7OrdN
          ((hc7Fr rwPrev (by decide)).trans hPrev) ((hc7Fr rwNext (by decide)).trans hNext)
          ((hc7Fr rwHead (by decide)).trans hHead) ((hc7Fr rwTail (by decide)).trans hTail)
          ((hc7Fr rwSmallBuf (by decide)).trans hSB) ((hc7Fr rwPtBkt (by decide)).trans hPB)
          ((hc7Fr rwBktArr (by decide)).trans hBA) hc7SC hc7SN
          ((hc7Fr rwTreeNode (by decide)).trans hTN) ((hc7Fr rwTreeCtr (by decide)).trans hTC)
          hc7NN hc7K (hc7Mem ▸ hy1Pts) (hc7Mem ▸ hy1OutAt) (hc7Mem ▸ hy1OutVal) hy1OutPW
          hy1OutSum hy1OutNodeEq (hc7Mem ▸ hy1OutCov)
      have eBody : RExecWithin rWSPD
          (.seq (rConstNat rtNextK 0)
          (.seq (rConstNat rtB 0)
          (.seq wspdProcessLevelCode
          (.seq (rCopy rtTmp rwOrd)
          (.seq (rCopy rwOrd rwOrdNext)
          (.seq (rCopy rwOrdNext rtTmp)
          (.seq (rCopy rtTmp rwSubCur)
          (.seq (rCopy rwSubCur rwSubNext)
          (.seq (rCopy rwSubNext rtTmp)
                (rCopy rwK rtNextK)))))))))) x c7 ((130 * d + 320) * pts.length + 14) := by
        have eAll := es1.seq (es2.seq (eLvl.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq
          (ec6.seq ec7))))))))
        refine eAll.mono ?_
        simp only [List.drop_zero]
        nlinarith
      have eLoop := Cslib.Program.ExecWithin.loop_iter hH eBody eRest
      refine ⟨yOut, nmetaOut, eLoop.mono ?_,
        fun reg hreg ↦ (hyOutFr reg hreg).trans (hc7Fr reg hreg),
        hyOutNN, fun u hu ↦ (hMetaOutEq u (by omega)).trans (hMetaEq1 u hu),
        hyOutPts, fun a ha ↦ (hyOutHi a ha).trans (hc7Mem ▸ (hy1Hi a ha).trans (congrFun hs2Mem a)),
        hyOutFin⟩
      rw [← hLogEq]
      nlinarith

/-- Execute `wspdBuildTreeCode` on `n ≥ 2` points already sorted along all `d` coordinates in
`ordBase`, finalizing all `2 * n - 1` nodes of a fair split tree in
`((130 * d + 320) * n + 20) * (Nat.log 2 (n + 2) + 1) + 20` Real-RAM steps. -/
theorem exec_wspdBuildTreeCode {d : ℕ} (hd : 0 < d) {x : RData rWSPD}
    {pts : List (Point d)} (hPtsNd : pts.Nodup) (hn2 : 2 ≤ pts.length)
    {ordBase ordNextBase prevBase nextBase headBase tailBase smallBufBase ptBktBase bktArrBase
      subCurBase subNextBase treeNodeBase treeCtrBase : ℕ}
    {ords : Fin d → List ℕ}
    (hN : x.regs rwN = .inl pts.length) (hD : x.regs rwD = .inl d)
    (hOrd : x.regs rwOrd = .inl ordBase) (hOrdNext : x.regs rwOrdNext = .inl ordNextBase)
    (hPrev : x.regs rwPrev = .inl prevBase) (hNext : x.regs rwNext = .inl nextBase)
    (hHead : x.regs rwHead = .inl headBase) (hTail : x.regs rwTail = .inl tailBase)
    (hSB : x.regs rwSmallBuf = .inl smallBufBase) (hPB : x.regs rwPtBkt = .inl ptBktBase)
    (hBA : x.regs rwBktArr = .inl bktArrBase) (hSC : x.regs rwSubCur = .inl subCurBase)
    (hSN : x.regs rwSubNext = .inl subNextBase) (hTN : x.regs rwTreeNode = .inl treeNodeBase)
    (hTC : x.regs rwTreeCtr = .inl treeCtrBase)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hOrdsAt : ∀ j : Fin d, NatArrAt x.mem (ordBase + j.val * pts.length) (ords j))
    (hOrdsPerm : ∀ j : Fin d, List.Perm (ords j) (List.range pts.length))
    (hOrdsSorted : ∀ j : Fin d, (ords j).Pairwise fun a b ↦
      (if h : a < pts.length then (pts[a]'h) j else 0) ≤
      (if h : b < pts.length then (pts[b]'h) j else 0))
    (hLayout : WSPDTreeLayoutDisj d pts.length ordBase ordNextBase prevBase nextBase headBase
      tailBase smallBufBase ptBktBase bktArrBase subCurBase subNextBase treeNodeBase treeCtrBase) :
    ∃ (y : RData rWSPD) (nmeta : ℕ → NodeMeta hd),
      RExecWithin rWSPD wspdBuildTreeCode x y
        (((130 * d + 320) * pts.length + 20) * (Nat.log 2 (pts.length + 2) + 1) + 20) ∧
      (∀ reg, reg ∉ buildTreeScratchRegs → y.regs reg = x.regs reg) ∧
      y.regs rwNextNode = .inl (2 * pts.length - 1) ∧
      (nmeta 0).P = idxPtsSet pts (List.range pts.length) ∧
      (nmeta 0).B = OuterBox.univ d ∧
      WSPDPtsAt y.mem 0 pts ∧
      (∀ a, treeCtrBase + 2 * d * pts.length ≤ a → y.mem a = x.mem a) ∧
      (∀ u < 2 * pts.length - 1,
        NodeFinalized hd y.mem treeNodeBase treeCtrBase pts (2 * pts.length - 1) nmeta u) := by
  classical
  set n := pts.length
  -- Build root `NodeMeta hd` on `idxPtsSet pts (List.range n)` with `OuterBox.univ d`.
  have hRootNe : (idxPtsSet pts (List.range n)).Nonempty := by
    refine ⟨pts[0]'(by omega), ?_⟩
    rw [mem_idxPtsSet_iff (fun p hp ↦ List.mem_range.mp hp)]
    exact ⟨0, List.mem_range.mpr (by omega), by omega, rfl⟩
  let rootMeta : NodeMeta hd :=
    ⟨idxPtsSet pts (List.range n), OuterBox.univ d, hRootNe,
      fun _ _ j ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  let nmeta0 : ℕ → NodeMeta hd := fun _ ↦ rootMeta
  -- Initialization sequence (12 steps).
  let s1 := x.set rwOutCnt (.inl 0)
  let s2 := s1.set rtTmp (.inl 0)
  let s3 := s2.write subCurBase (.inl 0)
  let s4 := s3.set rtTmp (.inl 1)
  let s5 := s4.set rtAddr (.inl (subCurBase + 1))
  let s6 := s5.set rtTmp (.inl 0)
  let s7 := s6.write (subCurBase + 1) (.inl 0)
  let s8 := s7.set rtTmp (.inl 1)
  let s9 := s8.set rtAddr (.inl (subCurBase + 2))
  let s10 := s9.write (subCurBase + 2) (.inl n)
  let s11 := s10.set rwK (.inl 1)
  let s12 := s11.set rwNextNode (.inl 1)
  have e1 : RExecWithin rWSPD (rConstNat rwOutCnt 0) x s1 1 := exec_rConstNat rwOutCnt 0 x
  have e2 : RExecWithin rWSPD (rConstNat rtTmp 0) s1 s2 1 := exec_rConstNat rtTmp 0 s1
  have e3 : RExecWithin rWSPD (rStore rwSubCur rtTmp) s2 s3 1 := by
    have ha : s2.regs rwSubCur = .inl subCurBase := by
      dsimp [s2, s1]
      repeat rw [rdata_set_regs_of_ne _ (by decide)]
      exact hSC
    have hv : s2.regs rtTmp = .inl 0 := rdata_set_regs_self _ _ _
    simpa [s3, hv] using exec_rStore (a := rwSubCur) (s := rtTmp) (x := s2) ha
  have e4 : RExecWithin rWSPD (rConstNat rtTmp 1) s3 s4 1 := exec_rConstNat rtTmp 1 s3
  have e5 : RExecWithin rWSPD (rNatAdd rtAddr rwSubCur rtTmp) s4 s5 1 :=
    exec_rNatAdd
      (by dsimp [s4, s3, s2, s1]
          repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
          exact hSC)
      (rdata_set_regs_self _ _ _)
  have e6 : RExecWithin rWSPD (rConstNat rtTmp 0) s5 s6 1 := exec_rConstNat rtTmp 0 s5
  have e7 : RExecWithin rWSPD (rStore rtAddr rtTmp) s6 s7 1 := by
    have ha : s6.regs rtAddr = .inl (subCurBase + 1) := by
      dsimp [s6]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    have hv : s6.regs rtTmp = .inl 0 := rdata_set_regs_self _ _ _
    simpa [s7, hv] using exec_rStore (a := rtAddr) (s := rtTmp) (x := s6) ha
  have e8 : RExecWithin rWSPD (rConstNat rtTmp 1) s7 s8 1 := exec_rConstNat rtTmp 1 s7
  have e9 : RExecWithin rWSPD (rNatAdd rtAddr rtAddr rtTmp) s8 s9 1 := by
    have ha : s8.regs rtAddr = .inl (subCurBase + 1) := by
      dsimp [s8, s7, s6]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact rdata_set_regs_self _ _ _
    have heq : subCurBase + 1 + 1 = subCurBase + 2 := by omega
    simpa [s9, heq] using exec_rNatAdd (d := rtAddr) ha (rdata_set_regs_self _ _ _)
  have e10 : RExecWithin rWSPD (rStore rtAddr rwN) s9 s10 1 := by
    have hv : s9.regs rwN = .inl n := by
      dsimp [s9, s8, s7, s6, s5, s4, s3, s2, s1]
      repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
      exact hN
    simpa [s10, hv] using
      exec_rStore (a := rtAddr) (s := rwN) (x := s9) (rdata_set_regs_self _ _ _)
  have e11 : RExecWithin rWSPD (rConstNat rwK 1) s10 s11 1 := exec_rConstNat rwK 1 s10
  have e12 : RExecWithin rWSPD (rConstNat rwNextNode 1) s11 s12 1 := exec_rConstNat rwNextNode 1 s11
  have hs12Fr : ∀ reg, reg ∉ buildTreeScratchRegs → s12.regs reg = x.regs reg := fun reg hreg ↦ by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_of_not_mem hreg (by decide)])
  have hs12Zero : s12.regs rwOutCnt = .inl 0 := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact rdata_set_regs_self _ _ _
  have hs12Ord : s12.regs rwOrd = .inl ordBase := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact hOrd
  have hs12OrdN : s12.regs rwOrdNext = .inl ordNextBase := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact hOrdNext
  have hs12SC : s12.regs rwSubCur = .inl subCurBase := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact hSC
  have hs12SN : s12.regs rwSubNext = .inl subNextBase := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_write_regs] | rw [rdata_set_regs_of_ne _ (by decide)])
    exact hSN
  have hs12K : s12.regs rwK = .inl 1 := by
    dsimp [s12]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
  have hs12NN : s12.regs rwNextNode = .inl 1 := rdata_set_regs_self _ _ _
  have hs12MemO : ∀ a, a < subCurBase ∨ subCurBase + 3 ≤ a → s12.mem a = x.mem a := fun a ha ↦ by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
    repeat (first | rw [rdata_set_mem] | rw [rdata_write_mem_of_ne _ (by omega)])
  have hs12W0 : s12.mem subCurBase = .inl 0 := by
    dsimp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3]
    repeat (first
      | rw [rdata_set_mem]
      | rw [rdata_write_mem_of_ne _ (by omega)]
      | rw [rdata_write_mem_self])
  have hs12W1 : s12.mem (subCurBase + 1) = .inl 0 := by
    dsimp [s12, s11, s10, s9, s8, s7]
    repeat (first
      | rw [rdata_set_mem]
      | rw [rdata_write_mem_of_ne _ (by omega)]
      | rw [rdata_write_mem_self])
  have hs12W2 : s12.mem (subCurBase + 2) = .inl n := by
    dsimp [s12, s11, s10]
    exact rdata_write_mem_self _ _ _
  clear_value s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  let sb0 : WSPDSubProb := ⟨0, 0, n, Finset.range n⟩
  have hSubAt0 : SubProbsAt s12.mem subCurBase [sb0] := by
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_singleton, sb0]
    exact ⟨hs12W0, hs12W1, hs12W2⟩
  have hPts12 : WSPDPtsAt s12.mem 0 pts :=
    hPts.agree fun a _ ha2 ↦ hs12MemO a (Or.inl (by
      have hMul : pts.length * d = n * d := rfl
      have hMul2 : d * n = n * d := Nat.mul_comm _ _
      rcases hLayout with ⟨h1, _, _, h4, _, h6, h7, h8, h9, h10, h11, h12, _⟩; omega))
  have hSb0Val : SubProbValid hd s12.mem ordBase pts 1 n nmeta0 sb0 := by
    refine ⟨hn2, le_rfl, Finset.card_range n, by dsimp [sb0]; omega, by simp [sb0, n], ?_,
      fun p hp ↦ Finset.mem_range.mp hp, ords, fun j ↦ ?_⟩
    · change idxPtsSet pts (List.range n) = idxPtsSet pts (Finset.range n).toList
      ext q
      rw [mem_idxPtsSet_iff (fun p hp ↦ List.mem_range.mp hp),
        mem_idxPtsSet_iff (fun p hp ↦ Finset.mem_range.mp (Finset.mem_toList.mp hp))]
      simp
    · have hPerm := hOrdsPerm j
      have hLen : (ords j).length = n := by rw [hPerm.length_eq, List.length_range]
      have hNd : (ords j).Nodup := (hPerm.nodup_iff).mpr List.nodup_range
      have hBnd : ∀ p ∈ ords j, p < n := fun p hp ↦ List.mem_range.mp (hPerm.subset hp)
      have hFs : (ords j).toFinset = Finset.range n := by
        ext p; simp only [List.mem_toFinset, Finset.mem_range]
        exact ⟨hBnd p, fun hp ↦ hPerm.mem_iff.mpr (List.mem_range.mpr hp)⟩
      refine ⟨(hOrdsAt j).agree fun a ha1 ha2 ↦ hs12MemO a (Or.inl ?_),
        hLen, hNd, hBnd, hFs, hOrdsSorted j⟩
      have hj1 : (j.val + 1) * n ≤ d * n := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, Nat.one_mul] at hj1
      rcases hLayout with ⟨_, _, _, h4, _, h6, h7, h8, h9, h10, h11, h12, _⟩
      omega
  obtain ⟨y, nmeta, eLoop, hyFr, hyNN, hMeta0, hyPts, hyHi, hyFin⟩ :=
    exec_wspdBuildTreeLoop hd hPtsNd n ordBase ordNextBase subCurBase subNextBase s12 1 nmeta0
      [sb0] hLayout hs12Zero
      ((hs12Fr rwN (by decide)).trans hN) ((hs12Fr rwD (by decide)).trans hD)
      hs12Ord hs12OrdN
      ((hs12Fr rwPrev (by decide)).trans hPrev) ((hs12Fr rwNext (by decide)).trans hNext)
      ((hs12Fr rwHead (by decide)).trans hHead) ((hs12Fr rwTail (by decide)).trans hTail)
      ((hs12Fr rwSmallBuf (by decide)).trans hSB) ((hs12Fr rwPtBkt (by decide)).trans hPB)
      ((hs12Fr rwBktArr (by decide)).trans hBA) hs12SC hs12SN
      ((hs12Fr rwTreeNode (by decide)).trans hTN) ((hs12Fr rwTreeCtr (by decide)).trans hTC)
      hs12NN hs12K hPts12 hSubAt0
      (fun sb hsb ↦ by simp only [List.mem_singleton] at hsb; subst hsb; exact hSb0Val)
      (fun k₁ k₂ h1 h2 hne ↦ by simp at h1 h2; omega)
      (by simp [sb0, n])
      (by simp [sb0, n]; omega)
      (fun u hu ↦ Or.inr ⟨sb0, List.mem_cons_self, by simp [sb0]; omega⟩)
  have eInit : RExecWithin rWSPD wspdBuildTreeCode
      x y (((130 * d + 320) * n + 20) * (Nat.log 2 (n + 2) + 1) + 20) := by
    have eAll := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq (e12.seq eLoop)))))))))))
    refine eAll.mono ?_
    have hLogMono : Nat.log 2 pts.length ≤ Nat.log 2 (pts.length + 2) :=
      Nat.log_mono_right (by omega)
    have hMulLe : ((130 * d + 320) * pts.length + 16) * Nat.log 2 pts.length ≤
        ((130 * d + 320) * pts.length + 20) * (Nat.log 2 (pts.length + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (((130 * d + 320) * pts.length + 16) * Nat.log 2 pts.length + 2)))))))))))) ≤
      ((130 * d + 320) * pts.length + 20) * (Nat.log 2 (pts.length + 2) + 1) + 20
    omega
  have hMetaZero : nmeta 0 = rootMeta := hMeta0 0 (by omega)
  refine ⟨y, nmeta, eInit, fun reg hreg ↦ (hyFr reg hreg).trans (hs12Fr reg hreg),
    hyNN, by rw [hMetaZero], by rw [hMetaZero], hyPts, fun a ha ↦ (hyHi a ha).trans (hs12MemO a
      (Or.inr (by rcases hLayout with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _, h17⟩
                  omega))),
    hyFin⟩

/-! ### Part 4: Decoding finalized RAM tree memory into `SplitTree d` -/

/-- Preorder list of `(left, right)` child-subtree pairs at all internal nodes of `t`. -/
@[expose] def SplitTree.internalChildren {d : ℕ} : SplitTree d → List (SplitTree d × SplitTree d)
  | .leaf _ _ => []
  | .node _ _ l r => (l, r) :: (l.internalChildren ++ r.internalChildren)

@[simp] theorem SplitTree.internalChildren_leaf {d : ℕ} (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).internalChildren = [] := rfl

@[simp] theorem SplitTree.internalChildren_node {d : ℕ} (P : Finset (Point d)) (B : OuterBox d)
    (l r : SplitTree d) :
    (SplitTree.node P B l r).internalChildren =
      (l, r) :: (l.internalChildren ++ r.internalChildren) := rfl

/-- Stage 3 flat-memory tree predicate: every node `u < nextNode` decodes faithfully to
`subTree u`, storing its tag, child indices (for internal nodes), `maxSide`, and `bboxCenter`. -/
@[expose] def WSPDTreeMemAt {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value)
    (treeNodeBase treeCtrBase nextNode : ℕ) (subTree : ℕ → SplitTree d) : Prop :=
  ∀ u < nextNode,
    ∃ hwf : (subTree u).WF hd,
      mem (treeNodeBase + 4 * u + 3) = .inr ((subTree u).maxSide hd) ∧
      (∀ j : Fin d,
        mem (treeCtrBase + u * d + j.val) =
          .inr (bboxCenter (subTree u).pts hwf.nonempty j)) ∧
      match subTree u with
      | .leaf _ _ => mem (treeNodeBase + 4 * u) = .inl 0
      | .node _ _ l r =>
        ∃ ul ur : ℕ, ul < nextNode ∧ ur < nextNode ∧
          mem (treeNodeBase + 4 * u) = .inl 1 ∧
          mem (treeNodeBase + 4 * u + 1) = .inl ul ∧
          mem (treeNodeBase + 4 * u + 2) = .inl ur ∧
          subTree ul = l ∧ subTree ur = r

theorem WSPDTreeMemAt.agree {d : ℕ} {hd : 0 < d} {m₁ m₂ : ℕ → realRAM.Value}
    {treeNodeBase treeCtrBase nextNode : ℕ} {subTree : ℕ → SplitTree d}
    (h : WSPDTreeMemAt hd m₁ treeNodeBase treeCtrBase nextNode subTree)
    (hTN : ∀ u < nextNode, ∀ (t : ℕ), t < 4 →
      m₂ (treeNodeBase + 4 * u + t) = m₁ (treeNodeBase + 4 * u + t))
    (hTC : ∀ u < nextNode, ∀ j : Fin d,
      m₂ (treeCtrBase + u * d + j.val) = m₁ (treeCtrBase + u * d + j.val)) :
    WSPDTreeMemAt hd m₂ treeNodeBase treeCtrBase nextNode subTree := by
  intro u hu
  obtain ⟨hwf, hms, hctr, hmatch⟩ := h u hu
  refine ⟨hwf, (hTN u hu 3 (by omega)).trans hms, fun j ↦ (hTC u hu j).trans (hctr j), ?_⟩
  cases ht : subTree u with
  | leaf p B =>
    rw [ht] at hmatch
    exact (hTN u hu 0 (by omega)).trans hmatch
  | node P B l r =>
    rw [ht] at hmatch
    rcases hmatch with ⟨ul, ur, hul, hur, h0, h1, h2, hsl, hsr⟩
    exact ⟨ul, ur, hul, hur, (hTN u hu 0 (by omega)).trans h0, (hTN u hu 1 (by omega)).trans h1,
      (hTN u hu 2 (by omega)).trans h2, hsl, hsr⟩

private theorem bboxCenter_singleton {d : ℕ} (p : Point d) (j : Fin d) :
    bboxCenter {p} (Finset.singleton_nonempty p) j = p j := by
  rw [bboxCenter_apply]
  obtain ⟨a, ha, haLo⟩ := exists_mem_eq_bboxLo (Finset.singleton_nonempty p) j
  obtain ⟨b, hb, hbHi⟩ := exists_mem_eq_bboxHi (Finset.singleton_nonempty p) j
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  linarith

/-- Left child index stored at `treeNode[4 * u + 1]`. -/
@[expose] def treeLeftIdx (mem : ℕ → realRAM.Value) (treeNodeBase u : ℕ) : ℕ :=
  match mem (treeNodeBase + 4 * u + 1) with
  | .inl v => v
  | _ => 0

theorem treeLeftIdx_of_mem {mem : ℕ → realRAM.Value} {treeNodeBase u v : ℕ}
    (h : mem (treeNodeBase + 4 * u + 1) = .inl v) :
    treeLeftIdx mem treeNodeBase u = v := by simp [treeLeftIdx, h]

theorem treeLeftIdx_congr {m₁ m₂ : ℕ → realRAM.Value} {treeNodeBase u : ℕ}
    (h : m₁ (treeNodeBase + 4 * u + 1) = m₂ (treeNodeBase + 4 * u + 1)) :
    treeLeftIdx m₁ treeNodeBase u = treeLeftIdx m₂ treeNodeBase u := by simp [treeLeftIdx, h]

/-- Right child index stored at `treeNode[4 * u + 2]`. -/
@[expose] def treeRightIdx (mem : ℕ → realRAM.Value) (treeNodeBase u : ℕ) : ℕ :=
  match mem (treeNodeBase + 4 * u + 2) with
  | .inl v => v
  | _ => 0

theorem treeRightIdx_of_mem {mem : ℕ → realRAM.Value} {treeNodeBase u v : ℕ}
    (h : mem (treeNodeBase + 4 * u + 2) = .inl v) :
    treeRightIdx mem treeNodeBase u = v := by simp [treeRightIdx, h]

theorem treeRightIdx_congr {m₁ m₂ : ℕ → realRAM.Value} {treeNodeBase u : ℕ}
    (h : m₁ (treeNodeBase + 4 * u + 2) = m₂ (treeNodeBase + 4 * u + 2)) :
    treeRightIdx m₁ treeNodeBase u = treeRightIdx m₂ treeNodeBase u := by simp [treeRightIdx, h]

private theorem nodeFinalized_internal_children {d : ℕ} {hd : 0 < d} {mem : ℕ → realRAM.Value}
    {treeNodeBase treeCtrBase nextNode u : ℕ} {pts : List (Point d)} {nmeta : ℕ → NodeMeta hd}
    (hF : NodeFinalized hd mem treeNodeBase treeCtrBase pts nextNode nmeta u)
    (h2 : 2 ≤ (nmeta u).P.card) :
    let ul := treeLeftIdx mem treeNodeBase u
    let ur := treeRightIdx mem treeNodeBase u
    ul < nextNode ∧ ur < nextNode ∧
    mem (treeNodeBase + 4 * u) = .inl 1 ∧
    mem (treeNodeBase + 4 * u + 1) = .inl ul ∧
    mem (treeNodeBase + 4 * u + 2) = .inl ur ∧
    mem (treeNodeBase + 4 * u + 3) = .inr (bboxMaxSide hd (nmeta u).P (nmeta u).hP) ∧
    (∀ j : Fin d,
      mem (treeCtrBase + u * d + j.val) = .inr (bboxCenter (nmeta u).P (nmeta u).hP j)) ∧
    (nmeta u).P = (nmeta ul).P ∪ (nmeta ur).P ∧
    Disjoint (nmeta ul).P (nmeta ur).P ∧
    (nmeta ul).P.card < (nmeta u).P.card ∧
    (nmeta ur).P.card < (nmeta u).P.card ∧
    (∀ p, (nmeta ul).B.Mem p → (nmeta u).B.Mem p) ∧
    (∀ p, (nmeta ur).B.Mem p → (nmeta u).B.Mem p) ∧
    (∀ p, ¬ ((nmeta ul).B.Mem p ∧ (nmeta ur).B.Mem p)) ∧
    (nmeta ul).B.SideGe (bboxMaxSide hd (nmeta u).P (nmeta u).hP / 2) ∧
    (nmeta ur).B.SideGe (bboxMaxSide hd (nmeta u).P (nmeta u).hP / 2) := by
  rcases hF with ⟨hc1, _⟩ | ⟨_, ul, ur, _, _, _, hulLt, hurLt, h0, h1, h2m, h3, hctr,
      hU, hD, hcl, hcr, hbl, hbr, hbD, hsl, hsr⟩
  · omega
  · have hL : treeLeftIdx mem treeNodeBase u = ul := by simp [treeLeftIdx, h1]
    have hR : treeRightIdx mem treeNodeBase u = ur := by simp [treeRightIdx, h2m]
    dsimp only; rw [hL, hR]
    exact ⟨hulLt, hurLt, h0, h1, h2m, h3, hctr, hU, hD, hcl, hcr, hbl, hbr, hbD, hsl, hsr⟩

private theorem nodeFinalized_leaf {d : ℕ} {hd : 0 < d} {mem : ℕ → realRAM.Value}
    {treeNodeBase treeCtrBase nextNode u : ℕ} {pts : List (Point d)} {nmeta : ℕ → NodeMeta hd}
    (hF : NodeFinalized hd mem treeNodeBase treeCtrBase pts nextNode nmeta u)
    (hNot2 : ¬ 2 ≤ (nmeta u).P.card) :
    ∃ (pIdx : ℕ) (hp : pIdx < pts.length),
      (nmeta u).P = {pts[pIdx]'hp} ∧
      mem (treeNodeBase + 4 * u) = .inl 0 ∧
      mem (treeNodeBase + 4 * u + 1) = .inl pIdx ∧
      mem (treeNodeBase + 4 * u + 3) = .inr (0 : ℝ) ∧
      ∀ j : Fin d, mem (treeCtrBase + u * d + j.val) = .inr ((pts[pIdx]'hp) j) := by
  rcases hF with ⟨_, pIdx, hp, hP, h0, h1, h3, hctr⟩ | ⟨hc2, _⟩
  · exact ⟨pIdx, hp, hP, h0, h1, h3, hctr⟩
  · exact absurd hc2 hNot2

/-- Recursively decode node `u < nextNode` from finalized flat tree memory into a `SplitTree d`. -/
private noncomputable def extractNode {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value)
    (treeNodeBase treeCtrBase nextNode : ℕ) (pts : List (Point d))
    (nmeta : ℕ → NodeMeta hd)
    (hFin : ∀ u < nextNode, NodeFinalized hd mem treeNodeBase treeCtrBase pts nextNode nmeta u)
    (u : ℕ) : SplitTree d := by
  classical
  exact if hu : u < nextNode then
    if h2 : 2 ≤ (nmeta u).P.card then
      .node (nmeta u).P (nmeta u).B
        (extractNode hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
          (treeLeftIdx mem treeNodeBase u))
        (extractNode hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
          (treeRightIdx mem treeNodeBase u))
    else
      let hL := nodeFinalized_leaf (hFin u hu) h2
      .leaf (pts[hL.choose]'hL.choose_spec.choose) (nmeta u).B
  else .leaf 0 (OuterBox.univ d)
termination_by if u < nextNode then (nmeta u).P.card else 0
decreasing_by
  · have hc := nodeFinalized_internal_children (hFin u hu) h2
    simp only [hu, hc.1, ↓reduceIte]; exact hc.2.2.2.2.2.2.2.2.2.1
  · have hc := nodeFinalized_internal_children (hFin u hu) h2
    simp only [hu, hc.2.1, ↓reduceIte]; exact hc.2.2.2.2.2.2.2.2.2.2.1

/-- Preorder list of all node indices in the subtree rooted at `u < nextNode`. -/
private noncomputable def extractNodeList {d : ℕ} (hd : 0 < d) (mem : ℕ → realRAM.Value)
    (treeNodeBase treeCtrBase nextNode : ℕ) (pts : List (Point d))
    (nmeta : ℕ → NodeMeta hd)
    (hFin : ∀ u < nextNode, NodeFinalized hd mem treeNodeBase treeCtrBase pts nextNode nmeta u)
    (u : ℕ) : List ℕ := by
  classical
  exact if hu : u < nextNode then
    if h2 : 2 ≤ (nmeta u).P.card then
      u :: (extractNodeList hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
              (treeLeftIdx mem treeNodeBase u) ++
            extractNodeList hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
              (treeRightIdx mem treeNodeBase u))
    else [u]
  else []
termination_by if u < nextNode then (nmeta u).P.card else 0
decreasing_by
  · have hc := nodeFinalized_internal_children (hFin u hu) h2
    simp only [hu, hc.1, ↓reduceIte]; exact hc.2.2.2.2.2.2.2.2.2.1
  · have hc := nodeFinalized_internal_children (hFin u hu) h2
    simp only [hu, hc.2.1, ↓reduceIte]; exact hc.2.2.2.2.2.2.2.2.2.2.1

/-- Decode finalized Stage 2 tree memory on `2 * n - 1` nodes (`n ≥ 2`) into a well-formed
`SplitTree d`, a per-node decoding function `subTree : ℕ → SplitTree d` satisfying `WSPDTreeMemAt`,
and a `List.Perm` relating the internal nodes in `List.range (2 * n - 1)` to
`(subTree 0).internalChildren`. -/
theorem extractSplitTree {d : ℕ} (hd : 0 < d) {mem : ℕ → realRAM.Value}
    {treeNodeBase treeCtrBase : ℕ} {pts : List (Point d)} (hPtsNd : pts.Nodup)
    (hn2 : 2 ≤ pts.length) {nmeta : ℕ → NodeMeta hd}
    (hRootP : (nmeta 0).P = idxPtsSet pts (List.range pts.length))
    (hFin : ∀ u < 2 * pts.length - 1,
      NodeFinalized hd mem treeNodeBase treeCtrBase pts (2 * pts.length - 1) nmeta u) :
    ∃ (subTree : ℕ → SplitTree d),
      (subTree 0).pts = idxPtsSet pts (List.range pts.length) ∧
      (subTree 0).WF hd ∧
      WSPDTreeMemAt hd mem treeNodeBase treeCtrBase (2 * pts.length - 1) subTree ∧
      (∀ u < 2 * pts.length - 1, (subTree u).pts ⊆ (subTree 0).pts) ∧
      List.Perm
        (((List.range (2 * pts.length - 1)).filter fun w ↦
            decide (mem (treeNodeBase + 4 * w) = .inl 1)).map fun w ↦
          (subTree (treeLeftIdx mem treeNodeBase w),
            subTree (treeRightIdx mem treeNodeBase w)))
        (subTree 0).internalChildren := by
  classical
  set nextNode := 2 * pts.length - 1
  let subTree : ℕ → SplitTree d :=
    extractNode hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
  let nodeList : ℕ → List ℕ :=
    extractNodeList hd mem treeNodeBase treeCtrBase nextNode pts nmeta hFin
  -- Simultaneous structural induction on `(nmeta u).P.card`.
  have hInd : ∀ (c u : ℕ), u < nextNode → (nmeta u).P.card = c →
      (subTree u).pts = (nmeta u).P ∧
      (subTree u).outer = (nmeta u).B ∧
      (∃ hwf : (subTree u).WF hd,
        mem (treeNodeBase + 4 * u + 3) = .inr ((subTree u).maxSide hd) ∧
        (∀ j : Fin d,
          mem (treeCtrBase + u * d + j.val) =
            .inr (bboxCenter (subTree u).pts hwf.nonempty j)) ∧
        (match subTree u with
         | .leaf _ _ => mem (treeNodeBase + 4 * u) = .inl 0
         | .node _ _ l r =>
           ∃ ul ur : ℕ, ul < nextNode ∧ ur < nextNode ∧
             mem (treeNodeBase + 4 * u) = .inl 1 ∧
             mem (treeNodeBase + 4 * u + 1) = .inl ul ∧
             mem (treeNodeBase + 4 * u + 2) = .inl ur ∧
             subTree ul = l ∧ subTree ur = r)) ∧
      (nodeList u).Nodup ∧
      (nodeList u).length = 2 * (nmeta u).P.card - 1 ∧
      (∀ w ∈ nodeList u, w < nextNode ∧ (nmeta w).P ⊆ (nmeta u).P) ∧
      (((nodeList u).filter fun w ↦ decide (mem (treeNodeBase + 4 * w) = .inl 1)).map fun w ↦
        (subTree (treeLeftIdx mem treeNodeBase w),
          subTree (treeRightIdx mem treeNodeBase w))) = (subTree u).internalChildren := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro u hu hcard
      by_cases h2 : 2 ≤ (nmeta u).P.card
      · have hc := nodeFinalized_internal_children (hFin u hu) h2
        set ul := treeLeftIdx mem treeNodeBase u
        set ur := treeRightIdx mem treeNodeBase u
        have hSubEq : subTree u = .node (nmeta u).P (nmeta u).B (subTree ul) (subTree ur) := by
          conv_lhs => dsimp only [subTree]; unfold extractNode
          rw [dite_eq_left hu, dite_eq_left h2]
        have hListEq : nodeList u = u :: (nodeList ul ++ nodeList ur) := by
          conv_lhs => dsimp only [nodeList]; unfold extractNodeList
          rw [dite_eq_left hu, dite_eq_left h2]
        have hL := ih (nmeta ul).P.card (by have := hc.2.2.2.2.2.2.2.2.2.1; omega) ul hc.1 rfl
        have hR := ih (nmeta ur).P.card (by have := hc.2.2.2.2.2.2.2.2.2.2.1; omega) ur hc.2.1 rfl
        have hUnion : (subTree ul).pts ∪ (subTree ur).pts = (nmeta u).P := by
          rw [hL.1, hR.1]; exact hc.2.2.2.2.2.2.2.1.symm
        have hDisj : Disjoint (subTree ul).pts (subTree ur).pts := by
          rw [hL.1, hR.1]; exact hc.2.2.2.2.2.2.2.2.1
        have hWFu : (subTree u).WF hd := by
          rw [hSubEq]
          exact ⟨(nmeta u).hP, h2, hUnion, hDisj, (nmeta u).hMem,
            fun p hp ↦ hc.2.2.2.2.2.2.2.2.2.2.2.1 p (hL.2.1 ▸ hp),
            fun p hp ↦ hc.2.2.2.2.2.2.2.2.2.2.2.2.1 p (hR.2.1 ▸ hp),
            fun p ⟨hp1, hp2⟩ ↦ hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p ⟨hL.2.1 ▸ hp1, hR.2.1 ▸ hp2⟩,
            hL.2.1 ▸ hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hR.2.1 ▸ hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            hL.2.2.1.choose, hR.2.2.1.choose⟩
        have hPtsU : (subTree u).pts = (nmeta u).P := by rw [hSubEq]; rfl
        have hOutU : (subTree u).outer = (nmeta u).B := by rw [hSubEq]; rfl
        have hMsU : mem (treeNodeBase + 4 * u + 3) = .inr ((subTree u).maxSide hd) := by
          rw [SplitTree.maxSide_eq hd hWFu.nonempty]
          simpa [hPtsU] using hc.2.2.2.2.2.1
        have hCtrU : ∀ j : Fin d, mem (treeCtrBase + u * d + j.val) =
            .inr (bboxCenter (subTree u).pts hWFu.nonempty j) := fun j ↦ by
          simpa [hPtsU] using hc.2.2.2.2.2.2.1 j
        have hCardSum : (nmeta u).P.card = (nmeta ul).P.card + (nmeta ur).P.card := by
          rw [hc.2.2.2.2.2.2.2.1, Finset.card_union_of_disjoint hc.2.2.2.2.2.2.2.2.1]
        have hCardLPos : 1 ≤ (nmeta ul).P.card := Finset.card_pos.mpr (nmeta ul).hP
        have hCardRPos : 1 ≤ (nmeta ur).P.card := Finset.card_pos.mpr (nmeta ur).hP
        have hNotInL : u ∉ nodeList ul := fun hmem ↦ by
          have hsub := (hL.2.2.2.2.2.1 u hmem).2
          have hle := Finset.card_le_card hsub
          have hlt := hc.2.2.2.2.2.2.2.2.2.1
          omega
        have hNotInR : u ∉ nodeList ur := fun hmem ↦ by
          have hsub := (hR.2.2.2.2.2.1 u hmem).2
          have hle := Finset.card_le_card hsub
          have hlt := hc.2.2.2.2.2.2.2.2.2.2.1
          omega
        have hDisjLR : List.Disjoint (nodeList ul) (nodeList ur) := fun w hwl hwr ↦ by
          obtain ⟨q, hq⟩ := (nmeta w).hP
          exact Finset.disjoint_left.mp hc.2.2.2.2.2.2.2.2.1
            ((hL.2.2.2.2.2.1 w hwl).2 hq) ((hR.2.2.2.2.2.1 w hwr).2 hq)
        have hNodupU : (nodeList u).Nodup := by
          rw [hListEq, List.nodup_cons, List.mem_append]
          exact ⟨fun h ↦ h.elim hNotInL hNotInR,
            List.nodup_append.mpr ⟨hL.2.2.2.1, hR.2.2.2.1,
              fun a ha b hb heq ↦ hDisjLR ha (heq ▸ hb)⟩⟩
        have hLenU : (nodeList u).length = 2 * (nmeta u).P.card - 1 := by
          rw [hListEq, List.length_cons, List.length_append, hL.2.2.2.2.1,
            hR.2.2.2.2.1]
          omega
        have hMemU : ∀ w ∈ nodeList u, w < nextNode ∧ (nmeta w).P ⊆ (nmeta u).P := by
          intro w hw
          rw [hListEq, List.mem_cons, List.mem_append] at hw
          rcases hw with rfl | hwl | hwr
          · exact ⟨hu, Finset.Subset.refl _⟩
          · have h1 := hL.2.2.2.2.2.1 w hwl
            exact ⟨h1.1, h1.2.trans (hc.2.2.2.2.2.2.2.1 ▸ Finset.subset_union_left)⟩
          · have h1 := hR.2.2.2.2.2.1 w hwr
            exact ⟨h1.1, h1.2.trans (hc.2.2.2.2.2.2.2.1 ▸ Finset.subset_union_right)⟩
        have hFiltU : (((nodeList u).filter fun w ↦
            decide (mem (treeNodeBase + 4 * w) = .inl 1)).map fun w ↦
              (subTree (treeLeftIdx mem treeNodeBase w),
                subTree (treeRightIdx mem treeNodeBase w))) = (subTree u).internalChildren := by
          rw [hListEq, hSubEq, List.filter_cons_of_pos (by simp [hc.2.2.1]), List.filter_append,
            List.map_cons, List.map_append, hL.2.2.2.2.2.2, hR.2.2.2.2.2.2]
          rfl
        refine ⟨hPtsU, hOutU, ⟨hWFu, hMsU, hCtrU, ?_⟩, hNodupU, hLenU, hMemU, hFiltU⟩
        rw [hSubEq]
        exact ⟨ul, ur, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, rfl, rfl⟩
      · have hLeaf := nodeFinalized_leaf (hFin u hu) h2
        set pIdx := hLeaf.choose
        have hp : pIdx < pts.length := hLeaf.choose_spec.choose
        obtain ⟨hP, h0, _, h3, hctr⟩ := hLeaf.choose_spec.choose_spec
        have hSubEq : subTree u = .leaf (pts[pIdx]'hp) (nmeta u).B := by
          conv_lhs => dsimp only [subTree]; unfold extractNode
          rw [dite_eq_left hu, dite_eq_right h2]
        have hListEq : nodeList u = [u] := by
          conv_lhs => dsimp only [nodeList]; unfold extractNodeList
          rw [dite_eq_left hu, dite_eq_right h2]
        have hPtsU : (subTree u).pts = (nmeta u).P := by rw [hSubEq, hP]; rfl
        have hOutU : (subTree u).outer = (nmeta u).B := by rw [hSubEq]; rfl
        have hWFu : (subTree u).WF hd := by
          rw [hSubEq]
          exact (nmeta u).hMem _ (hP ▸ Finset.mem_singleton_self _)
        have hMsU : mem (treeNodeBase + 4 * u + 3) = .inr ((subTree u).maxSide hd) := by
          rw [hSubEq, SplitTree.maxSide_leaf]; exact h3
        have hCtrU : ∀ j : Fin d, mem (treeCtrBase + u * d + j.val) =
            .inr (bboxCenter (subTree u).pts hWFu.nonempty j) := fun j ↦ by
          have heq : bboxCenter (subTree u).pts hWFu.nonempty j = (pts[pIdx]'hp) j := by
            simp only [hSubEq, SplitTree.pts_leaf]; exact bboxCenter_singleton _ j
          rw [heq]; exact hctr j
        have hCard1 : (nmeta u).P.card = 1 := by rw [hP, Finset.card_singleton]
        have hNotInt : ¬ (mem (treeNodeBase + 4 * u) = .inl 1) := by rw [h0]; simp
        have hFiltU : (((nodeList u).filter fun w ↦
            decide (mem (treeNodeBase + 4 * w) = .inl 1)).map fun w ↦
              (subTree (treeLeftIdx mem treeNodeBase w),
                subTree (treeRightIdx mem treeNodeBase w))) = (subTree u).internalChildren := by
          rw [hListEq, hSubEq, List.filter_cons_of_neg (by simp [hNotInt])]
          rfl
        refine ⟨hPtsU, hOutU, ⟨hWFu, hMsU, hCtrU, ?_⟩, ?_, ?_, ?_, hFiltU⟩
        · rw [hSubEq]; exact h0
        · rw [hListEq]; exact List.nodup_singleton u
        · rw [hListEq, hCard1]; simp
        · intro w hw; rw [hListEq, List.mem_singleton] at hw; subst hw
          exact ⟨hu, Finset.Subset.refl _⟩
  have h0Lt : 0 < nextNode := by omega
  have hRoot := hInd (nmeta 0).P.card 0 h0Lt rfl
  have hCardRoot : (nmeta 0).P.card = pts.length := by
    rw [hRootP, card_idxPtsSet_of_nodup hPtsNd List.nodup_range fun p hp ↦ List.mem_range.mp hp,
      List.length_range]
  have hPermNodes : List.Perm (List.range nextNode) (nodeList 0) := by
    rw [List.perm_ext_iff_of_nodup List.nodup_range hRoot.2.2.2.1]
    have hSub : (nodeList 0).toFinset ⊆ Finset.range nextNode := fun w hw ↦
      Finset.mem_range.mpr (hRoot.2.2.2.2.2.1 w (List.mem_toFinset.mp hw)).1
    have hCardEq : (Finset.range nextNode).card ≤ (nodeList 0).toFinset.card := by
      rw [Finset.card_range, List.toFinset_card_of_nodup hRoot.2.2.2.1,
        hRoot.2.2.2.2.1, hCardRoot]
    have hFsEq : (nodeList 0).toFinset = Finset.range nextNode :=
      Finset.eq_of_subset_of_card_le hSub hCardEq
    intro w
    rw [List.mem_range, ← Finset.mem_range, ← hFsEq, List.mem_toFinset]
  refine ⟨subTree, hRoot.1.trans hRootP, hRoot.2.2.1.choose, fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · exact (hInd (nmeta u).P.card u hu rfl).2.2.1
  · rw [(hInd (nmeta u).P.card u hu rfl).1, hRoot.1]
    exact (hRoot.2.2.2.2.2.1 u (hPermNodes.mem_iff.mp (List.mem_range.mpr hu))).2
  · rw [← hRoot.2.2.2.2.2.2]
    exact (hPermNodes.filter _).map _

end Papers.arxiv_2502_17600
