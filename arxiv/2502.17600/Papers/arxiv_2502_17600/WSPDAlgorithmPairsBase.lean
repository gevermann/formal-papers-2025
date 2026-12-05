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

public import Papers.arxiv_2502_17600.WSPDAlgorithmTree
public import Papers.arxiv_2502_17600.WSPD

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 3 Combinatorial & Distance Helpers for WSPD Pair Generation (`arXiv:2502.17600`)

This module implements Stage 3 of the Callahan–Kosaraju `O_d(n log n + s^d n)` WSPD algorithm
(Lemma `callahan`, `main.tex:440-442`): iterating over all internal nodes of the finalized fair
split tree in `(rwTreeNode, rwTreeCtr)` and running an iterative DFS using the exact polynomial
separation test `(s + 2)^2 * d * max(L_u, L_v)^2 ≤ 4 * ‖c_u - c_v‖^2` to emit all well-separated
node-index pairs into `rwOutPairs` in `O(d * (|W| + n))` Real-RAM steps.

## Main definitions

- `SplitTree.depth`: tree depth bounding the explicit DFS stack height.
- `OutPairsAt`: output memory predicate for emitted node-index pairs `(u_k, v_k)`.
- `wspdComputeCoefCode`, `wspdSqDistCode`, `wspdFindPairsDFSCode`, `wspdFindPairsCode`.

## Main results

- `isPairSeparated_iff_sq`: exact equivalence between `isPairSeparated` and the square-root-free
  polynomial test.
- `allPairs_eq_flatMap_internalChildren`: expresses `allPairs` via `internalChildren`.
- `WSPD.ofPerm`: transports a `WSPD` across any `List.Perm` of its pairs list.
- `exec_wspdFindPairsCode`: proves Stage 3 emits an exact permutation of `allPairs hd s (subTree 0)`
  in `(22 * d + 115) * outPairs.length + 24 * nextNode + 4 * d + 20` Real-RAM steps.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Combinatorial helpers for Stage 3 -/

/-- Height (maximum root-to-leaf edge count) of a `SplitTree`. -/
@[expose] def SplitTree.depth {d : ℕ} : SplitTree d → ℕ
  | .leaf _ _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

@[simp] theorem SplitTree.depth_leaf {d : ℕ} (p : Point d) (B : OuterBox d) :
    (SplitTree.leaf p B).depth = 0 := rfl

@[simp] theorem SplitTree.depth_node {d : ℕ} (P : Finset (Point d)) (B : OuterBox d)
    (l r : SplitTree d) :
    (SplitTree.node P B l r).depth = 1 + max l.depth r.depth := rfl

theorem SplitTree.depth_le_internalCount {d : ℕ} (t : SplitTree d) :
    t.depth ≤ t.internalCount := by
  induction t with
  | leaf _ _ => simp
  | node _ _ l r ihl ihr =>
    simp only [SplitTree.depth_node, SplitTree.internalCount_node]
    omega

theorem allPairs_eq_flatMap_internalChildren {d : ℕ} (hd : 0 < d) (s : ℝ) (t : SplitTree d) :
    allPairs hd s t = t.internalChildren.flatMap fun lr ↦ findPairs hd s lr.1 lr.2 := by
  induction t with
  | leaf _ _ => simp
  | node _ _ l r ihl ihr =>
    simp only [allPairs_node, SplitTree.internalChildren_node, List.flatMap_cons,
      List.flatMap_append, List.append_assoc, ihl, ihr]

/-- Exact square-root-free polynomial equivalence for `isPairSeparated`. -/
theorem isPairSeparated_iff_sq {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {u v : SplitTree d} (hu : u.WF hd) (hv : v.WF hd) :
    isPairSeparated hd s u v ↔
      (s + 2) * (s + 2) * (d : ℝ) *
          (max (u.maxSide hd) (v.maxSide hd) * max (u.maxSide hd) (v.maxSide hd)) ≤
        4 * ∑ j : Fin d,
          (bboxCenter u.pts hu.nonempty j - bboxCenter v.pts hv.nonempty j) *
          (bboxCenter u.pts hu.nonempty j - bboxCenter v.pts hv.nonempty j) := by
  have hMu : u.maxSide hd = bboxMaxSide hd u.pts hu.nonempty := SplitTree.maxSide_eq hd hu.nonempty
  have hMv : v.maxSide hd = bboxMaxSide hd v.pts hv.nonempty := SplitTree.maxSide_eq hd hv.nonempty
  set M := max (bboxMaxSide hd u.pts hu.nonempty) (bboxMaxSide hd v.pts hv.nonempty)
  have hM0 : 0 ≤ M := le_trans (bboxMaxSide_nonneg hd hu.nonempty) (le_max_left _ _)
  set D := dist (bboxCenter u.pts hu.nonempty) (bboxCenter v.pts hv.nonempty)
  have hD0 : 0 ≤ D := dist_nonneg
  have hDsq : D ^ 2 = ∑ j : Fin d,
      (bboxCenter u.pts hu.nonempty j - bboxCenter v.pts hv.nonempty j) *
      (bboxCenter u.pts hu.nonempty j - bboxCenter v.pts hv.nonempty j) := by
    dsimp only [D]
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.dist_eq, sq_abs, sq]
  set A := (s + 2) * ((Real.sqrt d / 2) * M)
  have hA0 : 0 ≤ A := by positivity
  have hAsq : 4 * A ^ 2 = (s + 2) * (s + 2) * (d : ℝ) * (M * M) := by
    have hsqd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    dsimp only [A]
    calc
      4 * ((s + 2) * ((Real.sqrt d / 2) * M)) ^ 2
        = (s + 2) * (s + 2) * Real.sqrt d ^ 2 * (M * M) := by ring
      _ = (s + 2) * (s + 2) * (d : ℝ) * (M * M) := by rw [hsqd]
  rw [hMu, hMv]
  constructor
  · rintro ⟨_, _, hle⟩
    change A ≤ D at hle
    have hsq : A ^ 2 ≤ D ^ 2 := by nlinarith
    rw [← hAsq, ← hDsq]
    linarith
  · intro hle
    refine ⟨hu.nonempty, hv.nonempty, ?_⟩
    rw [← hAsq, ← hDsq] at hle
    change A ≤ D
    nlinarith

/-- Any `List.Perm L₁ L₂` induces an explicit index bijection `Fin L₁.length ≃ Fin L₂.length`. -/
private theorem perm_exists_equiv {α : Type*} {L₁ L₂ : List α} (h : List.Perm L₁ L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₂.get (e i) = L₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := fun i ↦ i.cases (0 : Fin (l₂.length + 1)) fun j ↦ (e j).succ
        invFun := fun i ↦ i.cases (0 : Fin (l₁.length + 1)) fun j ↦ (e.symm j).succ
        left_inv := fun i ↦ by
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp
        right_inv := fun i ↦ by
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp }
    refine ⟨e', fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp [e']
    | succ j => simpa [e'] using he j
  | @swap x y l =>
    let e' : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2))
    refine ⟨e', fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simp [e']
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [e']
      | succ k =>
        have h0 : k.succ.succ ≠ (0 : Fin (l.length + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have h1 : k.succ.succ ≠ (1 : Fin (l.length + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hEq : e' k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne h0 h1
        rw [hEq]; rfl
  | @trans l₁ l₂ l₃ _ _ ih1 ih2 =>
    obtain ⟨e1, he1⟩ := ih1
    obtain ⟨e2, he2⟩ := ih2
    exact ⟨e1.trans e2, fun i ↦ (he2 (e1 i)).trans (he1 i)⟩

/-- Transport a `WSPD S s` across any permutation of its pairs list. -/
noncomputable def WSPD.ofPerm {d : ℕ} {S : Finset (Point d)} {s : ℝ} (W : WSPD S s)
    {L : List (Finset (Point d) × Finset (Point d))} (hPerm : List.Perm L W.pairs) :
    WSPD S s where
  pairs := L
  left_subset := fun ab hab ↦ W.left_subset ab (hPerm.subset hab)
  right_subset := fun ab hab ↦ W.right_subset ab (hPerm.subset hab)
  well_separated := fun ab hab ↦ W.well_separated ab (hPerm.subset hab)
  covers_unique := fun p hp q hq hpq ↦ by
    obtain ⟨e, he⟩ := perm_exists_equiv hPerm
    obtain ⟨i0, hi0, huniq⟩ := W.covers_unique p hp q hq hpq
    refine ⟨e.symm i0, ?_, fun j hj ↦ ?_⟩
    · dsimp only; have := he (e.symm i0); rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hi0
    · have hj' : (p ∈ (W.pairs.get (e j)).1 ∧ q ∈ (W.pairs.get (e j)).2) ∨
          (p ∈ (W.pairs.get (e j)).2 ∧ q ∈ (W.pairs.get (e j)).1) := by
        rw [he j]; exact hj
      have heq := huniq (e j) hj'
      exact e.injective (by rw [heq, Equiv.apply_symm_apply])

@[simp] theorem WSPD.ofPerm_pairs {d : ℕ} {S : Finset (Point d)} {s : ℝ} (W : WSPD S s)
    {L : List (Finset (Point d) × Finset (Point d))} (hPerm : List.Perm L W.pairs) :
    (W.ofPerm hPerm).pairs = L := by
  simp [WSPD.ofPerm]

/-! ### Part 2: Stage 3 registers, predicates, and arithmetic helpers -/

/-- Stage 3 register holding `(s + 2)^2 * d`. -/
abbrev rpCoef : Fin rWSPD := 22
/-- Stage 3 register holding the real constant `4`. -/
abbrev rpFour : Fin rWSPD := 23
/-- Stage 3 register holding the natural constant `0`. -/
abbrev rpZero : Fin rWSPD := 24
/-- Stage 3 register holding the outer internal-node loop index `w`. -/
abbrev rpW : Fin rWSPD := 25
/-- Stage 3 register holding the explicit DFS stack pointer. -/
abbrev rpSP : Fin rWSPD := 26
/-- Stage 3 register holding the first popped split-tree node index `u`. -/
abbrev rpU : Fin rWSPD := 27
/-- Stage 3 register holding the second popped split-tree node index `v`. -/
abbrev rpV : Fin rWSPD := 28
/-- Stage 3 register holding the max bounding-box side `L_u` of node `u`. -/
abbrev rpLu : Fin rWSPD := 29
/-- Stage 3 register holding the max bounding-box side `L_v` of node `v`. -/
abbrev rpLv : Fin rWSPD := 30
/-- Stage 3 register holding `max(L_u, L_v)`. -/
abbrev rpMaxL : Fin rWSPD := 31
/-- Stage 3 register holding the squared center distance `‖c_u - c_v‖^2`. -/
abbrev rpSqD : Fin rWSPD := 32
/-- Stage 3 register holding the center-table row offset of node `u`. -/
abbrev rpRowU : Fin rWSPD := 33
/-- Stage 3 register holding the center-table row offset of node `v`. -/
abbrev rpRowV : Fin rWSPD := 34
/-- Stage 3 register holding the left child node index during a split. -/
abbrev rpC1 : Fin rWSPD := 35
/-- Stage 3 register holding the coordinate loop index `j` for squared distance. -/
abbrev rpJ : Fin rWSPD := 36
/-- Stage 3 register holding the right child node index during a split. -/
abbrev rpC2 : Fin rWSPD := 37
/-- Stage 3 register holding a single coordinate difference `c_u[j] - c_v[j]`. -/
abbrev rpDiff : Fin rWSPD := 38
/-- Stage 3 register holding the separation test left-hand side. -/
abbrev rpLhs : Fin rWSPD := 39
/-- Stage 3 register holding a computed memory address. -/
abbrev rpAddr : Fin rWSPD := 40
/-- Stage 3 register holding a natural scratch value. -/
abbrev rpTmp : Fin rWSPD := 41
/-- Stage 3 register holding the first real scratch operand. -/
abbrev rpVal1 : Fin rWSPD := 42
/-- Stage 3 register holding the second real scratch operand. -/
abbrev rpVal2 : Fin rWSPD := 43

/-- DFS stack array stores `stk` at `stackBase + 2 * i` (`0 ≤ i < stk.length`). -/
@[expose] def StackAt (mem : ℕ → realRAM.Value) (stackBase : ℕ) (stk : List (ℕ × ℕ)) : Prop :=
  ∀ (i : ℕ) (hi : i < stk.length),
    mem (stackBase + 2 * i) = .inl (stk[i]'hi).1 ∧
    mem (stackBase + 2 * i + 1) = .inl (stk[i]'hi).2

/-- Output pairs array stores `out` at `outPairsBase + 2 * k` (`0 ≤ k < out.length`). -/
@[expose] def OutPairsAt (mem : ℕ → realRAM.Value) (outPairsBase : ℕ)
    (out : List (ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (hk : k < out.length),
    mem (outPairsBase + 2 * k) = .inl (out[k]'hk).1 ∧
    mem (outPairsBase + 2 * k + 1) = .inl (out[k]'hk).2

/-- Scratch registers clobbered by `wspdFindPairsCode`. -/
@[expose] def findPairsScratchRegs : List (Fin rWSPD) :=
  [rwOutCnt, rpCoef, rpFour, rpZero, rpW, rpSP, rpU, rpV, rpLu, rpLv, rpMaxL, rpSqD,
    rpRowU, rpRowV, rpC1, rpJ, rpC2, rpDiff, rpLhs, rpAddr, rpTmp, rpVal1, rpVal2]

/-- Scratch registers clobbered by `wspdFindPairsDFSCode`. -/
@[expose] def dfsScratchRegs : List (Fin rWSPD) :=
  [rwOutCnt, rpSP, rpU, rpV, rpLu, rpLv, rpMaxL, rpSqD, rpRowU, rpRowV, rpC1, rpJ, rpC2,
    rpDiff, rpLhs, rpAddr, rpTmp, rpVal1, rpVal2]

/-- Compute `rpCoef := (s + 2)^2 * (d : ℝ)`, `rpFour := 4`, and `rpZero := 0`. -/
@[expose] def wspdComputeCoefCode : RCode rWSPD :=
  .seq (rConstInt rpVal1 0)
  (.seq (rConstInt rpVal2 1)
  (.seq (rConstNat rpJ 0)
  (.seq (rConstNat rpTmp 1)
  (.seq (.loop (tNatLt rpJ rwD)
          (.seq (rRealAdd rpVal1 rpVal1 rpVal2)
                (rNatAdd rpJ rpJ rpTmp)))
  (.seq (rConstInt rpVal2 2)
  (.seq (rRealAdd rpLhs rwS rpVal2)
  (.seq (rRealMul rpCoef rpLhs rpLhs)
  (.seq (rRealMul rpCoef rpCoef rpVal1)
  (.seq (rConstInt rpFour 4)
        (rConstNat rpZero 0))))))))))

theorem exec_wspdComputeCoefCode {d : ℕ} {s : ℝ} {x : RData rWSPD}
    (hD : x.regs rwD = .inl d) (hS : x.regs rwS = .inr s) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdComputeCoefCode x y (4 * d + 12) ∧
      (∀ reg, reg ∉ ([rpCoef, rpFour, rpZero, rpJ, rpLhs, rpTmp, rpVal1, rpVal2] :
        List (Fin rWSPD)) → y.regs reg = x.regs reg) ∧
      y.regs rpCoef = .inr ((s + 2) * (s + 2) * (d : ℝ)) ∧
      y.regs rpFour = .inr (4 : ℝ) ∧
      y.regs rpZero = .inl 0 ∧
      y.mem = x.mem := by
  let S : List (Fin rWSPD) := [rpCoef, rpFour, rpZero, rpJ, rpLhs, rpTmp, rpVal1, rpVal2]
  let x1 := x.set rpVal1 (.inr (0 : ℝ))
  let x2 := x1.set rpVal2 (.inr (1 : ℝ))
  let x3 := x2.set rpJ (.inl 0)
  let x4 := x3.set rpTmp (.inl 1)
  have e1 : RExecWithin rWSPD (rConstInt rpVal1 0) x x1 1 := by
    simpa [x1] using exec_rConstInt rpVal1 0 x
  have e2 : RExecWithin rWSPD (rConstInt rpVal2 1) x1 x2 1 := by
    simpa [x2] using exec_rConstInt rpVal2 1 x1
  have e3 := exec_rConstNat rpJ 0 x2
  have e4 := exec_rConstNat rpTmp 1 x3
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧ st.mem = x.mem ∧
    st.regs rpVal2 = .inr (1 : ℝ) ∧ st.regs rpTmp = .inl 1 ∧
    ∃ (j : ℕ), j ≤ d ∧ st.regs rpJ = .inl j ∧ st.regs rpVal1 = .inr (j : ℝ)
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rpJ with | .inl j => d - j | _ => 0
  have hQx4 : Q x4 :=
    ⟨fun reg hreg ↦ by
        dsimp [x4, x3, x2, x1]; repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rfl,
      by dsimp [x4, x3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         exact rdata_set_regs_self _ _ _,
      rdata_set_regs_self _ _ _, 0, Nat.zero_le _,
      by dsimp [x4]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _,
      by dsimp [x4, x3, x2]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
         simp [x1]⟩
  have hνx4 : ν x4 = d := by
    have hj : x4.regs rpJ = .inl 0 := by
      dsimp [x4]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _
    simp [ν, hj]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rpJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rRealAdd rpVal1 rpVal1 rpVal2) (rNatAdd rpJ rpJ rpTmp)) st st' 2 ∧
        Q st' ∧ ν st' < ν st := by
    intro st ⟨hFr, hMem, hV2, hTmp, j, hjLe, hJ, hV1⟩ hT
    have hjLt : j < d := (holds_tNatLt hJ ((hFr rwD (by decide)).trans hD)).mp hT
    let a1 := st.set rpVal1 (.inr ((j : ℝ) + 1))
    let a2 := a1.set rpJ (.inl (j + 1))
    have ea1 := exec_rRealAdd (d := rpVal1) hV1 hV2
    have ea2 : RExecWithin rWSPD (rNatAdd rpJ rpJ rpTmp) a1 a2 1 :=
      exec_rNatAdd (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hJ])
        (by dsimp [a1]; rw [rdata_set_regs_of_ne _ (by decide), hTmp])
    refine ⟨a2, ea1.seq ea2,
      ⟨fun reg hreg ↦ by
          dsimp [a2, a1]; repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact hFr reg hreg,
        hMem,
        by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           exact hV2,
        by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           exact hTmp,
        j + 1, hjLt, rdata_set_regs_self _ _ _,
        by dsimp [a2]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
           simp [Nat.cast_add]⟩,
      by simp only [ν, hJ, a2, rdata_set_regs_self]; omega⟩
  obtain ⟨z, eLoop, ⟨hzFr, hzMem, _, _, jEnd, _, hzJ, hzV1⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx4
  have hjEq : jEnd = d := by
    have : ¬ jEnd < d := fun h ↦ hExit ((holds_tNatLt hzJ ((hzFr rwD (by decide)).trans hD)).mpr h)
    omega
  subst jEnd
  let c1 := z.set rpVal2 (.inr (2 : ℝ))
  let c2 := c1.set rpLhs (.inr (s + 2))
  let c3 := c2.set rpCoef (.inr ((s + 2) * (s + 2)))
  let c4 := c3.set rpCoef (.inr ((s + 2) * (s + 2) * (d : ℝ)))
  let c5 := c4.set rpFour (.inr (4 : ℝ))
  let c6 := c5.set rpZero (.inl 0)
  have ec1 : RExecWithin rWSPD (rConstInt rpVal2 2) z c1 1 := by
    simpa [c1] using exec_rConstInt rpVal2 2 z
  have ec2 : RExecWithin rWSPD (rRealAdd rpLhs rwS rpVal2) c1 c2 1 :=
    exec_rRealAdd (by dsimp [c1]; rw [rdata_set_regs_of_ne _ (by decide)]
                      exact (hzFr rwS (by decide)).trans hS)
      (rdata_set_regs_self _ _ _)
  have ec3 : RExecWithin rWSPD (rRealMul rpCoef rpLhs rpLhs) c2 c3 1 :=
    exec_rRealMul (rdata_set_regs_self _ _ _) (rdata_set_regs_self _ _ _)
  have ec4 : RExecWithin rWSPD (rRealMul rpCoef rpCoef rpVal1) c3 c4 1 :=
    exec_rRealMul (rdata_set_regs_self _ _ _)
      (by dsimp [c3, c2, c1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hzV1)
  have ec5 : RExecWithin rWSPD (rConstInt rpFour 4) c4 c5 1 := by
    simpa [c5] using exec_rConstInt rpFour 4 c4
  have ec6 : RExecWithin rWSPD (rConstNat rpZero 0) c5 c6 1 := exec_rConstNat rpZero 0 c5
  refine ⟨c6,
    (e1.seq (e2.seq (e3.seq (e4.seq (eLoop.seq (ec1.seq (ec2.seq (ec3.seq (ec4.seq
      (ec5.seq ec6)))))))))).mono (by rw [hνx4]; omega),
    fun reg hreg ↦ by
      dsimp [c6, c5, c4, c3, c2, c1]
      repeat rw [rdata_set_of_not_mem hreg (by decide)]
      exact hzFr reg hreg,
    by dsimp [c6, c5]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
       exact rdata_set_regs_self _ _ _,
    by dsimp [c6]; rw [rdata_set_regs_of_ne _ (by decide)]; exact rdata_set_regs_self _ _ _,
    rdata_set_regs_self _ _ _, hzMem⟩

/-- Compute squared Euclidean distance `rpSqD := ∑_{j < d} (mem[rpRowU+j] - mem[rpRowV+j])^2`. -/
@[expose] def wspdSqDistCode : RCode rWSPD :=
  .seq (rConstInt rpSqD 0)
  (.seq (rConstNat rpJ 0)
  (.loop (tNatLt rpJ rwD)
    (.seq (rNatAdd rpAddr rpRowU rpJ)
    (.seq (rLoad rpVal1 rpAddr)
    (.seq (rNatAdd rpAddr rpRowV rpJ)
    (.seq (rLoad rpVal2 rpAddr)
    (.seq (rRealSub rpDiff rpVal1 rpVal2)
    (.seq (rRealMul rpDiff rpDiff rpDiff)
    (.seq (rRealAdd rpSqD rpSqD rpDiff)
    (.seq (rConstNat rpTmp 1)
          (rNatAdd rpJ rpJ rpTmp)))))))))))

theorem exec_wspdSqDistCode {d : ℕ} {x : RData rWSPD} {rowU rowV : ℕ}
    {cu cv : Fin d → ℝ}
    (hD : x.regs rwD = .inl d)
    (hRU : x.regs rpRowU = .inl rowU) (hRV : x.regs rpRowV = .inl rowV)
    (hCU : ∀ j : Fin d, x.mem (rowU + j.val) = .inr (cu j))
    (hCV : ∀ j : Fin d, x.mem (rowV + j.val) = .inr (cv j)) :
    ∃ y : RData rWSPD,
      RExecWithin rWSPD wspdSqDistCode x y (11 * d + 4) ∧
      (∀ reg, reg ∉ ([rpSqD, rpJ, rpDiff, rpAddr, rpTmp, rpVal1, rpVal2] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      y.regs rpSqD = .inr (∑ j : Fin d, (cu j - cv j) * (cu j - cv j)) ∧
      y.mem = x.mem := by
  let S : List (Fin rWSPD) := [rpSqD, rpJ, rpDiff, rpAddr, rpTmp, rpVal1, rpVal2]
  let term : ℕ → ℝ := fun k ↦ if hk : k < d then (cu ⟨k, hk⟩ - cv ⟨k, hk⟩) *
    (cu ⟨k, hk⟩ - cv ⟨k, hk⟩) else 0
  let x1 := x.set rpSqD (.inr (0 : ℝ))
  let x2 := x1.set rpJ (.inl 0)
  have e1 : RExecWithin rWSPD (rConstInt rpSqD 0) x x1 1 := by
    simpa [x1] using exec_rConstInt rpSqD 0 x
  have e2 := exec_rConstNat rpJ 0 x1
  let Q : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧ st.mem = x.mem ∧
    ∃ (j : ℕ), j ≤ d ∧ st.regs rpJ = .inl j ∧
      st.regs rpSqD = .inr (∑ k ∈ Finset.range j, term k)
  let ν : RData rWSPD → ℕ := fun st ↦
    match st.regs rpJ with | .inl j => d - j | _ => 0
  have hQx2 : Q x2 :=
    ⟨fun reg hreg ↦ by dsimp [x2, x1]; repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rfl, 0, Nat.zero_le _, rdata_set_regs_self _ _ _,
      by dsimp [x2]; rw [rdata_set_regs_of_ne _ (by decide)]; simp [x1]⟩
  have hνx2 : ν x2 = d := by simp [ν, x2]
  have hBody : ∀ st, Q st → (realRAMIS rWSPD).Holds (tNatLt rpJ rwD) st →
      ∃ st', RExecWithin rWSPD
        (.seq (rNatAdd rpAddr rpRowU rpJ)
        (.seq (rLoad rpVal1 rpAddr)
        (.seq (rNatAdd rpAddr rpRowV rpJ)
        (.seq (rLoad rpVal2 rpAddr)
        (.seq (rRealSub rpDiff rpVal1 rpVal2)
        (.seq (rRealMul rpDiff rpDiff rpDiff)
        (.seq (rRealAdd rpSqD rpSqD rpDiff)
        (.seq (rConstNat rpTmp 1)
              (rNatAdd rpJ rpJ rpTmp))))))))) st st' 9 ∧ Q st' ∧ ν st' < ν st := by
    intro st ⟨hFr, hMem, j, hjLe, hJ, hSq⟩ hT
    have hjLt : j < d := (holds_tNatLt hJ ((hFr rwD (by decide)).trans hD)).mp hT
    let jf : Fin d := ⟨j, hjLt⟩
    let a1 := st.set rpAddr (.inl (rowU + j))
    let a2 := a1.set rpVal1 (.inr (cu jf))
    let a3 := a2.set rpAddr (.inl (rowV + j))
    let a4 := a3.set rpVal2 (.inr (cv jf))
    let a5 := a4.set rpDiff (.inr (cu jf - cv jf))
    let a6 := a5.set rpDiff (.inr ((cu jf - cv jf) * (cu jf - cv jf)))
    let a7 := a6.set rpSqD (.inr ((∑ k ∈ Finset.range j, term k) +
      (cu jf - cv jf) * (cu jf - cv jf)))
    let a8 := a7.set rpTmp (.inl 1)
    let a9 := a8.set rpJ (.inl (j + 1))
    have ea1 := exec_rNatAdd (d := rpAddr) ((hFr rpRowU (by decide)).trans hRU) hJ
    have ea2 : RExecWithin rWSPD (rLoad rpVal1 rpAddr) a1 a2 1 := by
      have hm : a1.mem (rowU + j) = .inr (cu jf) := by rw [rdata_set_mem, hMem]; exact hCU jf
      simpa [a2, hm] using exec_rLoad (d := rpVal1) (a := rpAddr) (x := a1)
        (rdata_set_regs_self _ _ _)
    have ea3 : RExecWithin rWSPD (rNatAdd rpAddr rpRowV rpJ) a2 a3 1 :=
      exec_rNatAdd
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact (hFr rpRowV (by decide)).trans hRV)
        (by dsimp [a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hJ)
    have ea4 : RExecWithin rWSPD (rLoad rpVal2 rpAddr) a3 a4 1 := by
      have hm : a3.mem (rowV + j) = .inr (cv jf) := by
        dsimp [a3, a2, a1]; rw [hMem]; exact hCV jf
      simpa [a4, hm] using exec_rLoad (d := rpVal2) (a := rpAddr) (x := a3)
        (rdata_set_regs_self _ _ _)
    have ea5 : RExecWithin rWSPD (rRealSub rpDiff rpVal1 rpVal2) a4 a5 1 :=
      exec_rRealSub
        (by dsimp [a4, a3]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact rdata_set_regs_self _ _ _)
        (rdata_set_regs_self _ _ _)
    have ea6 : RExecWithin rWSPD (rRealMul rpDiff rpDiff rpDiff) a5 a6 1 :=
      exec_rRealMul (rdata_set_regs_self _ _ _) (rdata_set_regs_self _ _ _)
    have ea7 : RExecWithin rWSPD (rRealAdd rpSqD rpSqD rpDiff) a6 a7 1 :=
      exec_rRealAdd
        (by dsimp [a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hSq)
        (rdata_set_regs_self _ _ _)
    have ea8 := exec_rConstNat rpTmp 1 a7
    have ea9 : RExecWithin rWSPD (rNatAdd rpJ rpJ rpTmp) a8 a9 1 :=
      exec_rNatAdd
        (by dsimp [a8, a7, a6, a5, a4, a3, a2, a1]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
            exact hJ)
        (rdata_set_regs_self _ _ _)
    refine ⟨a9,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq (ea6.seq (ea7.seq (ea8.seq ea9)))))))).mono
        (by omega),
      ⟨fun reg hreg ↦ by
          dsimp [a9, a8, a7, a6, a5, a4, a3, a2, a1]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact hFr reg hreg,
        hMem, j + 1, hjLt, rdata_set_regs_self _ _ _,
        by dsimp [a9, a8]; repeat rw [rdata_set_regs_of_ne _ (by decide)]
           rw [rdata_set_regs_self, Finset.sum_range_succ]
           simp [term, hjLt, jf]⟩,
      by simp only [ν, hJ, a9, rdata_set_regs_self]; omega⟩
  obtain ⟨y, eLoop, ⟨hyFr, hyMem, jEnd, _, hyJ, hySq⟩, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) Q ν hBody hQx2
  have hjEq : jEnd = d := by
    have : ¬ jEnd < d := fun h ↦ hExit ((holds_tNatLt hyJ ((hyFr rwD (by decide)).trans hD)).mpr h)
    omega
  subst jEnd
  have hSumEq : ∑ k ∈ Finset.range d, term k = ∑ j : Fin d, (cu j - cv j) * (cu j - cv j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [term, j.isLt]
  exact ⟨y, (e1.seq (e2.seq eLoop)).mono (by rw [hνx2]; omega), hyFr, by rw [hySq, hSumEq], hyMem⟩


end Papers.arxiv_2502_17600
