module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16393.DynamicWitnessSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Dynamic Sumset Witness Operations (`arXiv:2504.16393`)

Constructs the concrete Real-RAM insertion (`naiveInsertProg`) and deletion (`naiveDeleteProg`)
programs for the unconditional non-vacuity witness of `DynamicSumsetDataStructure` in
`LowerBound.lean`, and proves their functional correctness specifications relative to `naiveValid`.
-/

public section

namespace Papers.arxiv_2504_16393

open PaperLib.Computability.RealRAM

/-! ### List Helpers for Sorted Insertion and Deletion -/

private lemma listInsertSorted_append_of_exists_le {α : Type*} [LinearOrder α] {a : α}
    (l₁ l₂ : List α) (h : ∃ y ∈ l₁, a ≤ y) :
    listInsertSorted a (l₁ ++ l₂) = listInsertSorted a l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.cons_append]
      by_cases hax : a ≤ x
      · rw [listInsertSorted_cons_of_le _ hax, listInsertSorted_cons_of_le _ hax,
          List.cons_append, List.cons_append]
      · rw [listInsertSorted_cons_of_gt _ hax, listInsertSorted_cons_of_gt _ hax,
          List.cons_append]
        rcases h with ⟨y, hy, hay⟩
        rcases List.mem_cons.mp hy with rfl | hyxs
        · exact absurd hay hax
        · rw [ih ⟨y, hyxs, hay⟩]

private lemma listDeleteOne_eq_self {α : Type*} [LinearOrder α] {a : α}
    (l : List α) (h : ∀ x ∈ l, a ≠ x) :
    listDeleteOne a l = l := by
  have h1 := listDeleteOne_append_of_ne l [] h
  rwa [List.append_nil, listDeleteOne_nil, List.append_nil] at h1

/-! ### Insertion and Deletion Programs (`naiveInsertProg`, `naiveDeleteProg`) -/

private def insertInit (k : ℕ) : List Instr :=
  [ .rMov 1 0,
    .iConst 10 30, .iAdd 10 10 0, .iLoad 17 10,
    .iConst 11 k, .iAdd 10 10 11, .iLoad 16 10,
    .iMov 15 22,
    .iConst 14 0, .iConst 13 0, .iConst 9 1, .iLt 12 14 16 ]

private def insertLoopBody : List Instr :=
  seq [.iAdd 10 17 14, .rLoad 2 10]
    (seq (ifZero 13
      (seq [.rLt 8 2 1]
        (ifZero 8
          [.rStore 22 1, .iAdd 22 22 9, .iConst 13 1]
          [.rStore 22 2, .iAdd 22 22 9, .iAdd 14 14 9]))
      [.rStore 22 2, .iAdd 22 22 9, .iAdd 14 14 9])
    [.iLt 12 14 16])

private def insertTail (k : ℕ) : List Instr :=
  seq (ifZero 13 [.rStore 22 1, .iAdd 22 22 9] [])
    [ .iConst 10 30, .iAdd 10 10 0, .iStore 10 15,
      .iConst 11 k, .iAdd 10 10 11, .iAdd 16 16 9, .iStore 10 16 ]

private def naiveInsertBody (k : ℕ) : List Instr :=
  seq (insertInit k) (seq (whileNZ 12 insertLoopBody) (seq (insertTail k) (recomputeAndSortBody k)))

/-- Insertion Real-RAM program for the naive dynamic sumset witness. -/
def naiveInsertProg (k : ℕ) : List Instr :=
  naiveInsertBody k ++ [.halt]

private def deleteLoopBody : List Instr :=
  seq [.iAdd 10 17 14, .rLoad 2 10]
    (seq (ifZero 13
      (seq [.rLt 7 1 2, .rLt 8 2 1, .iAdd 7 7 8]
        (ifZero 7 [.iConst 13 1] [.rStore 22 2, .iAdd 22 22 9]))
      [.rStore 22 2, .iAdd 22 22 9])
    [.iAdd 14 14 9, .iLt 12 14 16])

private def deleteTail (k : ℕ) : List Instr :=
  [ .iSub 16 22 15,
    .iConst 10 30, .iAdd 10 10 0, .iStore 10 15,
    .iConst 11 k, .iAdd 10 10 11, .iStore 10 16 ]

private def naiveDeleteBody (k : ℕ) : List Instr :=
  seq (insertInit k) (seq (whileNZ 12 deleteLoopBody) (seq (deleteTail k) (recomputeAndSortBody k)))

/-- Deletion Real-RAM program for the naive dynamic sumset witness. -/
def naiveDeleteProg (k : ℕ) : List Instr :=
  naiveDeleteBody k ++ [.halt]

private lemma insertLoopStep_exitsAt {oldBase newBase oldLen idx ins : ℕ} {x elem : ℝ}
    {st : State} (hst : st.pc = 0) (hsth : st.halted = false)
    (_hidx : idx < oldLen) (hins : ins ≤ 1)
    (h17 : st.imem 17 = oldBase) (h16 : st.imem 16 = oldLen)
    (h9 : st.imem 9 = 1) (h14 : st.imem 14 = idx)
    (h13 : st.imem 13 = ins) (h22 : st.imem 22 = newBase + idx + ins)
    (hr1 : st.rmem 1 = x) (helem : st.rmem (oldBase + idx) = elem) :
    let W_R : Finset ℕ := {2, newBase + idx + ins}
    let W_I : Finset ℕ := {8, 10, 12, 13, 14, 22}
    ∃ t s' idx' ins',
      ExitsAt insertLoopBody st t s' ∧
      t ≤ 20 ∧
      ((ins = 0 ∧ x ≤ elem ∧ idx' = idx ∧ ins' = 1 ∧
        s'.rmem = Function.update (Function.update st.rmem 2 elem) (newBase + idx) x) ∨
       ((ins = 1 ∨ elem < x) ∧ idx' = idx + 1 ∧ ins' = ins ∧
        s'.rmem = Function.update (Function.update st.rmem 2 elem) (newBase + idx + ins) elem)) ∧
      s'.imem 14 = idx' ∧ s'.imem 13 = ins' ∧
      s'.imem 22 = newBase + idx' + ins' ∧
      s'.imem 12 = (if idx' < oldLen then 1 else 0) ∧
      (∀ r ∉ W_I, s'.imem r = st.imem r) ∧
      s'.writtenR ⊆ st.writtenR ∪ W_R ∧
      s'.writtenI ⊆ st.writtenI ∪ W_I := by
  let W_R : Finset ℕ := {2, newBase + idx + ins}
  let W_I : Finset ℕ := {8, 10, 12, 13, 14, 22}
  let pRead : List Instr := [.iAdd 10 17 14, .rLoad 2 10]
  let pPutX : List Instr := [.rStore 22 1, .iAdd 22 22 9, .iConst 13 1]
  let pPutE : List Instr := [.rStore 22 2, .iAdd 22 22 9, .iAdd 14 14 9]
  let pCmp : List Instr := [.rLt 8 2 1]
  let pCond : List Instr := [.iLt 12 14 16]
  have hSL_read : IsStraightLine pRead := by simp [pRead, IsStraightLine]
  have hSL_putX : IsStraightLine pPutX := by simp [pPutX, IsStraightLine]
  have hSL_putE : IsStraightLine pPutE := by simp [pPutE, IsStraightLine]
  have hSL_cmp : IsStraightLine pCmp := by simp [pCmp, IsStraightLine]
  have hSL_cond : IsStraightLine pCond := by simp [pCond, IsStraightLine]
  have hExit_read := exitsAt_of_isStraightLine hSL_read hst hsth
  let stA := execList pRead st
  have hnat17 : (oldBase + (idx : ℤ)).natAbs = oldBase + idx := by omega
  have hstA_rm : stA.rmem = Function.update st.rmem 2 elem := by
    ext addr
    simp [stA, pRead, execList, execInstr, State.writeR, State.writeI, h17, h14, hnat17, helem]
  have hstA_im : ∀ r, stA.imem r = if r = 10 then (oldBase + idx : ℤ) else st.imem r := by
    intro r
    by_cases hr10 : r = 10 <;>
      simp [stA, pRead, execList, execInstr, State.writeR, State.writeI, h17, h14, hr10]
  have h13_A : stA.imem 13 = ins := by rw [hstA_im]; simp [h13]
  have h22_A : stA.imem 22 = newBase + idx + ins := by rw [hstA_im]; simp [h22]
  have h9_A : stA.imem 9 = 1 := by rw [hstA_im]; simp [h9]
  have h14_A : stA.imem 14 = idx := by rw [hstA_im]; simp [h14]
  have hr1_A : stA.rmem 1 = x := by rw [hstA_rm, Function.update_of_ne (by omega), hr1]
  have hr2_A : stA.rmem 2 = elem := by rw [hstA_rm, Function.update_self]
  have hnat22 : (newBase + (idx : ℤ) + (ins : ℤ)).natAbs = newBase + idx + ins := by omega
  have hExit_branch : ∃ tB stB idx' ins',
      ExitsAt (ifZero 13 (seq pCmp (ifZero 8 pPutX pPutE)) pPutE) { stA with pc := 0 } tB stB ∧
      tB ≤ 8 ∧
      ((ins = 0 ∧ x ≤ elem ∧ idx' = idx ∧ ins' = 1 ∧
        stB.rmem = Function.update (Function.update st.rmem 2 elem) (newBase + idx) x) ∨
       ((ins = 1 ∨ elem < x) ∧ idx' = idx + 1 ∧ ins' = ins ∧
        stB.rmem = Function.update (Function.update st.rmem 2 elem) (newBase + idx + ins) elem)) ∧
      stB.imem 14 = idx' ∧ stB.imem 13 = ins' ∧ stB.imem 22 = newBase + idx' + ins' ∧
      (∀ r ∉ ({8, 13, 14, 22} : Finset ℕ), stB.imem r = stA.imem r) ∧
      stB.writtenR ⊆ stA.writtenR ∪ {newBase + idx + ins} ∧
      stB.writtenI ⊆ stA.writtenI ∪ {8, 13, 14, 22} := by
    by_cases hins0 : ins = 0
    · subst hins0
      have h22_0 : stA.imem 22 = newBase + idx := by simpa using h22_A
      have hnat22_0 : ((newBase : ℤ) + idx).natAbs = newBase + idx := by omega
      let stA1 : State := { stA with pc := 0, steps := stA.steps + 1 }
      have hExit_cmp := exitsAt_of_isStraightLine hSL_cmp rfl hExit_read.2.2.2 (s := stA1)
      let stC := execList pCmp stA1
      have hstC_rm : stC.rmem = stA.rmem := by
        simp [stC, stA1, pCmp, execList, execInstr, State.writeI]
      have hstC_im : ∀ r, stC.imem r =
          if r = 8 then (if elem < x then 1 else 0) else stA.imem r := by
        intro r
        by_cases hr8 : r = 8 <;>
          simp [stC, stA1, pCmp, execList, execInstr, State.writeI, hr1_A, hr2_A, hr8]
      by_cases hlt : elem < x
      · have h8_ne : ({ stC with pc := 0 } : State).imem 8 ≠ 0 := by
          rw [show ({ stC with pc := 0 } : State).imem = stC.imem from rfl, hstC_im]
          simp [hlt]
        let stC1 : State := { stC with pc := 0, steps := stC.steps + 1 }
        have hExit_putE := exitsAt_of_isStraightLine hSL_putE rfl hExit_cmp.2.2.2 (s := stC1)
        have hExit_if8 := ifZero_exitsAt_else (pThen := pPutX) (s := { stC with pc := 0 })
          rfl hExit_cmp.2.2.2 h8_ne hExit_putE
        have hExit_seq := seq_exitsAt rfl hExit_cmp hExit_if8
        have hExit_outer := ifZero_exitsAt_then (pElse := pPutE) (s := { stA with pc := 0 })
          rfl hExit_read.2.2.2 (by simpa using h13_A) hExit_seq
        refine ⟨1 + (pCmp.length + (1 + pPutE.length + 1)), _, idx + 1, 0, hExit_outer,
          by simp [pCmp, pPutE], Or.inr ⟨Or.inr hlt, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stC1, pPutE, execList, execInstr, State.writeR, State.writeI, hstC_rm,
            hstC_im, h22_0, hnat22_0, hstA_rm, hr2_A]
        · simp [stC1, pPutE, execList, execInstr, State.writeR, State.writeI, hstC_im,
            h14_A, h9_A]
        · simp [stC1, pPutE, execList, execInstr, State.writeR, State.writeI, hstC_im, h13_A]
        · simp [stC1, pPutE, execList, execInstr, State.writeR, State.writeI, hstC_im,
            h22_0, h9_A]; omega
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [stC1, pPutE, execList, execInstr, State.writeR, State.writeI, hstC_im,
            hr.1, hr.2.2.1, hr.2.2.2]
        · intro a ha
          simp only [stC1, stC, stA1, pPutE, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · exact Finset.mem_union_right _ (by simp [h22_0, hnat22_0])
          · exact Finset.mem_union_left _ ha
        · intro a ha
          simp only [stC1, stC, stA1, pPutE, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | rfl | rfl | ha
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_left _ ha
      · have hxe : x ≤ elem := le_of_not_gt hlt
        have h8_eq : ({ stC with pc := 0 } : State).imem 8 = 0 := by
          rw [show ({ stC with pc := 0 } : State).imem = stC.imem from rfl, hstC_im]
          simp [hlt]
        let stC1 : State := { stC with pc := 0, steps := stC.steps + 1 }
        have hExit_putX := exitsAt_of_isStraightLine hSL_putX rfl hExit_cmp.2.2.2 (s := stC1)
        have hExit_if8 := ifZero_exitsAt_then (pElse := pPutE) (s := { stC with pc := 0 })
          rfl hExit_cmp.2.2.2 h8_eq hExit_putX
        have hExit_seq := seq_exitsAt rfl hExit_cmp hExit_if8
        have hExit_outer := ifZero_exitsAt_then (pElse := pPutE) (s := { stA with pc := 0 })
          rfl hExit_read.2.2.2 (by simpa using h13_A) hExit_seq
        refine ⟨1 + (pCmp.length + (1 + pPutX.length)), _, idx, 1, hExit_outer,
          by simp [pCmp, pPutX], Or.inl ⟨rfl, hxe, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stC1, pPutX, execList, execInstr, State.writeR, State.writeI, hstC_rm,
            hstC_im, h22_0, hnat22_0, hstA_rm, hr1_A]
        · simp [stC1, pPutX, execList, execInstr, State.writeR, State.writeI, hstC_im, h14_A]
        · simp [stC1, pPutX, execList, execInstr, State.writeR, State.writeI]
        · simp [stC1, pPutX, execList, execInstr, State.writeR, State.writeI, hstC_im,
            h22_0, h9_A]
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [stC1, pPutX, execList, execInstr, State.writeR, State.writeI, hstC_im,
            hr.1, hr.2.1, hr.2.2.2]
        · intro a ha
          simp only [stC1, stC, stA1, pPutX, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · exact Finset.mem_union_right _ (by simp [h22_0, hnat22_0])
          · exact Finset.mem_union_left _ ha
        · intro a ha
          simp only [stC1, stC, stA1, pPutX, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | rfl | rfl | ha
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_left _ ha
    · have hins1 : ins = 1 := by omega
      subst hins1
      have h13_ne : ({ stA with pc := 0 } : State).imem 13 ≠ 0 := by
        rw [show ({ stA with pc := 0 } : State).imem = stA.imem from rfl, h13_A]; omega
      let stA1 : State := { stA with pc := 0, steps := stA.steps + 1 }
      have hExit_putE := exitsAt_of_isStraightLine hSL_putE rfl hExit_read.2.2.2 (s := stA1)
      have hExit_outer := ifZero_exitsAt_else
        (pThen := seq pCmp (ifZero 8 pPutX pPutE)) (s := { stA with pc := 0 })
        rfl hExit_read.2.2.2 h13_ne hExit_putE
      have hnat22_1 : ((newBase : ℤ) + idx + 1).natAbs = newBase + idx + 1 := by omega
      refine ⟨1 + pPutE.length + 1, _, idx + 1, 1, hExit_outer,
        by simp [pPutE], Or.inr ⟨Or.inl rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, h22_A, hnat22_1,
          hstA_rm, hr2_A]
      · simp [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, h9_A, h14_A]
      · simp [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, h13_A]
      · simp only [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, h22_A, h9_A]
        simp; omega
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, hr.2.2.1, hr.2.2.2]
      · intro a ha
        simp only [stA1, pPutE, execList, execInstr, State.writeR, State.writeI, h22_A,
          Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact Finset.mem_union_right _ (by simp [hnat22_1])
        · exact Finset.mem_union_left _ ha
      · intro a ha
        simp only [stA1, pPutE, execList, execInstr, State.writeR, State.writeI,
          Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_left _ ha
  obtain ⟨tB, stB, idx', ins', hExit_B, htB, hB_cases, h14_B, h13_B, h22_B, him_B,
    hwR_B, hwI_B⟩ := hExit_branch
  have hExit_cond := exitsAt_of_isStraightLine hSL_cond rfl hExit_B.2.2.2
    (s := { stB with pc := 0 })
  let stC := execList pCond { stB with pc := 0 }
  have h16_B : stB.imem 16 = oldLen := by
    rw [him_B 16 (by decide), hstA_im]; simp [h16]
  have hExit_mid := seq_exitsAt rfl hExit_B hExit_cond
  have hExit_full := seq_exitsAt hst hExit_read hExit_mid
  refine ⟨pRead.length + (tB + pCond.length), _,
    idx', ins', hExit_full, by simp only [pRead, pCond, List.length_cons, List.length_nil]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stC, pCond, execList] using hB_cases
  · simp [pCond, execList, execInstr, State.writeI, h14_B]
  · simp [pCond, execList, execInstr, State.writeI, h13_B]
  · simp [pCond, execList, execInstr, State.writeI, h22_B]
  · simp [pCond, execList, execInstr, State.writeI, h14_B, h16_B]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [pCond, execList, execInstr, State.writeI, Function.update_of_ne hr.2.2.1]
    rw [him_B r (by simp [hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]), hstA_im r]
    simp [hr.2.1]
  · have hwRC : stC.writtenR = stB.writtenR := by simp [stC, pCond, execList]
    change stC.writtenR ⊆ st.writtenR ∪ W_R
    rw [hwRC]
    intro a ha
    rcases Finset.mem_union.mp (hwR_B ha) with haA | hnew
    · simp only [stA, pRead, execList, execInstr, State.writeR, State.writeI,
        Finset.mem_insert] at haA
      rcases haA with rfl | hst
      · exact Finset.mem_union_right _ (by simp [W_R])
      · exact Finset.mem_union_left _ hst
    · exact Finset.mem_union_right _ (by
        simp only [Finset.mem_singleton] at hnew; subst hnew; simp [W_R])
  · intro a ha
    simp only [pCond, execList, execInstr, State.writeI, Finset.mem_insert] at ha
    change a ∈ st.writtenI ∪ W_I
    rcases ha with rfl | haB
    · exact Finset.mem_union_right _ (by dsimp only [W_I]; decide)
    · rcases Finset.mem_union.mp (hwI_B haB) with haA | hsub
      · simp only [stA, pRead, execList, execInstr, State.writeR, State.writeI,
          Finset.mem_insert] at haA
        rcases haA with rfl | hst
        · exact Finset.mem_union_right _ (by dsimp only [W_I]; decide)
        · exact Finset.mem_union_left _ hst
      · exact Finset.mem_union_right _ (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl | rfl | rfl <;> (dsimp only [W_I]; decide))

private lemma insertInit_exitsAt {k : ℕ} (i : Fin k) (x : ℝ) (rmem : ℕ → ℝ) (imem : ℕ → ℤ) :
    let r0 := Function.update rmem 0 x
    let i0 := Function.update imem 0 (i.1 : ℤ)
    ∃ s1,
      ExitsAt (insertInit k) (State.init r0 i0) (insertInit k).length s1 ∧
      s1.rmem = Function.update r0 1 x ∧
      ∀ r, s1.imem r =
        if r = 12 then (if 0 < imem (30 + k + i.1) then 1 else 0)
        else if r = 9 then 1
        else if r = 13 then 0
        else if r = 14 then 0
        else if r = 15 then imem 22
        else if r = 16 then imem (30 + k + i.1)
        else if r = 17 then imem (30 + i.1)
        else if r = 11 then (k : ℤ)
        else if r = 10 then (30 + k + i.1 : ℤ)
        else i0 r := by
  intro r0 i0
  have hSL_init : IsStraightLine (insertInit k) := by simp [insertInit, IsStraightLine]
  have hExit_init := exitsAt_of_isStraightLine hSL_init rfl rfl (s := State.init r0 i0)
  let s1 := execList (insertInit k) (State.init r0 i0)
  let p1 : List Instr := [.rMov 1 0, .iConst 10 30, .iAdd 10 10 0]
  let p2 : List Instr := [.iLoad 17 10, .iConst 11 k, .iAdd 10 10 11]
  let p3 : List Instr :=
    [.iLoad 16 10, .iMov 15 22, .iConst 14 0, .iConst 13 0, .iConst 9 1, .iLt 12 14 16]
  have hsplit : insertInit k = p1 ++ p2 ++ p3 := rfl
  let sa := execList p1 (State.init r0 i0)
  let sb := execList p2 sa
  have hsa_rm : sa.rmem = Function.update r0 1 x := by
    ext addr
    simp [sa, p1, execList, execInstr, State.writeR, State.writeI, r0]
  have hsa_im : ∀ r, sa.imem r = if r = 10 then (30 + i.1 : ℤ) else i0 r := by
    intro r
    have hi00 : i0 0 = (i.1 : ℤ) := Function.update_self _ _ _
    simp [sa, p1, execList, execInstr, State.writeR, State.writeI, hi00]
    by_cases hr10 : r = 10
    · subst hr10; simp
    · simp [hr10]
  have hsb_rm : sb.rmem = sa.rmem := by simp [sb, p2, execList]
  have hsb_im : ∀ r, sb.imem r =
      if r = 10 then (30 + k + i.1 : ℤ)
      else if r = 11 then (k : ℤ)
      else if r = 17 then imem (30 + i.1)
      else i0 r := by
    intro r
    have hsa10 : sa.imem 10 = (30 + i.1 : ℤ) := by rw [hsa_im]; simp
    have hnat30 : (30 + (i.1 : ℤ)).natAbs = 30 + i.1 := by omega
    have hsa_30i : sa.imem (30 + i.1) = imem (30 + i.1) := by
      rw [hsa_im]; simp only [show 30 + i.1 ≠ 10 by omega, ↓reduceIte]
      exact Function.update_of_ne (by omega) _ _
    simp only [sb, p2, execList, execInstr, State.writeI, hsa10, hnat30, hsa_30i,
      Function.update_self, Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (10 : ℕ) ≠ 17)]
    by_cases hr10 : r = 10
    · subst hr10; simp; ring
    · rw [Function.update_of_ne hr10]
      by_cases hr11 : r = 11
      · subst hr11; simp
      · rw [Function.update_of_ne hr11]
        by_cases hr17 : r = 17
        · subst hr17; simp
        · rw [Function.update_of_ne hr17, hsa_im r]
          simp [hr10, hr11, hr17]
  have hs1_eq : s1 = execList p3 sb := by
    simp only [s1, hsplit, execList_append]; rfl
  refine ⟨s1, hExit_init, ?_, ?_⟩
  · rw [hs1_eq]; simp [p3, execList, hsb_rm, hsa_rm]
  · intro r
    have hsb10 : sb.imem 10 = (30 + k + i.1 : ℤ) := by rw [hsb_im]; simp
    have hnat30k : (30 + (k : ℤ) + (i.1 : ℤ)).natAbs = 30 + k + i.1 := by omega
    have hsb_30ki : sb.imem (30 + k + i.1) = imem (30 + k + i.1) := by
      rw [hsb_im]
      simp only [show 30 + k + i.1 ≠ 10 by omega, show 30 + k + i.1 ≠ 11 by omega,
        show 30 + k + i.1 ≠ 17 by omega, ↓reduceIte]
      exact Function.update_of_ne (by omega) _ _
    have hsb22 : sb.imem 22 = imem 22 := by
      rw [hsb_im]
      simp only [show (22 : ℕ) ≠ 10 by decide, show (22 : ℕ) ≠ 11 by decide,
        show (22 : ℕ) ≠ 17 by decide, ↓reduceIte]
      exact Function.update_of_ne (by decide) _ _
    rw [hs1_eq]
    simp only [p3, execList, execInstr, State.writeI, hsb10, hnat30k, hsb_30ki,
      Function.update_of_ne (by decide : (22 : ℕ) ≠ 16), hsb22,
      Function.update_of_ne (by decide : (14 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (14 : ℕ) ≠ 13),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 9),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 13),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 14),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 15),
      Function.update_self]
    by_cases hr12 : r = 12
    · subst hr12; simp
    · rw [Function.update_of_ne hr12]
      by_cases hr9 : r = 9
      · subst hr9; simp
      · rw [Function.update_of_ne hr9]
        by_cases hr13 : r = 13
        · subst hr13; simp
        · rw [Function.update_of_ne hr13]
          by_cases hr14 : r = 14
          · subst hr14; simp
          · rw [Function.update_of_ne hr14]
            by_cases hr15 : r = 15
            · subst hr15; simp
            · rw [Function.update_of_ne hr15]
              by_cases hr16 : r = 16
              · subst hr16; simp
              · rw [Function.update_of_ne hr16, hsb_im r]
                by_cases hr10 : r = 10 <;> by_cases hr11 : r = 11 <;>
                  by_cases hr17 : r = 17 <;>
                  simp [hr12, hr9, hr13, hr14, hr15, hr16, hr10, hr11, hr17]

private lemma pStoreMeta_exitsAt {k : ℕ} {i : Fin k} {newBase oldLen : ℕ} {s : State}
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = i.1) (h15 : s.imem 15 = newBase) (h16 : s.imem 16 = oldLen)
    (h9 : s.imem 9 = 1) :
    let prog : List Instr :=
      [ .iConst 10 30, .iAdd 10 10 0, .iStore 10 15,
        .iConst 11 k, .iAdd 10 10 11, .iAdd 16 16 9, .iStore 10 16 ]
    ∃ s',
      ExitsAt prog s prog.length s' ∧
      s'.rmem = s.rmem ∧
      s'.imem (30 + i.1) = newBase ∧
      s'.imem (30 + k + i.1) = oldLen + 1 ∧
      (∀ r ∉ ({10, 11, 16, 30 + i.1, 30 + k + i.1} : Finset ℕ), s'.imem r = s.imem r) := by
  have hi : i.1 < k := i.isLt
  let pm1 : List Instr := [.iConst 10 30, .iAdd 10 10 0, .iStore 10 15]
  let pm2 : List Instr := [.iConst 11 k, .iAdd 10 10 11, .iAdd 16 16 9, .iStore 10 16]
  let prog := pm1 ++ pm2
  have hSL : IsStraightLine prog := by simp [prog, pm1, pm2, IsStraightLine]
  have hExit := exitsAt_of_isStraightLine hSL hpc hh
  let s' := execList prog s
  have hrm : s'.rmem = s.rmem := by simp [s', prog, pm1, pm2, execList]
  have hnat30_i : (30 + (i.1 : ℤ)).natAbs = 30 + i.1 := by omega
  have hnat30k_i : (30 + (i.1 : ℤ) + (k : ℤ)).natAbs = 30 + k + i.1 := by omega
  let sa := execList pm1 s
  have hsa_im : ∀ r, sa.imem r =
      if r = 30 + i.1 then (newBase : ℤ)
      else if r = 10 then (30 + i.1 : ℤ)
      else s.imem r := by
    intro r
    simp only [sa, pm1, execList, execInstr, State.writeI,
      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 10), h0, h15, hnat30_i, Function.update_apply]
    by_cases h1 : r = 30 + i.1
    · subst h1; simp
    · by_cases h2 : r = 10 <;> simp [h1, h2]
  have ha10 : sa.imem 10 = (30 + i.1 : ℤ) := by
    rw [hsa_im]; simp [show (10 : ℕ) ≠ 30 + i.1 by omega]
  have ha16 : sa.imem 16 = (oldLen : ℤ) := by
    rw [hsa_im]; simp [show (16 : ℕ) ≠ 30 + i.1 by omega, h16]
  have ha9 : sa.imem 9 = 1 := by
    rw [hsa_im]; simp [show (9 : ℕ) ≠ 30 + i.1 by omega, h9]
  have hs'_eq : s' = execList pm2 sa := by simp [s', prog, execList_append, sa]
  have hs'_im : ∀ r, s'.imem r =
      if r = 30 + k + i.1 then (oldLen + 1 : ℤ)
      else if r = 16 then (oldLen + 1 : ℤ)
      else if r = 10 then (30 + k + i.1 : ℤ)
      else if r = 11 then (k : ℤ)
      else if r = 30 + i.1 then (newBase : ℤ)
      else s.imem r := by
    intro r
    rw [hs'_eq]
    simp only [pm2, execList, execInstr, State.writeI, ha10, ha16, ha9,
      Function.update_self, Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (10 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 11),
      hnat30k_i, Function.update_apply]
    by_cases h1 : r = 30 + k + i.1
    · subst h1; simp only [↓reduceIte]
    · by_cases h2 : r = 16
      · subst h2; simp only [h1, ↓reduceIte]
      · by_cases h3 : r = 10
        · subst h3; simp only [h1, h2, ↓reduceIte]; ring
        · by_cases h4 : r = 11
          · subst h4; simp only [h1, h2, h3, ↓reduceIte]
          · simp only [h1, h2, h3, h4, hsa_im r, ↓reduceIte]
  refine ⟨s', hExit, hrm, ?_, ?_, ?_⟩
  · rw [hs'_im]
    simp only [show 30 + i.1 ≠ 30 + k + i.1 by omega, show 30 + i.1 ≠ 16 by omega,
      show 30 + i.1 ≠ 10 by omega, show 30 + i.1 ≠ 11 by omega, ↓reduceIte]
  · rw [hs'_im]; simp only [↓reduceIte]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hs'_im]
    simp only [hr.2.2.2.2, hr.2.2.1, hr.1, hr.2.1, hr.2.2.2.1, ↓reduceIte]

private lemma deleteTail_exitsAt {k : ℕ} {i : Fin k} {newBase oldLen del : ℕ} {s : State}
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.imem 0 = i.1) (h15 : s.imem 15 = newBase)
    (h22 : s.imem 22 = newBase + (oldLen - del : ℕ)) (_hdel : del ≤ oldLen) :
    ∃ s',
      ExitsAt (deleteTail k) s (deleteTail k).length s' ∧
      s'.rmem = s.rmem ∧
      s'.imem (30 + i.1) = newBase ∧
      s'.imem (30 + k + i.1) = (oldLen - del : ℕ) ∧
      (∀ r ∉ ({10, 11, 16, 30 + i.1, 30 + k + i.1} : Finset ℕ), s'.imem r = s.imem r) := by
  have hi : i.1 < k := i.isLt
  let pd1 : List Instr := [.iSub 16 22 15, .iConst 10 30, .iAdd 10 10 0, .iStore 10 15]
  let pd2 : List Instr := [.iConst 11 k, .iAdd 10 10 11, .iStore 10 16]
  have hSL : IsStraightLine (deleteTail k) := by simp [deleteTail, IsStraightLine]
  have hExit := exitsAt_of_isStraightLine hSL hpc hh
  let s' := execList (deleteTail k) s
  have hrm : s'.rmem = s.rmem := by simp [s', deleteTail, execList]
  have hnat30_i : (30 + (i.1 : ℤ)).natAbs = 30 + i.1 := by omega
  have hnat30k_i : (30 + (i.1 : ℤ) + (k : ℤ)).natAbs = 30 + k + i.1 := by omega
  let sa := execList pd1 s
  have hsa_im : ∀ r, sa.imem r =
      if r = 30 + i.1 then (newBase : ℤ)
      else if r = 10 then (30 + i.1 : ℤ)
      else if r = 16 then ((oldLen - del : ℕ) : ℤ)
      else s.imem r := by
    intro r
    simp only [sa, pd1, execList, execInstr, State.writeI,
      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 16),
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (15 : ℕ) ≠ 16),
      h22, h15, h0, hnat30_i, Function.update_apply]
    by_cases h1 : r = 30 + i.1
    · subst h1; simp
    · by_cases h2 : r = 10
      · subst h2; simp [h1]
      · by_cases h3 : r = 16
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  have ha10 : sa.imem 10 = (30 + i.1 : ℤ) := by
    rw [hsa_im]; simp [show (10 : ℕ) ≠ 30 + i.1 by omega]
  have ha16 : sa.imem 16 = ((oldLen - del : ℕ) : ℤ) := by
    rw [hsa_im]; simp [show (16 : ℕ) ≠ 30 + i.1 by omega]
  have hs'_eq : s' = execList pd2 sa := by
    simp [s', show deleteTail k = pd1 ++ pd2 from rfl, execList_append, sa]
  have hs'_im : ∀ r, s'.imem r =
      if r = 30 + k + i.1 then ((oldLen - del : ℕ) : ℤ)
      else if r = 10 then (30 + k + i.1 : ℤ)
      else if r = 11 then (k : ℤ)
      else if r = 30 + i.1 then (newBase : ℤ)
      else if r = 16 then ((oldLen - del : ℕ) : ℤ)
      else s.imem r := by
    intro r
    rw [hs'_eq]
    simp only [pd2, execList, execInstr, State.writeI, ha10, ha16,
      Function.update_self, Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (16 : ℕ) ≠ 11),
      hnat30k_i, Function.update_apply]
    by_cases h1 : r = 30 + k + i.1
    · subst h1; simp only [↓reduceIte]
    · by_cases h2 : r = 10
      · subst h2; simp only [h1, ↓reduceIte]; ring
      · by_cases h3 : r = 11
        · subst h3; simp only [h1, h2, ↓reduceIte]
        · simp only [h1, h2, h3, hsa_im r, ↓reduceIte]
  refine ⟨s', hExit, hrm, ?_, ?_, ?_⟩
  · rw [hs'_im]
    simp only [show 30 + i.1 ≠ 30 + k + i.1 by omega, show 30 + i.1 ≠ 10 by omega,
      show 30 + i.1 ≠ 11 by omega, ↓reduceIte]
  · rw [hs'_im]; simp only [↓reduceIte]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [hs'_im]
    simp only [hr.2.2.2.2, hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.1, ↓reduceIte]

theorem naiveInsertProg_spec {k : ℕ} {ls : Fin k → List ℝ} {rmem : ℕ → ℝ} {imem : ℕ → ℤ}
    (i : Fin k) (x : ℝ) (h : naiveValid k ls rmem imem) :
    ∃ t,
      let st := run (naiveInsertProg k) t
        (State.init (Function.update rmem 0 x) (Function.update imem 0 (i.1 : ℤ)))
      st.halted = true ∧
      naiveValid k (Function.update ls i (listInsertSorted x (ls i))) st.rmem st.imem := by
  obtain ⟨hls_sort, hfree, _, _, _, _, _, _, hls⟩ := h
  let r0 := Function.update rmem 0 x
  let i0 := Function.update imem 0 (i.1 : ℤ)
  let oldBase := (imem (30 + i.1)).natAbs
  let newBase := (imem 22).natAbs
  let oldLen := (ls i).length
  have hi_spec := hls i
  have h30_newBase : 30 ≤ newBase := by omega
  have h22_val : imem 22 = (newBase : ℤ) := by omega
  obtain ⟨s1, hExit_init, hs1_rm, hs1_im_raw⟩ := insertInit_exitsAt i x rmem imem
  have hs1_im : ∀ r, s1.imem r =
      if r = 12 then (if 0 < oldLen then 1 else 0)
      else if r = 9 then 1
      else if r = 13 then 0
      else if r = 14 then 0
      else if r = 15 then (newBase : ℤ)
      else if r = 16 then (oldLen : ℤ)
      else if r = 17 then (oldBase : ℤ)
      else if r = 11 then (k : ℤ)
      else if r = 10 then (30 + k + i.1 : ℤ)
      else i0 r := by
    intro r
    rw [hs1_im_raw r]
    have h30i_val : imem (30 + i.1) = (oldBase : ℤ) := by omega
    have h30ki_val : imem (30 + k + i.1) = (oldLen : ℤ) := hi_spec.2.1
    rw [h22_val, h30i_val, h30ki_val]
    by_cases hr12 : r = 12
    · subst hr12
      by_cases hlt : 0 < oldLen <;> simp [hlt]
    · simp [hr12, i0]
  let W_R : Finset ℕ := {2} ∪ Finset.Ico newBase (newBase + oldLen + 1)
  let W_I : Finset ℕ := {8, 10, 12, 13, 14, 22}
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    ∃ idx ins : ℕ, idx ≤ oldLen ∧ ins ≤ 1 ∧
      im 0 = i.1 ∧ im 17 = oldBase ∧ im 16 = oldLen ∧ im 15 = newBase ∧ im 9 = 1 ∧
      im 14 = idx ∧ im 13 = ins ∧ im 22 = newBase + idx + ins ∧
      im 12 = (if idx < oldLen then 1 else 0) ∧
      rm 1 = x ∧
      (∀ addr, 30 ≤ addr → addr < newBase → rm addr = rmem addr) ∧
      (∀ r ∉ W_I, im r = s1.imem r) ∧
      (ins = 0 →
        arrSlice rm newBase 0 idx = (ls i).take idx ∧
        ∀ p ∈ (ls i).take idx, p < x) ∧
      (ins = 1 →
        arrSlice rm newBase 0 (idx + 1) = listInsertSorted x ((ls i).take idx) ∧
        ((∃ y ∈ (ls i).take idx, x ≤ y) ∨ (∃ h : idx < oldLen, x ≤ (ls i)[idx]'h)))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ :=
    fun _ im ↦ 2 * (oldLen - (im 14).natAbs) + (1 - (im 13).natAbs)
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, fun _ _ ↦ rfl, ?_, fun h ↦ by omega⟩
    · rw [hs1_im]; simp [i0]
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp [i0]; omega
    · rw [hs1_im]; simp
    · rw [hs1_rm]; simp
    · intro addr h30 hlt
      rw [hs1_rm, Function.update_of_ne (by omega)]
      exact Function.update_of_ne (by omega) _ _
    · intro _; simp
  have hStep : ∀ st : State, st.pc = 0 → st.halted = false → Inv st.rmem st.imem →
      st.imem 12 ≠ 0 →
      ∃ tBody s',
        ExitsAt insertLoopBody { st with pc := 0, steps := st.steps + 1 } tBody s' ∧
        tBody ≤ 20 ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant st.rmem st.imem ∧
        s'.writtenR ⊆ st.writtenR ∪ W_R ∧
        s'.writtenI ⊆ st.writtenI ∪ W_I := by
    intro st _ hsth hInv hne
    obtain ⟨idx, ins, hidx_le, hins_le, h0s, h17s, h16s, h15s, h9s, h14s, h13s, h22s, h12s,
      hr1s, hrm_low, him_fr, hins0, hins1⟩ := hInv
    have hidx_lt : idx < oldLen := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h12s
      exact hne h12s
    let elem : ℝ := (ls i)[idx]'hidx_lt
    have helem_eq : st.rmem (oldBase + idx) = elem := by
      have hslice_eq : arrSlice rmem oldBase 0 oldLen = ls i := hi_spec.2.2.2
      have hget := arrSlice_getElem (rm := rmem) (base := oldBase) (n := oldLen) hidx_lt
      simp only [hslice_eq] at hget
      rw [hrm_low _ (by omega) (by omega), ← hget]
    let st0 : State := { st with pc := 0, steps := st.steps + 1 }
    obtain ⟨tB, st', idx', ins', hExit, htB, hB_cases, h14', h13', h22', h12', him_fr',
      hwR', hwI'⟩ :=
      insertLoopStep_exitsAt rfl hsth hidx_lt hins_le h17s h16s h9s h14s h13s h22s hr1s helem_eq
        (st := st0)
    have him_pres : ∀ r ∉ W_I, st'.imem r = st.imem r := fun r hr ↦ him_fr' r hr
    refine ⟨tB, st', hExit, htB, ⟨idx', ins', ?_, ?_, ?_, ?_, ?_, ?_, ?_, h14', h13', h22',
      h12', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rcases hB_cases with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
    · rcases hB_cases with ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
    · rw [him_pres 0 (by decide), h0s]
    · rw [him_pres 17 (by decide), h17s]
    · rw [him_pres 16 (by decide), h16s]
    · rw [him_pres 15 (by decide), h15s]
    · rw [him_pres 9 (by decide), h9s]
    · rcases hB_cases with ⟨_, _, _, _, hrm⟩ | ⟨_, _, _, hrm⟩ <;>
        · rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hr1s]
    · intro addr h30 hlt
      rcases hB_cases with ⟨_, _, _, _, hrm⟩ | ⟨_, _, _, hrm⟩ <;>
        · rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hrm_low addr h30 hlt
    · intro r hr
      rw [him_pres r hr]
      exact him_fr r hr
    · intro hins'0
      rcases hB_cases with ⟨_, _, _, rfl, _⟩ | ⟨hcond, rfl, hins_eq, hrm⟩
      · omega
      · have hins_eq0 : ins = 0 := hins_eq.symm.trans hins'0
        subst hins_eq0
        have hlt_x : elem < x := hcond.resolve_left (by omega)
        obtain ⟨hslice, hlt_take⟩ := hins0 rfl
        refine ⟨?_, ?_⟩
        · rw [List.take_succ_eq_append_getElem hidx_lt,
            arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ idx), ← hslice]
          have hfirst : arrSlice st'.rmem newBase 0 idx = arrSlice st.rmem newBase 0 idx := by
            apply arrSlice_eq_of_eq
            intro p hp1 hp2
            rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hsecond : arrSlice st'.rmem newBase idx (idx + 1) = [elem] := by
            apply List.ext_getElem
            · simp [arrSlice]
            · intro j hj1 hj2
              simp only [List.length_singleton] at hj2
              have hj0 : j = 0 := by omega
              subst hj0
              simp only [arrSlice, List.getElem_singleton, List.getElem_map, List.getElem_range]
              simp [hrm]
          rw [hfirst, hsecond]
        · intro p hp
          rw [List.take_succ_eq_append_getElem hidx_lt, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hlt_take p hp
          · exact hlt_x
    · intro hins'1
      rcases hB_cases with ⟨hins0_b, hxe, hidx_eq, _, hrm⟩ | ⟨_, rfl, hins_eq, hrm⟩
      · have hins0' : ins = 0 := hins0_b
        subst hins0'
        rw [hidx_eq]
        obtain ⟨hslice, hlt_take⟩ := hins0 rfl
        refine ⟨?_, Or.inr ⟨hidx_lt, hxe⟩⟩
        rw [arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ idx)]
        have hfirst : arrSlice st'.rmem newBase 0 idx = (ls i).take idx := by
          rw [← hslice]
          apply arrSlice_eq_of_eq
          intro p hp1 hp2
          rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hsecond : arrSlice st'.rmem newBase idx (idx + 1) = [x] := by
          apply List.ext_getElem
          · simp [arrSlice]
          · intro j hj1 hj2
            simp only [List.length_singleton] at hj2
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [arrSlice, List.getElem_singleton, List.getElem_map, List.getElem_range]
            simp [hrm]
        rw [hfirst, hsecond, ← listInsertSorted_nil x,
          ← listInsertSorted_append_of_lt ((ls i).take idx) [] hlt_take, List.append_nil]
      · have hins_eq1 : ins = 1 := hins_eq.symm.trans hins'1
        subst hins_eq1
        obtain ⟨hslice, hex⟩ := hins1 rfl
        refine ⟨?_, ?_⟩
        · have hslice' : arrSlice st'.rmem newBase 0 (idx + 1 + 1) =
              listInsertSorted x ((ls i).take idx) ++ [elem] := by
            rw [arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ (idx + 1))]
            have hfirst : arrSlice st'.rmem newBase 0 (idx + 1) =
                listInsertSorted x ((ls i).take idx) := by
              rw [← hslice]
              apply arrSlice_eq_of_eq
              intro p hp1 hp2
              rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have hsecond : arrSlice st'.rmem newBase (idx + 1) (idx + 1 + 1) = [elem] := by
              apply List.ext_getElem
              · simp [arrSlice]
              · intro j hj1 hj2
                simp only [List.length_singleton] at hj2
                have hj0 : j = 0 := by omega
                subst hj0
                simp only [arrSlice, List.getElem_singleton, List.getElem_map, List.getElem_range]
                simp [hrm, add_assoc]
            rw [hfirst, hsecond]
          rw [hslice', List.take_succ_eq_append_getElem hidx_lt]
          rcases hex with hex_take | ⟨_, hxe⟩
          · exact (listInsertSorted_append_of_exists_le _ [elem] hex_take).symm
          · by_cases hsome : ∃ y ∈ (ls i).take idx, x ≤ y
            · exact (listInsertSorted_append_of_exists_le _ [elem] hsome).symm
            · push Not at hsome
              have hLHS : listInsertSorted x ((ls i).take idx) = (ls i).take idx ++ [x] := by
                conv_lhs => rw [← List.append_nil ((ls i).take idx)]
                rw [listInsertSorted_append_of_lt _ [] hsome, listInsertSorted_nil]
              rw [hLHS, List.append_assoc, List.singleton_append,
                listInsertSorted_append_of_lt _ [elem] hsome,
                listInsertSorted_cons_of_le [] hxe]
        · rcases hex with ⟨y, hy, hyx⟩ | ⟨_, hxe⟩
          · exact Or.inl ⟨y, by
              rw [List.take_succ_eq_append_getElem hidx_lt]
              exact List.mem_append_left _ hy, hyx⟩
          · exact Or.inl ⟨elem, by
              rw [List.take_succ_eq_append_getElem hidx_lt]
              exact List.mem_append_right _ (List.mem_singleton_self _), hxe⟩
    · simp only [variant, h14', h13', h14s, h13s]
      rcases hB_cases with ⟨rfl, _, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> omega
    · exact hwR'.trans (Finset.union_subset Finset.subset_union_left (fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        refine Finset.mem_union_right _ ?_
        simp only [W_R, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, by omega⟩))
    · exact hwI'
  obtain ⟨tL, s2, hExit_loop, _, hInv2, hcond2, _, _⟩ :=
    whileNZ_exitsAt_of_variant 12 insertLoopBody Inv variant 20 W_R W_I hStep
      (s := { s1 with pc := 0 }) rfl hExit_init.2.2.2 hInv1
  obtain ⟨idx, ins, hidx_le, hins_le, h0_2, _, h16_2, h15_2, h9_2, _, h13_2, h22_2, h12_2,
    hr1_2, hrm_low2, him_fr2, hins0_2, hins1_2⟩ := hInv2
  have hidx_eq : idx = oldLen := by
    by_contra hne
    have hlt : idx < oldLen := lt_of_le_of_ne hidx_le hne
    simp only [hlt, ↓reduceIte] at h12_2
    rw [h12_2] at hcond2
    omega
  subst hidx_eq
  let pPush : List Instr := [.rStore 22 1, .iAdd 22 22 9]
  let pStoreMeta : List Instr :=
    [ .iConst 10 30, .iAdd 10 10 0, .iStore 10 15,
      .iConst 11 k, .iAdd 10 10 11, .iAdd 16 16 9, .iStore 10 16 ]
  have hSL_push : IsStraightLine pPush := by simp [pPush, IsStraightLine]
  have hSL_nil : IsStraightLine ([] : List Instr) := by simp [IsStraightLine]
  have hExit_if : ∃ tF s3,
      ExitsAt (ifZero 13 pPush []) { s2 with pc := 0 } tF s3 ∧
      s3.imem 0 = i.1 ∧ s3.imem 15 = newBase ∧ s3.imem 16 = oldLen ∧ s3.imem 9 = 1 ∧
      s3.imem 22 = newBase + oldLen + 1 ∧
      (∀ r ∉ ({13, 22} : Finset ℕ), s3.imem r = s2.imem r) ∧
      (∀ addr, 30 ≤ addr → addr < newBase → s3.rmem addr = rmem addr) ∧
      arrSlice s3.rmem newBase 0 (oldLen + 1) = listInsertSorted x (ls i) := by
    by_cases hins0 : ins = 0
    · subst hins0
      have h13_eq : ({ s2 with pc := 0 } : State).imem 13 = 0 := h13_2
      let s20 : State := { s2 with pc := 0, steps := s2.steps + 1 }
      have hExit_p := exitsAt_of_isStraightLine hSL_push rfl hExit_loop.2.2.2 (s := s20)
      let s3 := execList pPush s20
      have hExit := ifZero_exitsAt_then (pElse := []) (s := { s2 with pc := 0 })
        rfl hExit_loop.2.2.2 h13_eq hExit_p
      have hnat22 : (newBase + (oldLen : ℤ) + (0 : ℕ)).natAbs = newBase + oldLen := by omega
      obtain ⟨hslice, hlt_all⟩ := hins0_2 rfl
      refine ⟨1 + pPush.length, { s3 with pc := (ifZero 13 pPush []).length }, hExit, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, h0_2]
      · simp [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, h15_2]
      · simp [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, h16_2]
      · simp [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, h9_2]
      · simp only [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, h22_2, h9_2]
        simp
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI, hr.2]
      · intro addr h30 hlt
        simp only [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI,
          h22_2, hnat22]
        rw [Function.update_of_ne (by omega)]
        exact hrm_low2 addr h30 hlt
      · rw [arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ oldLen)]
        have hfirst : arrSlice s3.rmem newBase 0 oldLen = ls i := by
          have htake : (ls i).take oldLen = ls i := List.take_of_length_le le_rfl
          rw [← htake, ← hslice]
          apply arrSlice_eq_of_eq
          intro p hp1 hp2
          simp only [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI,
            h22_2, hnat22]
          exact Function.update_of_ne (by omega) _ _
        have hsecond : arrSlice s3.rmem newBase oldLen (oldLen + 1) = [x] := by
          apply List.ext_getElem
          · simp [arrSlice]
          · intro j hj1 hj2
            simp only [List.length_singleton] at hj2
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [s3, s20, pPush, execList, execInstr, State.writeR, State.writeI,
              h22_2, hnat22, arrSlice, List.getElem_singleton, List.getElem_map,
              List.getElem_range, hr1_2]
            simp
        have htake : (ls i).take oldLen = ls i := List.take_of_length_le le_rfl
        rw [htake] at hlt_all
        rw [hfirst, hsecond, ← listInsertSorted_nil x,
          ← listInsertSorted_append_of_lt (ls i) [] hlt_all, List.append_nil]
    · have hins1 : ins = 1 := by omega
      subst hins1
      have h13_ne : ({ s2 with pc := 0 } : State).imem 13 ≠ 0 := by
        rw [show ({ s2 with pc := 0 } : State).imem = s2.imem from rfl, h13_2]; omega
      have hExit_nil := exitsAt_of_isStraightLine hSL_nil rfl hExit_loop.2.2.2
        (s := { s2 with pc := 0, steps := s2.steps + 1 })
      have hExit := ifZero_exitsAt_else (pThen := pPush) (pElse := [])
        (s := { s2 with pc := 0 }) rfl hExit_loop.2.2.2 h13_ne hExit_nil
      obtain ⟨hslice, _⟩ := hins1_2 rfl
      have htake : (ls i).take oldLen = ls i := List.take_of_length_le le_rfl
      rw [htake] at hslice
      refine ⟨1 + ([] : List Instr).length + 1, _, hExit, h0_2, h15_2, h16_2, h9_2, h22_2,
        fun _ _ ↦ rfl, hrm_low2, hslice⟩
  obtain ⟨tF, s3, hExit_if, h0_3, h15_3, h16_3, h9_3, h22_3, him_3, hrm_low3, hslice3⟩ := hExit_if
  obtain ⟨s4, hExit_meta, hs4_rm, hs4_30i, hs4_30ki, hs4_im_other⟩ :=
    pStoreMeta_exitsAt rfl hExit_if.2.2.2 h0_3 h15_3 h16_3 h9_3 (s := { s3 with pc := 0 })
  have hExit_tail := seq_exitsAt rfl hExit_if hExit_meta
  have hs4_22 : s4.imem 22 = newBase + oldLen + 1 := by
    rw [hs4_im_other 22 (by simp; omega), h22_3]
  let ls' := Function.update ls i (listInsertSorted x (ls i))
  have hlen_ins : (listInsertSorted x (ls i)).length = oldLen + 1 := by
    have := congrArg List.length hslice3
    simpa [arrSlice] using this.symm
  have hls'_sort : ∀ m : Fin k, (ls' m).Pairwise (· ≤ ·) := by
    intro m
    by_cases hm : m = i
    · subst hm; simpa [ls'] using listInsertSorted_pairwise (hls_sort m)
    · simpa [ls', hm] using hls_sort m
  have hs4_ls : ∀ m : Fin k,
      30 ≤ s4.imem (30 + m.1) ∧
      s4.imem (30 + k + m.1) = ((ls' m).length : ℤ) ∧
      s4.imem (30 + m.1) + s4.imem (30 + k + m.1) ≤ s4.imem 22 ∧
      arrSlice s4.rmem (s4.imem (30 + m.1)).natAbs 0 (ls' m).length = ls' m := by
    intro m
    by_cases hm : m = i
    · subst hm
      refine ⟨by rw [hs4_30i]; exact_mod_cast h30_newBase, ?_, ?_, ?_⟩
      · rw [hs4_30ki]; simp [ls', hlen_ins]
      · rw [hs4_30i, hs4_30ki, hs4_22, add_assoc]
      · rw [hs4_30i, hs4_rm]
        simpa [ls', hlen_ins] using hslice3
    · have hm_orig := hls m
      have hm_eq : ∀ a, 30 ≤ a → a ≠ 30 + i.1 → a ≠ 30 + k + i.1 → s4.imem a = imem a := by
        intro a ha30 ha1 ha2
        rw [hs4_im_other a (by simp; omega), him_3 a (by simp; omega),
          him_fr2 a (by simp [W_I]; omega), hs1_im]
        simp only [show a ≠ 12 by omega, show a ≠ 9 by omega, show a ≠ 13 by omega,
          show a ≠ 14 by omega, show a ≠ 15 by omega, show a ≠ 16 by omega,
          show a ≠ 17 by omega, show a ≠ 11 by omega, show a ≠ 10 by omega, ↓reduceIte]
        exact Function.update_of_ne (by omega) _ _
      have hm1_eq := hm_eq (30 + m.1) (by omega) (by omega) (by omega)
      have hm2_eq := hm_eq (30 + k + m.1) (by omega) (by omega) (by omega)
      refine ⟨by rw [hm1_eq]; exact hm_orig.1,
        by rw [hm2_eq]; simpa [ls', hm] using hm_orig.2.1,
        by rw [hm1_eq, hm2_eq, hs4_22]
           linarith [hm_orig.2.2.1, h22_val, Int.natCast_nonneg (oldLen + 1)], ?_⟩
      rw [hm1_eq, hs4_rm]
      have hslice_m : arrSlice s3.rmem (imem (30 + m.1)).natAbs 0 (ls m).length = ls m := by
        conv_rhs => rw [← hm_orig.2.2.2]
        apply arrSlice_eq_of_eq
        intro p hp1 hp2
        exact hrm_low3 _ (by omega) (by omega)
      simpa [ls', hm] using hslice_m
  obtain ⟨tRec, s5, hExit_rec, hvalid5⟩ :=
    recomputeAndSortBody_exitsAt ls' (s := { s4 with pc := 0 }) rfl hExit_tail.2.2.2
      (by rw [hs4_22]; linarith [Int.natCast_nonneg (oldLen + 1), Int.ofNat_le.mpr h30_newBase])
      hls'_sort hs4_ls
  have hExit_mid := seq_exitsAt rfl hExit_tail hExit_rec
  have hExit_loop_full := seq_exitsAt rfl hExit_loop hExit_mid
  have hExit_full := seq_exitsAt rfl hExit_init hExit_loop_full
  have htail_eq : seq (ifZero 13 pPush []) pStoreMeta = insertTail k := rfl
  rw [htail_eq] at hExit_full
  refine ⟨(insertInit k).length + (tL + (tF + pStoreMeta.length + tRec)) + 1, ?_⟩
  dsimp only [naiveInsertProg, naiveInsertBody]
  rw [run_append_halt_of_exitsAt hExit_full]
  exact ⟨rfl, hvalid5⟩

private lemma deleteLoopStep_exitsAt {oldBase newBase oldLen idx del : ℕ} {x elem : ℝ}
    {st : State} (hst : st.pc = 0) (hsth : st.halted = false)
    (hidx : idx < oldLen) (hdel : del ≤ 1) (hdel_le : del ≤ idx)
    (h17 : st.imem 17 = oldBase) (h16 : st.imem 16 = oldLen)
    (h9 : st.imem 9 = 1) (h14 : st.imem 14 = idx)
    (h13 : st.imem 13 = del) (h22 : st.imem 22 = newBase + (idx - del))
    (hr1 : st.rmem 1 = x) (helem : st.rmem (oldBase + idx) = elem) :
    let W_R : Finset ℕ := {2, newBase + (idx - del)}
    let W_I : Finset ℕ := {7, 8, 10, 12, 13, 14, 22}
    ∃ t s' del',
      ExitsAt deleteLoopBody st t s' ∧
      t ≤ 20 ∧
      del' ≤ 1 ∧ del' ≤ idx + 1 ∧
      ((del = 0 ∧ x = elem ∧ del' = 1 ∧ s'.rmem = Function.update st.rmem 2 elem) ∨
       ((del = 1 ∨ x ≠ elem) ∧ del' = del ∧
        s'.rmem = Function.update (Function.update st.rmem 2 elem) (newBase + (idx - del)) elem)) ∧
      s'.imem 14 = idx + 1 ∧ s'.imem 13 = del' ∧
      s'.imem 22 = newBase + ((idx + 1) - del') ∧
      s'.imem 12 = (if idx + 1 < oldLen then 1 else 0) ∧
      (∀ r ∉ W_I, s'.imem r = st.imem r) ∧
      s'.writtenR ⊆ st.writtenR ∪ W_R ∧
      s'.writtenI ⊆ st.writtenI ∪ W_I := by
  let W_R : Finset ℕ := {2, newBase + (idx - del)}
  let W_I : Finset ℕ := {7, 8, 10, 12, 13, 14, 22}
  let pRead : List Instr := [.iAdd 10 17 14, .rLoad 2 10]
  let pCmp : List Instr := [.rLt 7 1 2, .rLt 8 2 1, .iAdd 7 7 8]
  let pSkip : List Instr := [.iConst 13 1]
  let pKeep : List Instr := [.rStore 22 2, .iAdd 22 22 9]
  let pEnd : List Instr := [.iAdd 14 14 9, .iLt 12 14 16]
  have hSL_read : IsStraightLine pRead := by simp [pRead, IsStraightLine]
  have hSL_cmp : IsStraightLine pCmp := by simp [pCmp, IsStraightLine]
  have hSL_skip : IsStraightLine pSkip := by simp [pSkip, IsStraightLine]
  have hSL_keep : IsStraightLine pKeep := by simp [pKeep, IsStraightLine]
  have hSL_end : IsStraightLine pEnd := by simp [pEnd, IsStraightLine]
  have hExit_read := exitsAt_of_isStraightLine hSL_read hst hsth
  let stA := execList pRead st
  have hnat17 : (oldBase + (idx : ℤ)).natAbs = oldBase + idx := by omega
  have hstA_rm : stA.rmem = Function.update st.rmem 2 elem := by
    ext addr
    simp [stA, pRead, execList, execInstr, State.writeR, State.writeI, h17, h14, hnat17, helem]
  have hstA_im : ∀ r, stA.imem r = if r = 10 then (oldBase + idx : ℤ) else st.imem r := by
    intro r
    by_cases hr10 : r = 10 <;>
      simp [stA, pRead, execList, execInstr, State.writeR, State.writeI, h17, h14, hr10]
  have h13_A : stA.imem 13 = del := by rw [hstA_im]; simp [h13]
  have h22_A : stA.imem 22 = newBase + (idx - del : ℕ) := by
    rw [hstA_im]; simp only [show (22 : ℕ) ≠ 10 by omega, ↓reduceIte, h22]; omega
  have h9_A : stA.imem 9 = 1 := by rw [hstA_im]; simp [h9]
  have h14_A : stA.imem 14 = idx := by rw [hstA_im]; simp [h14]
  have hr1_A : stA.rmem 1 = x := by rw [hstA_rm, Function.update_of_ne (by omega), hr1]
  have hr2_A : stA.rmem 2 = elem := by rw [hstA_rm, Function.update_self]
  have hnat22 : (newBase + ((idx - del : ℕ) : ℤ)).natAbs = newBase + (idx - del) := by omega
  have hExit_branch : ∃ (tB : ℕ) (stB : State) (del' : ℕ),
      ExitsAt (ifZero 13 (seq pCmp (ifZero 7 pSkip pKeep)) pKeep) { stA with pc := 0 } tB stB ∧
      tB ≤ 10 ∧ del' ≤ 1 ∧ del' ≤ idx + 1 ∧
      ((del = 0 ∧ x = elem ∧ del' = 1 ∧ stB.rmem = Function.update st.rmem 2 elem) ∨
       ((del = 1 ∨ x ≠ elem) ∧ del' = del ∧
        stB.rmem = Function.update (Function.update st.rmem 2 elem)
          (newBase + (idx - del)) elem)) ∧
      stB.imem 13 = del' ∧ stB.imem 22 = newBase + ((idx + 1) - del') ∧
      (∀ r ∉ ({7, 8, 13, 22} : Finset ℕ), stB.imem r = stA.imem r) ∧
      stB.writtenR ⊆ stA.writtenR ∪ {newBase + (idx - del)} ∧
      stB.writtenI ⊆ stA.writtenI ∪ {7, 8, 13, 22} := by
    by_cases hdel0 : del = 0
    · subst hdel0
      let stA1 : State := { stA with pc := 0, steps := stA.steps + 1 }
      have hExit_cmp := exitsAt_of_isStraightLine hSL_cmp rfl hExit_read.2.2.2 (s := stA1)
      let stC := execList pCmp stA1
      have hstC_rm : stC.rmem = stA.rmem := by
        simp [stC, stA1, pCmp, execList, execInstr, State.writeI]
      have hstC_im : ∀ r, stC.imem r =
          if r = 7 then (if x < elem then 1 else 0) + (if elem < x then 1 else 0)
          else if r = 8 then (if elem < x then 1 else 0)
          else stA.imem r := by
        intro r
        by_cases hr7 : r = 7
        · subst hr7; simp [stC, stA1, pCmp, execList, execInstr, State.writeI, hr1_A, hr2_A]
        · by_cases hr8 : r = 8
          · subst hr8; simp [stC, stA1, pCmp, execList, execInstr, State.writeI, hr1_A, hr2_A]
          · simp [stC, stA1, pCmp, execList, execInstr, State.writeI, hr7, hr8]
      by_cases hxe : x = elem
      · subst hxe
        have h7_eq : ({ stC with pc := 0 } : State).imem 7 = 0 := by
          rw [show ({ stC with pc := 0 } : State).imem = stC.imem from rfl, hstC_im]
          simp
        let stC1 : State := { stC with pc := 0, steps := stC.steps + 1 }
        have hExit_skip := exitsAt_of_isStraightLine hSL_skip rfl hExit_cmp.2.2.2 (s := stC1)
        have hExit_if7 := ifZero_exitsAt_then (pElse := pKeep) (s := { stC with pc := 0 })
          rfl hExit_cmp.2.2.2 h7_eq hExit_skip
        have hExit_seq := seq_exitsAt rfl hExit_cmp hExit_if7
        have hExit_outer := ifZero_exitsAt_then (pElse := pKeep) (s := { stA with pc := 0 })
          rfl hExit_read.2.2.2 (by simpa using h13_A) hExit_seq
        refine ⟨1 + (pCmp.length + (1 + pSkip.length)), _, 1, hExit_outer, by simp [pCmp, pSkip],
          le_rfl, by omega, Or.inl ⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stC1, pSkip, execList, hstC_rm, hstA_rm]
        · simp [stC1, pSkip, execList, execInstr, State.writeI]
        · simp [stC1, pSkip, execList, execInstr, State.writeI, hstC_im, h22_A]
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [stC1, pSkip, execList, execInstr, State.writeI, hstC_im,
            hr.1, hr.2.1, hr.2.2.1]
        · intro a ha
          simp only [stC1, stC, stA1, pSkip, pCmp, execList, execInstr, State.writeI] at ha
          exact Finset.mem_union_left _ ha
        · intro a ha
          simp only [stC1, stC, stA1, pSkip, pCmp, execList, execInstr, State.writeI,
            Finset.mem_insert] at ha
          rcases ha with rfl | rfl | rfl | rfl | ha
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_left _ ha
      · have h7_ne : ({ stC with pc := 0 } : State).imem 7 ≠ 0 := by
          rw [show ({ stC with pc := 0 } : State).imem = stC.imem from rfl, hstC_im]
          rcases lt_trichotomy x elem with h1 | h2 | h3
          · simp [h1, not_lt_of_gt h1]
          · exact absurd h2 hxe
          · simp [h3, not_lt_of_gt h3]
        let stC1 : State := { stC with pc := 0, steps := stC.steps + 1 }
        have hExit_keep := exitsAt_of_isStraightLine hSL_keep rfl hExit_cmp.2.2.2 (s := stC1)
        have hExit_if7 := ifZero_exitsAt_else (pThen := pSkip) (s := { stC with pc := 0 })
          rfl hExit_cmp.2.2.2 h7_ne hExit_keep
        have hExit_seq := seq_exitsAt rfl hExit_cmp hExit_if7
        have hExit_outer := ifZero_exitsAt_then (pElse := pKeep) (s := { stA with pc := 0 })
          rfl hExit_read.2.2.2 (by simpa using h13_A) hExit_seq
        have hnat22_0 : ((newBase : ℤ) + idx).natAbs = newBase + idx := by omega
        refine ⟨1 + (pCmp.length + (1 + pKeep.length + 1)), _, 0, hExit_outer,
          by simp [pCmp, pKeep], Nat.zero_le _, Nat.zero_le _,
          Or.inr ⟨Or.inr hxe, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
        · simp [stC1, pKeep, execList, execInstr, State.writeR, State.writeI, hstC_rm,
            hstC_im, h22_A, hnat22_0, hstA_rm, hr2_A]
        · simp [stC1, pKeep, execList, execInstr, State.writeR, State.writeI, hstC_im, h13_A]
        · simp [stC1, pKeep, execList, execInstr, State.writeR, State.writeI, hstC_im,
            h22_A, h9_A]; omega
        · intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [stC1, pKeep, execList, execInstr, State.writeR, State.writeI, hstC_im,
            hr.1, hr.2.1, hr.2.2.2]
        · intro a ha
          simp only [stC1, stC, stA1, pKeep, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · exact Finset.mem_union_right _ (by simp [h22_A, hnat22_0])
          · exact Finset.mem_union_left _ ha
        · intro a ha
          simp only [stC1, stC, stA1, pKeep, pCmp, execList, execInstr, State.writeR,
            State.writeI, Finset.mem_insert] at ha
          rcases ha with rfl | rfl | rfl | rfl | ha
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_right _ (by decide)
          · exact Finset.mem_union_left _ ha
    · have hdel1 : del = 1 := by omega
      subst hdel1
      have h13_ne : ({ stA with pc := 0 } : State).imem 13 ≠ 0 := by
        rw [show ({ stA with pc := 0 } : State).imem = stA.imem from rfl, h13_A]; omega
      let stA1 : State := { stA with pc := 0, steps := stA.steps + 1 }
      have hExit_keep := exitsAt_of_isStraightLine hSL_keep rfl hExit_read.2.2.2 (s := stA1)
      have hExit_outer := ifZero_exitsAt_else
        (pThen := seq pCmp (ifZero 7 pSkip pKeep)) (s := { stA with pc := 0 })
        rfl hExit_read.2.2.2 h13_ne hExit_keep
      refine ⟨1 + pKeep.length + 1, _, 1, hExit_outer, by simp [pKeep], le_rfl, by omega,
        Or.inr ⟨Or.inl rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [stA1, pKeep, execList, execInstr, State.writeR, State.writeI, h22_A, hnat22,
          hstA_rm, hr2_A]
      · simp [stA1, pKeep, execList, execInstr, State.writeR, State.writeI, h13_A]
      · simp only [stA1, pKeep, execList, execInstr, State.writeR, State.writeI, h22_A, h9_A]
        simp; omega
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [stA1, pKeep, execList, execInstr, State.writeR, State.writeI, hr.2.2.2]
      · intro a ha
        simp only [stA1, pKeep, execList, execInstr, State.writeR, State.writeI, h22_A,
          hnat22, Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ ha
      · intro a ha
        simp only [stA1, pKeep, execList, execInstr, State.writeR, State.writeI,
          Finset.mem_insert] at ha
        rcases ha with rfl | ha
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_left _ ha
  obtain ⟨tB, stB, del', hExit_B, htB, hdel', hdel'_le, hB_spec, h13_B, h22_B, him_B,
    hwR_B, hwI_B⟩ := hExit_branch
  have hExit_end := exitsAt_of_isStraightLine hSL_end rfl hExit_B.2.2.2 (s := { stB with pc := 0 })
  let stE := execList pEnd { stB with pc := 0 }
  have h14_B : stB.imem 14 = idx := by rw [him_B 14 (by decide), h14_A]
  have h9_B : stB.imem 9 = 1 := by rw [him_B 9 (by decide), h9_A]
  have h16_B : stB.imem 16 = oldLen := by rw [him_B 16 (by decide), hstA_im]; simp [h16]
  have hExit_mid := seq_exitsAt rfl hExit_B hExit_end
  have hExit_full := seq_exitsAt hst hExit_read hExit_mid
  refine ⟨pRead.length + (tB + pEnd.length), _, del',
    hExit_full, by simp only [pRead, pEnd, List.length_cons, List.length_nil]; omega,
    hdel', hdel'_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stE, pEnd, execList] using hB_spec
  · simp [pEnd, execList, execInstr, State.writeI, h14_B, h9_B]
  · simp [pEnd, execList, execInstr, State.writeI, h13_B]
  · simp [pEnd, execList, execInstr, State.writeI, h22_B]
  · have hiff : ((idx : ℤ) + 1 < oldLen) ↔ (idx + 1 < oldLen) := by omega
    by_cases hlt : idx + 1 < oldLen <;>
      simp [pEnd, execList, execInstr, State.writeI, h14_B, h9_B, h16_B, hiff, hlt]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [pEnd, execList, execInstr, State.writeI,
      Function.update_of_ne hr.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1]
    rw [him_B r (by simp [hr.1, hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.2]), hstA_im r]
    simp [hr.2.2.1]
  · have hwRE : stE.writtenR = stB.writtenR := by simp [stE, pEnd, execList]
    change stE.writtenR ⊆ st.writtenR ∪ W_R
    rw [hwRE]
    intro a ha
    rcases Finset.mem_union.mp (hwR_B ha) with haA | hnew
    · simp only [stA, pRead, execList, execInstr, State.writeR, State.writeI,
        Finset.mem_insert] at haA
      rcases haA with rfl | hst
      · exact Finset.mem_union_right _ (by simp [W_R])
      · exact Finset.mem_union_left _ hst
    · exact Finset.mem_union_right _ (by
        simp only [Finset.mem_singleton] at hnew; subst hnew; simp [W_R])
  · intro a ha
    simp only [pEnd, execList, execInstr, State.writeI, Finset.mem_insert] at ha
    change a ∈ st.writtenI ∪ W_I
    rcases ha with rfl | rfl | haB
    · exact Finset.mem_union_right _ (by dsimp only [W_I]; decide)
    · exact Finset.mem_union_right _ (by dsimp only [W_I]; decide)
    · rcases Finset.mem_union.mp (hwI_B haB) with haA | hsub
      · simp only [stA, pRead, execList, execInstr, State.writeR, State.writeI,
          Finset.mem_insert] at haA
        rcases haA with rfl | hst
        · exact Finset.mem_union_right _ (by dsimp only [W_I]; decide)
        · exact Finset.mem_union_left _ hst
      · exact Finset.mem_union_right _ (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
          rcases hsub with rfl | rfl | rfl | rfl <;> (dsimp only [W_I]; decide))

theorem naiveDeleteProg_spec {k : ℕ} {ls : Fin k → List ℝ} {rmem : ℕ → ℝ} {imem : ℕ → ℤ}
    (i : Fin k) (x : ℝ) (h : naiveValid k ls rmem imem) :
    ∃ t,
      let st := run (naiveDeleteProg k) t
        (State.init (Function.update rmem 0 x) (Function.update imem 0 (i.1 : ℤ)))
      st.halted = true ∧
      naiveValid k (Function.update ls i (listDeleteOne x (ls i))) st.rmem st.imem := by
  obtain ⟨hls_sort, hfree, _, _, _, _, _, _, hls⟩ := h
  let r0 := Function.update rmem 0 x
  let i0 := Function.update imem 0 (i.1 : ℤ)
  let oldBase := (imem (30 + i.1)).natAbs
  let newBase := (imem 22).natAbs
  let oldLen := (ls i).length
  have hi_spec := hls i
  have h30_newBase : 30 ≤ newBase := by omega
  have h22_val : imem 22 = (newBase : ℤ) := by omega
  obtain ⟨s1, hExit_init, hs1_rm, hs1_im_raw⟩ := insertInit_exitsAt i x rmem imem
  have hs1_im : ∀ r, s1.imem r =
      if r = 12 then (if 0 < oldLen then 1 else 0)
      else if r = 9 then 1
      else if r = 13 then 0
      else if r = 14 then 0
      else if r = 15 then (newBase : ℤ)
      else if r = 16 then (oldLen : ℤ)
      else if r = 17 then (oldBase : ℤ)
      else if r = 11 then (k : ℤ)
      else if r = 10 then (30 + k + i.1 : ℤ)
      else i0 r := by
    intro r
    rw [hs1_im_raw r]
    have h30i_val : imem (30 + i.1) = (oldBase : ℤ) := by omega
    have h30ki_val : imem (30 + k + i.1) = (oldLen : ℤ) := hi_spec.2.1
    rw [h22_val, h30i_val, h30ki_val]
    by_cases hr12 : r = 12
    · subst hr12
      by_cases hlt : 0 < oldLen <;> simp [hlt]
    · simp [hr12, i0]
  let W_R : Finset ℕ := {2} ∪ Finset.Ico newBase (newBase + oldLen)
  let W_I : Finset ℕ := {7, 8, 10, 12, 13, 14, 22}
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    ∃ idx del : ℕ, idx ≤ oldLen ∧ del ≤ 1 ∧ del ≤ idx ∧
      im 0 = i.1 ∧ im 17 = oldBase ∧ im 16 = oldLen ∧ im 15 = newBase ∧ im 9 = 1 ∧
      im 14 = idx ∧ im 13 = del ∧ im 22 = newBase + (idx - del) ∧
      im 12 = (if idx < oldLen then 1 else 0) ∧
      rm 1 = x ∧
      (∀ addr, 30 ≤ addr → addr < newBase → rm addr = rmem addr) ∧
      (∀ r ∉ W_I, im r = s1.imem r) ∧
      (del = 0 →
        arrSlice rm newBase 0 idx = (ls i).take idx ∧
        ∀ p ∈ (ls i).take idx, x ≠ p) ∧
      (del = 1 →
        0 < idx ∧ x ∈ (ls i).take idx ∧
        arrSlice rm newBase 0 (idx - 1) = listDeleteOne x ((ls i).take idx))
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ oldLen - (im 14).natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨0, 0, Nat.zero_le _, Nat.zero_le _, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, fun _ _ ↦ rfl, ?_, fun h ↦ by omega⟩
    · rw [hs1_im]; simp [i0]
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp [i0]; omega
    · rw [hs1_im]; simp
    · rw [hs1_rm]; simp
    · intro addr h30 hlt
      rw [hs1_rm, Function.update_of_ne (by omega)]
      exact Function.update_of_ne (by omega) _ _
    · intro _; simp
  have hStep : ∀ st : State, st.pc = 0 → st.halted = false → Inv st.rmem st.imem →
      st.imem 12 ≠ 0 →
      ∃ tBody s',
        ExitsAt deleteLoopBody { st with pc := 0, steps := st.steps + 1 } tBody s' ∧
        tBody ≤ 20 ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant st.rmem st.imem ∧
        s'.writtenR ⊆ st.writtenR ∪ W_R ∧
        s'.writtenI ⊆ st.writtenI ∪ W_I := by
    intro st _ hsth hInv hne
    obtain ⟨idx, del, hidx_le, hdel_le1, hdel_le, h0s, h17s, h16s, h15s, h9s, h14s, h13s, h22s,
      h12s, hr1s, hrm_low, him_fr, hdel0, hdel1⟩ := hInv
    have hidx_lt : idx < oldLen := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h12s
      exact hne h12s
    let elem : ℝ := (ls i)[idx]'hidx_lt
    have helem_eq : st.rmem (oldBase + idx) = elem := by
      have hslice_eq : arrSlice rmem oldBase 0 oldLen = ls i := hi_spec.2.2.2
      have hget := arrSlice_getElem (rm := rmem) (base := oldBase) (n := oldLen) hidx_lt
      simp only [hslice_eq] at hget
      rw [hrm_low _ (by omega) (by omega), ← hget]
    let st0 : State := { st with pc := 0, steps := st.steps + 1 }
    obtain ⟨tB, st', del', hExit, htB, hdel', hdel'_le, hB_cases, h14', h13', h22', h12', him_fr',
      hwR', hwI'⟩ :=
      deleteLoopStep_exitsAt rfl hsth hidx_lt hdel_le1 hdel_le h17s h16s h9s h14s h13s h22s
        hr1s helem_eq (st := st0)
    have him_pres : ∀ r ∉ W_I, st'.imem r = st.imem r := fun r hr ↦ him_fr' r hr
    refine ⟨tB, st', hExit, htB, ⟨idx + 1, del', hidx_lt, hdel', hdel'_le, ?_, ?_, ?_, ?_, ?_,
      h14', h13', h22', h12', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [him_pres 0 (by decide), h0s]
    · rw [him_pres 17 (by decide), h17s]
    · rw [him_pres 16 (by decide), h16s]
    · rw [him_pres 15 (by decide), h15s]
    · rw [him_pres 9 (by decide), h9s]
    · rcases hB_cases with ⟨_, _, _, hrm⟩ | ⟨_, _, hrm⟩
      · rw [hrm, Function.update_of_ne (by omega), hr1s]
      · rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hr1s]
    · intro addr h30 hlt
      rcases hB_cases with ⟨_, _, _, hrm⟩ | ⟨_, _, hrm⟩
      · rw [hrm, Function.update_of_ne (by omega)]
        exact hrm_low addr h30 hlt
      · rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hrm_low addr h30 hlt
    · intro r hr
      rw [him_pres r hr]
      exact him_fr r hr
    · intro hdel'0
      rcases hB_cases with ⟨_, _, hdel'1, _⟩ | ⟨hcond, hdel_eq, hrm⟩
      · omega
      · have hdel_eq0 : del = 0 := hdel_eq.symm.trans hdel'0
        have hne_xe : x ≠ elem := hcond.resolve_left (by omega)
        obtain ⟨hslice, hne_take⟩ := hdel0 hdel_eq0
        refine ⟨?_, ?_⟩
        · rw [List.take_succ_eq_append_getElem hidx_lt,
            arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ idx), ← hslice]
          have hfirst : arrSlice st'.rmem newBase 0 idx = arrSlice st.rmem newBase 0 idx := by
            apply arrSlice_eq_of_eq
            intro p hp1 hp2
            rw [hrm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hsecond : arrSlice st'.rmem newBase idx (idx + 1) = [elem] := by
            apply List.ext_getElem
            · simp [arrSlice]
            · intro j hj1 hj2
              simp only [List.length_singleton] at hj2
              have hj0 : j = 0 := by omega
              subst hj0
              simp only [arrSlice, List.getElem_singleton, List.getElem_map, List.getElem_range]
              simp [hrm, hdel_eq0]
          rw [hfirst, hsecond]
        · intro p hp
          rw [List.take_succ_eq_append_getElem hidx_lt, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hne_take p hp
          · exact hne_xe
    · intro hdel'1
      rcases hB_cases with ⟨hdel0', hxe, _, hrm⟩ | ⟨_, hdel_eq, hrm⟩
      · obtain ⟨hslice, hne_take⟩ := hdel0 hdel0'
        refine ⟨Nat.zero_lt_succ _, ?_, ?_⟩
        · rw [List.take_succ_eq_append_getElem hidx_lt, hxe]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · have hfirst : arrSlice st'.rmem newBase 0 idx = arrSlice st.rmem newBase 0 idx := by
            apply arrSlice_eq_of_eq
            intro p hp1 hp2
            rw [hrm, Function.update_of_ne (by omega)]
          rw [Nat.add_sub_cancel, hfirst, hslice, List.take_succ_eq_append_getElem hidx_lt,
            listDeleteOne_append_of_ne _ [elem] hne_take, hxe, listDeleteOne_singleton_self,
            List.append_nil]
      · have hdel_eq1 : del = 1 := hdel_eq.symm.trans hdel'1
        obtain ⟨hidx_pos, hx_mem, hslice⟩ := hdel1 hdel_eq1
        refine ⟨Nat.zero_lt_succ _, ?_, ?_⟩
        · rw [List.take_succ_eq_append_getElem hidx_lt]
          exact List.mem_append_left _ hx_mem
        · have hsub : idx + 1 - 1 = (idx - 1) + 1 := by omega
          rw [hsub, arrSlice_append _ _ (Nat.zero_le _) (Nat.le_succ (idx - 1))]
          have hfirst : arrSlice st'.rmem newBase 0 (idx - 1) =
              listDeleteOne x ((ls i).take idx) := by
            rw [← hslice]
            apply arrSlice_eq_of_eq
            intro p hp1 hp2
            rw [hrm, hdel_eq1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hsecond : arrSlice st'.rmem newBase (idx - 1) ((idx - 1) + 1) = [elem] := by
            apply List.ext_getElem
            · simp [arrSlice]
            · intro j hj1 hj2
              simp only [List.length_singleton] at hj2
              have hj0 : j = 0 := by omega
              subst hj0
              simp only [arrSlice, List.getElem_singleton, List.getElem_map, List.getElem_range]
              simp [hrm, hdel_eq1]
          rw [hfirst, hsecond, List.take_succ_eq_append_getElem hidx_lt,
            listDeleteOne_append_of_mem _ [elem] hx_mem]
    · simp only [variant, h14', h14s]; omega
    · exact hwR'.trans (Finset.union_subset Finset.subset_union_left (fun a ha ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        refine Finset.mem_union_right _ ?_
        simp only [W_R, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, by omega⟩))
    · exact hwI'
  obtain ⟨tL, s2, hExit_loop, _, hInv2, hcond2, _, _⟩ :=
    whileNZ_exitsAt_of_variant 12 deleteLoopBody Inv variant 20 W_R W_I hStep
      (s := { s1 with pc := 0 }) rfl hExit_init.2.2.2 hInv1
  obtain ⟨idx, del, hidx_le, hdel_le1, hdel_le, h0_2, _, _, h15_2, _, _, h13_2, h22_2, h12_2,
    _, hrm_low2, him_fr2, hdel0_2, hdel1_2⟩ := hInv2
  have hidx_eq : idx = oldLen := by
    by_contra hne
    have hlt : idx < oldLen := lt_of_le_of_ne hidx_le hne
    simp only [hlt, ↓reduceIte] at h12_2
    rw [h12_2] at hcond2
    omega
  subst hidx_eq
  obtain ⟨s3, hExit_tail, hs3_rm, hs3_30i, hs3_30ki, hs3_im_other⟩ :=
    deleteTail_exitsAt rfl hExit_loop.2.2.2 h0_2 h15_2 (by rw [h22_2]; omega) hdel_le
      (s := { s2 with pc := 0 })
  have hs3_22 : s3.imem 22 = newBase + (oldLen - del : ℕ) := by
    rw [hs3_im_other 22 (by simp; omega), h22_2]; omega
  have hslice_del : arrSlice s3.rmem newBase 0 (oldLen - del) = listDeleteOne x (ls i) := by
    rw [hs3_rm]
    have htake : (ls i).take oldLen = ls i := List.take_of_length_le le_rfl
    by_cases hdel0 : del = 0
    · subst hdel0
      obtain ⟨hslice, hne_all⟩ := hdel0_2 rfl
      rw [htake] at hslice hne_all
      rw [Nat.sub_zero, hslice, listDeleteOne_eq_self _ hne_all]
    · have hdel1 : del = 1 := by omega
      subst hdel1
      obtain ⟨_, _, hslice⟩ := hdel1_2 rfl
      rw [htake] at hslice
      exact hslice
  have hlen_del : (listDeleteOne x (ls i)).length = oldLen - del := by
    have := congrArg List.length hslice_del
    simpa [arrSlice] using this.symm
  let ls' := Function.update ls i (listDeleteOne x (ls i))
  have hls'_sort : ∀ m : Fin k, (ls' m).Pairwise (· ≤ ·) := by
    intro m
    by_cases hm : m = i
    · subst hm; simpa [ls'] using listDeleteOne_pairwise (hls_sort m)
    · simpa [ls', hm] using hls_sort m
  have hs3_ls : ∀ m : Fin k,
      30 ≤ s3.imem (30 + m.1) ∧
      s3.imem (30 + k + m.1) = ((ls' m).length : ℤ) ∧
      s3.imem (30 + m.1) + s3.imem (30 + k + m.1) ≤ s3.imem 22 ∧
      arrSlice s3.rmem (s3.imem (30 + m.1)).natAbs 0 (ls' m).length = ls' m := by
    intro m
    by_cases hm : m = i
    · subst hm
      refine ⟨by rw [hs3_30i]; exact_mod_cast h30_newBase, ?_, ?_, ?_⟩
      · rw [hs3_30ki]; simp [ls', hlen_del]
      · rw [hs3_30i, hs3_30ki, hs3_22]
      · rw [hs3_30i]
        simpa [ls', hlen_del] using hslice_del
    · have hm_orig := hls m
      have hm_eq : ∀ a, 30 ≤ a → a ≠ 30 + i.1 → a ≠ 30 + k + i.1 → s3.imem a = imem a := by
        intro a ha30 ha1 ha2
        rw [hs3_im_other a (by simp; omega), him_fr2 a (by simp [W_I]; omega), hs1_im]
        simp only [show a ≠ 12 by omega, show a ≠ 9 by omega, show a ≠ 13 by omega,
          show a ≠ 14 by omega, show a ≠ 15 by omega, show a ≠ 16 by omega,
          show a ≠ 17 by omega, show a ≠ 11 by omega, show a ≠ 10 by omega, ↓reduceIte]
        exact Function.update_of_ne (by omega) _ _
      have hm1_eq := hm_eq (30 + m.1) (by omega) (by omega) (by omega)
      have hm2_eq := hm_eq (30 + k + m.1) (by omega) (by omega) (by omega)
      refine ⟨by rw [hm1_eq]; exact hm_orig.1,
        by rw [hm2_eq]; simpa [ls', hm] using hm_orig.2.1,
        by rw [hm1_eq, hm2_eq, hs3_22]
           linarith [hm_orig.2.2.1, h22_val, Int.natCast_nonneg (oldLen - del)], ?_⟩
      rw [hm1_eq, hs3_rm]
      have hslice_m : arrSlice s2.rmem (imem (30 + m.1)).natAbs 0 (ls m).length = ls m := by
        conv_rhs => rw [← hm_orig.2.2.2]
        apply arrSlice_eq_of_eq
        intro p hp1 hp2
        exact hrm_low2 _ (by omega) (by omega)
      simpa [ls', hm] using hslice_m
  obtain ⟨tRec, s4, hExit_rec, hvalid4⟩ :=
    recomputeAndSortBody_exitsAt ls' (s := { s3 with pc := 0 }) rfl hExit_tail.2.2.2
      (by rw [hs3_22]; linarith [Int.natCast_nonneg (oldLen - del), Int.ofNat_le.mpr h30_newBase])
      hls'_sort hs3_ls
  have hExit_mid := seq_exitsAt rfl hExit_tail hExit_rec
  have hExit_loop_full := seq_exitsAt rfl hExit_loop hExit_mid
  have hExit_full := seq_exitsAt rfl hExit_init hExit_loop_full
  refine ⟨(insertInit k).length + (tL + ((deleteTail k).length + tRec)) + 1, ?_⟩
  dsimp only [naiveDeleteProg, naiveDeleteBody]
  rw [run_append_halt_of_exitsAt hExit_full]
  exact ⟨rfl, hvalid4⟩

end Papers.arxiv_2504_16393
