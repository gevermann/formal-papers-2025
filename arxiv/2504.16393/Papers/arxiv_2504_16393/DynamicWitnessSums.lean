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

public import PaperLib.Computability.Complexity.RealRAM.MergeSort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Sumset Recomputation Witness Core (`arXiv:2504.16393`)

Shared list helpers, the representation invariant `naiveValid`, the purely structural readout
program `naiveReadSumsetProg`, `arrSlice_getElem`, and the Real-RAM $k$-fold sumset
recomputation and sorting subroutine `recomputeAndSortBody` for the dynamic sumset witness.
-/

public section

namespace Papers.arxiv_2504_16393

open PaperLib.Computability.RealRAM

/-! ### Shared List Helpers for Dynamic Sumset Maintenance -/

/-- Multiset of all $k$-fold sums of $k$ lists of arbitrary lengths over an additive monoid. -/
@[expose] def listKFoldSums {α : Type*} [Add α] [Zero α] : (k : ℕ) → (Fin k → List α) → List α
  | 0, _ => [0]
  | k + 1, ls =>
      (ls (Fin.last k)).flatMap fun x ↦
        (listKFoldSums k fun m ↦ ls m.castSucc).map fun s ↦ s + x

/-- Pure sorted insertion under a `LinearOrder α`. -/
@[expose] def listInsertSorted {α : Type*} [LinearOrder α] (a : α) : List α → List α
  | [] => [a]
  | x :: xs => if a ≤ x then a :: x :: xs else x :: listInsertSorted a xs

/-- Pure single-occurrence deletion under a `LinearOrder α`. -/
@[expose] def listDeleteOne {α : Type*} [LinearOrder α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if a = x then xs else x :: listDeleteOne a xs

/-- Canonical encoding of `k` real lists into two-bank Real-RAM memory for initialization:
`imem m = (ls m).length` for `m < k` (and `0` otherwise), while `rmem` stores the concatenation
`(List.finRange k).flatMap ls` at addresses `0, 1, ...` (and `0` beyond). -/
@[expose] noncomputable def encodeLists {k : ℕ} (ls : Fin k → List ℝ) :
    (ℕ → ℝ) × (ℕ → ℤ) :=
  let flat := (List.finRange k).flatMap ls
  (fun addr ↦ flat.getD addr 0,
   fun idx ↦ if h : idx < k then ((ls ⟨idx, h⟩).length : ℤ) else 0)

theorem encodeLists_fst {k : ℕ} (ls : Fin k → List ℝ) (addr : ℕ) :
    (encodeLists ls).1 addr = ((List.finRange k).flatMap ls).getD addr 0 := rfl

theorem encodeLists_snd {k : ℕ} (ls : Fin k → List ℝ) (j : Fin k) :
    (encodeLists ls).2 j.1 = ((ls j).length : ℤ) := by
  simp [encodeLists, j.isLt]

/-! ### Representation Invariant and Readout Program -/

/-- Representation invariant for the naive bump-allocated Real-RAM witness:
`imem 20` is `sumsetBase`, `imem 21` is `sumsetLen`, `imem 22` is `freePtr`, `imem (30 + m)` is
`lsBase m`, and `imem (30 + k + m)` is `lsLen m`. -/
@[expose] def naiveValid (k : ℕ) (ls : Fin k → List ℝ) (rmem : ℕ → ℝ) (imem : ℕ → ℤ) : Prop :=
  (∀ m : Fin k, (ls m).Pairwise (· ≤ ·)) ∧
  30 ≤ imem 22 ∧
  30 ≤ imem 20 ∧ 0 ≤ imem 21 ∧
  imem 20 + imem 21 ≤ imem 22 ∧
  imem 21 = ((listKFoldSums k ls).length : ℤ) ∧
  (arrSlice rmem (imem 20).natAbs 0 (imem 21).natAbs).Pairwise (· ≤ ·) ∧
  (arrSlice rmem (imem 20).natAbs 0 (imem 21).natAbs).Perm (listKFoldSums k ls) ∧
  (∀ m : Fin k,
    30 ≤ imem (30 + m.1) ∧
    imem (30 + k + m.1) = ((ls m).length : ℤ) ∧
    imem (30 + m.1) + imem (30 + k + m.1) ≤ imem 22 ∧
    arrSlice rmem (imem (30 + m.1)).natAbs 0 (ls m).length = ls m)

/-- Purely structural readout program: returns `imem 0 = sumsetLen` and `imem 1 = sumsetBase`. -/
@[expose] def naiveReadSumsetProg : List Instr :=
  [.iMov 0 21, .iMov 1 20, .halt]

theorem mem_naiveReadSumsetProg {instr : Instr} (h : instr ∈ naiveReadSumsetProg) :
    instr = .iMov 0 21 ∨ instr = .iMov 1 20 ∨ instr = .halt := by
  simpa [naiveReadSumsetProg] using h

theorem naiveReadSumsetProg_spec {k : ℕ} {ls : Fin k → List ℝ} {rmem : ℕ → ℝ} {imem : ℕ → ℤ}
    (h : naiveValid k ls rmem imem) :
    let sumLen := (listKFoldSums k ls).length
    let st := run naiveReadSumsetProg 3 (State.init rmem imem)
    st.halted = true ∧
    st.imem 0 = (sumLen : ℤ) ∧
    0 ≤ st.imem 1 ∧
    let out := List.ofFn fun idx : Fin sumLen ↦ st.rmem ((st.imem 1).natAbs + idx.1)
    out.Pairwise (· ≤ ·) ∧ out.Perm (listKFoldSums k ls) := by
  obtain ⟨_, _, hsBase, _, _, hlen, hsort, hperm, _⟩ := h
  have hst : (run naiveReadSumsetProg 3 (State.init rmem imem)).halted = true ∧
      (run naiveReadSumsetProg 3 (State.init rmem imem)).imem 0 = imem 21 ∧
      (run naiveReadSumsetProg 3 (State.init rmem imem)).imem 1 = imem 20 ∧
      (run naiveReadSumsetProg 3 (State.init rmem imem)).rmem = rmem := by
    simp [naiveReadSumsetProg, run, step]
  refine ⟨hst.1, ?_, ?_, ?_⟩
  · rw [hst.2.1, hlen]
  · rw [hst.2.2.1]; omega
  · have hout : (List.ofFn fun idx : Fin (listKFoldSums k ls).length ↦
        (run naiveReadSumsetProg 3 (State.init rmem imem)).rmem
          (((run naiveReadSumsetProg 3 (State.init rmem imem)).imem 1).natAbs + idx.1)) =
        arrSlice rmem (imem 20).natAbs 0 (imem 21).natAbs := by
      rw [hst.2.2.2, hst.2.2.1]
      have hnat : (imem 21).natAbs = (listKFoldSums k ls).length := by omega
      rw [hnat]
      apply List.ext_getElem
      · simp [arrSlice]
      · intro j hj1 hj2
        simp [arrSlice]
    rw [hout]
    exact ⟨hsort, hperm⟩

/-! ### General Execution & List Helpers -/

private theorem mem_listInsertSorted {α : Type*} [LinearOrder α] {a y : α} {l : List α}
    (hy : y ∈ listInsertSorted a l) : y = a ∨ y ∈ l := by
  induction l with
  | nil => simpa [listInsertSorted] using hy
  | cons x xs ih =>
      unfold listInsertSorted at hy
      split_ifs at hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | rfl | hy
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inr List.mem_cons_self
        · rcases ih hy with rfl | hxs
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hxs)

theorem listInsertSorted_pairwise {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (hl : l.Pairwise (· ≤ ·)) :
    (listInsertSorted a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listInsertSorted]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      unfold listInsertSorted
      split_ifs with hax
      · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hx, hxs⟩⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hax
        · exact le_trans hax (hx y hy)
      · have hxa : x ≤ a := le_of_not_ge hax
        refine List.pairwise_cons.mpr ⟨?_, ih hxs⟩
        intro y hy
        rcases mem_listInsertSorted hy with rfl | hy
        · exact hxa
        · exact hx y hy

private theorem mem_listDeleteOne {α : Type*} [LinearOrder α] {a y : α} {l : List α}
    (hy : y ∈ listDeleteOne a l) : y ∈ l := by
  induction l with
  | nil => simp [listDeleteOne] at hy
  | cons x xs ih =>
      unfold listDeleteOne at hy
      split_ifs at hy
      · exact List.mem_cons_of_mem _ hy
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hy)

theorem listDeleteOne_pairwise {α : Type*} [LinearOrder α] {a : α} {l : List α}
    (hl : l.Pairwise (· ≤ ·)) :
    (listDeleteOne a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listDeleteOne]
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      unfold listDeleteOne
      split_ifs with hax
      · exact hxs
      · exact List.pairwise_cons.mpr ⟨fun y hy ↦ hx y (mem_listDeleteOne hy), ih hxs⟩

theorem listInsertSorted_append_of_lt {α : Type*} [LinearOrder α] {a : α}
    (l₁ l₂ : List α) (h : ∀ x ∈ l₁, x < a) :
    listInsertSorted a (l₁ ++ l₂) = l₁ ++ listInsertSorted a l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
      have hx : x < a := h x List.mem_cons_self
      have hnot : ¬ a ≤ x := not_le_of_gt hx
      simp only [List.cons_append, listInsertSorted, hnot, ↓reduceIte]
      rw [ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

theorem listInsertSorted_nil {α : Type*} [LinearOrder α] (a : α) :
    listInsertSorted a [] = [a] := rfl

theorem listInsertSorted_cons_of_le {α : Type*} [LinearOrder α] {a x : α}
    (xs : List α) (h : a ≤ x) :
    listInsertSorted a (x :: xs) = a :: x :: xs := by
  simp [listInsertSorted, h]

theorem listInsertSorted_cons_of_gt {α : Type*} [LinearOrder α] {a x : α}
    (xs : List α) (h : ¬ a ≤ x) :
    listInsertSorted a (x :: xs) = x :: listInsertSorted a xs := by
  simp [listInsertSorted, h]

theorem listDeleteOne_nil {α : Type*} [LinearOrder α] (a : α) :
    listDeleteOne a [] = [] := rfl

theorem listDeleteOne_singleton_self {α : Type*} [LinearOrder α] (a : α) :
    listDeleteOne a [a] = [] := by
  simp [listDeleteOne]

theorem listDeleteOne_append_of_ne {α : Type*} [LinearOrder α] {a : α}
    (l₁ l₂ : List α) (h : ∀ x ∈ l₁, a ≠ x) :
    listDeleteOne a (l₁ ++ l₂) = l₁ ++ listDeleteOne a l₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
      have hne : a ≠ x := h x List.mem_cons_self
      simp only [List.cons_append, listDeleteOne, hne, ↓reduceIte]
      rw [ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

theorem listDeleteOne_append_of_mem {α : Type*} [LinearOrder α] {a : α}
    (l₁ l₂ : List α) (h : a ∈ l₁) :
    listDeleteOne a (l₁ ++ l₂) = listDeleteOne a l₁ ++ l₂ := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.cons_append, listDeleteOne]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, ↓reduceIte, List.cons_append]
        have hmem : a ∈ xs := (List.mem_cons.mp h).resolve_left hax
        rw [ih hmem]

theorem execList_append (p₁ p₂ : List Instr) (s : State) :
    execList (p₁ ++ p₂) s = execList p₂ (execList p₁ s) := by
  induction p₁ generalizing s with
  | nil => rfl
  | cons a as ih => simp [execList, ih]

theorem isStraightLine_append {p₁ p₂ : List Instr}
    (h₁ : IsStraightLine p₁) (h₂ : IsStraightLine p₂) :
    IsStraightLine (p₁ ++ p₂) := by
  induction p₁ with
  | nil => exact h₂
  | cons a as ih =>
      simp only [List.cons_append]
      cases a <;> first | exact False.elim h₁ | exact ih h₁

theorem run_append_halt_of_exitsAt {body : List Instr} {s s' : State} {t : ℕ}
    (hExit : ExitsAt body s t s') :
    run (body ++ [.halt]) (t + 1) s =
      { s' with pc := body.length, steps := s'.steps + 1, halted := true } := by
  have hEmb : EmbedsAt (body ++ [.halt]) 0 body := embedsAt_append_left body [.halt]
  have hrun := run_embedsAt_of_exitsAt hEmb hExit
  have hs0 : { s with pc := 0 + s.pc } = s := by
    cases s; simp
  rw [hs0] at hrun
  rw [run_succ', hrun]
  have hhalt : s'.halted = false := hExit.2.2.2
  simp [step, hhalt]

theorem arrSlice_getElem {rm : ℕ → ℝ} {base n j : ℕ} (hj : j < n) :
    (arrSlice rm base 0 n)[j]'(by simp [arrSlice, hj]) = rm (base + j) := by
  simp [arrSlice]

theorem list_eq_arrSlice_of_forall {rm : ℕ → ℝ} {base : ℕ} {l : List ℝ}
    (h : ∀ p, (hp : p < l.length) → rm (base + p) = l[p]) :
    arrSlice rm base 0 l.length = l := by
  apply List.ext_getElem
  · simp [arrSlice]
  · intro j hj1 hj2
    simp only [arrSlice_getElem hj2]
    exact h j hj2

/-! ### Sumset Construction and Sorting Subroutines -/

private def buildSumsBase : List Instr :=
  [.rConst 0 0, .rStore 22 0, .iMov 20 22, .iConst 21 1, .iConst 9 1, .iAdd 22 22 9]

private def extendInit (kTotal m : ℕ) : List Instr :=
  [ .iMov 19 20, .iMov 18 21,
    .iMov 17 (30 + m), .iMov 16 (30 + kTotal + m),
    .iMov 15 22,
    .iMov 20 15, .iMul 21 18 16,
    .iConst 14 0, .iConst 9 1, .iLt 12 14 16 ]

private def extendInnerBody : List Instr :=
  [ .iAdd 10 19 13, .rLoad 2 10, .rAdd 0 2 1, .rStore 22 0,
    .iAdd 22 22 9, .iAdd 13 13 9, .iLt 11 13 18 ]

private def extendOuterBody : List Instr :=
  seq [.iAdd 10 17 14, .rLoad 1 10, .iConst 13 0, .iLt 11 13 18]
    (seq (whileNZ 11 extendInnerBody) [.iAdd 14 14 9, .iLt 12 14 16])

private def extendSumsetBody (kTotal m : ℕ) : List Instr :=
  seq (extendInit kTotal m) (whileNZ 12 extendOuterBody)

/-- Build the unsorted `listKFoldSums` array at `[imem 20, imem 20 + imem 21)`. -/
private def buildSumsBody (kTotal : ℕ) : ℕ → List Instr
  | 0 => buildSumsBase
  | m + 1 => seq (buildSumsBody kTotal m) (extendSumsetBody kTotal m)

/-- Sort `[imem 20, imem 20 + imem 21)` using `[imem 22, imem 22 + imem 21)` as scratch. -/
private def sortSumsetBody : List Instr :=
  seq [.iMov 0 21, .iMov 1 20, .iMov 2 22]
    (seq (seq mergeSortInit (whileNZ 6 mergeSortOuterBody)) [.iAdd 22 22 21])

/-- Build and sort the $k$-fold sumset from the $k$ list slices in memory. -/
def recomputeAndSortBody (k : ℕ) : List Instr :=
  seq (buildSumsBody k k) sortSumsetBody

private lemma buildSumsBase_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    (_hfree : 30 ≤ s.imem 22) :
    let free0 := (s.imem 22).natAbs
    let W_R : Finset ℕ := {0, free0}
    let W_I : Finset ℕ := {9, 20, 21, 22}
    ∃ t s',
      ExitsAt buildSumsBase s t s' ∧
      s'.imem 20 = s.imem 22 ∧
      s'.imem 21 = 1 ∧
      s'.imem 22 = s.imem 22 + 1 ∧
      arrSlice s'.rmem (s'.imem 20).natAbs 0 1 = [0] ∧
      (∀ addr ∉ W_R, s'.rmem addr = s.rmem addr) ∧
      (∀ addr ∉ W_I, s'.imem addr = s.imem addr) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  have hSL : IsStraightLine buildSumsBase := by simp [buildSumsBase, IsStraightLine]
  refine ⟨buildSumsBase.length, execList buildSumsBase s, exitsAt_of_isStraightLine hSL hs hh,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [buildSumsBase, execList]
  · simp [buildSumsBase, execList]
  · simp [buildSumsBase, execList]
  · simp [buildSumsBase, execList, arrSlice]
  · intro addr haddr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haddr
    simp [buildSumsBase, execList, haddr.1, haddr.2]
  · intro addr haddr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haddr
    simp [buildSumsBase, execList, haddr.1, haddr.2.1, haddr.2.2.1, haddr.2.2.2]
  · intro x hx
    simp only [buildSumsBase, execList, execInstr, State.writeR, State.writeI,
      Finset.mem_insert] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | hx
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx
  · intro x hx
    simp only [buildSumsBase, execList, execInstr, State.writeR, State.writeI,
      Finset.mem_insert] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl hx

private lemma extendInner_exitsAt {m : ℕ} {prev : List ℝ} {x : ℝ}
    {prevBase newBase ix : ℕ} {xLen : ℕ} {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (h19 : s.imem 19 = prevBase) (h18 : s.imem 18 = prev.length)
    (h17 : s.imem 17 = s.imem (30 + m)) (h16 : s.imem 16 = xLen)
    (h15 : s.imem 15 = newBase) (h20 : s.imem 20 = newBase)
    (h21 : s.imem 21 = prev.length * xLen)
    (h22 : s.imem 22 = newBase + ix * prev.length)
    (h14 : s.imem 14 = ix) (h13 : s.imem 13 = 0) (h9 : s.imem 9 = 1)
    (h11 : s.imem 11 = if 0 < prev.length then 1 else 0)
    (hr1 : s.rmem 1 = x)
    (hprevBase : 30 ≤ prevBase) (hnewBase : prevBase + prev.length ≤ newBase)
    (hprev : arrSlice s.rmem prevBase 0 prev.length = prev) :
    let outStart := newBase + ix * prev.length
    let W_R : Finset ℕ := {0, 2} ∪ Finset.Ico outStart (outStart + prev.length)
    let W_I : Finset ℕ := {10, 11, 13, 22}
    ∃ t s',
      ExitsAt (whileNZ 11 extendInnerBody) s t s' ∧
      t ≤ prev.length * (extendInnerBody.length + 2) + 1 ∧
      s'.imem 22 = newBase + (ix + 1) * prev.length ∧
      (∀ r, r ∉ W_I → s'.imem r = s.imem r) ∧
      (∀ (p : ℕ) (hp : p < prev.length), s'.rmem (outStart + p) = prev[p]'hp + x) ∧
      (∀ addr ∉ W_R, s'.rmem addr = s.rmem addr) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let outStart := newBase + ix * prev.length
  let W_R : Finset ℕ := {0, 2} ∪ Finset.Ico outStart (outStart + prev.length)
  let W_I : Finset ℕ := {10, 11, 13, 22}
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    ∃ cur : ℕ, ∃ hcur_le : cur ≤ prev.length,
      im 19 = prevBase ∧ im 18 = prev.length ∧ im 17 = s.imem (30 + m) ∧
      im 16 = xLen ∧ im 15 = newBase ∧ im 20 = newBase ∧
      im 21 = prev.length * xLen ∧ im 14 = ix ∧ im 9 = 1 ∧
      im 13 = cur ∧ im 22 = outStart + cur ∧
      im 11 = (if cur < prev.length then 1 else 0) ∧
      rm 1 = x ∧
      (∀ addr ∉ W_R, rm addr = s.rmem addr) ∧
      (∀ r ∉ W_I, im r = s.imem r) ∧
      (∀ (p : ℕ) (hp : p < cur),
        rm (outStart + p) = prev[p]'(lt_of_lt_of_le hp hcur_le) + x)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ prev.length - (im 13).natAbs
  have hInv0 : Inv s.rmem s.imem := by
    refine ⟨0, Nat.zero_le _, h19, h18, h17, h16, h15, h20, h21, h14, h9, h13, ?_, h11, hr1,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun p hp ↦ by omega⟩
    simpa [outStart] using h22
  have hSL : IsStraightLine extendInnerBody := by simp [extendInnerBody, IsStraightLine]
  have hStep : ∀ st : State, st.pc = 0 → st.halted = false → Inv st.rmem st.imem →
      st.imem 11 ≠ 0 →
      ∃ tBody s',
        ExitsAt extendInnerBody { st with pc := 0, steps := st.steps + 1 } tBody s' ∧
        tBody ≤ extendInnerBody.length ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant st.rmem st.imem ∧
        s'.writtenR ⊆ st.writtenR ∪ W_R ∧
        s'.writtenI ⊆ st.writtenI ∪ W_I := by
    intro st _ hsth hInv hne
    obtain ⟨cur, hcur_le, h19s, h18s, h17s, h16s, h15s, h20s, h21s, h14s, h9s, h13s, h22s,
      h11s, hr1s, hrm_fr, him_fr, hdone⟩ := hInv
    have hcur_lt : cur < prev.length := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h11s
      exact hne h11s
    let st0 : State := { st with pc := 0, steps := st.steps + 1 }
    have hExit := exitsAt_of_isStraightLine hSL rfl hsth (s := st0)
    let st' := execList extendInnerBody st0
    have hnat10 : (prevBase + cur : ℤ).natAbs = prevBase + cur := by omega
    have hnat22 : (outStart + cur : ℤ).natAbs = outStart + cur := by omega
    have hread_prev : st.rmem (prevBase + cur) = prev[cur] := by
      have hnot : prevBase + cur ∉ W_R := by
        simp only [W_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico, not_or]
        omega
      have hget := arrSlice_getElem (rm := s.rmem) (base := prevBase) (n := prev.length) hcur_lt
      simp only [hprev] at hget
      rw [hrm_fr _ hnot, ← hget]
    have hst'_rm : ∀ addr, st'.rmem addr =
        Function.update
          (Function.update (Function.update st.rmem 2 (prev[cur])) 0 (prev[cur] + x))
          (outStart + cur) (prev[cur] + x) addr := by
      intro addr
      simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
        h19s, h13s, h22s, hr1s, hnat10, hnat22, hread_prev]
    have hst'_im : ∀ r, st'.imem r =
        if r = 11 then (if cur + 1 < prev.length then 1 else 0)
        else if r = 13 then (cur + 1 : ℤ)
        else if r = 22 then (outStart + (cur + 1) : ℤ)
        else if r = 10 then (prevBase + cur : ℤ)
        else st.imem r := by
      intro r
      by_cases hr11 : r = 11
      · subst hr11
        have hiff : ((cur : ℤ) + 1 < prev.length) ↔ (cur + 1 < prev.length) := by omega
        by_cases hlt : cur + 1 < prev.length <;>
          simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
            h13s, h9s, h18s, hiff, hlt]
      · by_cases hr13 : r = 13
        · subst hr13
          simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
            h13s, h9s]
        · by_cases hr22 : r = 22
          · subst hr22
            simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
              h22s, h9s]; ring
          · by_cases hr10 : r = 10
            · subst hr10
              simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
                h19s, h13s]
            · simp [st', st0, extendInnerBody, execList, execInstr, State.writeI, State.writeR,
                hr11, hr13, hr22, hr10]
    refine ⟨extendInnerBody.length, st', hExit, le_rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨cur + 1, hcur_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst'_im]; simp [h19s]
      · rw [hst'_im]; simp [h18s]
      · rw [hst'_im]; simp [h17s]
      · rw [hst'_im]; simp [h16s]
      · rw [hst'_im]; simp [h15s]
      · rw [hst'_im]; simp [h20s]
      · rw [hst'_im]; simp [h21s]
      · rw [hst'_im]; simp [h14s]
      · rw [hst'_im]; simp [h9s]
      · rw [hst'_im]; simp
      · rw [hst'_im]; simp
      · rw [hst'_im]; simp
      · rw [hst'_rm 1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hr1s]
      · intro addr haddr
        rw [hst'_rm addr]
        simp only [W_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Ico, not_or] at haddr
        rw [Function.update_of_ne (by omega), Function.update_of_ne haddr.1.1,
          Function.update_of_ne haddr.1.2]
        exact hrm_fr addr (by
          simp only [W_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_Ico, not_or]
          exact haddr)
      · intro r hr
        rw [hst'_im r]
        simp only [W_I, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]
        exact him_fr r (by
          simp only [W_I, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact hr)
      · intro p hp
        rw [hst'_rm (outStart + p)]
        by_cases hpc : p = cur
        · subst hpc; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact hdone p (by omega)
    · simp [variant, hst'_im, h13s]; omega
    · intro a ha
      simp only [st', st0, extendInnerBody, execList, execInstr, State.writeR, State.writeI,
        Function.update_of_ne (show (22 : ℕ) ≠ 10 by omega), h22s, hnat22,
        Finset.mem_insert] at ha
      simp only [Finset.mem_union, W_R, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      rcases ha with rfl | rfl | rfl | ha
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · exact Or.inl ha
    · intro a ha
      simp only [st', st0, extendInnerBody, execList, execInstr, State.writeR, State.writeI,
        Finset.mem_insert] at ha
      simp only [Finset.mem_union, W_I]
      rcases ha with rfl | rfl | rfl | rfl | ha
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl ha
  obtain ⟨t, s', hExit, ht, hInv', hcond', hwR, hwI⟩ :=
    whileNZ_exitsAt_of_variant 11 extendInnerBody Inv variant extendInnerBody.length
      W_R W_I hStep hs hh hInv0
  have ht_bound : t ≤ prev.length * (extendInnerBody.length + 2) + 1 := by
    simpa [variant, h13] using ht
  obtain ⟨cur, hcur_le, _, _, _, _, _, _, _, _, _, h13', h22', h11', _, hrm_fr, him_fr, hdone⟩ :=
    hInv'
  have hcur_eq : cur = prev.length := by
    by_contra hne
    have hlt : cur < prev.length := lt_of_le_of_ne hcur_le hne
    simp only [hlt, ↓reduceIte] at h11'
    rw [h11'] at hcond'
    omega
  subst hcur_eq
  refine ⟨t, s', hExit, ht_bound, ?_, him_fr, hdone, hrm_fr, hwR, hwI⟩
  rw [h22']
  dsimp only [outStart]
  push_cast
  ring

private lemma not_mem_extendStep_W_R {prevBase prevLen newBase ix p : ℕ}
    (hprevBase : 30 ≤ prevBase) (hnewBase : prevBase + prevLen ≤ newBase)
    (hp : p < ix * prevLen) :
    newBase + p ∉ ({0, 2} ∪ Finset.Ico (newBase + ix * prevLen)
      (newBase + ix * prevLen + prevLen) : Finset ℕ) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
  omega

private lemma extendOuterStep_exitsAt {m : ℕ} {prev : List ℝ} {xs : List ℝ}
    {prevBase newBase ix xBase : ℕ} {st : State}
    (hst : st.pc = 0) (hsth : st.halted = false) (hix_lt : ix < xs.length)
    (h19s : st.imem 19 = prevBase) (h18s : st.imem 18 = prev.length)
    (h17s : st.imem 17 = xBase) (h16s : st.imem 16 = xs.length)
    (h15s : st.imem 15 = newBase) (h20s : st.imem 20 = newBase)
    (h21s : st.imem 21 = prev.length * xs.length) (h9s : st.imem 9 = 1)
    (h14s : st.imem 14 = ix) (h22s : st.imem 22 = newBase + ix * prev.length)
    (h30m : st.imem (30 + m) = xBase)
    (hprevBase : 30 ≤ prevBase) (hnewBase : prevBase + prev.length ≤ newBase)
    (hxBase : 30 ≤ xBase) (hxDisj : xBase + xs.length ≤ newBase)
    (hprev : arrSlice st.rmem prevBase 0 prev.length = prev)
    (hread_x : st.rmem (xBase + ix) = xs[ix])
    (hdone : arrSlice st.rmem newBase 0 (ix * prev.length) =
      ((xs.take ix).flatMap fun x ↦ prev.map fun p ↦ p + x)) :
    let outLen := prev.length * xs.length
    let W_R : Finset ℕ := {0, 1, 2} ∪ Finset.Ico newBase (newBase + outLen)
    let W_I : Finset ℕ := Finset.Icc 9 22
    let stepBound : ℕ := 4 + (prev.length * (extendInnerBody.length + 2) + 1) + 2
    ∃ tBody s',
      ExitsAt extendOuterBody st tBody s' ∧
      tBody ≤ stepBound ∧
      s'.imem 14 = ix + 1 ∧
      s'.imem 22 = newBase + (ix + 1) * prev.length ∧
      s'.imem 12 = (if ix + 1 < xs.length then 1 else 0) ∧
      (∀ addr ∉ ({0, 1, 2} ∪ Finset.Ico (newBase + ix * prev.length)
        (newBase + ix * prev.length + prev.length) : Finset ℕ), s'.rmem addr = st.rmem addr) ∧
      (∀ r ∉ ({10, 11, 12, 13, 14, 22} : Finset ℕ), s'.imem r = st.imem r) ∧
      arrSlice s'.rmem newBase 0 ((ix + 1) * prev.length) =
        ((xs.take (ix + 1)).flatMap fun x ↦ prev.map fun p ↦ p + x) ∧
      s'.writtenR ⊆ st.writtenR ∪ W_R ∧
      s'.writtenI ⊆ st.writtenI ∪ W_I := by
  let outLen := prev.length * xs.length
  let W_R : Finset ℕ := {0, 1, 2} ∪ Finset.Ico newBase (newBase + outLen)
  let W_I : Finset ℕ := Finset.Icc 9 22
  let stepBound : ℕ := 4 + (prev.length * (extendInnerBody.length + 2) + 1) + 2
  let pLoad : List Instr := [.iAdd 10 17 14, .rLoad 1 10, .iConst 13 0, .iLt 11 13 18]
  let pInc : List Instr := [.iAdd 14 14 9, .iLt 12 14 16]
  have hSL_load : IsStraightLine pLoad := by simp [pLoad, IsStraightLine]
  have hExit_load := exitsAt_of_isStraightLine hSL_load hst hsth
  let st1 := execList pLoad st
  have h17_nat : (xBase + (ix : ℤ)).natAbs = xBase + ix := by omega
  have hst1_rm : st1.rmem = Function.update st.rmem 1 xs[ix] := by
    ext addr
    simp [st1, pLoad, execList, execInstr, State.writeR, State.writeI,
      h17s, h14s, h17_nat, hread_x]
  have hst1_im : ∀ r, st1.imem r =
      if r = 11 then (if 0 < prev.length then 1 else 0)
      else if r = 13 then 0
      else if r = 10 then (xBase + ix : ℤ)
      else st.imem r := by
    intro r
    by_cases hr11 : r = 11
    · subst hr11
      simp [st1, pLoad, execList, execInstr, State.writeR, State.writeI, h18s]
    · by_cases hr13 : r = 13
      · subst hr13
        simp [st1, pLoad, execList, execInstr, State.writeR, State.writeI]
      · by_cases hr10 : r = 10
        · subst hr10
          simp [st1, pLoad, execList, execInstr, State.writeR, State.writeI, h17s, h14s]
        · simp [st1, pLoad, execList, execInstr, State.writeR, State.writeI, hr11, hr13, hr10]
  have hst1_prev : arrSlice st1.rmem prevBase 0 prev.length = prev := by
    conv_rhs => rw [← hprev]
    apply arrSlice_eq_of_eq
    intro p hp1 hp2
    have hne1 : prevBase + p ≠ 1 := by omega
    rw [hst1_rm, Function.update_of_ne hne1]
  have h30m_eq : st1.imem (30 + m) = xBase := by
    simp only [hst1_im, show 30 + m ≠ 11 by omega, show 30 + m ≠ 13 by omega,
      show 30 + m ≠ 10 by omega, ↓reduceIte, h30m]
  obtain ⟨tIn, st2, hExit_in, htIn, h22_in, him_in, hslice_in, hrm_in, hwR_in, hwI_in⟩ :=
    extendInner_exitsAt (m := m) (prev := prev) (x := xs[ix])
      (prevBase := prevBase) (newBase := newBase) (ix := ix) (xLen := xs.length)
      (s := { st1 with pc := 0 }) rfl hsth
      (by rw [hst1_im]; simp [h19s]) (by rw [hst1_im]; simp [h18s])
      (by rw [hst1_im]; simp [h17s, h30m_eq])
      (by rw [hst1_im]; simp [h16s]) (by rw [hst1_im]; simp [h15s])
      (by rw [hst1_im]; simp [h20s])
      (by rw [hst1_im]; simp [h21s])
      (by rw [hst1_im]; simp [h22s]) (by rw [hst1_im]; simp [h14s])
      (by rw [hst1_im]; simp) (by rw [hst1_im]; simp [h9s])
      (by rw [hst1_im]; simp) (by rw [hst1_rm]; simp) hprevBase hnewBase hst1_prev
  have hSL_inc : IsStraightLine pInc := by simp [pInc, IsStraightLine]
  have hExit_inc := exitsAt_of_isStraightLine hSL_inc rfl hExit_in.2.2.2 (s := { st2 with pc := 0 })
  let st3 := execList pInc { st2 with pc := 0 }
  have hExit_full := seq_exitsAt hst hExit_load (seq_exitsAt rfl hExit_in hExit_inc)
  have h14_st2 : st2.imem 14 = ix := by rw [him_in _ (by simp), hst1_im]; simp [h14s]
  have h9_st2 : st2.imem 9 = 1 := by rw [him_in _ (by simp), hst1_im]; simp [h9s]
  have h16_st2 : st2.imem 16 = xs.length := by rw [him_in _ (by simp), hst1_im]; simp [h16s]
  have hst3_im : ∀ r, st3.imem r =
      if r = 12 then (if ix + 1 < xs.length then 1 else 0)
      else if r = 14 then (ix + 1 : ℤ)
      else st2.imem r := by
    intro r
    by_cases hr12 : r = 12
    · subst hr12
      have hiff : ((ix : ℤ) + 1 < xs.length) ↔ (ix + 1 < xs.length) := by omega
      by_cases hlt : ix + 1 < xs.length <;>
        simp [st3, pInc, execList, execInstr, State.writeI, h14_st2, h9_st2, h16_st2, hiff, hlt]
    · by_cases hr14 : r = 14
      · subst hr14
        simp [st3, pInc, execList, execInstr, State.writeI, h14_st2, h9_st2]
      · simp [st3, pInc, execList, execInstr, State.writeI, hr12, hr14]
  have hst3_rm : st3.rmem = st2.rmem := by simp [st3, pInc, execList]
  have hW_R_sub : ({0, 2} ∪ Finset.Ico (newBase + ix * prev.length)
      (newBase + ix * prev.length + prev.length) : Finset ℕ) ⊆ W_R := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at ha
    simp only [W_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
    rcases ha with (rfl | rfl) | ⟨ha1, ha2⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr rfl))
    · refine Or.inr ⟨by omega, ?_⟩
      dsimp only [outLen]
      have hmul : (ix + 1) * prev.length ≤ xs.length * prev.length :=
        Nat.mul_le_mul_right _ hix_lt
      have hmul2 : ix * prev.length + prev.length = (ix + 1) * prev.length := by ring
      have hmul3 : prev.length * xs.length = xs.length * prev.length := Nat.mul_comm _ _
      omega
  have hW_I_sub : ({10, 11, 13, 22} : Finset ℕ) ⊆ W_I := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [W_I, Finset.mem_Icc]
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  refine ⟨pLoad.length + (tIn + pInc.length), { st3 with pc := extendOuterBody.length },
    hExit_full, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pLoad, pInc, List.length_cons, List.length_nil]; omega
  · simp [hst3_im]
  · simp [hst3_im, h22_in]
  · simp [hst3_im]
  · intro addr haddr
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
      not_or] at haddr
    have hnot2 : addr ∉ ({0, 2} ∪ Finset.Ico (newBase + ix * prev.length)
        (newBase + ix * prev.length + prev.length) : Finset ℕ) := by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico,
        not_or]
      exact ⟨⟨haddr.1.1, haddr.1.2.2⟩, haddr.2⟩
    rw [hst3_rm, hrm_in addr hnot2, hst1_rm, Function.update_of_ne haddr.1.2.1]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [hst3_im, hr.2.2.1, hr.2.2.2.2.1, ↓reduceIte]
    rw [him_in r (by simp [hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.2])]
    simp only [hst1_im, hr.1, hr.2.1, hr.2.2.2.1, ↓reduceIte]
  · rw [hst3_rm]
    have hmul_eq : (ix + 1) * prev.length = ix * prev.length + prev.length := by ring
    rw [hmul_eq, arrSlice_append _ _ (Nat.zero_le _) (Nat.le_add_right _ _)]
    have hfirst : arrSlice st2.rmem newBase 0 (ix * prev.length) =
        ((xs.take ix).flatMap fun x ↦ prev.map fun p ↦ p + x) := by
      rw [← hdone]
      apply arrSlice_eq_of_eq
      intro p hp1 hp2
      have hnot_in := not_mem_extendStep_W_R hprevBase hnewBase hp2
      have hne1 : newBase + p ≠ 1 := by omega
      rw [hrm_in _ hnot_in, hst1_rm, Function.update_of_ne hne1]
    have hsecond : arrSlice st2.rmem newBase (ix * prev.length)
        (ix * prev.length + prev.length) = prev.map fun p ↦ p + xs[ix] := by
      apply List.ext_getElem
      · simp [arrSlice]
      · intro j hj1 hj2
        simp only [arrSlice] at hj1 ⊢
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left] at hj1
        simp only [List.getElem_map, List.getElem_range]
        have hidx : newBase + (ix * prev.length + j) = (newBase + ix * prev.length) + j := by ring
        rw [hidx, hslice_in j hj1]
    rw [hfirst, hsecond, List.take_succ_eq_append_getElem hix_lt, List.flatMap_append,
      List.flatMap_singleton]
  · intro a ha
    have ha2 : a ∈ st2.writtenR := by
      simpa [st3, pInc, execList, execInstr, State.writeI] using ha
    rcases Finset.mem_union.mp (hwR_in ha2) with h1 | h2
    · simp only [st1, pLoad, execList, execInstr, State.writeR, State.writeI,
        Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (hW_R_sub h2)
  · intro a ha
    simp only [st3, pInc, execList, execInstr, State.writeI, Finset.mem_insert] at ha
    rcases ha with rfl | rfl | ha2
    · exact Finset.mem_union_right _ (by decide)
    · exact Finset.mem_union_right _ (by decide)
    · rcases Finset.mem_union.mp (hwI_in ha2) with h1 | hsub
      · simp only [st1, pLoad, execList, execInstr, State.writeR, State.writeI,
          Finset.mem_insert] at h1
        rcases h1 with rfl | rfl | rfl | h1
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_right _ (by decide)
        · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (hW_I_sub hsub)

private lemma extendSumsetBody_exitsAt {kTotal m : ℕ} {prev : List ℝ} {xs : List ℝ}
    {prevBase newBase : ℕ} {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (h20 : s.imem 20 = prevBase) (h21 : s.imem 21 = prev.length)
    (h22 : s.imem 22 = newBase)
    (hxLen : s.imem (30 + kTotal + m) = xs.length)
    (hxBase : 30 ≤ s.imem (30 + m))
    (hxDisj : s.imem (30 + m) + xs.length ≤ newBase)
    (hprevBase : 30 ≤ prevBase) (hnewBase : prevBase + prev.length ≤ newBase)
    (hprev : arrSlice s.rmem prevBase 0 prev.length = prev)
    (hxs : arrSlice s.rmem (s.imem (30 + m)).natAbs 0 xs.length = xs) :
    let outLen := prev.length * xs.length
    let W_R : Finset ℕ := {0, 1, 2} ∪ Finset.Ico newBase (newBase + outLen)
    let W_I : Finset ℕ := Finset.Icc 9 22
    ∃ t s',
      ExitsAt (extendSumsetBody kTotal m) s t s' ∧
      s'.imem 20 = newBase ∧
      s'.imem 21 = outLen ∧
      s'.imem 22 = newBase + outLen ∧
      arrSlice s'.rmem newBase 0 outLen = (xs.flatMap fun x ↦ prev.map fun p ↦ p + x) ∧
      (∀ addr ∉ W_R, s'.rmem addr = s.rmem addr) ∧
      (∀ addr ∉ W_I, s'.imem addr = s.imem addr) ∧
      s'.writtenR ⊆ s.writtenR ∪ W_R ∧
      s'.writtenI ⊆ s.writtenI ∪ W_I := by
  let outLen := prev.length * xs.length
  let W_R : Finset ℕ := {0, 1, 2} ∪ Finset.Ico newBase (newBase + outLen)
  let W_I : Finset ℕ := Finset.Icc 9 22
  have hSL_init : IsStraightLine (extendInit kTotal m) := by simp [extendInit, IsStraightLine]
  have hExit_init := exitsAt_of_isStraightLine hSL_init hs hh
  let s1 := execList (extendInit kTotal m) s
  have hs1_rm : s1.rmem = s.rmem := by simp [s1, extendInit, execList]
  have hs1_im : ∀ r, s1.imem r =
      if r = 12 then (if 0 < xs.length then 1 else 0)
      else if r = 9 then 1
      else if r = 14 then 0
      else if r = 21 then (outLen : ℤ)
      else if r = 20 then (newBase : ℤ)
      else if r = 15 then (newBase : ℤ)
      else if r = 16 then (xs.length : ℤ)
      else if r = 17 then s.imem (30 + m)
      else if r = 18 then (prev.length : ℤ)
      else if r = 19 then (prevBase : ℤ)
      else s.imem r := by
    intro r
    have hne1 : 30 + m ≠ 19 := by omega
    have hne2 : 30 + m ≠ 18 := by omega
    have hne3 : 30 + kTotal + m ≠ 19 := by omega
    have hne4 : 30 + kTotal + m ≠ 18 := by omega
    have hne5 : 30 + kTotal + m ≠ 17 := by omega
    dsimp only [s1, extendInit, execList, execInstr, State.writeI]
    by_cases hr12 : r = 12
    · subst hr12; simp [hne3, hne4, hne5, hxLen]
    · by_cases hr9 : r = 9
      · subst hr9; simp
      · by_cases hr14 : r = 14
        · subst hr14; simp
        · by_cases hr21 : r = 21
          · subst hr21; simp [hne1, hne2, hne3, hne4, hne5, h21, hxLen, outLen]
          · by_cases hr20 : r = 20
            · subst hr20; simp [h22]
            · by_cases hr15 : r = 15
              · subst hr15; simp [h22]
              · by_cases hr16 : r = 16
                · subst hr16; simp [hne3, hne4, hne5, hxLen]
                · by_cases hr17 : r = 17
                  · subst hr17; simp [hne1, hne2]
                  · by_cases hr18 : r = 18
                    · subst hr18; simp [h21]
                    · by_cases hr19 : r = 19
                      · subst hr19; simp [h20]
                      · simp [hr12, hr9, hr14, hr21, hr20, hr15, hr16, hr17, hr18, hr19]
  have hs1_im_out : ∀ r, r ∉ W_I → s1.imem r = s.imem r := by
    intro r hr
    simp only [W_I, Finset.mem_Icc, not_and, not_le] at hr
    rw [hs1_im]
    simp only [show r ≠ 12 by omega, show r ≠ 9 by omega, show r ≠ 14 by omega,
      show r ≠ 21 by omega, show r ≠ 20 by omega, show r ≠ 15 by omega,
      show r ≠ 16 by omega, show r ≠ 17 by omega, show r ≠ 18 by omega,
      show r ≠ 19 by omega, ↓reduceIte]
  have hs1_wR : s1.writtenR = s.writtenR := by simp [s1, extendInit, execList]
  have hs1_wI : s1.writtenI ⊆ s.writtenI ∪ W_I := by
    intro a ha
    simp only [s1, extendInit, execList, execInstr, State.writeI, Finset.mem_insert] at ha
    simp only [Finset.mem_union, W_I, Finset.mem_Icc]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ha <;>
      first | exact Or.inr (by omega) | exact Or.inl ha
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    ∃ ix : ℕ, ix ≤ xs.length ∧
      im 19 = prevBase ∧ im 18 = prev.length ∧
      im 17 = s.imem (30 + m) ∧ im 16 = xs.length ∧
      im 15 = newBase ∧ im 20 = newBase ∧
      im 21 = outLen ∧ im 9 = 1 ∧
      im 14 = ix ∧ im 22 = newBase + ix * prev.length ∧
      im 12 = (if ix < xs.length then 1 else 0) ∧
      (∀ addr ∉ W_R, rm addr = s.rmem addr) ∧
      (∀ r ∉ W_I, im r = s.imem r) ∧
      arrSlice rm newBase 0 (ix * prev.length) =
        ((xs.take ix).flatMap fun x ↦ prev.map fun p ↦ p + x)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ xs.length - (im 14).natAbs
  have hInv1 : Inv s1.rmem s1.imem := by
    refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun addr _ ↦ by rw [hs1_rm], hs1_im_out, by simp⟩
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp
    · rw [hs1_im]; simp [h22]
    · rw [hs1_im]; simp
  let stepBound : ℕ := 4 + (prev.length * (extendInnerBody.length + 2) + 1) + 2
  have hStep : ∀ st : State, st.pc = 0 → st.halted = false → Inv st.rmem st.imem →
      st.imem 12 ≠ 0 →
      ∃ tBody s',
        ExitsAt extendOuterBody { st with pc := 0, steps := st.steps + 1 } tBody s' ∧
        tBody ≤ stepBound ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant st.rmem st.imem ∧
        s'.writtenR ⊆ st.writtenR ∪ W_R ∧
        s'.writtenI ⊆ st.writtenI ∪ W_I := by
    intro st _ hsth hInv hne
    obtain ⟨ix, hix_le, h19s, h18s, h17s, h16s, h15s, h20s, h21s, h9s, h14s, h22s, h12s,
      hrm_fr, him_fr, hdone⟩ := hInv
    have hix_lt : ix < xs.length := by
      by_contra hge
      simp only [hge, ↓reduceIte] at h12s
      exact hne h12s
    let xBase := (s.imem (30 + m)).natAbs
    have hxBase_eq : (xBase : ℤ) = s.imem (30 + m) := by omega
    have hprev_st : arrSlice st.rmem prevBase 0 prev.length = prev := by
      conv_rhs => rw [← hprev]
      apply arrSlice_eq_of_eq
      intro p _ hp2
      exact hrm_fr _ (by simp [W_R]; omega)
    have hread_x : st.rmem (xBase + ix) = xs[ix] := by
      have hnot : xBase + ix ∉ W_R := by simp [W_R]; omega
      have hget := arrSlice_getElem (rm := s.rmem) (base := xBase) (n := xs.length) hix_lt
      simp only [xBase, hxs] at hget
      rw [hrm_fr _ hnot, ← hget]
    let st0 : State := { st with pc := 0, steps := st.steps + 1 }
    have h30m_st0 : st0.imem (30 + m) = (xBase : ℤ) := by
      rw [show st0.imem (30 + m) = st.imem (30 + m) from rfl,
        him_fr (30 + m) (by simp [W_I]; omega), hxBase_eq]
    obtain ⟨tBody, st', hExit, htBody, h14', h22', h12', hrm', him', hdone', hwR', hwI'⟩ :=
      extendOuterStep_exitsAt (m := m) (prev := prev) (xs := xs) (prevBase := prevBase)
        (newBase := newBase) (ix := ix) (xBase := xBase) rfl hsth hix_lt h19s h18s
        (by rw [h17s, hxBase_eq]) h16s h15s h20s h21s h9s h14s h22s h30m_st0 hprevBase hnewBase
        (by omega) (by omega) hprev_st hread_x hdone (st := st0)
    have him_sub : ({10, 11, 12, 13, 14, 22} : Finset ℕ) ⊆ W_I := by decide
    have hrm_sub : ({0, 1, 2} ∪ Finset.Ico (newBase + ix * prev.length)
        (newBase + ix * prev.length + prev.length) : Finset ℕ) ⊆ W_R := by
      intro a ha
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at ha
      simp only [W_R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      rcases ha with (rfl | rfl | rfl) | ⟨h1, h2⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · refine Or.inr ⟨by omega, ?_⟩
        dsimp only [outLen]
        have hmul : (ix + 1) * prev.length ≤ xs.length * prev.length :=
          Nat.mul_le_mul_right _ hix_lt
        have hmul2 : ix * prev.length + prev.length = (ix + 1) * prev.length := by ring
        have hmul3 : prev.length * xs.length = xs.length * prev.length := Nat.mul_comm _ _
        omega
    refine ⟨tBody, st', hExit, htBody, ⟨ix + 1, hix_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      h14', h22', h12', ?_, ?_, hdone'⟩, ?_, hwR', hwI'⟩
    · rw [him' 19 (by decide), h19s]
    · rw [him' 18 (by decide), h18s]
    · rw [him' 17 (by decide), h17s]
    · rw [him' 16 (by decide), h16s]
    · rw [him' 15 (by decide), h15s]
    · rw [him' 20 (by decide), h20s]
    · rw [him' 21 (by decide), h21s]
    · rw [him' 9 (by decide), h9s]
    · intro addr haddr
      rw [hrm' addr (fun h ↦ haddr (hrm_sub h)), hrm_fr addr haddr]
    · intro r hr
      rw [him' r (fun h ↦ hr (him_sub h)), him_fr r hr]
    · simp only [variant, h14', h14s]; omega
  obtain ⟨tL, s2, hExit_loop, _, hInv2, hcond2, hwR2, hwI2⟩ :=
    whileNZ_exitsAt_of_variant 12 extendOuterBody Inv variant stepBound
      W_R W_I hStep (s := { s1 with pc := 0 }) rfl hExit_init.2.2.2 hInv1
  obtain ⟨ix, hix_le, _, _, _, _, _, h20_2, h21_2, _, h14_2, h22_2, h12_2,
    hrm_fr2, him_fr2, hdone2⟩ := hInv2
  have hix_eq : ix = xs.length := by
    by_contra hne
    have hlt : ix < xs.length := lt_of_le_of_ne hix_le hne
    simp only [hlt, ↓reduceIte] at h12_2
    rw [h12_2] at hcond2
    omega
  subst hix_eq
  refine ⟨(extendInit kTotal m).length + tL, { s2 with pc := (extendSumsetBody kTotal m).length },
    seq_exitsAt hs hExit_init hExit_loop, h20_2, ?_, ?_, ?_, hrm_fr2, him_fr2, ?_, ?_⟩
  · exact h21_2
  · rw [h22_2]; push_cast; simp [mul_comm]
  · simpa [outLen, mul_comm] using hdone2
  · change s2.writtenR ⊆ s1.writtenR ∪ W_R at hwR2
    rw [hs1_wR] at hwR2; exact hwR2
  · change s2.writtenI ⊆ s1.writtenI ∪ W_I at hwI2
    exact hwI2.trans (Finset.union_subset hs1_wI Finset.subset_union_right)

private lemma buildSumsBody_exitsAt (kTotal : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ kTotal) (ls : Fin kTotal → List ℝ) {s : State},
      s.pc = 0 → s.halted = false →
      30 ≤ s.imem 22 →
      (∀ j : Fin kTotal,
        30 ≤ s.imem (30 + j.1) ∧
        s.imem (30 + kTotal + j.1) = ((ls j).length : ℤ) ∧
        s.imem (30 + j.1) + s.imem (30 + kTotal + j.1) ≤ s.imem 22 ∧
        arrSlice s.rmem (s.imem (30 + j.1)).natAbs 0 (ls j).length = ls j) →
      let free0 := (s.imem 22).natAbs
      let res := listKFoldSums m fun j : Fin m ↦ ls ⟨j.1, by omega⟩
      let W_I : Finset ℕ := Finset.Icc 9 22
      ∃ t s',
        ExitsAt (buildSumsBody kTotal m) s t s' ∧
        30 ≤ s'.imem 20 ∧
        s'.imem 20 + s'.imem 21 ≤ s'.imem 22 ∧
        s'.imem 22 = s'.imem 20 + s'.imem 21 ∧
        s.imem 22 ≤ s'.imem 20 ∧
        s'.imem 21 = (res.length : ℤ) ∧
        arrSlice s'.rmem (s'.imem 20).natAbs 0 res.length = res ∧
        (∀ addr, 30 ≤ addr → addr < free0 → s'.rmem addr = s.rmem addr) ∧
        (∀ addr ∉ W_I, s'.imem addr = s.imem addr)
  | 0, hm, ls, s, hs, hh, hfree, _ => by
      obtain ⟨t, s', hExit, h20, h21, h22, hslice, hrm_fr, him_fr, _, _⟩ :=
        buildSumsBase_exitsAt hs hh hfree
      refine ⟨t, s', hExit, by omega, by omega, by omega, by omega, by simpa [listKFoldSums],
        ?_, ?_, ?_⟩
      · simpa [listKFoldSums, h20] using hslice
      · intro addr h30 hlt
        apply hrm_fr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega
      · intro addr haddr
        apply him_fr
        simp only [Finset.mem_Icc, not_and, not_le] at haddr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        omega
  | m + 1, hm, ls, s, hs, hh, hfree, hls => by
      obtain ⟨t1, s1, hExit1, h20_1, h2021_1, h22_1, hfree_1, h21_1, hslice_1, hrm_1, him_1⟩ :=
        buildSumsBody_exitsAt kTotal m (Nat.le_of_succ_le hm) ls hs hh hfree hls
      let prev := listKFoldSums m fun j : Fin m ↦ ls ⟨j.1, by omega⟩
      let prevBase := (s1.imem 20).natAbs
      let newBase := (s1.imem 22).natAbs
      have hmBase_not : 30 + m ∉ Finset.Icc 9 22 := by simp; omega
      have hmLen_not : 30 + kTotal + m ∉ Finset.Icc 9 22 := by simp; omega
      have hm_spec := hls ⟨m, hm⟩
      dsimp only at hm_spec
      have hxLen : s1.imem (30 + kTotal + m) = ((ls ⟨m, hm⟩).length : ℤ) := by
        rw [him_1 _ hmLen_not]; exact hm_spec.2.1
      have hxBase_val : s1.imem (30 + m) = s.imem (30 + m) := him_1 _ hmBase_not
      have hxs : arrSlice s1.rmem (s1.imem (30 + m)).natAbs 0 (ls ⟨m, hm⟩).length =
          ls ⟨m, hm⟩ := by
        conv_lhs => rw [hxBase_val]
        conv_rhs => rw [← hm_spec.2.2.2]
        apply arrSlice_eq_of_eq
        intro p hp1 hp2
        apply hrm_1
        · omega
        · omega
      have hprev_eq : s1.imem 21 = prev.length := h21_1
      have h20_eq : s1.imem 20 = prevBase := by omega
      have h22_eq : s1.imem 22 = newBase := by omega
      obtain ⟨t2, s2, hExit2, h20_2, h21_2, h22_2, hslice_2, hrm_2, him_2, _, _⟩ :=
        extendSumsetBody_exitsAt (kTotal := kTotal) (m := m) (prev := prev) (xs := ls ⟨m, hm⟩)
          (prevBase := prevBase) (newBase := newBase) (s := { s1 with pc := 0 })
          rfl hExit1.2.2.2 h20_eq hprev_eq h22_eq hxLen (by rw [hxBase_val]; exact hm_spec.1)
          (by rw [hxBase_val]; omega) (by omega) (by omega) hslice_1 hxs
      have hres_eq : (listKFoldSums (m + 1) fun j : Fin (m + 1) ↦ ls ⟨j.1, by omega⟩) =
          ((ls ⟨m, hm⟩).flatMap fun x ↦ prev.map fun p ↦ p + x) := by
        rfl
      refine ⟨t1 + t2, { s2 with pc := (buildSumsBody kTotal (m + 1)).length },
        seq_exitsAt hs hExit1 hExit2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change 30 ≤ s2.imem 20; rw [h20_2]; omega
      · change s2.imem 20 + s2.imem 21 ≤ s2.imem 22; rw [h20_2, h21_2, h22_2]
      · change s2.imem 22 = s2.imem 20 + s2.imem 21; rw [h20_2, h21_2, h22_2]
      · change s.imem 22 ≤ s2.imem 20; rw [h20_2]; omega
      · change s2.imem 21 = _; rw [h21_2, hres_eq]
        simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
      · change arrSlice s2.rmem (s2.imem 20).natAbs 0 _ = _
        rw [h20_2, hres_eq]
        have hlen_eq : ((ls ⟨m, hm⟩).flatMap fun x ↦ prev.map fun p ↦ p + x).length =
            prev.length * (ls ⟨m, hm⟩).length := by
          simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
        rw [hlen_eq, Int.natAbs_natCast]
        exact hslice_2
      · intro addr h30 hlt
        change s2.rmem addr = s.rmem addr
        have hnot2 : addr ∉ ({0, 1, 2} ∪ Finset.Ico newBase
            (newBase + prev.length * (ls ⟨m, hm⟩).length) : Finset ℕ) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_Ico, not_or]
          omega
        rw [hrm_2 addr hnot2]
        exact hrm_1 addr h30 hlt
      · intro addr haddr
        change s2.imem addr = s.imem addr
        rw [him_2 addr haddr, him_1 addr haddr]

theorem recomputeAndSortBody_exitsAt {k : ℕ} (ls : Fin k → List ℝ) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false)
    (hfree : 30 ≤ s.imem 22)
    (hls_sort : ∀ m : Fin k, (ls m).Pairwise (· ≤ ·))
    (hls : ∀ m : Fin k,
      30 ≤ s.imem (30 + m.1) ∧
      s.imem (30 + k + m.1) = ((ls m).length : ℤ) ∧
      s.imem (30 + m.1) + s.imem (30 + k + m.1) ≤ s.imem 22 ∧
      arrSlice s.rmem (s.imem (30 + m.1)).natAbs 0 (ls m).length = ls m) :
    ∃ t s',
      ExitsAt (recomputeAndSortBody k) s t s' ∧
      naiveValid k ls s'.rmem s'.imem := by
  obtain ⟨t1, s1, hExit1, h30_1, hle_1, h22_1, _, h21_1, hslice_1, hrm_1, him_1⟩ :=
    buildSumsBody_exitsAt k k le_rfl ls hs hh hfree hls
  have hres_eq : (listKFoldSums k fun j : Fin k ↦ ls ⟨j.1, by omega⟩) = listKFoldSums k ls := rfl
  rw [hres_eq] at h21_1 hslice_1
  let sumBase := (s1.imem 20).natAbs
  let sumLen := (listKFoldSums k ls).length
  let tmpBase := (s1.imem 22).natAbs
  let pPrep : List Instr := [.iMov 0 21, .iMov 1 20, .iMov 2 22]
  have hSL_prep : IsStraightLine pPrep := by simp [pPrep, IsStraightLine]
  have hExit_prep := exitsAt_of_isStraightLine hSL_prep rfl hExit1.2.2.2 (s := { s1 with pc := 0 })
  let s2 := execList pPrep { s1 with pc := 0 }
  have hs2_im : ∀ r, s2.imem r =
      if r = 0 then (sumLen : ℤ)
      else if r = 1 then (sumBase : ℤ)
      else if r = 2 then (tmpBase : ℤ)
      else s1.imem r := by
    intro r
    by_cases hr0 : r = 0
    · subst hr0; simp [s2, pPrep, execList, execInstr, State.writeI, h21_1]; rfl
    · by_cases hr1 : r = 1
      · subst hr1; simp [s2, pPrep, execList, execInstr, State.writeI]; omega
      · by_cases hr2 : r = 2
        · subst hr2; simp [s2, pPrep, execList, execInstr, State.writeI]; omega
        · simp [s2, pPrep, execList, execInstr, State.writeI, hr0, hr1, hr2]
  have hs2_rm : s2.rmem = s1.rmem := by simp [s2, pPrep, execList]
  have hdisj : sumBase + sumLen ≤ tmpBase ∨ tmpBase + sumLen ≤ sumBase := Or.inl (by omega)
  obtain ⟨tSort, s3, hExit_sort, _, hsort_3, _, hperm_3, hrm_3, him_3, _, _⟩ :=
    mergeSortBody_exitsAt (n := sumLen) (arrBase := sumBase) (tmpBase := tmpBase)
      (by omega) (by omega) hdisj (st := { s2 with pc := 0 }) rfl hExit_prep.2.2.2
      (by simp [hs2_im]) (by simp [hs2_im]) (by simp [hs2_im])
  let pBump : List Instr := [.iAdd 22 22 21]
  have hSL_bump : IsStraightLine pBump := by simp [pBump, IsStraightLine]
  have hExit_bump := exitsAt_of_isStraightLine hSL_bump rfl hExit_sort.2.2.2
    (s := { s3 with pc := 0 })
  let s4 := execList pBump { s3 with pc := 0 }
  have hExit_sort_bump := seq_exitsAt rfl hExit_sort hExit_bump
  have hExit_sortFull := seq_exitsAt rfl hExit_prep hExit_sort_bump
  have hExit_full := seq_exitsAt hs hExit1 hExit_sortFull
  have hExit_body : ExitsAt (recomputeAndSortBody k) s
      (t1 + (pPrep.length + (tSort + pBump.length)))
      { s4 with pc := (recomputeAndSortBody k).length } := by
    dsimp only [recomputeAndSortBody, sortSumsetBody]
    exact hExit_full
  have h20_3 : s3.imem 20 = sumBase := by
    rw [him_3 20 (by simp), hs2_im]; simp; omega
  have h21_3 : s3.imem 21 = sumLen := by
    rw [him_3 21 (by simp), hs2_im]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
    exact h21_1
  have h22_3 : s3.imem 22 = tmpBase := by
    rw [him_3 22 (by simp), hs2_im]; simp; omega
  have hs4_rm : s4.rmem = s3.rmem := by simp [s4, pBump, execList]
  have hs4_im : ∀ r, s4.imem r = if r = 22 then (tmpBase + sumLen : ℤ) else s3.imem r := by
    intro r
    simp [s4, pBump, execList, execInstr, State.writeI, Function.update_apply, h22_3, h21_3]
  refine ⟨t1 + (pPrep.length + (tSort + pBump.length)),
    { s4 with pc := (recomputeAndSortBody k).length }, hExit_body, ?_⟩
  refine ⟨hls_sort, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 30 ≤ s4.imem 22; simp [hs4_im]; omega
  · change 30 ≤ s4.imem 20; simp [hs4_im, h20_3]; omega
  · change 0 ≤ s4.imem 21; simp [hs4_im, h21_3]
  · change s4.imem 20 + s4.imem 21 ≤ s4.imem 22; simp [hs4_im, h20_3, h21_3]; omega
  · change s4.imem 21 = (sumLen : ℤ); simp [hs4_im, h21_3]
  · change (arrSlice s4.rmem (s4.imem 20).natAbs 0 (s4.imem 21).natAbs).Pairwise (· ≤ ·)
    simp only [hs4_rm, hs4_im, show (20 : ℕ) ≠ 22 by omega, ↓reduceIte,
      show (21 : ℕ) ≠ 22 by omega, h20_3, h21_3, Int.natAbs_natCast]
    exact hsort_3
  · change (arrSlice s4.rmem (s4.imem 20).natAbs 0 (s4.imem 21).natAbs).Perm (listKFoldSums k ls)
    simp only [hs4_rm, hs4_im, show (20 : ℕ) ≠ 22 by omega, ↓reduceIte,
      show (21 : ℕ) ≠ 22 by omega, h20_3, h21_3, Int.natAbs_natCast]
    have hperm_eq : arrSlice s2.rmem sumBase 0 sumLen = listKFoldSums k ls := by
      rw [hs2_rm]; exact hslice_1
    rw [← hperm_eq]
    exact hperm_3
  · intro m
    have hm1 : 30 + m.1 ∉ Finset.Icc 9 22 := by simp; omega
    have hm2 : 30 + k + m.1 ∉ Finset.Icc 9 22 := by simp; omega
    have hm1_3 : 30 + m.1 ∉ Finset.Icc 3 17 := by simp; omega
    have hm2_3 : 30 + k + m.1 ∉ Finset.Icc 3 17 := by simp; omega
    have hm_orig := hls m
    have him1_val : s4.imem (30 + m.1) = s.imem (30 + m.1) := by
      simp only [hs4_im, show 30 + m.1 ≠ 22 by omega, ↓reduceIte]
      rw [him_3 _ hm1_3, hs2_im]
      simp only [show 30 + m.1 ≠ 0 by omega, show 30 + m.1 ≠ 1 by omega,
        show 30 + m.1 ≠ 2 by omega, ↓reduceIte]
      exact him_1 _ hm1
    have him2_val : s4.imem (30 + k + m.1) = s.imem (30 + k + m.1) := by
      simp only [hs4_im, show 30 + k + m.1 ≠ 22 by omega, ↓reduceIte]
      rw [him_3 _ hm2_3, hs2_im]
      simp only [show 30 + k + m.1 ≠ 0 by omega, show 30 + k + m.1 ≠ 1 by omega,
        show 30 + k + m.1 ≠ 2 by omega, ↓reduceIte]
      exact him_1 _ hm2
    refine ⟨by rw [him1_val]; exact hm_orig.1, by rw [him2_val]; exact hm_orig.2.1, ?_, ?_⟩
    · rw [him1_val, him2_val]; simp only [hs4_im, ↓reduceIte]; omega
    · conv_lhs => rw [him1_val, hs4_rm]
      conv_rhs => rw [← hm_orig.2.2.2]
      apply arrSlice_eq_of_eq
      intro p hp1 hp2
      have hnot_3 : (s.imem (30 + m.1)).natAbs + p ∉ ({0} ∪ Finset.Ico sumBase (sumBase + sumLen)
          ∪ Finset.Ico tmpBase (tmpBase + sumLen) : Finset ℕ) := by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, not_or]
        omega
      rw [hrm_3 _ hnot_3, hs2_rm]
      apply hrm_1
      · omega
      · omega

end Papers.arxiv_2504_16393
