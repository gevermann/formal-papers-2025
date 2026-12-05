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

public import Papers.arxiv_2502_17600.RealRAM

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Slice Merge Subroutine on the Real RAM for WSPD Construction (`arXiv:2502.17600`)

This module defines the shared 44-register Real-RAM register layout for the Callahan–Kosaraju
`O_d(n log n + s^d n)` WSPD algorithm (Lemma `callahan`, `main.tex:440-442`) and implements
Stage 1: bottom-up iterative merge sort along all `d` coordinates in `O_d(n log(n + 2))` steps.

## Main definitions

- `rWSPD`: register count `44` shared across `WSPDAlgorithmSort`, `WSPDAlgorithmTree`, and
  `WSPDAlgorithm`.
- `WSPDPtsAt`: predicate that `pts : List (Point d)` is stored contiguously at `mem[0 .. d * n)`.
- `NatArrAt`: predicate that a list `L : List ℕ` is stored at `mem[base .. base + L.length)`.
- `wspdMergeSliceCode`: `RCode rWSPD` merging two adjacent sorted slices in linear time.

## Main results

- `list_getElem_extract`: indexing lemma for `List.extract` used by Stage 1 merge sort.
- `exec_wspdMergeSliceCode`: correctness and `24 * (hi - lo) + 6` step bound.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Shared 44-register layout for the Callahan–Kosaraju Real-RAM WSPD algorithm -/

/-- Number of registers used by the Real-RAM WSPD construction program. -/
abbrev rWSPD : ℕ := 44

/-- Global register holding the point count `n`. -/
abbrev rwN : Fin rWSPD := 0
/-- Global register holding the separation ratio `s`. -/
abbrev rwS : Fin rWSPD := 1
/-- Global register holding the number of emitted WSPD pairs. -/
abbrev rwOutCnt : Fin rWSPD := 2
/-- Global register holding the ambient dimension `d`. -/
abbrev rwD : Fin rWSPD := 3
/-- Global register holding `d * n`. -/
abbrev rwDN : Fin rWSPD := 4
/-- Global register holding the base address of the sorted coordinate-order arrays. -/
abbrev rwOrd : Fin rWSPD := 5
/-- Global register holding the base address of the merge/next coordinate-order buffer. -/
abbrev rwOrdNext : Fin rWSPD := 6
/-- Global register holding the base address of the DLL `prev` array. -/
abbrev rwPrev : Fin rWSPD := 7
/-- Global register holding the base address of the DLL `next` array. -/
abbrev rwNext : Fin rWSPD := 8
/-- Global register holding the base address of the DLL `head` array. -/
abbrev rwHead : Fin rWSPD := 9
/-- Global register holding the base address of the DLL `tail` array. -/
abbrev rwTail : Fin rWSPD := 10
/-- Global register holding the base address of the extracted smaller-half point buffer. -/
abbrev rwSmallBuf : Fin rWSPD := 11
/-- Global register holding the base address of the point-to-bucket map array. -/
abbrev rwPtBkt : Fin rWSPD := 12
/-- Global register holding the base address of the bucket descriptor array. -/
abbrev rwBktArr : Fin rWSPD := 13
/-- Global register holding the base address of the current-level subproblem queue. -/
abbrev rwSubCur : Fin rWSPD := 14
/-- Global register holding the base address of the next-level subproblem queue. -/
abbrev rwSubNext : Fin rWSPD := 15
/-- Global register holding the base address of the finalized split-tree node array. -/
abbrev rwTreeNode : Fin rWSPD := 16
/-- Global register holding the base address of the finalized split-tree center array. -/
abbrev rwTreeCtr : Fin rWSPD := 17
/-- Global register holding the base address of the Stage 3 DFS stack array. -/
abbrev rwStack : Fin rWSPD := 18
/-- Global register holding the base address of the Stage 3 output pair array. -/
abbrev rwOutPairs : Fin rWSPD := 19
/-- Global register holding the next free split-tree node ID. -/
abbrev rwNextNode : Fin rWSPD := 20
/-- Global register holding the current-level subproblem count. -/
abbrev rwK : Fin rWSPD := 21

/-! ### Memory predicates for points and natural-number arrays -/

/-- Points `pts : List (Point d)` are stored in row-major order at `mem[base .. base + d * n)`. -/
@[expose] def WSPDPtsAt {d : ℕ} (mem : ℕ → realRAM.Value) (base : ℕ) (pts : List (Point d)) :
    Prop :=
  ∀ (i : ℕ) (hi : i < pts.length) (j : Fin d), mem (base + i * d + j.val) = .inr ((pts[i]'hi) j)

/-- A list `L : List ℕ` is stored at `mem[base .. base + L.length)`. -/
@[expose] def NatArrAt (mem : ℕ → realRAM.Value) (base : ℕ) (L : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < L.length), mem (base + i) = .inl (L[i]'hi)

theorem WSPDPtsAt.agree {d : ℕ} {m₁ m₂ : ℕ → realRAM.Value} {base : ℕ} {pts : List (Point d)}
    (h : WSPDPtsAt m₁ base pts)
    (heq : ∀ a, base ≤ a → a < base + pts.length * d → m₂ a = m₁ a) :
    WSPDPtsAt m₂ base pts := by
  intro i hi j
  have hlt : base + i * d + j.val < base + pts.length * d := by
    have h1 : (i + 1) * d ≤ pts.length * d := Nat.mul_le_mul_right d hi
    have h2 : i * d + j.val < (i + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  rw [heq _ (by omega) hlt]
  exact h i hi j

theorem NatArrAt.agree {m₁ m₂ : ℕ → realRAM.Value} {base : ℕ} {L : List ℕ}
    (h : NatArrAt m₁ base L)
    (heq : ∀ a, base ≤ a → a < base + L.length → m₂ a = m₁ a) :
    NatArrAt m₂ base L := by
  intro i hi
  rw [heq _ (by omega) (by omega)]
  exact h i hi

/-- Convenience wrapper for `rdata_set_regs_of_not_mem` taking `hreg : reg ∉ S` first so `S` is
determined before discharging `d ∈ S` by `decide`. -/
theorem rdata_set_of_not_mem {r : ℕ} {x : RData r} {S : List (Fin r)}
    {d reg : Fin r} {v : realRAM.Value} (hreg : reg ∉ S) (hd : d ∈ S) :
    (x.set d v).regs reg = x.regs reg :=
  rdata_set_regs_of_ne x (fun h : reg = d ↦ hreg (h ▸ hd)) v

/-- Predicate that a slice `L.extract lo hi` is nondecreasing under `key`. -/
@[expose] def SliceSorted {α : Type*} (L : List α) (key : α → ℝ) (lo hi : ℕ) : Prop :=
  (L.extract lo hi).Pairwise fun a b ↦ key a ≤ key b

/-- Predicate that every `width`-sized aligned block of `L` is sorted under `key`. -/
@[expose] def BlocksSorted {α : Type*} (L : List α) (key : α → ℝ) (width : ℕ) : Prop :=
  ∀ t : ℕ, SliceSorted L key (t * width) ((t + 1) * width)

theorem sliceSorted_of_ge {α : Type*} {L : List α} {key : α → ℝ} {lo hi : ℕ} (h : hi ≤ lo) :
    SliceSorted L key lo hi := by
  have hnil : L.extract lo hi = [] := List.eq_nil_of_length_eq_zero <| by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  simp [SliceSorted, hnil]

theorem list_length_extract {α : Type*} (L : List α) (lo hi : ℕ) :
    (L.extract lo hi).length = min hi L.length - lo := by
  rw [List.extract_eq_take_drop, List.length_take, List.length_drop]
  omega

theorem list_getElem_extract {α : Type*} (L : List α) (lo hi k : ℕ)
    (hk : k < (L.extract lo hi).length) :
    (L.extract lo hi)[k]'hk = L[lo + k]'(by rw [list_length_extract] at hk; omega) := by
  simp [List.extract_eq_take_drop]

theorem extract_append_extract {α : Type*} (L : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    L.extract a b ++ L.extract b c = L.extract a c := by
  apply List.ext_getElem
  · simp only [List.length_append, list_length_extract]; omega
  · intro i h1 h2
    simp only [List.length_append, list_length_extract] at h1 h2
    by_cases hlt : i < min b L.length - a
    · rw [List.getElem_append_left (by rw [list_length_extract]; exact hlt),
        list_getElem_extract, list_getElem_extract]
    · rw [List.getElem_append_right (by rw [list_length_extract]; omega),
        list_getElem_extract, list_getElem_extract]
      congr 1
      rw [list_length_extract]
      omega

theorem extract_singleton {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.extract i (i + 1) = [L[i]'hi] := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 _
    rw [list_length_extract] at hk1
    have hk0 : k = 0 := by omega
    subst hk0
    simp

private theorem drop_succ_eq_tail_cons {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L.drop i = L[i]'hi :: L.drop (i + 1) :=
  List.drop_eq_getElem_cons hi

/-! ### Stage 1a: Merge two adjacent sorted slices `arr[lo..mid)` and `arr[mid..hi)` -/

/-- Stage 1 scratch register holding the coordinate axis index `j`. -/
abbrev rmJ : Fin rWSPD := 22
/-- Stage 1 scratch register holding the row base address of `ord[j]`. -/
abbrev rmABase : Fin rWSPD := 23
/-- Stage 1 scratch register holding the current merge run width. -/
abbrev rmWidth : Fin rWSPD := 24
/-- Stage 1 scratch register holding the left slice start index `lo`. -/
abbrev rmLo : Fin rWSPD := 25
/-- Stage 1 scratch register holding the slice midpoint `mid`. -/
abbrev rmMid : Fin rWSPD := 26
/-- Stage 1 scratch register holding the right slice end index `hi`. -/
abbrev rmHi : Fin rWSPD := 27
/-- Stage 1 scratch register holding the left merge cursor `i`. -/
abbrev rmI : Fin rWSPD := 28
/-- Stage 1 scratch register holding the right merge cursor `k`. -/
abbrev rmK : Fin rWSPD := 29
/-- Stage 1 scratch register holding the merge output cursor. -/
abbrev rmOut : Fin rWSPD := 30
/-- Stage 1 scratch register holding the left candidate point index. -/
abbrev rmP1 : Fin rWSPD := 31
/-- Stage 1 scratch register holding the right candidate point index. -/
abbrev rmP2 : Fin rWSPD := 32
/-- Stage 1 scratch register holding the left candidate coordinate value. -/
abbrev rmV1 : Fin rWSPD := 33
/-- Stage 1 scratch register holding the right candidate coordinate value. -/
abbrev rmV2 : Fin rWSPD := 34
/-- Stage 1 scratch register holding a temporary address/value. -/
abbrev rmTmp : Fin rWSPD := 35
/-- Stage 1 scratch register holding the constant `1`. -/
abbrev rmOne : Fin rWSPD := 36

/-- Helper: write `rSrc` into `mem[rwOrdNext + rmOut]` and increment `rPtr` and `rmOut`. -/
private def wspdEmitAndStep (rSrc rPtr : Fin rWSPD) : RCode rWSPD :=
  .seq (rNatAdd rmTmp rwOrdNext rmOut)
  (.seq (rStore rmTmp rSrc)
  (.seq (rNatAdd rPtr rPtr rmOne)
        (rNatAdd rmOut rmOut rmOne)))

/-- Merge sorted slices `mem[rmABase + rmLo .. rmABase + rmMid)` and
`mem[rmABase + rmMid .. rmABase + rmHi)` into `mem[rwOrdNext + rmLo .. rwOrdNext + rmHi)`
ordered by coordinate `rmJ` of points stored at `mem[0 .. d * n)`. -/
def wspdMergeSliceCode : RCode rWSPD :=
  .seq (rCopy rmI rmLo)
  (.seq (rCopy rmK rmMid)
  (.seq (rCopy rmOut rmLo)
  (.seq (rConstNat rmOne 1)
  (.loop (tNatLt rmOut rmHi)
    (.branch (tNatLt rmI rmMid)
      (.branch (tNatLt rmK rmHi)
        (.seq (rNatAdd rmTmp rmABase rmI)
        (.seq (rLoad rmP1 rmTmp)
        (.seq (rNatMul rmTmp rmP1 rwD)
        (.seq (rNatAdd rmTmp rmTmp rmJ)
        (.seq (rLoad rmV1 rmTmp)
        (.seq (rNatAdd rmTmp rmABase rmK)
        (.seq (rLoad rmP2 rmTmp)
        (.seq (rNatMul rmTmp rmP2 rwD)
        (.seq (rNatAdd rmTmp rmTmp rmJ)
        (.seq (rLoad rmV2 rmTmp)
        (.branch (tRealLe rmV1 rmV2)
          (wspdEmitAndStep rmP1 rmI)
          (wspdEmitAndStep rmP2 rmK))))))))))))
        (.seq (rNatAdd rmTmp rmABase rmI)
        (.seq (rLoad rmP1 rmTmp)
              (wspdEmitAndStep rmP1 rmI))))
      (.seq (rNatAdd rmTmp rmABase rmK)
      (.seq (rLoad rmP2 rmTmp)
            (wspdEmitAndStep rmP2 rmK))))))))

private theorem exec_wspdEmitAndStep {x : RData rWSPD} {rSrc rPtr : Fin rWSPD}
    (hSrcNeTmp : rSrc ≠ rmTmp) (hPtrNeTmp : rPtr ≠ rmTmp)
    (hOneNeTmp : rmOne ≠ rmTmp)
    (hOneNePtr : rmOne ≠ rPtr) (hOutNeTmp : rmOut ≠ rmTmp) (hOutNePtr : rmOut ≠ rPtr)
    {bBase out ptr : ℕ} {val : realRAM.Value}
    (hb : x.regs rwOrdNext = .inl bBase)
    (ho : x.regs rmOut = .inl out)
    (hp : x.regs rPtr = .inl ptr)
    (hs : x.regs rSrc = val)
    (h1 : x.regs rmOne = .inl 1) :
    let y := (((x.set rmTmp (.inl (bBase + out))).write (bBase + out) val).set rPtr
      (.inl (ptr + 1))).set rmOut (.inl (out + 1))
    RExecWithin rWSPD (wspdEmitAndStep rSrc rPtr) x y 4 := by
  let s1 := x.set rmTmp (.inl (bBase + out))
  let s2 := s1.write (bBase + out) val
  let s3 := s2.set rPtr (.inl (ptr + 1))
  let s4 := s3.set rmOut (.inl (out + 1))
  have e1 : RExecWithin rWSPD (rNatAdd rmTmp rwOrdNext rmOut) x s1 1 := exec_rNatAdd hb ho
  have e2 : RExecWithin rWSPD (rStore rmTmp rSrc) s1 s2 1 := by
    have hsrc : s1.regs rSrc = val := by
      dsimp [s1]; rw [rdata_set_regs_of_ne _ hSrcNeTmp, hs]
    simpa [s2, hsrc] using exec_rStore (a := rmTmp) (s := rSrc) (x :=
      s1) (rdata_set_regs_self _ _ _)
  have hs2Ptr : s2.regs rPtr = .inl ptr := by
    dsimp [s2, s1]; rw [rdata_set_regs_of_ne _ hPtrNeTmp, hp]
  have hs2One : s2.regs rmOne = .inl 1 := by
    dsimp [s2, s1]; rw [rdata_set_regs_of_ne _ hOneNeTmp, h1]
  have e3 : RExecWithin rWSPD (rNatAdd rPtr rPtr rmOne) s2 s3 1 := exec_rNatAdd hs2Ptr hs2One
  have hs3Out : s3.regs rmOut = .inl out := by
    dsimp [s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hOutNePtr, rdata_write_regs, rdata_set_regs_of_ne _ hOutNeTmp, ho]
  have hs3One : s3.regs rmOne = .inl 1 := by
    dsimp [s3]; rw [rdata_set_regs_of_ne _ hOneNePtr, hs2One]
  have e4 : RExecWithin rWSPD (rNatAdd rmOut rmOut rmOne) s3 s4 1 := exec_rNatAdd hs3Out hs3One
  exact (e1.seq (e2.seq (e3.seq e4))).mono (by omega)

/-- Correctness and linear step bound `24 * (hi - lo) + 6` for `wspdMergeSliceCode`. -/
theorem exec_wspdMergeSliceCode {d : ℕ} {x : RData rWSPD} {pts : List (Point d)}
    {L : List ℕ} {aBase bBase lo mid hi : ℕ} {j : Fin d}
    (hD : x.regs rwD = .inl d)
    (hB : x.regs rwOrdNext = .inl bBase)
    (hJ : x.regs rmJ = .inl j.val)
    (hA : x.regs rmABase = .inl aBase)
    (hLo : x.regs rmLo = .inl lo)
    (hMid : x.regs rmMid = .inl mid)
    (hHi : x.regs rmHi = .inl hi)
    (hPts : WSPDPtsAt x.mem 0 pts)
    (hArr : NatArrAt x.mem aBase L)
    (hLen : L.length = pts.length)
    (hBound : ∀ p ∈ L, p < pts.length)
    (hLoMid : lo ≤ mid) (hMidHi : mid ≤ hi) (hHiLen : hi ≤ pts.length)
    (hDisjPts : pts.length * d ≤ bBase)
    (hDisjA : aBase + pts.length ≤ bBase ∨ bBase + pts.length ≤ aBase)
    (hSort1 : SliceSorted L (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0) lo mid)
    (hSort2 : SliceSorted L (fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0) mid hi) :
    ∃ (y : RData rWSPD) (M : List ℕ),
      RExecWithin rWSPD wspdMergeSliceCode x y (24 * (hi - lo) + 6) ∧
      (∀ reg, reg ∉ ([rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne] : List (Fin rWSPD)) →
        y.regs reg = x.regs reg) ∧
      (∀ a, a < bBase + lo ∨ bBase + hi ≤ a → y.mem a = x.mem a) ∧
      NatArrAt y.mem (bBase + lo) M ∧
      M.length = hi - lo ∧
      M.Perm (L.extract lo hi) ∧
      M.Pairwise (fun a b ↦
        (if h : a < pts.length then (pts[a]'h) j else 0) ≤
        (if h : b < pts.length then (pts[b]'h) j else 0)) := by
  let key : ℕ → ℝ := fun p ↦ if h : p < pts.length then (pts[p]'h) j else 0
  let L1 : List ℕ := L.extract lo mid
  let L2 : List ℕ := L.extract mid hi
  have hL1_len : L1.length = mid - lo := by simp [L1, hLen]; omega
  have hL2_len : L2.length = hi - mid := by simp [L2, hLen]; omega
  have hL12 : L1 ++ L2 = L.extract lo hi := extract_append_extract L hLoMid hMidHi
  let S : List (Fin rWSPD) := [rmI, rmK, rmOut, rmP1, rmP2, rmV1, rmV2, rmTmp, rmOne]
  have hKeyEq : ∀ (idx : ℕ) (hidx : idx < pts.length),
      key idx = (pts[idx]'hidx) j := fun idx hidx ↦ dite_eq_left hidx
  have hL_lt : ∀ (idx : ℕ) (hidx : idx < L.length), L[idx]'hidx < pts.length :=
    fun idx hidx ↦ hBound _ (List.getElem_mem hidx)
  let P : RData rWSPD → Prop := fun st ↦
    (∀ reg, reg ∉ S → st.regs reg = x.regs reg) ∧
    st.regs rmOne = .inl 1 ∧
    ∃ (i k : ℕ) (acc : List ℕ),
      lo ≤ i ∧ i ≤ mid ∧ mid ≤ k ∧ k ≤ hi ∧
      acc.length = (i - lo) + (k - mid) ∧
      st.regs rmI = .inl i ∧
      st.regs rmK = .inl k ∧
      st.regs rmOut = .inl (lo + acc.length) ∧
      (∀ a, a < bBase + lo ∨ bBase + lo + acc.length ≤ a → st.mem a = x.mem a) ∧
      NatArrAt st.mem (bBase + lo) acc ∧
      (acc ++ L1.drop (i - lo) ++ L2.drop (k - mid)).Perm (L1 ++ L2) ∧
      acc.Pairwise (fun a b ↦ key a ≤ key b) ∧
      (∀ a ∈ acc, ∀ b ∈ L1.drop (i - lo), key a ≤ key b) ∧
      (∀ a ∈ acc, ∀ b ∈ L2.drop (k - mid), key a ≤ key b)
  let μ : RData rWSPD → ℕ := fun st ↦
    match st.regs rmOut with
    | .inl out => hi - out
    | _ => 0
  let x1 := x.set rmI (.inl lo)
  let x2 := x1.set rmK (.inl mid)
  let x3 := x2.set rmOut (.inl lo)
  let x4 := x3.set rmOne (.inl 1)
  have e1 : RExecWithin rWSPD (rCopy rmI rmLo) x x1 1 := by
    simpa [x1, hLo] using exec_rCopy rmI rmLo x
  have e2 : RExecWithin rWSPD (rCopy rmK rmMid) x1 x2 1 := by
    have hm : x1.regs rmMid = .inl mid := by
      dsimp [x1]; rw [rdata_set_regs_of_ne _ (by decide), hMid]
    simpa [x2, hm] using exec_rCopy rmK rmMid x1
  have e3 : RExecWithin rWSPD (rCopy rmOut rmLo) x2 x3 1 := by
    have hl : x2.regs rmLo = .inl lo := by
      dsimp [x2, x1]
      rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide), hLo]
    simpa [x3, hl] using exec_rCopy rmOut rmLo x2
  have e4 : RExecWithin rWSPD (rConstNat rmOne 1) x3 x4 1 := exec_rConstNat rmOne 1 x3
  have hPx4 : P x4 := by
    refine ⟨fun reg hreg ↦ by
        dsimp [x4, x3, x2, x1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)],
      rdata_set_regs_self _ _ _,
      lo, mid, [], le_rfl, hLoMid, le_rfl, hMidHi, by simp,
      by dsimp [x4, x3, x2]
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      by dsimp [x4, x3]
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_set_regs_self],
      by dsimp [x4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      fun _ _ ↦ rfl, fun i hi ↦ by simp at hi, by simp, List.Pairwise.nil,
      by simp, by simp⟩
  have hμx4 : μ x4 = hi - lo := by
    have ho : x4.regs rmOut = .inl lo := by
      dsimp [x4]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self]
    simp [μ, ho]
  -- Helper: take from left slice `L1[i - lo]`
  have hTakeLeft : ∀ (st : RData rWSPD) (i k : ℕ) (acc : List ℕ),
      (∀ reg, reg ∉ S → st.regs reg = x.regs reg) →
      st.regs rmOne = .inl 1 →
      lo ≤ i → (hiMid : i < mid) → mid ≤ k → k ≤ hi →
      acc.length = (i - lo) + (k - mid) →
      st.regs rmI = .inl i → st.regs rmK = .inl k →
      st.regs rmOut = .inl (lo + acc.length) →
      (∀ a, a < bBase + lo ∨ bBase + lo + acc.length ≤ a → st.mem a = x.mem a) →
      NatArrAt st.mem (bBase + lo) acc →
      (acc ++ L1.drop (i - lo) ++ L2.drop (k - mid)).Perm (L1 ++ L2) →
      acc.Pairwise (fun a b ↦ key a ≤ key b) →
      (∀ a ∈ acc, ∀ b ∈ L1.drop (i - lo), key a ≤ key b) →
      (∀ a ∈ acc, ∀ b ∈ L2.drop (k - mid), key a ≤ key b) →
      (∀ b ∈ L2.drop (k - mid), key (L[i]'(by omega)) ≤ key b) →
      let p1 := L[i]'(by omega)
      let st' := (((st.set rmTmp (.inl (bBase + (lo + acc.length)))).write
        (bBase + (lo + acc.length)) (.inl p1)).set rmI (.inl (i + 1))).set rmOut
        (.inl (lo + acc.length + 1))
      P st' ∧ μ st' < μ st := by
    intro st i k acc hFr hOne hloI hiMid hmidK hkHi hAccLen hI hK hOut hMemOut hAccAt
      hPerm hPW hAccL1 hAccL2 hp1L2
    set p1 : ℕ := L[i]'(by omega)
    set st' := (((st.set rmTmp (.inl (bBase + (lo + acc.length)))).write
      (bBase + (lo + acc.length)) (.inl p1)).set rmI (.inl (i + 1))).set rmOut
      (.inl (lo + acc.length + 1))
    have hL1_drop : L1.drop (i - lo) = p1 :: L1.drop (i - lo + 1) := by
      have hidx : i - lo < L1.length := by omega
      rw [drop_succ_eq_tail_cons L1 hidx]
      congr 1
      rw [list_getElem_extract L lo mid (i - lo) hidx]
      congr 1; omega
    have hp1_mem : p1 ∈ L1.drop (i - lo) := by rw [hL1_drop]; simp
    have hp1_le_L1 : ∀ b ∈ L1.drop (i - lo + 1), key p1 ≤ key b := by
      have hpw_drop : (L1.drop (i - lo)).Pairwise (fun a b ↦ key a ≤ key b) :=
        hSort1.drop
      rw [hL1_drop, List.pairwise_cons] at hpw_drop
      exact hpw_drop.1
    refine ⟨⟨fun reg hreg ↦ by
        dsimp [st']
        repeat (first
          | rw [rdata_write_regs]
          | rw [rdata_set_of_not_mem hreg (by decide)])
        exact hFr reg hreg,
      by dsimp [st']
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_write_regs, rdata_set_regs_of_ne _ (by decide), hOne],
      i + 1, k, acc ++ [p1], by omega, by omega, hmidK, hkHi,
      by simp [hAccLen]; omega,
      by dsimp [st']; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      by dsimp [st']
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_write_regs, rdata_set_regs_of_ne _ (by decide), hK],
      by dsimp [st']; rw [rdata_set_regs_self]; simp [add_assoc],
      fun a ha ↦ by
        simp only [List.length_append, List.length_singleton] at ha
        dsimp [st']
        rw [rdata_write_mem_of_ne _ (by omega)]
        exact hMemOut a (by omega),
      fun t ht ↦ by
        simp only [List.length_append, List.length_singleton] at ht
        dsimp [st']
        by_cases hlt : t < acc.length
        · rw [List.getElem_append_left hlt, rdata_write_mem_of_ne _ (by omega)]
          exact hAccAt t hlt
        · have heq : t = acc.length := by omega
          subst heq
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          have haddr : bBase + lo + acc.length = bBase + (lo + acc.length) := by omega
          rw [haddr, rdata_write_mem_self],
      by have hsub : i + 1 - lo = i - lo + 1 := by omega
         rw [hsub]
         have heq : (acc ++ [p1]) ++ L1.drop (i - lo + 1) ++ L2.drop (k - mid) =
             acc ++ L1.drop (i - lo) ++ L2.drop (k - mid) := by
           rw [hL1_drop]; simp [List.append_assoc]
         rw [heq]; exact hPerm,
      List.pairwise_append.mpr ⟨hPW, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hAccL1 a ha p1 hp1_mem⟩,
      fun a ha b hb ↦ by
        have hsub : i + 1 - lo = i - lo + 1 := by omega
        rw [hsub] at hb
        rcases List.mem_append.mp ha with ha' | ha'
        · exact hAccL1 a ha' b (by rw [hL1_drop]; exact List.mem_cons_of_mem _ hb)
        · simp only [List.mem_singleton] at ha'; subst ha'; exact hp1_le_L1 b hb,
      fun a ha b hb ↦ by
        rcases List.mem_append.mp ha with ha' | ha'
        · exact hAccL2 a ha' b hb
        · simp only [List.mem_singleton] at ha'; subst ha'; exact hp1L2 b hb⟩,
      by dsimp only [μ, st']; rw [hOut, rdata_set_regs_self]; dsimp only; omega⟩
  -- Helper: take from right slice `L2[k - mid]`
  have hTakeRight : ∀ (st : RData rWSPD) (i k : ℕ) (acc : List ℕ),
      (∀ reg, reg ∉ S → st.regs reg = x.regs reg) →
      st.regs rmOne = .inl 1 →
      lo ≤ i → i ≤ mid → mid ≤ k → (hkHi : k < hi) →
      acc.length = (i - lo) + (k - mid) →
      st.regs rmI = .inl i → st.regs rmK = .inl k →
      st.regs rmOut = .inl (lo + acc.length) →
      (∀ a, a < bBase + lo ∨ bBase + lo + acc.length ≤ a → st.mem a = x.mem a) →
      NatArrAt st.mem (bBase + lo) acc →
      (acc ++ L1.drop (i - lo) ++ L2.drop (k - mid)).Perm (L1 ++ L2) →
      acc.Pairwise (fun a b ↦ key a ≤ key b) →
      (∀ a ∈ acc, ∀ b ∈ L1.drop (i - lo), key a ≤ key b) →
      (∀ a ∈ acc, ∀ b ∈ L2.drop (k - mid), key a ≤ key b) →
      (∀ b ∈ L1.drop (i - lo), key (L[k]'(by omega)) ≤ key b) →
      let p2 := L[k]'(by omega)
      let st' := (((st.set rmTmp (.inl (bBase + (lo + acc.length)))).write
        (bBase + (lo + acc.length)) (.inl p2)).set rmK (.inl (k + 1))).set rmOut
        (.inl (lo + acc.length + 1))
      P st' ∧ μ st' < μ st := by
    intro st i k acc hFr hOne hloI hiMid hmidK hkHi hAccLen hI hK hOut hMemOut hAccAt
      hPerm hPW hAccL1 hAccL2 hp2L1
    set p2 : ℕ := L[k]'(by omega)
    set st' := (((st.set rmTmp (.inl (bBase + (lo + acc.length)))).write
      (bBase + (lo + acc.length)) (.inl p2)).set rmK (.inl (k + 1))).set rmOut
      (.inl (lo + acc.length + 1))
    have hL2_drop : L2.drop (k - mid) = p2 :: L2.drop (k - mid + 1) := by
      have hidx : k - mid < L2.length := by omega
      rw [drop_succ_eq_tail_cons L2 hidx]
      congr 1
      rw [list_getElem_extract L mid hi (k - mid) hidx]
      congr 1; omega
    have hp2_mem : p2 ∈ L2.drop (k - mid) := by rw [hL2_drop]; simp
    have hp2_le_L2 : ∀ b ∈ L2.drop (k - mid + 1), key p2 ≤ key b := by
      have hpw_drop : (L2.drop (k - mid)).Pairwise (fun a b ↦ key a ≤ key b) :=
        hSort2.drop
      rw [hL2_drop, List.pairwise_cons] at hpw_drop
      exact hpw_drop.1
    refine ⟨⟨fun reg hreg ↦ by
        dsimp [st']
        repeat (first
          | rw [rdata_write_regs]
          | rw [rdata_set_of_not_mem hreg (by decide)])
        exact hFr reg hreg,
      by dsimp [st']
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_write_regs, rdata_set_regs_of_ne _ (by decide), hOne],
      i, k + 1, acc ++ [p2], hloI, hiMid, by omega, by omega,
      by simp [hAccLen]; omega,
      by dsimp [st']
         rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
           rdata_write_regs, rdata_set_regs_of_ne _ (by decide), hI],
      by dsimp [st']; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_self],
      by dsimp [st']; rw [rdata_set_regs_self]; simp [add_assoc],
      fun a ha ↦ by
        simp only [List.length_append, List.length_singleton] at ha
        dsimp [st']
        rw [rdata_write_mem_of_ne _ (by omega)]
        exact hMemOut a (by omega),
      fun t ht ↦ by
        simp only [List.length_append, List.length_singleton] at ht
        dsimp [st']
        by_cases hlt : t < acc.length
        · rw [List.getElem_append_left hlt, rdata_write_mem_of_ne _ (by omega)]
          exact hAccAt t hlt
        · have heq : t = acc.length := by omega
          subst heq
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          have haddr : bBase + lo + acc.length = bBase + (lo + acc.length) := by omega
          rw [haddr, rdata_write_mem_self],
      by have hsub : k + 1 - mid = k - mid + 1 := by omega
         rw [hsub]
         refine List.Perm.trans ?_ hPerm
         rw [hL2_drop, List.append_assoc, List.append_assoc, List.append_assoc]
         apply List.Perm.append_left acc
         simpa [List.append_assoc] using
           (List.perm_middle (a := p2) (l₁ := L1.drop (i - lo)) (l₂ := L2.drop (k - mid + 1))).symm,
      List.pairwise_append.mpr ⟨hPW, List.pairwise_singleton _ _, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact hAccL2 a ha p2 hp2_mem⟩,
      fun a ha b hb ↦ by
        rcases List.mem_append.mp ha with ha' | ha'
        · exact hAccL1 a ha' b hb
        · simp only [List.mem_singleton] at ha'; subst ha'; exact hp2L1 b hb,
      fun a ha b hb ↦ by
        have hsub : k + 1 - mid = k - mid + 1 := by omega
        rw [hsub] at hb
        rcases List.mem_append.mp ha with ha' | ha'
        · exact hAccL2 a ha' b (by rw [hL2_drop]; exact List.mem_cons_of_mem _ hb)
        · simp only [List.mem_singleton] at ha'; subst ha'; exact hp2_le_L2 b hb⟩,
      by dsimp only [μ, st']; rw [hOut, rdata_set_regs_self]; dsimp only; omega⟩
  have hbody : ∀ st, P st → (realRAMIS rWSPD).Holds (tNatLt rmOut rmHi) st →
      ∃ st', RExecWithin rWSPD
        (.branch (tNatLt rmI rmMid)
          (.branch (tNatLt rmK rmHi)
            (.seq (rNatAdd rmTmp rmABase rmI)
            (.seq (rLoad rmP1 rmTmp)
            (.seq (rNatMul rmTmp rmP1 rwD)
            (.seq (rNatAdd rmTmp rmTmp rmJ)
            (.seq (rLoad rmV1 rmTmp)
            (.seq (rNatAdd rmTmp rmABase rmK)
            (.seq (rLoad rmP2 rmTmp)
            (.seq (rNatMul rmTmp rmP2 rwD)
            (.seq (rNatAdd rmTmp rmTmp rmJ)
            (.seq (rLoad rmV2 rmTmp)
            (.branch (tRealLe rmV1 rmV2)
              (wspdEmitAndStep rmP1 rmI)
              (wspdEmitAndStep rmP2 rmK))))))))))))
            (.seq (rNatAdd rmTmp rmABase rmI)
            (.seq (rLoad rmP1 rmTmp)
                  (wspdEmitAndStep rmP1 rmI))))
          (.seq (rNatAdd rmTmp rmABase rmK)
          (.seq (rLoad rmP2 rmTmp)
                (wspdEmitAndStep rmP2 rmK)))) st st' 22 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hFr, hOne, i, k, acc, hloI, hiMid, hmidK, hkHi, hAccLen, hI, hK, hOut,
      hMemOut, hAccAt, hPerm, hPW, hAccL1, hAccL2⟩ hTest
    have hD_st : st.regs rwD = .inl d := (hFr rwD (by decide)).trans hD
    have hB_st : st.regs rwOrdNext = .inl bBase := (hFr rwOrdNext (by decide)).trans hB
    have hJ_st : st.regs rmJ = .inl j.val := (hFr rmJ (by decide)).trans hJ
    have hA_st : st.regs rmABase = .inl aBase := (hFr rmABase (by decide)).trans hA
    have hMid_st : st.regs rmMid = .inl mid := (hFr rmMid (by decide)).trans hMid
    have hHi_st : st.regs rmHi = .inl hi := (hFr rmHi (by decide)).trans hHi
    have houtLt : lo + acc.length < hi := (holds_tNatLt hOut hHi_st).mp hTest
    have hArr_st : NatArrAt st.mem aBase L :=
      hArr.agree fun a ha1 ha2 ↦ hMemOut a (by rcases hDisjA with h1 | h2 <;> omega)
    have hPts_st : WSPDPtsAt st.mem 0 pts :=
      hPts.agree fun a _ ha2 ↦ hMemOut a (Or.inl (by omega))
    by_cases hiLt : i < mid
    · have hHoldI : (realRAMIS rWSPD).Holds (tNatLt rmI rmMid) st :=
      (holds_tNatLt hI hMid_st).mpr hiLt
      set p1 : ℕ := L[i]'(by omega)
      have hp1_lt : p1 < pts.length := hL_lt i (by omega)
      by_cases hkLt : k < hi
      · have hHoldK : (realRAMIS rWSPD).Holds (tNatLt rmK rmHi) st :=
        (holds_tNatLt hK hHi_st).mpr hkLt
        set p2 : ℕ := L[k]'(by omega)
        have hp2_lt : p2 < pts.length := hL_lt k (by omega)
        set v1 : ℝ := (pts[p1]'hp1_lt) j
        set v2 : ℝ := (pts[p2]'hp2_lt) j
        let t1 := st.set rmTmp (.inl (aBase + i))
        let t2 := t1.set rmP1 (.inl p1)
        let t3 := t2.set rmTmp (.inl (p1 * d))
        let t4 := t3.set rmTmp (.inl (p1 * d + j.val))
        let t5 := t4.set rmV1 (.inr v1)
        let t6 := t5.set rmTmp (.inl (aBase + k))
        let t7 := t6.set rmP2 (.inl p2)
        let t8 := t7.set rmTmp (.inl (p2 * d))
        let t9 := t8.set rmTmp (.inl (p2 * d + j.val))
        let t10 := t9.set rmV2 (.inr v2)
        have et1 : RExecWithin rWSPD (rNatAdd rmTmp rmABase rmI) st t1 1 := exec_rNatAdd hA_st hI
        have et2 : RExecWithin rWSPD (rLoad rmP1 rmTmp) t1 t2 1 := by
          have hm : t1.mem (aBase + i) = .inl p1 := hArr_st i (by omega)
          simpa [t2, hm] using exec_rLoad (d := rmP1) (a := rmTmp) (x :=
            t1) (rdata_set_regs_self _ _ _)
        have ht2D : t2.regs rwD = .inl d := by
          dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hD_st]
        have et3 : RExecWithin rWSPD (rNatMul rmTmp rmP1 rwD) t2 t3 1 :=
          exec_rNatMul (rdata_set_regs_self _ _ _) ht2D
        have ht3J : t3.regs rmJ = .inl j.val := by
          dsimp [t3, t2, t1]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hJ_st]
        have et4 : RExecWithin rWSPD (rNatAdd rmTmp rmTmp rmJ) t3 t4 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _) ht3J
        have et5 : RExecWithin rWSPD (rLoad rmV1 rmTmp) t4 t5 1 := by
          have hm : t4.mem (p1 * d + j.val) = .inr v1 := by
            simpa [t4, t3, t2, t1, v1] using hPts_st p1 hp1_lt j
          simpa [t5, hm] using exec_rLoad (d := rmV1) (a := rmTmp) (x :=
            t4) (rdata_set_regs_self _ _ _)
        have ht5A : t5.regs rmABase = .inl aBase := by
          dsimp [t5, t4, t3, t2, t1]; exact hA_st
        have ht5K : t5.regs rmK = .inl k := by
          dsimp [t5, t4, t3, t2, t1]
          rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hK]
        have et6 : RExecWithin rWSPD (rNatAdd rmTmp rmABase rmK) t5 t6 1 := exec_rNatAdd ht5A ht5K
        have et7 : RExecWithin rWSPD (rLoad rmP2 rmTmp) t6 t7 1 := by
          have hm : t6.mem (aBase + k) = .inl p2 := hArr_st k (by omega)
          simpa [t7, hm] using exec_rLoad (d := rmP2) (a := rmTmp) (x :=
            t6) (rdata_set_regs_self _ _ _)
        have ht7D : t7.regs rwD = .inl d := by
          dsimp [t7, t6, t5, t4, t3, t2, t1]; exact hD_st
        have et8 : RExecWithin rWSPD (rNatMul rmTmp rmP2 rwD) t7 t8 1 :=
          exec_rNatMul (rdata_set_regs_self _ _ _) ht7D
        have ht8J : t8.regs rmJ = .inl j.val := by
          dsimp [t8, t7, t6, t5, t4, t3, t2, t1]; exact hJ_st
        have et9 : RExecWithin rWSPD (rNatAdd rmTmp rmTmp rmJ) t8 t9 1 :=
          exec_rNatAdd (rdata_set_regs_self _ _ _) ht8J
        have et10 : RExecWithin rWSPD (rLoad rmV2 rmTmp) t9 t10 1 := by
          have hm : t9.mem (p2 * d + j.val) = .inr v2 := by
            simpa [t9, t8, t7, t6, t5, t4, t3, t2, t1, v2] using hPts_st p2 hp2_lt j
          simpa [t10, hm] using exec_rLoad (d := rmV2) (a := rmTmp) (x :=
            t9) (rdata_set_regs_self _ _ _)
        have ht10Fr : ∀ reg, reg ∉ S → t10.regs reg = x.regs reg := fun reg hreg ↦ by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact hFr reg hreg
        have ht10One : t10.regs rmOne = .inl 1 := by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hOne
        have ht10I : t10.regs rmI = .inl i := by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hI
        have ht10K : t10.regs rmK = .inl k := by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hK
        have ht10Out : t10.regs rmOut = .inl (lo + acc.length) := by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact hOut
        have ht10P1 : t10.regs rmP1 = .inl p1 := by
          dsimp [t10, t9, t8, t7, t6, t5, t4, t3]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        have ht10P2 : t10.regs rmP2 = .inl p2 := by
          dsimp [t10, t9, t8]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        have ht10V1 : t10.regs rmV1 = .inr v1 := by
          dsimp [t10, t9, t8, t7, t6]
          repeat rw [rdata_set_regs_of_ne _ (by decide)]
          exact rdata_set_regs_self _ _ _
        have ht10V2 : t10.regs rmV2 = .inr v2 := rdata_set_regs_self _ _ _
        have ht10B : t10.regs rwOrdNext = .inl bBase := (ht10Fr rwOrdNext (by decide)).trans hB
        have ht10Mem : t10.mem = st.mem := rfl
        clear_value t10
        by_cases hle : v1 ≤ v2
        · have hHoldLe : (realRAMIS rWSPD).Holds (tRealLe rmV1 rmV2) t10 :=
            (holds_tRealLe ht10V1 ht10V2).mpr hle
          have eEmit := exec_wspdEmitAndStep (x := t10) (rSrc := rmP1) (rPtr := rmI)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ht10B ht10Out ht10I ht10P1 ht10One
          have hp1L2 : ∀ b ∈ L2.drop (k - mid), key p1 ≤ key b := by
            have hidx : k - mid < L2.length := by omega
            have hL2d : L2.drop (k - mid) = p2 :: L2.drop (k - mid + 1) := by
              rw [drop_succ_eq_tail_cons L2 hidx]; congr 1
              rw [list_getElem_extract L mid hi (k - mid) hidx]; congr 1; omega
            have hpw2 : (L2.drop (k - mid)).Pairwise fun a b ↦ key a ≤ key b := hSort2.drop
            rw [hL2d, List.pairwise_cons] at hpw2
            intro b hb
            rw [hL2d, List.mem_cons] at hb
            have h12 : key p1 ≤ key p2 := by rw [hKeyEq p1 hp1_lt, hKeyEq p2 hp2_lt]; exact hle
            rcases hb with rfl | hb'
            · exact h12
            · exact le_trans h12 (hpw2.1 b hb')
          have ⟨hP', hμ'⟩ := hTakeLeft t10 i k acc ht10Fr ht10One hloI hiLt hmidK hkHi hAccLen
            ht10I ht10K ht10Out (by rw [ht10Mem]; exact hMemOut) (by rw [ht10Mem]; exact hAccAt)
            hPerm hPW hAccL1 hAccL2 hp1L2
          have hμeq : μ t10 = μ st := by simp [μ, ht10Out, hOut]
          refine ⟨_, (Cslib.Program.ExecWithin.branch_pos hHoldI
            (Cslib.Program.ExecWithin.branch_pos hHoldK
              (et1.seq (et2.seq (et3.seq (et4.seq (et5.seq (et6.seq (et7.seq (et8.seq
                (et9.seq (et10.seq
                  (Cslib.Program.ExecWithin.branch_pos hHoldLe eEmit))))))))))))).mono (by omega),
            hP', hμeq ▸ hμ'⟩
        · have hNHoldLe : ¬ (realRAMIS rWSPD).Holds (tRealLe rmV1 rmV2) t10 := by
            rw [holds_tRealLe ht10V1 ht10V2]; exact hle
          have eEmit := exec_wspdEmitAndStep (x := t10) (rSrc := rmP2) (rPtr := rmK)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ht10B ht10Out ht10K ht10P2 ht10One
          have hp2L1 : ∀ b ∈ L1.drop (i - lo), key p2 ≤ key b := by
            have hidx : i - lo < L1.length := by omega
            have hL1d : L1.drop (i - lo) = p1 :: L1.drop (i - lo + 1) := by
              rw [drop_succ_eq_tail_cons L1 hidx]; congr 1
              rw [list_getElem_extract L lo mid (i - lo) hidx]; congr 1; omega
            have hpw1 : (L1.drop (i - lo)).Pairwise fun a b ↦ key a ≤ key b := hSort1.drop
            rw [hL1d, List.pairwise_cons] at hpw1
            intro b hb
            rw [hL1d, List.mem_cons] at hb
            have h21 : key p2 ≤ key p1 := by
              rw [hKeyEq p1 hp1_lt, hKeyEq p2 hp2_lt]; linarith
            rcases hb with rfl | hb'
            · exact h21
            · exact le_trans h21 (hpw1.1 b hb')
          have ⟨hP', hμ'⟩ := hTakeRight t10 i k acc ht10Fr ht10One hloI hiMid hmidK hkLt hAccLen
            ht10I ht10K ht10Out (by rw [ht10Mem]; exact hMemOut) (by rw [ht10Mem]; exact hAccAt)
            hPerm hPW hAccL1 hAccL2 hp2L1
          have hμeq : μ t10 = μ st := by simp [μ, ht10Out, hOut]
          refine ⟨_, (Cslib.Program.ExecWithin.branch_pos hHoldI
            (Cslib.Program.ExecWithin.branch_pos hHoldK
              (et1.seq (et2.seq (et3.seq (et4.seq (et5.seq (et6.seq (et7.seq (et8.seq
                (et9.seq (et10.seq
                  (Cslib.Program.ExecWithin.branch_neg hNHoldLe eEmit))))))))))))).mono (by omega),
            hP', hμeq ▸ hμ'⟩
      · have hNHoldK : ¬ (realRAMIS rWSPD).Holds (tNatLt rmK rmHi) st := by
          rw [holds_tNatLt hK hHi_st]; exact hkLt
        have hkEq : k = hi := by omega
        let t1 := st.set rmTmp (.inl (aBase + i))
        let t2 := t1.set rmP1 (.inl p1)
        have et1 : RExecWithin rWSPD (rNatAdd rmTmp rmABase rmI) st t1 1 := exec_rNatAdd hA_st hI
        have et2 : RExecWithin rWSPD (rLoad rmP1 rmTmp) t1 t2 1 := by
          have hm : t1.mem (aBase + i) = .inl p1 := hArr_st i (by omega)
          simpa [t2, hm] using exec_rLoad (d := rmP1) (a := rmTmp) (x :=
            t1) (rdata_set_regs_self _ _ _)
        have ht2Fr : ∀ reg, reg ∉ S → t2.regs reg = x.regs reg := fun reg hreg ↦ by
          dsimp [t2, t1]
          repeat rw [rdata_set_of_not_mem hreg (by decide)]
          exact hFr reg hreg
        have ht2One : t2.regs rmOne = .inl 1 := by
          dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hOne]
        have ht2I : t2.regs rmI = .inl i := by
          dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hI]
        have ht2K : t2.regs rmK = .inl k := by
          dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hK]
        have ht2Out : t2.regs rmOut = .inl (lo + acc.length) := by
          dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide),
            rdata_set_regs_of_ne _ (by decide), hOut]
        have ht2B : t2.regs rwOrdNext = .inl bBase := (ht2Fr rwOrdNext (by decide)).trans hB
        have ht2P1 : t2.regs rmP1 = .inl p1 := rdata_set_regs_self _ _ _
        have eEmit := exec_wspdEmitAndStep (x := t2) (rSrc := rmP1) (rPtr := rmI)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ht2B ht2Out ht2I ht2P1 ht2One
        have hp1L2 : ∀ b ∈ L2.drop (k - mid), key p1 ≤ key b := by
          have hemp : L2.drop (k - mid) = [] := List.drop_eq_nil_of_le (by omega)
          simp [hemp]
        have ⟨hP', hμ'⟩ := hTakeLeft t2 i k acc ht2Fr ht2One hloI hiLt hmidK hkHi hAccLen
          ht2I ht2K ht2Out hMemOut hAccAt hPerm hPW hAccL1 hAccL2 hp1L2
        have hμeq : μ t2 = μ st := by simp [μ, ht2Out, hOut]
        refine ⟨_, (Cslib.Program.ExecWithin.branch_pos hHoldI
          (Cslib.Program.ExecWithin.branch_neg hNHoldK (et1.seq (et2.seq eEmit)))).mono (by omega),
          hP', hμeq ▸ hμ'⟩
    · have hNHoldI : ¬ (realRAMIS rWSPD).Holds (tNatLt rmI rmMid) st := by
        rw [holds_tNatLt hI hMid_st]; exact hiLt
      have hiEq : i = mid := by omega
      have hkLt : k < hi := by omega
      set p2 : ℕ := L[k]'(by omega)
      let t1 := st.set rmTmp (.inl (aBase + k))
      let t2 := t1.set rmP2 (.inl p2)
      have et1 : RExecWithin rWSPD (rNatAdd rmTmp rmABase rmK) st t1 1 := exec_rNatAdd hA_st hK
      have et2 : RExecWithin rWSPD (rLoad rmP2 rmTmp) t1 t2 1 := by
        have hm : t1.mem (aBase + k) = .inl p2 := hArr_st k (by omega)
        simpa [t2, hm] using exec_rLoad (d := rmP2) (a := rmTmp) (x :=
          t1) (rdata_set_regs_self _ _ _)
      have ht2Fr : ∀ reg, reg ∉ S → t2.regs reg = x.regs reg := fun reg hreg ↦ by
        dsimp [t2, t1]
        repeat rw [rdata_set_of_not_mem hreg (by decide)]
        exact hFr reg hreg
      have ht2One : t2.regs rmOne = .inl 1 := by
        dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
          hOne]
      have ht2I : t2.regs rmI = .inl i := by
        dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
          hI]
      have ht2K : t2.regs rmK = .inl k := by
        dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
          hK]
      have ht2Out : t2.regs rmOut = .inl (lo + acc.length) := by
        dsimp [t2, t1]; rw [rdata_set_regs_of_ne _ (by decide), rdata_set_regs_of_ne _ (by decide),
          hOut]
      have ht2B : t2.regs rwOrdNext = .inl bBase := (ht2Fr rwOrdNext (by decide)).trans hB
      have ht2P2 : t2.regs rmP2 = .inl p2 := rdata_set_regs_self _ _ _
      have eEmit := exec_wspdEmitAndStep (x := t2) (rSrc := rmP2) (rPtr := rmK)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ht2B ht2Out ht2K ht2P2 ht2One
      have hp2L1 : ∀ b ∈ L1.drop (i - lo), key p2 ≤ key b := by
        have hemp : L1.drop (i - lo) = [] := List.drop_eq_nil_of_le (by omega)
        simp [hemp]
      have ⟨hP', hμ'⟩ := hTakeRight t2 i k acc ht2Fr ht2One hloI hiMid hmidK hkLt hAccLen
        ht2I ht2K ht2Out hMemOut hAccAt hPerm hPW hAccL1 hAccL2 hp2L1
      have hμeq : μ t2 = μ st := by simp [μ, ht2Out, hOut]
      refine ⟨_, (Cslib.Program.ExecWithin.branch_neg hNHoldI
        (et1.seq (et2.seq eEmit))).mono (by omega), hP', hμeq ▸ hμ'⟩
  obtain ⟨y, hloop, hPy, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS rWSPD) P μ hbody hPx4
  rcases hPy with ⟨hFrY, _, i, k, acc, hloI, hiMid, hmidK, hkHi, hAccLen, _, _, hOutY,
    hMemY, hAccAtY, hPermY, hPWY, _, _⟩
  have hHiY : y.regs rmHi = .inl hi := (hFrY rmHi (by decide)).trans hHi
  have hnotLt : ¬ lo + acc.length < hi := fun h ↦ hExit ((holds_tNatLt hOutY hHiY).mpr h)
  have hLenEq : acc.length = hi - lo := by omega
  have hiEq : i = mid := by omega
  have hkEq : k = hi := by omega
  have hDrop1 : L1.drop (i - lo) = [] := List.drop_eq_nil_of_le (by omega)
  have hDrop2 : L2.drop (k - mid) = [] := List.drop_eq_nil_of_le (by omega)
  rw [hDrop1, hDrop2, List.append_nil, List.append_nil, hL12] at hPermY
  refine ⟨y, acc, ?_, hFrY, fun a ha ↦ hMemY a (by omega), hAccAtY, hLenEq, hPermY, hPWY⟩
  have eAll : RExecWithin rWSPD wspdMergeSliceCode x y (4 + (μ x4 * (22 + 2) + 2)) :=
    (e1.seq (e2.seq (e3.seq (e4.seq hloop)))).mono (by omega)
  rw [hμx4] at eAll
  exact eAll.mono (by omega)


end Papers.arxiv_2502_17600
