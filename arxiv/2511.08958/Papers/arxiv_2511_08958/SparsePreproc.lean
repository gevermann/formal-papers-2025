module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Tanzeem Rahat, Md. Manzurul Hasan,
   Sadia Sharmin, "The Longest Common Bitonic Subsequence: Match-Sensitive Algorithms and
   Conditional Hardness", arXiv:2511.08958, https://arxiv.org/abs/2511.08958. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2511_08958.RangeTree2D
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 & Lemma `lem:topo`: Sparse-DAG Pre-processing and Topological Ordering

This module formalizes Section 3.1 (`sec:preprocSparse`, `main.tex:787-804, 842-856`) and
Lemma `lem:topo` (`main.tex:1073-1087`) of `arXiv:2511.08958`:

* `SparseVertex`, `SparsePreproc`, `sparsePreproc`: enumerates all `M = Fintype.card (MatchPos A B)`
  matching pairs by sorting `A`-indices via upstream `Cslib.Algorithms.Lean.TimeM.mergeSort` and
  binary-searching each `B[j]` via upstream `Cslib.Algorithms.Lean.lowerBound`, sorts `MATCHES`
  lexicographically by `(i ↑, j ↑)`, and computes 0-based compressed ranks `rJ0 < maxJ ≤ M` and
  `rV0 < maxV ≤ M` in `O((n + m) log(n + 2) + M log(M + 2))` time and `O(n + M)` space.
* `sparseDAG_topo_forward` and `sparseDAG_topo_backward` (**Lemma `lem:topo`**,
  `main.tex:1073-1078`): establish `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder` for both passes
  and prove the exact 2-D dominance equivalence with `incEdge` and `decEdge`.
-/

public section

namespace Papers.arxiv_2511_08958

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.Algorithms.Lean.DFS
open scoped List

section SparsePreprocSec

variable {α : Type*} [LinearOrder α]

/-! ### Logarithmic & `Type 0` Index-Order Helpers -/

theorem log2_le_clog2 (k : ℕ) : Nat.log 2 k ≤ Nat.clog 2 k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk
    have h2 : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by decide) k
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans h1 h2)

/-- `Type 0` index wrapper into `A`, ordered lexicographically by `(A[idx], idx)` so upstream
`Cslib.Algorithms.Lean.TimeM.mergeSort` applies uniformly for any universe `α : Type*`. -/
@[ext]
private structure AIndex (A : List α) where
  idx : Fin A.length

omit [LinearOrder α] in
private local instance instDecidableEqAIndex {A : List α} : DecidableEq (AIndex A) := fun u v ↦
  if h : u.idx = v.idx then isTrue (AIndex.ext h)
  else isFalse (fun heq ↦ h (congrArg AIndex.idx heq))

private def aIndexKey {A : List α} (x : AIndex A) : α ×ₗ Fin A.length :=
  toLex (A[x.idx], x.idx)

omit [LinearOrder α] in
private theorem aIndexKey_injective {A : List α} : Function.Injective (@aIndexKey α A) := by
  intro x y h
  have hi : x.idx = y.idx := (Prod.mk.inj (toLex.injective h)).2
  cases x; cases y; congr

private local instance instLinearOrderAIndex {A : List α} : LinearOrder (AIndex A) :=
  LinearOrder.lift' aIndexKey aIndexKey_injective

private theorem aIndex_le_iff {A : List α} {x y : AIndex A} :
    x ≤ y ↔ A[x.idx] < A[y.idx] ∨ (A[x.idx] = A[y.idx] ∧ x.idx ≤ y.idx) :=
  Prod.Lex.toLex_le_toLex

private theorem aIndex_val_le_of_le {A : List α} {x y : AIndex A} (h : x ≤ y) :
    A[x.idx] ≤ A[y.idx] := by
  rcases aIndex_le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Deduplicate adjacent `AIndex A` entries having equal `A`-values in linear time. -/
private def dedupSortedAIndex {A : List α} : List (AIndex A) → List (AIndex A)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if A[x.idx] = A[y.idx] then dedupSortedAIndex (y :: rest)
    else x :: dedupSortedAIndex (y :: rest)

private theorem dedupSortedAIndex_mem_val {A : List α} {l : List (AIndex A)} :
    ∀ a : α, (∃ x ∈ dedupSortedAIndex l, A[x.idx] = a) ↔ (∃ x ∈ l, A[x.idx] = a) := by
  induction l with
  | nil => intro a; simp [dedupSortedAIndex]
  | cons x tl ih =>
    cases tl with
    | nil => intro a; simp [dedupSortedAIndex]
    | cons y rest =>
      intro a
      simp only [dedupSortedAIndex]
      split_ifs with hxy
      · rw [ih a]
        constructor
        · rintro ⟨z, hz, hza⟩; exact ⟨z, List.mem_cons_of_mem _ hz, hza⟩
        · rintro ⟨z, hz, hza⟩
          rcases List.mem_cons.mp hz with rfl | htl
          · exact ⟨y, List.mem_cons_self .., hxy.symm.trans hza⟩
          · exact ⟨z, htl, hza⟩
      · constructor
        · rintro ⟨z, hz, hza⟩
          rcases List.mem_cons.mp hz with hzx | htl
          · exact ⟨x, List.mem_cons_self .., hzx ▸ hza⟩
          · obtain ⟨w, hw, hwa⟩ := (ih a).mp ⟨z, htl, hza⟩
            exact ⟨w, List.mem_cons_of_mem _ hw, hwa⟩
        · rintro ⟨z, hz, hza⟩
          rcases List.mem_cons.mp hz with hzx | htl
          · exact ⟨x, List.mem_cons_self .., hzx ▸ hza⟩
          · obtain ⟨w, hw, hwa⟩ := (ih a).mpr ⟨z, htl, hza⟩
            exact ⟨w, List.mem_cons_of_mem _ hw, hwa⟩

private theorem dedupSortedAIndex_length_le {A : List α} (l : List (AIndex A)) :
    (dedupSortedAIndex l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupSortedAIndex]
  | cons x tl ih =>
    cases tl with
    | nil => simp [dedupSortedAIndex]
    | cons y rest =>
      simp only [dedupSortedAIndex]
      split_ifs
      · exact le_trans ih (Nat.le_succ _)
      · simp only [List.length_cons]; exact Nat.succ_le_succ ih

private theorem dedupSortedAIndex_strictMono {A : List α} {l : List (AIndex A)}
    (hl : l.Pairwise (· ≤ ·)) :
    ((dedupSortedAIndex l).map fun x ↦ A[x.idx]).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSortedAIndex]
  | cons x tl ih =>
    cases tl with
    | nil => simp [dedupSortedAIndex]
    | cons y rest =>
      simp only [dedupSortedAIndex]
      have htl : (y :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl).2
      split_ifs with hxy
      · exact ih htl
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih htl⟩
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        obtain ⟨w', hw', hweq⟩ := (dedupSortedAIndex_mem_val A[w.idx]).mp ⟨w, hw, rfl⟩
        have hxy_lt : A[x.idx] < A[y.idx] :=
          lt_of_le_of_ne (aIndex_val_le_of_le ((List.pairwise_cons.mp hl).1 y
            (List.mem_cons_self ..))) hxy
        rcases List.mem_cons.mp hw' with rfl | hrest
        · exact hweq ▸ hxy_lt
        · exact hweq ▸ lt_of_lt_of_le hxy_lt
            (aIndex_val_le_of_le ((List.pairwise_cons.mp htl).1 w' hrest))

/-- Rank lookup in a strictly sorted `ℕ` array via upstream `Cslib.Algorithms.Lean.lowerBound`. -/
private def natLowerBound (arr : Array ℕ) (q : ℕ) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound
    (fun k ↦ if h : k < arr.size then decide (arr[k] < q) else false) 0 arr.size

private theorem natLowerBound_spec {arr : Array ℕ} (hstrict : arr.toList.Pairwise (· < ·)) (q : ℕ) :
    natLowerBound arr q ≤ arr.size ∧
    (∀ k (hk : k < arr.size), k < natLowerBound arr q ↔ arr[k] < q) := by
  set t : ℕ → Bool := fun k ↦ if h : k < arr.size then decide (arr[k] < q) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', ↓reduceDIte, decide_eq_true_eq] at htm'
    simp only [t, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases lt_or_eq_of_le hmm' with hlt | rfl
    · exact lt_trans (List.pairwise_iff_getElem.mp hstrict m m' hm hm' hlt) htm'
    · exact htm'
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec t (lo := 0) (hi := arr.size) hmono
  dsimp only [natLowerBound]
  refine ⟨by simpa using hspec.2.1, fun k hk ↦ ⟨fun hkl ↦ ?_, fun hlt ↦ ?_⟩⟩
  · simpa [t, hk] using hspec.2.2.1 k (Nat.zero_le _) hkl
  · by_contra hge
    have ht := hspec.2.2.2 k (Nat.le_of_not_lt hge) hk
    simp only [t, hk, ↓reduceDIte, decide_eq_false_iff_not] at ht
    exact ht hlt

private theorem natLowerBound_getElem_eq {arr : Array ℕ}
    (hstrict : arr.toList.Pairwise (· < ·)) {q : ℕ} (hq : q ∈ arr.toList) :
    ∃ hlt : natLowerBound arr q < arr.size, arr[natLowerBound arr q]'hlt = q := by
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hq
  have hidx_sz : idx < arr.size := by simpa using hidx_lt
  have hspec := natLowerBound_spec hstrict q
  set pos := natLowerBound arr q
  have hpos_eq : pos = idx := by
    apply le_antisymm
    · by_contra hgt
      have hlt : arr[idx] < q := (hspec.2 idx hidx_sz).mp (Nat.lt_of_not_le hgt)
      have hget' : arr[idx] = q := hget
      exact lt_irrefl q (hget' ▸ hlt)
    · by_contra hlt_p
      have hpos_sz : pos < arr.size := lt_of_lt_of_le (Nat.lt_of_not_le hlt_p) (le_of_lt hidx_sz)
      have hlt_arr : arr[pos] < arr[idx] :=
        List.pairwise_iff_getElem.mp hstrict pos idx hpos_sz hidx_sz (Nat.lt_of_not_le hlt_p)
      have hget' : arr[idx] = q := hget
      have hlt_pos : pos < pos := (hspec.2 pos hpos_sz).mpr (hget' ▸ hlt_arr)
      exact Nat.lt_irrefl _ hlt_pos
  exact ⟨hpos_eq ▸ hidx_sz, by simpa [hpos_eq] using hget⟩

private theorem natLowerBound_lt_iff {arr : Array ℕ}
    (hstrict : arr.toList.Pairwise (· < ·)) {x y : ℕ}
    (hx : x ∈ arr.toList) (hy : y ∈ arr.toList) :
    natLowerBound arr x < natLowerBound arr y ↔ x < y := by
  obtain ⟨hlx, hgx⟩ := natLowerBound_getElem_eq hstrict hx
  obtain ⟨hly, hgy⟩ := natLowerBound_getElem_eq hstrict hy
  constructor
  · intro hlt
    have := List.pairwise_iff_getElem.mp hstrict (natLowerBound arr x) (natLowerBound arr y)
      (by simpa using hlx) (by simpa using hly) hlt
    simp only [Array.getElem_toList, hgx, hgy] at this
    exact this
  · intro hlt
    exact (natLowerBound_spec hstrict y).2 (natLowerBound arr x) hlx |>.mpr (hgx.symm ▸ hlt)

/-- Rank lookup of `q : α` in an array `arr : Array (AIndex A)` whose `A`-values are strictly
increasing, using upstream `Cslib.Algorithms.Lean.lowerBound`. -/
private def valLowerBound {A : List α} (arr : Array (AIndex A)) (q : α) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound
    (fun k ↦ if h : k < arr.size then decide (A[arr[k].idx] < q) else false) 0 arr.size

private theorem valLowerBound_spec {A : List α} {arr : Array (AIndex A)}
    (hstrict : (arr.toList.map fun x ↦ A[x.idx]).Pairwise (· < ·)) (q : α) :
    valLowerBound arr q ≤ arr.size ∧
    (∀ k (hk : k < arr.size), k < valLowerBound arr q ↔ A[arr[k].idx] < q) := by
  set t : ℕ → Bool := fun k ↦ if h : k < arr.size then decide (A[arr[k].idx] < q) else false
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < arr.size → t m' = true → t m = true := by
    intro m m' _ hmm' hm' htm'
    have hm : m < arr.size := lt_of_le_of_lt hmm' hm'
    simp only [t, hm', ↓reduceDIte, decide_eq_true_eq] at htm'
    simp only [t, hm, ↓reduceDIte, decide_eq_true_eq]
    rcases lt_or_eq_of_le hmm' with hlt | rfl
    · have hlt_a := List.pairwise_iff_getElem.mp hstrict m m' (by simpa using hm)
        (by simpa using hm') hlt
      simp only [List.getElem_map, Array.getElem_toList] at hlt_a
      exact lt_trans hlt_a htm'
    · exact htm'
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec t (lo := 0) (hi := arr.size) hmono
  dsimp only [valLowerBound]
  refine ⟨by simpa [t] using hspec.2.1, fun k hk ↦ ⟨fun hkl ↦ ?_, fun hlt ↦ ?_⟩⟩
  · simpa [t, hk] using hspec.2.2.1 k (Nat.zero_le _) hkl
  · by_contra hge
    have ht := hspec.2.2.2 k (Nat.le_of_not_lt hge) hk
    simp only [t, hk, ↓reduceDIte, decide_eq_false_iff_not] at ht
    exact ht hlt

private theorem valLowerBound_getElem_eq {A : List α} {arr : Array (AIndex A)}
    (hstrict : (arr.toList.map fun x ↦ A[x.idx]).Pairwise (· < ·)) {q : α}
    (hq : ∃ x ∈ arr.toList, A[x.idx] = q) :
    ∃ hlt : valLowerBound arr q < arr.size, A[(arr[valLowerBound arr q]'hlt).idx] = q := by
  obtain ⟨x, hx_mem, hxq⟩ := hq
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hx_mem
  have hidx_sz : idx < arr.size := by simpa using hidx_lt
  have hidx_eq : arr[idx].idx = x.idx := congrArg AIndex.idx hget
  have hget_a : A[arr[idx].idx] = q :=
    (congrArg (fun i : Fin A.length ↦ A[i]) hidx_eq).trans hxq
  have hspec := valLowerBound_spec hstrict q
  set pos := valLowerBound arr q
  have hpos_eq : pos = idx := by
    apply le_antisymm
    · by_contra hgt
      have hlt : A[arr[idx].idx] < q := (hspec.2 idx hidx_sz).mp (Nat.lt_of_not_le hgt)
      exact lt_irrefl q (hget_a ▸ hlt)
    · by_contra hlt_p
      have hpos_sz : pos < arr.size := lt_of_lt_of_le (Nat.lt_of_not_le hlt_p) (le_of_lt hidx_sz)
      have hlt_a := List.pairwise_iff_getElem.mp hstrict pos idx (by simpa using hpos_sz)
        (by simpa using hidx_sz) (Nat.lt_of_not_le hlt_p)
      simp only [List.getElem_map, Array.getElem_toList] at hlt_a
      have hlt_pos : pos < pos := (hspec.2 pos hpos_sz).mpr (hget_a ▸ hlt_a)
      exact Nat.lt_irrefl _ hlt_pos
  have hlt_val : valLowerBound arr q < arr.size := by
    change pos < arr.size; rw [hpos_eq]; exact hidx_sz
  refine ⟨hlt_val, ?_⟩
  have hget_pos : (arr[valLowerBound arr q]'hlt_val).idx = arr[idx].idx :=
    congrArg (fun k : Fin arr.size ↦ arr[k.val].idx)
      (Fin.ext (a := ⟨valLowerBound arr q, hlt_val⟩) (b := ⟨idx, hidx_sz⟩) hpos_eq)
  exact (congrArg (fun i : Fin A.length ↦ A[i]) hget_pos).trans hget_a

private theorem valLowerBound_lt_iff {A : List α} {arr : Array (AIndex A)}
    (hstrict : (arr.toList.map fun x ↦ A[x.idx]).Pairwise (· < ·)) {x y : α}
    (hx : ∃ z ∈ arr.toList, A[z.idx] = x) (hy : ∃ z ∈ arr.toList, A[z.idx] = y) :
    valLowerBound arr x < valLowerBound arr y ↔ x < y := by
  obtain ⟨hlx, hgx⟩ := valLowerBound_getElem_eq hstrict hx
  obtain ⟨hly, hgy⟩ := valLowerBound_getElem_eq hstrict hy
  constructor
  · intro hlt
    have hlt_a := List.pairwise_iff_getElem.mp hstrict (valLowerBound arr x) (valLowerBound arr y)
      (by simpa using hlx) (by simpa using hly) hlt
    simp only [List.getElem_map, Array.getElem_toList, hgx, hgy] at hlt_a
    exact hlt_a
  · intro hlt
    exact (valLowerBound_spec hstrict y).2 (valLowerBound arr x) hlx |>.mpr (hgx.symm ▸ hlt)

/-! ### Section 3.1: Match Enumeration, Topological Ordering & Coordinate Compression -/

/-- A matching pair `(i, j)` annotated with its compressed 0-based column rank `rJ0 < maxJ` and
value rank `rV0 < maxV` (`main.tex:796-802`). The 1-based paper ranks are `rJ = rJ0 + 1` and
`rV = rV0 + 1`. -/
@[ext]
structure SparseVertex (A B : List α) where
  /-- Underlying match position `(i, j)` with `A[i] = B[j]`. -/
  pos : MatchPos A B
  /-- 0-based compressed rank of `j` in `[0, maxJ)`. -/
  rJ0 : ℕ
  /-- 0-based compressed rank of `A[i] = B[j]` in `[0, maxV)`. -/
  rV0 : ℕ

omit [LinearOrder α] in
instance instDecidableEqSparseVertex {A B : List α} : DecidableEq (SparseVertex A B) := fun u v ↦
  if h1 : u.pos = v.pos then
    if h2 : u.rJ0 = v.rJ0 then
      if h3 : u.rV0 = v.rV0 then isTrue (SparseVertex.ext h1 h2 h3)
      else isFalse (fun h ↦ h3 (congrArg SparseVertex.rV0 h))
    else isFalse (fun h ↦ h2 (congrArg SparseVertex.rJ0 h))
  else isFalse (fun h ↦ h1 (congrArg SparseVertex.pos h))

/-- Output of Section 3.1 pre-processing (`main.tex:787-804, 842-856`). -/
structure SparsePreproc (A B : List α) where
  /-- Topologically sorted (`i ↑, j ↑`) coordinate-compressed matching vertices. -/
  vertices : List (SparseVertex A B)
  /-- Number of distinct matched `B`-indices (`MAX_J ≤ M`). -/
  maxJ : ℕ
  /-- Number of distinct matched values (`≤ M`). -/
  maxV : ℕ

/-- Emit matching pairs `(arrA[k].idx, j)` for `k ∈ [lo, hi)` in `hi - lo` steps. -/
private def emitMatchSlice {A : List α} {m : ℕ} (arrA : Array (AIndex A)) (j : Fin m)
    (lo hi : ℕ) : TimeM Resource (List (Fin A.length ×ₗ Fin m)) :=
  if h : lo < hi then
    if hk : lo < arrA.size then do
      tickTime 1
      let rest ← emitMatchSlice arrA j (lo + 1) hi
      pure (toLex (arrA[lo].idx, j) :: rest)
    else pure []
  else pure []
termination_by hi - lo

omit [LinearOrder α] in
private theorem emitMatchSlice_spec {A : List α} {m : ℕ} (arrA : Array (AIndex A))
    (hnd : arrA.toList.Nodup) (j : Fin m) :
    ∀ (lo hi : ℕ), hi ≤ arrA.size →
      (emitMatchSlice arrA j lo hi).ret.Nodup ∧
      (∀ p : Fin A.length ×ₗ Fin m,
        p ∈ (emitMatchSlice arrA j lo hi).ret ↔
          ∃ k, lo ≤ k ∧ k < hi ∧ ∃ hk : k < arrA.size, p = toLex (arrA[k].idx, j)) ∧
      (emitMatchSlice arrA j lo hi).ret.length = hi - lo ∧
      (emitMatchSlice arrA j lo hi).time.time = hi - lo ∧
      (emitMatchSlice arrA j lo hi).time.peakSpace = 0 := by
  intro lo hi hhi
  induction hd : hi - lo generalizing lo with
  | zero =>
    rw [emitMatchSlice]
    have hnot : ¬(lo < hi) := by omega
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, List.nodup_nil,
      List.not_mem_nil, false_iff, List.length_nil, Resource.zero_time, Resource.zero_peakSpace]
    exact ⟨trivial, fun p ⟨k, hk1, hk2, _⟩ ↦ by omega, trivial, trivial, trivial⟩
  | succ d ih =>
    rw [emitMatchSlice]
    have hlt : lo < hi := by omega
    have hksz : lo < arrA.size := by omega
    simp only [hlt, hksz, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tickTime, Resource.add_time, Resource.add_peakSpace,
      Resource.zero_time, Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero]
    have hrec := ih (lo + 1) (by omega)
    refine ⟨List.nodup_cons.mpr ⟨?_, hrec.1⟩, fun p ↦ ?_, ?_, by omega, by simpa using hrec.2.2.2.2⟩
    · intro hmem
      obtain ⟨k, hk1, _, hks, heq⟩ := (hrec.2.1 _).mp hmem
      have hi_eq : arrA[lo].idx = arrA[k].idx := (Prod.mk.inj (toLex.injective heq)).1
      have ha_eq : arrA[lo] = arrA[k] := AIndex.ext hi_eq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hlo_eq : lo = k :=
        congrArg Fin.val (hinj (a₁ := ⟨lo, hksz⟩) (a₂ := ⟨k, hks⟩) (by simpa using ha_eq))
      omega
    · rw [List.mem_cons, hrec.2.1]
      constructor
      · rintro (rfl | ⟨k, hk1, hk2, hks, hp⟩)
        · exact ⟨lo, le_rfl, hlt, hksz, rfl⟩
        · exact ⟨k, by omega, hk2, hks, hp⟩
      · rintro ⟨k, hk1, hk2, hks, hp⟩
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · exact Or.inl hp
        · exact Or.inr ⟨k, hgt, hk2, hks, hp⟩
    · rw [List.length_cons, hrec.2.2.1]

/-- Scan `j ∈ List.finRange B.length`, binary-searching `arrA` for `[lo, hi)` of entries equal to
`B[j]` via upstream `Cslib.Algorithms.Lean.lowerBound`. -/
private def collectMatchesForB (A B : List α) (arrA : Array (AIndex A)) :
    List (Fin B.length) → TimeM Resource (List (Fin A.length ×ₗ Fin B.length))
  | [] => pure []
  | j :: js => do
    let predLt : ℕ → Bool :=
      fun k ↦ if h : k < arrA.size then decide (A[arrA[k].idx] < B[j]) else false
    let predLe : ℕ → Bool :=
      fun k ↦ if h : k < arrA.size then decide (A[arrA[k].idx] ≤ B[j]) else false
    let lo := Cslib.Algorithms.Lean.lowerBound predLt 0 arrA.size
    let hi := Cslib.Algorithms.Lean.lowerBound predLe 0 arrA.size
    tickTime (2 * (Nat.log 2 arrA.size + 1) + 1)
    let cur ← emitMatchSlice arrA j lo hi
    let rest ← collectMatchesForB A B arrA js
    pure (cur ++ rest)

private theorem collectMatchesForB_spec (A B : List α) (arrA : Array (AIndex A))
    (hsort : arrA.toList.Pairwise (· ≤ ·))
    (hperm : arrA.toList ~ (List.finRange A.length).map AIndex.mk) :
    ∀ (js : List (Fin B.length)), js.Nodup →
      let res := collectMatchesForB A B arrA js
      res.ret.Nodup ∧
      (∀ p : Fin A.length ×ₗ Fin B.length,
        p ∈ res.ret ↔ (ofLex p).2 ∈ js ∧ A[(ofLex p).1] = B[(ofLex p).2]) ∧
      res.time.time = js.length * (2 * (Nat.log 2 arrA.size + 1) + 1) + res.ret.length ∧
      res.time.peakSpace = 0 := by
  have hnodupA : arrA.toList.Nodup := by
    refine hperm.nodup_iff.mpr ?_
    exact (List.nodup_finRange A.length).map fun _ _ h ↦ congrArg AIndex.idx h
  intro js
  induction js with
  | nil =>
    intro _
    simp [collectMatchesForB]
  | cons j rest ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨hj_not, hrest_nd⟩
    have hih := ih hrest_nd
    simp only [collectMatchesForB, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, time_tickTime, Resource.add_time, Resource.add_peakSpace,
      Resource.zero_time, Resource.zero_peakSpace, Nat.add_zero, Nat.max_zero, Nat.zero_max]
    set predLt : ℕ → Bool :=
      fun k ↦ if h : k < arrA.size then decide (A[arrA[k].idx] < B[j]) else false
    set predLe : ℕ → Bool :=
      fun k ↦ if h : k < arrA.size then decide (A[arrA[k].idx] ≤ B[j]) else false
    have hmonoLt : ∀ m m', 0 ≤ m → m ≤ m' → m' < arrA.size → predLt m' = true →
        predLt m = true := by
      intro m m' _ hmm' hm' ht
      have hm : m < arrA.size := lt_of_le_of_lt hmm' hm'
      simp only [predLt, hm', ↓reduceDIte, decide_eq_true_eq] at ht
      simp only [predLt, hm, ↓reduceDIte, decide_eq_true_eq]
      rcases lt_or_eq_of_le hmm' with hlt | rfl
      · have hle := List.pairwise_iff_getElem.mp hsort m m' hm hm' hlt
        exact lt_of_le_of_lt (aIndex_val_le_of_le hle) ht
      · exact ht
    have hmonoLe : ∀ m m', 0 ≤ m → m ≤ m' → m' < arrA.size → predLe m' = true →
        predLe m = true := by
      intro m m' _ hmm' hm' ht
      have hm : m < arrA.size := lt_of_le_of_lt hmm' hm'
      simp only [predLe, hm', ↓reduceDIte, decide_eq_true_eq] at ht
      simp only [predLe, hm, ↓reduceDIte, decide_eq_true_eq]
      rcases lt_or_eq_of_le hmm' with hlt | rfl
      · have hle := List.pairwise_iff_getElem.mp hsort m m' hm hm' hlt
        exact le_trans (aIndex_val_le_of_le hle) ht
      · exact ht
    have hspecLt := Cslib.Algorithms.Lean.lowerBound_spec predLt (lo := 0) (hi := arrA.size) hmonoLt
    have hspecLe := Cslib.Algorithms.Lean.lowerBound_spec predLe (lo := 0) (hi := arrA.size) hmonoLe
    set lo := Cslib.Algorithms.Lean.lowerBound predLt 0 arrA.size
    set hi := Cslib.Algorithms.Lean.lowerBound predLe 0 arrA.size
    have hhi_le : hi ≤ arrA.size := by simpa using hspecLe.2.1
    have hslice := emitMatchSlice_spec arrA hnodupA j lo hi hhi_le
    have hk_iff : ∀ k (hk : k < arrA.size), (lo ≤ k ∧ k < hi) ↔ A[arrA[k].idx] = B[j] := by
      intro k hk
      constructor
      · rintro ⟨hklo, hkhi⟩
        have h1 : predLt k = false := hspecLt.2.2.2 k hklo hk
        have h2 : predLe k = true := hspecLe.2.2.1 k (Nat.zero_le _) hkhi
        simp only [predLt, hk, ↓reduceDIte, decide_eq_false_iff_not, not_lt] at h1
        simp only [predLe, hk, ↓reduceDIte, decide_eq_true_eq] at h2
        exact le_antisymm h2 h1
      · intro heq
        constructor
        · by_contra hlt
          have ht := hspecLt.2.2.1 k (Nat.zero_le _) (Nat.lt_of_not_le hlt)
          simp only [predLt, hk, ↓reduceDIte, decide_eq_true_eq] at ht
          exact lt_irrefl _ (heq ▸ ht)
        · by_contra hge
          have hf := hspecLe.2.2.2 k (Nat.le_of_not_lt hge) hk
          simp only [predLe, hk, ↓reduceDIte, decide_eq_false_iff_not] at hf
          exact hf (le_of_eq heq)
    have hcur_mem : ∀ p : Fin A.length ×ₗ Fin B.length,
        p ∈ (emitMatchSlice arrA j lo hi).ret ↔ (ofLex p).2 = j ∧ A[(ofLex p).1] = B[j] := by
      intro p
      rw [hslice.2.1]
      constructor
      · rintro ⟨k, hklo, hkhi, hksz, rfl⟩
        exact ⟨rfl, (hk_iff k hksz).mp ⟨hklo, hkhi⟩⟩
      · rintro ⟨hp2, hpeq⟩
        have hmem_in : AIndex.mk (ofLex p).1 ∈ arrA.toList := by
          rw [hperm.mem_iff]
          exact List.mem_map.mpr ⟨(ofLex p).1, List.mem_finRange _, rfl⟩
        obtain ⟨k, hk_lt, hget⟩ := List.mem_iff_getElem.mp hmem_in
        have hksz : k < arrA.size := by simpa using hk_lt
        have hget' : arrA[k] = AIndex.mk (ofLex p).1 := hget
        have hfst : A[arrA[k].idx] = B[j] :=
          (congrArg (fun i : Fin A.length ↦ A[i]) (congrArg AIndex.idx hget')).trans hpeq
        have ⟨hklo, hkhi⟩ := (hk_iff k hksz).mpr hfst
        refine ⟨k, hklo, hkhi, hksz, ?_⟩
        apply ofLex.injective
        apply Prod.ext
        · exact (congrArg AIndex.idx hget').symm
        · exact hp2
    refine ⟨List.nodup_append.mpr ⟨hslice.1, hih.1, fun p hp1 q hq2 heq ↦ ?_⟩, fun p ↦ ?_, ?_, ?_⟩
    · subst heq
      have hj1 : (ofLex p).2 = j := (hcur_mem p).mp hp1 |>.1
      have hj2 : (ofLex p).2 ∈ rest := (hih.2.1 p).mp hq2 |>.1
      exact hj_not (hj1 ▸ hj2)
    · simp only [List.mem_append, List.mem_cons, hcur_mem, hih.2.1]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨hr, h⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hr, h⟩
      · rintro ⟨rfl | hr, h⟩
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨hr, h⟩
    · simp only [List.length_cons, List.length_append]
      rw [hslice.2.2.2.1, hih.2.2.1, hslice.2.2.1]
      ring
    · rw [hslice.2.2.2.2, hih.2.2.2]; rfl

/-- Section 3.1 pre-processing (`main.tex:787-804, 842-856`), instrumented in `TimeM Resource`:
enumerates all matching pairs via `mergeSort` on `A` + `lowerBound` on `B`, sorts `MATCHES`
lexicographically by `(i ↑, j ↑)`, and computes compressed 0-based ranks `(rJ0, rV0)`. -/
def sparsePreproc (A B : List α) : TimeM Resource (SparsePreproc A B) :=
  let n := A.length
  let idxA : List (AIndex A) := (List.finRange n).map AIndex.mk
  let sortA := Cslib.Algorithms.Lean.TimeM.mergeSort idxA
  let arrA := sortA.ret.toArray
  let collectRes := collectMatchesForB A B arrA (List.finRange B.length)
  let M := collectRes.ret.length
  let sortM := Cslib.Algorithms.Lean.TimeM.mergeSort collectRes.ret
  let sortedMatches : List (MatchPos A B) :=
    sortM.ret.filterMap fun p ↦
      if h : A[(ofLex p).1] = B[(ofLex p).2] then some ⟨(ofLex p).1, (ofLex p).2, h⟩ else none
  let sortJs := Cslib.Algorithms.Lean.TimeM.mergeSort (sortedMatches.map fun v ↦ v.j.val)
  let jsArr := (dedupSorted sortJs.ret).toArray
  let sortVals := Cslib.Algorithms.Lean.TimeM.mergeSort (sortedMatches.map fun v ↦ AIndex.mk v.i)
  let valsArr := (dedupSortedAIndex sortVals.ret).toArray
  let verts : List (SparseVertex A B) :=
    sortedMatches.map fun v ↦
      ⟨v, natLowerBound jsArr v.j.val, valLowerBound valsArr v.val⟩
  let totalTime :=
    n + sortA.time + collectRes.time.time + sortM.time + M +
      (M + sortJs.time + M) + (M + sortVals.time + M) +
      M * (Nat.log 2 jsArr.size + 1 + (Nat.log 2 valsArr.size + 1))
  let peakSp := 4 * n + 6 * M
  ⟨⟨verts, jsArr.size, valsArr.size⟩, ⟨totalTime, peakSp⟩⟩

/-- Full functional specification and `O((n + m) log(n + 2) + M log(M + 2))` time / `O(n + M)`
space bounds for Section 3.1 pre-processing (`sparsePreproc`). -/
theorem sparsePreproc_spec (A B : List α) :
    let res := sparsePreproc A B
    let pp := res.ret
    let M := Fintype.card (MatchPos A B)
    (pp.vertices.map (·.pos)).Nodup ∧
    (∀ v : MatchPos A B, v ∈ pp.vertices.map (·.pos)) ∧
    pp.vertices.length = M ∧
    pp.vertices.Pairwise
      (fun u v ↦ u.pos.i < v.pos.i ∨ (u.pos.i = v.pos.i ∧ u.pos.j < v.pos.j)) ∧
    pp.maxJ ≤ M ∧ pp.maxV ≤ M ∧
    (∀ u ∈ pp.vertices, u.rJ0 < pp.maxJ ∧ u.rV0 < pp.maxV) ∧
    (∀ u ∈ pp.vertices, ∀ v ∈ pp.vertices,
      (u.rJ0 < v.rJ0 ↔ u.pos.j < v.pos.j) ∧ (u.rV0 < v.rV0 ↔ u.pos.val < v.pos.val)) ∧
    res.time.time ≤
      (A.length + 3 * B.length) * (Nat.clog 2 (A.length + 2) + 2) +
        5 * M * (Nat.clog 2 (M + 2) + 2) ∧
    res.time.peakSpace ≤ 4 * A.length + 6 * M := by
  dsimp only [sparsePreproc]
  set n := A.length
  set idxA : List (AIndex A) := (List.finRange n).map AIndex.mk
  set sortA := Cslib.Algorithms.Lean.TimeM.mergeSort idxA
  set arrA := sortA.ret.toArray
  have hsortA := Cslib.Algorithms.Lean.TimeM.mergeSort_correct idxA
  have hsortA_t := Cslib.Algorithms.Lean.TimeM.mergeSort_time idxA
  have hidxA_len : idxA.length = n := by simp [idxA]
  have harrA_sz : arrA.size = n := by
    rw [show arrA.size = sortA.ret.length from List.size_toArray, hsortA.2.length_eq, hidxA_len]
  have hcollect := collectMatchesForB_spec A B arrA hsortA.1 hsortA.2
    (List.finRange B.length) (List.nodup_finRange B.length)
  set collectRes := collectMatchesForB A B arrA (List.finRange B.length)
  set sortM := Cslib.Algorithms.Lean.TimeM.mergeSort collectRes.ret
  have hsortM := Cslib.Algorithms.Lean.TimeM.mergeSort_correct collectRes.ret
  have hsortM_t := Cslib.Algorithms.Lean.TimeM.mergeSort_time collectRes.ret
  have hsortM_nd : sortM.ret.Nodup := hsortM.2.nodup_iff.mpr hcollect.1
  have hsortM_mem : ∀ p : Fin A.length ×ₗ Fin B.length,
      p ∈ sortM.ret ↔ A[(ofLex p).1] = B[(ofLex p).2] := by
    intro p
    rw [hsortM.2.mem_iff, hcollect.2.1 p]
    simp
  have hsortM_strict : sortM.ret.Pairwise (· < ·) := by
    have hle : sortM.ret.Pairwise (· ≤ ·) := hsortM.1
    have hne := List.pairwise_iff_getElem.mp hsortM_nd
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hle a b ha hb hab) (hne a b ha hb hab)
  set fMap : Fin A.length ×ₗ Fin B.length → Option (MatchPos A B) :=
    fun p ↦ if h : A[(ofLex p).1] = B[(ofLex p).2] then some ⟨(ofLex p).1, (ofLex p).2, h⟩ else none
  set sortedMatches := sortM.ret.filterMap fMap
  have hsm_len : sortedMatches.length = sortM.ret.length := by
    have hgen : ∀ l : List (Fin A.length ×ₗ Fin B.length),
        (∀ p ∈ l, A[(ofLex p).1] = B[(ofLex p).2]) → (l.filterMap fMap).length = l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons hd tl ih =>
        intro hall
        have hhd := hall hd (List.mem_cons_self ..)
        simp only [List.filterMap_cons, fMap, hhd, ↓reduceDIte, List.length_cons]
        exact congrArg Nat.succ (ih fun p hp ↦ hall p (List.mem_cons_of_mem _ hp))
    exact hgen sortM.ret (fun p hp ↦ (hsortM_mem p).mp hp)
  have hsm_mem : ∀ v : MatchPos A B, v ∈ sortedMatches := by
    intro v
    refine List.mem_filterMap.mpr ⟨toLex (v.i, v.j), (hsortM_mem _).mpr v.eq, ?_⟩
    simp only [fMap, ofLex_toLex, v.eq, ↓reduceDIte]
  have hsm_pw : sortedMatches.Pairwise
      (fun u v ↦ u.i < v.i ∨ (u.i = v.i ∧ u.j < v.j)) := by
    have hgen : ∀ l : List (Fin A.length ×ₗ Fin B.length),
        l.Pairwise (· < ·) → (l.filterMap fMap).Pairwise
          (fun u v ↦ u.i < v.i ∨ (u.i = v.i ∧ u.j < v.j)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hpw
        rcases List.pairwise_cons.mp hpw with ⟨hhead, htl⟩
        simp only [List.filterMap_cons]
        cases hopt : fMap hd with
        | none => exact ih htl
        | some u =>
          rw [List.pairwise_cons]
          refine ⟨fun v hv ↦ ?_, ih htl⟩
          rcases List.mem_filterMap.mp hv with ⟨q, hq_tl, hq_opt⟩
          have hlt := hhead q hq_tl
          simp only [fMap] at hopt hq_opt
          split_ifs at hopt with hequ
          split_ifs at hq_opt with heqq
          cases Option.some.inj hopt
          cases Option.some.inj hq_opt
          exact Prod.Lex.lt_iff.mp hlt
    exact hgen sortM.ret hsortM_strict
  have hsm_nd : sortedMatches.Nodup := by
    refine hsm_pw.imp fun {u v} huv heq ↦ ?_
    subst heq
    rcases huv with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hM_eq : sortedMatches.length = Fintype.card (MatchPos A B) := by
    have hperm_univ : sortedMatches ~ (Finset.univ : Finset (MatchPos A B)).toList :=
      (List.perm_ext_iff_of_nodup hsm_nd (Finset.nodup_toList _)).mpr fun v ↦
        ⟨fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ v), fun _ ↦ hsm_mem v⟩
    rw [hperm_univ.length_eq, Finset.length_toList, Finset.card_univ]
  have hcol_len : collectRes.ret.length = Fintype.card (MatchPos A B) := by
    rw [← hM_eq, hsm_len, hsortM.2.length_eq]
  set sortJs := Cslib.Algorithms.Lean.TimeM.mergeSort (sortedMatches.map fun v ↦ v.j.val)
  set jsArr := (dedupSorted sortJs.ret).toArray
  have hsortJs := Cslib.Algorithms.Lean.TimeM.mergeSort_correct (sortedMatches.map fun v ↦ v.j.val)
  have hsortJs_t := Cslib.Algorithms.Lean.TimeM.mergeSort_time (sortedMatches.map fun v ↦ v.j.val)
  have hjs_strict : jsArr.toList.Pairwise (· < ·) := dedupSorted_strictMono hsortJs.1
  have hjs_le : jsArr.size ≤ Fintype.card (MatchPos A B) := by
    calc jsArr.size = (dedupSorted sortJs.ret).length := by simp [jsArr]
      _ ≤ sortJs.ret.length := dedupSorted_length_le _
      _ = sortedMatches.length := by rw [hsortJs.2.length_eq, List.length_map]
      _ = Fintype.card (MatchPos A B) := hM_eq
  have hjs_mem : ∀ v : MatchPos A B, v.j.val ∈ jsArr.toList := by
    intro v
    change v.j.val ∈ dedupSorted sortJs.ret
    rw [dedupSorted_mem, hsortJs.2.mem_iff]
    exact List.mem_map.mpr ⟨v, hsm_mem v, rfl⟩
  set sortVals := Cslib.Algorithms.Lean.TimeM.mergeSort (sortedMatches.map fun v ↦ AIndex.mk v.i)
  set valsArr := (dedupSortedAIndex sortVals.ret).toArray
  have hsortVals :=
    Cslib.Algorithms.Lean.TimeM.mergeSort_correct (sortedMatches.map fun v ↦ AIndex.mk v.i)
  have hsortVals_t :=
    Cslib.Algorithms.Lean.TimeM.mergeSort_time (sortedMatches.map fun v ↦ AIndex.mk v.i)
  have hvals_strict : (valsArr.toList.map fun x ↦ A[x.idx]).Pairwise (· < ·) :=
    dedupSortedAIndex_strictMono hsortVals.1
  have hvals_le : valsArr.size ≤ Fintype.card (MatchPos A B) := by
    calc valsArr.size = (dedupSortedAIndex sortVals.ret).length := by simp [valsArr]
      _ ≤ sortVals.ret.length := dedupSortedAIndex_length_le _
      _ = sortedMatches.length := by rw [hsortVals.2.length_eq, List.length_map]
      _ = Fintype.card (MatchPos A B) := hM_eq
  have hvals_mem : ∀ v : MatchPos A B, ∃ x ∈ valsArr.toList, A[x.idx] = v.val := by
    intro v
    exact (dedupSortedAIndex_mem_val v.val).mpr
      ⟨AIndex.mk v.i, (hsortVals.2.mem_iff).mpr (List.mem_map.mpr ⟨v, hsm_mem v, rfl⟩), rfl⟩
  set verts : List (SparseVertex A B) :=
    sortedMatches.map fun v ↦ ⟨v, natLowerBound jsArr v.j.val, valLowerBound valsArr v.val⟩
  have hmap_pos : verts.map (·.pos) = sortedMatches := by
    dsimp only [verts]
    rw [List.map_map]
    exact List.map_id sortedMatches
  refine ⟨hmap_pos ▸ hsm_nd, fun v ↦ hmap_pos ▸ hsm_mem v,
    by dsimp only [verts]; rw [List.length_map, hM_eq],
    ?_, hjs_le, hvals_le, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr hsm_pw
  · intro u hu
    rcases List.mem_map.mp hu with ⟨v, _, rfl⟩
    exact ⟨(natLowerBound_getElem_eq hjs_strict (hjs_mem v)).1,
      (valLowerBound_getElem_eq hvals_strict (hvals_mem v)).1⟩
  · intro u hu v hv
    rcases List.mem_map.mp hu with ⟨u', _, rfl⟩
    rcases List.mem_map.mp hv with ⟨v', _, rfl⟩
    exact ⟨(natLowerBound_lt_iff hjs_strict (hjs_mem u') (hjs_mem v')).trans Fin.lt_def.symm,
      valLowerBound_lt_iff hvals_strict (hvals_mem u') (hvals_mem v')⟩
  · -- Time bound
    set M := Fintype.card (MatchPos A B)
    have hclog_n : Nat.clog 2 n ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have hlog_n : Nat.log 2 arrA.size ≤ Nat.clog 2 (n + 2) :=
      le_trans (harrA_sz ▸ log2_le_clog2 n) hclog_n
    have hclog_M : Nat.clog 2 M ≤ Nat.clog 2 (M + 2) := Nat.clog_mono_right 2 (by omega)
    have hlog_J : Nat.log 2 jsArr.size ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.log_mono_right hjs_le) (le_trans (log2_le_clog2 M) hclog_M)
    have hlog_V : Nat.log 2 valsArr.size ≤ Nat.clog 2 (M + 2) :=
      le_trans (Nat.log_mono_right hvals_le) (le_trans (log2_le_clog2 M) hclog_M)
    have ht_sortA : sortA.time ≤ n * Nat.clog 2 (n + 2) :=
      le_trans (by simpa [hidxA_len] using hsortA_t) (Nat.mul_le_mul_left n hclog_n)
    have ht_col : collectRes.time.time ≤
        B.length * (2 * Nat.clog 2 (n + 2) + 3) + M := by
      have hc := hcollect.2.2.1
      simp only [List.length_finRange, hcol_len] at hc
      have hmul : B.length * (2 * (Nat.log 2 arrA.size + 1) + 1) ≤
          B.length * (2 * Nat.clog 2 (n + 2) + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have ht_sortM : sortM.time ≤ M * Nat.clog 2 (M + 2) :=
      le_trans (by simpa [hcol_len] using hsortM_t) (Nat.mul_le_mul_left M hclog_M)
    have ht_sortJs : sortJs.time ≤ M * Nat.clog 2 (M + 2) :=
      le_trans (by simpa [List.length_map, hM_eq] using hsortJs_t) (Nat.mul_le_mul_left M hclog_M)
    have ht_sortVals : sortVals.time ≤ M * Nat.clog 2 (M + 2) :=
      le_trans (by simpa [List.length_map, hM_eq] using hsortVals_t) (Nat.mul_le_mul_left M hclog_M)
    have ht_rank : M * (Nat.log 2 jsArr.size + 1 + (Nat.log 2 valsArr.size + 1)) ≤
        M * (2 * Nat.clog 2 (M + 2) + 2) :=
      Nat.mul_le_mul_left M (by omega)
    have hcol_len' : collectRes.ret.length = M := hcol_len
    rw [hcol_len']
    have h1 : n + n * Nat.clog 2 (n + 2) + B.length * (2 * Nat.clog 2 (n + 2) + 3) ≤
        (n + 3 * B.length) * (Nat.clog 2 (n + 2) + 2) := by
      have hdist1 : (n + 3 * B.length) * (Nat.clog 2 (n + 2) + 2) =
          n * Nat.clog 2 (n + 2) + 2 * n + 3 * B.length * Nat.clog 2 (n + 2) + 6 * B.length := by
        ring
      have hdist2 : B.length * (2 * Nat.clog 2 (n + 2) + 3) =
          2 * B.length * Nat.clog 2 (n + 2) + 3 * B.length := by ring
      have hle_b : 2 * B.length * Nat.clog 2 (n + 2) ≤ 3 * B.length * Nat.clog 2 (n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : M + M * Nat.clog 2 (M + 2) + M +
        (M + M * Nat.clog 2 (M + 2) + M) + (M + M * Nat.clog 2 (M + 2) + M) +
        M * (2 * Nat.clog 2 (M + 2) + 2) ≤ 5 * M * (Nat.clog 2 (M + 2) + 2) := by
      have hdist : 5 * M * (Nat.clog 2 (M + 2) + 2) =
          5 * (M * Nat.clog 2 (M + 2)) + 10 * M := by ring
      have hdist2 : M * (2 * Nat.clog 2 (M + 2) + 2) =
          2 * (M * Nat.clog 2 (M + 2)) + 2 * M := by ring
      omega
    dsimp only [n] at ht_sortA ht_col h1
    omega
  · simp [hcol_len]

/-! ### Lemma `lem:topo` (`main.tex:1073-1078`): Topological Order via Upstream `DFS` -/

/-- Adjacency list of the increasing compatibility DAG `G_inc` (`main.tex:1053-1056`). -/
noncomputable def incAdj (A B : List α) (u : MatchPos A B) : List (MatchPos A B) :=
  (Finset.univ.filter (fun v : MatchPos A B ↦ incEdge u v)).toList

/-- Reverse-edge adjacency list for the decreasing half (`w → v` iff `decEdge v w`), so that
processing vertices in reverse topological order places every `decEdge`-successor before `v`
(`main.tex:1076-1078`). -/
noncomputable def decRevAdj (A B : List α) (w : MatchPos A B) : List (MatchPos A B) :=
  (Finset.univ.filter (fun v : MatchPos A B ↦ decEdge v w)).toList

private theorem mem_incAdj_iff (A B : List α) (u v : MatchPos A B) :
    Cslib.Algorithms.Lean.DFS.Edge (incAdj A B) u v ↔ incEdge u v := by
  simp [Cslib.Algorithms.Lean.DFS.Edge, incAdj]

private theorem mem_decRevAdj_iff (A B : List α) (w v : MatchPos A B) :
    Cslib.Algorithms.Lean.DFS.Edge (decRevAdj A B) w v ↔ decEdge v w := by
  simp [Cslib.Algorithms.Lean.DFS.Edge, decRevAdj]

private theorem sublist_pair_of_pairwise {β : Type*} {R : β → β → Prop}
    {l : List β} (hpw : l.Pairwise R) (hirr : ∀ x, ¬R x x)
    (hasym : ∀ x y, R x y → ¬R y x) {u v : β}
    (hu : u ∈ l) (hv : v ∈ l) (huv : R u v) : [u, v] <+ l := by
  induction l with
  | nil => simp at hu
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htl⟩
    rcases List.mem_cons.mp hu with hua | hu_tl
    · rcases List.mem_cons.mp hv with hva | hv_tl
      · rw [hua, hva] at huv; exact absurd huv (hirr a)
      · rw [hua]; exact List.Sublist.cons_cons a (List.singleton_sublist.mpr hv_tl)
    · rcases List.mem_cons.mp hv with hva | hv_tl
      · rw [hva] at huv; exact absurd huv (hasym a u (hhead u hu_tl))
      · exact List.Sublist.cons a (ih htl hu_tl hv_tl)

/-- **Lemma `lem:topo` — Forward half (`main.tex:1073-1076`)**:
1. The lexicographically sorted match list `(sparsePreproc A B).ret.vertices.map (·.pos)` is a
   valid `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder` for the increasing compatibility DAG
   `incAdj A B`.
2. For any split `pref ++ v :: suf = (sparsePreproc A B).ret.vertices`, a vertex `u` lies in
   `pref` with `u.rJ0 < v.rJ0 ∧ u.rV0 < v.rV0` iff `incEdge u.pos v.pos`. -/
theorem sparseDAG_topo_forward (A B : List α) :
    let pp := (sparsePreproc A B).ret
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (incAdj A B) (pp.vertices.map (·.pos)) ∧
    (∀ (pref suf : List (SparseVertex A B)) (v : SparseVertex A B),
      pp.vertices = pref ++ v :: suf →
      ∀ u ∈ pp.vertices,
        (u ∈ pref ∧ u.rJ0 < v.rJ0 ∧ u.rV0 < v.rV0) ↔ incEdge u.pos v.pos) := by
  have hsp := sparsePreproc_spec A B
  set pp := (sparsePreproc A B).ret
  have hpw_pos : (pp.vertices.map (·.pos)).Pairwise
      (fun u v ↦ u.i < v.i ∨ (u.i = v.i ∧ u.j < v.j)) := List.pairwise_map.mpr hsp.2.2.2.1
  refine ⟨⟨hsp.1, hsp.2.1, fun u v hedge ↦ ?_⟩, fun pref suf v hsplit u hu ↦ ?_⟩
  · have hinc : incEdge u v := (mem_incAdj_iff A B u v).mp hedge
    exact sublist_pair_of_pairwise hpw_pos
      (fun x hx ↦ by rcases hx with h | ⟨_, h⟩ <;> exact lt_irrefl _ h)
      (fun x y hxy hyx ↦ by
        rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyx with h2 | ⟨e2, h2⟩
        · exact lt_asymm h1 h2
        · rw [e2] at h1; exact lt_irrefl _ h1
        · rw [e1] at h2; exact lt_irrefl _ h2
        · exact lt_asymm h1 h2)
      (hsp.2.1 u) (hsp.2.1 v) (Or.inl (incEdge_iff.mp hinc).1)
  · have hv_mem : v ∈ pp.vertices := by rw [hsplit]; simp
    have hrank := hsp.2.2.2.2.2.2.2.1 u hu v hv_mem
    have hpw_split := hsp.2.2.2.1
    rw [hsplit] at hpw_split
    constructor
    · rintro ⟨hu_pref, hrj, hrv⟩
      have hord : u.pos.i < v.pos.i ∨ (u.pos.i = v.pos.i ∧ u.pos.j < v.pos.j) :=
        (List.pairwise_append.mp hpw_split).2.2 u hu_pref v (List.mem_cons_self ..)
      have hj : u.pos.j < v.pos.j := hrank.1.mp hrj
      have hval : u.pos.val < v.pos.val := hrank.2.mp hrv
      have hi : u.pos.i < v.pos.i := by
        rcases hord with h | ⟨heqi, _⟩
        · exact h
        · exfalso
          have : u.pos.val = v.pos.val := congrArg (fun k : Fin A.length ↦ A[k]) heqi
          exact lt_irrefl _ (this ▸ hval)
      exact incEdge_iff.mpr ⟨hi, hj, hval⟩
    · intro hinc
      rcases incEdge_iff.mp hinc with ⟨hi, hj, hval⟩
      refine ⟨?_, hrank.1.mpr hj, hrank.2.mpr hval⟩
      rw [hsplit] at hu
      rcases List.mem_append.mp hu with hpref | htail
      · exact hpref
      · exfalso
        rcases List.mem_cons.mp htail with rfl | hsuf
        · exact lt_irrefl _ hi
        · have hord :=
            (List.pairwise_cons.mp (List.pairwise_append.mp hpw_split).2.1).1 u hsuf
          rcases hord with h | ⟨heqi, _⟩
          · exact lt_asymm hi h
          · rw [heqi] at hi; exact lt_irrefl _ hi

/-- **Lemma `lem:topo` — Backward half (`main.tex:1076-1078`)**:
1. The reversed match list `(sparsePreproc A B).ret.vertices.reverse.map (·.pos)` is a valid
   `Cslib.Algorithms.Lean.DFS.IsTopologicalOrder` for the reversed decreasing DAG `decRevAdj A B`
   (every `decEdge`-successor `w` of `v` is processed before `v`).
2. With mirrored `j`-rank `rJHat0(u) = maxJ - 1 - u.rJ0`, for any split
   `pref ++ v :: suf = (sparsePreproc A B).ret.vertices.reverse`, a vertex `w` lies in `pref` with
   `rJHat0 w < rJHat0 v ∧ w.rV0 < v.rV0` iff `decEdge v.pos w.pos`. -/
theorem sparseDAG_topo_backward (A B : List α) :
    let pp := (sparsePreproc A B).ret
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (decRevAdj A B)
      (pp.vertices.reverse.map (·.pos)) ∧
    (∀ (pref suf : List (SparseVertex A B)) (v : SparseVertex A B),
      pp.vertices.reverse = pref ++ v :: suf →
      ∀ w ∈ pp.vertices,
        (w ∈ pref ∧ (pp.maxJ - 1 - w.rJ0) < (pp.maxJ - 1 - v.rJ0) ∧ w.rV0 < v.rV0) ↔
          decEdge v.pos w.pos) := by
  have hsp := sparsePreproc_spec A B
  set pp := (sparsePreproc A B).ret
  have hpw_rev : pp.vertices.reverse.Pairwise
      (fun u v ↦ v.pos.i < u.pos.i ∨ (v.pos.i = u.pos.i ∧ v.pos.j < u.pos.j)) :=
    List.pairwise_reverse.mpr hsp.2.2.2.1
  have hpw_pos : (pp.vertices.reverse.map (·.pos)).Pairwise
      (fun u v ↦ v.i < u.i ∨ (v.i = u.i ∧ v.j < u.j)) := List.pairwise_map.mpr hpw_rev
  have hnd_rev : (pp.vertices.reverse.map (·.pos)).Nodup := by
    rw [List.map_reverse, List.nodup_reverse]; exact hsp.1
  have hmem_rev : ∀ v : MatchPos A B, v ∈ pp.vertices.reverse.map (·.pos) := by
    intro v; rw [List.map_reverse, List.mem_reverse]; exact hsp.2.1 v
  refine ⟨⟨hnd_rev, hmem_rev, fun w v hedge ↦ ?_⟩, fun pref suf v hsplit w hw ↦ ?_⟩
  · have hdec : decEdge v w := (mem_decRevAdj_iff A B w v).mp hedge
    exact sublist_pair_of_pairwise hpw_pos
      (fun x hx ↦ by rcases hx with h | ⟨_, h⟩ <;> exact lt_irrefl _ h)
      (fun x y hxy hyx ↦ by
        rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyx with h2 | ⟨e2, h2⟩
        · exact lt_asymm h1 h2
        · rw [e2] at h1; exact lt_irrefl _ h1
        · rw [e1] at h2; exact lt_irrefl _ h2
        · exact lt_asymm h1 h2)
      (hmem_rev w) (hmem_rev v) (Or.inl (decEdge_iff.mp hdec).1)
  · have hv_mem : v ∈ pp.vertices := by
      have : v ∈ pp.vertices.reverse := by rw [hsplit]; simp
      exact List.mem_reverse.mp this
    have hv_lt : v.rJ0 < pp.maxJ := (hsp.2.2.2.2.2.2.1 v hv_mem).1
    have hw_lt : w.rJ0 < pp.maxJ := (hsp.2.2.2.2.2.2.1 w hw).1
    have hrank_vw := hsp.2.2.2.2.2.2.2.1 v hv_mem w hw
    have hrank_wv := hsp.2.2.2.2.2.2.2.1 w hw v hv_mem
    have hmir : (pp.maxJ - 1 - w.rJ0) < (pp.maxJ - 1 - v.rJ0) ↔ v.rJ0 < w.rJ0 := by omega
    have hpw_split := hpw_rev
    rw [hsplit] at hpw_split
    constructor
    · rintro ⟨hw_pref, hrj_hat, hrv⟩
      have hord : v.pos.i < w.pos.i ∨ (v.pos.i = w.pos.i ∧ v.pos.j < w.pos.j) :=
        (List.pairwise_append.mp hpw_split).2.2 w hw_pref v (List.mem_cons_self ..)
      have hj : v.pos.j < w.pos.j := hrank_vw.1.mp (hmir.mp hrj_hat)
      have hval : w.pos.val < v.pos.val := hrank_wv.2.mp hrv
      have hi : v.pos.i < w.pos.i := by
        rcases hord with h | ⟨heqi, _⟩
        · exact h
        · exfalso
          have : v.pos.val = w.pos.val := congrArg (fun k : Fin A.length ↦ A[k]) heqi
          exact lt_irrefl _ (this ▸ hval)
      exact decEdge_iff.mpr ⟨hi, hj, hval⟩
    · intro hdec
      rcases decEdge_iff.mp hdec with ⟨hi, hj, hval⟩
      refine ⟨?_, hmir.mpr (hrank_vw.1.mpr hj), hrank_wv.2.mpr hval⟩
      have hw_rev : w ∈ pp.vertices.reverse := List.mem_reverse.mpr hw
      rw [hsplit] at hw_rev
      rcases List.mem_append.mp hw_rev with hpref | htail
      · exact hpref
      · exfalso
        rcases List.mem_cons.mp htail with rfl | hsuf
        · exact lt_irrefl _ hi
        · have hord :=
            (List.pairwise_cons.mp (List.pairwise_append.mp hpw_split).2.1).1 w hsuf
          rcases hord with h | ⟨heqi, _⟩
          · exact lt_asymm hi h
          · rw [heqi] at hi; exact lt_irrefl _ hi

end SparsePreprocSec

end Papers.arxiv_2511_08958
