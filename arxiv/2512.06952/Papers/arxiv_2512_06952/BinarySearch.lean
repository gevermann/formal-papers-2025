module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06952.ResourceLattice
public import Mathlib.Data.Nat.Log

/-!
# Binary Search Case Study and Resource Bounds

Formalization of the recursive binary search pattern, functional correctness on sorted arrays,
and compositional resource bounds over `ℕ` and `MultiDimResource` from Mannucci and Thuro,
*Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities*
(`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.paperBinarySearch` and
  `Papers.arxiv_2512_06952.paperBinarySearch_index_counterexample`: faithful transcription of
  the source binary search snippet (using `Array.extract`) and a counterexample demonstrating
  the missing index offset in the upper branch.
- `Papers.arxiv_2512_06952.binarySearch`,
  `Papers.arxiv_2512_06952.IsSortedArray`,
  `Papers.arxiv_2512_06952.isSortedArray_extract`,
  `Papers.arxiv_2512_06952.binarySearch_spec_some`,
  `Papers.arxiv_2512_06952.binarySearch_complete`, and
  `Papers.arxiv_2512_06952.binarySearch_eq_some_iff_of_sorted`: repaired binary search with
  upper-branch index shifting, soundness on arbitrary arrays, and completeness on sorted arrays.
- `Papers.arxiv_2512_06952.binarySearchResource`,
  `Papers.arxiv_2512_06952.binarySearchCost`,
  `Papers.arxiv_2512_06952.binarySearchCost_bound_log`,
  `Papers.arxiv_2512_06952.binarySearchCost_bound_clog`,
  `Papers.arxiv_2512_06952.binarySearchMultiDimCost`, and
  `Papers.arxiv_2512_06952.binarySearchMultiDimCost_le`: cost-instrumented binary search over
  an arbitrary `ResourceLattice`, specialized to `ℕ` (`timeCostParams.appCost = 1`) and
  `MultiDimResource` (`multiDimCostParams.appCost = (1, 1, 1)`), with logarithmic bounds and
  concrete evaluation checks on `#[10, 20, 30]`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2512.06952v1`):
- Section 5: `paperBinarySearch` (adapted from `Array.slice`
  to `Array.extract`), `binarySearch`, and the logarithmic bound pattern.
- Section 7: instantiation to `L = ℕ` with bound `⌈log_2 n⌉ + 5` and
  portability to multi-dimensional lattices `(time, memory, depth)` (`MultiDimResource`) and gas
  budgets (`gasCostParams`).

## Formalization Notes

In Section 5 of `arXiv:2512.06952v1`, the `.gt` branch of the
`binarySearch` listing returns the recursive result on the upper slice directly without adding
the offset `mid + 1`, and uses `Array.slice` (written `Array.extract` in Lean 4). For example,
`paperBinarySearch #[10, 20, 30] 30 = some 0`, even though index `0` holds `10 ≠ 30` and `30`
appears at index `2` (`paperBinarySearch_index_counterexample`). The repaired definition
`binarySearch` shifts upper-branch results by `mid + 1` via `Option.map (mid + 1 + ·)`.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

section PaperSnippet

/-- Helper showing that a non-empty array has strictly positive size. -/
theorem size_pos_of_not_isEmpty {α : Type*} {arr : Array α} (h : ¬ arr.isEmpty) :
    0 < arr.size := by
  rw [Array.isEmpty_iff] at h
  exact Array.size_pos_iff.mpr h

/-- Faithful Lean 4 transcription of the paper's `binarySearch` snippet on `Array ℕ`, using
`Array.extract` and returning the upper-subarray recursive result without an index offset on
the `.gt` branch. -/
def paperBinarySearch (arr : Array ℕ) (target : ℕ) : Option ℕ :=
  if h : arr.isEmpty then none
  else
    have hpos : 0 < arr.size := size_pos_of_not_isEmpty h
    let mid := arr.size / 2
    have hmid : mid < arr.size := Nat.div_lt_self hpos (by decide)
    let pivot := arr[mid]'hmid
    match compare target pivot with
    | .eq => some mid
    | .lt => paperBinarySearch (arr.extract 0 mid) target
    | .gt => paperBinarySearch (arr.extract (mid + 1) arr.size) target
  termination_by arr.size
  decreasing_by
    · simp only [Array.size_extract]
      omega
    · simp only [Array.size_extract]
      omega

/-- Counterexample showing that the unshifted `.gt` branch of `paperBinarySearch` returns a
slice-relative index: on `#[10, 20, 30]` with target `30`, it returns `some 0`. -/
theorem paperBinarySearch_index_counterexample :
    paperBinarySearch #[10, 20, 30] 30 = some 0 := by
  rw [paperBinarySearch]
  have hempty : ¬ (#[10, 20, 30] : Array ℕ).isEmpty := by decide
  rw [dite_eq_right hempty]
  have hsub : (#[10, 20, 30] : Array ℕ).extract 2 3 = #[30] := by decide
  have hcmp1 : compare (30 : ℕ) ((#[10, 20, 30] : Array ℕ)[1]) = .gt := by decide
  dsimp only
  change (match compare (30 : ℕ) ((#[10, 20, 30] : Array ℕ)[1]) with
    | .eq => some 1
    | .lt => paperBinarySearch ((#[10, 20, 30] : Array ℕ).extract 0 1) 30
    | .gt => paperBinarySearch ((#[10, 20, 30] : Array ℕ).extract 2 3) 30) = some 0
  rw [hcmp1]
  dsimp only
  rw [hsub, paperBinarySearch]
  have hempty2 : ¬ (#[30] : Array ℕ).isEmpty := by decide
  rw [dite_eq_right hempty2]
  have hcmp2 : compare (30 : ℕ) ((#[30] : Array ℕ)[0]) = .eq := by decide
  dsimp only
  change (match compare (30 : ℕ) ((#[30] : Array ℕ)[0]) with
    | .eq => some 0
    | .lt => paperBinarySearch ((#[30] : Array ℕ).extract 0 0) 30
    | .gt => paperBinarySearch ((#[30] : Array ℕ).extract 1 1) 30) = some 0
  rw [hcmp2]

end PaperSnippet

section RepairedBinarySearch

/-- Repaired binary search on `Array ℕ`, shifting indices returned from the upper subarray
`arr.extract (mid + 1) arr.size` by `mid + 1`. -/
def binarySearch (arr : Array ℕ) (target : ℕ) : Option ℕ :=
  if h : arr.isEmpty then none
  else
    have hpos : 0 < arr.size := size_pos_of_not_isEmpty h
    let mid := arr.size / 2
    have hmid : mid < arr.size := Nat.div_lt_self hpos (by decide)
    let pivot := arr[mid]'hmid
    match compare target pivot with
    | .eq => some mid
    | .lt => binarySearch (arr.extract 0 mid) target
    | .gt => (binarySearch (arr.extract (mid + 1) arr.size) target).map (mid + 1 + ·)
  termination_by arr.size
  decreasing_by
    · simp only [Array.size_extract]
      omega
    · simp only [Array.size_extract]
      omega

/-- Predicate asserting that an `Array ℕ` is sorted in non-decreasing order. -/
def IsSortedArray (arr : Array ℕ) : Prop :=
  ∀ i j, (hij : i < j) → (hj : j < arr.size) →
    arr[i]'(Nat.lt_trans hij hj) ≤ arr[j]'hj

/-- Definitional unfolding lemma for `IsSortedArray`. -/
theorem isSortedArray_def (arr : Array ℕ) :
    IsSortedArray arr ↔
      ∀ i j, (hij : i < j) → (hj : j < arr.size) →
        arr[i]'(Nat.lt_trans hij hj) ≤ arr[j]'hj :=
  Iff.rfl

/-- Characterization of `IsSortedArray` using non-strict index inequality `i ≤ j`. -/
theorem isSortedArray_iff_le (arr : Array ℕ) :
    IsSortedArray arr ↔
      ∀ i j, (hij : i ≤ j) → (hj : j < arr.size) →
        arr[i]'(Nat.lt_of_le_of_lt hij hj) ≤ arr[j]'hj := by
  constructor
  · intro h i j hij hj
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact h i j hlt hj
  · intro h i j hij hj
    exact h i j (Nat.le_of_lt hij) hj

/-- Any extracted slice `arr.extract start stop` of a sorted array is sorted. -/
theorem isSortedArray_extract {arr : Array ℕ} (h : IsSortedArray arr) (start stop : ℕ) :
    IsSortedArray (arr.extract start stop) := by
  intro i j hij hj
  have hsize : (arr.extract start stop).size = min stop arr.size - start :=
    Array.size_extract
  have hj' : start + j < arr.size := by
    rw [hsize] at hj
    omega
  have hi' : start + i < arr.size := by omega
  have hget_i : (arr.extract start stop)[i]'(Nat.lt_trans hij hj) = arr[start + i]'hi' :=
    Array.getElem_extract _
  have hget_j : (arr.extract start stop)[j]'hj = arr[start + j]'hj' :=
    Array.getElem_extract _
  rw [hget_i, hget_j]
  exact h (start + i) (start + j) (by omega) hj'

/-- Witness that `#[10, 20, 30]` is sorted, index `0` does not hold `30`, and index `2`
holds `30`, completing the counterexample diagnosis for `paperBinarySearch`. -/
theorem paperBinarySearch_counterexample_diagnosis :
    IsSortedArray #[10, 20, 30] ∧
      (#[10, 20, 30] : Array ℕ)[0] ≠ 30 ∧
      (#[10, 20, 30] : Array ℕ)[2] = 30 := by
  refine ⟨?_, by decide, by decide⟩
  intro i j hij hj
  have hj3 : j < 3 := by simpa using hj
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    first
    | omega
    | exact show (10 : ℕ) ≤ 20 by decide
    | exact show (10 : ℕ) ≤ 30 by decide
    | exact show (20 : ℕ) ≤ 30 by decide

/-- Functional soundness of `binarySearch` for any array: if `binarySearch arr target = some idx`,
then `idx < arr.size` and `arr[idx] = target`. -/
theorem binarySearch_spec_some (arr : Array ℕ) (target idx : ℕ)
    (h : binarySearch arr target = some idx) :
    ∃ hlt : idx < arr.size, arr[idx]'hlt = target := by
  fun_induction binarySearch arr target generalizing idx with
  | case1 arr hempty =>
    simp at h
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hmid, ?_⟩
    have hlt : target = arr[mid]'hmid := Nat.compare_eq_eq.mp hcmp
    exact hlt.symm
  | case3 arr hempty hpos mid hmid pivot hcmp ih =>
    obtain ⟨hlt, heq⟩ := ih idx h
    have hsize : (arr.extract 0 mid).size = min mid arr.size - 0 := Array.size_extract
    have hlt' : idx < arr.size := by
      rw [hsize] at hlt
      omega
    have hget : (arr.extract 0 mid)[idx]'hlt = arr[0 + idx]'(by omega) :=
      Array.getElem_extract _
    refine ⟨hlt', ?_⟩
    simpa [Nat.zero_add] using hget.symm.trans heq
  | case4 arr hempty hpos mid hmid pivot hcmp ih =>
    rw [Option.map_eq_some_iff] at h
    obtain ⟨idx', hres, rfl⟩ := h
    obtain ⟨hlt, heq⟩ := ih idx' hres
    have hsize : (arr.extract (mid + 1) arr.size).size =
        min arr.size arr.size - (mid + 1) := Array.size_extract
    have hlt' : mid + 1 + idx' < arr.size := by
      rw [hsize] at hlt
      omega
    have hget : (arr.extract (mid + 1) arr.size)[idx']'hlt = arr[mid + 1 + idx']'hlt' :=
      Array.getElem_extract _
    refine ⟨hlt', ?_⟩
    exact hget.symm.trans heq

/-- Completeness of `binarySearch` on sorted arrays: if `arr` is sorted and `target` occurs in
`arr`, then `binarySearch arr target` returns `some idx'` for some `idx'`. -/
theorem binarySearch_complete (arr : Array ℕ) (target : ℕ)
    (hsorted : IsSortedArray arr) (hex : ∃ idx : ℕ, ∃ hlt : idx < arr.size, arr[idx]'hlt = target) :
    ∃ idx', binarySearch arr target = some idx' := by
  fun_induction binarySearch arr target with
  | case1 arr hempty =>
    obtain ⟨idx, hlt, -⟩ := hex
    simp only [Array.isEmpty_iff] at hempty
    subst hempty
    simp at hlt
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    exact ⟨mid, rfl⟩
  | case3 arr hempty hpos mid hmid pivot hcmp ih =>
    obtain ⟨idx, hlt, heq⟩ := hex
    have hlt_val : target < arr[mid]'hmid := Nat.compare_eq_lt.mp hcmp
    have hidx_lt_mid : idx < mid := by
      by_contra hge
      have hle : mid ≤ idx := Nat.le_of_not_lt hge
      have hle_val : arr[mid]'hmid ≤ arr[idx]'hlt :=
        (isSortedArray_iff_le arr).mp hsorted mid idx hle hlt
      omega
    have hsub_lt : idx < (arr.extract 0 mid).size := by
      rw [Array.size_extract]
      omega
    have hsub_eq : (arr.extract 0 mid)[idx]'hsub_lt = target := by
      rw [Array.getElem_extract _]
      simpa [Nat.zero_add] using heq
    exact ih (isSortedArray_extract hsorted 0 mid) ⟨idx, hsub_lt, hsub_eq⟩
  | case4 arr hempty hpos mid hmid pivot hcmp ih =>
    obtain ⟨idx, hlt, heq⟩ := hex
    have hgt_val : arr[mid]'hmid < target := Nat.compare_eq_gt.mp hcmp
    have hmid_lt_idx : mid < idx := by
      by_contra hge
      have hle : idx ≤ mid := Nat.le_of_not_lt hge
      have hle_val : arr[idx]'hlt ≤ arr[mid]'hmid :=
        (isSortedArray_iff_le arr).mp hsorted idx mid hle hmid
      omega
    let j := idx - (mid + 1)
    have hsub_lt : j < (arr.extract (mid + 1) arr.size).size := by
      rw [Array.size_extract]
      omega
    have hsub_eq : (arr.extract (mid + 1) arr.size)[j]'hsub_lt = target := by
      have hid : mid + 1 + j = idx := by omega
      rw [Array.getElem_extract _]
      simp only [hid]
      exact heq
    obtain ⟨j', hj'⟩ := ih (isSortedArray_extract hsorted (mid + 1) arr.size) ⟨j, hsub_lt, hsub_eq⟩
    exact ⟨mid + 1 + j', by simp [hj']⟩

/-- Full specification of `binarySearch` on sorted arrays: a search succeeds if and only if
`target` occurs at a valid index in `arr`. -/
theorem binarySearch_eq_some_iff_of_sorted (arr : Array ℕ) (target : ℕ)
    (hsorted : IsSortedArray arr) :
    (∃ idx, binarySearch arr target = some idx) ↔
      ∃ idx : ℕ, ∃ hlt : idx < arr.size, arr[idx]'hlt = target := by
  constructor
  · rintro ⟨idx, h⟩
    exact ⟨idx, binarySearch_spec_some arr target idx h⟩
  · intro hex
    exact binarySearch_complete arr target hsorted hex

/-- Equivalence characterizing when `binarySearch` returns `none` on a sorted array. -/
theorem binarySearch_eq_none_iff_of_sorted (arr : Array ℕ) (target : ℕ)
    (hsorted : IsSortedArray arr) :
    binarySearch arr target = none ↔
      ∀ (idx : ℕ) (hlt : idx < arr.size), arr[idx]'hlt ≠ target := by
  rw [← not_iff_not]
  push Not
  constructor
  · intro hne
    obtain ⟨idx, h⟩ := Option.ne_none_iff_exists'.mp hne
    exact (binarySearch_eq_some_iff_of_sorted arr target hsorted).mp ⟨idx, h⟩
  · intro hex
    obtain ⟨idx, h⟩ := (binarySearch_eq_some_iff_of_sorted arr target hsorted).mpr hex
    simp [h]

end RepairedBinarySearch

section ResourceAnalysis

/-- Cost-instrumented binary search parameterized by a per-step cost `stepCost` in an abstract
`ResourceLattice L`. Returns `(result, cost)` where the empty base case incurs `⊥` and each
non-empty pivot inspection incurs `stepCost` composed sequentially (`+`) with any recursive
branch cost. -/
def binarySearchResource {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) : Option ℕ × L :=
  if h : arr.isEmpty then (none, ⊥)
  else
    have hpos : 0 < arr.size := size_pos_of_not_isEmpty h
    let mid := arr.size / 2
    have hmid : mid < arr.size := Nat.div_lt_self hpos (by decide)
    let pivot := arr[mid]'hmid
    match compare target pivot with
    | .eq => (some mid, stepCost)
    | .lt =>
      let res := binarySearchResource stepCost (arr.extract 0 mid) target
      (res.1, stepCost + res.2)
    | .gt =>
      let res := binarySearchResource stepCost (arr.extract (mid + 1) arr.size) target
      (res.1.map (mid + 1 + ·), stepCost + res.2)
  termination_by arr.size
  decreasing_by
    · simp only [Array.size_extract]
      omega
    · simp only [Array.size_extract]
      omega

/-- The value component of `binarySearchResource` coincides with `binarySearch`. -/
theorem binarySearchResource_fst {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) :
    (binarySearchResource stepCost arr target).1 = binarySearch arr target := by
  fun_induction binarySearchResource stepCost arr target with
  | case1 arr hempty =>
    rw [binarySearch]
    simp [hempty]
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    rw [binarySearch]
    dsimp only [pivot, mid] at hcmp
    simp [hempty, hcmp]
    rfl
  | case3 arr hempty hpos mid hmid pivot hcmp res ih =>
    rw [binarySearch]
    dsimp only [pivot, mid] at hcmp
    simpa [hempty, hcmp, mid] using ih
  | case4 arr hempty hpos mid hmid pivot hcmp res ih =>
    rw [binarySearch]
    dsimp only [pivot, mid] at hcmp
    simpa [hempty, hcmp, mid] using congrArg (Option.map (arr.size / 2 + 1 + ·)) ih

private theorem nsmul_mono_of_resourceLattice {L : Type*} [ResourceLattice L] (a : L)
    {m n : ℕ} (h : m ≤ n) : m • a ≤ n • a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_nsmul]
  exact le_add_right_of_resourceLattice (m • a) (k • a)

private theorem binarySearchResource_step_bound {L : Type*} [ResourceLattice L] (stepCost c : L)
    {n m : ℕ} (hpos : 0 < n) (hm_le : m ≤ n / 2)
    (ih : c ≤ (if m = 0 then 0 else Nat.log 2 m + 1) • stepCost) :
    stepCost + c ≤ (Nat.log 2 n + 1) • stepCost := by
  have hrec : (if m = 0 then 0 else Nat.log 2 m + 1) ≤ Nat.log 2 n := by
    split_ifs with hz
    · exact Nat.zero_le _
    · have hpos_sub : 0 < m := Nat.pos_of_ne_zero hz
      have hdiv_ge : 2 ≤ n := by omega
      calc
        Nat.log 2 m + 1
            ≤ Nat.log 2 (n / 2) + 1 := Nat.add_le_add_right (Nat.log_mono_right hm_le) 1
        _ = (Nat.log 2 n - 1) + 1 := by rw [Nat.log_div_base]
        _ = Nat.log 2 n := Nat.sub_add_cancel (Nat.log_pos Nat.one_lt_two hdiv_ge)
  calc
    stepCost + c
        ≤ stepCost + (if m = 0 then 0 else Nat.log 2 m + 1) • stepCost :=
          add_le_add_of_resourceLattice le_rfl ih
    _ ≤ stepCost + (Nat.log 2 n) • stepCost :=
          add_le_add_of_resourceLattice le_rfl (nsmul_mono_of_resourceLattice stepCost hrec)
    _ = (Nat.log 2 n + 1) • stepCost := by
          rw [add_comm, add_nsmul, one_nsmul]

/-- Sharp resource bound for `binarySearchResource` in an arbitrary `ResourceLattice L`:
empty arrays incur `⊥` (`0 • stepCost`), and non-empty arrays of size `n` incur at most
`(Nat.log 2 n + 1) • stepCost`. -/
theorem binarySearchResource_snd_le_sharp {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) :
    (binarySearchResource stepCost arr target).2 ≤
      (if arr.size = 0 then 0 else Nat.log 2 arr.size + 1) • stepCost := by
  fun_induction binarySearchResource stepCost arr target with
  | case1 arr hempty =>
    simp only [Array.isEmpty_iff] at hempty
    simp [hempty]
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have h1 : 1 ≤ Nat.log 2 arr.size + 1 := Nat.le_add_left 1 _
    simpa only [one_nsmul] using nsmul_mono_of_resourceLattice stepCost h1
  | case3 arr hempty hpos mid hmid pivot hcmp res ih =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have hsize : (arr.extract 0 mid).size ≤ arr.size / 2 := by
      simp only [Array.size_extract]
      omega
    exact binarySearchResource_step_bound stepCost _ hpos hsize ih
  | case4 arr hempty hpos mid hmid pivot hcmp res ih =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have hsize : (arr.extract (mid + 1) arr.size).size ≤ arr.size / 2 := by
      simp only [Array.size_extract]
      omega
    exact binarySearchResource_step_bound stepCost _ hpos hsize ih

/-- General ceiling-logarithm plus slack resource bound for `binarySearchResource` over any
`ResourceLattice L`. -/
theorem binarySearchResource_snd_le_clog {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) :
    (binarySearchResource stepCost arr target).2 ≤ (Nat.clog 2 arr.size + 5) • stepCost := by
  refine (binarySearchResource_snd_le_sharp stepCost arr target).trans ?_
  refine nsmul_mono_of_resourceLattice stepCost ?_
  have hlog : Nat.log 2 arr.size ≤ Nat.clog 2 arr.size := Nat.log_le_clog 2 arr.size
  split_ifs <;> omega

/-- Polymorphic cost-instrumented binary search over an arbitrary ordered element type `α` and an
abstract `ResourceLattice L`. Returns `(result, cost)` where the empty base case incurs `⊥` and
each non-empty pivot inspection incurs `stepCost` composed sequentially (`+`) with any recursive
branch cost. -/
def binarySearchResourceGen {α : Type*} [Ord α] {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array α) (target : α) : Option ℕ × L :=
  if h : arr.isEmpty then (none, ⊥)
  else
    have hpos : 0 < arr.size := size_pos_of_not_isEmpty h
    let mid := arr.size / 2
    have hmid : mid < arr.size := Nat.div_lt_self hpos (by decide)
    let pivot := arr[mid]'hmid
    match compare target pivot with
    | .eq => (some mid, stepCost)
    | .lt =>
      let res := binarySearchResourceGen stepCost (arr.extract 0 mid) target
      (res.1, stepCost + res.2)
    | .gt =>
      let res := binarySearchResourceGen stepCost (arr.extract (mid + 1) arr.size) target
      (res.1.map (mid + 1 + ·), stepCost + res.2)
  termination_by arr.size
  decreasing_by
    · simp only [Array.size_extract]
      omega
    · simp only [Array.size_extract]
      omega

/-- Sharp resource bound for polymorphic `binarySearchResourceGen` in an arbitrary
`ResourceLattice L`: empty arrays incur `⊥` (`0 • stepCost`), and non-empty arrays of size `n`
incur at most `(Nat.log 2 n + 1) • stepCost`. -/
theorem binarySearchResourceGen_snd_le_sharp {α : Type*} [Ord α] {L : Type*} [ResourceLattice L]
    (stepCost : L) (arr : Array α) (target : α) :
    (binarySearchResourceGen stepCost arr target).2 ≤
      (if arr.size = 0 then 0 else Nat.log 2 arr.size + 1) • stepCost := by
  fun_induction binarySearchResourceGen stepCost arr target with
  | case1 arr hempty =>
    simp only [Array.isEmpty_iff] at hempty
    simp [hempty]
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have h1 : 1 ≤ Nat.log 2 arr.size + 1 := Nat.le_add_left 1 _
    simpa only [one_nsmul] using nsmul_mono_of_resourceLattice stepCost h1
  | case3 arr hempty hpos mid hmid pivot hcmp res ih =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have hsize : (arr.extract 0 mid).size ≤ arr.size / 2 := by
      simp only [Array.size_extract]
      omega
    exact binarySearchResource_step_bound stepCost _ hpos hsize ih
  | case4 arr hempty hpos mid hmid pivot hcmp res ih =>
    have hne : arr.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte]
    have hsize : (arr.extract (mid + 1) arr.size).size ≤ arr.size / 2 := by
      simp only [Array.size_extract]
      omega
    exact binarySearchResource_step_bound stepCost _ hpos hsize ih

/-- Ceiling-logarithm plus slack resource bound for polymorphic `binarySearchResourceGen` over any
`ResourceLattice L`. -/
theorem binarySearchResourceGen_snd_le_clog {α : Type*} [Ord α] {L : Type*} [ResourceLattice L]
    (stepCost : L) (arr : Array α) (target : α) :
    (binarySearchResourceGen stepCost arr target).2 ≤
      (Nat.clog 2 arr.size + 5) • stepCost := by
  refine (binarySearchResourceGen_snd_le_sharp stepCost arr target).trans ?_
  refine nsmul_mono_of_resourceLattice stepCost ?_
  have hlog : Nat.log 2 arr.size ≤ Nat.clog 2 arr.size := Nat.log_le_clog 2 arr.size
  split_ifs <;> omega

/-- On `Array ℕ`, `binarySearchResource` agrees with the polymorphic `binarySearchResourceGen`. -/
theorem binarySearchResource_eq_gen {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) :
    binarySearchResource stepCost arr target = binarySearchResourceGen stepCost arr target := by
  fun_induction binarySearchResource stepCost arr target with
  | case1 arr hempty =>
    rw [binarySearchResourceGen]
    simp [hempty]
  | case2 arr hempty hpos mid hmid pivot hcmp =>
    rw [binarySearchResourceGen, dite_eq_right hempty]
    dsimp only [pivot, mid] at hcmp
    simp only [hcmp, mid]
  | case3 arr hempty hpos mid hmid pivot hcmp res ih =>
    rw [binarySearchResourceGen, dite_eq_right hempty]
    dsimp only [pivot, mid] at hcmp
    simp only [hcmp, res, mid, ih]
  | case4 arr hempty hpos mid hmid pivot hcmp res ih =>
    rw [binarySearchResourceGen, dite_eq_right hempty]
    dsimp only [pivot, mid] at hcmp
    simp only [hcmp, res, mid, ih]

private theorem nsmul_nat_eq_mul (k n : ℕ) : k • n = k * n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_nsmul, ih, Nat.succ_mul]

/-- Single-dimension time-cost-instrumented binary search in `ResourceLattice ℕ`, charging `0`
on empty arrays and `1` unit (`timeCostParams.appCost`) per non-empty pivot step. -/
def binarySearchCost (arr : Array ℕ) (target : ℕ) : Option ℕ × ℕ :=
  binarySearchResource timeCostParams.appCost arr target

/-- The search result of `binarySearchCost` agrees with `binarySearch`. -/
theorem binarySearchCost_fst (arr : Array ℕ) (target : ℕ) :
    (binarySearchCost arr target).1 = binarySearch arr target :=
  binarySearchResource_fst timeCostParams.appCost arr target

/-- Sharp floor-logarithm cost bound for `binarySearchCost`: at most `Nat.log 2 arr.size + 1`. -/
theorem binarySearchCost_bound_log_sharp (arr : Array ℕ) (target : ℕ) :
    (binarySearchCost arr target).2 ≤ Nat.log 2 arr.size + 1 := by
  have h := binarySearchResource_snd_le_sharp timeCostParams.appCost arr target
  have htime : timeCostParams.appCost = 1 := rfl
  rw [htime, nsmul_nat_eq_mul, mul_one] at h
  refine h.trans ?_
  split_ifs <;> omega

/-- Floor-logarithm cost bound with constant slack `+ 5` for `binarySearchCost`. -/
theorem binarySearchCost_bound_log (arr : Array ℕ) (target : ℕ) :
    (binarySearchCost arr target).2 ≤ Nat.log 2 arr.size + 5 :=
  (binarySearchCost_bound_log_sharp arr target).trans (by omega)

/-- Ceiling-logarithm cost bound `⌈log_2 n⌉ + 5` for `binarySearchCost`. -/
theorem binarySearchCost_bound_clog (arr : Array ℕ) (target : ℕ) :
    (binarySearchCost arr target).2 ≤ Nat.clog 2 arr.size + 5 := by
  have h := binarySearchResource_snd_le_clog timeCostParams.appCost arr target
  have htime : timeCostParams.appCost = 1 := rfl
  rwa [htime, nsmul_nat_eq_mul, mul_one] at h

/-- Multi-dimensional `(time, memory, depth)` cost-instrumented binary search in
`ResourceLattice MultiDimResource`, charging `(1, 1, 1)` (`multiDimCostParams.appCost`) per
non-empty pivot step and `(0, 0, 0)` on the empty base case. -/
def binarySearchMultiDimCost (arr : Array ℕ) (target : ℕ) : Option ℕ × MultiDimResource :=
  binarySearchResource multiDimCostParams.appCost arr target

/-- The search result of `binarySearchMultiDimCost` agrees with `binarySearch`. -/
theorem binarySearchMultiDimCost_fst (arr : Array ℕ) (target : ℕ) :
    (binarySearchMultiDimCost arr target).1 = binarySearch arr target :=
  binarySearchResource_fst multiDimCostParams.appCost arr target

private theorem nsmul_multiDim_unit (k : ℕ) :
    k • ((1, 1, 1) : MultiDimResource) = (k, k, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, ih, multiDimResource_add]

/-- Sharp floor-logarithm multi-dimensional resource bound for `binarySearchMultiDimCost`. -/
theorem binarySearchMultiDimCost_le_log_sharp (arr : Array ℕ) (target : ℕ) :
    (binarySearchMultiDimCost arr target).2 ≤
      (Nat.log 2 arr.size + 1, Nat.log 2 arr.size + 1, Nat.log 2 arr.size + 1) := by
  have h := binarySearchResource_snd_le_sharp multiDimCostParams.appCost arr target
  have happ : multiDimCostParams.appCost = ((1, 1, 1) : MultiDimResource) := rfl
  rw [happ, nsmul_multiDim_unit] at h
  refine h.trans ?_
  rw [multiDimResource_le_iff]
  split_ifs <;> dsimp only <;> omega

/-- Ceiling-logarithm multi-dimensional resource bound for `binarySearchMultiDimCost` in
`MultiDimResource`: all three coordinates `(time, memory, depth)` are bounded by
`Nat.clog 2 arr.size + 5`. -/
theorem binarySearchMultiDimCost_le (arr : Array ℕ) (target : ℕ) :
    (binarySearchMultiDimCost arr target).2 ≤
      (Nat.clog 2 arr.size + 5, Nat.clog 2 arr.size + 5, Nat.clog 2 arr.size + 5) := by
  have h := binarySearchResource_snd_le_clog multiDimCostParams.appCost arr target
  have happ : multiDimCostParams.appCost = ((1, 1, 1) : MultiDimResource) := rfl
  rwa [happ, nsmul_multiDim_unit] at h

/-- Gas-budget cost-instrumented binary search using `gasCostParams.appCost` (`= 3`). -/
def binarySearchGasCost (arr : Array ℕ) (target : ℕ) : Option ℕ × ℕ :=
  binarySearchResource gasCostParams.appCost arr target

/-- Gas-budget ceiling-logarithm bound for `binarySearchGasCost`. -/
theorem binarySearchGasCost_le (arr : Array ℕ) (target : ℕ) :
    (binarySearchGasCost arr target).2 ≤ (Nat.clog 2 arr.size + 5) * 3 := by
  have h := binarySearchResource_snd_le_clog gasCostParams.appCost arr target
  have hgas : gasCostParams.appCost = 3 := rfl
  rwa [hgas, nsmul_nat_eq_mul] at h

end ResourceAnalysis

section ConcreteEvaluations

private theorem binarySearchResource_unfold_ne {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) (hne : ¬ arr.isEmpty) :
    binarySearchResource stepCost arr target =
      match compare target (arr[arr.size / 2]'(Nat.div_lt_self (size_pos_of_not_isEmpty hne)
        (by decide))) with
      | .eq => (some (arr.size / 2), stepCost)
      | .lt =>
        let res := binarySearchResource stepCost (arr.extract 0 (arr.size / 2)) target
        (res.1, stepCost + res.2)
      | .gt =>
        let res := binarySearchResource stepCost (arr.extract (arr.size / 2 + 1) arr.size) target
        (res.1.map (arr.size / 2 + 1 + ·), stepCost + res.2) := by
  rw [binarySearchResource, dite_eq_right hne]

private theorem binarySearchResource_eq_of_cmp_eq {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) (hne : ¬ arr.isEmpty)
    (hcmp : compare target (arr[arr.size / 2]'(Nat.div_lt_self (size_pos_of_not_isEmpty hne)
      (by decide))) = .eq) :
    binarySearchResource stepCost arr target = (some (arr.size / 2), stepCost) := by
  rw [binarySearchResource_unfold_ne stepCost arr target hne, hcmp]

private theorem binarySearchResource_eq_of_cmp_lt {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) (hne : ¬ arr.isEmpty)
    (hcmp : compare target (arr[arr.size / 2]'(Nat.div_lt_self (size_pos_of_not_isEmpty hne)
      (by decide))) = .lt) :
    binarySearchResource stepCost arr target =
      let res := binarySearchResource stepCost (arr.extract 0 (arr.size / 2)) target
      (res.1, stepCost + res.2) := by
  rw [binarySearchResource_unfold_ne stepCost arr target hne, hcmp]

private theorem binarySearchResource_eq_of_cmp_gt {L : Type*} [ResourceLattice L] (stepCost : L)
    (arr : Array ℕ) (target : ℕ) (hne : ¬ arr.isEmpty)
    (hcmp : compare target (arr[arr.size / 2]'(Nat.div_lt_self (size_pos_of_not_isEmpty hne)
      (by decide))) = .gt) :
    binarySearchResource stepCost arr target =
      let res := binarySearchResource stepCost (arr.extract (arr.size / 2 + 1) arr.size) target
      (res.1.map (arr.size / 2 + 1 + ·), stepCost + res.2) := by
  rw [binarySearchResource_unfold_ne stepCost arr target hne, hcmp]

private theorem binarySearchResource_sample_10 {L : Type*} [ResourceLattice L] (stepCost : L) :
    binarySearchResource stepCost #[10, 20, 30] 10 = (some 0, stepCost + stepCost) := by
  rw [binarySearchResource_eq_of_cmp_lt stepCost #[10, 20, 30] 10 (by decide) (by decide)]
  have hsub : (#[10, 20, 30] : Array ℕ).extract 0 (3 / 2) = #[10] := by decide
  dsimp only
  rw [show (#[10, 20, 30] : Array ℕ).size / 2 = 3 / 2 from rfl, hsub]
  rw [binarySearchResource_eq_of_cmp_eq stepCost #[10] 10 (by decide) (by decide)]
  rfl

private theorem binarySearchResource_sample_20 {L : Type*} [ResourceLattice L] (stepCost : L) :
    binarySearchResource stepCost #[10, 20, 30] 20 = (some 1, stepCost) := by
  rw [binarySearchResource_eq_of_cmp_eq stepCost #[10, 20, 30] 20 (by decide) (by decide)]
  rfl

private theorem binarySearchResource_sample_30 {L : Type*} [ResourceLattice L] (stepCost : L) :
    binarySearchResource stepCost #[10, 20, 30] 30 = (some 2, stepCost + stepCost) := by
  rw [binarySearchResource_eq_of_cmp_gt stepCost #[10, 20, 30] 30 (by decide) (by decide)]
  have hsub : (#[10, 20, 30] : Array ℕ).extract (3 / 2 + 1) 3 = #[30] := by decide
  dsimp only
  rw [show (#[10, 20, 30] : Array ℕ).size / 2 = 3 / 2 from rfl,
    show (#[10, 20, 30] : Array ℕ).size = 3 from rfl, hsub]
  rw [binarySearchResource_eq_of_cmp_eq stepCost #[30] 30 (by decide) (by decide)]
  rfl

private theorem binarySearchResource_sample_25 {L : Type*} [ResourceLattice L] (stepCost : L) :
    binarySearchResource stepCost #[10, 20, 30] 25 = (none, stepCost + stepCost) := by
  rw [binarySearchResource_eq_of_cmp_gt stepCost #[10, 20, 30] 25 (by decide) (by decide)]
  have hsub : (#[10, 20, 30] : Array ℕ).extract (3 / 2 + 1) 3 = #[30] := by decide
  dsimp only
  rw [show (#[10, 20, 30] : Array ℕ).size / 2 = 3 / 2 from rfl,
    show (#[10, 20, 30] : Array ℕ).size = 3 from rfl, hsub]
  rw [binarySearchResource_eq_of_cmp_lt stepCost #[30] 25 (by decide) (by decide)]
  have hsub2 : (#[30] : Array ℕ).extract 0 (1 / 2) = #[] := by decide
  dsimp only
  rw [show (#[30] : Array ℕ).size / 2 = 1 / 2 from rfl, hsub2]
  rw [binarySearchResource, dite_eq_left (by decide)]
  simp [add_bot]

/-- Concrete evaluation of `binarySearch #[10, 20, 30] 10` yielding `some 0`. -/
theorem binarySearch_sample_10 : binarySearch #[10, 20, 30] 10 = some 0 := by
  rw [← binarySearchCost_fst, binarySearchCost, binarySearchResource_sample_10]

/-- Concrete evaluation of `binarySearch #[10, 20, 30] 20` yielding `some 1`. -/
theorem binarySearch_sample_20 : binarySearch #[10, 20, 30] 20 = some 1 := by
  rw [← binarySearchCost_fst, binarySearchCost, binarySearchResource_sample_20]

/-- Concrete evaluation of `binarySearch #[10, 20, 30] 30` yielding `some 2`. -/
theorem binarySearch_sample_30 : binarySearch #[10, 20, 30] 30 = some 2 := by
  rw [← binarySearchCost_fst, binarySearchCost, binarySearchResource_sample_30]

/-- Concrete evaluation of `binarySearch #[10, 20, 30] 25` yielding `none`. -/
theorem binarySearch_sample_25 : binarySearch #[10, 20, 30] 25 = none := by
  rw [← binarySearchCost_fst, binarySearchCost, binarySearchResource_sample_25]

/-- Concrete evaluation of `binarySearchCost #[10, 20, 30] 10` yielding `(some 0, 2)`. -/
theorem binarySearchCost_sample_10 : binarySearchCost #[10, 20, 30] 10 = (some 0, 2) := by
  rw [binarySearchCost, binarySearchResource_sample_10]
  rfl

/-- Concrete evaluation of `binarySearchCost #[10, 20, 30] 20` yielding `(some 1, 1)`. -/
theorem binarySearchCost_sample_20 : binarySearchCost #[10, 20, 30] 20 = (some 1, 1) := by
  rw [binarySearchCost, binarySearchResource_sample_20]
  rfl

/-- Concrete evaluation of `binarySearchCost #[10, 20, 30] 30` yielding `(some 2, 2)`. -/
theorem binarySearchCost_sample_30 : binarySearchCost #[10, 20, 30] 30 = (some 2, 2) := by
  rw [binarySearchCost, binarySearchResource_sample_30]
  rfl

/-- Concrete evaluation of `binarySearchCost #[10, 20, 30] 25` yielding `(none, 2)`. -/
theorem binarySearchCost_sample_25 : binarySearchCost #[10, 20, 30] 25 = (none, 2) := by
  rw [binarySearchCost, binarySearchResource_sample_25]
  rfl

/-- Concrete evaluation of `binarySearchMultiDimCost #[10, 20, 30] 10` yielding
`(some 0, (2, 2, 2))`. -/
theorem binarySearchMultiDimCost_sample_10 :
    binarySearchMultiDimCost #[10, 20, 30] 10 = (some 0, (2, 2, 2)) := by
  rw [binarySearchMultiDimCost, binarySearchResource_sample_10]
  rfl

/-- Concrete evaluation of `binarySearchMultiDimCost #[10, 20, 30] 20` yielding
`(some 1, (1, 1, 1))`. -/
theorem binarySearchMultiDimCost_sample_20 :
    binarySearchMultiDimCost #[10, 20, 30] 20 = (some 1, (1, 1, 1)) := by
  rw [binarySearchMultiDimCost, binarySearchResource_sample_20]
  rfl

/-- Concrete evaluation of `binarySearchMultiDimCost #[10, 20, 30] 30` yielding
`(some 2, (2, 2, 2))`. -/
theorem binarySearchMultiDimCost_sample_30 :
    binarySearchMultiDimCost #[10, 20, 30] 30 = (some 2, (2, 2, 2)) := by
  rw [binarySearchMultiDimCost, binarySearchResource_sample_30]
  rfl

/-- Concrete evaluation of `binarySearchMultiDimCost #[10, 20, 30] 25` yielding
`(none, (2, 2, 2))`. -/
theorem binarySearchMultiDimCost_sample_25 :
    binarySearchMultiDimCost #[10, 20, 30] 25 = (none, (2, 2, 2)) := by
  rw [binarySearchMultiDimCost, binarySearchResource_sample_25]
  rfl

end ConcreteEvaluations

end Papers.arxiv_2512_06952
