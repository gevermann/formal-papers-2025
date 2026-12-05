module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu Wei, "New Sorting Algorithm Wave
   Sort (W-Sort)", arXiv:2505.13552, https://arxiv.org/abs/2505.13552. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13552.Partition
public import Papers.arxiv_2505_13552.BlockSwap
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Algorithms.Lean.Query.Sort.LowerBound

/-!
# Basic Wave Sort Algorithm and Full Correctness (Section 1 & Appendix A)

This module formalizes the core Wave Sort algorithm (`WaveSort`, `upwave`, `downwave`) from
Section 1 (Listings 1, 2, 7, `main.tex:81-129, 256-305`) and Appendix A (`main.tex:750-809`)
of Jia Xu Wei's *New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`), together with
a `Cslib.FreeM (LEQuery α)` query-complexity model (`waveSortQuery`) certified against
`Cslib.Query.IsSort`.

## Main definitions

* `Papers.arxiv_2505_13552.WaveResult`: Output array paired with `WaveStats` (comparisons,
  swaps, block-swap moves, total recursion stack depth, and `downwave` recursion stack depth).
* `Papers.arxiv_2505_13552.downwave`, `Papers.arxiv_2505_13552.upwaveLoop`,
  `Papers.arxiv_2505_13552.upwave`, `Papers.arxiv_2505_13552.waveSort`:
  Exact in-place Basic Wave Sort (Appendix A / Listings 1, 2, 7).
* `Papers.arxiv_2505_13552.upwaveListing2`: Exact Listing 2 (`main.tex:103-121`) variant
  with unconditional loop entry (`for { ... }`).
* `Papers.arxiv_2505_13552.waveSortQuery`: Structural query-monad version in
  `Cslib.FreeM (LEQuery α) (List α)`.

## Main results

* `Papers.arxiv_2505_13552.waveSort_perm`: Basic Wave Sort produces a permutation of the input
  for *any* boolean comparator `lt`.
* `Papers.arxiv_2505_13552.waveSort_sorted`: Under `StrictLtOf r` for any total transitive
  relation `r` (in particular any `LinearOrder α`), Basic Wave Sort outputs a sorted array
  (`List.Pairwise r`).
* `Papers.arxiv_2505_13552.upwaveListing2_eq_upwave`: Listing 2 (`main.tex:103-121`) and
  Appendix A (`main.tex:783-801`) produce the exact same sorted array, comparison count, swap
  count, and block-swap move count on every input.
* `Papers.arxiv_2505_13552.waveSortQuery_isSort`: `Cslib.Query.IsSort` certificate for
  `waveSortQuery`.
* `Papers.arxiv_2505_13552.waveSortQuery_lowerBound`: Direct application of
  `Cslib.Query.IsSort.lowerBound_infinite` yielding the `⌈log₂(n!)⌉` comparison lower bound
  cited in `main.tex:41, 346, 620`.
-/

public section

namespace Papers.arxiv_2505_13552

universe u

open Cslib Cslib.Query

/-- Output of a Wave Sort call: the transformed array and accumulated `WaveStats`. -/
@[ext]
structure WaveResult (α : Type u) where
  /-- Resulting array after sorting the target subarray. -/
  arr : Array α
  /-- Recorded comparison, swap, block-swap, and recursion-depth statistics. -/
  stats : WaveStats
  deriving DecidableEq, Repr

/-! ### Mutual definition of `downwave`, `upwaveLoop`, and `upwave` (Appendix A / Listings 2 & 7) -/

mutual

/-- Down-wave procedure (Listing 7, `main.tex:265-296`; Appendix A, `main.tex:750-781`).
Given `[start, sortedStart)` unsorted and `[sortedStart, end]` sorted, selects pivot
`p = sortedStart + (end - sortedStart) / 2`, partitions `[start, sortedStart)` around `s[p]`,
block-swaps `[m, sortedStart)` with `[sortedStart, p]`, and recurses on the two subproblems. -/
def downwave {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    WaveResult α :=
  if hEmpty : sortedStart - start = 0 then
    ⟨s, WaveStats.zero.enterDownwave⟩
  else
    let p := sortedStart + (endIdx - sortedStart) / 2
    let part := partition lt s start sortedStart p (by omega) (by omega)
    let m := part.split
    let partStats : WaveStats := ⟨part.comparisons, part.swaps, 0, 0, 0⟩
    if hvalid : part.arr.size = s.size ∧ start ≤ m ∧ m ≤ sortedStart then
      if hm_r : m = sortedStart then
        if hp_r : p = sortedStart then
          let sub := upwave lt part.arr start (sortedStart - 1) (by omega)
            (by rw [hvalid.1]; omega)
          ⟨sub.arr, (partStats.seq sub.stats).enterDownwave⟩
        else
          let sub := downwave lt part.arr start sortedStart (p - 1) h1 (by omega)
            (by rw [hvalid.1]; omega)
          ⟨sub.arr, (partStats.seq sub.stats).enterDownwave⟩
      else
        let bs := blockSwap part.arr m sortedStart p (by omega) (by omega)
          (by rw [hvalid.1]; omega)
        have hbs_size : bs.arr.size = s.size := by
          rw [blockSwap_size, hvalid.1]
        let stepStats : WaveStats :=
          partStats.seq ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
        if hm_l : m = start then
          if hp_r : p = sortedStart then
            let sub := upwave lt bs.arr (m + 1) endIdx (by omega) (by rw [hbs_size]; exact h3)
            ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩
          else
            let sub := downwave lt bs.arr (m + p - sortedStart + 1) (p + 1) endIdx
              (by omega) (by omega) (by rw [hbs_size]; exact h3)
            ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩
        else if hp_r : p = sortedStart then
          let sub1 := upwave lt bs.arr start (m - 1) (by omega) (by rw [hbs_size]; omega)
          if hsub1_size : sub1.arr.size = s.size then
            let sub2 := upwave lt sub1.arr (m + 1) endIdx (by omega)
              (by rw [hsub1_size]; exact h3)
            ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩
          else
            ⟨sub1.arr, (stepStats.seq sub1.stats).enterDownwave⟩
        else
          let sub1 := downwave lt bs.arr start m (m + p - sortedStart - 1)
            (by omega) (by omega) (by rw [hbs_size]; omega)
          if hsub1_size : sub1.arr.size = s.size then
            let sub2 := downwave lt sub1.arr (m + p - sortedStart + 1) (p + 1) endIdx
              (by omega) (by omega) (by rw [hsub1_size]; exact h3)
            ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩
          else
            ⟨sub1.arr, (stepStats.seq sub1.stats).enterDownwave⟩
    else
      ⟨part.arr, partStats.enterDownwave⟩
termination_by (endIdx - start + 1, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    have := partition_split_bounds lt s start sortedStart
      (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega) h1
    omega

/-- Expansion loop of `upwave` (Appendix A, `main.tex:791-800`): while `leftBound > start`,
merges `[leftBound, sortedStart)` into sorted `[sortedStart, endIdx]`, doubles the sorted
length, and stops once `length < 4 * sortedLength`, finishing with
`downwave(start, sortedStart, endIdx)`. -/
def upwaveLoop {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size) : WaveResult α :=
  if hLoop : start < leftBound then
    let res1 := downwave lt s leftBound sortedStart endIdx
      (le_of_lt hLb) hSort hEnd
    if hres1_size : res1.arr.size = s.size then
      let sortedStart' := leftBound
      let sortedLength' := endIdx - sortedStart' + 1
      let length := endIdx - start + 1
      if hBreak : length < sortedLength' * 4 then
        let res2 := downwave lt res1.arr start sortedStart' endIdx
          hStart (by omega) (by rw [hres1_size]; exact hEnd)
        ⟨res2.arr, res1.stats.seq res2.stats⟩
      else
        let leftBound' := endIdx + 1 - sortedLength' * 2
        let res2 := upwaveLoop lt res1.arr start endIdx sortedStart' leftBound'
          (by omega) (by omega) (by omega) (by rw [hres1_size]; exact hEnd)
        ⟨res2.arr, res1.stats.seq res2.stats⟩
    else
      res1
  else
    downwave lt s start sortedStart endIdx (by omega) hSort hEnd
termination_by (endIdx - start + 1, leftBound + 1)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega

/-- Up-wave procedure (Appendix A, `main.tex:783-801`). -/
def upwave {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) : WaveResult α :=
  if hEq : start = endIdx then
    ⟨s, WaveStats.zero.enterUpwave⟩
  else
    let res := upwaveLoop lt s start endIdx endIdx (endIdx - 1)
      (by omega) (by omega) (le_refl endIdx) h2
    ⟨res.arr, res.stats.enterUpwave⟩
termination_by (endIdx - start + 1, endIdx + 2)
decreasing_by apply Prod.Lex.right; omega

end

/-- Strong-induction size preservation for `downwave`, `upwaveLoop`, and `upwave`. -/
private theorem basicWave_size_aux {α : Type u} (lt : α → α → Bool) :
    ∀ n : ℕ,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
          (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
          endIdx - start + 1 = n →
          (downwave lt s start sortedStart endIdx h1 h2 h3).arr.size = s.size) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
          endIdx - start + 1 = n →
          (upwave lt s start endIdx h1 h2).arr.size = s.size) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        (downwave lt s start sortedStart endIdx h1 h2 h3).arr.size = s.size := by
      intro s start sortedStart endIdx h1 h2 h3 hspan
      rw [downwave]
      dsimp only
      split_ifs with hEmpty hvalid hm_r hp_r hm_l hp_r2 hp_r3 hsub1 hsub1'
      · rfl
      · rw [(ih (sortedStart - start) (by omega)).2 _ _ _ _ _ (by omega)]
        exact hvalid.1
      · rw [(ih (sortedStart + (endIdx - sortedStart) / 2 - start) (by omega)).1 _ _ _ _ _ _ _
          (by omega)]
        exact hvalid.1
      · rw [(ih _ (by omega)).2 _ _ _ _ _ rfl, blockSwap_size, hvalid.1]
      · rw [(ih _ (by omega)).1 _ _ _ _ _ _ _ rfl, blockSwap_size, hvalid.1]
      · rw [(ih _ (by omega)).2 _ _ _ _ _ rfl, hsub1]
      · rw [(ih _ (by omega)).2 _ _ _ _ _ rfl, blockSwap_size, hvalid.1]
      · rw [(ih _ (by omega)).1 _ _ _ _ _ _ _ rfl, hsub1']
      · rw [(ih _ (by omega)).1 _ _ _ _ _ _ _ rfl, blockSwap_size, hvalid.1]
      · exact (partition_permRange ..).2.1
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        (upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd).arr.size =
          s.size := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan
        rw [upwaveLoop]
        dsimp only
        split_ifs with hLoop hres1 hBreak
        · rw [hdown _ _ _ _ _ _ _ hspan, hres1]
        · rw [ihlb (endIdx + 1 - (endIdx - lb + 1) * 2) (by omega) _ _ _ _ _ _ _ _ hspan, hres1]
        · exact (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx (le_of_lt hLb)
            hSort hEnd rfl
        · exact hdown s start sortedStart endIdx (by omega) hSort hEnd hspan
    refine ⟨hdown, ?_⟩
    intro s start endIdx h1 h2 hspan
    rw [upwave]
    split_ifs with hEq
    · rfl
    · exact hloop (endIdx - 1) s start endIdx endIdx (by omega) (by omega) (le_refl endIdx) h2
        hspan

/-- `downwave` preserves array size. -/
theorem downwave_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    (downwave lt s start sortedStart endIdx h1 h2 h3).arr.size = s.size :=
  (basicWave_size_aux lt (endIdx - start + 1)).1 s start sortedStart endIdx h1 h2 h3 rfl

/-- `upwave` preserves array size. -/
theorem upwave_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    (upwave lt s start endIdx h1 h2).arr.size = s.size :=
  (basicWave_size_aux lt (endIdx - start + 1)).2 s start endIdx h1 h2 rfl

/-- `upwaveLoop` preserves array size. -/
theorem upwaveLoop_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size) :
    (upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd).arr.size =
      s.size := by
  induction leftBound using Nat.strongRecOn generalizing s sortedStart with
  | ind lb ih =>
    rw [upwaveLoop]
    dsimp only
    split_ifs with hLoop hres1 hBreak
    · rw [downwave_size, hres1]
    · rw [ih (endIdx + 1 - (endIdx - lb + 1) * 2) (by omega), hres1]
    · exact downwave_size ..
    · exact downwave_size ..

/-- Array-size preservation for `partition`. -/
theorem partition_size {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) :
    (partition lt s l r p hp hr).arr.size = s.size :=
  (partition_permRange lt s l r p hp hr).2.1

/-! ### Branch-by-branch unfolding equations for `downwave`, `upwaveLoop`, and `upwave` -/

/-- `downwave` with an empty unsorted prefix (`sortedStart = start`) returns immediately. -/
theorem downwave_eq_empty {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hEmpty : sortedStart = start) :
    downwave lt s start sortedStart endIdx h1 h2 h3 = ⟨s, WaveStats.zero.enterDownwave⟩ := by
  rw [downwave]
  have h0 : sortedStart - start = 0 := by omega
  simp [h0]

private theorem downwave_part_valid {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    let p := sortedStart + (endIdx - sortedStart) / 2
    let part := partition lt s start sortedStart p (by omega) (by omega)
    part.arr.size = s.size ∧ start ≤ part.split ∧ part.split ≤ sortedStart :=
  let hb := partition_split_bounds lt s start sortedStart
    (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega) h1
  ⟨partition_size .., hb.1, hb.2⟩

/-- `downwave` branch: `m = sortedStart` and `p = sortedStart` (recurses to `upwave`). -/
theorem downwave_eq_right_upwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split = sortedStart)
    (hp : sortedStart + (endIdx - sortedStart) / 2 = sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let part := partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)
      let sub := upwave lt part.arr start (sortedStart - 1)
        (by omega) (by rw [partition_size]; omega)
      ⟨sub.arr,
        ((⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq sub.stats).enterDownwave⟩ := by
  rw [downwave]; dsimp only
  split_ifs with hE hV <;>
    first | rfl | omega |
      exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `downwave` branch: `m = sortedStart` and `p ≠ sortedStart` (recurses to `downwave`). -/
theorem downwave_eq_right_downwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split = sortedStart)
    (hp : sortedStart + (endIdx - sortedStart) / 2 ≠ sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let sub := downwave lt part.arr start sortedStart (p - 1)
        h1 (by omega) (by rw [partition_size]; omega)
      ⟨sub.arr,
        ((⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq sub.stats).enterDownwave⟩ := by
  rw [downwave]; dsimp only
  split_ifs with hE hV <;>
    first | rfl | omega |
      exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `blockSwap` step inside `downwave` after partitioning `[start, sortedStart)`. -/
abbrev downwaveBlockSwap {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    BlockSwapResult α :=
  let p := sortedStart + (endIdx - sortedStart) / 2
  let part := partition lt s start sortedStart p (by omega) (by omega)
  blockSwap part.arr part.split sortedStart p
    (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
    (by omega) (by rw [partition_size]; omega)

/-- `downwave` branch: `m = start < sortedStart` and `p = sortedStart` (recurses to `upwave`). -/
theorem downwave_eq_left_upwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split = start)
    (hp : sortedStart + (endIdx - sortedStart) / 2 = sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let bs := downwaveBlockSwap lt s start sortedStart endIdx h1 h2 h3
      let sub := upwave lt bs.arr (part.split + 1) endIdx
        (by have : part.split = start := hm; omega)
        (by rw [blockSwap_size, partition_size]; exact h3)
      let stepStats : WaveStats :=
        (⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
      ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩ := by
  have hm_ne : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
      (by omega) (by omega)).split ≠ sortedStart := by omega
  rw [downwave]; dsimp only
  split_ifs with hE hV <;>
    first | rfl | omega |
      exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `downwave` branch: `m = start < sortedStart` and `p ≠ sortedStart` (recurses to `downwave`). -/
theorem downwave_eq_left_downwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split = start)
    (hp : sortedStart + (endIdx - sortedStart) / 2 ≠ sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let bs := downwaveBlockSwap lt s start sortedStart endIdx h1 h2 h3
      let sub := downwave lt bs.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            omega)
        (by omega) (by rw [blockSwap_size, partition_size]; exact h3)
      let stepStats : WaveStats :=
        (⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
      ⟨sub.arr, (stepStats.seq sub.stats).enterDownwave⟩ := by
  have hm_ne : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
      (by omega) (by omega)).split ≠ sortedStart := by omega
  rw [downwave]; dsimp only
  split_ifs with hE hV <;>
    first | rfl | omega |
      exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `downwave` branch: `start < m < sortedStart` and `p = sortedStart` (two `upwave` calls). -/
theorem downwave_eq_mid_upwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm_r : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split ≠ sortedStart)
    (hm_l : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split ≠ start)
    (hp : sortedStart + (endIdx - sortedStart) / 2 = sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let bs := downwaveBlockSwap lt s start sortedStart endIdx h1 h2 h3
      let sub1 := upwave lt bs.arr start (part.split - 1)
        (by have : start ≤ part.split :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).1
            have : part.split ≠ start := hm_l; omega)
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            rw [blockSwap_size, partition_size]; omega)
      let sub2 := upwave lt sub1.arr (part.split + 1) endIdx
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            have : part.split ≠ sortedStart := hm_r; omega)
        (by rw [upwave_size, blockSwap_size, partition_size]; exact h3)
      let stepStats : WaveStats :=
        (⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
      ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩ := by
  rw [downwave]; dsimp only
  split_ifs with hE hV hS1
  · omega
  · rfl
  · exact absurd (by rw [upwave_size, blockSwap_size, partition_size]) hS1
  · exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `downwave` branch: `start < m < sortedStart` and `p ≠ sortedStart` (two `downwave` calls). -/
theorem downwave_eq_mid_downwave {α : Type u} {lt : α → α → Bool} {s : Array α}
    {start sortedStart endIdx : ℕ}
    {h1 : start ≤ sortedStart} {h2 : sortedStart ≤ endIdx} {h3 : endIdx < s.size}
    (hne : start < sortedStart)
    (hm_r : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split ≠ sortedStart)
    (hm_l : (partition lt s start sortedStart (sortedStart + (endIdx - sortedStart) / 2)
        (by omega) (by omega)).split ≠ start)
    (hp : sortedStart + (endIdx - sortedStart) / 2 ≠ sortedStart) :
    downwave lt s start sortedStart endIdx h1 h2 h3 =
      let p := sortedStart + (endIdx - sortedStart) / 2
      let part := partition lt s start sortedStart p (by omega) (by omega)
      let bs := downwaveBlockSwap lt s start sortedStart endIdx h1 h2 h3
      let sub1 := downwave lt bs.arr start part.split (part.split + p - sortedStart - 1)
        (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).1
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            omega)
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            rw [blockSwap_size, partition_size]; omega)
      let sub2 := downwave lt sub1.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
        (by have : part.split ≤ sortedStart :=
              (partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1).2
            omega)
        (by omega) (by rw [downwave_size, blockSwap_size, partition_size]; exact h3)
      let stepStats : WaveStats :=
        (⟨part.comparisons, part.swaps, 0, 0, 0⟩ : WaveStats).seq ⟨0, bs.swaps, bs.blockSwaps, 0, 0⟩
      ⟨sub2.arr, ((stepStats.seq sub1.stats).seq sub2.stats).enterDownwave⟩ := by
  rw [downwave]; dsimp only
  split_ifs with hE hV hS1
  · omega
  · rfl
  · exact absurd (by rw [downwave_size, blockSwap_size, partition_size]) hS1
  · exact absurd (downwave_part_valid lt s start sortedStart endIdx h1 h2 h3) hV

/-- `upwaveLoop` when `leftBound = start` finishes with a single `downwave`. -/
theorem upwaveLoop_eq_done {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size)
    (hDone : leftBound = start) :
    upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd =
      downwave lt s start sortedStart endIdx (by omega) hSort hEnd := by
  rw [upwaveLoop]; dsimp only
  have h : ¬ (start < leftBound) := by omega
  simp only [h, ↓reduceDIte]

/-- `upwaveLoop` when `start < leftBound` and the loop breaks (`length < 4 * sortedLength'`). -/
theorem upwaveLoop_eq_break {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size)
    (hLoop : start < leftBound)
    (hBreak : endIdx - start + 1 < (endIdx - leftBound + 1) * 4) :
    let res1 := downwave lt s leftBound sortedStart endIdx (le_of_lt hLb) hSort hEnd
    let res2 := downwave lt res1.arr start leftBound endIdx
      hStart (by omega) (by rw [downwave_size]; exact hEnd)
    upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd =
      ⟨res2.arr, res1.stats.seq res2.stats⟩ := by
  rw [upwaveLoop]; dsimp only
  split_ifs with hres1
  · rfl
  · exact absurd (downwave_size ..) hres1

/-- `upwaveLoop` when `start < leftBound` and the loop continues (`4 * sortedLength' ≤ length`). -/
theorem upwaveLoop_eq_cont {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size)
    (hLoop : start < leftBound)
    (hCont : (endIdx - leftBound + 1) * 4 ≤ endIdx - start + 1) :
    let res1 := downwave lt s leftBound sortedStart endIdx (le_of_lt hLb) hSort hEnd
    let leftBound' := endIdx + 1 - (endIdx - leftBound + 1) * 2
    let res2 := upwaveLoop lt res1.arr start endIdx leftBound leftBound'
      (by omega) (by omega) (by omega) (by rw [downwave_size]; exact hEnd)
    upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd =
      ⟨res2.arr, res1.stats.seq res2.stats⟩ := by
  rw [upwaveLoop]; dsimp only
  split_ifs with hres1 hBreak
  · omega
  · rfl
  · exact absurd (downwave_size ..) hres1

/-- Unfolding of `upwave` on a single-element range (`start = endIdx`). -/
theorem upwave_eq_single {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start : ℕ) (h2 : start < s.size) :
    upwave lt s start start (le_refl start) h2 = ⟨s, WaveStats.zero.enterUpwave⟩ := by
  rw [upwave]; simp

/-- Unfolding of `upwave` on a nontrivial range (`start < endIdx`). -/
theorem upwave_eq_step {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start < endIdx) (h2 : endIdx < s.size) :
    upwave lt s start endIdx (le_of_lt h1) h2 =
      let res := upwaveLoop lt s start endIdx endIdx (endIdx - 1)
        (by omega) (by omega) (le_refl endIdx) h2
      ⟨res.arr, res.stats.enterUpwave⟩ := by
  rw [upwave]
  have hne : start ≠ endIdx := Nat.ne_of_lt h1
  simp only [hne, ↓reduceDIte]

/-- Top-level Basic Wave Sort driver
(Listing 1, `main.tex:86-91`; Appendix A, `main.tex:803-808`). -/
@[expose] def waveSort {α : Type u} (lt : α → α → Bool) (s : Array α) : WaveResult α :=
  if h : s.size < 2 then
    ⟨s, WaveStats.zero⟩
  else
    upwave lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)

/-- `waveSort` on arrays of length `< 2` returns the input unchanged with zero stats. -/
theorem waveSort_of_size_lt_two {α : Type u} (lt : α → α → Bool) (s : Array α)
    (h : s.size < 2) : waveSort lt s = ⟨s, WaveStats.zero⟩ := by
  unfold waveSort; simp [h]

/-- `waveSort` on arrays of length `≥ 2` delegates to `upwave` on `[0, s.size - 1]`. -/
theorem waveSort_of_two_le_size {α : Type u} (lt : α → α → Bool) (s : Array α)
    (h : 2 ≤ s.size) :
    waveSort lt s = upwave lt s 0 (s.size - 1) (Nat.zero_le _) (by omega) := by
  unfold waveSort
  have hnot : ¬ (s.size < 2) := by omega
  simp [hnot]

/-- `waveSort` preserves array size. -/
theorem waveSort_size {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).arr.size = s.size := by
  unfold waveSort
  split_ifs
  · rfl
  · exact upwave_size ..

/-! ### Listing 2 (`main.tex:103-121`) vs Appendix A (`main.tex:783-801`) equivalence -/

/-- Exact Listing 2 (`main.tex:103-121`) version of `upwave`, whose loop has no entry guard
(`for { ... }`) and therefore runs one extra `downwave(start, start, end)` no-op when
`end - start + 1 = 2`. -/
def upwaveListing2 {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) : WaveResult α :=
  if hEq : start = endIdx then
    ⟨s, WaveStats.zero.enterUpwave⟩
  else
    let res1 := downwave lt s (endIdx - 1) endIdx endIdx (by omega) (le_refl endIdx) h2
    have hres1_size : res1.arr.size = s.size := downwave_size ..
    let sortedStart' := endIdx - 1
    let sortedLength' := endIdx - sortedStart' + 1
    let length := endIdx - start + 1
    if hBreak : length < sortedLength' * 4 then
      let res2 := downwave lt res1.arr start sortedStart' endIdx
        (by omega) (by omega) (by rw [hres1_size]; exact h2)
      ⟨res2.arr, (res1.stats.seq res2.stats).enterUpwave⟩
    else
      let leftBound' := endIdx + 1 - sortedLength' * 2
      let res2 := upwaveLoop lt res1.arr start endIdx sortedStart' leftBound'
        (by omega) (by omega) (by omega) (by rw [hres1_size]; exact h2)
      ⟨res2.arr, (res1.stats.seq res2.stats).enterUpwave⟩

/-- Listing 2 (`main.tex:103-121`) and Appendix A (`main.tex:783-801`) produce the exact same
output array, comparison count, swap count, and block-swap move count on every input. -/
theorem upwaveListing2_equiv {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    let r1 := upwaveListing2 lt s start endIdx h1 h2
    let r2 := upwave lt s start endIdx h1 h2
    r1.arr = r2.arr ∧
    r1.stats.comparisons = r2.stats.comparisons ∧
    r1.stats.swaps = r2.stats.swaps ∧
    r1.stats.blockSwaps = r2.stats.blockSwaps := by
  dsimp only
  rw [upwaveListing2, upwave]
  by_cases hEq : start = endIdx
  · simp [hEq]
  · simp only [hEq, ↓reduceDIte]
    rw [upwaveLoop]
    dsimp only
    by_cases hLt : start < endIdx - 1
    · have hres1 : (downwave lt s (endIdx - 1) endIdx endIdx
          (by omega) (le_refl endIdx) h2).arr.size = s.size := downwave_size ..
      simp only [hLt, hres1, ↓reduceDIte]
      split_ifs <;> simp
    · have hLen2 : endIdx - 1 = start := by omega
      have hBreak : endIdx - start + 1 < (endIdx - (endIdx - 1) + 1) * 4 := by omega
      simp only [hLt, ↓reduceDIte, hBreak]
      have hnoop : ∀ (a : Array α) (ha : endIdx < a.size),
          downwave lt a start (endIdx - 1) endIdx (by omega) (by omega) ha =
            ⟨a, WaveStats.zero.enterDownwave⟩ := by
        intro a ha
        rw [downwave]
        have h0 : endIdx - 1 - start = 0 := by omega
        simp [h0]
      rw [hnoop]
      have hd_eq : downwave lt s (endIdx - 1) endIdx endIdx (by omega) (le_refl endIdx) h2 =
          downwave lt s start endIdx endIdx (by omega) (le_refl endIdx) h2 := by
        simp only [hLen2]
      simp [hd_eq]

/-! ### Permutation preservation for arbitrary comparator `lt` -/

/-- Strong-induction proof that `downwave`, `upwaveLoop`, and `upwave` always return a
`PermRange` on `[start, endIdx]` for *any* boolean comparator `lt` (even non-transitive ones). -/
private theorem basicWave_permRange_aux {α : Type u} (lt : α → α → Bool) :
    ∀ n : ℕ,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
          (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
          endIdx - start + 1 = n →
          PermRange s (downwave lt s start sortedStart endIdx h1 h2 h3).arr start endIdx) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
          endIdx - start + 1 = n →
          PermRange s (upwave lt s start endIdx h1 h2).arr start endIdx) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (downwave lt s start sortedStart endIdx h1 h2 h3).arr start endIdx := by
      intro s start sortedStart endIdx h1 h2 h3 hspan
      rw [downwave]
      dsimp only
      split_ifs with hEmpty hvalid hm_r hp_r hm_l hp_r2 hp_r3 hsub1_sz hsub1_sz'
      · exact permRange_refl s start endIdx
      · have hpart := partition_permRange lt s start sortedStart
          (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)
        have hsub := (ih (sortedStart - start) (by omega)).2 _ start (sortedStart - 1)
          (by omega) (by rw [hpart.2.1]; omega) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_mono hsub (le_refl _) (by omega))
      · have hpart := partition_permRange lt s start sortedStart
          (sortedStart + (endIdx - sortedStart) / 2) (by omega) (by omega)
        have hsub := (ih (sortedStart + (endIdx - sortedStart) / 2 - start) (by omega)).1 _
          start sortedStart (sortedStart + (endIdx - sortedStart) / 2 - 1) h1 (by omega)
          (by rw [hpart.2.1]; omega) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_mono hsub (le_refl _) (by omega))
      · set p := sortedStart + (endIdx - sortedStart) / 2
        have hpart := partition_permRange lt s start sortedStart p (by omega) (by omega)
        have hbounds := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
        set m := (partition lt s start sortedStart p (by omega) (by omega)).split
        have hbs := blockSwap_permRange _ m sortedStart p (by omega) (by omega)
          (by rw [hpart.2.1]; omega)
        have hsub := (ih (endIdx - m) (by omega)).2 _ (m + 1) endIdx (by omega)
          (by rw [hbs.2.1, hpart.2.1]; exact h3) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_trans (permRange_mono hbs (by omega) (by omega))
            (permRange_mono hsub (by omega) (le_refl _)))
      · set p := sortedStart + (endIdx - sortedStart) / 2
        have hpart := partition_permRange lt s start sortedStart p (by omega) (by omega)
        have hbounds := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
        set m := (partition lt s start sortedStart p (by omega) (by omega)).split
        have hbs := blockSwap_permRange _ m sortedStart p (by omega) (by omega)
          (by rw [hpart.2.1]; omega)
        have hsub := (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).1 _
          (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
          (by rw [hbs.2.1, hpart.2.1]; exact h3) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_trans (permRange_mono hbs (by omega) (by omega))
            (permRange_mono hsub (by omega) (le_refl _)))
      · set p := sortedStart + (endIdx - sortedStart) / 2
        have hpart := partition_permRange lt s start sortedStart p (by omega) (by omega)
        have hbounds := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
        set m := (partition lt s start sortedStart p (by omega) (by omega)).split
        have hbs := blockSwap_permRange _ m sortedStart p (by omega) (by omega)
          (by rw [hpart.2.1]; omega)
        have hsub1 := (ih (m - start) (by omega)).2 _ start (m - 1) (by omega)
          (by rw [hbs.2.1, hpart.2.1]; omega) (by omega)
        have hsub2 := (ih (endIdx - m) (by omega)).2 _ (m + 1) endIdx (by omega)
          (by rw [hsub1.2.1, hbs.2.1, hpart.2.1]; exact h3) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_trans (permRange_mono hbs (by omega) (by omega))
            (permRange_trans (permRange_mono hsub1 (le_refl _) (by omega))
              (permRange_mono hsub2 (by omega) (le_refl _))))
      · exfalso
        exact hsub1_sz (by rw [upwave_size, blockSwap_size]; exact (partition_permRange ..).2.1)
      · set p := sortedStart + (endIdx - sortedStart) / 2
        have hpart := partition_permRange lt s start sortedStart p (by omega) (by omega)
        have hbounds := partition_split_bounds lt s start sortedStart p (by omega) (by omega) h1
        set m := (partition lt s start sortedStart p (by omega) (by omega)).split
        have hbs := blockSwap_permRange _ m sortedStart p (by omega) (by omega)
          (by rw [hpart.2.1]; omega)
        have hsub1 := (ih (m + p - sortedStart - start) (by omega)).1 _
          start m (m + p - sortedStart - 1) (by omega) (by omega)
          (by rw [hbs.2.1, hpart.2.1]; omega) (by omega)
        have hsub2 := (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).1 _
          (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
          (by rw [hsub1.2.1, hbs.2.1, hpart.2.1]; exact h3) (by omega)
        exact permRange_trans (permRange_mono hpart (le_refl _) (by omega))
          (permRange_trans (permRange_mono hbs (by omega) (by omega))
            (permRange_trans (permRange_mono hsub1 (le_refl _) (by omega))
              (permRange_mono hsub2 (by omega) (le_refl _))))
      · exfalso
        exact hsub1_sz' (by rw [downwave_size, blockSwap_size]; exact (partition_permRange ..).2.1)
      · exact permRange_mono (partition_permRange ..) (le_refl _) (by omega)
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        PermRange s (upwaveLoop lt s start endIdx sortedStart leftBound hStart hLb hSort hEnd).arr
          start endIdx := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan
        rw [upwaveLoop]
        dsimp only
        split_ifs with hLoop hres1 hBreak
        · have h1 := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd rfl
          have h2 := hdown _ start lb endIdx hStart (by omega) (by rw [h1.2.1]; exact hEnd) hspan
          exact permRange_trans (permRange_mono h1 hStart (le_refl _)) h2
        · have h1 := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd rfl
          have h2 := ihlb (endIdx + 1 - (endIdx - lb + 1) * 2) (by omega) _ start endIdx lb
            (by omega) (by omega) (by omega) (by rw [h1.2.1]; exact hEnd) hspan
          exact permRange_trans (permRange_mono h1 hStart (le_refl _)) h2
        · exact absurd (downwave_size ..) hres1
        · exact hdown s start sortedStart endIdx (by omega) hSort hEnd hspan
    refine ⟨hdown, ?_⟩
    intro s start endIdx h1 h2 hspan
    rw [upwave]
    split_ifs with hEq
    · exact permRange_refl s start endIdx
    · exact hloop (endIdx - 1) s start endIdx endIdx (by omega) (by omega) (le_refl endIdx) h2
        hspan

/-- `downwave` permutes only indices inside `[start, endIdx]` for any comparator `lt`. -/
theorem downwave_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    PermRange s (downwave lt s start sortedStart endIdx h1 h2 h3).arr start endIdx :=
  (basicWave_permRange_aux lt (endIdx - start + 1)).1 s start sortedStart endIdx h1 h2 h3 rfl

/-- `upwave` permutes only indices inside `[start, endIdx]` for any comparator `lt`. -/
theorem upwave_permRange {α : Type u} (lt : α → α → Bool) (s : Array α)
    (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size) :
    PermRange s (upwave lt s start endIdx h1 h2).arr start endIdx :=
  (basicWave_permRange_aux lt (endIdx - start + 1)).2 s start endIdx h1 h2 rfl

/-- Basic Wave Sort produces a permutation of its input for *any* boolean comparator `lt`. -/
theorem waveSort_perm {α : Type u} (lt : α → α → Bool) (s : Array α) :
    (waveSort lt s).arr.toList.Perm s.toList := by
  unfold waveSort
  split_ifs
  · exact List.Perm.refl _
  · exact (upwave_permRange lt s 0 (s.size - 1) (Nat.zero_le _) (by omega)).1

/-! ### Full sorting correctness under any total transitive relation `r` -/

/-- Helper: given `PermRange s s' a b` and an upper/lower bound on `[a, b]`, transfer sortedness
and pivot bounds cleanly across the two sub-intervals of `downwave`. -/
private theorem basicWave_sorted_aux {α : Type u} (r : α → α → Prop)
    [DecidableRel r] [Std.Total r] [IsTrans α r] :
    ∀ n : ℕ,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
          (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
          endIdx - start + 1 = n →
          SortedRange r s sortedStart endIdx →
          SortedRange r (downwave (StrictLtOf r) s start sortedStart endIdx h1 h2 h3).arr
            start endIdx) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
          endIdx - start + 1 = n →
          SortedRange r (upwave (StrictLtOf r) s start endIdx h1 h2).arr start endIdx) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange r s sortedStart endIdx →
        SortedRange r (downwave (StrictLtOf r) s start sortedStart endIdx h1 h2 h3).arr
          start endIdx := by
      intro s start sortedStart endIdx h1 h2 h3 hspan hsort
      by_cases hEmpty : sortedStart - start = 0
      · rw [downwave_eq_empty (by omega)]
        have hEq : start = sortedStart := by omega
        subst hEq
        exact hsort
      · set p := sortedStart + (endIdx - sortedStart) / 2
        have hp_ge : sortedStart ≤ p := by omega
        have hp_le : p ≤ endIdx := by omega
        have hpspec := partition_spec r s start sortedStart p (by omega) (by omega) h1 hp_ge
        set part := partition (StrictLtOf r) s start sortedStart p (by omega) (by omega)
        have hpart_perm : PermRange s part.arr start (sortedStart - 1) := hpspec.1
        have hpart_size : part.arr.size = s.size := hpart_perm.2.1
        have hm_ge : start ≤ part.split := hpspec.2.1
        have hm_le : part.split ≤ sortedStart := hpspec.2.2.1
        have hpart_le : ∀ k, start ≤ k → k < part.split → (hk : k < part.arr.size) →
            r (part.arr[k]'hk) (s[p]'(by omega)) := hpspec.2.2.2.2.1
        have hpart_ge : ∀ k, part.split ≤ k → k < sortedStart → (hk : k < part.arr.size) →
            r (s[p]'(by omega)) (part.arr[k]'hk) := hpspec.2.2.2.2.2
        have hpart_sort : SortedRange r part.arr sortedStart endIdx :=
          sortedRange_of_eqOutside_right hpart_perm.2 (by omega) hsort
        have hpart_piv : part.arr[p]'(by rw [hpart_size]; omega) = s[p]'(by omega) :=
          eqOutside_get hpart_perm.2 (by omega) (by rw [hpart_size]; omega) (Or.inr (by omega))
        set m := part.split
        by_cases hm_r : m = sortedStart
        · by_cases hp_r : p = sortedStart
          · rw [downwave_eq_right_upwave (by omega) hm_r hp_r]
            set sub := upwave (StrictLtOf r) part.arr start (sortedStart - 1)
              (by omega) (by rw [hpart_size]; omega)
            have hsub_perm : PermRange part.arr sub.arr start (sortedStart - 1) :=
              upwave_permRange _ part.arr start (sortedStart - 1) (by omega)
                (by rw [hpart_size]; omega)
            have hsub_sortL : SortedRange r sub.arr start (sortedStart - 1) :=
              (ih (sortedStart - start) (by omega)).2 part.arr start (sortedStart - 1)
                (by omega) (by rw [hpart_size]; omega) (by omega)
            have hsub_sortR : SortedRange r sub.arr sortedStart endIdx :=
              sortedRange_of_eqOutside_right hsub_perm.2 (by omega) hpart_sort
            have hsub_piv : sub.arr[sortedStart]'(by rw [hsub_perm.2.1, hpart_size]; omega) =
                s[p]'(by omega) := by
              rw [eqOutside_get hsub_perm.2 (by rw [hpart_size]; omega)
                (by rw [hsub_perm.2.1, hpart_size]; omega) (Or.inr (by omega))]
              simpa [hp_r] using hpart_piv
            have hallL : AllRelRight r sub.arr start (sortedStart - 1) (s[p]'(by omega)) :=
              allRelRight_of_permRange hsub_perm (by rw [hpart_size]; omega)
                (fun k hkl hku hk => hpart_le k hkl (by omega) hk)
            refine sortedRange_append (mid := sortedStart - 1) hsub_sortL
              (by simpa [show sortedStart - 1 + 1 = sortedStart by omega] using hsub_sortR) ?_
            intro i j hi hiu hj hjend hi' hj'
            have h1' : r (sub.arr[i]'hi') (s[p]'(by omega)) := hallL i hi hiu hi'
            by_cases hjeq : j = sortedStart
            · subst hjeq; rwa [hsub_piv]
            · have h2' : r (s[p]'(by omega)) (sub.arr[j]'hj') := by
                rw [← hsub_piv]
                exact hsub_sortR sortedStart j (le_refl _) (by omega) hjend
                  (by rw [hsub_perm.2.1, hpart_size]; omega) hj'
              exact IsTrans.trans _ (s[p]'(by omega)) _ h1' h2'
          · rw [downwave_eq_right_downwave (by omega) hm_r hp_r]
            set sub := downwave (StrictLtOf r) part.arr start sortedStart (p - 1) h1 (by omega)
              (by rw [hpart_size]; omega)
            have hsub_perm : PermRange part.arr sub.arr start (p - 1) :=
              downwave_permRange _ part.arr start sortedStart (p - 1) h1 (by omega)
                (by rw [hpart_size]; omega)
            have hsub_sortL : SortedRange r sub.arr start (p - 1) :=
              (ih (p - start) (by omega)).1 part.arr start sortedStart (p - 1) h1 (by omega)
                (by rw [hpart_size]; omega) (by omega)
                (sortedRange_subrange hpart_sort (le_refl _) (by omega))
            have hsub_sortR : SortedRange r sub.arr p endIdx :=
              sortedRange_of_eqOutside_right hsub_perm.2 (by omega)
                (sortedRange_subrange hpart_sort hp_ge (le_refl _))
            have hsub_piv : sub.arr[p]'(by rw [hsub_perm.2.1, hpart_size]; omega) =
                s[p]'(by omega) := by
              rw [eqOutside_get hsub_perm.2 (by rw [hpart_size]; omega)
                (by rw [hsub_perm.2.1, hpart_size]; omega) (Or.inr (by omega))]
              exact hpart_piv
            have hallL_part : AllRelRight r part.arr start (p - 1) (s[p]'(by omega)) := by
              intro k hkl hku hk
              by_cases hks : k < sortedStart
              · exact hpart_le k hkl (by omega) hk
              · rw [← hpart_piv]
                exact hpart_sort k p (by omega) (by omega) hp_le hk (by rw [hpart_size]; omega)
            have hallL : AllRelRight r sub.arr start (p - 1) (s[p]'(by omega)) :=
              allRelRight_of_permRange hsub_perm (by rw [hpart_size]; omega) hallL_part
            refine sortedRange_append (mid := p - 1) hsub_sortL
              (by simpa [show p - 1 + 1 = p by omega] using hsub_sortR) ?_
            intro i j hi hiu hj hjend hi' hj'
            have h1' : r (sub.arr[i]'hi') (s[p]'(by omega)) := hallL i hi hiu hi'
            by_cases hjeq : j = p
            · subst hjeq; rwa [hsub_piv]
            · have h2' : r (s[p]'(by omega)) (sub.arr[j]'hj') := by
                rw [← hsub_piv]
                exact hsub_sortR p j (le_refl _) (by omega) hjend
                  (by rw [hsub_perm.2.1, hpart_size]; omega) hj'
              exact IsTrans.trans _ (s[p]'(by omega)) _ h1' h2'
        · -- `m < sortedStart`: execute `blockSwap(m, sortedStart, p)`.
          have hmr_lt : m < sortedStart := by omega
          have hbs_spec := blockSwap_spec (rRel := r) part.arr m sortedStart p hmr_lt hp_ge
            (by rw [hpart_size]; omega) (sortedRange_subrange hpart_sort (le_refl _) hp_le)
            (fun k hkl hku hk => by rw [hpart_piv]; exact hpart_ge k hkl (by omega) hk)
          set bs := blockSwap part.arr m sortedStart p (le_of_lt hmr_lt) hp_ge
            (by rw [hpart_size]; omega)
          set pivIdx := m + (p - sortedStart)
          have hbs_perm : PermRange part.arr bs.arr m p := hbs_spec.1
          have hbs_size : bs.arr.size = s.size := by rw [hbs_perm.2.1, hpart_size]
          have hbs_piv : bs.arr[pivIdx]'(by rw [hbs_size]; omega) = s[p]'(by omega) := by
            simpa [hpart_piv] using hbs_spec.2.1
          have hbs_sortMid : SortedRange r bs.arr m pivIdx := hbs_spec.2.2.1
          have hbs_geR1 : AllRelLeft r bs.arr (pivIdx + 1) p (s[p]'(by omega)) := by
            intro k hkl hku hk
            simpa [hpart_piv] using hbs_spec.2.2.2 k hkl hku hk
          have hbs_sortTail : SortedRange r bs.arr (p + 1) endIdx :=
            sortedRange_of_eqOutside_right hbs_perm.2 (by omega)
              (sortedRange_subrange hpart_sort (by omega) (le_refl _))
          have hbs_geTail : AllRelLeft r bs.arr (p + 1) endIdx (s[p]'(by omega)) := by
            intro k hkl hku hk
            rw [eqOutside_get hbs_perm.2 (by rw [hpart_size]; omega) hk (Or.inr (by omega)),
              ← hpart_piv]
            exact hpart_sort p k hp_ge (by omega) hku (by rw [hpart_size]; omega)
              (by rw [hpart_size]; omega)
          have hbs_geAllR : AllRelLeft r bs.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
            intro k hkl hku hk
            by_cases hkp : k ≤ p
            · exact hbs_geR1 k hkl hkp hk
            · exact hbs_geTail k (by omega) hku hk
          by_cases hm_l : m = start
          · by_cases hp_r : p = sortedStart
            · rw [downwave_eq_left_upwave (by omega) hm_l hp_r]
              have hpiv_eq : pivIdx = start := by omega
              set sub := upwave (StrictLtOf r) bs.arr (m + 1) endIdx
                (by omega) (by rw [hbs_size]; exact h3)
              change SortedRange r sub.arr start endIdx
              have hsub_perm : PermRange bs.arr sub.arr (m + 1) endIdx :=
                upwave_permRange (StrictLtOf r) bs.arr (m + 1) endIdx
                  (by omega) (by rw [hbs_size]; exact h3)
              have hsub_sortR : SortedRange r sub.arr (m + 1) endIdx :=
                (ih (endIdx - m) (by omega)).2 bs.arr (m + 1) endIdx
                  (by omega) (by rw [hbs_size]; exact h3) (by omega)
              have hsub_piv : sub.arr[start]'(by rw [hsub_perm.2.1, hbs_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub_perm.2.1, hbs_size]; omega) (Or.inl (by omega))]
                simpa [hpiv_eq] using hbs_piv
              have hsub_geR : AllRelLeft r sub.arr (start + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft r bs.arr (m + 1) endIdx (s[p]'(by omega)) := by
                  have heq : m + 1 = pivIdx + 1 := by omega
                  rwa [heq]
                have h := allRelLeft_of_permRange hsub_perm (by rw [hbs_size]; exact h3) h0
                rwa [hm_l] at h
              exact sortedRange_pivot (p := start) (by rw [hsub_perm.2.1, hbs_size]; omega)
                (fun hlt => by omega)
                (fun _ => by rwa [hm_l] at hsub_sortR)
                (fun hlt => by omega)
                (fun _ => by rwa [hsub_piv])
            · rw [downwave_eq_left_downwave (by omega) hm_l hp_r]
              have hp_lt_end : p < endIdx := by omega
              have hpiv_eq : m + p - sortedStart = pivIdx := by omega
              set sub := downwave (StrictLtOf r) bs.arr (m + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hbs_size]; exact h3)
              change SortedRange r sub.arr start endIdx
              have hsub_perm : PermRange bs.arr sub.arr (m + p - sortedStart + 1) endIdx :=
                downwave_permRange (StrictLtOf r) bs.arr
                  (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hbs_size]; exact h3)
              have hsub_sortR : SortedRange r sub.arr (m + p - sortedStart + 1) endIdx :=
                (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).1
                  bs.arr (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hbs_size]; exact h3) (by omega) hbs_sortTail
              have hsub_sortL : SortedRange r sub.arr start pivIdx := by
                have h := sortedRange_of_eqOutside_left hsub_perm.2 (by omega) hbs_sortMid
                rwa [hm_l] at h
              have hsub_piv : sub.arr[pivIdx]'(by rw [hsub_perm.2.1, hbs_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub_perm.2.1, hbs_size]; omega) (Or.inl (by omega))]
                exact hbs_piv
              have hsub_geR : AllRelLeft r sub.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft r bs.arr (m + p - sortedStart + 1) endIdx
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelLeft_of_permRange hsub_perm (by rw [hbs_size]; exact h3) h0
                rwa [hpiv_eq] at h
              exact sortedRange_pivot (p := pivIdx) (by rw [hsub_perm.2.1, hbs_size]; omega)
                (fun _ => sortedRange_subrange hsub_sortL (le_refl _) (by omega))
                (fun _ => by rwa [hpiv_eq] at hsub_sortR)
                (fun _ k hkl hku hk => by
                  rw [hsub_piv, ← hsub_piv]
                  exact hsub_sortL k pivIdx hkl (by omega) (le_refl _) hk
                    (by rw [hsub_perm.2.1, hbs_size]; omega))
                (fun _ => by rwa [hsub_piv])
          · have hbs_leAllL : AllRelRight r bs.arr start (pivIdx - 1) (s[p]'(by omega)) := by
              intro k hkl hku hk
              by_cases hkm : k < m
              · rw [eqOutside_get hbs_perm.2 (by rw [hpart_size]; omega) hk (Or.inl hkm)]
                exact hpart_le k hkl hkm (by rw [hpart_size]; omega)
              · rw [← hbs_piv]
                exact hbs_sortMid k pivIdx (by omega) (by omega) (le_refl _) hk
                  (by rw [hbs_size]; omega)
            by_cases hp_r : p = sortedStart
            · rw [downwave_eq_mid_upwave (by omega) hm_r hm_l hp_r]
              have hpiv_eq : pivIdx = m := by omega
              set sub1 := upwave (StrictLtOf r) bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega)
              have hsub1_perm := upwave_permRange (StrictLtOf r) bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega)
              have hsub1_size : sub1.arr.size = s.size := by rw [hsub1_perm.2.1, hbs_size]
              have hsub1_sortL := (ih (m - start) (by omega)).2 bs.arr start (m - 1)
                (by omega) (by rw [hbs_size]; omega) (by omega)
              set sub2 := upwave (StrictLtOf r) sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3)
              change SortedRange r sub2.arr start endIdx
              have hsub2_perm := upwave_permRange (StrictLtOf r) sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3)
              have hsub2_sortR := (ih (endIdx - m) (by omega)).2 sub1.arr (m + 1) endIdx
                (by omega) (by rw [hsub1_size]; exact h3) (by omega)
              have hsub2_sortL : SortedRange r sub2.arr start (m - 1) :=
                sortedRange_of_eqOutside_left hsub2_perm.2 (by omega) hsub1_sortL
              have hsub2_piv : sub2.arr[m]'(by rw [hsub2_perm.2.1, hsub1_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega)
                  (by rw [hsub2_perm.2.1, hsub1_size]; omega) (Or.inl (by omega)),
                  eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub1_size]; omega) (Or.inr (by omega))]
                simpa [hpiv_eq] using hbs_piv
              have hsub1_leL : AllRelRight r sub1.arr start (m - 1) (s[p]'(by omega)) :=
                allRelRight_of_permRange hsub1_perm (by rw [hbs_size]; omega)
                  (by rwa [← hpiv_eq])
              have hsub2_leL : AllRelRight r sub2.arr start (m - 1) (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega) hk (Or.inl (by omega))]
                exact hsub1_leL k hkl hku (by rw [hsub1_size]; omega)
              have hsub1_geR : AllRelLeft r sub1.arr (m + 1) endIdx (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega) hk (Or.inr (by omega))]
                exact hbs_geAllR k (by omega) hku (by rw [hbs_size]; omega)
              have hsub2_geR : AllRelLeft r sub2.arr (m + 1) endIdx (s[p]'(by omega)) :=
                allRelLeft_of_permRange hsub2_perm (by rw [hsub1_size]; exact h3) hsub1_geR
              exact sortedRange_pivot (p := m) (by rw [hsub2_perm.2.1, hsub1_size]; omega)
                (fun _ => hsub2_sortL)
                (fun _ => hsub2_sortR)
                (fun _ => by rwa [hsub2_piv])
                (fun _ => by rwa [hsub2_piv])
            · rw [downwave_eq_mid_downwave (by omega) hm_r hm_l hp_r]
              have hp_lt_end : p < endIdx := by omega
              have hpiv_eq : m + p - sortedStart = pivIdx := by omega
              set sub1 := downwave (StrictLtOf r) bs.arr start m (m + p - sortedStart - 1)
                (by omega) (by omega) (by rw [hbs_size]; omega)
              have hsub1_perm : PermRange bs.arr sub1.arr start (m + p - sortedStart - 1) :=
                downwave_permRange (StrictLtOf r) bs.arr start m
                  (m + p - sortedStart - 1) (by omega) (by omega) (by rw [hbs_size]; omega)
              have hsub1_size : sub1.arr.size = s.size := by rw [hsub1_perm.2.1, hbs_size]
              have hsub1_sortL : SortedRange r sub1.arr start (m + p - sortedStart - 1) :=
                (ih (m + p - sortedStart - start) (by omega)).1 bs.arr
                  start m (m + p - sortedStart - 1) (by omega) (by omega)
                  (by rw [hbs_size]; omega) (by omega)
                  (sortedRange_subrange hbs_sortMid (le_refl _) (by omega))
              set sub2 := downwave (StrictLtOf r) sub1.arr (m + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hsub1_size]; exact h3)
              change SortedRange r sub2.arr start endIdx
              have hsub2_perm : PermRange sub1.arr sub2.arr (m + p - sortedStart + 1) endIdx :=
                downwave_permRange (StrictLtOf r) sub1.arr
                  (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hsub1_size]; exact h3)
              have hsub1_sortTail : SortedRange r sub1.arr (p + 1) endIdx :=
                sortedRange_of_eqOutside_right hsub1_perm.2 (by omega) hbs_sortTail
              have hsub2_sortR : SortedRange r sub2.arr (m + p - sortedStart + 1) endIdx :=
                (ih (endIdx - (m + p - sortedStart + 1) + 1) (by omega)).1
                  sub1.arr (m + p - sortedStart + 1) (p + 1) endIdx (by omega) (by omega)
                  (by rw [hsub1_size]; exact h3) (by omega) hsub1_sortTail
              have hsub2_sortL : SortedRange r sub2.arr start (pivIdx - 1) := by
                have h := sortedRange_of_eqOutside_left hsub2_perm.2 (by omega) hsub1_sortL
                rwa [hpiv_eq] at h
              have hsub2_piv : sub2.arr[pivIdx]'(by rw [hsub2_perm.2.1, hsub1_size]; omega) =
                  s[p]'(by omega) := by
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega)
                  (by rw [hsub2_perm.2.1, hsub1_size]; omega) (Or.inl (by omega)),
                  eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega)
                  (by rw [hsub1_size]; omega) (Or.inr (by omega))]
                exact hbs_piv
              have hsub1_leL : AllRelRight r sub1.arr start (pivIdx - 1) (s[p]'(by omega)) := by
                have h0 : AllRelRight r bs.arr start (m + p - sortedStart - 1)
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelRight_of_permRange hsub1_perm (by rw [hbs_size]; omega) h0
                rwa [hpiv_eq] at h
              have hsub2_leL : AllRelRight r sub2.arr start (pivIdx - 1) (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub2_perm.2 (by rw [hsub1_size]; omega) hk (Or.inl (by omega))]
                exact hsub1_leL k hkl hku (by rw [hsub1_size]; omega)
              have hsub1_geR : AllRelLeft r sub1.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                intro k hkl hku hk
                rw [eqOutside_get hsub1_perm.2 (by rw [hbs_size]; omega) hk (Or.inr (by omega))]
                exact hbs_geAllR k hkl hku (by rw [hbs_size]; omega)
              have hsub2_geR : AllRelLeft r sub2.arr (pivIdx + 1) endIdx (s[p]'(by omega)) := by
                have h0 : AllRelLeft r sub1.arr (m + p - sortedStart + 1) endIdx
                    (s[p]'(by omega)) := by
                  rwa [hpiv_eq]
                have h := allRelLeft_of_permRange hsub2_perm (by rw [hsub1_size]; exact h3) h0
                rwa [hpiv_eq] at h
              exact sortedRange_pivot (p := pivIdx) (by rw [hsub2_perm.2.1, hsub1_size]; omega)
                (fun _ => hsub2_sortL)
                (fun _ => by rwa [hpiv_eq] at hsub2_sortR)
                (fun _ => by rwa [hsub2_piv])
                (fun _ => by rwa [hsub2_piv])
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        SortedRange r s sortedStart endIdx →
        SortedRange r
          (upwaveLoop (StrictLtOf r) s start endIdx sortedStart leftBound
            hStart hLb hSort hEnd).arr start endIdx := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan hsort
        rw [upwaveLoop]
        dsimp only
        split_ifs with hLoop hres1 hBreak
        · have h1 := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd rfl hsort
          exact hdown _ start lb endIdx hStart (by omega)
            (by rw [downwave_size]; exact hEnd) hspan h1
        · have h1 := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd rfl hsort
          exact ihlb (endIdx + 1 - (endIdx - lb + 1) * 2) (by omega) _ start endIdx lb
            (by omega) (by omega) (by omega) (by rw [downwave_size]; exact hEnd) hspan h1
        · exact absurd (downwave_size ..) hres1
        · exact hdown s start sortedStart endIdx (by omega) hSort hEnd hspan hsort
    refine ⟨hdown, ?_⟩
    intro s start endIdx h1 h2 hspan
    rw [upwave]
    split_ifs with hEq
    · subst hEq
      exact sortedRange_singleton s start
    · exact hloop (endIdx - 1) s start endIdx endIdx (by omega) (by omega) (le_refl endIdx) h2
        hspan (sortedRange_singleton s endIdx)

/-- Full sorting correctness of Basic Wave Sort (`main.tex:60-305`, Appendix A) under any
decidable total transitive relation `r`. -/
theorem waveSort_sorted {α : Type u} (r : α → α → Prop) [DecidableRel r]
    [Std.Total r] [IsTrans α r] (s : Array α) :
    (waveSort (StrictLtOf r) s).arr.toList.Pairwise r := by
  rw [← sortedRange_full_iff_pairwise]
  unfold waveSort
  split_ifs with hlt
  · intro i j _ hij hj hi hj'
    dsimp at hi hj'
    omega
  · have h := (basicWave_sorted_aux r s.size).2 s 0 (s.size - 1) (Nat.zero_le _) (by omega)
      (by omega)
    simpa [waveSort_size, upwave_size] using h

/-- Full sorting correctness of Basic Wave Sort specialized to any `LinearOrder α`:
the output is both a permutation of `s` and sorted in ascending (`≤`) order. -/
theorem waveSort_correct {α : Type u} [LinearOrder α] (s : Array α) :
    let res := waveSort (fun a b => decide (a < b)) s
    res.arr.toList.Perm s.toList ∧ res.arr.toList.Pairwise (· ≤ ·) := by
  have heq : (fun a b : α => decide (a < b)) = StrictLtOf (· ≤ ·) := by
    funext a b
    exact (strictLtOf_linearOrder a b).symm
  rw [heq]
  exact ⟨waveSort_perm _ s, waveSort_sorted (· ≤ ·) s⟩

/-! ### `Cslib.Query` free-monad representation and `IsSort` / `LowerBound` certification -/

mutual

/-- Query-monad version of `downwave` in `Cslib.FreeM (LEQuery α)`. -/
def downwaveQ {α : Type} (s : Array α) (start sortedStart endIdx : ℕ)
    (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size) :
    FreeM (LEQuery α) (Array α) :=
  if hEmpty : sortedStart - start = 0 then
    pure s
  else
    let p := sortedStart + (endIdx - sortedStart) / 2
    (partitionQ s start sortedStart p (by omega) (by omega)) >>= fun ⟨s1, m⟩ =>
      if hvalid : s1.size = s.size ∧ start ≤ m ∧ m ≤ sortedStart then
        if hm_r : m = sortedStart then
          if hp_r : p = sortedStart then
            upwaveQ s1 start (sortedStart - 1) (by omega) (by omega)
          else
            downwaveQ s1 start sortedStart (p - 1) h1 (by omega) (by omega)
        else
          let s2 := (blockSwap s1 m sortedStart p (by omega) (by omega) (by omega)).arr
          have hs2_size : s2.size = s.size := by rw [blockSwap_size]; exact hvalid.1
          if hm_l : m = start then
            if hp_r : p = sortedStart then
              upwaveQ s2 (m + 1) endIdx (by omega) (by rw [hs2_size]; exact h3)
            else
              downwaveQ s2 (m + p - sortedStart + 1) (p + 1) endIdx
                (by omega) (by omega) (by rw [hs2_size]; exact h3)
          else if hp_r : p = sortedStart then
            (upwaveQ s2 start (m - 1) (by omega) (by rw [hs2_size]; omega)) >>= fun s3 =>
              if hs3 : s3.size = s.size then
                upwaveQ s3 (m + 1) endIdx (by omega) (by rw [hs3]; exact h3)
              else
                pure s3
          else
            (downwaveQ s2 start m (m + p - sortedStart - 1)
              (by omega) (by omega) (by rw [hs2_size]; omega)) >>= fun s3 =>
              if hs3 : s3.size = s.size then
                downwaveQ s3 (m + p - sortedStart + 1) (p + 1) endIdx
                  (by omega) (by omega) (by rw [hs3]; exact h3)
              else
                pure s3
      else
        pure s1
termination_by (endIdx - start + 1, 0)
decreasing_by all_goals (apply Prod.Lex.left; omega)

/-- Query-monad version of `upwaveLoop` in `Cslib.FreeM (LEQuery α)`. -/
def upwaveLoopQ {α : Type} (s : Array α) (start endIdx sortedStart leftBound : ℕ)
    (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
    (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size) :
    FreeM (LEQuery α) (Array α) :=
  if hLoop : start < leftBound then
    (downwaveQ s leftBound sortedStart endIdx (le_of_lt hLb) hSort hEnd) >>= fun s1 =>
      if hs1 : s1.size = s.size then
        let sortedStart' := leftBound
        let sortedLength' := endIdx - sortedStart' + 1
        let length := endIdx - start + 1
        if hBreak : length < sortedLength' * 4 then
          downwaveQ s1 start sortedStart' endIdx hStart (by omega) (by rw [hs1]; exact hEnd)
        else
          let leftBound' := endIdx + 1 - sortedLength' * 2
          upwaveLoopQ s1 start endIdx sortedStart' leftBound'
            (by omega) (by omega) (by omega) (by rw [hs1]; exact hEnd)
      else
        pure s1
  else
    downwaveQ s start sortedStart endIdx (by omega) hSort hEnd
termination_by (endIdx - start + 1, leftBound + 1)
decreasing_by
  · apply Prod.Lex.left; omega
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega

/-- Query-monad version of `upwave` in `Cslib.FreeM (LEQuery α)`. -/
def upwaveQ {α : Type} (s : Array α) (start endIdx : ℕ)
    (h1 : start ≤ endIdx) (h2 : endIdx < s.size) : FreeM (LEQuery α) (Array α) :=
  if hEq : start = endIdx then
    pure s
  else
    upwaveLoopQ s start endIdx endIdx (endIdx - 1) (by omega) (by omega) (le_refl endIdx) h2
termination_by (endIdx - start + 1, endIdx + 2)
decreasing_by apply Prod.Lex.right; omega

end

/-- Basic Wave Sort as a `Cslib.Query` comparison sort `List α → FreeM (LEQuery α) (List α)`. -/
def waveSortQuery {α : Type} (xs : List α) : FreeM (LEQuery α) (List α) :=
  let s := xs.toArray
  if h : s.size < 2 then
    pure xs
  else
    Array.toList <$> upwaveQ s 0 (s.size - 1) (Nat.zero_le _) (by omega)

/-- Exact correspondence between `downwaveQ`/`upwaveQ` and `downwave`/`upwave` on both output
array and exact comparison query count under any `LEQuery` oracle. -/
private theorem basicWaveQ_equiv_aux {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ n : ℕ,
      (∀ (s : Array α) (start sortedStart endIdx : ℕ)
          (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
          endIdx - start + 1 = n →
          (downwaveQ s start sortedStart endIdx h1 h2 h3).eval oracle =
            (downwave (ltOfOracle oracle) s start sortedStart endIdx h1 h2 h3).arr ∧
          (downwaveQ s start sortedStart endIdx h1 h2 h3).countQueries oracle =
            (downwave (ltOfOracle oracle) s start sortedStart endIdx h1 h2 h3).stats.comparisons) ∧
      (∀ (s : Array α) (start endIdx : ℕ) (h1 : start ≤ endIdx) (h2 : endIdx < s.size),
          endIdx - start + 1 = n →
          (upwaveQ s start endIdx h1 h2).eval oracle =
            (upwave (ltOfOracle oracle) s start endIdx h1 h2).arr ∧
          (upwaveQ s start endIdx h1 h2).countQueries oracle =
            (upwave (ltOfOracle oracle) s start endIdx h1 h2).stats.comparisons) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdown : ∀ (s : Array α) (start sortedStart endIdx : ℕ)
        (h1 : start ≤ sortedStart) (h2 : sortedStart ≤ endIdx) (h3 : endIdx < s.size),
        endIdx - start + 1 = n →
        (downwaveQ s start sortedStart endIdx h1 h2 h3).eval oracle =
          (downwave (ltOfOracle oracle) s start sortedStart endIdx h1 h2 h3).arr ∧
        (downwaveQ s start sortedStart endIdx h1 h2 h3).countQueries oracle =
          (downwave (ltOfOracle oracle) s start sortedStart endIdx h1 h2 h3).stats.comparisons := by
      intro s start sortedStart endIdx h1 h2 h3 hspan
      rw [downwaveQ]
      dsimp only
      by_cases hEmpty : sortedStart - start = 0
      · rw [downwave_eq_empty (by omega)]
        simp [hEmpty]
      · simp only [hEmpty, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
        let p := sortedStart + (endIdx - sortedStart) / 2
        have hpeval := partitionQ_eval oracle s start sortedStart p (by omega) (by omega)
        have hpcnt := partitionQ_countQueries oracle s start sortedStart p (by omega) (by omega)
        set part := partition (ltOfOracle oracle) s start sortedStart p (by omega) (by omega)
        have hvalid : part.arr.size = s.size ∧ start ≤ part.split ∧ part.split ≤ sortedStart := by
          have hsz := partition_size (ltOfOracle oracle) s start sortedStart p (by omega) (by omega)
          have hb := partition_split_bounds (ltOfOracle oracle) s start sortedStart p
            (by omega) (by omega) h1
          exact ⟨hsz, hb.1, hb.2⟩
        rw [hpeval, hpcnt]
        dsimp only
        simp only [hvalid, and_self, ↓reduceDIte]
        by_cases hm_r : part.split = sortedStart
        · simp only [hm_r, ↓reduceDIte]
          split_ifs with hp_r
          · rw [downwave_eq_right_upwave (by omega) hm_r hp_r]
            have ⟨he, hc⟩ := (ih (sortedStart - start) (by omega)).2 part.arr start
              (sortedStart - 1) (by omega) (by rw [hvalid.1]; omega) (by omega)
            exact ⟨he, by rw [hc]; simp only [WaveStats.enterDownwave_comparisons,
              WaveStats.seq_comparisons, partition_comparisons]; rfl⟩
          · rw [downwave_eq_right_downwave (by omega) hm_r hp_r]
            have ⟨he, hc⟩ := (ih (p - start) (by omega)).1 part.arr start sortedStart (p - 1)
              h1 (by omega) (by rw [hvalid.1]; omega) (by omega)
            exact ⟨he, by rw [hc]; simp only [WaveStats.enterDownwave_comparisons,
              WaveStats.seq_comparisons, partition_comparisons]; rfl⟩
        · simp only [hm_r, ↓reduceDIte]
          let bs := blockSwap part.arr part.split sortedStart p (by omega) (by omega)
            (by rw [hvalid.1]; omega)
          have hbs_size : bs.arr.size = s.size := by rw [blockSwap_size, hvalid.1]
          split_ifs with hm_l hp_r hp_r2
          · rw [downwave_eq_left_upwave (by omega) hm_l hp_r]
            have ⟨he, hc⟩ := (ih (endIdx - part.split) (by omega)).2 bs.arr (part.split + 1) endIdx
              (by omega) (by rw [hbs_size]; exact h3) (by omega)
            exact ⟨he, by rw [hc]; simp only [WaveStats.enterDownwave_comparisons,
              WaveStats.seq_comparisons, partition_comparisons, Nat.add_zero]; rfl⟩
          · rw [downwave_eq_left_downwave (by omega) hm_l hp_r]
            have ⟨he, hc⟩ := (ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).1
              bs.arr (part.split + p - sortedStart + 1) (p + 1) endIdx
              (by omega) (by omega) (by rw [hbs_size]; exact h3) (by omega)
            exact ⟨he, by rw [hc]; simp only [WaveStats.enterDownwave_comparisons,
              WaveStats.seq_comparisons, partition_comparisons, Nat.add_zero]; rfl⟩
          · simp only [FreeM.eval_bind, FreeM.countQueries_bind]
            rw [downwave_eq_mid_upwave (by omega) hm_r hm_l hp_r2]
            have ⟨he1, hc1⟩ := (ih (part.split - start) (by omega)).2 bs.arr start
              (part.split - 1) (by omega) (by rw [hbs_size]; omega) (by omega)
            rw [he1, hc1]
            have hs3 : (upwave (ltOfOracle oracle) bs.arr start (part.split - 1)
                (by omega) (by rw [hbs_size]; omega)).arr.size = s.size := by
              rw [upwave_size, hbs_size]
            simp only [hs3, ↓reduceDIte]
            have ⟨he2, hc2⟩ := (ih (endIdx - part.split) (by omega)).2
              (upwave (ltOfOracle oracle) bs.arr start (part.split - 1)
                (by omega) (by rw [hbs_size]; omega)).arr
              (part.split + 1) endIdx (by omega) (by rw [hs3]; exact h3) (by omega)
            refine ⟨he2, ?_⟩
            rw [hc2]
            simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
              partition_comparisons, Nat.add_zero]
            exact (Nat.add_assoc _ _ _).symm
          · simp only [FreeM.eval_bind, FreeM.countQueries_bind]
            rw [downwave_eq_mid_downwave (by omega) hm_r hm_l hp_r2]
            have ⟨he1, hc1⟩ := (ih (part.split + p - sortedStart - start) (by omega)).1 bs.arr
              start part.split (part.split + p - sortedStart - 1)
              (by omega) (by omega) (by rw [hbs_size]; omega) (by omega)
            rw [he1, hc1]
            have hs3 : (downwave (ltOfOracle oracle) bs.arr start part.split
                (part.split + p - sortedStart - 1) (by omega) (by omega)
                (by rw [hbs_size]; omega)).arr.size = s.size := by
              rw [downwave_size, hbs_size]
            simp only [hs3, ↓reduceDIte]
            have ⟨he2, hc2⟩ := (ih (endIdx - (part.split + p - sortedStart + 1) + 1) (by omega)).1
              (downwave (ltOfOracle oracle) bs.arr start part.split
                (part.split + p - sortedStart - 1) (by omega) (by omega)
                (by rw [hbs_size]; omega)).arr
              (part.split + p - sortedStart + 1) (p + 1) endIdx
              (by omega) (by omega) (by rw [hs3]; exact h3) (by omega)
            refine ⟨he2, ?_⟩
            rw [hc2]
            simp only [WaveStats.enterDownwave_comparisons, WaveStats.seq_comparisons,
              partition_comparisons, Nat.add_zero]
            exact (Nat.add_assoc _ _ _).symm
    have hloop : ∀ (leftBound : ℕ) (s : Array α) (start endIdx sortedStart : ℕ)
        (hStart : start ≤ leftBound) (hLb : leftBound < sortedStart)
        (hSort : sortedStart ≤ endIdx) (hEnd : endIdx < s.size),
        endIdx - start + 1 = n →
        (upwaveLoopQ s start endIdx sortedStart leftBound hStart hLb hSort hEnd).eval oracle =
          (upwaveLoop (ltOfOracle oracle) s start endIdx sortedStart leftBound
            hStart hLb hSort hEnd).arr ∧
        (upwaveLoopQ s start endIdx sortedStart leftBound hStart hLb hSort hEnd).countQueries
            oracle =
          (upwaveLoop (ltOfOracle oracle) s start endIdx sortedStart leftBound
            hStart hLb hSort hEnd).stats.comparisons := by
      intro leftBound
      induction leftBound using Nat.strongRecOn with
      | ind lb ihlb =>
        intro s start endIdx sortedStart hStart hLb hSort hEnd hspan
        rw [upwaveLoopQ, upwaveLoop]
        dsimp only
        by_cases hLoop : start < lb
        · simp only [hLoop, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
          have ⟨he1, hc1⟩ := (ih (endIdx - lb + 1) (by omega)).1 s lb sortedStart endIdx
            (le_of_lt hLb) hSort hEnd rfl
          rw [he1, hc1]
          have hs1 : (downwave (ltOfOracle oracle) s lb sortedStart endIdx
              (le_of_lt hLb) hSort hEnd).arr.size = s.size := downwave_size ..
          simp only [hs1, ↓reduceDIte]
          by_cases hBreak : endIdx - start + 1 < (endIdx - lb + 1) * 4
          · simp only [hBreak, ↓reduceDIte]
            have ⟨he2, hc2⟩ := hdown _ start lb endIdx hStart (by omega)
              (by rw [hs1]; exact hEnd) hspan
            exact ⟨he2, by simp [hc2]⟩
          · simp only [hBreak, ↓reduceDIte]
            have ⟨he2, hc2⟩ := ihlb (endIdx + 1 - (endIdx - lb + 1) * 2) (by omega) _ start endIdx
              lb (by omega) (by omega) (by omega) (by rw [hs1]; exact hEnd) hspan
            exact ⟨he2, by simp [hc2]⟩
        · simp only [hLoop, ↓reduceDIte]
          exact hdown s start sortedStart endIdx (by omega) hSort hEnd hspan
    refine ⟨hdown, ?_⟩
    intro s start endIdx h1 h2 hspan
    rw [upwaveQ, upwave]
    by_cases hEq : start = endIdx
    · simp [hEq]
    · simp only [hEq, ↓reduceDIte]
      have ⟨he, hc⟩ := hloop (endIdx - 1) s start endIdx endIdx (by omega) (by omega)
        (le_refl endIdx) h2 hspan
      exact ⟨he, by simp [hc]⟩

/-- Evaluating `waveSortQuery` under any oracle equals
`(waveSort (ltOfOracle oracle) xs.toArray).arr.toList`. -/
theorem waveSortQuery_eval {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (waveSortQuery xs).eval oracle = (waveSort (ltOfOracle oracle) xs.toArray).arr.toList := by
  unfold waveSortQuery waveSort
  by_cases h : xs.toArray.size < 2
  · simp only [h, ↓reduceDIte, FreeM.eval_pure]
  · simp only [h, ↓reduceDIte, FreeM.eval_map]
    rw [(basicWaveQ_equiv_aux oracle xs.toArray.size).2 xs.toArray 0 (xs.toArray.size - 1)
      (Nat.zero_le _) (by omega) (by omega) |>.1]

/-- The structural query count of `waveSortQuery` under any oracle equals the comparison counter
of `waveSort (ltOfOracle oracle) xs.toArray`. -/
theorem waveSortQuery_countQueries {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (xs : List α) :
    (waveSortQuery xs).countQueries oracle =
      (waveSort (ltOfOracle oracle) xs.toArray).stats.comparisons := by
  unfold waveSortQuery waveSort
  by_cases h : xs.toArray.size < 2
  · simp only [h, ↓reduceDIte, FreeM.countQueries_pure]
    rfl
  · simp only [h, ↓reduceDIte, FreeM.countQueries_map]
    exact (basicWaveQ_equiv_aux oracle xs.toArray.size).2 xs.toArray 0 (xs.toArray.size - 1)
      (Nat.zero_le _) (by omega) (by omega) |>.2

/-- `Cslib.Query.IsSort` certificate for Basic Wave Sort (`waveSortQuery`). -/
theorem waveSortQuery_isSort {α : Type} : IsSort (waveSortQuery (α := α)) where
  perm xs oracle := by
    rw [waveSortQuery_eval]
    simpa using waveSort_perm (ltOfOracle oracle) xs.toArray
  sorted xs oracle r _ _ _ horacle := by
    rw [waveSortQuery_eval]
    have hlt : ltOfOracle oracle = StrictLtOf r := by
      funext a b
      rw [Bool.eq_iff_iff, strictLtOf_eq_true_iff, ltOfOracle_eq_true_iff]
      simp [horacle]
    rw [hlt]
    exact waveSort_sorted r xs.toArray

/-- Information-theoretic comparison lower bound for Basic Wave Sort (`main.tex:41, 346, 620`),
obtained directly via `Cslib.Query.IsSort.lowerBound_infinite`. -/
theorem waveSortQuery_lowerBound {α : Type} [Infinite α] :
    LowerBound (waveSortQuery (α := α)) List.length (fun n => Nat.clog 2 (Nat.factorial n)) :=
  waveSortQuery_isSort.lowerBound_infinite

end Papers.arxiv_2505_13552
