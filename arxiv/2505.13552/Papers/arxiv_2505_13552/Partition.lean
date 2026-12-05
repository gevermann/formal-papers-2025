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

public import Papers.arxiv_2505_13552.Defs
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery

/-!
# Wave Sort Partitioning Algorithm (Section 1.3.1, Listing 3)

This module formalizes the two-pointer partitioning subroutine `partition` from Section 1.3.1
(Listing 3, `main.tex:135-168`; Appendix A, `main.tex:648-672`) of Jia Xu Wei's
*New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`).

## Main definitions

* `Papers.arxiv_2505_13552.PartitionResult`: Result record holding the updated array, split
  index `m`, comparison count, and swap count.
* `Papers.arxiv_2505_13552.partition`: Exact functional model of Listing 3 (`partition(l, r, p)`).
* `Papers.arxiv_2505_13552.partitionQ`: Query-monad version in `Cslib.FreeM (LEQuery α)`.

## Main results

* `Papers.arxiv_2505_13552.partition_comparisons`: `partition` performs **exact** `r - l`
  comparisons on `[l, r)` regardless of input data or comparator (hence `n - 1` comparisons on
  an `n`-element array with `1` pivot, as stated in `main.tex:141, 616`).
* `Papers.arxiv_2505_13552.partition_permRange`: `partition` permutes only indices in
  `[l, r - 1]` (leaving the pivot at `p ≥ r` untouched) for any comparator `lt`.
* `Papers.arxiv_2505_13552.partition_spec`: Under `StrictLtOf r` with `[Std.Total r]`,
  `partition` splits `[l, r)` at `m ∈ [l, r]` so all elements in `[l, m)` satisfy `r s'[k] s[p]`
  and all elements in `[m, r)` satisfy `r s[p] s'[k]`.
* `Papers.arxiv_2505_13552.partitionQ_eval` and
  `Papers.arxiv_2505_13552.partitionQ_countQueries`: Exact correspondence between the
  `Cslib.Query` free-monad version and `partition`.
-/

public section

namespace Papers.arxiv_2505_13552

universe u

open Cslib Cslib.Query

/-- Output of `partition`: modified array, split index `m`, comparisons, and swaps. -/
@[ext]
structure PartitionResult (α : Type u) where
  /-- The array after in-place partitioning. -/
  arr : Array α
  /-- Returned split point `m ∈ [l, r]`. -/
  split : ℕ
  /-- Number of `s.less` comparisons executed. -/
  comparisons : ℕ
  /-- Number of `s.swap` operations executed. -/
  swaps : ℕ
  deriving DecidableEq, Repr

/-- Left-to-right and right-to-left scan phases of Listing 3 (`main.tex:144-167`), encoded as
a two-phase recursive function (`scanRight = false` for the first inner `for` loop starting
after `i++`, and `scanRight = true` for the second inner `for` loop starting before `j--`). -/
@[expose] def partitionAux {α : Type u} (lt : α → α → Bool) (s : Array α) (p : ℕ)
    (i j : ℕ) (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) : PartitionResult α :=
  if h : i < j then
    match scanRight with
    | true =>
      if h' : i < j - 1 then
        if lt (s[j - 1]'(by omega)) (s[p]'hp) then
          let s' := s.swap i (j - 1) (by omega) (by omega)
          let res := partitionAux lt s' p (i + 1) (j - 1) false
            (by rw [Array.size_swap]; exact hp) (by rw [Array.size_swap]; omega)
          ⟨res.arr, res.split, res.comparisons + 1, res.swaps + 1⟩
        else
          let res := partitionAux lt s p i (j - 1) true hp (by omega)
          ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩
      else
        ⟨s, i, 0, 0⟩
    | false =>
      if lt (s[p]'hp) (s[i]'(by omega)) then
        let res := partitionAux lt s p i j true hp hj
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩
      else
        let res := partitionAux lt s p (i + 1) j false hp hj
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩
  else
    ⟨s, i, 0, 0⟩
termination_by (j - i, if scanRight then 0 else 1)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by decide)
  · exact Prod.Lex.left _ _ (by omega)

/-- Wave Sort partitioning algorithm (Section 1.3.1, Listing 3, `main.tex:144-167`).
Partitions the unsorted half-open slice `[l, r)` around pivot `s[p]` (`p ≥ r`). -/
@[expose] def partition {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) : PartitionResult α :=
  partitionAux lt s p l r false hp hr

/-- If no element in `[l, r)` is strictly greater than `s[p]`, `partition` scans left-to-right
without swapping and returns `⟨s, r, r - l, 0⟩`. -/
theorem partition_of_all_not_lt {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) (hlr : l ≤ r)
    (hall : ∀ k, l ≤ k → (hkr : k < r) → lt (s[p]'hp) (s[k]'(by omega)) = false) :
    partition lt s l r p hp hr = ⟨s, r, r - l, 0⟩ := by
  have aux : ∀ d i, r - i = d → i ≤ r →
      (∀ k, i ≤ k → (hkr : k < r) → lt (s[p]'hp) (s[k]'(by omega)) = false) →
      partitionAux lt s p i r false hp hr = ⟨s, r, d, 0⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hd hi _
      rw [partitionAux]
      have heq : i = r := by omega
      simp [heq]
    | succ d ih =>
      intro i hd hi hall'
      rw [partitionAux]
      have hlt : i < r := by omega
      have hcmp : lt (s[p]'hp) (s[i]'(by omega)) = false := hall' i (le_refl i) hlt
      simp only [hlt, ↓reduceDIte, hcmp, Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega) (by omega) (fun k hk1 hk2 => hall' k (by omega) hk2)]
  exact aux (r - l) l rfl hlr hall

/-- If every element in `[l, r)` is strictly greater than `s[p]` (and not strictly less than
`s[p]`), `partition` leaves `s` unchanged with `split = l`, `r - l` comparisons, and `0` swaps. -/
theorem partition_of_all_gt {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) (hlr : l ≤ r)
    (hgt : ∀ k, l ≤ k → (hkr : k < r) → lt (s[p]'hp) (s[k]'(by omega)) = true)
    (hnlt : ∀ k, l ≤ k → (hkr : k < r) → lt (s[k]'(by omega)) (s[p]'hp) = false) :
    partition lt s l r p hp hr = ⟨s, l, r - l, 0⟩ := by
  by_cases hEq : l = r
  · subst hEq
    rw [partition, partitionAux]
    simp
  · have hlt : l < r := by omega
    rw [partition, partitionAux]
    have hfirst : lt (s[p]'hp) (s[l]'(by omega)) = true := hgt l (le_refl l) hlt
    simp only [hlt, ↓reduceDIte, hfirst, ↓reduceIte]
    have aux : ∀ d j (hj : j ≤ s.size), j - l - 1 = d → l < j → j ≤ r →
        partitionAux lt s p l j true hp hj = ⟨s, l, d, 0⟩ := by
      intro d
      induction d with
      | zero =>
        intro j hj hd hlj hjr
        rw [partitionAux]
        have hnot : ¬ (l < j - 1) := by omega
        simp [hlj, hnot]
      | succ d ih =>
        intro j hj hd hlj hjr
        rw [partitionAux]
        have h' : l < j - 1 := by omega
        have hcmp : lt (s[j - 1]'(by omega)) (s[p]'hp) = false := hnlt (j - 1) (by omega) (by omega)
        simp only [hlj, ↓reduceDIte, h', hcmp, Bool.false_eq_true, ↓reduceIte]
        rw [ih (j - 1) (by omega) (by omega) (by omega) (by omega)]
    rw [aux (r - l - 1) r hr rfl hlt (le_refl r)]
    simp only [PartitionResult.mk.injEq, true_and, and_true]
    omega

/-! ### Exact comparison count and structural invariants -/

/-- Exact comparison count of `partitionAux` for arbitrary comparator `lt`:
`j - i` in the left-scan phase and `j - i - 1` in the right-scan phase (when `i ≤ j`). -/
theorem partitionAux_comparisons {α : Type u} (lt : α → α → Bool) (s : Array α) (p i j : ℕ)
    (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) :
    (partitionAux lt s p i j scanRight hp hj).comparisons =
      if scanRight then j - i - 1 else j - i := by
  fun_induction partitionAux lt s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
    dsimp only [res]
    omega
  | case2 s i j hp hj h h' hlt res ih =>
    simp only [↓reduceIte] at ih ⊢
    dsimp only [res]
    omega
  | case3 s i j hp hj h h' =>
    simp only [↓reduceIte]
    omega
  | case4 s i j hp hj h hlt res ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
    dsimp only [res]
    omega
  | case5 s i j hp hj h hlt res ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
    dsimp only [res]
    omega
  | case6 s i j sr hp hj h =>
    cases sr <;> simp <;> omega

/-- Listing 3 (`main.tex:141, 616`): `partition` performs **exact** `r - l` comparisons on
`[l, r)`. In particular, partitioning `n - 1` unsorted elements against `1` pivot in an
`n`-element array performs exactly `n - 1` comparisons. -/
theorem partition_comparisons {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) :
    (partition lt s l r p hp hr).comparisons = r - l := by
  simpa [partition] using partitionAux_comparisons lt s p l r false hp hr

/-- Specialized statement of `main.tex:141, 616`: partitioning an array of size `n ≥ 1` with
pivot at `n - 1` and unsorted region `[0, n - 1)` takes exactly `n - 1` comparisons. -/
theorem partition_comparisons_full {α : Type u} (lt : α → α → Bool) (s : Array α)
    (hn : 0 < s.size) :
    (partition lt s 0 (s.size - 1) (s.size - 1) (by omega) (by omega)).comparisons =
      s.size - 1 := by
  simpa using partition_comparisons lt s 0 (s.size - 1) (s.size - 1) (by omega) (by omega)

/-- Bounds on the split index returned by `partitionAux`. -/
theorem partitionAux_split_bounds {α : Type u} (lt : α → α → Bool) (s : Array α) (p i j : ℕ)
    (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) (hij : i ≤ j) :
    i ≤ (partitionAux lt s p i j scanRight hp hj).split ∧
      (partitionAux lt s p i j scanRight hp hj).split ≤ j := by
  fun_induction partitionAux lt s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    have ⟨h₁, h₂⟩ := ih (by omega)
    dsimp only [res]
    exact ⟨by omega, by omega⟩
  | case2 s i j hp hj h h' hlt res ih =>
    have ⟨h₁, h₂⟩ := ih (by omega)
    dsimp only [res]
    exact ⟨h₁, by omega⟩
  | case3 s i j hp hj h h' =>
    exact ⟨le_refl i, hij⟩
  | case4 s i j hp hj h hlt res ih =>
    exact ih hij
  | case5 s i j hp hj h hlt res ih =>
    have ⟨h₁, h₂⟩ := ih (by omega)
    dsimp only [res]
    exact ⟨by omega, h₂⟩
  | case6 s i j sr hp hj h =>
    exact ⟨le_refl i, hij⟩

/-- The split index `m` returned by `partition` satisfies `l ≤ m ≤ r`. -/
theorem partition_split_bounds {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) (hlr : l ≤ r) :
    l ≤ (partition lt s l r p hp hr).split ∧ (partition lt s l r p hp hr).split ≤ r :=
  partitionAux_split_bounds lt s p l r false hp hr hlr

/-- `partitionAux` only permutes entries inside `[i, j - 1]` (so nothing changes when `i ≥ j`). -/
theorem partitionAux_permRange {α : Type u} (lt : α → α → Bool) (s : Array α) (p i j : ℕ)
    (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) :
    PermRange s (partitionAux lt s p i j scanRight hp hj).arr i (j - 1) := by
  fun_induction partitionAux lt s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    have hsw : PermRange s s' i (j - 1) :=
      permRange_swap s (by omega) (by omega) (le_refl i) (by omega) (by omega) (by omega)
    exact permRange_trans hsw (permRange_mono ih (by omega) (by omega))
  | case2 s i j hp hj h h' hlt res ih =>
    exact permRange_mono ih (le_refl i) (by omega)
  | case3 s i j hp hj h h' =>
    exact permRange_refl s i (j - 1)
  | case4 s i j hp hj h hlt res ih =>
    exact ih
  | case5 s i j hp hj h hlt res ih =>
    exact permRange_mono ih (by omega) (le_refl _)
  | case6 s i j sr hp hj h =>
    exact permRange_refl s i (j - 1)

/-- `partition` produces a permutation of `s` leaving all indices outside `[l, r - 1]` fixed. -/
theorem partition_permRange {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) :
    PermRange s (partition lt s l r p hp hr).arr l (r - 1) :=
  partitionAux_permRange lt s p l r false hp hr

/-- `partition` leaves the pivot element `s[p]` unchanged whenever `r ≤ p`. -/
theorem partition_pivot_eq {α : Type u} (lt : α → α → Bool) (s : Array α) (l r p : ℕ)
    (hp : p < s.size) (hr : r ≤ s.size) (hrp : r ≤ p) :
    (partition lt s l r p hp hr).arr[p]'(by
      rw [(partition_permRange lt s l r p hp hr).2.1]; exact hp) = s[p]'hp := by
  have hperm := partition_permRange lt s l r p hp hr
  by_cases hr0 : r = 0
  · subst hr0
    simp [partition, partitionAux]
  · exact eqOutside_get hperm.2 hp (by rw [hperm.2.1]; exact hp) (Or.inr (by omega))

/-! ### Partition correctness invariant -/

/-- Core invariant for `partitionAux` under `StrictLtOf r` with `[Std.Total r]`. -/
private theorem partitionAux_rel_spec {α : Type u} (r : α → α → Prop) [DecidableRel r]
    [Std.Total r] (s : Array α) (l rIdx p i j : ℕ) (scanRight : Bool)
    (hp : p < s.size) (hj : j ≤ s.size)
    (hli : l ≤ i) (hij : i ≤ j) (hjr : j ≤ rIdx) (hrp : rIdx ≤ p)
    (hleft : ∀ k, l ≤ k → k < i → (hk : k < s.size) → r (s[k]'hk) (s[p]'hp))
    (hright : ∀ k, j ≤ k → k < rIdx → (hk : k < s.size) → r (s[p]'hp) (s[k]'hk))
    (hscan : scanRight = true → (hi : i < j) → r (s[p]'hp) (s[i]'(by omega))) :
    (∀ k, l ≤ k → k < (partitionAux (StrictLtOf r) s p i j scanRight hp hj).split →
      (hk : k < (partitionAux (StrictLtOf r) s p i j scanRight hp hj).arr.size) →
        r ((partitionAux (StrictLtOf r) s p i j scanRight hp hj).arr[k]'hk) (s[p]'hp)) ∧
    (∀ k, (partitionAux (StrictLtOf r) s p i j scanRight hp hj).split ≤ k → k < rIdx →
      (hk : k < (partitionAux (StrictLtOf r) s p i j scanRight hp hj).arr.size) →
        r (s[p]'hp) ((partitionAux (StrictLtOf r) s p i j scanRight hp hj).arr[k]'hk)) ∧
    (partitionAux (StrictLtOf r) s p i j scanRight hp hj).arr[p]'(by
      rw [(partitionAux_permRange (StrictLtOf r) s p i j scanRight hp hj).2.1]; exact hp) =
      s[p]'hp := by
  fun_induction partitionAux (StrictLtOf r) s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    have hstep : partitionAux (StrictLtOf r) s p i j true hp hj =
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps + 1⟩ := by
      rw [partitionAux]
      simp [h, h', hlt, s', res]
    have hswap_p : s'[p]'(by rw [Array.size_swap]; exact hp) = s[p]'hp := by
      have hpi : p ≠ i := by omega
      have hpj : p ≠ j - 1 := by omega
      simp [s', hpi, hpj]
    have hs'_i : r (s'[i]'(by rw [Array.size_swap]; omega)) (s[p]'hp) := by
      have hget : s'[i]'(by rw [Array.size_swap]; omega) = s[j - 1]'(by omega) := by
        simp [s']
      rw [hget]
      exact rel_of_strictLtOf_true r hlt
    have hs'_j' : r (s[p]'hp) (s'[j - 1]'(by rw [Array.size_swap]; omega)) := by
      have hget : s'[j - 1]'(by rw [Array.size_swap]; omega) = s[i]'(by omega) := by
        simp [s']
      rw [hget]
      exact hscan rfl h
    have hleft' : ∀ k, l ≤ k → k < i + 1 → (hk : k < s'.size) →
        r (s'[k]'hk) (s'[p]'(by rw [Array.size_swap]; exact hp)) := by
      intro k hlk hki hk
      rw [hswap_p]
      by_cases hkeq : k = i
      · subst hkeq; exact hs'_i
      · have hkj : k ≠ j - 1 := by omega
        have hget : s'[k]'hk = s[k]'(by rw [Array.size_swap] at hk; exact hk) := by
          simp [s', hkeq, hkj]
        rw [hget]
        exact hleft k hlk (by omega) _
    have hright' : ∀ k, j - 1 ≤ k → k < rIdx → (hk : k < s'.size) →
        r (s'[p]'(by rw [Array.size_swap]; exact hp)) (s'[k]'hk) := by
      intro k hjk hkr hk
      rw [hswap_p]
      by_cases hkeq : k = j - 1
      · subst hkeq; exact hs'_j'
      · have hki : k ≠ i := by omega
        have hget : s'[k]'hk = s[k]'(by rw [Array.size_swap] at hk; exact hk) := by
          simp [s', hki, hkeq]
        rw [hget]
        exact hright k (by omega) hkr _
    have ⟨h1, h2, h3⟩ := ih (by omega) (by omega) (by omega) hleft' hright' (by simp)
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      simpa [hswap_p] using h1 k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      simpa [hswap_p] using h2 k hks hkr hk
    · simp only [hstep]
      simpa [hswap_p] using h3
  | case2 s i j hp hj h h' hlt res ih =>
    have hstep : partitionAux (StrictLtOf r) s p i j true hp hj =
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩ := by
      rw [partitionAux]
      simp [h, h', hlt, res]
    have hright' : ∀ k, j - 1 ≤ k → k < rIdx → (hk : k < s.size) → r (s[p]'hp) (s[k]'hk) := by
      intro k hjk hkr hk
      by_cases hkeq : k = j - 1
      · subst hkeq
        exact rel_of_strictLtOf_false r (Bool.eq_false_iff.mpr hlt)
      · exact hright k (by omega) hkr hk
    have ⟨h1, h2, h3⟩ := ih hli (by omega) (by omega) hleft hright' (fun _ _ => hscan rfl h)
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      exact h1 k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      exact h2 k hks hkr hk
    · simp only [hstep]
      exact h3
  | case3 s i j hp hj h h' =>
    have hstep : partitionAux (StrictLtOf r) s p i j true hp hj = ⟨s, i, 0, 0⟩ := by
      rw [partitionAux]
      simp [h, h']
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      exact hleft k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      by_cases hkeq : k = i
      · subst hkeq; exact hscan rfl h
      · exact hright k (by omega) hkr hk
    · simp only [hstep]
  | case4 s i j hp hj h hlt res ih =>
    have hstep : partitionAux (StrictLtOf r) s p i j false hp hj =
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩ := by
      rw [partitionAux]
      simp [h, hlt, res]
    have ⟨h1, h2, h3⟩ := ih hli hij hjr hleft hright (fun _ _ => rel_of_strictLtOf_true r hlt)
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      exact h1 k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      exact h2 k hks hkr hk
    · simp only [hstep]
      exact h3
  | case5 s i j hp hj h hlt res ih =>
    have hstep : partitionAux (StrictLtOf r) s p i j false hp hj =
        ⟨res.arr, res.split, res.comparisons + 1, res.swaps⟩ := by
      rw [partitionAux]
      simp [h, hlt, res]
    have hleft' : ∀ k, l ≤ k → k < i + 1 → (hk : k < s.size) → r (s[k]'hk) (s[p]'hp) := by
      intro k hlk hki hk
      by_cases hkeq : k = i
      · subst hkeq
        exact rel_of_strictLtOf_false r (Bool.eq_false_iff.mpr hlt)
      · exact hleft k hlk (by omega) hk
    have ⟨h1, h2, h3⟩ := ih (by omega) (by omega) hjr hleft' hright (by simp)
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      exact h1 k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      exact h2 k hks hkr hk
    · simp only [hstep]
      exact h3
  | case6 s i j sr hp hj h =>
    have hstep : partitionAux (StrictLtOf r) s p i j sr hp hj = ⟨s, i, 0, 0⟩ := by
      rw [partitionAux]
      simp [h]
    have hij_eq : i = j := by omega
    subst hij_eq
    refine ⟨?_, ?_, ?_⟩
    · intro k hlk hks hk
      simp only [hstep] at hks hk ⊢
      exact hleft k hlk hks hk
    · intro k hks hkr hk
      simp only [hstep] at hks hk ⊢
      exact hright k hks hkr hk
    · simp only [hstep]

/-- Complete correctness specification for `partition` (`Listing 3`, `main.tex:144-167`):
under `StrictLtOf r` for any total relation `r`, `partition` permutes `[l, rIdx - 1]`, leaves
the pivot `s[p]` untouched (`rIdx ≤ p`), and splits `[l, rIdx)` at `m ∈ [l, rIdx]` so all
elements in `[l, m)` satisfy `r s'[k] s[p]` and all elements in `[m, rIdx)` satisfy
`r s[p] s'[k]`. -/
theorem partition_spec {α : Type u} (r : α → α → Prop) [DecidableRel r] [Std.Total r]
    (s : Array α) (l rIdx p : ℕ) (hp : p < s.size) (hr : rIdx ≤ s.size)
    (hlr : l ≤ rIdx) (hrp : rIdx ≤ p) :
    let res := partition (StrictLtOf r) s l rIdx p hp hr
    PermRange s res.arr l (rIdx - 1) ∧
    l ≤ res.split ∧ res.split ≤ rIdx ∧
    res.comparisons = rIdx - l ∧
    (∀ k, l ≤ k → k < res.split → (hk : k < res.arr.size) → r (res.arr[k]'hk) (s[p]'hp)) ∧
    (∀ k, res.split ≤ k → k < rIdx → (hk : k < res.arr.size) → r (s[p]'hp) (res.arr[k]'hk)) := by
  have hperm := partition_permRange (StrictLtOf r) s l rIdx p hp hr
  have hbounds := partition_split_bounds (StrictLtOf r) s l rIdx p hp hr hlr
  have hcmp := partition_comparisons (StrictLtOf r) s l rIdx p hp hr
  have hrel := partitionAux_rel_spec r s l rIdx p l rIdx false hp hr (le_refl l) hlr (le_refl rIdx)
    hrp (fun k h₁ h₂ _ => by omega) (fun k h₁ h₂ _ => by omega) (by simp)
  exact ⟨hperm, hbounds.1, hbounds.2, hcmp, hrel.1, hrel.2.1⟩

/-! ### `Cslib.Query` free-monad representation of `partition` -/

/-- Strict comparator extracted from a `Cslib.Query.LEQuery` oracle (`a < b` as `¬ (b ≤ a)`). -/
@[expose] def ltOfOracle {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι) (a b : α) : Bool :=
  !oracle (.le b a)

/-- Semantic characterization of `ltOfOracle`. -/
theorem ltOfOracle_eq_true_iff {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι) (a b : α) :
    ltOfOracle oracle a b = true ↔ oracle (.le b a) = false := by
  simp [ltOfOracle]

/-- Query-monad helper matching `partitionAux` step-for-step using `LEQuery.ask`. -/
def partitionAuxQ {α : Type} (s : Array α) (p i j : ℕ) (scanRight : Bool)
    (hp : p < s.size) (hj : j ≤ s.size) : FreeM (LEQuery α) (Array α × ℕ) :=
  if h : i < j then
    match scanRight with
    | true =>
      if h' : i < j - 1 then do
        let leRes ← LEQuery.ask (s[p]'hp) (s[j - 1]'(by omega))
        if !leRes then
          let s' := s.swap i (j - 1) (by omega) (by omega)
          partitionAuxQ s' p (i + 1) (j - 1) false
            (by rw [Array.size_swap]; exact hp) (by rw [Array.size_swap]; omega)
        else
          partitionAuxQ s p i (j - 1) true hp (by omega)
      else
        pure (s, i)
    | false => do
      let leRes ← LEQuery.ask (s[i]'(by omega)) (s[p]'hp)
      if !leRes then
        partitionAuxQ s p i j true hp hj
      else
        partitionAuxQ s p (i + 1) j false hp hj
  else
    pure (s, i)
termination_by (j - i, if scanRight then 0 else 1)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by decide)
  · exact Prod.Lex.left _ _ (by omega)

/-- Query-monad version of `partition` in `Cslib.FreeM (LEQuery α)`. -/
def partitionQ {α : Type} (s : Array α) (l r p : ℕ) (hp : p < s.size) (hr : r ≤ s.size) :
    FreeM (LEQuery α) (Array α × ℕ) :=
  partitionAuxQ s p l r false hp hr

/-- Evaluating `partitionAuxQ` under any oracle equals running `partitionAux` with `ltOfOracle`. -/
theorem partitionAuxQ_eval {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (s : Array α) (p i j : ℕ) (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) :
    (partitionAuxQ s p i j scanRight hp hj).eval oracle =
      ((partitionAux (ltOfOracle oracle) s p i j scanRight hp hj).arr,
       (partitionAux (ltOfOracle oracle) s p i j scanRight hp hj).split) := by
  fun_induction partitionAux (ltOfOracle oracle) s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, h', FreeM.eval_bind, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[p]'hp) (s[j - 1]'(by omega)))) = true := hlt
    simp only [hlt', ↓reduceIte]
    exact ih
  | case2 s i j hp hj h h' hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, h', FreeM.eval_bind, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[p]'hp) (s[j - 1]'(by omega)))) = false := by
      cases hb : oracle (.le (s[p]'hp) (s[j - 1]'(by omega))) <;> simp [ltOfOracle, hb] at hlt ⊢
    simp only [hlt', Bool.false_eq_true, ↓reduceIte]
    exact ih
  | case3 s i j hp hj h h' =>
    rw [partitionAuxQ]
    simp [h, h']
  | case4 s i j hp hj h hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, FreeM.eval_bind, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[i]'(by omega)) (s[p]'hp))) = true := hlt
    simp only [hlt', ↓reduceIte]
    exact ih
  | case5 s i j hp hj h hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, FreeM.eval_bind, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[i]'(by omega)) (s[p]'hp))) = false := by
      cases hb : oracle (.le (s[i]'(by omega)) (s[p]'hp)) <;> simp [ltOfOracle, hb] at hlt ⊢
    simp only [hlt', Bool.false_eq_true, ↓reduceIte]
    exact ih
  | case6 s i j sr hp hj h =>
    rw [partitionAuxQ]
    simp [h]

/-- Exact query count of `partitionAuxQ` under any oracle matches `partitionAux.comparisons`. -/
theorem partitionAuxQ_countQueries {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (s : Array α) (p i j : ℕ) (scanRight : Bool) (hp : p < s.size) (hj : j ≤ s.size) :
    (partitionAuxQ s p i j scanRight hp hj).countQueries oracle =
      (partitionAux (ltOfOracle oracle) s p i j scanRight hp hj).comparisons := by
  fun_induction partitionAux (ltOfOracle oracle) s p i j scanRight hp hj with
  | case1 s i j hp hj h h' hlt s' res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, h', FreeM.countQueries_bind, FreeM.countQueries_lift,
      LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[p]'hp) (s[j - 1]'(by omega)))) = true := hlt
    simp only [hlt', ↓reduceIte]
    dsimp only [res]
    rw [Nat.add_comm]
    exact congrArg (· + 1) ih
  | case2 s i j hp hj h h' hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, h', FreeM.countQueries_bind, FreeM.countQueries_lift,
      LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[p]'hp) (s[j - 1]'(by omega)))) = false := by
      cases hb : oracle (.le (s[p]'hp) (s[j - 1]'(by omega))) <;> simp [ltOfOracle, hb] at hlt ⊢
    simp only [hlt', Bool.false_eq_true, ↓reduceIte]
    dsimp only [res]
    rw [Nat.add_comm]
    exact congrArg (· + 1) ih
  | case3 s i j hp hj h h' =>
    rw [partitionAuxQ]
    simp [h, h']
  | case4 s i j hp hj h hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, FreeM.countQueries_bind, FreeM.countQueries_lift, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[i]'(by omega)) (s[p]'hp))) = true := hlt
    simp only [hlt', ↓reduceIte]
    dsimp only [res]
    rw [Nat.add_comm]
    exact congrArg (· + 1) ih
  | case5 s i j hp hj h hlt res ih =>
    rw [partitionAuxQ]
    simp only [h, ↓reduceDIte, FreeM.countQueries_bind, FreeM.countQueries_lift, LEQuery.eval_ask]
    have hlt' : (!oracle (.le (s[i]'(by omega)) (s[p]'hp))) = false := by
      cases hb : oracle (.le (s[i]'(by omega)) (s[p]'hp)) <;> simp [ltOfOracle, hb] at hlt ⊢
    simp only [hlt', Bool.false_eq_true, ↓reduceIte]
    dsimp only [res]
    rw [Nat.add_comm]
    exact congrArg (· + 1) ih
  | case6 s i j sr hp hj h =>
    rw [partitionAuxQ]
    simp [h]

/-- Evaluating `partitionQ` under any oracle agrees with `partition (ltOfOracle oracle)`. -/
theorem partitionQ_eval {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (s : Array α) (l r p : ℕ) (hp : p < s.size) (hr : r ≤ s.size) :
    (partitionQ s l r p hp hr).eval oracle =
      let res := partition (ltOfOracle oracle) s l r p hp hr
      (res.arr, res.split) :=
  partitionAuxQ_eval oracle s p l r false hp hr

/-- `partitionQ` makes exactly `r - l` comparison queries under any oracle. -/
theorem partitionQ_countQueries {α : Type} (oracle : {ι : Type} → LEQuery α ι → ι)
    (s : Array α) (l r p : ℕ) (hp : p < s.size) (hr : r ≤ s.size) :
    (partitionQ s l r p hp hr).countQueries oracle = r - l := by
  rw [partitionQ, partitionAuxQ_countQueries]
  exact partition_comparisons (ltOfOracle oracle) s l r p hp hr

end Papers.arxiv_2505_13552
