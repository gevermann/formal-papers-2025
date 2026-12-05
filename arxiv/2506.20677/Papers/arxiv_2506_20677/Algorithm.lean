module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrinivass Arunachalam Balasubramanian,
   "Adaptive Hybrid Sort: Dynamic Strategy Selection for Optimal Sorting Across Diverse Data
   Distributions", arXiv:2506.20677, https://arxiv.org/abs/2506.20677. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sort
public import Papers.arxiv_2506_20677.Components
public import Papers.arxiv_2506_20677.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adaptive Hybrid Sort: Pipeline and Universal Correctness (Section III.A.1)

Full Adaptive Hybrid Sort (AHS) dispatch pipeline and formal verification of universal sorting
correctness from `arXiv:2506.20677` (Sections III.A, III.A.1, III.H, III.J, III.K; Listing 6).

## Main definitions

* `Papers.arxiv_2506_20677.adaptiveHybridSortWith`: parameterized AHS pipeline executing
  empty/uniform early exits (Section III.K) followed by dispatch to Insertion Sort, Counting Sort,
  signed Radix Sort, or repaired 3-way median-of-three Quicksort according to any selector
  `sel : List ℤ → Strategy`.
* `Papers.arxiv_2506_20677.adaptiveHybridSort`: AHS instantiated with the state-vector FSM
  `selectStrategy` (Section III.A).
* `Papers.arxiv_2506_20677.adaptiveHybridSortListing6`: computable AHS instantiated with the
  range-only selector `selectStrategyRangeOnly` (Listing 6).
* `Papers.arxiv_2506_20677.adaptiveHybridSortML`: hybrid ML-guided AHS combining static small-
  dataset thresholds with a learned predictor `predict : ℕ → ℕ → ℝ → Strategy` (Section III.H).

## Main results

* `adaptiveHybridSortWith_perm`, `adaptiveHybridSortWith_sortedLE`: Section III.A.1 universal
  sorting correctness for every selector `sel` and every integer array `arr : List ℤ`.
* `adaptiveHybridSort_perm`, `adaptiveHybridSort_sortedLE`,
  `adaptiveHybridSortListing6_perm`, `adaptiveHybridSortListing6_sortedLE`,
  `adaptiveHybridSortML_perm`, `adaptiveHybridSortML_sortedLE`: correctness of the Section III.A
  FSM, Listing 6, and Section III.H ML-guided instantiations.
* `adaptiveHybridSortWith_eq_insertionSort`, `adaptiveHybridSortWith_idempotent`: canonical
  sorted-output uniqueness and idempotence across all selectors.
* `all_four_strategies_reachable`: concrete non-degenerate arrays realizing each of the four
  strategy branches under `defaultThresholds`.
-/

public section

namespace Papers.arxiv_2506_20677

/-- Parameterized Adaptive Hybrid Sort pipeline (Sections III.A, III.H, III.K):
exits immediately on empty (`arr = []`) and uniform (`valueRange arr = 1`) arrays, and otherwise
dispatches to the component algorithm chosen by `sel arr`. -/
def adaptiveHybridSortWith (sel : List ℤ → Strategy) (arr : List ℤ) : List ℤ :=
  if arr.isEmpty || valueRange arr == 1 then
    arr
  else
    match sel arr with
    | .insertion => insertionSort arr
    | .counting => countingSort arr (arrayMin arr) (arrayMax arr)
    | .radix => radixSortSigned (radixBase (valueRange arr)) arr
    | .quick => quicksort arr

/-- Adaptive Hybrid Sort using the full state-vector FSM `selectStrategy` (Section III.A). -/
noncomputable def adaptiveHybridSort (cfg : AHSThresholds := defaultThresholds)
    (arr : List ℤ) : List ℤ :=
  adaptiveHybridSortWith (fun a ↦ selectStrategy cfg (extractStateVector a)) arr

/-- Computable Adaptive Hybrid Sort using the exact range-only decision thresholds of Listing 6
(`n ≤ 20 → insertion`, `k ≤ 1000 → counting`, `k > 10^6 → radix`, else `quick`; Section III.J). -/
def adaptiveHybridSortListing6 (arr : List ℤ) : List ℤ :=
  adaptiveHybridSortWith
    (fun a ↦
      if a.length ≤ 20 then .insertion
      else if valueRange a ≤ 1000 then .counting
      else if 10 ^ 6 < valueRange a then .radix
      else .quick)
    arr

/-- Hybrid ML-guided strategy selector from Section III.H (Table IV): uses static thresholds on
small datasets (`n ≤ 20` Insertion Sort, `k ≤ 500` Counting Sort for `n < 1000`) and delegates to
a classifier `predict n k H` for `n ≥ 1000`. -/
noncomputable def selectStrategyML (predict : ℕ → ℕ → ℝ → Strategy) (arr : List ℤ) : Strategy :=
  let v := extractStateVector arr
  if 1000 ≤ v.n then
    predict v.n v.k v.entropy
  else if v.n ≤ 20 then
    .insertion
  else if v.k ≤ 500 then
    .counting
  else
    .quick

/-- Hybrid ML-guided Adaptive Hybrid Sort (Section III.H, Listing 5). -/
noncomputable def adaptiveHybridSortML (predict : ℕ → ℕ → ℝ → Strategy)
    (arr : List ℤ) : List ℤ :=
  adaptiveHybridSortWith (selectStrategyML predict) arr

/-- Early exit on empty arrays (`O(1)` edge case, Section III.K). -/
@[simp] theorem adaptiveHybridSortWith_nil (sel : List ℤ → Strategy) :
    adaptiveHybridSortWith sel [] = [] := by
  simp [adaptiveHybridSortWith]

/-- Early exit on uniform arrays (`k = 1`, Section III.K). -/
theorem adaptiveHybridSortWith_of_valueRange_eq_one (sel : List ℤ → Strategy) {arr : List ℤ}
    (hk : valueRange arr = 1) :
    adaptiveHybridSortWith sel arr = arr := by
  simp [adaptiveHybridSortWith, hk]

/-- Section III.A.1 (Formal Verification, permutation preservation): for any strategy selector
`sel`, `adaptiveHybridSortWith sel arr` is a permutation of `arr`. -/
theorem adaptiveHybridSortWith_perm (sel : List ℤ → Strategy) (arr : List ℤ) :
    (adaptiveHybridSortWith sel arr).Perm arr := by
  unfold adaptiveHybridSortWith
  split_ifs with hskip
  · exact .refl arr
  · cases sel arr with
    | insertion => exact insertionSort_perm arr
    | counting =>
      exact countingSort_perm fun x hx ↦ ⟨arrayMin_le_of_mem hx, le_arrayMax_of_mem hx⟩
    | radix => exact radixSortSigned_perm (two_le_radixBase _) arr
    | quick => exact quicksort_perm arr

/-- Section III.A.1 (Formal Verification, sortedness): for any strategy selector `sel`,
`adaptiveHybridSortWith sel arr` is sorted in nondecreasing order. -/
theorem adaptiveHybridSortWith_sortedLE (sel : List ℤ → Strategy) (arr : List ℤ) :
    (adaptiveHybridSortWith sel arr).SortedLE := by
  unfold adaptiveHybridSortWith
  split_ifs with hskip
  · simp only [Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at hskip
    rcases hskip with rfl | hk
    · exact List.sortedLE_nil
    · exact sortedLE_of_valueRange_eq_one hk
  · cases sel arr with
    | insertion => exact insertionSort_sortedLE arr
    | counting => exact countingSort_sortedLE arr (arrayMin arr) (arrayMax arr)
    | radix => exact radixSortSigned_sortedLE (two_le_radixBase _) arr
    | quick => exact quicksort_sortedLE arr

/-- Universal sorting correctness of `adaptiveHybridSort` (Section III.A.1): permutation
preservation for every threshold configuration `cfg` and every `arr : List ℤ`. -/
theorem adaptiveHybridSort_perm (cfg : AHSThresholds) (arr : List ℤ) :
    (adaptiveHybridSort cfg arr).Perm arr :=
  adaptiveHybridSortWith_perm _ arr

/-- Universal sorting correctness of `adaptiveHybridSort` (Section III.A.1): nondecreasing
sortedness for every threshold configuration `cfg` and every `arr : List ℤ`. -/
theorem adaptiveHybridSort_sortedLE (cfg : AHSThresholds) (arr : List ℤ) :
    (adaptiveHybridSort cfg arr).SortedLE :=
  adaptiveHybridSortWith_sortedLE _ arr

/-- Universal sorting correctness of `adaptiveHybridSortListing6` (Listing 6). -/
theorem adaptiveHybridSortListing6_perm (arr : List ℤ) :
    (adaptiveHybridSortListing6 arr).Perm arr :=
  adaptiveHybridSortWith_perm _ arr

/-- Sortedness of `adaptiveHybridSortListing6` (Listing 6). -/
theorem adaptiveHybridSortListing6_sortedLE (arr : List ℤ) :
    (adaptiveHybridSortListing6 arr).SortedLE :=
  adaptiveHybridSortWith_sortedLE _ arr

/-- Universal sorting correctness of ML-guided AHS for any classifier `predict` (Section III.H). -/
theorem adaptiveHybridSortML_perm (predict : ℕ → ℕ → ℝ → Strategy) (arr : List ℤ) :
    (adaptiveHybridSortML predict arr).Perm arr :=
  adaptiveHybridSortWith_perm _ arr

/-- Sortedness of ML-guided AHS for any classifier `predict` (Section III.H). -/
theorem adaptiveHybridSortML_sortedLE (predict : ℕ → ℕ → ℝ → Strategy) (arr : List ℤ) :
    (adaptiveHybridSortML predict arr).SortedLE :=
  adaptiveHybridSortWith_sortedLE _ arr

/-- Uniqueness of sorted output: every selector produces the exact same sorted list as
`insertionSort arr`. -/
theorem adaptiveHybridSortWith_eq_insertionSort (sel : List ℤ → Strategy) (arr : List ℤ) :
    adaptiveHybridSortWith sel arr = insertionSort arr :=
  ((adaptiveHybridSortWith_perm sel arr).trans (insertionSort_perm arr).symm).eq_of_pairwise
    (fun _ _ _ _ ↦ le_antisymm)
    (List.sortedLE_iff_pairwise.mp (adaptiveHybridSortWith_sortedLE sel arr))
    (List.sortedLE_iff_pairwise.mp (insertionSort_sortedLE arr))

/-- Every two strategy selectors produce identical outputs on every integer array (in particular,
Section III.A FSM, Listing 6, and any ML classifier are extensionally equal). -/
theorem adaptiveHybridSortWith_congr_selector (sel₁ sel₂ : List ℤ → Strategy) (arr : List ℤ) :
    adaptiveHybridSortWith sel₁ arr = adaptiveHybridSortWith sel₂ arr := by
  rw [adaptiveHybridSortWith_eq_insertionSort, adaptiveHybridSortWith_eq_insertionSort]

/-- `adaptiveHybridSortWith` is idempotent for any selector `sel`. -/
theorem adaptiveHybridSortWith_idempotent (sel : List ℤ → Strategy) (arr : List ℤ) :
    adaptiveHybridSortWith sel (adaptiveHybridSortWith sel arr) =
      adaptiveHybridSortWith sel arr := by
  rw [adaptiveHybridSortWith_eq_insertionSort, adaptiveHybridSortWith_eq_insertionSort]
  exact insertionSort_eq_self_of_sortedLE (insertionSort_sortedLE arr)

private theorem arrayMin_cons_replicate {a b : ℤ} {m : ℕ} (hba : b ≤ a) (hm : 0 < m) :
    arrayMin (a :: List.replicate m b) = b := by
  have hne : a :: List.replicate m b ≠ [] := List.cons_ne_nil _ _
  refine le_antisymm (arrayMin_le_of_mem ?_) ?_
  · exact List.mem_cons_of_mem a (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  · have hmem := arrayMin_mem_of_ne_nil hne
    rcases List.mem_cons.mp hmem with h1 | h2
    · omega
    · have h3 := (List.mem_replicate.mp h2).2
      omega

private theorem arrayMax_cons_replicate {a b : ℤ} {m : ℕ} (hba : b ≤ a) :
    arrayMax (a :: List.replicate m b) = a := by
  have hne : a :: List.replicate m b ≠ [] := List.cons_ne_nil _ _
  refine le_antisymm ?_ (le_arrayMax_of_mem List.mem_cons_self)
  have hmem := arrayMax_mem_of_ne_nil hne
  rcases List.mem_cons.mp hmem with h1 | h2
  · omega
  · have h3 := (List.mem_replicate.mp h2).2
    omega

/-- Concrete non-degenerate reachability witness: all four strategies in `Strategy` are
attained by concrete unsorted integer arrays under `defaultThresholds` (`selectStrategy`). -/
theorem all_four_strategies_reachable :
    (∃ arr : List ℤ, ¬ arr.SortedLE ∧
      selectStrategy defaultThresholds (extractStateVector arr) = .insertion) ∧
    (∃ arr : List ℤ, ¬ arr.SortedLE ∧
      selectStrategy defaultThresholds (extractStateVector arr) = .counting) ∧
    (∃ arr : List ℤ, ¬ arr.SortedLE ∧
      selectStrategy defaultThresholds (extractStateVector arr) = .radix) ∧
    (∃ arr : List ℤ, ¬ arr.SortedLE ∧
      selectStrategy defaultThresholds (extractStateVector arr) = .quick) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨[3, -1, 2], ?_, ?_⟩
    · intro h
      have hpw := List.sortedLE_iff_pairwise.mp h
      have h3 : (3 : ℤ) ≤ -1 := (List.pairwise_cons.mp hpw).1 (-1) List.mem_cons_self
      omega
    · exact selectStrategy_of_n_le defaultThresholds _ (by simp)
  · let arr : List ℤ := 2 :: List.replicate 20 1
    refine ⟨arr, ?_, ?_⟩
    · intro h
      have hpw := List.sortedLE_iff_pairwise.mp h
      have h21 : (2 : ℤ) ≤ 1 := (List.pairwise_cons.mp hpw).1 1 (by simp)
      omega
    · have hmin : arrayMin arr = 1 := arrayMin_cons_replicate (by omega) (by omega)
      have hmax : arrayMax arr = 2 := arrayMax_cons_replicate (by omega)
      have hk : valueRange arr = 2 := by
        rw [valueRange_eq_of_ne_nil (by simp [arr]), hmin, hmax]
        rfl
      exact selectStrategy_of_k_le defaultThresholds _ (by simp [arr])
        (by simp [hk])
  · let arr : List ℤ := (2000000 : ℤ) :: List.replicate 20 0
    refine ⟨arr, ?_, ?_⟩
    · intro h
      have hpw := List.sortedLE_iff_pairwise.mp h
      have h20 : (2000000 : ℤ) ≤ 0 := (List.pairwise_cons.mp hpw).1 0 (by simp)
      omega
    · have hmin : arrayMin arr = 0 := arrayMin_cons_replicate (by omega) (by omega)
      have hmax : arrayMax arr = 2000000 := arrayMax_cons_replicate (by omega)
      have hk : valueRange arr = 2000001 := by
        rw [valueRange_eq_of_ne_nil (by simp [arr]), hmin, hmax]
        rfl
      have hH_le : empiricalEntropy arr ≤ 2 := by
        have hne : arr ≠ [] := by simp [arr]
        have hpmf_supp :
            ∀ i : Fin (valueRange arr),
              i.val ≠ 0 → i.val ≠ 2000000 → arr.count (arrayMin arr + (i.val : ℤ)) = 0 := by
          intro i hi0 hi2
          rw [List.count_eq_zero, hmin, zero_add]
          intro hmem
          simp only [arr, List.mem_cons, List.mem_replicate] at hmem
          rcases hmem with h1 | ⟨_, h2⟩ <;> omega
        rw [empiricalEntropy_eq_sum hne]
        let i0 : Fin (valueRange arr) := ⟨0, by omega⟩
        let i2 : Fin (valueRange arr) := ⟨2000000, by omega⟩
        have hne_i : i0 ≠ i2 := by
          intro heq
          have hv : i0.val = i2.val := congrArg Fin.val heq
          simp [i0, i2] at hv
        let g : Fin (valueRange arr) → ℝ := fun i ↦
          ((arr.count (arrayMin arr + (i.val : ℤ)) : ℝ) / (arr.length : ℝ)) *
            Real.logb 2 ((arr.count (arrayMin arr + (i.val : ℤ)) : ℝ) / (arr.length : ℝ))
        have hsum_pair : ∑ i : Fin (valueRange arr), g i = g i0 + g i2 := by
          rw [← Finset.sum_pair hne_i]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have h0 : i.val ≠ 0 := fun heq ↦ hi (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inl (Fin.ext heq))
          have h2 : i.val ≠ 2000000 := fun heq ↦ hi (by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Fin.ext heq))
          simp [g, hpmf_supp i h0 h2]
        change -(∑ i : Fin (valueRange arr), g i) ≤ 2
        rw [hsum_pair]
        have hc0 : arr.count (arrayMin arr + (i0.val : ℤ)) = 20 := by
          rw [hmin]
          simp [arr, i0]
        have hc2 : arr.count (arrayMin arr + (i2.val : ℤ)) = 1 := by
          rw [hmin]
          simp [arr, i2]
        have hlen : arr.length = 21 := by simp [arr]
        simp only [g, hc0, hc2, hlen]
        have hlog20 : (-1 : ℝ) ≤ Real.logb 2 ((20 : ℝ) / 21) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
          norm_num
        have hlog1 : (-5 : ℝ) ≤ Real.logb 2 ((1 : ℝ) / 21) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
          norm_num
        push_cast
        linarith
      have hlogk : (20 : ℝ) ≤ Real.logb 2 (2000001 : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        norm_num
      have hH_lt :
          empiricalEntropy arr <
            defaultThresholds.entropyRatio * Real.logb 2 (valueRange arr : ℝ) := by
        simp only [defaultThresholds_entropyRatio, hk]
        push_cast
        linarith
      exact selectStrategy_radix defaultThresholds _ (by simp [arr])
        (by simp [hk]) (by simp [hk])
        (by simpa using hH_lt)
  · let arr : List ℤ := (2000 : ℤ) :: List.replicate 20 0
    refine ⟨arr, ?_, ?_⟩
    · intro h
      have hpw := List.sortedLE_iff_pairwise.mp h
      have h20 : (2000 : ℤ) ≤ 0 := (List.pairwise_cons.mp hpw).1 0 (by simp)
      omega
    · have hmin : arrayMin arr = 0 := arrayMin_cons_replicate (by omega) (by omega)
      have hmax : arrayMax arr = 2000 := arrayMax_cons_replicate (by omega)
      have hk : valueRange arr = 2001 := by
        rw [valueRange_eq_of_ne_nil (by simp [arr]), hmin, hmax]
        rfl
      exact selectStrategy_quick defaultThresholds _ (by simp [arr])
        (by simp [hk]) (by simp [hk])

end Papers.arxiv_2506_20677

end
