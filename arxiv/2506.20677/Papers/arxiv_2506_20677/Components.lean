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

public import Cslib.Algorithms.Lean.Query.Sort.Insertion.Defs
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.Algorithms.WordRAM.RadixSort.Model
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2506_20677.Defs
import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Hybrid Sort: Component Sorting Algorithms

Formalizations and verification of the four component sorting algorithms composed by Adaptive
Hybrid Sort in `arXiv:2506.20677` (Sections III.E, III.F, III.G, III.G.1, III.K; Listings 1, 2,
3, 4, and 7).

## Main definitions

* `Papers.arxiv_2506_20677.insertionSort`, `listInversions`, `permInversions`: Insertion Sort
  (Listing 1, linked to `Mathlib.Data.List.Sort` and `Cslib.Query.insertionSort`) and inversion
  counts for random-input analysis (Section III.E).
* `Papers.arxiv_2506_20677.countingHist`, `countingPrefix`, `countingSort`: Counting Sort
  (Listing 2), bridged directly to `Cslib.Algorithms.CountingSort.position`.
* `Papers.arxiv_2506_20677.radixDigit`, `radixPass`, `radixPasses`, `radixBase`,
  `radixSortNat`, `radixSortSigned`: general base-`b` LSD Radix Sort (Listing 3, generalizing
  `Cslib.Algorithms.WordRAM.RadixSort.passes`) and signed two-bucket Radix Sort (Listing 7).
* `Papers.arxiv_2506_20677.medianOfThreeVal`, `medianOfThree`, `quicksortListing4`,
  `quicksort`: median-of-three Quicksort (Listing 4) together with its duplicate-preserving
  3-way partition repair.

## Main results

* `insertionSort_perm`, `insertionSort_sortedLE`, `insertionSort_comparisons_le_worst`,
  `insertionSort_comparisons_sorted`, `avg_permInversions_eq`: correctness, worst-case
  `n(n-1)/2`, presorted `n-1`, and average-case `n(n-1)/4` inversion complexity (Section III.E).
* `countingPrefix_eq_count_lt`, `countingSort_perm`, `countingSort_sortedLE`,
  `countingSort_getElem_position`: prefix-sum identity, sorting correctness, and exact stability
  equivalence to `Cslib.Algorithms.CountingSort.position` (Section III.F).
* `radixPasses_base_two_eq`, `radixSortNat_perm`, `radixSortNat_sortedLE`,
  `radixSortSigned_perm`, `radixSortSigned_sortedLE`: full correctness of unsigned base-`b` and
  signed two-bucket Radix Sort (Sections III.G and III.K).
* `quicksortListing4_not_perm_counterexample`, `quicksortListing4_correct_of_nodup`,
  `quicksort_perm`, `quicksort_sortedLE`, `medianOfThree_not_three_quarter_balanced`: counterexample
  for duplicate omission in literal Listing 4, duplicate-free correctness, unconditional
  correctness of the 3-way repair, and partition-balance counterexample (Section III.G.1).
-/

public section

namespace Papers.arxiv_2506_20677

/-! ### 1. Insertion Sort (Section III.E, Listing 1) -/

/-- Insertion Sort on integer arrays (Section III.E, Listing 1), reusing Mathlib's
`List.insertionSort`. -/
@[expose] def insertionSort (arr : List ℤ) : List ℤ :=
  arr.insertionSort (· ≤ ·)

/-- Insertion Sort preserves the input multiset. -/
theorem insertionSort_perm (arr : List ℤ) : (insertionSort arr).Perm arr :=
  List.perm_insertionSort (· ≤ ·) arr

/-- Insertion Sort produces a nondecreasingly sorted list. -/
theorem insertionSort_sortedLE (arr : List ℤ) : (insertionSort arr).SortedLE :=
  List.sortedLE_insertionSort

/-- Insertion Sort leaves an already sorted list unchanged. -/
theorem insertionSort_eq_self_of_sortedLE {arr : List ℤ} (h : arr.SortedLE) :
    insertionSort arr = arr :=
  List.Pairwise.insertionSort_eq (List.sortedLE_iff_pairwise.mp h)

/-- Evaluating `Cslib.Query.insertionSort` with the standard `≤` oracle yields `insertionSort`. -/
theorem insertionSort_eq_cslib_query (arr : List ℤ) :
    (Cslib.Query.insertionSort arr).eval (Cslib.Query.LEQuery.oracleOf (· ≤ ·)) =
      insertionSort arr := by
  rw [Cslib.Query.eval_insertionSort]
  simp [insertionSort, Cslib.Query.LEQuery.oracleOf_le]

/-- Worst-case comparison bound for Insertion Sort: at most `n(n - 1)/2` comparisons
(via `Cslib.Query.insertionSort_countQueries_le`). -/
theorem insertionSort_comparisons_le_worst (arr : List ℤ) :
    (Cslib.Query.insertionSort arr).countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·)) ≤
      arr.length * (arr.length - 1) / 2 :=
  Cslib.Query.insertionSort_countQueries_le _ arr

/-- Number of inversions in an integer list: pairs `i < j` with `arr[j] < arr[i]`. -/
def listInversions : List ℤ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y ↦ decide (y < x))).length + listInversions xs

/-- The empty list has `0` inversions. -/
@[simp] theorem listInversions_nil : listInversions [] = 0 := by rfl

/-- Recursion equation for `listInversions` on a cons cell. -/
@[simp] theorem listInversions_cons (x : ℤ) (xs : List ℤ) :
    listInversions (x :: xs) =
      (xs.filter (fun y ↦ decide (y < x))).length + listInversions xs := by rfl

private theorem orderedInsert_queries_of_sorted {x : ℤ} {ys : List ℤ}
    (hys : ys.Pairwise (· ≤ ·)) :
    (ys.filter (fun y ↦ decide (y < x))).length ≤
        Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
          (Cslib.Query.orderedInsert x ys) ∧
      Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
          (Cslib.Query.orderedInsert x ys) ≤
        (ys.filter (fun y ↦ decide (y < x))).length + if ys = [] then 0 else 1 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hys_tail : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hys).2
    have hy_le : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.mp hys).1
    have ih' := ih hys_tail
    by_cases hxy : x ≤ y
    · have hzero : (List.filter (fun z ↦ decide (z < x)) (y :: ys)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro z hz
        simp only [decide_eq_true_eq, not_lt]
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact hxy.trans (hy_le z hz)
      rw [hzero]
      simp [hxy]
    · have hyx : y < x := lt_of_not_ge hxy
      have hstep :
          Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.orderedInsert x (y :: ys)) =
            1 + Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.orderedInsert x ys) := by
        simp [hxy]
      rw [hstep]
      have hb : (if ys = [] then 0 else 1) ≤ 1 := by split_ifs <;> omega
      simp only [List.filter_cons, decide_eq_true hyx, List.length_cons, List.cons_ne_nil,
        ↓reduceIte]
      omega

private theorem orderedInsert_queries_of_le_all {x : ℤ} {ys : List ℤ}
    (h : ∀ y ∈ ys, x ≤ y) :
    Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
        (Cslib.Query.orderedInsert x ys) =
      if ys = [] then 0 else 1 := by
  cases ys with
  | nil => simp
  | cons y ys =>
    have hxy : x ≤ y := h y List.mem_cons_self
    simp [hxy]

/-- On an already sorted list of length `n`, Insertion Sort performs exactly `n - 1` comparisons
(linear best-case performance, Section III.E). -/
theorem insertionSort_comparisons_sorted {arr : List ℤ} (h : arr.SortedLE) :
    Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
        (Cslib.Query.insertionSort arr) =
      arr.length - 1 := by
  induction arr with
  | nil => simp
  | cons x xs ih =>
    have hcons := List.sortedLE_cons.mp h
    have htail := ih hcons.2
    have hstep :
        Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
            (Cslib.Query.insertionSort (x :: xs)) =
          Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.insertionSort xs) +
            Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.orderedInsert x
                (Cslib.FreeM.eval (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
                  (Cslib.Query.insertionSort xs))) := by
      simp
    rw [hstep, htail, insertionSort_eq_cslib_query, insertionSort_eq_self_of_sortedLE hcons.2,
      orderedInsert_queries_of_le_all hcons.1]
    cases xs with
    | nil => simp
    | cons y ys => simp

/-- Exact sandwich relating Insertion Sort's comparison count to `listInversions arr`:
every inversion forces a comparison, and at most `n - 1` terminating comparisons occur
(Section III.E). -/
theorem insertionSort_comparisons_sandwich (arr : List ℤ) :
    listInversions arr ≤
        Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
          (Cslib.Query.insertionSort arr) ∧
      Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
          (Cslib.Query.insertionSort arr) ≤
        listInversions arr + (arr.length - 1) := by
  induction arr with
  | nil => simp
  | cons x xs ih =>
    have hstep :
        Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
            (Cslib.Query.insertionSort (x :: xs)) =
          Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.insertionSort xs) +
            Cslib.FreeM.countQueries (Cslib.Query.LEQuery.oracleOf (· ≤ ·))
              (Cslib.Query.orderedInsert x (insertionSort xs)) := by
      rw [← insertionSort_eq_cslib_query xs]
      simp
    have hpw : (insertionSort xs).Pairwise (· ≤ ·) :=
      List.sortedLE_iff_pairwise.mp (insertionSort_sortedLE xs)
    have hord := orderedInsert_queries_of_sorted (x := x) hpw
    have hfilt :
        ((insertionSort xs).filter (fun y ↦ decide (y < x))).length =
          (xs.filter (fun y ↦ decide (y < x))).length :=
      ((insertionSort_perm xs).filter _).length_eq
    rw [hfilt] at hord
    have hnil_iff : insertionSort xs = [] ↔ xs = [] := by
      rw [← List.length_eq_zero_iff, (insertionSort_perm xs).length_eq, List.length_eq_zero_iff]
    rw [hstep, listInversions_cons]
    cases xs with
    | nil =>
      simp only [hnil_iff, ↓reduceIte, List.length_nil, List.length_cons,
        listInversions_nil] at hord ih ⊢
      omega
    | cons y ys =>
      have hne : ¬ (y :: ys : List ℤ) = [] := List.cons_ne_nil y ys
      simp only [hnil_iff, hne, ↓reduceIte, List.length_cons] at hord ih ⊢
      omega

/-- Number of inversions of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permInversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

private theorem card_lt_pairs (n : ℕ) :
    2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2).card =
      n * (n - 1) := by
  let Slt := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  let Sgt := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1
  let Seq := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = p.2
  have hcard_gt : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), by simpa [Slt, Sgt] using hp, rfl⟩
  have hcard_eq : Seq.card = n := by
    have hbij : Seq.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        exact ⟨(i, i), by simp [Seq], rfl⟩
    simpa using hbij
  have hdisj1 : Disjoint Slt Sgt :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by simp [hp2])
  have hunion : (Slt ∪ Sgt) ∪ Seq = Finset.univ := by
    ext p
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : Slt.card + Sgt.card + Seq.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion]
    simp [Finset.card_univ]
  have hmul : n * (n - 1) + n = n * n := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  change 2 * Slt.card = n * (n - 1)
  omega

private theorem two_mul_card_perm_inv_pair {n : ℕ} {i j : Fin n} (hij : i < j) :
    2 * ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ j < σ i).card =
      Nat.factorial n := by
  let A := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ j < σ i
  let B := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ i < σ j
  have hne : i ≠ j := ne_of_lt hij
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap i j) ?_ ?_ ?_
    · intro σ hσ
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Equiv.swap i j, ?_, by simp [mul_assoc]⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using hτ
  have hdisj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : A ∪ B = Finset.univ := by
    ext σ
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (σ j) (σ i) with h | h | h
    · exact Or.inl h
    · exact absurd (σ.injective h) hne.symm
    · exact Or.inr h
  have htot : A.card + B.card = Nat.factorial n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  change 2 * A.card = Nat.factorial n
  omega

/-- Exact total inversion sum over all `n!` permutations:
`4 * ∑ σ ∈ S_n, permInversions σ = n! * n(n - 1)`. -/
theorem four_mul_sum_permInversions (n : ℕ) :
    4 * ∑ σ : Equiv.Perm (Fin n), permInversions σ = Nat.factorial n * (n * (n - 1)) := by
  have hrew :
      ∑ σ : Equiv.Perm (Fin n), permInversions σ =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ p.2 < σ p.1).card := by
    simp only [permInversions, Finset.card_filter]
    rw [Finset.sum_comm]
    have hfac :
        ∀ p : Fin n × Fin n,
          (∑ σ : Equiv.Perm (Fin n), if p.1 < p.2 ∧ σ p.2 < σ p.1 then 1 else 0) =
            if p.1 < p.2 then ∑ σ : Equiv.Perm (Fin n), if σ p.2 < σ p.1 then 1 else 0 else 0 := by
      intro p
      by_cases hp : p.1 < p.2 <;> simp [hp]
    simp_rw [hfac]
    rw [← Finset.sum_filter]
  rw [hrew]
  have h2 :
      2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ p.2 < σ p.1).card =
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card *
          Nat.factorial n := by
    rw [Finset.mul_sum]
    have hcongr :
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
            2 * ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ p.2 < σ p.1).card =
          ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
            Nat.factorial n :=
      Finset.sum_congr rfl fun p hp ↦ two_mul_card_perm_inv_pair (Finset.mem_filter.mp hp).2
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  calc
    4 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ p.2 < σ p.1).card
      = 2 * (2 * ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ ↦ σ p.2 < σ p.1).card) := by
          ring
    _ = 2 * (((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card *
          Nat.factorial n) := by rw [h2]
    _ = Nat.factorial n *
          (2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2)).card) := by
          ring
    _ = Nat.factorial n * (n * (n - 1)) := by rw [card_lt_pairs]

/-- Average-case inversion / shift count of Insertion Sort over uniformly random permutations
equals `n(n - 1) / 4` (Section III.E: `C(n) = n(n - 1) / 4`). -/
theorem avg_permInversions_eq (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (permInversions σ : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 4 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcast :
      (4 : ℝ) * ∑ σ : Equiv.Perm (Fin n), (permInversions σ : ℝ) =
        (Nat.factorial n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h4 := congrArg (fun m : ℕ ↦ (m : ℝ)) (four_mul_sum_permInversions n)
    push_cast at h4
    cases n with
    | zero => simpa using h4
    | succ m =>
      have hsub : ((m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by
        simp
      rw [hsub] at h4
      exact h4
  field_simp [hfact_ne]
  linarith

/-! ### 2. Counting Sort (Section III.F, Listing 2) -/

/-- Shifted nonnegative key `arr[i] - minVal` at index `i` (defaulting to `0` out of bounds). -/
@[expose] def shiftedKey (arr : List ℤ) (minVal : ℤ) (i : ℕ) : ℕ :=
  (arr.getD i minVal - minVal).toNat

/-- Frequency histogram `Count[r] = ∑_{j=0}^{n-1} 1{arr[j] - minVal = r}` (Section III.F). -/
def countingHist (arr : List ℤ) (minVal : ℤ) (r : ℕ) : ℕ :=
  Nat.count (fun i ↦ shiftedKey arr minVal i = r) arr.length

/-- Prefix-sum array `Prefix[T] = ∑_{r < T} Count[r]` (Section III.F, Listing 2). -/
def countingPrefix (arr : List ℤ) (minVal : ℤ) (T : ℕ) : ℕ :=
  ∑ r ∈ Finset.range T, countingHist arr minVal r

/-- Prefix-sum accumulation yields the exact count of elements strictly below key `T`
(reusing `Cslib.Algorithms.CountingSort.sum_count_eq_count_lt`). -/
theorem countingPrefix_eq_count_lt (arr : List ℤ) (minVal : ℤ) (T : ℕ) :
    countingPrefix arr minVal T =
      Nat.count (fun i ↦ shiftedKey arr minVal i < T) arr.length :=
  Cslib.Algorithms.CountingSort.sum_count_eq_count_lt (shiftedKey arr minVal) arr.length T

/-- Stable Counting Sort on `[minVal, maxVal]` (Section III.F, Listing 2): emits elements in
ascending key order `minVal + r` for `0 ≤ r ≤ maxVal - minVal`, preserving original relative order
within each bucket. -/
def countingSort (arr : List ℤ) (minVal maxVal : ℤ) : List ℤ :=
  (List.range ((maxVal - minVal).toNat + 1)).flatMap fun (r : ℕ) ↦
    arr.filter (fun x ↦ decide (x = minVal + (r : ℤ)))

private theorem flatMap_range_filter_perm (arr : List ℤ) (minVal : ℤ) (R : ℕ)
    (hbounds : ∀ x ∈ arr, minVal ≤ x ∧ x < minVal + (R : ℤ)) :
    ((List.range R).flatMap fun (r : ℕ) ↦
        arr.filter (fun x ↦ decide (x = minVal + (r : ℤ)))).Perm arr := by
  induction arr with
  | nil => simp
  | cons a tl ih =>
    have ha := hbounds a List.mem_cons_self
    have htl := ih (fun x hx ↦ hbounds x (List.mem_cons_of_mem a hx))
    let r₀ : ℕ := (a - minVal).toNat
    have hr₀_lt : r₀ < R := by omega
    have hr₀_eq : minVal + (r₀ : ℤ) = a := by omega
    have hsplit : List.range R =
        List.range r₀ ++ r₀ :: (List.range (R - r₀ - 1)).map (· + r₀ + 1) := by
      have h1 : R = r₀ + 1 + (R - r₀ - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ, List.append_assoc]
      simp [Nat.add_comm, Nat.add_assoc]
    have hneq_lt : ∀ r ∈ List.range r₀, a ≠ minVal + (r : ℤ) := by
      intro r hr
      rw [List.mem_range] at hr
      omega
    have hneq_gt : ∀ r ∈ (List.range (R - r₀ - 1)).map (· + r₀ + 1), a ≠ minVal + (r : ℤ) := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨m, _, rfl⟩
      omega
    have hfl_lt :
        (List.range r₀).flatMap
            (fun (r : ℕ) ↦ (a :: tl).filter (fun x ↦ decide (x = minVal + (r : ℤ)))) =
          (List.range r₀).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      simp [hneq_lt r hr]
    have hfl_gt :
        ((List.range (R - r₀ - 1)).map (· + r₀ + 1)).flatMap
            (fun (r : ℕ) ↦ (a :: tl).filter (fun x ↦ decide (x = minVal + (r : ℤ)))) =
          ((List.range (R - r₀ - 1)).map (· + r₀ + 1)).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      simp [hneq_gt r hr]
    rw [hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [hfl_lt, hfl_gt]
    simp only [List.filter_cons, hr₀_eq, decide_true, ↓reduceIte]
    have hperm_mid :
        ((List.range r₀).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) ++
          (a :: tl.filter (fun x ↦ decide (x = a)) ++
            ((List.range (R - r₀ - 1)).map (· + r₀ + 1)).flatMap
              (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))))).Perm
        (a :: ((List.range r₀).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) ++
          (tl.filter (fun x ↦ decide (x = a)) ++
            ((List.range (R - r₀ - 1)).map (· + r₀ + 1)).flatMap
              (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ))))))) :=
      List.perm_middle
    refine hperm_mid.trans (List.Perm.cons a ?_)
    have hreassemble :
        (List.range r₀).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) ++
          (tl.filter (fun x ↦ decide (x = a)) ++
            ((List.range (R - r₀ - 1)).map (· + r₀ + 1)).flatMap
              (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ))))) =
        (List.range R).flatMap
            (fun (r : ℕ) ↦ tl.filter (fun x ↦ decide (x = minVal + (r : ℤ)))) := by
      conv_rhs => rw [hsplit]
      simp [List.flatMap_append, List.flatMap_cons, hr₀_eq]
    rw [hreassemble]
    exact htl

/-- Counting Sort preserves the input multiset whenever all elements lie in `[minVal, maxVal]`
(Section III.F). -/
theorem countingSort_perm {arr : List ℤ} {minVal maxVal : ℤ}
    (hbounds : ∀ x ∈ arr, minVal ≤ x ∧ x ≤ maxVal) :
    (countingSort arr minVal maxVal).Perm arr := by
  refine flatMap_range_filter_perm arr minVal ((maxVal - minVal).toNat + 1) fun x hx ↦ ?_
  have h := hbounds x hx
  omega

/-- Counting Sort produces a nondecreasingly sorted list (Section III.F). -/
theorem countingSort_sortedLE (arr : List ℤ) (minVal maxVal : ℤ) :
    (countingSort arr minVal maxVal).SortedLE := by
  rw [List.sortedLE_iff_pairwise, countingSort]
  suffices h : ∀ R : ℕ,
      ((List.range R).flatMap fun (r : ℕ) ↦
          arr.filter (fun x ↦ decide (x = minVal + (r : ℤ)))).Pairwise (· ≤ ·) from
    h _
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
        have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
        simp only [decide_eq_true_eq] at h1 h2
        omega
    · intro a ha b hb
      rw [List.mem_flatMap] at ha
      rcases ha with ⟨r, hr, hfa⟩
      rw [List.mem_range] at hr
      have h1 := (List.mem_filter.mp hfa).2
      have h2 := (List.mem_filter.mp hb).2
      simp only [decide_eq_true_eq] at h1 h2
      omega

private theorem getD_eq_getElem_of_lt (arr : List ℤ) (d : ℤ) {i : ℕ} (hi : i < arr.length) :
    arr.getD i d = arr[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem nat_count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  simp only [Nat.count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ h i (Finset.mem_range.mp hi))

private theorem count_filter_eq_nat_count_default (arr : List ℤ) (d : ℤ) (p : ℤ → Bool) :
    (arr.filter p).length = Nat.count (fun i ↦ p (arr.getD i d) = true) arr.length := by
  induction arr with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Nat.count_eq_card_filter_range, Finset.card_filter,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.filter_cons]
    have iht := ih
    rw [Nat.count_eq_card_filter_range, Finset.card_filter] at iht
    cases hpa : p a <;> simp [iht, Nat.add_comm]

private theorem getElem_filter_count (arr : List ℤ) (d : ℤ) (p : ℤ → Bool) {i : ℕ}
    (hi : i < arr.length) (hp : p arr[i] = true) :
    ∃ hlt : Nat.count (fun j ↦ p (arr.getD j d) = true) i < (arr.filter p).length,
      (arr.filter p)[Nat.count (fun j ↦ p (arr.getD j d) = true) i]'hlt = arr[i] := by
  induction arr generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp ⊢
      simp [hp]
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hp ⊢
      obtain ⟨hlt, heq⟩ := ih hj hp
      have hcnt :
          Nat.count (fun k ↦ p ((a :: tl).getD k d) = true) (j + 1) =
            (if p a = true then 1 else 0) +
              Nat.count (fun k ↦ p (tl.getD k d) = true) j := by
        rw [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.sum_range_succ',
          Nat.count_eq_card_filter_range, Finset.card_filter]
        simp [Nat.add_comm]
      cases hpa : p a
      · have hcnt' :
            Nat.count (fun k ↦ p ((a :: tl).getD k d) = true) (j + 1) =
              Nat.count (fun k ↦ p (tl.getD k d) = true) j := by
          simpa [hpa] using hcnt
        simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hcnt' ▸ hlt, ?_⟩
        rw [show (List.filter p tl)[Nat.count (fun k ↦ p ((a :: tl).getD k d) = true) (j + 1)]'(
            hcnt' ▸ hlt) =
          (List.filter p tl)[Nat.count (fun k ↦ p (tl.getD k d) = true) j]'hlt from by
            congr 1]
        exact heq
      · have hcnt' :
            Nat.count (fun k ↦ p ((a :: tl).getD k d) = true) (j + 1) =
              Nat.count (fun k ↦ p (tl.getD k d) = true) j + 1 := by
          rw [hcnt]
          simp [hpa, Nat.add_comm]
        simp only [List.filter_cons, hpa, ↓reduceIte]
        refine ⟨by rw [hcnt', List.length_cons]; omega, ?_⟩
        simp only [hcnt', List.getElem_cons_succ]
        exact heq

private theorem flatMap_range_length (R : ℕ) (f : ℕ → List ℤ) :
    ((List.range R).flatMap f).length = ∑ r ∈ Finset.range R, (f r).length := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih, Finset.sum_range_succ]

private theorem flatMap_range_getElem (R : ℕ) (f : ℕ → List ℤ) {r off : ℕ}
    (hr : r < R) (hoff : off < (f r).length) :
    ∃ hlt : (∑ b ∈ Finset.range r, (f b).length) + off < ((List.range R).flatMap f).length,
      ((List.range R).flatMap f)[(∑ b ∈ Finset.range r, (f b).length) + off]'hlt =
        (f r)[off]'hoff := by
  have hsplit : List.range R =
      List.range r ++ r :: (List.range (R - r - 1)).map (· + r + 1) := by
    have h1 : R = r + 1 + (R - r - 1) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ, List.append_assoc]
    simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have hlen_prefix : ((List.range r).flatMap f).length = ∑ b ∈ Finset.range r, (f b).length :=
    flatMap_range_length r f
  have hlt : (∑ b ∈ Finset.range r, (f b).length) + off < ((List.range R).flatMap f).length := by
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
      hlen_prefix]
    omega
  refine ⟨hlt, ?_⟩
  have hstep :
      ((List.range r).flatMap f ++ (f r ++
          ((List.range (R - r - 1)).map (· + r + 1)).flatMap f))[
            ((List.range r).flatMap f).length + off]'(by
              rw [List.length_append, List.length_append]; omega) =
        (f r)[off]'hoff := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hoff]
  have hcongr :
      ((List.range R).flatMap f)[(∑ b ∈ Finset.range r, (f b).length) + off]'hlt =
        ((List.range r).flatMap f ++ (f r ++
          ((List.range (R - r - 1)).map (· + r + 1)).flatMap f))[
            ((List.range r).flatMap f).length + off]'(by
              rw [List.length_append, List.length_append]; omega) := by
    congr 1
    · rw [hsplit, List.flatMap_append, List.flatMap_cons]
    · exact congrArg (· + off) hlen_prefix.symm
  exact hcongr.trans hstep

/-- Exact bridge between Listing 2's Counting Sort and `Cslib.Algorithms.CountingSort.position`:
every input element `arr[i]` lands at its exact stable scatter destination
`Cslib.Algorithms.CountingSort.position (shiftedKey arr minVal) arr.length i`. -/
theorem countingSort_getElem_position {arr : List ℤ} {minVal maxVal : ℤ}
    (hbounds : ∀ x ∈ arr, minVal ≤ x ∧ x ≤ maxVal) {i : ℕ} (hi : i < arr.length) :
    ∃ hlt : Cslib.Algorithms.CountingSort.position (shiftedKey arr minVal) arr.length i <
        (countingSort arr minVal maxVal).length,
      (countingSort arr minVal maxVal)[
          Cslib.Algorithms.CountingSort.position (shiftedKey arr minVal) arr.length i]'hlt =
        arr[i]'hi := by
  let key := shiftedKey arr minVal
  let R := (maxVal - minVal).toNat + 1
  let f : ℕ → List ℤ := fun r ↦ arr.filter (fun x ↦ decide (x = minVal + (r : ℤ)))
  have hmem_i := hbounds arr[i] (List.getElem_mem hi)
  have hkey_i : key i < R := by
    simp only [key, shiftedKey, R, getD_eq_getElem_of_lt arr minVal hi]
    omega
  have hpred_eq : ∀ (r : ℕ) (j : ℕ), j < arr.length →
      (decide (arr.getD j minVal = minVal + (r : ℤ)) = true ↔ key j = r) := by
    intro r j hj
    have hmem_j := hbounds arr[j] (List.getElem_mem hj)
    simp only [key, shiftedKey, decide_eq_true_eq, getD_eq_getElem_of_lt arr minVal hj]
    omega
  have hflen : ∀ r : ℕ, (f r).length = Nat.count (fun j ↦ key j = r) arr.length := by
    intro r
    rw [count_filter_eq_nat_count_default arr minVal]
    exact nat_count_congr (fun j hj ↦ hpred_eq r j hj)
  have hprefix :
      ∑ b ∈ Finset.range (key i), (f b).length =
        Nat.count (fun j ↦ key j < key i) arr.length := by
    simp_rw [hflen]
    exact Cslib.Algorithms.CountingSort.sum_count_eq_count_lt key arr.length (key i)
  have hpi : decide (arr[i] = minVal + ((key i : ℕ) : ℤ)) = true := by
    simp only [key, shiftedKey, decide_eq_true_eq, getD_eq_getElem_of_lt arr minVal hi]
    omega
  obtain ⟨hoff_lt, hoff_eq⟩ :=
    getElem_filter_count arr minVal (fun x ↦ decide (x = minVal + ((key i : ℕ) : ℤ))) hi hpi
  have hcnt_eq :
      Nat.count (fun j ↦ decide (arr.getD j minVal = minVal + ((key i : ℕ) : ℤ)) = true) i =
        Nat.count (fun j ↦ key j = key i) i :=
    nat_count_congr fun j hj ↦ hpred_eq (key i) j (hj.trans hi)
  have hpos_eq :
      Cslib.Algorithms.CountingSort.position key arr.length i =
        (∑ b ∈ Finset.range (key i), (f b).length) +
          Nat.count (fun j ↦ decide (arr.getD j minVal = minVal + ((key i : ℕ) : ℤ)) = true) i := by
    rw [Cslib.Algorithms.CountingSort.position, hprefix, hcnt_eq]
  obtain ⟨hlt, hget⟩ := flatMap_range_getElem R f hkey_i hoff_lt
  have hlt' :
      Cslib.Algorithms.CountingSort.position (shiftedKey arr minVal) arr.length i <
        (countingSort arr minVal maxVal).length := by
    simpa only [countingSort, R, f, key] using hpos_eq.symm ▸ hlt
  refine ⟨hlt', ?_⟩
  have hget' :
      (countingSort arr minVal maxVal)[
          Cslib.Algorithms.CountingSort.position (shiftedKey arr minVal) arr.length i]'hlt' =
        ((List.range R).flatMap f)[(∑ b ∈ Finset.range (key i), (f b).length) +
          Nat.count (fun j ↦ decide (arr.getD j minVal = minVal + ((key i : ℕ) : ℤ)) = true) i]'
            hlt := by
    congr 1
  exact hget'.trans (hget.trans hoff_eq)

/-! ### 3. Radix Sort: Unsigned Base-`b` (Listing 3) and Signed Two-Bucket (Listing 7) -/

/-- Dynamic base selection for Radix Sort (Section III.G): `256` when `k > 10^6`, else `10`. -/
@[expose] def radixBase (k : ℕ) : ℕ :=
  if 10 ^ 6 < k then 256 else 10

/-- `radixBase k` is always at least `2`. -/
theorem two_le_radixBase (k : ℕ) : 2 ≤ radixBase k := by
  unfold radixBase
  split_ifs <;> omega

/-- Base-`b` digit at position `d` (0-indexed from least significant digit) of `v`. -/
@[expose] def radixDigit (b d v : ℕ) : ℕ :=
  (v / b ^ d) % b

/-- Stable subsequence of `xs` whose base-`b` digit at position `d` equals `r`. -/
def radixSelect (b d r : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun v ↦ decide (radixDigit b d v = r))

/-- One stable base-`b` LSD bucket pass at digit position `d` (Listing 3). -/
def radixPass (b d : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range b).flatMap (fun r ↦ radixSelect b d r xs)

/-- Apply `numDigits` base-`b` LSD radix passes (`d = 0, ..., numDigits - 1`). -/
def radixPasses (b : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | d + 1, xs => radixPass b d (radixPasses b d xs)

/-- Base-2 `radixPass` agrees identically with `Cslib.Algorithms.WordRAM.RadixSort.partition`. -/
theorem radixPass_base_two_eq (d : ℕ) (xs : List ℕ) :
    radixPass 2 d xs = Cslib.Algorithms.WordRAM.RadixSort.partition d xs := by
  simp only [radixPass, radixSelect, radixDigit, List.range_succ, List.range_zero, List.nil_append,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Cslib.Algorithms.WordRAM.RadixSort.partition, Cslib.Algorithms.WordRAM.RadixSort.select,
    Cslib.Algorithms.WordRAM.RadixSort.digit]
  rfl

/-- Base-2 `radixPasses` agrees identically with `Cslib.Algorithms.WordRAM.RadixSort.passes`. -/
theorem radixPasses_base_two_eq (bits : ℕ) (xs : List ℕ) :
    radixPasses 2 bits xs = Cslib.Algorithms.WordRAM.RadixSort.passes bits xs := by
  induction bits with
  | zero => rfl
  | succ d ih =>
    simp only [radixPasses, Cslib.Algorithms.WordRAM.RadixSort.passes, ih, radixPass_base_two_eq]

/-- Every base-`b` digit lies strictly below `b` when `0 < b`. -/
theorem radixDigit_lt {b : ℕ} (hb : 0 < b) (d v : ℕ) : radixDigit b d v < b :=
  Nat.mod_lt _ hb

/-- One base-`b` LSD radix pass preserves the input multiset. -/
theorem radixPass_perm {b : ℕ} (hb : 0 < b) (d : ℕ) (xs : List ℕ) :
    (radixPass b d xs).Perm xs := by
  induction xs with
  | nil => simp [radixPass, radixSelect]
  | cons a tl ih =>
    let r₀ := radixDigit b d a
    have hr₀ : r₀ < b := radixDigit_lt hb d a
    have hsplit : List.range b =
        List.range r₀ ++ r₀ :: (List.range (b - r₀ - 1)).map (· + r₀ + 1) := by
      have h1 : b = r₀ + 1 + (b - r₀ - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ, List.append_assoc]
      simp [Nat.add_comm, Nat.add_left_comm]
    have hfl_lt :
        (List.range r₀).flatMap (fun r ↦ radixSelect b d r (a :: tl)) =
          (List.range r₀).flatMap (fun r ↦ radixSelect b d r tl) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      rw [List.mem_range] at hr
      have hne : r₀ ≠ r := ne_of_gt hr
      simp [radixSelect, r₀, hne]
    have hfl_gt :
        ((List.range (b - r₀ - 1)).map (· + r₀ + 1)).flatMap
            (fun r ↦ radixSelect b d r (a :: tl)) =
          ((List.range (b - r₀ - 1)).map (· + r₀ + 1)).flatMap
            (fun r ↦ radixSelect b d r tl) := by
      refine List.flatMap_congr fun r hr ↦ ?_
      rcases List.mem_map.mp hr with ⟨m, _, rfl⟩
      have hne : r₀ ≠ m + r₀ + 1 := by omega
      simp [radixSelect, r₀, hne]
    have hmid_cons : radixSelect b d r₀ (a :: tl) = a :: radixSelect b d r₀ tl := by
      simp [radixSelect, r₀]
    rw [radixPass, hsplit]
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [hfl_lt, hfl_gt, hmid_cons]
    refine List.perm_middle.trans (List.Perm.cons a ?_)
    have hreasm :
        (List.range r₀).flatMap (fun r ↦ radixSelect b d r tl) ++
          (radixSelect b d r₀ tl ++
            ((List.range (b - r₀ - 1)).map (· + r₀ + 1)).flatMap (fun r ↦ radixSelect b d r tl)) =
        radixPass b d tl := by
      rw [radixPass]
      conv_rhs => rw [hsplit]
      simp [List.flatMap_append, List.flatMap_cons]
    change ((List.range r₀).flatMap (fun r ↦ radixSelect b d r tl) ++
          (radixSelect b d r₀ tl ++
            ((List.range (b - r₀ - 1)).map (· + r₀ + 1)).flatMap
              (fun r ↦ radixSelect b d r tl))).Perm tl
    rw [hreasm]
    exact ih

/-- Iterated base-`b` LSD radix passes preserve the input multiset. -/
theorem radixPasses_perm {b : ℕ} (hb : 0 < b) (numDigits : ℕ) (xs : List ℕ) :
    (radixPasses b numDigits xs).Perm xs := by
  induction numDigits with
  | zero => exact .refl _
  | succ d ih => exact (radixPass_perm hb d _).trans ih

/-- Stability invariant of a base-`b` LSD radix pass: extends sortedness modulo `b ^ d` to
sortedness modulo `b ^ (d + 1)`. -/
theorem radixPass_pairwise {b : ℕ} (hb : 0 < b) {d : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (fun u v ↦ u % b ^ d ≤ v % b ^ d)) :
    (radixPass b d xs).Pairwise (fun u v ↦ u % b ^ (d + 1) ≤ v % b ^ (d + 1)) := by
  have hdecomp (v : ℕ) : v % b ^ (d + 1) = v % b ^ d + b ^ d * radixDigit b d v := by
    rw [Nat.pow_succ, Nat.mod_mul, radixDigit]
  have hbucket (r : ℕ) :
      (radixSelect b d r xs).Pairwise (fun u v ↦ u % b ^ (d + 1) ≤ v % b ^ (d + 1)) :=
    (hs.filter _).imp_of_mem fun {u v} hu hv huv ↦ by
      simp only [radixSelect, List.mem_filter, decide_eq_true_eq] at hu hv
      rw [hdecomp u, hdecomp v, hu.2, hv.2]
      omega
  rw [radixPass]
  suffices h : ∀ R : ℕ,
      ((List.range R).flatMap (fun r ↦ radixSelect b d r xs)).Pairwise
        (fun u v ↦ u % b ^ (d + 1) ≤ v % b ^ (d + 1)) from h b
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.pairwise_append]
    refine ⟨ih, hbucket R, fun u hu v hv ↦ ?_⟩
    rw [List.mem_flatMap] at hu
    rcases hu with ⟨r, hr, hru⟩
    rw [List.mem_range] at hr
    simp only [radixSelect, List.mem_filter, decide_eq_true_eq] at hru hv
    have hmod_lt : u % b ^ d < b ^ d := Nat.mod_lt u (Nat.pow_pos hb)
    have hmul : b ^ d * r + b ^ d ≤ b ^ d * R := by
      rw [← mul_add_one]
      exact Nat.mul_le_mul_left _ hr
    rw [hdecomp u, hdecomp v, hru.2, hv.2]
    exact Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_right hmod_lt _))
      (Nat.le_trans (by rw [Nat.add_comm]; exact hmul) (Nat.le_add_left _ _))

/-- After `numDigits` base-`b` LSD passes, the list is sorted modulo `b ^ numDigits`. -/
theorem radixPasses_pairwise {b : ℕ} (hb : 0 < b) (numDigits : ℕ) (xs : List ℕ) :
    (radixPasses b numDigits xs).Pairwise (fun u v ↦ u % b ^ numDigits ≤ v % b ^ numDigits) := by
  induction numDigits with
  | zero =>
    simp only [radixPasses, pow_zero, Nat.mod_one]
    exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ le_rfl
  | succ d ih => exact radixPass_pairwise hb ih

/-- Keys strictly below `b ^ numDigits` are sorted in nondecreasing order after `numDigits`
base-`b` LSD radix passes. -/
theorem radixPasses_correct {b : ℕ} (hb : 0 < b) (numDigits : ℕ) (xs : List ℕ)
    (hbound : ∀ v ∈ xs, v < b ^ numDigits) :
    (radixPasses b numDigits xs).Perm xs ∧ (radixPasses b numDigits xs).SortedLE := by
  have hperm := radixPasses_perm hb numDigits xs
  refine ⟨hperm, List.sortedLE_iff_pairwise.mpr ?_⟩
  exact (radixPasses_pairwise hb numDigits xs).imp_of_mem fun {u v} hu hv huv ↦ by
    have hu_lt := hbound u (hperm.mem_iff.mp hu)
    have hv_lt := hbound v (hperm.mem_iff.mp hv)
    simpa [Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt] using huv

/-- Number of base-`b` digits needed to represent `m` (`⌊log_b m⌋ + 1`, with `numDigits b 0 = 1`
avoiding the `Math.log10(0)` edge case in Listing 3). -/
@[expose] def numDigits (b m : ℕ) : ℕ :=
  Nat.log b m + 1

private theorem listMaxNat_ge {xs : List ℕ} {acc v : ℕ} (hv : v ∈ xs) :
    v ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => cases hv
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · have hacc : ∀ (l : List ℕ) (x : ℕ), x ≤ l.foldl max x := by
        intro l
        induction l with
        | nil => intro x; exact le_rfl
        | cons y ys ihy =>
          intro x
          exact (le_max_left x y).trans (ihy (max x y))
      exact (le_max_right acc v).trans (hacc tl (max acc v))
    · exact ih hv

/-- Unsigned base-`b` LSD Radix Sort on `List ℕ` (Section III.G, Listing 3). -/
def radixSortNat (b : ℕ) (xs : List ℕ) : List ℕ :=
  radixPasses b (numDigits b (xs.foldl max 0)) xs

/-- Unsigned base-`b` Radix Sort preserves the input multiset for all `b ≥ 2`. -/
theorem radixSortNat_perm {b : ℕ} (hb : 2 ≤ b) (xs : List ℕ) :
    (radixSortNat b xs).Perm xs :=
  radixPasses_perm (by omega) _ xs

/-- Unsigned base-`b` Radix Sort produces a nondecreasingly sorted list for all `b ≥ 2`. -/
theorem radixSortNat_sortedLE {b : ℕ} (hb : 2 ≤ b) (xs : List ℕ) :
    (radixSortNat b xs).SortedLE := by
  refine (radixPasses_correct (by omega) (numDigits b (xs.foldl max 0)) xs fun v hv ↦ ?_).2
  have hle : v ≤ xs.foldl max 0 := listMaxNat_ge hv
  have hlt : xs.foldl max 0 < b ^ (Nat.log b (xs.foldl max 0) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  exact lt_of_le_of_lt hle hlt

/-- Signed two-bucket Radix Sort on `List ℤ` (Section III.K, Listing 7): separates negative and
nonnegative integers, sorts absolute values via `radixSortNat`, reverses and negates the negative
bucket, and concatenates the two sorted buckets. -/
def radixSortSigned (b : ℕ) (arr : List ℤ) : List ℤ :=
  let negs := (arr.filter (fun x ↦ decide (x < 0))).map Int.natAbs
  let poss := (arr.filter (fun x ↦ decide (0 ≤ x))).map Int.natAbs
  let sortedNeg := ((radixSortNat b negs).reverse).map (fun n : ℕ ↦ -(n : ℤ))
  let sortedPos := (radixSortNat b poss).map (fun n : ℕ ↦ (n : ℤ))
  sortedNeg ++ sortedPos

/-- Signed two-bucket Radix Sort (Listing 7) preserves the input multiset for every `arr : List ℤ`
and every base `b ≥ 2`. -/
theorem radixSortSigned_perm {b : ℕ} (hb : 2 ≤ b) (arr : List ℤ) :
    (radixSortSigned b arr).Perm arr := by
  let negL := arr.filter (fun x ↦ decide (x < 0))
  let posL := arr.filter (fun x ↦ decide (0 ≤ x))
  have hneg_map : (negL.map Int.natAbs).map (fun n : ℕ ↦ -(n : ℤ)) = negL := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id negL]
    refine List.map_congr_left fun x hx ↦ ?_
    have hxlt : x < 0 := by simpa [negL] using (List.mem_filter.mp hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hpos_map : (posL.map Int.natAbs).map (fun n : ℕ ↦ (n : ℤ)) = posL := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id posL]
    refine List.map_congr_left fun x hx ↦ ?_
    have hxge : 0 ≤ x := by simpa [posL] using (List.mem_filter.mp hx).2
    simp only [Function.comp_apply, id_eq]
    omega
  have hneg_perm :
      (((radixSortNat b (negL.map Int.natAbs)).reverse).map (fun n : ℕ ↦ -(n : ℤ))).Perm negL := by
    have hp1 : ((radixSortNat b (negL.map Int.natAbs)).reverse).Perm (negL.map Int.natAbs) :=
      (List.reverse_perm _).trans (radixSortNat_perm hb _)
    simpa [hneg_map] using hp1.map (fun n : ℕ ↦ -(n : ℤ))
  have hpos_perm :
      ((radixSortNat b (posL.map Int.natAbs)).map (fun n : ℕ ↦ (n : ℤ))).Perm posL := by
    simpa [hpos_map] using (radixSortNat_perm hb (posL.map Int.natAbs)).map (fun n : ℕ ↦ (n : ℤ))
  have hsplit : (negL ++ posL).Perm arr := by
    have hnot : (fun x : ℤ ↦ decide (0 ≤ x)) = (fun x : ℤ ↦ !decide (x < 0)) := by
      funext x
      by_cases h : x < 0
      · have h2 : ¬ 0 ≤ x := not_le.mpr h
        simp [h, h2]
      · have h2 : 0 ≤ x := not_lt.mp h
        simp [h, h2]
    simpa only [negL, posL, hnot] using List.filter_append_perm (fun x : ℤ ↦ decide (x < 0)) arr
  exact (hneg_perm.append hpos_perm).trans hsplit

/-- Signed two-bucket Radix Sort (Listing 7) produces a nondecreasingly sorted list for every
`arr : List ℤ` and every base `b ≥ 2`. -/
theorem radixSortSigned_sortedLE {b : ℕ} (hb : 2 ≤ b) (arr : List ℤ) :
    (radixSortSigned b arr).SortedLE := by
  let negs := (arr.filter (fun x ↦ decide (x < 0))).map Int.natAbs
  let poss := (arr.filter (fun x ↦ decide (0 ≤ x))).map Int.natAbs
  have hneg_le : (radixSortNat b negs).SortedLE := radixSortNat_sortedLE hb negs
  have hneg_ge : ((radixSortNat b negs).reverse).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_reverse]
    exact List.sortedLE_iff_pairwise.mp hneg_le
  have hneg_sorted : (((radixSortNat b negs).reverse).map (fun n : ℕ ↦ -(n : ℤ))).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact (List.sortedGE_iff_pairwise.mp hneg_ge).imp fun {u v} h ↦ by omega
  have hpos_sorted : ((radixSortNat b poss).map (fun n : ℕ ↦ (n : ℤ))).SortedLE := by
    rw [List.sortedLE_iff_pairwise, List.pairwise_map]
    exact (List.sortedLE_iff_pairwise.mp (radixSortNat_sortedLE hb poss)).imp fun {u v} h ↦ by omega
  rw [radixSortSigned, List.sortedLE_append]
  refine ⟨hneg_sorted, hpos_sorted, fun x hx y hy ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
  rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
  omega

/-! ### 4. Quicksort with Median-of-Three Pivot Selection (Section III.G.1, Listing 4) -/

/-- Exact median of three integers `a`, `b`, `c` (Listing 4). -/
@[expose] def medianOfThreeVal (a b c : ℤ) : ℤ :=
  if a ≤ b then
    if b ≤ c then b else if a ≤ c then c else a
  else
    if a ≤ c then a else if b ≤ c then c else b

/-- `medianOfThreeVal a b c` is always one of `a`, `b`, or `c`. -/
theorem medianOfThreeVal_mem (a b c : ℤ) :
    medianOfThreeVal a b c = a ∨ medianOfThreeVal a b c = b ∨ medianOfThreeVal a b c = c := by
  unfold medianOfThreeVal
  split_ifs <;> simp

/-- `medianOfThreeVal a b c` equals the middle element of `[a, b, c]` after sorting, matching
Listing 4's `[a, b, c].sort((x, y) => x - y)[1]`. -/
theorem medianOfThreeVal_eq_sort_mid (a b c : ℤ) :
    medianOfThreeVal a b c =
      ([a, b, c].insertionSort (· ≤ ·))[1]'(by
        rw [(List.perm_insertionSort (· ≤ ·) [a, b, c]).length_eq]
        simp) := by
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c
  all_goals
    simp [medianOfThreeVal, List.insertionSort_cons, List.insertionSort_nil,
      List.orderedInsert_nil, List.orderedInsert_cons, h1, h2, h3]
  omega

/-- Median-of-three pivot selector on a nonempty array: selects the median of `arr[0]`,
`arr[arr.length / 2]`, and `arr[arr.length - 1]` (Section III.G.1, Listing 4). -/
def medianOfThree (arr : List ℤ) (h : arr ≠ []) : ℤ :=
  have hpos : 0 < arr.length := List.length_pos_of_ne_nil h
  let a := arr[0]'hpos
  let b := arr[arr.length / 2]'(Nat.div_lt_self hpos (by decide))
  let c := arr[arr.length - 1]'(Nat.sub_lt hpos (by decide))
  medianOfThreeVal a b c

/-- The median-of-three pivot always belongs to the input array. -/
theorem medianOfThree_mem (arr : List ℤ) (h : arr ≠ []) : medianOfThree arr h ∈ arr := by
  unfold medianOfThree
  rcases medianOfThreeVal_mem _ _ _ with hm | hm | hm <;> rw [hm] <;> exact List.getElem_mem _

private theorem filter_lt_length_lt {arr : List ℤ} {p : ℤ} (hp : p ∈ arr) :
    (arr.filter (fun x ↦ decide (x < p))).length < arr.length := by
  refine List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simp⟩

private theorem filter_gt_length_lt {arr : List ℤ} {p : ℤ} (hp : p ∈ arr) :
    (arr.filter (fun x ↦ decide (p < x))).length < arr.length := by
  refine List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simp⟩

private theorem unattach_filter_attach_eq (arr : List ℤ) (q : ℤ → Bool) :
    (arr.attach.filter (fun x ↦ q x.1)).unattach = arr.filter q := by
  have h : (fun x : { y // y ∈ arr } ↦ q x.1) = q ∘ Subtype.val := rfl
  rw [List.unattach, h, ← List.filter_map]
  simp

/-- Literal Listing 4 Quicksort (`[...quicksort(left), pivot, ...quicksort(right)]`), which omits
additional elements equal to `pivot` when the input contains duplicates. -/
def quicksortListing4 (arr : List ℤ) : List ℤ :=
  if h : arr.length ≤ 1 then arr
  else
    have hne : arr ≠ [] := fun hnil ↦ by simp [hnil] at h
    let pivot := medianOfThree arr hne
    let left := arr.filter (fun x ↦ decide (x < pivot))
    let right := arr.filter (fun x ↦ decide (pivot < x))
    quicksortListing4 left ++ [pivot] ++ quicksortListing4 right
termination_by arr.length
decreasing_by
  · rw [unattach_filter_attach_eq arr (fun x ↦ decide (x < medianOfThree arr hne))]
    exact filter_lt_length_lt (medianOfThree_mem arr hne)
  · rw [unattach_filter_attach_eq arr (fun x ↦ decide (medianOfThree arr hne < x))]
    exact filter_gt_length_lt (medianOfThree_mem arr hne)

/-- Formal counterexample to Listing 4 on inputs with duplicates (Section III.G.1):
on `[1, 1]`, `quicksortListing4` drops one copy of `1` and returns `[1]`, violating the
permutation sorting criterion. -/
theorem quicksortListing4_not_perm_counterexample :
    quicksortListing4 [1, 1] = [1] ∧ ¬ (quicksortListing4 [1, 1]).Perm [1, 1] := by
  have heval : quicksortListing4 [1, 1] = [1] := by
    rw [quicksortListing4]
    simp [medianOfThree, medianOfThreeVal, quicksortListing4]
  refine ⟨heval, ?_⟩
  rw [heval]
  intro hperm
  have hlen := hperm.length_eq
  simp at hlen

private theorem perm_three_way_partition (arr : List ℤ) (p : ℤ) :
    (arr.filter (fun x ↦ decide (x < p)) ++
      arr.filter (fun x ↦ decide (x = p)) ++
      arr.filter (fun x ↦ decide (p < x))).Perm arr := by
  induction arr with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons]
    rcases lt_trichotomy a p with hlt | rfl | hgt
    · have hne : ¬ a = p := ne_of_lt hlt
      have hng : ¬ p < a := not_lt.mpr (le_of_lt hlt)
      simp only [decide_eq_true hlt, decide_eq_false hne, decide_eq_false hng,
        Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons a ih
    · have hnl : ¬ a < a := lt_irrefl a
      simp only [decide_eq_false hnl, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [List.append_assoc]
      exact List.perm_middle.trans (List.Perm.cons a (by simpa [List.append_assoc] using ih))
    · have hnl : ¬ a < p := not_lt.mpr (le_of_lt hgt)
      have hne : ¬ a = p := ne_of_gt hgt
      simp only [decide_eq_false hnl, decide_eq_false hne, decide_eq_true hgt,
        Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (List.Perm.cons a ih)

/-- On duplicate-free arrays (`arr.Nodup`), literal Listing 4 Quicksort is a valid sorting
algorithm (both permutation-preserving and nondecreasingly sorted). -/
theorem quicksortListing4_correct_of_nodup (arr : List ℤ) (hnd : arr.Nodup) :
    (quicksortListing4 arr).Perm arr ∧ (quicksortListing4 arr).SortedLE := by
  induction hlen : arr.length using Nat.strong_induction_on generalizing arr with
  | ind n ih =>
    rw [quicksortListing4]
    by_cases h1 : arr.length ≤ 1
    · simp only [h1, ↓reduceDIte]
      refine ⟨.refl _, ?_⟩
      cases arr with
      | nil => exact List.sortedLE_nil
      | cons a tl =>
        cases tl with
        | nil => exact List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _)
        | cons b tl' => simp at h1
    · simp only [h1, ↓reduceDIte]
      have hne : arr ≠ [] := fun hnil ↦ by simp [hnil] at h1
      let pivot := medianOfThree arr hne
      have hpiv : pivot ∈ arr := medianOfThree_mem arr hne
      let left := arr.filter (fun x ↦ decide (x < pivot))
      let right := arr.filter (fun x ↦ decide (pivot < x))
      have hlt_l : left.length < n := hlen ▸ filter_lt_length_lt hpiv
      have hlt_r : right.length < n := hlen ▸ filter_gt_length_lt hpiv
      have ih_l := ih left.length hlt_l left (hnd.filter _) rfl
      have ih_r := ih right.length hlt_r right (hnd.filter _) rfl
      have hmid_eq : arr.filter (fun x ↦ decide (x = pivot)) = [pivot] := by
        have hcnt : (arr.filter (fun x ↦ decide (x = pivot))).length = 1 := by
          have hc : arr.count pivot = 1 := List.count_eq_one_of_mem hnd hpiv
          rw [List.count_eq_length_filter] at hc
          have hpred : (fun x : ℤ ↦ x == pivot) = (fun x : ℤ ↦ decide (x = pivot)) := by
            funext x
            by_cases hx : x = pivot <;> simp [hx]
          rw [← hpred]
          exact hc
        rcases List.length_eq_one_iff.mp hcnt with ⟨y, hy⟩
        have hy_mem : y ∈ arr.filter (fun x ↦ decide (x = pivot)) := by simp [hy]
        have hy_eq : y = pivot := by simpa using (List.mem_filter.mp hy_mem).2
        simpa [hy_eq] using hy
      have hperm : (quicksortListing4 left ++ [pivot] ++ quicksortListing4 right).Perm arr := by
        have hpart := perm_three_way_partition arr pivot
        rw [hmid_eq] at hpart
        exact ((ih_l.1.append (.refl [pivot])).append ih_r.1).trans hpart
      refine ⟨hperm, ?_⟩
      rw [List.sortedLE_append, List.sortedLE_append]
      refine ⟨⟨ih_l.2, List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _),
        fun a ha b hb ↦ ?_⟩, ih_r.2, fun a ha b hb ↦ ?_⟩
      · have ha' := (List.mem_filter.mp (ih_l.1.mem_iff.mp ha)).2
        simp only [decide_eq_true_eq, List.mem_singleton] at ha' hb
        omega
      · have hb' := (List.mem_filter.mp (ih_r.1.mem_iff.mp hb)).2
        simp only [decide_eq_true_eq] at hb'
        rcases List.mem_append.mp ha with hal | ham
        · have hal' := (List.mem_filter.mp (ih_l.1.mem_iff.mp hal)).2
          simp only [decide_eq_true_eq] at hal'
          omega
        · simp only [List.mem_singleton] at ham
          omega

/-- Repaired 3-way median-of-three Quicksort (Dutch National Flag partition): keeps all elements
equal to `pivot` in `mid`, restoring full sorting correctness on arbitrary integer arrays with
duplicates (Section III.G.1, Listing 4 repair). -/
def quicksort (arr : List ℤ) : List ℤ :=
  if h : arr.length ≤ 1 then arr
  else
    have hne : arr ≠ [] := fun hnil ↦ by simp [hnil] at h
    let pivot := medianOfThree arr hne
    let left := arr.filter (fun x ↦ decide (x < pivot))
    let mid := arr.filter (fun x ↦ decide (x = pivot))
    let right := arr.filter (fun x ↦ decide (pivot < x))
    quicksort left ++ mid ++ quicksort right
termination_by arr.length
decreasing_by
  · rw [unattach_filter_attach_eq arr (fun x ↦ decide (x < medianOfThree arr hne))]
    exact filter_lt_length_lt (medianOfThree_mem arr hne)
  · rw [unattach_filter_attach_eq arr (fun x ↦ decide (medianOfThree arr hne < x))]
    exact filter_gt_length_lt (medianOfThree_mem arr hne)

/-- Repaired 3-way median-of-three Quicksort preserves the input multiset on every `List ℤ`. -/
theorem quicksort_perm (arr : List ℤ) : (quicksort arr).Perm arr := by
  induction hlen : arr.length using Nat.strong_induction_on generalizing arr with
  | ind n ih =>
    rw [quicksort]
    by_cases h1 : arr.length ≤ 1
    · simp only [h1, ↓reduceDIte]
      exact .refl _
    · simp only [h1, ↓reduceDIte]
      have hne : arr ≠ [] := fun hnil ↦ by simp [hnil] at h1
      let pivot := medianOfThree arr hne
      have hpiv : pivot ∈ arr := medianOfThree_mem arr hne
      let left := arr.filter (fun x ↦ decide (x < pivot))
      let mid := arr.filter (fun x ↦ decide (x = pivot))
      let right := arr.filter (fun x ↦ decide (pivot < x))
      have ih_l := ih left.length (hlen ▸ filter_lt_length_lt hpiv) left rfl
      have ih_r := ih right.length (hlen ▸ filter_gt_length_lt hpiv) right rfl
      exact ((ih_l.append (.refl mid)).append ih_r).trans (perm_three_way_partition arr pivot)

/-- Repaired 3-way median-of-three Quicksort produces a nondecreasingly sorted list on every
`List ℤ`. -/
theorem quicksort_sortedLE (arr : List ℤ) : (quicksort arr).SortedLE := by
  induction hlen : arr.length using Nat.strong_induction_on generalizing arr with
  | ind n ih =>
    rw [quicksort]
    by_cases h1 : arr.length ≤ 1
    · simp only [h1, ↓reduceDIte]
      cases arr with
      | nil => exact List.sortedLE_nil
      | cons a tl =>
        cases tl with
        | nil => exact List.sortedLE_iff_pairwise.mpr (List.pairwise_singleton _ _)
        | cons b tl' => simp at h1
    · simp only [h1, ↓reduceDIte]
      have hne : arr ≠ [] := fun hnil ↦ by simp [hnil] at h1
      let pivot := medianOfThree arr hne
      have hpiv : pivot ∈ arr := medianOfThree_mem arr hne
      let left := arr.filter (fun x ↦ decide (x < pivot))
      let mid := arr.filter (fun x ↦ decide (x = pivot))
      let right := arr.filter (fun x ↦ decide (pivot < x))
      have ih_l := ih left.length (hlen ▸ filter_lt_length_lt hpiv) left rfl
      have ih_r := ih right.length (hlen ▸ filter_gt_length_lt hpiv) right rfl
      have hmid_sorted : mid.SortedLE := by
        rw [List.sortedLE_iff_pairwise]
        exact List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
          have h1' := (List.mem_filter.mp (List.getElem_mem hi)).2
          have h2' := (List.mem_filter.mp (List.getElem_mem hj)).2
          simp only [decide_eq_true_eq] at h1' h2'
          omega
      rw [List.sortedLE_append, List.sortedLE_append]
      refine ⟨⟨ih_l, hmid_sorted, fun a ha b hb ↦ ?_⟩, ih_r, fun a ha b hb ↦ ?_⟩
      · have ha' := (List.mem_filter.mp ((quicksort_perm left).mem_iff.mp ha)).2
        have hb' := (List.mem_filter.mp hb).2
        simp only [decide_eq_true_eq] at ha' hb'
        omega
      · have hb' := (List.mem_filter.mp ((quicksort_perm right).mem_iff.mp hb)).2
        simp only [decide_eq_true_eq] at hb'
        rcases List.mem_append.mp ha with hal | ham
        · have hal' := (List.mem_filter.mp ((quicksort_perm left).mem_iff.mp hal)).2
          simp only [decide_eq_true_eq] at hal'
          omega
        · have ham' := (List.mem_filter.mp ham).2
          simp only [decide_eq_true_eq] at ham'
          omega

/-- Concrete counterexample showing median-of-three pivot selection does not guarantee a
worst-case `3/4 : 1/4` partition on every input (Section III.G.1): on the 9-element distinct array
`[0, 3, 4, 5, 1, 6, 7, 8, 2]`, the median-of-three pivot is `1`, leaving `7 > 3 * 9 / 4` elements
in the right partition. -/
theorem medianOfThree_not_three_quarter_balanced :
    let arr : List ℤ := [0, 3, 4, 5, 1, 6, 7, 8, 2]
    ∃ hne : arr ≠ [],
      arr.Nodup ∧
        medianOfThree arr hne = 1 ∧
        3 * arr.length / 4 < (arr.filter (fun x ↦ decide (medianOfThree arr hne < x))).length := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [medianOfThree, medianOfThreeVal]
  · simp [medianOfThree, medianOfThreeVal]

end Papers.arxiv_2506_20677

end
