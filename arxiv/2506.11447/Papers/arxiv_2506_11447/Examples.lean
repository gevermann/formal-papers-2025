module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11447.Basic

import Papers.arxiv_2506_11447.Peeling
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Concrete Partition Examples and Table 1 Evaluations

Concrete membership examples and non-examples at `n = 10` from the introduction together with
exact counting benchmarks at `n = 8` and `n = 10` for Example 7 of
`arXiv:2506.11447v1`, formalized under standard Lean axioms.

## Main declarations

- Section 1 (`n = 10`) examples and non-examples:
  `Papers.arxiv_2506_11447.mem_uniqueLargestPartitions_ten_five_four_one`,
  `Papers.arxiv_2506_11447.mem_uniqueLargestPartitions_ten_five_three_two`,
  `Papers.arxiv_2506_11447.mem_uniqueLargestPartitions_ten_five_two_two_one`,
  `Papers.arxiv_2506_11447.notMem_uniqueLargestPartitions_ten_nine_one`,
  `Papers.arxiv_2506_11447.notMem_uniqueLargestPartitions_ten_eight_two`,
  `Papers.arxiv_2506_11447.notMem_uniqueLargestPartitions_ten_seven_three`.
- Example 7 (`n = 8` and `n = 10`) exact counting evaluations:
  `Papers.arxiv_2506_11447.uniqueLargestCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestDistinctCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestOddCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_ten`,
  `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestModSixCount_eight`,
  `Papers.arxiv_2506_11447.uniqueLargestPartitions_eight_eq`,
  `Papers.arxiv_2506_11447.uniqueLargestDistincts_eight_eq`,
  `Papers.arxiv_2506_11447.uniqueLargestOdds_eight_eq`.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- Section 1 (`n = 10` examples `5+4+1`, `5+3+2`, `5+2+2+1` and non-examples `9+1`, `8+2`, `7+3`).
- `\label{table1}` (Example 7, `n = 8` evaluations `\rho(8) = 4`, `\rho_d(8) = 1`,
  `\rho_o(8) = 2`, `\rho_{od}(8) = 1`, exact listed partition sets, and `\rho_{od}(10) = 0`).

## Formalization Notes

- In `\label{table1}`, the fourth row prints `\rho_{od}(10) = 2` alongside the partition `4+3+1`
  for `n = 8`; in fact `\rho_{od}(8) = 1` (`uniqueLargestOddDistinctCount_eight`) and
  `\rho_{od}(10) = 0` (`uniqueLargestOddDistinctCount_ten`).
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition PaperLib.Nat.Partition
open scoped Finset

private theorem mem_uniqueLargestPartitions_of_parts {n m : ℕ} (hm : 0 < m)
    (p : n.Partition) (l : Multiset ℕ) (hparts : p.parts = l)
    (hmem : m ∈ l) (hle : ∀ a ∈ l, a ≤ m) (hcnt : l.count m = 1) (hn : n = 2 * m) :
    p ∈ uniqueLargestPartitions n := by
  have hmax : p.largestPart = m :=
    (largestPart_eq_iff hm).mpr ⟨hparts ▸ hmem, by simpa [hparts] using hle⟩
  rw [mem_uniqueLargestPartitions, isUniqueLargestSum_iff_two_mul, hmax, hparts]
  exact ⟨hcnt, hn⟩

private theorem notMem_uniqueLargestPartitions_of_max {n m : ℕ} (hm : 0 < m)
    (p : n.Partition) (l : Multiset ℕ) (hparts : p.parts = l)
    (hmem : m ∈ l) (hle : ∀ a ∈ l, a ≤ m) (hne : n ≠ 2 * m) :
    p ∉ uniqueLargestPartitions n := by
  intro hp
  have hmax : p.largestPart = m :=
    (largestPart_eq_iff hm).mpr ⟨hparts ▸ hmem, by simpa [hparts] using hle⟩
  obtain ⟨_, hn⟩ := isUniqueLargestSum_iff_two_mul.mp (mem_uniqueLargestPartitions.mp hp)
  exact hne (hmax ▸ hn)

/-- Concrete example at `n = 10`: `5 + 4 + 1` belongs to `\Lambda(10)`. -/
theorem mem_uniqueLargestPartitions_ten_five_four_one :
    ofSums 10 {5, 4, 1} rfl ∈ uniqueLargestPartitions 10 := by
  refine mem_uniqueLargestPartitions_of_parts (m := 5) (by omega) _ {5, 4, 1}
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete example at `n = 10`: `5 + 3 + 2` belongs to `\Lambda(10)`. -/
theorem mem_uniqueLargestPartitions_ten_five_three_two :
    ofSums 10 {5, 3, 2} rfl ∈ uniqueLargestPartitions 10 := by
  refine mem_uniqueLargestPartitions_of_parts (m := 5) (by omega) _ {5, 3, 2}
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete example at `n = 10`: `5 + 2 + 2 + 1` belongs to `\Lambda(10)`. -/
theorem mem_uniqueLargestPartitions_ten_five_two_two_one :
    ofSums 10 {5, 2, 2, 1} rfl ∈ uniqueLargestPartitions 10 := by
  refine mem_uniqueLargestPartitions_of_parts (m := 5) (by omega) _ {5, 2, 2, 1}
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete non-example at `n = 10`: `9 + 1` does not belong to `\Lambda(10)`. -/
theorem notMem_uniqueLargestPartitions_ten_nine_one :
    ofSums 10 {9, 1} rfl ∉ uniqueLargestPartitions 10 := by
  refine notMem_uniqueLargestPartitions_of_max (m := 9) (by omega) _ {9, 1}
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete non-example at `n = 10`: `8 + 2` does not belong to `\Lambda(10)`. -/
theorem notMem_uniqueLargestPartitions_ten_eight_two :
    ofSums 10 {8, 2} rfl ∉ uniqueLargestPartitions 10 := by
  refine notMem_uniqueLargestPartitions_of_max (m := 8) (by omega) _ {8, 2}
    (by decide) (by decide) (by decide) (by decide)

/-- Concrete non-example at `n = 10`: `7 + 3` does not belong to `\Lambda(10)`. -/
theorem notMem_uniqueLargestPartitions_ten_seven_three :
    ofSums 10 {7, 3} rfl ∉ uniqueLargestPartitions 10 := by
  refine notMem_uniqueLargestPartitions_of_max (m := 7) (by omega) _ {7, 3}
    (by decide) (by decide) (by decide) (by decide)

private theorem sort_ofSums_eq {n : ℕ} (l : List ℕ) (hl : l.sum = n)
    (hpos : ∀ a ∈ l, a ≠ 0) (hsort : l.Pairwise (· ≥ ·)) :
    (ofSums n (l : Multiset ℕ) (by simpa using hl)).parts.sort (· ≥ ·) = l := by
  have hparts : (ofSums n (l : Multiset ℕ) (by simpa using hl)).parts = (l : Multiset ℕ) := by
    simp only [ofSums_parts]
    exact Multiset.filter_eq_self.mpr fun a ha ↦ hpos a ha
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self (r := (· ≥ ·)) hsort

private def pFour4 : (4 : ℕ).Partition := ofSums 4 (↑([4] : List ℕ)) rfl
private def pFour31 : (4 : ℕ).Partition := ofSums 4 (↑([3, 1] : List ℕ)) rfl
private def pFour22 : (4 : ℕ).Partition := ofSums 4 (↑([2, 2] : List ℕ)) rfl
private def pFour211 : (4 : ℕ).Partition := ofSums 4 (↑([2, 1, 1] : List ℕ)) rfl
private def pFour1111 : (4 : ℕ).Partition := ofSums 4 (↑([1, 1, 1, 1] : List ℕ)) rfl

private theorem pFour_sort_eq (μ : (4 : ℕ).Partition) :
    μ = pFour4 ∨ μ = pFour31 ∨ μ = pFour22 ∨ μ = pFour211 ∨ μ = pFour1111 := by
  rcases sort_parts_four μ with h | h | h | h | h
  · left; exact sort_parts_injective (h.trans (sort_ofSums_eq [4] rfl (by decide) (by decide)).symm)
  · right; left
    exact sort_parts_injective (h.trans (sort_ofSums_eq [3, 1] rfl (by decide) (by decide)).symm)
  · right; right; left
    exact sort_parts_injective (h.trans (sort_ofSums_eq [2, 2] rfl (by decide) (by decide)).symm)
  · right; right; right; left
    exact sort_parts_injective
      (h.trans (sort_ofSums_eq [2, 1, 1] rfl (by decide) (by decide)).symm)
  · right; right; right; right
    exact sort_parts_injective
      (h.trans (sort_ofSums_eq [1, 1, 1, 1] rfl (by decide) (by decide)).symm)

private theorem ne_of_parts_ne {n : ℕ} {p q : n.Partition} (h : p.parts ≠ q.parts) : p ≠ q :=
  fun hpq ↦ h (congrArg Nat.Partition.parts hpq)

private theorem card_partition_four : Fintype.card (4 : ℕ).Partition = 5 := by
  have huniv :
      (Finset.univ : Finset (4 : ℕ).Partition) =
        {pFour4, pFour31, pFour22, pFour211, pFour1111} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact pFour_sort_eq μ
  change #(Finset.univ : Finset (4 : ℕ).Partition) = 5
  rw [huniv]
  have h12 : pFour4 ≠ pFour31 := ne_of_parts_ne (by decide)
  have h13 : pFour4 ≠ pFour22 := ne_of_parts_ne (by decide)
  have h14 : pFour4 ≠ pFour211 := ne_of_parts_ne (by decide)
  have h15 : pFour4 ≠ pFour1111 := ne_of_parts_ne (by decide)
  have h23 : pFour31 ≠ pFour22 := ne_of_parts_ne (by decide)
  have h24 : pFour31 ≠ pFour211 := ne_of_parts_ne (by decide)
  have h25 : pFour31 ≠ pFour1111 := ne_of_parts_ne (by decide)
  have h34 : pFour22 ≠ pFour211 := ne_of_parts_ne (by decide)
  have h35 : pFour22 ≠ pFour1111 := ne_of_parts_ne (by decide)
  have h45 : pFour211 ≠ pFour1111 := ne_of_parts_ne (by decide)
  have h1 : pFour4 ∉ ({pFour31, pFour22, pFour211, pFour1111} : Finset _) := by
    simp [h12, h13, h14, h15]
  have h2 : pFour31 ∉ ({pFour22, pFour211, pFour1111} : Finset _) := by
    simp [h23, h24, h25]
  have h3 : pFour22 ∉ ({pFour211, pFour1111} : Finset _) := by
    simp [h34, h35]
  have h4 : pFour211 ∉ ({pFour1111} : Finset _) := by
    simp [h45]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4, Finset.card_singleton]

private theorem card_four_singleton (S : Finset (4 : ℕ).Partition) (q : (4 : ℕ).Partition)
    (hS : S = {q}) : #S = 1 := by
  rw [hS, Finset.card_singleton]

private theorem card_four_pair (S : Finset (4 : ℕ).Partition) (q₁ q₂ : (4 : ℕ).Partition)
    (hS : S = {q₁, q₂}) (hne : q₁ ≠ q₂) : #S = 2 := by
  rw [hS, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne), Finset.card_singleton]

private theorem card_distincts_four : #(distincts 4) = 2 := by
  refine card_four_pair (distincts 4) pFour4 pFour31 ?_ (ne_of_parts_ne (by decide))
  ext μ
  rcases pFour_sort_eq μ with rfl | rfl | rfl | rfl | rfl <;>
    simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
  · exact iff_of_true (by decide) (Or.inl trivial)
  · exact iff_of_true (by decide) (Or.inr trivial)
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)

private theorem card_odds_four : #(odds 4) = 2 := by
  refine card_four_pair (odds 4) pFour31 pFour1111 ?_ (ne_of_parts_ne (by decide))
  ext μ
  rcases pFour_sort_eq μ with rfl | rfl | rfl | rfl | rfl <;>
    simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)
  · exact iff_of_true (by decide) (Or.inl trivial)
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)
  · exact iff_of_false (by decide)
      (not_or.mpr ⟨ne_of_parts_ne (by decide), ne_of_parts_ne (by decide)⟩)
  · exact iff_of_true (by decide) (Or.inr trivial)

private theorem card_oddDistincts_four : #(oddDistincts 4) = 1 := by
  refine card_four_singleton (oddDistincts 4) pFour31 ?_
  ext μ
  rcases pFour_sort_eq μ with rfl | rfl | rfl | rfl | rfl <;>
    simp only [oddDistincts, Finset.mem_inter, odds, restricted, distincts, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
  · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
  · exact iff_of_true (by decide) trivial
  · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
  · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
  · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))

private theorem notMem_oddDistincts_five_of_sort {μ : (5 : ℕ).Partition} {l : List ℕ}
    (hl : l.sum = 5) (hpos : ∀ a ∈ l, a ≠ 0) (hsort : l.Pairwise (· ≥ ·))
    (hμ : μ.parts.sort (· ≥ ·) = l) (hnot : ¬ ((∀ i ∈ (l : Multiset ℕ), ¬ Even i) ∧ l.Nodup))
    (hne : (l : Multiset ℕ) ≠ {5}) :
    μ ∈ oddDistincts 5 ↔ μ ∈ ({indiscrete 5} : Finset (5 : ℕ).Partition) := by
  have heq : μ = ofSums 5 (l : Multiset ℕ) (by simpa using hl) :=
    sort_parts_injective (hμ.trans (sort_ofSums_eq l hl hpos hsort).symm)
  subst heq
  have hparts : (ofSums 5 (l : Multiset ℕ) (by simpa using hl)).parts = (l : Multiset ℕ) := by
    simp only [ofSums_parts]
    exact Multiset.filter_eq_self.mpr fun a ha ↦ hpos a ha
  simp only [oddDistincts, Finset.mem_inter, odds, restricted, distincts, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, hparts]
  refine iff_of_false (by simpa using hnot) ?_
  exact ne_of_parts_ne (by rw [hparts, indiscrete_parts (by omega)]; exact hne)

private theorem card_oddDistincts_five : #(oddDistincts 5) = 1 := by
  have hset : oddDistincts 5 = {indiscrete 5} := by
    ext μ
    rcases sort_parts_five μ with h | h | h | h | h | h | h
    · have hμ : μ = indiscrete 5 :=
        sort_parts_injective (h.trans (sort_ofSums_eq [5] rfl (by decide) (by decide)).symm)
      subst hμ
      simp only [oddDistincts, Finset.mem_inter, odds, restricted, distincts, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      have hmem5 : ((∀ i ∈ (indiscrete 5).parts, ¬ Even i) ∧ (indiscrete 5).parts.Nodup) := by
        rw [indiscrete_parts (by omega)]
        exact ⟨fun i hi ↦ by rw [Multiset.mem_singleton.mp hi]; decide, Multiset.nodup_singleton 5⟩
      exact iff_of_true hmem5 trivial
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
    · exact notMem_oddDistincts_five_of_sort rfl (by decide) (by decide) h (by decide) (by decide)
  rw [hset, Finset.card_singleton]

/-- Concrete benchmark at `n = 8`: `uniqueLargestCount 8 = 4` (`\rho(8) = 4`). -/
theorem uniqueLargestCount_eight : uniqueLargestCount 8 = 4 := by
  change uniqueLargestCount (2 * 4) = 4
  rw [uniqueLargestCount_two_mul 4, card_partition_four]

/-- Concrete benchmark at `n = 8`: `uniqueLargestDistinctCount 8 = 1` (`\rho_d(8) = 1`). -/
theorem uniqueLargestDistinctCount_eight : uniqueLargestDistinctCount 8 = 1 := by
  change uniqueLargestDistinctCount (2 * 4) = 1
  rw [uniqueLargestDistinctCount_two_mul 4, card_distincts_four]

/-- Concrete benchmark at `n = 8`: `uniqueLargestOddCount 8 = 2` (`\rho_o(8) = 2`). -/
theorem uniqueLargestOddCount_eight : uniqueLargestOddCount 8 = 2 := by
  change uniqueLargestOddCount (2 * 4) = 2
  rw [uniqueLargestOddCount_two_mul 4, ite_eq_right (by decide), card_odds_four]

/-- Concrete benchmark at `n = 8`: `uniqueLargestOddDistinctCount 8 = 1` (`\rho_{od}(8) = 1`). -/
theorem uniqueLargestOddDistinctCount_eight : uniqueLargestOddDistinctCount 8 = 1 := by
  change uniqueLargestOddDistinctCount (2 * 4) = 1
  rw [uniqueLargestOddDistinctCount_two_mul 4, ite_eq_right (by decide), card_oddDistincts_four]

/-- Concrete benchmark at `n = 10`: `uniqueLargestOddDistinctCount 10 = 0` (`\rho_{od}(10) = 0`). -/
theorem uniqueLargestOddDistinctCount_ten : uniqueLargestOddDistinctCount 10 = 0 := by
  change uniqueLargestOddDistinctCount (2 * 5) = 0
  rw [uniqueLargestOddDistinctCount_two_mul 5, ite_eq_left (Or.inr (by decide)),
    card_oddDistincts_five]

/-- Concrete check at `n = 8`: `uniqueLargestModThreeDistinctCount 8 = 0` (`\rho_3(8) = 0`). -/
theorem uniqueLargestModThreeDistinctCount_eight : uniqueLargestModThreeDistinctCount 8 = 0 := by
  change uniqueLargestModThreeDistinctCount (2 * 4) = 0
  have hmod3 : #(modThreeDistincts 4) = 1 := by
    refine card_four_singleton (modThreeDistincts 4) pFour4 ?_
    ext μ
    rcases pFour_sort_eq μ with rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_modThreeDistincts, Finset.mem_singleton]
    · exact iff_of_true (by decide) trivial
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
  rw [uniqueLargestModThreeDistinctCount_two_mul 4, ite_eq_left (Or.inr (by decide)), hmod3]

/-- Concrete check at `n = 8`: `uniqueLargestModSixCount 8 = 1` (`\rho_6(8) = 1`). -/
theorem uniqueLargestModSixCount_eight : uniqueLargestModSixCount 8 = 1 := by
  change uniqueLargestModSixCount (2 * 4) = 1
  have hmod6 : #(modSixOneOrFive 4) = 1 := by
    refine card_four_singleton (modSixOneOrFive 4) pFour1111 ?_
    ext μ
    rcases pFour_sort_eq μ with rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_modSixOneOrFive, isModSixOneOrFive_iff, Finset.mem_singleton]
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_false (by decide) (ne_of_parts_ne (by decide))
    · exact iff_of_true (by decide) trivial
  rw [uniqueLargestModSixCount_two_mul 4, ite_eq_right (by decide), hmod6]

private theorem mem_uniqueLargestOdds_of_parts {n m : ℕ} (hm : 0 < m)
    (p : n.Partition) (l : Multiset ℕ) (hparts : p.parts = l)
    (hmem : m ∈ l) (hle : ∀ a ∈ l, a ≤ m) (hcnt : l.count m = 1) (hn : n = 2 * m)
    (hodd : ∀ x ∈ l.erase m, ¬ Even x) :
    p ∈ uniqueLargestOdds n := by
  have hp := mem_uniqueLargestPartitions_of_parts hm p l hparts hmem hle hcnt hn
  have hmax : p.largestPart = m :=
    (largestPart_eq_iff hm).mpr ⟨hparts ▸ hmem, by simpa [hparts] using hle⟩
  rw [mem_uniqueLargestOdds]
  refine ⟨mem_uniqueLargestPartitions.mp hp, ?_⟩
  simpa [hparts, hmax] using hodd

/-- Table 1 (Row 1) exact set characterization at `n = 8`:
`\Lambda(8) = {4 + 3 + 1, 4 + 2 + 2, 4 + 2 + 1 + 1, 4 + 1 + 1 + 1 + 1}`. -/
theorem uniqueLargestPartitions_eight_eq :
    uniqueLargestPartitions 8 =
      {ofSums 8 {4, 3, 1} rfl, ofSums 8 {4, 2, 2} rfl,
        ofSums 8 {4, 2, 1, 1} rfl, ofSums 8 {4, 1, 1, 1, 1} rfl} := by
  let p1 : (8 : ℕ).Partition := ofSums 8 {4, 3, 1} rfl
  let p2 : (8 : ℕ).Partition := ofSums 8 {4, 2, 2} rfl
  let p3 : (8 : ℕ).Partition := ofSums 8 {4, 2, 1, 1} rfl
  let p4 : (8 : ℕ).Partition := ofSums 8 {4, 1, 1, 1, 1} rfl
  have hp1 : p1 ∈ uniqueLargestPartitions 8 :=
    mem_uniqueLargestPartitions_of_parts (m := 4) (by omega) p1 {4, 3, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp2 : p2 ∈ uniqueLargestPartitions 8 :=
    mem_uniqueLargestPartitions_of_parts (m := 4) (by omega) p2 {4, 2, 2}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp3 : p3 ∈ uniqueLargestPartitions 8 :=
    mem_uniqueLargestPartitions_of_parts (m := 4) (by omega) p3 {4, 2, 1, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp4 : p4 ∈ uniqueLargestPartitions 8 :=
    mem_uniqueLargestPartitions_of_parts (m := 4) (by omega) p4 {4, 1, 1, 1, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : ({p1, p2, p3, p4} : Finset (8 : ℕ).Partition) ⊆ uniqueLargestPartitions 8 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have h12 : p1 ≠ p2 := ne_of_parts_ne (by decide)
  have h13 : p1 ≠ p3 := ne_of_parts_ne (by decide)
  have h14 : p1 ≠ p4 := ne_of_parts_ne (by decide)
  have h23 : p2 ≠ p3 := ne_of_parts_ne (by decide)
  have h24 : p2 ≠ p4 := ne_of_parts_ne (by decide)
  have h34 : p3 ≠ p4 := ne_of_parts_ne (by decide)
  have hcard_lhs : #(uniqueLargestPartitions 8) ≤ #({p1, p2, p3, p4} : Finset _) := by
    rw [← uniqueLargestCount_def, uniqueLargestCount_eight,
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub hcard_lhs).symm

/-- Table 1 (Row 2) exact set characterization at `n = 8`:
`\Lambda_d(8) = {4 + 3 + 1}`. -/
theorem uniqueLargestDistincts_eight_eq :
    uniqueLargestDistincts 8 = {ofSums 8 {4, 3, 1} rfl} := by
  let p1 : (8 : ℕ).Partition := ofSums 8 {4, 3, 1} rfl
  have hparts : p1.parts = {4, 3, 1} := by decide
  have hmax : p1.largestPart = 4 :=
    (largestPart_eq_iff (by omega)).mpr ⟨by rw [hparts]; decide, by rw [hparts]; decide⟩
  have hp1_base : p1 ∈ uniqueLargestPartitions 8 :=
    mem_uniqueLargestPartitions_of_parts (m := 4) (by omega) p1 {4, 3, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnodup : (p1.parts.erase p1.largestPart).Nodup := by
    rw [hparts, hmax]
    decide
  have hmem : p1 ∈ uniqueLargestDistincts 8 :=
    mem_uniqueLargestDistincts.mpr ⟨mem_uniqueLargestPartitions.mp hp1_base, hnodup⟩
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨hmem, fun p hp ↦ ?_⟩
  have hcard1 : #(uniqueLargestDistincts 8) = 1 := by
    rw [← uniqueLargestDistinctCount_def, uniqueLargestDistinctCount_eight]
  exact Finset.card_le_one.mp hcard1.le p hp p1 hmem

/-- Table 1 (Row 3) exact set characterization at `n = 8`:
`\Lambda_o(8) = {4 + 3 + 1, 4 + 1 + 1 + 1 + 1}`. -/
theorem uniqueLargestOdds_eight_eq :
    uniqueLargestOdds 8 = {ofSums 8 {4, 3, 1} rfl, ofSums 8 {4, 1, 1, 1, 1} rfl} := by
  let p1 : (8 : ℕ).Partition := ofSums 8 {4, 3, 1} rfl
  let p4 : (8 : ℕ).Partition := ofSums 8 {4, 1, 1, 1, 1} rfl
  have hp1 : p1 ∈ uniqueLargestOdds 8 :=
    mem_uniqueLargestOdds_of_parts (m := 4) (by omega) p1 {4, 3, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp4 : p4 ∈ uniqueLargestOdds 8 :=
    mem_uniqueLargestOdds_of_parts (m := 4) (by omega) p4 {4, 1, 1, 1, 1}
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsub : ({p1, p4} : Finset (8 : ℕ).Partition) ⊆ uniqueLargestOdds 8 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have h14 : p1 ≠ p4 := ne_of_parts_ne (by decide)
  have hcard_lhs : #(uniqueLargestOdds 8) ≤ #({p1, p4} : Finset _) := by
    rw [← uniqueLargestOddCount_def, uniqueLargestOddCount_eight,
      Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr h14), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub hcard_lhs).symm

end Papers.arxiv_2506_11447
