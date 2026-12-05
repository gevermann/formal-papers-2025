module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Disjoint Pairings, Complement Label Sets, and Consecutive Subset Sums

This module develops the combinatorial subset-sum and interval-partitioning machinery in Lean with
standard axioms for constructing antimagic edge labelings of disjoint unions of double stars and
three-vertex paths (`arXiv:2503.15296v1`).

Given an upper edge-label bound `k : ℕ`, we construct `pairCount k = ⌊(2k + 1) / 5⌋` pairwise
disjoint two-element subsets `{alphaLabel k i, betaLabel k i}` of `Finset.Icc 1 k` whose sums hit
`k + 1, k + 2, …, k + pairCount k`, compute the exact image and complement sets when `k = m + 2c`
and `2m + 2 ≤ c ≤ 2m + 6`, and formalize extremal `n`-element subsets (`minSubset`, `maxSubset`,
`minSubsetInt`, `maxSubsetInt`) together with the existence criterion for `(s, t)`-subsets of
natural-number and integer intervals.

## Main declarations

* `Papers.arxiv_2503_15296.pairCount`: number of disjoint label pairs `⌊(2k + 1) / 5⌋`.
* `Papers.arxiv_2503_15296.alphaLabel`, `Papers.arxiv_2503_15296.betaLabel`,
  `Papers.arxiv_2503_15296.pairFinset`: explicit lower and upper elements and two-element
  subsets for `1 ≤ i ≤ pairCount k`.
* `Papers.arxiv_2503_15296.exists_disjoint_pairs_sum_eq`: existence of `pairCount k` disjoint
  pairs in `[1, k]` summing to `k + 1, …, k + pairCount k`.
* `Papers.arxiv_2503_15296.usedPairsUnion`, `Papers.arxiv_2503_15296.unusedLabels`: union of
  the first `n` label pairs and its complement in `Finset.Icc 1 k`, together with closed forms for
  `c = 2m + 2, …, 2m + 6`.
* `Papers.arxiv_2503_15296.IsSTSet`: predicate that a finite set of natural numbers has
  cardinality `s` and sum `t`.
* `Papers.arxiv_2503_15296.minSubset`, `Papers.arxiv_2503_15296.maxSubset`: subsets consisting
  of the smallest or largest `n` elements of a finite set of natural numbers.
* `Papers.arxiv_2503_15296.exists_isSTSet_subset_Icc`: intermediate-sum existence theorem for
  `(s, t)`-subsets of discrete natural-number intervals `Finset.Icc u v`.
* `Papers.arxiv_2503_15296.minSubsetInt`, `Papers.arxiv_2503_15296.maxSubsetInt`: subsets
  consisting of the smallest or largest `n` elements of a finite set of integers.
* `Papers.arxiv_2503_15296.exists_subset_Icc_int_card_sum`: intermediate-sum existence theorem
  for `(s, t)`-subsets of consecutive integer intervals `Finset.Icc u v` (`u v : ℤ`).

## Source correspondence

* Lemma 6 and its proof observations: `pairCount`, `alphaLabel`, `betaLabel`,
  `alphaLabel_add_betaLabel`, `alphaLabel_half_eq`, `le_alphaLabel`, `image_betaLabel`,
  `pairwiseDisjoint_pairFinset`, `exists_disjoint_pairs_sum_eq`.
* Inequality (7) and Equation (8):
  `c_le_pairCount_of_le_two_mul_add_one`, `pairCount_eq_sub_one_of_mem_Icc`.
* Section 3 residual label sets `X = [1, k] \ ⋃_{i=1}^{c-1} {α_i, β_i}` for `2m + 2 ≤ c ≤ 2m + 6`:
  `unusedLabels_two_mul_add_two`, `unusedLabels_two_mul_add_three`,
  `unusedLabels_two_mul_add_four`, `unusedLabels_two_mul_add_five`,
  `unusedLabels_two_mul_add_six`.
* Section 3 `(s, t)`-set notation and Lemma 7: `IsSTSet`, `minSubset`,
  `maxSubset`, `sum_Icc`, `sum_minSubset_Icc`, `sum_maxSubset_Icc`, `exists_isSTSet_subset_Icc`,
  `minSubsetInt`, `maxSubsetInt`, `exists_subset_Icc_int_card_sum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### Disjoint label pairings in `[1, k]` -/

/-- The maximum number `⌊(2k + 1) / 5⌋` of pairwise disjoint two-element subsets of `[1, k]`
with consecutive sums `k + 1, …, k + p`. -/
def pairCount (k : ℕ) : ℕ :=
  (2 * k + 1) / 5

/-- Unfolding equation for `pairCount`. -/
theorem pairCount_def (k : ℕ) : pairCount k = (2 * k + 1) / 5 := by
  rfl

/-- The smaller element `α_i` of the `i`-th label pair in `[1, k]`. -/
def alphaLabel (k i : ℕ) : ℕ :=
  let p := pairCount k
  if i ≤ p / 2 then p - i else 2 * p + (if Even p then 1 else 0) - i

/-- Unfolding equation for `alphaLabel`. -/
theorem alphaLabel_def (k i : ℕ) :
    alphaLabel k i =
      let p := pairCount k
      if i ≤ p / 2 then p - i else 2 * p + (if Even p then 1 else 0) - i := by
  rfl

/-- The larger element `β_i` of the `i`-th label pair in `[1, k]`. -/
def betaLabel (k i : ℕ) : ℕ :=
  let p := pairCount k
  if i ≤ p / 2 then k - p + 2 * i else k - 2 * p - (if Even p then 1 else 0) + 2 * i

/-- Unfolding equation for `betaLabel`. -/
theorem betaLabel_def (k i : ℕ) :
    betaLabel k i =
      let p := pairCount k
      if i ≤ p / 2 then k - p + 2 * i else k - 2 * p - (if Even p then 1 else 0) + 2 * i := by
  rfl

/-- The two-element label pair `{α_i, β_i}` associated with index `i`. -/
def pairFinset (k i : ℕ) : Finset ℕ :=
  {alphaLabel k i, betaLabel k i}

/-- Unfolding equation for `pairFinset`. -/
theorem pairFinset_def (k i : ℕ) : pairFinset k i = {alphaLabel k i, betaLabel k i} := by
  rfl

private lemma even_iff_two_mul_div_two (n : ℕ) : Even n ↔ 2 * (n / 2) = n := by
  constructor
  · rintro ⟨q, rfl⟩
    omega
  · intro h
    exact ⟨n / 2, by omega⟩

private lemma parity_indicator_eq (n : ℕ) :
    (if Even n then 1 else 0) = if 2 * (n / 2) = n then 1 else 0 := by
  by_cases h : Even n
  · rw [ite_eq_left h, ite_eq_left ((even_iff_two_mul_div_two n).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((even_iff_two_mul_div_two n).mpr h'))]

private lemma alphaLabel_eq_arith (k i : ℕ) :
    alphaLabel k i =
      if i ≤ pairCount k / 2 then pairCount k - i
      else 2 * pairCount k + (if 2 * (pairCount k / 2) = pairCount k then 1 else 0) - i := by
  dsimp [alphaLabel]
  rw [parity_indicator_eq]

private lemma betaLabel_eq_arith (k i : ℕ) :
    betaLabel k i =
      if i ≤ pairCount k / 2 then k - pairCount k + 2 * i
      else k - 2 * pairCount k -
        (if 2 * (pairCount k / 2) = pairCount k then 1 else 0) + 2 * i := by
  dsimp [betaLabel]
  rw [parity_indicator_eq]

private lemma five_mul_pairCount_le (k : ℕ) : 5 * pairCount k ≤ 2 * k + 1 := by
  dsimp [pairCount]
  omega

private lemma two_mul_k_le_five_mul_pairCount (k : ℕ) : 2 * k ≤ 5 * pairCount k + 3 := by
  dsimp [pairCount]
  omega

/-- For `1 ≤ i ≤ pairCount k`, the `i`-th label pair sums to `k + i`. -/
theorem alphaLabel_add_betaLabel {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    alphaLabel k i + betaLabel k i = k + i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  rw [alphaLabel_eq_arith, betaLabel_eq_arith]
  split_ifs <;> omega

/-- Every `alphaLabel k i` with `1 ≤ i ≤ pairCount k` lies in `[1, k - pairCount k]`. -/
theorem alphaLabel_le_sub_pairCount {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    alphaLabel k i ≤ k - pairCount k := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  rw [alphaLabel_eq_arith]
  split_ifs <;> omega

/-- Every `betaLabel k j` with `1 ≤ j ≤ pairCount k` is at least `k - pairCount k + 1`. -/
theorem sub_pairCount_add_one_le_betaLabel {k j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ pairCount k) :
    k - pairCount k + 1 ≤ betaLabel k j := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  rw [betaLabel_eq_arith]
  split_ifs <;> omega

/-- Every `alphaLabel k i` is strictly smaller than every `betaLabel k j` for indices in
`[1, pairCount k]`. -/
theorem alphaLabel_lt_betaLabel_of_mem {k i j : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k)
    (hj1 : 1 ≤ j) (hjp : j ≤ pairCount k) :
    alphaLabel k i < betaLabel k j := by
  have h1 := alphaLabel_le_sub_pairCount hi1 hip
  have h2 := sub_pairCount_add_one_le_betaLabel hj1 hjp
  omega

/-- For `1 ≤ i ≤ pairCount k`, `alphaLabel k i` is strictly less than `betaLabel k i`. -/
theorem alphaLabel_lt_betaLabel {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    alphaLabel k i < betaLabel k i :=
  alphaLabel_lt_betaLabel_of_mem hi1 hip hi1 hip

/-- For `1 ≤ i ≤ pairCount k`, the two elements of the `i`-th pair are distinct. -/
theorem alphaLabel_ne_betaLabel {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    alphaLabel k i ≠ betaLabel k i :=
  (alphaLabel_lt_betaLabel hi1 hip).ne

/-- No `alphaLabel k i` equals any `betaLabel k j` for `1 ≤ i, j ≤ pairCount k`. -/
theorem alphaLabel_ne_betaLabel_of_mem {k i j : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k)
    (hj1 : 1 ≤ j) (hjp : j ≤ pairCount k) :
    alphaLabel k i ≠ betaLabel k j :=
  (alphaLabel_lt_betaLabel_of_mem hi1 hip hj1 hjp).ne

/-- Each `pairFinset k i` with `1 ≤ i ≤ pairCount k` has cardinality `2`. -/
theorem card_pairFinset {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    (pairFinset k i).card = 2 := by
  rw [pairFinset, Finset.card_pair (alphaLabel_ne_betaLabel hi1 hip)]

/-- The sum of the elements in `pairFinset k i` for `1 ≤ i ≤ pairCount k` is `k + i`. -/
theorem sum_pairFinset {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    ∑ x ∈ pairFinset k i, x = k + i := by
  rw [pairFinset, Finset.sum_pair (alphaLabel_ne_betaLabel hi1 hip),
    alphaLabel_add_betaLabel hi1 hip]

/-- The lower label `alphaLabel k i` belongs to `Finset.Icc 1 k` for `1 ≤ i ≤ pairCount k`. -/
theorem alphaLabel_mem_Icc {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    alphaLabel k i ∈ Finset.Icc 1 k := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  rw [Finset.mem_Icc, alphaLabel_eq_arith]
  split_ifs <;> omega

/-- The upper label `betaLabel k i` belongs to `Finset.Icc 1 k` for `1 ≤ i ≤ pairCount k`. -/
theorem betaLabel_mem_Icc {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    betaLabel k i ∈ Finset.Icc 1 k := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  rw [Finset.mem_Icc, betaLabel_eq_arith]
  split_ifs <;> omega

/-- Each `pairFinset k i` for `1 ≤ i ≤ pairCount k` is a subset of `Finset.Icc 1 k`. -/
theorem pairFinset_subset_Icc {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    pairFinset k i ⊆ Finset.Icc 1 k := by
  intro x hx
  rw [pairFinset, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact alphaLabel_mem_Icc hi1 hip
  · exact betaLabel_mem_Icc hi1 hip

/-- Evaluating `alphaLabel k` at `pairCount k / 2` yields `(pairCount k + 1) / 2`. -/
@[simp]
theorem alphaLabel_div_two_eq (k : ℕ) :
    alphaLabel k (pairCount k / 2) = (pairCount k + 1) / 2 := by
  rw [alphaLabel_eq_arith]
  split_ifs <;> omega

/-- When `2 ≤ pairCount k`, `alphaLabel k` attains `(pairCount k + 1) / 2` at the valid index
`pairCount k / 2 ∈ Finset.Icc 1 (pairCount k)`. -/
theorem alphaLabel_half_eq {k : ℕ} (hp : 2 ≤ pairCount k) :
    alphaLabel k (pairCount k / 2) = (pairCount k + 1) / 2 := by
  have hmem : 1 ≤ pairCount k / 2 ∧ pairCount k / 2 ≤ pairCount k := by omega
  rw [alphaLabel_eq_arith, ite_eq_left le_rfl]
  omega

/-- When `2 ≤ pairCount k`, the midpoint index `pairCount k / 2` belongs to
`Finset.Icc 1 (pairCount k)`. -/
theorem pairCount_div_two_mem_Icc {k : ℕ} (hp : 2 ≤ pairCount k) :
    pairCount k / 2 ∈ Finset.Icc 1 (pairCount k) := by
  rw [Finset.mem_Icc]
  omega

/-- Every `alphaLabel k i` for `1 ≤ i ≤ pairCount k` is at least `(pairCount k + 1) / 2`. -/
theorem le_alphaLabel {k i : ℕ} (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    (pairCount k + 1) / 2 ≤ alphaLabel k i := by
  rw [alphaLabel_eq_arith]
  split_ifs <;> omega

/-- When `17 ≤ k`, every `alphaLabel k i` for `1 ≤ i ≤ pairCount k` is at least `4`. -/
theorem four_le_alphaLabel {k i : ℕ} (hk : 17 ≤ k) (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    4 ≤ alphaLabel k i := by
  have h := le_alphaLabel hi1 hip
  have hp : 7 ≤ pairCount k := by
    dsimp [pairCount]
    omega
  omega

/-- When `17 ≤ k`, every `betaLabel k i` for `1 ≤ i ≤ pairCount k` is at least `4`. -/
theorem four_le_betaLabel {k i : ℕ} (hk : 17 ≤ k) (hi1 : 1 ≤ i) (hip : i ≤ pairCount k) :
    4 ≤ betaLabel k i := by
  have h1 := four_le_alphaLabel hk hi1 hip
  have h2 := alphaLabel_lt_betaLabel hi1 hip
  omega

/-- `alphaLabel k` is injective on `Set.Icc 1 (pairCount k)`. -/
theorem injOn_alphaLabel (k : ℕ) : Set.InjOn (alphaLabel k) (Set.Icc 1 (pairCount k)) := by
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  rw [alphaLabel_eq_arith, alphaLabel_eq_arith] at hij
  split_ifs at hij <;> omega

/-- `betaLabel k` is injective on `Set.Icc 1 (pairCount k)`. -/
theorem injOn_betaLabel (k : ℕ) : Set.InjOn (betaLabel k) (Set.Icc 1 (pairCount k)) := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  rw [betaLabel_eq_arith, betaLabel_eq_arith] at hij
  split_ifs at hij <;> omega

/-- The image of `Finset.Icc 1 (pairCount k)` under `betaLabel k` is the top interval
`Finset.Icc (k - pairCount k + 1) k`. -/
theorem image_betaLabel (k : ℕ) :
    (Finset.Icc 1 (pairCount k)).image (betaLabel k) =
      Finset.Icc (k - pairCount k + 1) k := by
  have hp : 5 * pairCount k ≤ 2 * k + 1 := five_mul_pairCount_le k
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_Icc] at hi ⊢
    exact ⟨sub_pairCount_add_one_le_betaLabel hi.1 hi.2,
      (Finset.mem_Icc.mp (betaLabel_mem_Icc hi.1 hi.2)).2⟩
  · have hinj : Set.InjOn (betaLabel k) ↑(Finset.Icc 1 (pairCount k)) := by
      simpa only [Finset.coe_Icc] using injOn_betaLabel k
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.card_Icc]
    omega

/-- The image of `Finset.Icc 1 (pairCount k)` under `alphaLabel k`, given explicitly by parity of
`pairCount k`. -/
theorem image_alphaLabel (k : ℕ) :
    (Finset.Icc 1 (pairCount k)).image (alphaLabel k) =
      if Even (pairCount k) then
        (Finset.Icc (pairCount k / 2) (3 * (pairCount k / 2))).erase (pairCount k)
      else
        Finset.Icc (pairCount k / 2 + 1) (3 * (pairCount k / 2) + 1) := by
  have hinj : Set.InjOn (alphaLabel k) ↑(Finset.Icc 1 (pairCount k)) := by
    simpa only [Finset.coe_Icc] using injOn_alphaLabel k
  split_ifs with heven
  · have hp2 : 2 * (pairCount k / 2) = pairCount k :=
      (even_iff_two_mul_div_two (pairCount k)).mp heven
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_erase, Finset.mem_Icc, alphaLabel_eq_arith]
      split_ifs <;> omega
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      by_cases hp0 : pairCount k = 0
      · simp [hp0]
      · have hmem : pairCount k ∈ Finset.Icc (pairCount k / 2) (3 * (pairCount k / 2)) := by
          rw [Finset.mem_Icc]
          omega
        rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
        omega
  · have hp2 : 2 * (pairCount k / 2) ≠ pairCount k :=
      fun h ↦ heven ((even_iff_two_mul_div_two (pairCount k)).mpr h)
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi ⊢
      rw [alphaLabel_eq_arith]
      split_ifs <;> omega
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.card_Icc]
      omega

/-- The two-element sets `pairFinset k i` are pairwise disjoint across `1 ≤ i ≤ pairCount k`. -/
theorem pairwiseDisjoint_pairFinset (k : ℕ) :
    (Set.Icc 1 (pairCount k)).PairwiseDisjoint (pairFinset k) := by
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  change Disjoint (pairFinset k i) (pairFinset k j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [pairFinset, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  rcases hxi with rfl | rfl <;> rcases hxj with h | h
  · exact hij (injOn_alphaLabel k hi hj h)
  · exact alphaLabel_ne_betaLabel_of_mem hi.1 hi.2 hj.1 hj.2 h
  · exact alphaLabel_ne_betaLabel_of_mem hj.1 hj.2 hi.1 hi.2 h.symm
  · exact hij (injOn_betaLabel k hi hj h)

/-- In `Finset.Icc 1 k`, one can select `pairCount k` disjoint pairs of distinct elements whose
`i`-th pair sums to `k + (i + 1)`. -/
theorem exists_disjoint_pairs_sum_eq (k : ℕ) :
    ∃ α β : Fin (pairCount k) → ℕ,
      (∀ i, α i ∈ Finset.Icc 1 k ∧ β i ∈ Finset.Icc 1 k) ∧
        Function.Injective (Sum.elim α β) ∧
        ∀ i, α i + β i = k + (i.val + 1) := by
  refine ⟨fun i ↦ alphaLabel k (i.val + 1), fun i ↦ betaLabel k (i.val + 1), ?_, ?_, ?_⟩
  · intro i
    exact ⟨alphaLabel_mem_Icc (by omega) (by omega), betaLabel_mem_Icc (by omega) (by omega)⟩
  · intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr] at hxy
    · congr 1
      apply Fin.ext
      have h := injOn_alphaLabel k ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hxy
      omega
    · exact False.elim
        (alphaLabel_ne_betaLabel_of_mem (by omega) (by omega) (by omega) (by omega) hxy)
    · exact False.elim
        (alphaLabel_ne_betaLabel_of_mem (by omega) (by omega) (by omega) (by omega) hxy.symm)
    · congr 1
      apply Fin.ext
      have h := injOn_betaLabel k ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hxy
      omega
  · intro i
    exact alphaLabel_add_betaLabel (by omega) (by omega)

/-! ### Pair counts for `k = m + 2c` and exact residual label sets -/

/-- When `c ≤ 2m + 1` and `k = m + 2c`, at least `c` disjoint label pairs are available. -/
theorem c_le_pairCount_of_le_two_mul_add_one {m c : ℕ} (hc : c ≤ 2 * m + 1) :
    c ≤ pairCount (m + 2 * c) := by
  dsimp [pairCount]
  omega

/-- When `2m + 2 ≤ c ≤ 2m + 6` and `k = m + 2c`, the number of disjoint label pairs is `c - 1`. -/
theorem pairCount_eq_sub_one_of_mem_Icc {m c : ℕ} (hlo : 2 * m + 2 ≤ c) (hhi : c ≤ 2 * m + 6) :
    pairCount (m + 2 * c) = c - 1 := by
  dsimp [pairCount]
  omega

/-- The union `⋃_{i=1}^n {α_i, β_i}` of the first `n` label pairs for upper bound `k`. -/
def usedPairsUnion (k n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).biUnion (pairFinset k)

/-- Unfolding equation for `usedPairsUnion`. -/
theorem usedPairsUnion_def (k n : ℕ) :
    usedPairsUnion k n = (Finset.Icc 1 n).biUnion (pairFinset k) := by
  rfl

/-- Membership characterization for `usedPairsUnion`. -/
@[simp]
theorem mem_usedPairsUnion {k n x : ℕ} :
    x ∈ usedPairsUnion k n ↔ ∃ i ∈ Finset.Icc 1 n, x ∈ pairFinset k i := by
  rw [usedPairsUnion, Finset.mem_biUnion]

/-- At `n = 0`, `usedPairsUnion k 0` is empty. -/
@[simp]
theorem usedPairsUnion_zero (k : ℕ) : usedPairsUnion k 0 = ∅ := by
  simp [usedPairsUnion]

private lemma pairwiseDisjoint_Icc_of_le_pairCount {k n : ℕ} (hn : n ≤ pairCount k) :
    (↑(Finset.Icc 1 n) : Set ℕ).PairwiseDisjoint (pairFinset k) := by
  refine (pairwiseDisjoint_pairFinset k).subset ?_
  intro i hi
  rw [Finset.mem_coe, Finset.mem_Icc] at hi
  exact ⟨hi.1, hi.2.trans hn⟩

/-- For `n ≤ pairCount k`, the union of the first `n` label pairs has cardinality `2n`. -/
theorem card_usedPairsUnion {k n : ℕ} (hn : n ≤ pairCount k) :
    (usedPairsUnion k n).card = 2 * n := by
  rw [usedPairsUnion, Finset.card_biUnion (pairwiseDisjoint_Icc_of_le_pairCount hn)]
  have hcongr : ∑ i ∈ Finset.Icc 1 n, (pairFinset k i).card = ∑ _i ∈ Finset.Icc 1 n, 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact card_pairFinset hi.1 (hi.2.trans hn)
  rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
  omega

/-- For `n ≤ pairCount k`, `usedPairsUnion k n` is contained in `Finset.Icc 1 k`. -/
theorem usedPairsUnion_subset_Icc {k n : ℕ} (hn : n ≤ pairCount k) :
    usedPairsUnion k n ⊆ Finset.Icc 1 k := by
  rw [usedPairsUnion, Finset.biUnion_subset]
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact pairFinset_subset_Icc hi.1 (hi.2.trans hn)

/-- When `17 ≤ k` and `n ≤ pairCount k`, `usedPairsUnion k n` is contained in `Finset.Icc 4 k`. -/
theorem usedPairsUnion_subset_Icc_four {k n : ℕ} (hk : 17 ≤ k) (hn : n ≤ pairCount k) :
    usedPairsUnion k n ⊆ Finset.Icc 4 k := by
  intro x hx
  rcases mem_usedPairsUnion.mp hx with ⟨i, hi, hxi⟩
  rw [Finset.mem_Icc] at hi ⊢
  have hmem := Finset.mem_Icc.mp (pairFinset_subset_Icc hi.1 (hi.2.trans hn) hxi)
  rw [pairFinset, Finset.mem_insert, Finset.mem_singleton] at hxi
  rcases hxi with rfl | rfl
  · exact ⟨four_le_alphaLabel hk hi.1 (hi.2.trans hn), hmem.2⟩
  · exact ⟨four_le_betaLabel hk hi.1 (hi.2.trans hn), hmem.2⟩

/-- Decomposition of `usedPairsUnion k n` into the images of `alphaLabel k` and `betaLabel k`. -/
theorem usedPairsUnion_eq_image_union_image (k n : ℕ) :
    usedPairsUnion k n =
      (Finset.Icc 1 n).image (alphaLabel k) ∪ (Finset.Icc 1 n).image (betaLabel k) := by
  ext x
  simp only [mem_usedPairsUnion, pairFinset, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩

/-- The top interval `Finset.Icc (k - pairCount k + 1) k` is contained in
`usedPairsUnion k (pairCount k)`. -/
theorem Icc_sub_pairCount_subset_usedPairsUnion (k : ℕ) :
    Finset.Icc (k - pairCount k + 1) k ⊆ usedPairsUnion k (pairCount k) := by
  rw [usedPairsUnion_eq_image_union_image, image_betaLabel]
  exact Finset.subset_union_right

/-- Arithmetic progression sum formula over `Finset.Icc u v` in `ℕ`. -/
theorem sum_Icc (u v : ℕ) :
    ∑ x ∈ Finset.Icc u v, x = (v + 1 - u) * (u + v) / 2 := by
  by_cases huv : u ≤ v
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hlen : u + d + 1 - u = d + 1 := by omega
    rw [hlen]
    have hmul : (∑ x ∈ Finset.range (d + 1), (u + x)) * 2 = (d + 1) * (u + (u + d)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, add_mul,
        Finset.sum_range_id_mul_two]
      have hd1 : d + 1 - 1 = d := by omega
      rw [hd1]
      ring
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
  · have hEmpty : Finset.Icc u v = ∅ := Finset.Icc_eq_empty (by omega)
    have hZero : v + 1 - u = 0 := by omega
    rw [hEmpty, hZero, zero_mul, Nat.zero_div, Finset.sum_empty]

/-- For `n ≤ pairCount k`, the sum of all elements in `usedPairsUnion k n` is
`n * k + n * (n + 1) / 2`. -/
theorem sum_usedPairsUnion {k n : ℕ} (hn : n ≤ pairCount k) :
    ∑ x ∈ usedPairsUnion k n, x = n * k + n * (n + 1) / 2 := by
  rw [usedPairsUnion, Finset.sum_biUnion (pairwiseDisjoint_Icc_of_le_pairCount hn)]
  have hcongr :
      ∑ i ∈ Finset.Icc 1 n, ∑ x ∈ pairFinset k i, x = ∑ i ∈ Finset.Icc 1 n, (k + i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact sum_pairFinset hi.1 (hi.2.trans hn)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.nsmul_eq_mul, sum_Icc]
  have hn1 : n + 1 - 1 = n := by omega
  rw [hn1]
  cases n with
  | zero => simp
  | succ m =>
    have hcomm : (m + 1) * (1 + (m + 1)) = (m + 1) * (m + 2) := by ring
    rw [hcomm]

/-- The residual label set `[1, k] \ ⋃_{i=1}^n {α_i, β_i}` of unused edge labels. -/
def unusedLabels (k n : ℕ) : Finset ℕ :=
  Finset.Icc 1 k \ usedPairsUnion k n

/-- Unfolding equation for `unusedLabels`. -/
theorem unusedLabels_def (k n : ℕ) :
    unusedLabels k n = Finset.Icc 1 k \ usedPairsUnion k n := by
  rfl

/-- For `n ≤ pairCount k`, `unusedLabels k n` has cardinality `k - 2n`. -/
theorem card_unusedLabels {k n : ℕ} (hn : n ≤ pairCount k) :
    (unusedLabels k n).card = k - 2 * n := by
  rw [unusedLabels, Finset.card_sdiff_of_subset (usedPairsUnion_subset_Icc hn), Nat.card_Icc,
    card_usedPairsUnion hn]
  omega

/-- For `n ≤ pairCount k`, the sum of `unusedLabels k n` equals
`k * (k + 1) / 2 - (n * k + n * (n + 1) / 2)`. -/
theorem sum_unusedLabels {k n : ℕ} (hn : n ≤ pairCount k) :
    ∑ x ∈ unusedLabels k n, x = k * (k + 1) / 2 - (n * k + n * (n + 1) / 2) := by
  have hsplit :
      ∑ x ∈ unusedLabels k n, x + ∑ x ∈ usedPairsUnion k n, x = ∑ x ∈ Finset.Icc 1 k, x := by
    rw [unusedLabels]
    exact Finset.sum_sdiff (usedPairsUnion_subset_Icc hn)
  rw [sum_Icc, sum_usedPairsUnion hn] at hsplit
  have hk1 : k + 1 - 1 = k := by omega
  have hk2 : 1 + k = k + 1 := by omega
  rw [hk1, hk2] at hsplit
  omega

/-- Every residual label in `unusedLabels k (pairCount k)` is at most `k - pairCount k`. -/
theorem le_sub_pairCount_of_mem_unusedLabels {k x : ℕ}
    (hx : x ∈ unusedLabels k (pairCount k)) :
    x ≤ k - pairCount k := by
  rw [unusedLabels, Finset.mem_sdiff, Finset.mem_Icc] at hx
  by_contra hlt
  push Not at hlt
  exact hx.2 (Icc_sub_pairCount_subset_usedPairsUnion k (Finset.mem_Icc.mpr ⟨by omega, hx.1.2⟩))

/-- Exact residual label set when `c = 2m + 2` and `k = m + 2c = 5m + 4`. -/
theorem unusedLabels_two_mul_add_two {m : ℕ} (hm : 1 ≤ m) :
    unusedLabels (m + 2 * (2 * m + 2)) (2 * m + 1) =
      Finset.Icc 1 m ∪ {3 * m + 2, 3 * m + 3} := by
  have hp : pairCount (m + 2 * (2 * m + 2)) = 2 * m + 1 :=
    pairCount_eq_sub_one_of_mem_Icc (by omega) (by omega)
  have hodd : ¬Even (2 * m + 1) := by
    rw [even_iff_two_mul_div_two]
    omega
  rw [unusedLabels, ← hp, usedPairsUnion_eq_image_union_image, image_alphaLabel, image_betaLabel,
    hp, ite_eq_right hodd]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hxm : x ≤ m
  · constructor
    · intro hx
      exact Or.inl ⟨hx.1.1, hxm⟩
    · rintro (hx | hx | hx) <;> omega
  · have hm1 : 2 ≤ m + 1 := Nat.succ_le_succ hm
    omega

/-- Exact residual label set when `c = 2m + 3` and `k = m + 2c = 5m + 6`. -/
theorem unusedLabels_two_mul_add_three {m : ℕ} (hm : 1 ≤ m) :
    unusedLabels (m + 2 * (2 * m + 3)) (2 * m + 2) =
      Finset.Icc 1 m ∪ {2 * m + 2, 3 * m + 4} := by
  have hp : pairCount (m + 2 * (2 * m + 3)) = 2 * m + 2 :=
    pairCount_eq_sub_one_of_mem_Icc (by omega) (by omega)
  have heven : Even (2 * m + 2) := ⟨m + 1, by omega⟩
  rw [unusedLabels, ← hp, usedPairsUnion_eq_image_union_image, image_alphaLabel, image_betaLabel,
    hp, ite_eq_left heven]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase,
    Finset.mem_insert, Finset.mem_singleton]
  by_cases hxm : x ≤ m
  · constructor
    · intro hx
      exact Or.inl ⟨hx.1.1, hxm⟩
    · rintro (hx | hx | hx) <;> omega
  · have hxm' : m + 1 ≤ x := by omega
    have hm1 : 2 ≤ m + 1 := Nat.succ_le_succ hm
    omega

/-- Exact residual label set when `c = 2m + 4` and `k = m + 2c = 5m + 8`. -/
theorem unusedLabels_two_mul_add_four {m : ℕ} (hm : 1 ≤ m) :
    unusedLabels (m + 2 * (2 * m + 4)) (2 * m + 3) =
      Finset.Icc 1 (m + 1) ∪ {3 * m + 5} := by
  have hp : pairCount (m + 2 * (2 * m + 4)) = 2 * m + 3 :=
    pairCount_eq_sub_one_of_mem_Icc (by omega) (by omega)
  have hodd : ¬Even (2 * m + 3) := by
    rw [even_iff_two_mul_div_two]
    omega
  rw [unusedLabels, ← hp, usedPairsUnion_eq_image_union_image, image_alphaLabel, image_betaLabel,
    hp, ite_eq_right hodd]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
  by_cases hxm : x ≤ m + 1
  · constructor
    · intro hx
      exact Or.inl ⟨hx.1.1, hxm⟩
    · rintro (hx | hx) <;> omega
  · have hm2 : 3 ≤ m + 2 := Nat.add_le_add_right hm 2
    omega

/-- Exact residual label set when `c = 2m + 5` and `k = m + 2c = 5m + 10`. -/
theorem unusedLabels_two_mul_add_five {m : ℕ} (hm : 1 ≤ m) :
    unusedLabels (m + 2 * (2 * m + 5)) (2 * m + 4) =
      Finset.Icc 1 (m + 1) ∪ {2 * m + 4} := by
  have hp : pairCount (m + 2 * (2 * m + 5)) = 2 * m + 4 :=
    pairCount_eq_sub_one_of_mem_Icc (by omega) (by omega)
  have heven : Even (2 * m + 4) := ⟨m + 2, by omega⟩
  rw [unusedLabels, ← hp, usedPairsUnion_eq_image_union_image, image_alphaLabel, image_betaLabel,
    hp, ite_eq_left heven]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc, Finset.mem_erase,
    Finset.mem_singleton]
  by_cases hxm : x ≤ m + 1
  · constructor
    · intro hx
      exact Or.inl ⟨hx.1.1, hxm⟩
    · rintro (hx | hx) <;> omega
  · have hm2 : 3 ≤ m + 2 := Nat.add_le_add_right hm 2
    omega

/-- Exact residual label set when `c = 2m + 6` and `k = m + 2c = 5m + 12`. -/
theorem unusedLabels_two_mul_add_six {m : ℕ} (hm : 1 ≤ m) :
    unusedLabels (m + 2 * (2 * m + 6)) (2 * m + 5) =
      Finset.Icc 1 (m + 2) := by
  have hp : pairCount (m + 2 * (2 * m + 6)) = 2 * m + 5 :=
    pairCount_eq_sub_one_of_mem_Icc (by omega) (by omega)
  have hodd : ¬Even (2 * m + 5) := by
    rw [even_iff_two_mul_div_two]
    omega
  rw [unusedLabels, ← hp, usedPairsUnion_eq_image_union_image, image_alphaLabel, image_betaLabel,
    hp, ite_eq_right hodd]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc]
  by_cases hxm : x ≤ m + 2
  · constructor
    · intro hx
      exact ⟨hx.1.1, hxm⟩
    · intro hx
      omega
  · have hm3 : 4 ≤ m + 3 := Nat.add_le_add_right hm 3
    omega

/-! ### `(s, t)`-sets, extremal `n`-subsets, and consecutive subset sums -/

/-- A finite set `Y` of natural numbers is an `(s, t)`-set if `Y.card = s` and `∑ x ∈ Y, x = t`. -/
def IsSTSet (Y : Finset ℕ) (s t : ℕ) : Prop :=
  Y.card = s ∧ ∑ x ∈ Y, x = t

/-- Unfolding equation for `IsSTSet`. -/
theorem isSTSet_def (Y : Finset ℕ) (s t : ℕ) :
    IsSTSet Y s t = (Y.card = s ∧ ∑ x ∈ Y, x = t) := by
  rfl

/-- Equivalence unfolding `IsSTSet Y s t` into its cardinality and sum equations. -/
@[simp, grind =]
theorem isSTSet_iff {Y : Finset ℕ} {s t : ℕ} :
    IsSTSet Y s t ↔ Y.card = s ∧ ∑ x ∈ Y, x = t :=
  Iff.rfl

/-- Union of two disjoint sets preserves the `(s, t)`-set property additively. -/
theorem IsSTSet.union {Y₁ Y₂ : Finset ℕ} {s₁ t₁ s₂ t₂ : ℕ}
    (h₁ : IsSTSet Y₁ s₁ t₁) (h₂ : IsSTSet Y₂ s₂ t₂) (hdisj : Disjoint Y₁ Y₂) :
    IsSTSet (Y₁ ∪ Y₂) (s₁ + s₂) (t₁ + t₂) := by
  rw [isSTSet_iff] at h₁ h₂ ⊢
  exact ⟨by rw [Finset.card_union_of_disjoint hdisj, h₁.1, h₂.1],
    by rw [Finset.sum_union hdisj, h₁.2, h₂.2]⟩

/-- Inserting a fresh element `a ∉ Y` into an `(s, t)`-set yields an `(s + 1, t + a)`-set. -/
theorem IsSTSet.insert {Y : Finset ℕ} {s t a : ℕ} (hY : IsSTSet Y s t) (ha : a ∉ Y) :
    IsSTSet (insert a Y) (s + 1) (t + a) := by
  rw [isSTSet_iff] at hY ⊢
  exact ⟨by rw [Finset.card_insert_of_notMem ha, hY.1],
    by rw [Finset.sum_insert ha, hY.2, add_comm]⟩

/-- The subset `X_{\min}^{(n)}` consisting of the smallest `n` elements of `X` (or all of `X` when
`X.card ≤ n`). -/
def minSubset (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin X.card ↦ i.val < n)).map (X.orderEmbOfFin rfl).toEmbedding

/-- Unfolding equation for `minSubset`. -/
theorem minSubset_def (X : Finset ℕ) (n : ℕ) :
    minSubset X n =
      (Finset.univ.filter (fun i : Fin X.card ↦ i.val < n)).map
        (X.orderEmbOfFin rfl).toEmbedding := by
  rfl

/-- The subset `X_{\max}^{(n)}` consisting of the largest `n` elements of `X` (or all of `X` when
`X.card ≤ n`). -/
def maxSubset (X : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin X.card ↦ X.card - n ≤ i.val)).map
    (X.orderEmbOfFin rfl).toEmbedding

/-- Unfolding equation for `maxSubset`. -/
theorem maxSubset_def (X : Finset ℕ) (n : ℕ) :
    maxSubset X n =
      (Finset.univ.filter (fun i : Fin X.card ↦ X.card - n ≤ i.val)).map
        (X.orderEmbOfFin rfl).toEmbedding := by
  rfl

/-- Taking the smallest `0` elements of `X` yields the empty set. -/
@[simp]
theorem minSubset_zero (X : Finset ℕ) : minSubset X 0 = ∅ := by
  simp [minSubset]

/-- Taking the largest `0` elements of `X` yields the empty set. -/
@[simp]
theorem maxSubset_zero (X : Finset ℕ) : maxSubset X 0 = ∅ := by
  ext x
  simp only [maxSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.sub_zero, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  exact absurd hi (Nat.not_le_of_lt i.isLt)

/-- `minSubset` of the empty set is empty. -/
@[simp]
theorem minSubset_empty (n : ℕ) : minSubset ∅ n = ∅ := by
  ext x
  simp [minSubset]

/-- `maxSubset` of the empty set is empty. -/
@[simp]
theorem maxSubset_empty (n : ℕ) : maxSubset ∅ n = ∅ := by
  ext x
  simp [maxSubset]

/-- `minSubset X n` is always a subset of `X`. -/
theorem minSubset_subset (X : Finset ℕ) (n : ℕ) : minSubset X n ⊆ X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact X.orderEmbOfFin_mem rfl i

/-- `maxSubset X n` is always a subset of `X`. -/
theorem maxSubset_subset (X : Finset ℕ) (n : ℕ) : maxSubset X n ⊆ X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact X.orderEmbOfFin_mem rfl i

/-- `minSubset X` is monotone with respect to the target size `n`. -/
theorem minSubset_mono {X : Finset ℕ} {m n : ℕ} (h : m ≤ n) :
    minSubset X m ⊆ minSubset X n := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2.trans_le h⟩, rfl⟩

/-- `maxSubset X` is monotone with respect to the target size `n`. -/
theorem maxSubset_mono {X : Finset ℕ} {m n : ℕ} (h : m ≤ n) :
    maxSubset X m ⊆ maxSubset X n := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
  have h2 := hi.2
  omega

/-- Monotonicity of sums over `minSubset X`. -/
theorem sum_minSubset_mono {X : Finset ℕ} {m n : ℕ} (h : m ≤ n) :
    ∑ x ∈ minSubset X m, x ≤ ∑ x ∈ minSubset X n, x :=
  Finset.sum_le_sum_of_subset_of_nonneg (minSubset_mono h) (fun _ _ _ ↦ Nat.zero_le _)

/-- Monotonicity of sums over `maxSubset X`. -/
theorem sum_maxSubset_mono {X : Finset ℕ} {m n : ℕ} (h : m ≤ n) :
    ∑ x ∈ maxSubset X m, x ≤ ∑ x ∈ maxSubset X n, x :=
  Finset.sum_le_sum_of_subset_of_nonneg (maxSubset_mono h) (fun _ _ _ ↦ Nat.zero_le _)

/-- When `n ≤ X.card`, `minSubset X n` has cardinality `n`. -/
theorem card_minSubset {X : Finset ℕ} {n : ℕ} (hn : n ≤ X.card) :
    (minSubset X n).card = n := by
  rw [minSubset, Finset.card_map, ← Finset.card_image_of_injective _ Fin.val_injective]
  have himg :
      (Finset.univ.filter (fun i : Fin X.card ↦ i.val < n)).image Fin.val = Finset.range n := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hm
      exact ⟨⟨m, hm.trans_le hn⟩, hm, rfl⟩
  rw [himg, Finset.card_range]

/-- When `n ≤ X.card`, `maxSubset X n` has cardinality `n`. -/
theorem card_maxSubset {X : Finset ℕ} {n : ℕ} (hn : n ≤ X.card) :
    (maxSubset X n).card = n := by
  rw [maxSubset, Finset.card_map, ← Finset.card_image_of_injective _ Fin.val_injective]
  have himg :
      (Finset.univ.filter (fun i : Fin X.card ↦ X.card - n ≤ i.val)).image Fin.val =
        Finset.Ico (X.card - n) X.card := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨m, hhi⟩, hlo, rfl⟩
  rw [himg, Nat.card_Ico]
  omega

/-- Every element of `minSubset X n` is strictly smaller than every element of
`X \ minSubset X n`. -/
theorem lt_of_mem_minSubset {X : Finset ℕ} {n a b : ℕ}
    (ha : a ∈ minSubset X n) (hb : b ∈ X \ minSubset X n) :
    a < b := by
  rw [Finset.mem_sdiff] at hb
  rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  have hb_mem : b ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hb.1
  rcases hb_mem with ⟨j, rfl⟩
  have hnj : ¬j.val < n := fun hjn ↦
    hb.2 (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjn⟩, rfl⟩)
  exact (X.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by omega))

/-- Every element of `X \ maxSubset X n` is strictly smaller than every element of
`maxSubset X n`. -/
theorem lt_of_mem_sdiff_maxSubset {X : Finset ℕ} {n a b : ℕ}
    (hb : b ∈ X \ maxSubset X n) (ha : a ∈ maxSubset X n) :
    b < a := by
  rw [Finset.mem_sdiff] at hb
  rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  have hb_mem : b ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hb.1
  rcases hb_mem with ⟨j, rfl⟩
  have hnj : ¬X.card - n ≤ j.val := fun hjn ↦
    hb.2 (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjn⟩, rfl⟩)
  exact (X.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by omega))

/-- When `a + b ≤ X.card`, the smallest `a` elements and largest `b` elements of `X` are
disjoint. -/
theorem disjoint_minSubset_maxSubset {X : Finset ℕ} {a b : ℕ} (h : a + b ≤ X.card) :
    Disjoint (minSubset X a) (maxSubset X b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rcases Finset.mem_map.mp hxa with ⟨i, hi, rfl⟩
  rcases Finset.mem_map.mp hxb with ⟨j, hj, hij⟩
  have heq : j = i := (X.orderEmbOfFin rfl).toEmbedding.injective hij
  subst heq
  rw [Finset.mem_filter] at hi hj
  have hi' := hi.2
  have hj' := hj.2
  omega

/-- Uniqueness characterization of `minSubset X n` as the unique `n`-element subset of `X` lying
strictly below its complement in `X`. -/
theorem eq_minSubset_of_forall_lt {X S : Finset ℕ} {n : ℕ} (hsub : S ⊆ X) (hcard : S.card = n)
    (hlt : ∀ a ∈ S, ∀ b ∈ X \ S, a < b) :
    S = minSubset X n := by
  have hn : n ≤ X.card := hcard ▸ Finset.card_le_card hsub
  have hMcard : (minSubset X n).card = S.card := by rw [card_minSubset hn, hcard]
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) hMcard.le
  by_contra haM
  have hnotSub : ¬minSubset X n ⊆ S := fun hsub' ↦
    haM (Finset.eq_of_subset_of_card_le hsub' hMcard.ge ▸ ha)
  rcases Finset.not_subset.mp hnotSub with ⟨c, hcM, hcS⟩
  have h1 : a < c := hlt a ha c (Finset.mem_sdiff.mpr ⟨minSubset_subset X n hcM, hcS⟩)
  have h2 : c < a := lt_of_mem_minSubset hcM (Finset.mem_sdiff.mpr ⟨hsub ha, haM⟩)
  exact lt_asymm h1 h2

/-- Uniqueness characterization of `maxSubset X n` as the unique `n`-element subset of `X` lying
strictly above its complement in `X`. -/
theorem eq_maxSubset_of_forall_lt {X S : Finset ℕ} {n : ℕ} (hsub : S ⊆ X) (hcard : S.card = n)
    (hlt : ∀ b ∈ X \ S, ∀ a ∈ S, b < a) :
    S = maxSubset X n := by
  have hn : n ≤ X.card := hcard ▸ Finset.card_le_card hsub
  have hMcard : (maxSubset X n).card = S.card := by rw [card_maxSubset hn, hcard]
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) hMcard.le
  by_contra haM
  have hnotSub : ¬maxSubset X n ⊆ S := fun hsub' ↦
    haM (Finset.eq_of_subset_of_card_le hsub' hMcard.ge ▸ ha)
  rcases Finset.not_subset.mp hnotSub with ⟨c, hcM, hcS⟩
  have h1 : c < a := hlt c (Finset.mem_sdiff.mpr ⟨maxSubset_subset X n hcM, hcS⟩) a ha
  have h2 : a < c := lt_of_mem_sdiff_maxSubset (Finset.mem_sdiff.mpr ⟨hsub ha, haM⟩) hcM
  exact lt_asymm h1 h2

/-- For nonempty `X`, `minSubset X 1` is the singleton `{X.min' hne}`. -/
theorem minSubset_one {X : Finset ℕ} (hne : X.Nonempty) :
    minSubset X 1 = {X.min' hne} := by
  symm
  refine eq_minSubset_of_forall_lt (Finset.singleton_subset_iff.mpr (X.min'_mem hne))
    (Finset.card_singleton _) ?_
  intro a ha b hb
  rw [Finset.mem_singleton] at ha
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
  subst ha
  exact lt_of_le_of_ne (X.min'_le b hb.1) (Ne.symm hb.2)

/-- For nonempty `X`, `maxSubset X 1` is the singleton `{X.max' hne}`. -/
theorem maxSubset_one {X : Finset ℕ} (hne : X.Nonempty) :
    maxSubset X 1 = {X.max' hne} := by
  symm
  refine eq_maxSubset_of_forall_lt (Finset.singleton_subset_iff.mpr (X.max'_mem hne))
    (Finset.card_singleton _) ?_
  intro b hb a ha
  rw [Finset.mem_singleton] at ha
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hb
  subst ha
  exact lt_of_le_of_ne (X.le_max' b hb.1) hb.2

/-- Closed form of `minSubset` on `Finset.Icc u v` for `1 ≤ n ≤ (Finset.Icc u v).card`. -/
theorem minSubset_Icc {u v n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ (Finset.Icc u v).card) :
    minSubset (Finset.Icc u v) n = Finset.Icc u (u + n - 1) := by
  rw [Nat.card_Icc] at hn
  symm
  refine eq_minSubset_of_forall_lt ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · rw [Nat.card_Icc]
    omega
  · intro a ha b hb
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hb
    omega

/-- Closed form of `minSubset` on `Finset.Icc u v` for `1 ≤ u` and all
`n ≤ (Finset.Icc u v).card` (including `n = 0`). -/
theorem minSubset_Icc_of_pos {u v n : ℕ} (hu : 1 ≤ u) (hn : n ≤ (Finset.Icc u v).card) :
    minSubset (Finset.Icc u v) n = Finset.Icc u (u + n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [minSubset_zero, Finset.Icc_eq_empty (by omega)]
  · exact minSubset_Icc hn1 hn

/-- Closed form of `maxSubset` on `Finset.Icc u v` for `1 ≤ n ≤ (Finset.Icc u v).card`. -/
theorem maxSubset_Icc {u v n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ (Finset.Icc u v).card) :
    maxSubset (Finset.Icc u v) n = Finset.Icc (v + 1 - n) v := by
  rw [Nat.card_Icc] at hn
  symm
  refine eq_maxSubset_of_forall_lt ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    omega
  · rw [Nat.card_Icc]
    omega
  · intro b hb a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hb
    omega

/-- Closed form of `maxSubset` on `Finset.Icc u v` for all `n ≤ (Finset.Icc u v).card`
(including `n = 0`). -/
theorem maxSubset_Icc_of_le {u v n : ℕ} (hn : n ≤ (Finset.Icc u v).card) :
    maxSubset (Finset.Icc u v) n = Finset.Icc (v + 1 - n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [maxSubset_zero, Nat.sub_zero, Finset.Icc_eq_empty (by omega)]
  · exact maxSubset_Icc hn1 hn

/-- Among all `s`-element subsets `Y ⊆ X`, `minSubset X s` has the minimum element sum. -/
theorem sum_minSubset_le {X Y : Finset ℕ} {s : ℕ} (hYX : Y ⊆ X) (hcard : Y.card = s) :
    ∑ x ∈ minSubset X s, x ≤ ∑ x ∈ Y, x := by
  set M := minSubset X s
  have hs : s ≤ X.card := hcard ▸ Finset.card_le_card hYX
  have hMcard : M.card = s := card_minSubset hs
  have h1 : ∑ x ∈ M, x = ∑ x ∈ M ∩ Y, x + ∑ x ∈ M \ Y, x :=
    (Finset.sum_inter_add_sum_sdiff M Y id).symm
  have h2 : ∑ x ∈ Y, x = ∑ x ∈ M ∩ Y, x + ∑ x ∈ Y \ M, x := by
    rw [Finset.inter_comm]
    exact (Finset.sum_inter_add_sum_sdiff Y M id).symm
  have hc1 : M.card = (M ∩ Y).card + (M \ Y).card :=
    (Finset.card_inter_add_card_sdiff M Y).symm
  have hc2 : Y.card = (M ∩ Y).card + (Y \ M).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff Y M).symm
  have hdiff_card : (M \ Y).card = (Y \ M).card := by omega
  rw [h1, h2]
  refine Nat.add_le_add_left ?_ _
  rcases (M \ Y).eq_empty_or_nonempty with hEmpty | hne
  · simp [hEmpty]
  · let m := (M \ Y).max' hne
    have hm_mem : m ∈ M \ Y := (M \ Y).max'_mem hne
    have hle1 : ∑ x ∈ M \ Y, x ≤ (M \ Y).card * m := by
      simpa only [Nat.nsmul_eq_mul, id_eq] using
        Finset.sum_le_card_nsmul (M \ Y) id m (fun x hx ↦ (M \ Y).le_max' x hx)
    have hle2 : (Y \ M).card * m ≤ ∑ x ∈ Y \ M, x := by
      simpa only [Nat.nsmul_eq_mul, id_eq] using
        Finset.card_nsmul_le_sum (Y \ M) id m fun y hy ↦ by
          rw [Finset.mem_sdiff] at hm_mem hy
          exact (lt_of_mem_minSubset hm_mem.1 (Finset.mem_sdiff.mpr ⟨hYX hy.1, hy.2⟩)).le
    rw [hdiff_card] at hle1
    exact hle1.trans hle2

/-- Among all `s`-element subsets `Y ⊆ X`, `maxSubset X s` has the maximum element sum. -/
theorem sum_le_sum_maxSubset {X Y : Finset ℕ} {s : ℕ} (hYX : Y ⊆ X) (hcard : Y.card = s) :
    ∑ x ∈ Y, x ≤ ∑ x ∈ maxSubset X s, x := by
  set M := maxSubset X s
  have hs : s ≤ X.card := hcard ▸ Finset.card_le_card hYX
  have hMcard : M.card = s := card_maxSubset hs
  have h1 : ∑ x ∈ Y, x = ∑ x ∈ Y ∩ M, x + ∑ x ∈ Y \ M, x :=
    (Finset.sum_inter_add_sum_sdiff Y M id).symm
  have h2 : ∑ x ∈ M, x = ∑ x ∈ Y ∩ M, x + ∑ x ∈ M \ Y, x := by
    rw [Finset.inter_comm]
    exact (Finset.sum_inter_add_sum_sdiff M Y id).symm
  have hc1 : Y.card = (Y ∩ M).card + (Y \ M).card :=
    (Finset.card_inter_add_card_sdiff Y M).symm
  have hc2 : M.card = (Y ∩ M).card + (M \ Y).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff M Y).symm
  have hdiff_card : (Y \ M).card = (M \ Y).card := by omega
  rw [h1, h2]
  refine Nat.add_le_add_left ?_ _
  rcases (Y \ M).eq_empty_or_nonempty with hEmpty | hne
  · simp [hEmpty]
  · let m := (Y \ M).max' hne
    have hm_mem : m ∈ Y \ M := (Y \ M).max'_mem hne
    have hle1 : ∑ x ∈ Y \ M, x ≤ (Y \ M).card * m := by
      simpa only [Nat.nsmul_eq_mul, id_eq] using
        Finset.sum_le_card_nsmul (Y \ M) id m (fun x hx ↦ (Y \ M).le_max' x hx)
    have hle2 : (M \ Y).card * m ≤ ∑ x ∈ M \ Y, x := by
      simpa only [Nat.nsmul_eq_mul, id_eq] using
        Finset.card_nsmul_le_sum (M \ Y) id m fun y hy ↦ by
          rw [Finset.mem_sdiff] at hm_mem hy
          exact (lt_of_mem_sdiff_maxSubset (Finset.mem_sdiff.mpr ⟨hYX hm_mem.1, hm_mem.2⟩) hy.1).le
    rw [hdiff_card] at hle1
    exact hle1.trans hle2

/-- Exact closed form for the sum of `minSubset (Finset.Icc u v) s` whenever
`s ≤ (Finset.Icc u v).card`. -/
theorem sum_minSubset_Icc {u v s : ℕ} (hs : s ≤ (Finset.Icc u v).card) :
    ∑ x ∈ minSubset (Finset.Icc u v) s, x = s * u + s * (s - 1) / 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  · rw [minSubset_Icc hs1 hs, sum_Icc]
    rw [Nat.card_Icc] at hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    change (u + (m + 1) - 1 + 1 - u) * (u + (u + (m + 1) - 1)) / 2 =
      (m + 1) * u + (m + 1) * (m + 1 - 1) / 2
    have h1 : u + (m + 1) - 1 + 1 - u = m + 1 := by omega
    have h2 : u + (u + (m + 1) - 1) = 2 * u + m := by omega
    have h3 : m + 1 - 1 = m := by omega
    rw [h1, h2, h3]
    have hmul : (m + 1) * (2 * u + m) = (m + 1) * m + 2 * ((m + 1) * u) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega), add_comm]

/-- Exact closed form for the sum of `maxSubset (Finset.Icc u v) s` whenever
`s ≤ (Finset.Icc u v).card`. -/
theorem sum_maxSubset_Icc {u v s : ℕ} (hs : s ≤ (Finset.Icc u v).card) :
    ∑ x ∈ maxSubset (Finset.Icc u v) s, x = s * v - s * (s - 1) / 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp
  · rw [maxSubset_Icc hs1 hs, sum_Icc]
    rw [Nat.card_Icc] at hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    change (v + 1 - (v + 1 - (m + 1))) * (v + 1 - (m + 1) + v) / 2 =
      (m + 1) * v - (m + 1) * (m + 1 - 1) / 2
    have hm_le : m ≤ v := by omega
    have h1 : v + 1 - (v + 1 - (m + 1)) = m + 1 := by omega
    have h2 : v + 1 - (m + 1) + v = 2 * v - m := by omega
    have h3 : m + 1 - 1 = m := by omega
    rw [h1, h2, h3]
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact ⟨(2 * q + 1) * q, by ring⟩
      · exact ⟨(q + 1) * (2 * q + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have hqv : q ≤ (m + 1) * v := by
      have hmv : (m + 1) * m ≤ (m + 1) * v := Nat.mul_le_mul_left (m + 1) hm_le
      omega
    have hprod : (m + 1) * (2 * v - m) = 2 * ((m + 1) * v - q) := by
      set w := 2 * v - m
      have hw : w + m = 2 * v := by omega
      have hdist : (m + 1) * (w + m) = (m + 1) * w + (m + 1) * m := mul_add (m + 1) w m
      have hmul2 : (m + 1) * (2 * v) = 2 * ((m + 1) * v) := by ring
      rw [hw, hmul2] at hdist
      omega
    rw [hprod, hq, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]

/-- For any discrete interval `Finset.Icc u v`, `0 ≤ s ≤ (Finset.Icc u v).card`, and any target sum
`t` between the minimum and maximum `s`-subset sums, there exists an `(s, t)`-subset
`Y ⊆ Finset.Icc u v`. -/
theorem exists_isSTSet_subset_Icc {u v s t : ℕ} (hs : s ≤ (Finset.Icc u v).card)
    (hlo : ∑ x ∈ minSubset (Finset.Icc u v) s, x ≤ t)
    (hhi : t ≤ ∑ x ∈ maxSubset (Finset.Icc u v) s, x) :
    ∃ Y ⊆ Finset.Icc u v, IsSTSet Y s t := by
  set t₀ := ∑ x ∈ minSubset (Finset.Icc u v) s, x
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
  clear hlo
  induction d with
  | zero =>
    exact ⟨minSubset (Finset.Icc u v) s, minSubset_subset _ _,
      card_minSubset hs, by simp [t₀]⟩
  | succ d ih =>
    obtain ⟨Y, hYsub, hYst⟩ := ih (by omega)
    rw [isSTSet_iff] at hYst
    have hYne : Y ≠ maxSubset (Finset.Icc u v) s := by
      intro hEq
      rw [← hEq, hYst.2] at hhi
      omega
    have hnot : ¬∀ b ∈ Finset.Icc u v \ Y, ∀ a ∈ Y, b < a :=
      fun hall ↦ hYne (eq_maxSubset_of_forall_lt hYsub hYst.1 hall)
    push Not at hnot
    rcases hnot with ⟨b, hb, a, ha, hab⟩
    rw [Finset.mem_sdiff] at hb
    have hab_lt : a < b := lt_of_le_of_ne hab (fun hEq ↦ hb.2 (hEq ▸ ha))
    let S := Y.filter (fun x ↦ x < b)
    have hSne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hab_lt⟩⟩
    let z := S.max' hSne
    have hzS : z ∈ S := S.max'_mem hSne
    obtain ⟨hzY, hzb⟩ := Finset.mem_filter.mp hzS
    have hz1_notMem : z + 1 ∉ Y := by
      intro hz1Y
      have hz1b : z + 1 < b := lt_of_le_of_ne (by omega) (fun hEq ↦ hb.2 (hEq ▸ hz1Y))
      have hz1S : z + 1 ∈ S := Finset.mem_filter.mpr ⟨hz1Y, hz1b⟩
      have hle := S.le_max' (z + 1) hz1S
      omega
    have hz1_mem_Icc : z + 1 ∈ Finset.Icc u v := by
      have hzIcc := Finset.mem_Icc.mp (hYsub hzY)
      have hbIcc := Finset.mem_Icc.mp hb.1
      rw [Finset.mem_Icc]
      omega
    refine ⟨insert (z + 1) (Y.erase z), ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx'
      · exact hz1_mem_Icc
      · exact hYsub (Finset.erase_subset z Y hx')
    · have hz1_notErase : z + 1 ∉ Y.erase z :=
        fun hmem ↦ hz1_notMem (Finset.erase_subset z Y hmem)
      have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨z, hzY⟩
      rw [isSTSet_iff, Finset.card_insert_of_notMem hz1_notErase, Finset.card_erase_of_mem hzY,
        Finset.sum_insert hz1_notErase]
      have hsum_erase : z + ∑ x ∈ Y.erase z, x = ∑ x ∈ Y, x :=
        Finset.add_sum_erase Y id hzY
      exact ⟨by omega, by omega⟩

/-- The subset `X_{\min}^{(n)}` consisting of the smallest `n` elements of a finite set of
integers `X` (or all of `X` when `X.card ≤ n`). -/
def minSubsetInt (X : Finset ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.univ.filter (fun i : Fin X.card ↦ i.val < n)).map (X.orderEmbOfFin rfl).toEmbedding

/-- Unfolding equation for `minSubsetInt`. -/
theorem minSubsetInt_def (X : Finset ℤ) (n : ℕ) :
    minSubsetInt X n =
      (Finset.univ.filter (fun i : Fin X.card ↦ i.val < n)).map
        (X.orderEmbOfFin rfl).toEmbedding := by
  rfl

/-- The subset `X_{\max}^{(n)}` consisting of the largest `n` elements of a finite set of
integers `X` (or all of `X` when `X.card ≤ n`). -/
def maxSubsetInt (X : Finset ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.univ.filter (fun i : Fin X.card ↦ X.card - n ≤ i.val)).map
    (X.orderEmbOfFin rfl).toEmbedding

/-- Unfolding equation for `maxSubsetInt`. -/
theorem maxSubsetInt_def (X : Finset ℤ) (n : ℕ) :
    maxSubsetInt X n =
      (Finset.univ.filter (fun i : Fin X.card ↦ X.card - n ≤ i.val)).map
        (X.orderEmbOfFin rfl).toEmbedding := by
  rfl

/-- Taking the smallest `0` elements of a finite integer set yields the empty set. -/
@[simp]
theorem minSubsetInt_zero (X : Finset ℤ) : minSubsetInt X 0 = ∅ := by
  simp [minSubsetInt]

/-- Taking the largest `0` elements of a finite integer set yields the empty set. -/
@[simp]
theorem maxSubsetInt_zero (X : Finset ℤ) : maxSubsetInt X 0 = ∅ := by
  ext x
  simp only [maxSubsetInt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.sub_zero, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro i hi
  exact absurd hi (Nat.not_le_of_lt i.isLt)

private def shiftNatInt (u : ℤ) : ℕ ↪ ℤ :=
  ⟨fun k ↦ u + (k : ℤ), fun _ _ h ↦ by dsimp at h; omega⟩

private lemma shiftNatInt_apply (u : ℤ) (k : ℕ) : shiftNatInt u k = u + (k : ℤ) :=
  rfl

private lemma map_shiftNatInt_Icc {u v : ℤ} (huv : u ≤ v) :
    (Finset.Icc 0 (v - u).toNat).map (shiftNatInt u) = Finset.Icc u v := by
  ext x
  simp only [Finset.mem_map, Finset.mem_Icc, shiftNatInt_apply]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl⟩
    omega
  · rintro ⟨hux, hxv⟩
    exact ⟨(x - u).toNat, ⟨Nat.zero_le _, by omega⟩, by omega⟩

private lemma orderEmbOfFin_map_shiftNatInt (u : ℤ) (A : Finset ℕ) (B : Finset ℤ)
    (hmap : A.map (shiftNatInt u) = B) (hcard : B.card = A.card) :
    ∀ i : Fin B.card,
      B.orderEmbOfFin rfl i = shiftNatInt u (A.orderEmbOfFin rfl (Fin.cast hcard i)) := by
  let g : Fin B.card → ℤ := fun i ↦ shiftNatInt u (A.orderEmbOfFin rfl (Fin.cast hcard i))
  have hg_mem : ∀ i : Fin B.card, g i ∈ B := by
    intro i
    rw [← hmap]
    exact Finset.mem_map.mpr ⟨A.orderEmbOfFin rfl (Fin.cast hcard i),
      A.orderEmbOfFin_mem rfl _, rfl⟩
  have hg_mono : StrictMono g := by
    intro i j hij
    have hlt : A.orderEmbOfFin rfl (Fin.cast hcard i) < A.orderEmbOfFin rfl (Fin.cast hcard j) :=
      (A.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hij)
    simp only [g, shiftNatInt_apply]
    omega
  have hEq : g = ⇑(B.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl hg_mem hg_mono
  intro i
  exact (congrFun hEq i).symm

private lemma minSubsetInt_map_shiftNatInt (u : ℤ) (A : Finset ℕ) (B : Finset ℤ) (s : ℕ)
    (hmap : A.map (shiftNatInt u) = B) :
    minSubsetInt B s = (minSubset A s).map (shiftNatInt u) := by
  have hcard : B.card = A.card := by rw [← hmap, Finset.card_map]
  have hemb := orderEmbOfFin_map_shiftNatInt u A B hmap hcard
  ext x
  simp only [minSubsetInt, minSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨A.orderEmbOfFin rfl (Fin.cast hcard i), ⟨Fin.cast hcard i, hi, rfl⟩, (hemb i).symm⟩
  · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨Fin.cast hcard.symm j, hj, ?_⟩
    rw [hemb]
    simp

private lemma maxSubsetInt_map_shiftNatInt (u : ℤ) (A : Finset ℕ) (B : Finset ℤ) (s : ℕ)
    (hmap : A.map (shiftNatInt u) = B) :
    maxSubsetInt B s = (maxSubset A s).map (shiftNatInt u) := by
  have hcard : B.card = A.card := by rw [← hmap, Finset.card_map]
  have hemb := orderEmbOfFin_map_shiftNatInt u A B hmap hcard
  ext x
  simp only [maxSubsetInt, maxSubset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨A.orderEmbOfFin rfl (Fin.cast hcard i),
      ⟨Fin.cast hcard i, by simp only [Fin.val_cast]; omega, rfl⟩, (hemb i).symm⟩
  · rintro ⟨y, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨Fin.cast hcard.symm j, by simp only [Fin.val_cast]; omega, ?_⟩
    rw [hemb]
    simp

private lemma sum_map_shiftNatInt (u : ℤ) (S : Finset ℕ) :
    ∑ x ∈ S.map (shiftNatInt u), x = (S.card : ℤ) * u + ((∑ k ∈ S, k : ℕ) : ℤ) := by
  rw [Finset.sum_map]
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.card_cons, ih]
    change u + (a : ℤ) + ((s.card : ℤ) * u + ((∑ k ∈ s, k : ℕ) : ℤ)) =
      ((s.card + 1 : ℕ) : ℤ) * u + ((a + ∑ k ∈ s, k : ℕ) : ℤ)
    push_cast
    ring

/-- For any interval of consecutive integers `Finset.Icc u v`, `0 ≤ s ≤ (Finset.Icc u v).card`,
and any target integer sum `t` between the minimum and maximum `s`-subset sums, there exists an
`s`-element subset `Y ⊆ Finset.Icc u v` whose elements sum to `t`. -/
theorem exists_subset_Icc_int_card_sum {u v : ℤ} {s : ℕ} {t : ℤ}
    (hs : s ≤ (Finset.Icc u v).card)
    (hlo : ∑ x ∈ minSubsetInt (Finset.Icc u v) s, x ≤ t)
    (hhi : t ≤ ∑ x ∈ maxSubsetInt (Finset.Icc u v) s, x) :
    ∃ Y ⊆ Finset.Icc u v, Y.card = s ∧ ∑ x ∈ Y, x = t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp only [minSubsetInt_zero, maxSubsetInt_zero, Finset.sum_empty] at hlo hhi
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by rw [Finset.sum_empty]; omega⟩
  · have hne : (Finset.Icc u v).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hs_pos hs)
    rcases hne with ⟨w, hw⟩
    rw [Finset.mem_Icc] at hw
    have huv : u ≤ v := hw.1.trans hw.2
    let A : Finset ℕ := Finset.Icc 0 (v - u).toNat
    have hmap : A.map (shiftNatInt u) = Finset.Icc u v := map_shiftNatInt_Icc huv
    have hcard : (Finset.Icc u v).card = A.card := by rw [← hmap, Finset.card_map]
    have hsA : s ≤ A.card := hcard ▸ hs
    rw [minSubsetInt_map_shiftNatInt u A (Finset.Icc u v) s hmap,
      sum_map_shiftNatInt, card_minSubset hsA] at hlo
    rw [maxSubsetInt_map_shiftNatInt u A (Finset.Icc u v) s hmap,
      sum_map_shiftNatInt, card_maxSubset hsA] at hhi
    let t' : ℕ := (t - (s : ℤ) * u).toNat
    have ht'_cast : (t' : ℤ) = t - (s : ℤ) * u := by
      dsimp [t']
      omega
    have hlo' : ∑ k ∈ minSubset A s, k ≤ t' := by omega
    have hhi' : t' ≤ ∑ k ∈ maxSubset A s, k := by omega
    obtain ⟨Y₀, hY₀sub, hY₀st⟩ := exists_isSTSet_subset_Icc hsA hlo' hhi'
    rw [isSTSet_iff] at hY₀st
    refine ⟨Y₀.map (shiftNatInt u), ?_, ?_, ?_⟩
    · rw [← hmap]
      exact Finset.map_subset_map.mpr hY₀sub
    · rw [Finset.card_map, hY₀st.1]
    · rw [sum_map_shiftNatInt, hY₀st.1, hY₀st.2, ht'_cast]
      ring

end Papers.arxiv_2503_15296

end
