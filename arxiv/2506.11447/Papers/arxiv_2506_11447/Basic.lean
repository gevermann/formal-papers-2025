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

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Enumerative.SchurPartition.ModSix

/-!
# Partitions with Unique Largest Part: Predicates, Finsets, and Vanishing Bounds

Core definitions and foundational properties for partitions with a unique largest part whose
remaining parts partition that largest part (`\Lambda`-partitions) and their restricted families
`\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`, and `\Lambda_6` on Mathlib's canonical
`Nat.Partition n`, formalized under standard Lean axioms.

For a partition `p : n.Partition`, `IsUniqueLargestSum p` requires `p.parts.count p.largestPart = 1`
and `(p.parts.erase p.largestPart).sum = p.largestPart`. Every such partition has positive even
total sum `n = 2 * p.largestPart`.

## Main declarations

- `Papers.arxiv_2506_11447.IsUniqueLargestSum`,
  `Papers.arxiv_2506_11447.isUniqueLargestSum_def`,
  `Papers.arxiv_2506_11447.isUniqueLargestSum_iff`,
  `Papers.arxiv_2506_11447.instDecidableIsUniqueLargestSum`,
  `Papers.arxiv_2506_11447.not_isUniqueLargestSum_zero`,
  `Papers.arxiv_2506_11447.isUniqueLargestSum_iff_two_mul`,
  `Papers.arxiv_2506_11447.IsUniqueLargestSum.pos`,
  `Papers.arxiv_2506_11447.IsUniqueLargestSum.largestPart_pos`,
  `Papers.arxiv_2506_11447.IsUniqueLargestSum.even`,
  `Papers.arxiv_2506_11447.not_isUniqueLargestSum_of_odd`,
  `Papers.arxiv_2506_11447.IsUniqueLargestSum.lt_largestPart_of_mem_erase`,
  `Papers.arxiv_2506_11447.IsUniqueLargestSum.largestPart_eq_of_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestPartitions`,
  `Papers.arxiv_2506_11447.uniqueLargestCount`:
  `\Lambda`-partition predicate, finset, and counting function `\rho(n)`.
- `Papers.arxiv_2506_11447.uniqueLargestDistincts`,
  `Papers.arxiv_2506_11447.uniqueLargestDistinctCount`,
  `Papers.arxiv_2506_11447.mem_uniqueLargestDistincts_iff_parts_nodup`,
  `Papers.arxiv_2506_11447.uniqueLargestOdds`,
  `Papers.arxiv_2506_11447.uniqueLargestOddCount`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistincts`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount`,
  `Papers.arxiv_2506_11447.modThreeDistincts`,
  `Papers.arxiv_2506_11447.uniqueLargestModThreeDistincts`,
  `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctCount`,
  `Papers.arxiv_2506_11447.uniqueLargestModSix`,
  `Papers.arxiv_2506_11447.uniqueLargestModSixCount`:
  restricted variants `\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`, `\Lambda_6` and
  `dp_3`, together with vanishing at `0` and odd integers and partition-count upper bounds.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- Section 1 (`\Lambda` definition and even total sum `2 \ell`): `IsUniqueLargestSum`,
  `isUniqueLargestSum_iff_two_mul`, `IsUniqueLargestSum.even`, `uniqueLargestPartitions`,
  `uniqueLargestCount`.
- Section 1 variants `\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`, `\Lambda_6`:
  `uniqueLargestDistincts`, `uniqueLargestOdds`, `uniqueLargestOddDistincts`,
  `uniqueLargestModThreeDistincts`, `uniqueLargestModSix` and their counting functions.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition
open scoped Finset

/-! ### Section 1: Core Predicate, Finset, and Count for Unique-Largest-Sum Partitions -/

/-- A partition `p` of `n` satisfies `IsUniqueLargestSum` (`\Lambda`) if its largest part appears
with multiplicity `1` and the remaining parts sum to `p.largestPart`. -/
def IsUniqueLargestSum {n : ℕ} (p : n.Partition) : Prop :=
  p.parts.count p.largestPart = 1 ∧ (p.parts.erase p.largestPart).sum = p.largestPart

/-- Definitional characterization of `IsUniqueLargestSum`. -/
theorem isUniqueLargestSum_def {n : ℕ} (p : n.Partition) :
    IsUniqueLargestSum p ↔
      p.parts.count p.largestPart = 1 ∧ (p.parts.erase p.largestPart).sum = p.largestPart :=
  Iff.rfl

/-- Logical equivalence unfolding `IsUniqueLargestSum`. -/
@[simp, grind =]
theorem isUniqueLargestSum_iff {n : ℕ} {p : n.Partition} :
    IsUniqueLargestSum p ↔
      p.parts.count p.largestPart = 1 ∧ (p.parts.erase p.largestPart).sum = p.largestPart :=
  Iff.rfl

/-- Decidability instance for `IsUniqueLargestSum`. -/
instance instDecidableIsUniqueLargestSum {n : ℕ} (p : n.Partition) :
    Decidable (IsUniqueLargestSum p) :=
  inferInstanceAs
    (Decidable
      (p.parts.count p.largestPart = 1 ∧ (p.parts.erase p.largestPart).sum = p.largestPart))

/-- The empty partition of `0` does not satisfy `IsUniqueLargestSum`. -/
theorem not_isUniqueLargestSum_zero (p : (0 : ℕ).Partition) : ¬ IsUniqueLargestSum p := by
  rw [isUniqueLargestSum_iff, partition_zero_parts, Multiset.count_zero]
  omega

/-- A partition `p` of `n` satisfies `IsUniqueLargestSum` if and only if its largest part occurs
with multiplicity `1` and `n = 2 * p.largestPart`. -/
theorem isUniqueLargestSum_iff_two_mul {n : ℕ} {p : n.Partition} :
    IsUniqueLargestSum p ↔ p.parts.count p.largestPart = 1 ∧ n = 2 * p.largestPart := by
  rw [isUniqueLargestSum_iff]
  constructor
  · rintro ⟨hcnt, hsum⟩
    have hmem : p.largestPart ∈ p.parts := Multiset.count_pos.mp (by omega)
    have hsplit := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, p.parts_sum] at hsplit
    exact ⟨hcnt, by omega⟩
  · rintro ⟨hcnt, hn⟩
    have hmem : p.largestPart ∈ p.parts := Multiset.count_pos.mp (by omega)
    have hsplit := congrArg Multiset.sum (Multiset.cons_erase hmem)
    rw [Multiset.sum_cons, p.parts_sum] at hsplit
    exact ⟨hcnt, by omega⟩

/-- Every partition satisfying `IsUniqueLargestSum` partitions a strictly positive integer. -/
theorem IsUniqueLargestSum.pos {n : ℕ} {p : n.Partition} (hp : IsUniqueLargestSum p) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hp (not_isUniqueLargestSum_zero p)
  · exact hn

/-- Every partition satisfying `IsUniqueLargestSum` has a strictly positive largest part. -/
theorem IsUniqueLargestSum.largestPart_pos {n : ℕ} {p : n.Partition}
    (hp : IsUniqueLargestSum p) : 0 < p.largestPart :=
  Nat.Partition.largestPart_pos hp.pos p

/-- Every partition satisfying `IsUniqueLargestSum` partitions an even integer. -/
theorem IsUniqueLargestSum.even {n : ℕ} {p : n.Partition} (hp : IsUniqueLargestSum p) :
    Even n := by
  obtain ⟨_, hn⟩ := isUniqueLargestSum_iff_two_mul.mp hp
  exact ⟨p.largestPart, by omega⟩

/-- No partition of an odd integer satisfies `IsUniqueLargestSum`. -/
theorem not_isUniqueLargestSum_of_odd {n : ℕ} (hn : Odd n) (p : n.Partition) :
    ¬ IsUniqueLargestSum p :=
  fun hp ↦ Nat.not_even_iff_odd.mpr hn hp.even

/-- Every remaining part of a partition satisfying `IsUniqueLargestSum` is strictly smaller than
`p.largestPart`. -/
theorem IsUniqueLargestSum.lt_largestPart_of_mem_erase {n : ℕ} {p : n.Partition}
    (hp : IsUniqueLargestSum p) {x : ℕ} (hx : x ∈ p.parts.erase p.largestPart) :
    x < p.largestPart := by
  have hmem : x ∈ p.parts := Multiset.mem_of_mem_erase hx
  have hle : x ≤ p.largestPart := le_largestPart_of_mem hmem
  have hne : x ≠ p.largestPart := by
    rintro rfl
    have hcnt_erase : 0 < (p.parts.erase p.largestPart).count p.largestPart :=
      Multiset.count_pos.mpr hx
    rw [Multiset.count_erase_self] at hcnt_erase
    have hcnt := (isUniqueLargestSum_iff.mp hp).1
    omega
  exact lt_of_le_of_ne hle hne

/-- For a partition `p` of `2 * m` satisfying `IsUniqueLargestSum`, `p.largestPart = m`. -/
theorem IsUniqueLargestSum.largestPart_eq_of_two_mul {m : ℕ} {p : (2 * m).Partition}
    (hp : IsUniqueLargestSum p) : p.largestPart = m := by
  obtain ⟨_, hm⟩ := isUniqueLargestSum_iff_two_mul.mp hp
  omega

/-- The finset of partitions of `n` satisfying `IsUniqueLargestSum` (`\Lambda(n)`). -/
def uniqueLargestPartitions (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsUniqueLargestSum

/-- Definitional expansion of `uniqueLargestPartitions`. -/
theorem uniqueLargestPartitions_def (n : ℕ) :
    uniqueLargestPartitions n = Finset.univ.filter IsUniqueLargestSum :=
  rfl

/-- Membership in `uniqueLargestPartitions n` is equivalent to `IsUniqueLargestSum`. -/
@[simp, grind =]
theorem mem_uniqueLargestPartitions {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestPartitions n ↔ IsUniqueLargestSum p := by
  simp [uniqueLargestPartitions_def]

/-- The number `\rho(n)` of partitions of `n` satisfying `IsUniqueLargestSum`. -/
def uniqueLargestCount (n : ℕ) : ℕ :=
  #(uniqueLargestPartitions n)

/-- Definitional expansion of `uniqueLargestCount`. -/
theorem uniqueLargestCount_def (n : ℕ) :
    uniqueLargestCount n = #(uniqueLargestPartitions n) :=
  rfl

/-! ### Section 2: Restricted Variants `\Lambda_d`, `\Lambda_o`, `\Lambda_{od}`, `\Lambda_3`,
`\Lambda_6` -/

/-- The finset `\Lambda_d(n)` of `\Lambda`-partitions of `n` with distinct remaining parts. -/
def uniqueLargestDistincts (n : ℕ) : Finset n.Partition :=
  {p ∈ uniqueLargestPartitions n | (p.parts.erase p.largestPart).Nodup}

/-- Definitional expansion of `uniqueLargestDistincts`. -/
theorem uniqueLargestDistincts_def (n : ℕ) :
    uniqueLargestDistincts n =
      {p ∈ uniqueLargestPartitions n | (p.parts.erase p.largestPart).Nodup} :=
  rfl

/-- Membership characterization for `uniqueLargestDistincts`. -/
@[simp, grind =]
theorem mem_uniqueLargestDistincts {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestDistincts n ↔
      IsUniqueLargestSum p ∧ (p.parts.erase p.largestPart).Nodup := by
  simp [uniqueLargestDistincts_def]

/-- A partition `p` belongs to `\Lambda_d(n)` if and only if `IsUniqueLargestSum p` and all
parts of `p` are pairwise distinct. -/
theorem mem_uniqueLargestDistincts_iff_parts_nodup {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestDistincts n ↔ IsUniqueLargestSum p ∧ p.parts.Nodup := by
  rw [mem_uniqueLargestDistincts]
  refine and_congr_right fun hp ↦ ?_
  have hcnt : p.parts.count p.largestPart = 1 := (isUniqueLargestSum_iff.mp hp).1
  have hmem : p.largestPart ∈ p.parts := Multiset.count_pos.mp (by omega)
  have hnot : p.largestPart ∉ p.parts.erase p.largestPart := by
    intro hin
    have hpos := Multiset.count_pos.mpr hin
    rw [Multiset.count_erase_self] at hpos
    omega
  have hsplit : p.parts = p.largestPart ::ₘ (p.parts.erase p.largestPart) :=
    (Multiset.cons_erase hmem).symm
  conv_rhs => rw [hsplit, Multiset.nodup_cons]
  exact ⟨fun h ↦ ⟨hnot, h⟩, And.right⟩

/-- The counting function `\rho_d(n)` of `\Lambda_d`-partitions of `n`. -/
def uniqueLargestDistinctCount (n : ℕ) : ℕ :=
  #(uniqueLargestDistincts n)

/-- Definitional expansion of `uniqueLargestDistinctCount`. -/
theorem uniqueLargestDistinctCount_def (n : ℕ) :
    uniqueLargestDistinctCount n = #(uniqueLargestDistincts n) :=
  rfl

/-- The finset `\Lambda_o(n)` of `\Lambda`-partitions of `n` whose remaining parts are odd. -/
def uniqueLargestOdds (n : ℕ) : Finset n.Partition :=
  {p ∈ uniqueLargestPartitions n | ∀ x ∈ p.parts.erase p.largestPart, ¬ Even x}

/-- Definitional expansion of `uniqueLargestOdds`. -/
theorem uniqueLargestOdds_def (n : ℕ) :
    uniqueLargestOdds n =
      {p ∈ uniqueLargestPartitions n | ∀ x ∈ p.parts.erase p.largestPart, ¬ Even x} :=
  rfl

/-- Membership characterization for `uniqueLargestOdds`. -/
@[simp, grind =]
theorem mem_uniqueLargestOdds {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestOdds n ↔
      IsUniqueLargestSum p ∧ ∀ x ∈ p.parts.erase p.largestPart, ¬ Even x := by
  simp [uniqueLargestOdds_def]

/-- The counting function `\rho_o(n)` of `\Lambda_o`-partitions of `n`. -/
def uniqueLargestOddCount (n : ℕ) : ℕ :=
  #(uniqueLargestOdds n)

/-- Definitional expansion of `uniqueLargestOddCount`. -/
theorem uniqueLargestOddCount_def (n : ℕ) :
    uniqueLargestOddCount n = #(uniqueLargestOdds n) :=
  rfl

/-- The finset `\Lambda_{od}(n)` of `\Lambda`-partitions of `n` whose remaining parts are odd and
distinct. -/
def uniqueLargestOddDistincts (n : ℕ) : Finset n.Partition :=
  uniqueLargestOdds n ∩ uniqueLargestDistincts n

/-- Definitional expansion of `uniqueLargestOddDistincts`. -/
theorem uniqueLargestOddDistincts_def (n : ℕ) :
    uniqueLargestOddDistincts n = uniqueLargestOdds n ∩ uniqueLargestDistincts n :=
  rfl

/-- Membership characterization for `uniqueLargestOddDistincts`. -/
@[simp, grind =]
theorem mem_uniqueLargestOddDistincts {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestOddDistincts n ↔
      IsUniqueLargestSum p ∧
        (∀ x ∈ p.parts.erase p.largestPart, ¬ Even x) ∧
        (p.parts.erase p.largestPart).Nodup := by
  simp [uniqueLargestOddDistincts_def]
  tauto

/-- The counting function `\rho_{od}(n)` of `\Lambda_{od}`-partitions of `n`. -/
def uniqueLargestOddDistinctCount (n : ℕ) : ℕ :=
  #(uniqueLargestOddDistincts n)

/-- Definitional expansion of `uniqueLargestOddDistinctCount`. -/
theorem uniqueLargestOddDistinctCount_def (n : ℕ) :
    uniqueLargestOddDistinctCount n = #(uniqueLargestOddDistincts n) :=
  rfl

/-- The finset of partitions of `m` into distinct parts congruent to `1` or `2` modulo `3`, whose
cardinality is `dp_3(m)`. -/
def modThreeDistincts (m : ℕ) : Finset m.Partition :=
  restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m

/-- Definitional expansion of `modThreeDistincts`. -/
theorem modThreeDistincts_def (m : ℕ) :
    modThreeDistincts m = restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m :=
  rfl

/-- Membership characterization for `modThreeDistincts`. -/
@[simp, grind =]
theorem mem_modThreeDistincts {m : ℕ} {q : m.Partition} :
    q ∈ modThreeDistincts m ↔
      (∀ x ∈ q.parts, x % 3 = 1 ∨ x % 3 = 2) ∧ q.parts.Nodup := by
  simp [modThreeDistincts_def, restricted, distincts]

/-- The finset `\Lambda_3(n)` of `\Lambda`-partitions of `n` whose remaining parts are distinct
and congruent to `1` or `2` modulo `3`. -/
def uniqueLargestModThreeDistincts (n : ℕ) : Finset n.Partition :=
  {p ∈ uniqueLargestPartitions n |
    (p.parts.erase p.largestPart).Nodup ∧
      ∀ x ∈ p.parts.erase p.largestPart, x % 3 = 1 ∨ x % 3 = 2}

/-- Definitional expansion of `uniqueLargestModThreeDistincts`. -/
theorem uniqueLargestModThreeDistincts_def (n : ℕ) :
    uniqueLargestModThreeDistincts n =
      {p ∈ uniqueLargestPartitions n |
        (p.parts.erase p.largestPart).Nodup ∧
          ∀ x ∈ p.parts.erase p.largestPart, x % 3 = 1 ∨ x % 3 = 2} :=
  rfl

/-- Membership characterization for `uniqueLargestModThreeDistincts`. -/
@[simp, grind =]
theorem mem_uniqueLargestModThreeDistincts {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestModThreeDistincts n ↔
      IsUniqueLargestSum p ∧
        (p.parts.erase p.largestPart).Nodup ∧
        ∀ x ∈ p.parts.erase p.largestPart, x % 3 = 1 ∨ x % 3 = 2 := by
  simp [uniqueLargestModThreeDistincts_def]

/-- The counting function `\rho_3(n)` of `\Lambda_3`-partitions of `n`. -/
def uniqueLargestModThreeDistinctCount (n : ℕ) : ℕ :=
  #(uniqueLargestModThreeDistincts n)

/-- Definitional expansion of `uniqueLargestModThreeDistinctCount`. -/
theorem uniqueLargestModThreeDistinctCount_def (n : ℕ) :
    uniqueLargestModThreeDistinctCount n = #(uniqueLargestModThreeDistincts n) :=
  rfl

/-- The finset `\Lambda_6(n)` of `\Lambda`-partitions of `n` whose remaining parts are congruent
to `1` or `5` modulo `6`. -/
def uniqueLargestModSix (n : ℕ) : Finset n.Partition :=
  {p ∈ uniqueLargestPartitions n |
    ∀ x ∈ p.parts.erase p.largestPart, x % 6 = 1 ∨ x % 6 = 5}

/-- Definitional expansion of `uniqueLargestModSix`. -/
theorem uniqueLargestModSix_def (n : ℕ) :
    uniqueLargestModSix n =
      {p ∈ uniqueLargestPartitions n |
        ∀ x ∈ p.parts.erase p.largestPart, x % 6 = 1 ∨ x % 6 = 5} :=
  rfl

/-- Membership characterization for `uniqueLargestModSix`. -/
@[simp, grind =]
theorem mem_uniqueLargestModSix {n : ℕ} {p : n.Partition} :
    p ∈ uniqueLargestModSix n ↔
      IsUniqueLargestSum p ∧ ∀ x ∈ p.parts.erase p.largestPart, x % 6 = 1 ∨ x % 6 = 5 := by
  simp [uniqueLargestModSix_def]

/-- The counting function `\rho_6(n)` of `\Lambda_6`-partitions of `n`. -/
def uniqueLargestModSixCount (n : ℕ) : ℕ :=
  #(uniqueLargestModSix n)

/-- Definitional expansion of `uniqueLargestModSixCount`. -/
theorem uniqueLargestModSixCount_def (n : ℕ) :
    uniqueLargestModSixCount n = #(uniqueLargestModSix n) :=
  rfl

/-! ### Section 3: Vanishing at Zero and Odd Integers, and Partition Upper Bounds -/

private theorem card_eq_zero_of_subset_uniqueLargest {n : ℕ} {s : Finset n.Partition}
    (hs : s ⊆ uniqueLargestPartitions n) (hempty : uniqueLargestPartitions n = ∅) :
    #s = 0 := by
  rw [hempty, Finset.subset_empty] at hs
  rw [hs, Finset.card_empty]

private theorem uniqueLargestPartitions_zero : uniqueLargestPartitions 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact not_isUniqueLargestSum_zero p (mem_uniqueLargestPartitions.mp hp)

private theorem uniqueLargestPartitions_eq_empty_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestPartitions n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  exact not_isUniqueLargestSum_of_odd hn p (mem_uniqueLargestPartitions.mp hp)

/-- At `n = 0`, `uniqueLargestCount 0 = 0`. -/
@[simp]
theorem uniqueLargestCount_zero : uniqueLargestCount 0 = 0 := by
  rw [uniqueLargestCount_def, uniqueLargestPartitions_zero, Finset.card_empty]

/-- For every odd `n`, `uniqueLargestCount n = 0`. -/
theorem uniqueLargestCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) : uniqueLargestCount n = 0 := by
  rw [uniqueLargestCount_def, uniqueLargestPartitions_eq_empty_of_odd hn, Finset.card_empty]

/-- For every `m : ℕ`, `uniqueLargestCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestCount_two_mul_add_one (m : ℕ) : uniqueLargestCount (2 * m + 1) = 0 :=
  uniqueLargestCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestCount_le_card_partition (n : ℕ) :
    uniqueLargestCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

/-- At `n = 0`, `uniqueLargestDistinctCount 0 = 0`. -/
@[simp]
theorem uniqueLargestDistinctCount_zero : uniqueLargestDistinctCount 0 = 0 :=
  card_eq_zero_of_subset_uniqueLargest (Finset.filter_subset _ _) uniqueLargestPartitions_zero

/-- For every odd `n`, `uniqueLargestDistinctCount n = 0`. -/
theorem uniqueLargestDistinctCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestDistinctCount n = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.filter_subset _ _) (uniqueLargestPartitions_eq_empty_of_odd hn)

/-- For every `m : ℕ`, `uniqueLargestDistinctCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestDistinctCount_two_mul_add_one (m : ℕ) :
    uniqueLargestDistinctCount (2 * m + 1) = 0 :=
  uniqueLargestDistinctCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestDistinctCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestDistinctCount_le_card_partition (n : ℕ) :
    uniqueLargestDistinctCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

/-- At `n = 0`, `uniqueLargestOddCount 0 = 0`. -/
@[simp]
theorem uniqueLargestOddCount_zero : uniqueLargestOddCount 0 = 0 :=
  card_eq_zero_of_subset_uniqueLargest (Finset.filter_subset _ _) uniqueLargestPartitions_zero

/-- For every odd `n`, `uniqueLargestOddCount n = 0`. -/
theorem uniqueLargestOddCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestOddCount n = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.filter_subset _ _) (uniqueLargestPartitions_eq_empty_of_odd hn)

/-- For every `m : ℕ`, `uniqueLargestOddCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestOddCount_two_mul_add_one (m : ℕ) :
    uniqueLargestOddCount (2 * m + 1) = 0 :=
  uniqueLargestOddCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestOddCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestOddCount_le_card_partition (n : ℕ) :
    uniqueLargestOddCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

/-- At `n = 0`, `uniqueLargestOddDistinctCount 0 = 0`. -/
@[simp]
theorem uniqueLargestOddDistinctCount_zero : uniqueLargestOddDistinctCount 0 = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) uniqueLargestPartitions_zero

/-- For every odd `n`, `uniqueLargestOddDistinctCount n = 0`. -/
theorem uniqueLargestOddDistinctCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestOddDistinctCount n = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _))
    (uniqueLargestPartitions_eq_empty_of_odd hn)

/-- For every `m : ℕ`, `uniqueLargestOddDistinctCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestOddDistinctCount_two_mul_add_one (m : ℕ) :
    uniqueLargestOddDistinctCount (2 * m + 1) = 0 :=
  uniqueLargestOddDistinctCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestOddDistinctCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestOddDistinctCount_le_card_partition (n : ℕ) :
    uniqueLargestOddDistinctCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

/-- At `n = 0`, `uniqueLargestModThreeDistinctCount 0 = 0`. -/
@[simp]
theorem uniqueLargestModThreeDistinctCount_zero : uniqueLargestModThreeDistinctCount 0 = 0 :=
  card_eq_zero_of_subset_uniqueLargest (Finset.filter_subset _ _) uniqueLargestPartitions_zero

/-- For every odd `n`, `uniqueLargestModThreeDistinctCount n = 0`. -/
theorem uniqueLargestModThreeDistinctCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestModThreeDistinctCount n = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.filter_subset _ _) (uniqueLargestPartitions_eq_empty_of_odd hn)

/-- For every `m : ℕ`, `uniqueLargestModThreeDistinctCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestModThreeDistinctCount_two_mul_add_one (m : ℕ) :
    uniqueLargestModThreeDistinctCount (2 * m + 1) = 0 :=
  uniqueLargestModThreeDistinctCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestModThreeDistinctCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestModThreeDistinctCount_le_card_partition (n : ℕ) :
    uniqueLargestModThreeDistinctCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

/-- At `n = 0`, `uniqueLargestModSixCount 0 = 0`. -/
@[simp]
theorem uniqueLargestModSixCount_zero : uniqueLargestModSixCount 0 = 0 :=
  card_eq_zero_of_subset_uniqueLargest (Finset.filter_subset _ _) uniqueLargestPartitions_zero

/-- For every odd `n`, `uniqueLargestModSixCount n = 0`. -/
theorem uniqueLargestModSixCount_eq_zero_of_odd {n : ℕ} (hn : Odd n) :
    uniqueLargestModSixCount n = 0 :=
  card_eq_zero_of_subset_uniqueLargest
    (Finset.filter_subset _ _) (uniqueLargestPartitions_eq_empty_of_odd hn)

/-- For every `m : ℕ`, `uniqueLargestModSixCount (2 * m + 1) = 0`. -/
@[simp]
theorem uniqueLargestModSixCount_two_mul_add_one (m : ℕ) :
    uniqueLargestModSixCount (2 * m + 1) = 0 :=
  uniqueLargestModSixCount_eq_zero_of_odd (Nat.odd_iff.mpr (by omega))

/-- For every `n : ℕ`, `uniqueLargestModSixCount n ≤ Fintype.card n.Partition`. -/
theorem uniqueLargestModSixCount_le_card_partition (n : ℕ) :
    uniqueLargestModSixCount n ≤ Fintype.card n.Partition :=
  Finset.card_le_univ _

end Papers.arxiv_2506_11447
