module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins,
   "Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions",
   arXiv:2508.17459 (v1), https://arxiv.org/abs/2508.17459v1.
   Original paper copyright (c) 2025 Brian Hopkins, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Almost-Distinct Integer Partitions: Core Definitions

This module defines the families $S_k(n)$ and $L_k(n)$ of almost-distinct integer partitions of
$n$, in which either the smallest part or the largest part occurs with prescribed multiplicity $k$
and every other part is distinct, on Mathlib's canonical `Nat.Partition n` carrier using
`Nat.Partition.smallestPart` and `Nat.Partition.largestPart`.

## Main declarations

- `Papers.arxiv_2508_17459.mkOfPosList`, `Papers.arxiv_2508_17459.mkOfPosList_def`,
  `Papers.arxiv_2508_17459.mkOfPosList_parts`: constructor of `n.Partition` from a list of
  positive integers summing to `n`.
- `Papers.arxiv_2508_17459.repeatedSmallestDistincts`,
  `Papers.arxiv_2508_17459.repeatedSmallestDistincts_def`,
  `Papers.arxiv_2508_17459.mem_repeatedSmallestDistincts`,
  `Papers.arxiv_2508_17459.repeatedSmallestDistincts_zero_right`,
  `Papers.arxiv_2508_17459.repeatedSmallestDistincts_zero_left`,
  `Papers.arxiv_2508_17459.disjoint_repeatedSmallestDistincts`: finset $S_k(n)$ of partitions of
  $n$ whose smallest part occurs $k$ times and whose remaining parts are distinct.
- `Papers.arxiv_2508_17459.repeatedLargestDistincts`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_def`,
  `Papers.arxiv_2508_17459.mem_repeatedLargestDistincts`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_zero_right`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_zero_left`,
  `Papers.arxiv_2508_17459.disjoint_repeatedLargestDistincts`: finset $L_k(n)$ of partitions of
  $n$ whose largest part occurs $k$ times and whose remaining parts are distinct.
- `Papers.arxiv_2508_17459.distinctsMaxCount`,
  `Papers.arxiv_2508_17459.distinctsMaxCount_succ_right`: bounded-largest-part recurrence for
  computing `(Nat.Partition.distincts n).card` on small values.

## Source correspondence

Source file: `AEBx.tex` (`arXiv:2508.17459v1`):

- Section 1, Definition 1 (line 41): `Papers.arxiv_2508_17459.repeatedSmallestDistincts`.
- Section 3, Definition 2 (line 173): `Papers.arxiv_2508_17459.repeatedLargestDistincts`.
-/

public section

namespace Papers.arxiv_2508_17459

open Nat.Partition

/-! ### Explicit Partition Constructor from Positive Lists -/

/-- Construct an integer partition of `n` directly from a list `l` of positive integers summing
to `n`. -/
@[expose]
def mkOfPosList (n : ℕ) (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n) :
    n.Partition where
  parts := (l : Multiset ℕ)
  parts_pos ha := hpos _ (Multiset.mem_coe.mp ha)
  parts_sum := by rw [Multiset.sum_coe, hsum]

/-- Definitional unfolding of `mkOfPosList`. -/
theorem mkOfPosList_def (n : ℕ) (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n) :
    mkOfPosList n l hpos hsum =
      ⟨(l : Multiset ℕ), fun ha ↦ hpos _ (Multiset.mem_coe.mp ha),
        by rw [Multiset.sum_coe, hsum]⟩ :=
  rfl

@[simp, grind =]
theorem mkOfPosList_parts (n : ℕ) (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n) :
    (mkOfPosList n l hpos hsum).parts = (l : Multiset ℕ) :=
  rfl

/-! ### Partitions with Repeated Smallest or Largest Part and Distinct Other Parts -/

/-- The finset $S_k(n)$ of partitions of a positive integer `n` in which the smallest part occurs
with multiplicity `k` and every other part occurs with multiplicity `1`. For `n = 0`, this finset
is empty. -/
def repeatedSmallestDistincts (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    0 < n ∧ p.parts.count p.smallestPart = k ∧
      ∀ a ∈ p.parts, a ≠ p.smallestPart → p.parts.count a = 1

/-- Definitional unfolding of `repeatedSmallestDistincts`. -/
theorem repeatedSmallestDistincts_def (k n : ℕ) :
    repeatedSmallestDistincts k n =
      Finset.univ.filter fun p ↦
        0 < n ∧ p.parts.count p.smallestPart = k ∧
          ∀ a ∈ p.parts, a ≠ p.smallestPart → p.parts.count a = 1 := by
  rfl

@[simp, grind =]
theorem mem_repeatedSmallestDistincts {k n : ℕ} {p : n.Partition} :
    p ∈ repeatedSmallestDistincts k n ↔
      0 < n ∧ p.parts.count p.smallestPart = k ∧
        ∀ a ∈ p.parts, a ≠ p.smallestPart → p.parts.count a = 1 := by
  simp [repeatedSmallestDistincts_def]

/-- The finset $L_k(n)$ of partitions of a positive integer `n` in which the largest part occurs
with multiplicity `k` and every other part occurs with multiplicity `1`. For `n = 0`, this finset
is empty. -/
def repeatedLargestDistincts (k n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦
    0 < n ∧ p.parts.count p.largestPart = k ∧
      ∀ a ∈ p.parts, a ≠ p.largestPart → p.parts.count a = 1

/-- Definitional unfolding of `repeatedLargestDistincts`. -/
theorem repeatedLargestDistincts_def (k n : ℕ) :
    repeatedLargestDistincts k n =
      Finset.univ.filter fun p ↦
        0 < n ∧ p.parts.count p.largestPart = k ∧
          ∀ a ∈ p.parts, a ≠ p.largestPart → p.parts.count a = 1 := by
  rfl

@[simp, grind =]
theorem mem_repeatedLargestDistincts {k n : ℕ} {p : n.Partition} :
    p ∈ repeatedLargestDistincts k n ↔
      0 < n ∧ p.parts.count p.largestPart = k ∧
        ∀ a ∈ p.parts, a ≠ p.largestPart → p.parts.count a = 1 := by
  simp [repeatedLargestDistincts_def]

/-! ### Boundary Vanishing and Disjointness -/

@[simp]
theorem repeatedSmallestDistincts_zero_right (k : ℕ) :
    repeatedSmallestDistincts k 0 = ∅ := by
  ext p
  simp

@[simp]
theorem repeatedSmallestDistincts_zero_left (n : ℕ) :
    repeatedSmallestDistincts 0 n = ∅ := by
  ext p
  simp only [mem_repeatedSmallestDistincts, Multiset.count_eq_zero, Finset.notMem_empty,
    iff_false, not_and]
  intro hn hnotMem _
  exact hnotMem (smallestPart_mem_parts hn p)

@[simp]
theorem repeatedLargestDistincts_zero_right (k : ℕ) :
    repeatedLargestDistincts k 0 = ∅ := by
  ext p
  simp

@[simp]
theorem repeatedLargestDistincts_zero_left (n : ℕ) :
    repeatedLargestDistincts 0 n = ∅ := by
  ext p
  simp only [mem_repeatedLargestDistincts, Multiset.count_eq_zero, Finset.notMem_empty,
    iff_false, not_and]
  intro hn hnotMem _
  exact hnotMem (largestPart_mem_parts hn p)

/-- Partitions in `repeatedSmallestDistincts k₁ n` and `repeatedSmallestDistincts k₂ n` are
disjoint whenever `k₁ ≠ k₂`. -/
theorem disjoint_repeatedSmallestDistincts {k₁ k₂ n : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (repeatedSmallestDistincts k₁ n) (repeatedSmallestDistincts k₂ n) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_repeatedSmallestDistincts] at hp₁ hp₂
  exact hne (hp₁.2.1.symm.trans hp₂.2.1)

/-- Partitions in `repeatedLargestDistincts k₁ n` and `repeatedLargestDistincts k₂ n` are
disjoint whenever `k₁ ≠ k₂`. -/
theorem disjoint_repeatedLargestDistincts {k₁ k₂ n : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (repeatedLargestDistincts k₁ n) (repeatedLargestDistincts k₂ n) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_repeatedLargestDistincts] at hp₁ hp₂
  exact hne (hp₁.2.1.symm.trans hp₂.2.1)

/-- Recurrence counting strict partitions of `n` with all parts at most `m`. -/
@[expose]
def distinctsMaxCount : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | n, m + 1 =>
    distinctsMaxCount n m +
      if m + 1 ≤ n then distinctsMaxCount (n - (m + 1)) m else 0

/-- Recurrence step for `distinctsMaxCount` at `m + 1`. -/
theorem distinctsMaxCount_succ_right (n m : ℕ) :
    distinctsMaxCount n (m + 1) =
      distinctsMaxCount n m +
        if m + 1 ≤ n then distinctsMaxCount (n - (m + 1)) m else 0 := by
  cases n <;> rfl

end Papers.arxiv_2508_17459
