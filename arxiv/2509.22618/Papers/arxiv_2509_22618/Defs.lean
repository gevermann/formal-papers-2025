module

/- Source paper attribution (adapted work):
   Adapted from: A. David Christopher, "The Number of Parts in the (Distinct) Partitions with
   Parts from a Set", arXiv:2509.22618 (v1), https://arxiv.org/abs/2509.22618 (published in
   Integers, Vol. 21 (2021), #A41).
   Copyright (c) 2025 A. David Christopher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv-2509.22618/README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import PaperLib.Data.Nat.Popcount
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Basic Definitions for Partitions, Divisor Sums, and Carlitz Compositions

This module defines the partition counting functions, total-part-count functions, divisor-sum
functions, pentagonal coefficients, and Carlitz composition counts used to formalize
A. David Christopher's *The Number of Parts in the (Distinct) Partitions with Parts from a Set*
(`arXiv:2509.22618v1`), building on `Nat.Partition`, `Composition`,
`Nat.Partition.restrictedCount`, `Nat.popcount`, `Finset.equivBitIndices`,
`PowerSeries.pentagonalSeries`, `ArithmeticFunction.sigma`,
`ArithmeticFunction.cardDistinctFactors`, and `padicValNat`.

## Main declarations

* Standard part sets: `Papers.«arxiv-2509.22618».binaryPartSet`,
  `Papers.«arxiv-2509.22618».primePowPartSet`, `Papers.«arxiv-2509.22618».primePartSet`.
* Restricted and distinct partition finsets and counts:
  `Papers.«arxiv-2509.22618».restrictedFinset`, `Papers.«arxiv-2509.22618».card_restrictedFinset`,
  `Papers.«arxiv-2509.22618».restrictedCount_Ioi_zero`, `Papers.«arxiv-2509.22618».binaryCount`,
  `Papers.«arxiv-2509.22618».distinctFinset`, `Papers.«arxiv-2509.22618».distinctCount`,
  `Papers.«arxiv-2509.22618».evenRestrictedCount`,
  `Papers.«arxiv-2509.22618».oddRestrictedCount`,
  `Papers.«arxiv-2509.22618».oddRestrictedCount_Ioi_zero_one`,
  `Papers.«arxiv-2509.22618».not_forall_oddRestrictedCount_eq_zero`,
  `Papers.«arxiv-2509.22618».evenDistinctCount`, `Papers.«arxiv-2509.22618».oddDistinctCount`.
* Total and per-part occurrence counts: `Papers.«arxiv-2509.22618».numParts`,
  `Papers.«arxiv-2509.22618».numPartsDistinct`, `Papers.«arxiv-2509.22618».partCount`,
  `Papers.«arxiv-2509.22618».partCountDistinct`,
  `Papers.«arxiv-2509.22618».partCount_eq_sum_restrictedCount_sdiff`,
  `Papers.«arxiv-2509.22618».partCountDistinct_eq_distinctCount_sdiff`.
* Pentagonal coefficients: `Papers.«arxiv-2509.22618».pentagonalCoeff`.
* Divisor-sum functions and specializations: `Papers.«arxiv-2509.22618».tauOn`,
  `Papers.«arxiv-2509.22618».tauSignedOn`, `Papers.«arxiv-2509.22618».sigmaOn`,
  `Papers.«arxiv-2509.22618».sigmaSignedOn`, `Papers.«arxiv-2509.22618».tauOn_primePartSet`,
  `Papers.«arxiv-2509.22618».tauOn_primePowPartSet`,
  `Papers.«arxiv-2509.22618».sigmaOn_binaryPartSet`,
  `Papers.«arxiv-2509.22618».tauSignedOn_binaryPartSet`.
* Binary distinct partitions and Hamming weight:
  `Papers.«arxiv-2509.22618».binaryDistinctPartition`,
  `Papers.«arxiv-2509.22618».distinctFinset_binaryPartSet`,
  `Papers.«arxiv-2509.22618».distinctCount_binaryPartSet`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_binaryPartSet`,
  `Papers.«arxiv-2509.22618».evenDistinctCount_sub_oddDistinctCount_binaryPartSet`.
* Binary and Carlitz compositions: `Papers.«arxiv-2509.22618».binaryCompositionFinset`,
  `Papers.«arxiv-2509.22618».binaryCompositionCount`, `Papers.«arxiv-2509.22618».IsCarlitz`,
  `Papers.«arxiv-2509.22618».isCarlitz_iff_getElem`, `Papers.«arxiv-2509.22618».carlitzFinset`,
  `Papers.«arxiv-2509.22618».carlitzCount`, `Papers.«arxiv-2509.22618».carlitzBinaryFinset`,
  `Papers.«arxiv-2509.22618».carlitzBinaryCount`,
  `Papers.«arxiv-2509.22618».carlitzFirstFinset`, `Papers.«arxiv-2509.22618».carlitzFirstCount`,
  `Papers.«arxiv-2509.22618».sum_carlitzFirstCount_eq_carlitzCount`,
  `Papers.«arxiv-2509.22618».carlitzFirstCount_add_self`.

## Source correspondence

Source file: `manuscript-new.tex`:

* Section 1, lines 41--55 (Definition 1): `Papers.«arxiv-2509.22618».binaryPartSet`,
  `Papers.«arxiv-2509.22618».binaryCount`,
  `Papers.«arxiv-2509.22618».binaryCompositionFinset`,
  `Papers.«arxiv-2509.22618».binaryCompositionCount`,
  `Papers.«arxiv-2509.22618».distinctFinset`,
  `Papers.«arxiv-2509.22618».IsCarlitz`, `Papers.«arxiv-2509.22618».isCarlitz_iff_getElem`,
  `Papers.«arxiv-2509.22618».carlitzFinset`, `Papers.«arxiv-2509.22618».carlitzCount`,
  `Papers.«arxiv-2509.22618».carlitzBinaryFinset`,
  `Papers.«arxiv-2509.22618».carlitzBinaryCount`.
* Section 1, lines 57--65 (Definition 2): `Papers.«arxiv-2509.22618».numParts`,
  `Papers.«arxiv-2509.22618».numPartsDistinct`.
* Section 1, lines 67--89 (Definition 3): `Papers.«arxiv-2509.22618».restrictedFinset`,
  `Papers.«arxiv-2509.22618».distinctCount`, `Papers.«arxiv-2509.22618».evenRestrictedCount`,
  `Papers.«arxiv-2509.22618».oddRestrictedCount`, `Papers.«arxiv-2509.22618».evenDistinctCount`,
  `Papers.«arxiv-2509.22618».oddDistinctCount`, `Papers.«arxiv-2509.22618».tauOn`,
  `Papers.«arxiv-2509.22618».tauSignedOn`, `Papers.«arxiv-2509.22618».sigmaOn`,
  `Papers.«arxiv-2509.22618».sigmaSignedOn`.
* Section 1, line 103 (Eq. (3) initial condition):
  `Papers.«arxiv-2509.22618».oddRestrictedCount_zero`,
  `Papers.«arxiv-2509.22618».oddRestrictedCount_Ioi_zero_one`,
  `Papers.«arxiv-2509.22618».not_forall_oddRestrictedCount_eq_zero`.
* Section 2.1, Theorem 1 proof (lines 162--192):
  `Papers.«arxiv-2509.22618».partCount`,
  `Papers.«arxiv-2509.22618».partCount_eq_sum_restrictedCount_sdiff`,
  `Papers.«arxiv-2509.22618».partCountDistinct`,
  `Papers.«arxiv-2509.22618».partCountDistinct_eq_distinctCount_sdiff`.
* Section 2.1, Corollary 4 proof (lines 243--248) and Section 2.2--2.4 specializations:
  `Papers.«arxiv-2509.22618».binaryDistinctPartition`,
  `Papers.«arxiv-2509.22618».distinctCount_binaryPartSet`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_binaryPartSet`,
  `Papers.«arxiv-2509.22618».tauOn_primePartSet`,
  `Papers.«arxiv-2509.22618».tauOn_primePowPartSet`,
  `Papers.«arxiv-2509.22618».sigmaOn_binaryPartSet`,
  `Papers.«arxiv-2509.22618».tauSignedOn_binaryPartSet`,
  `Papers.«arxiv-2509.22618».pentagonalCoeff`.
* Section 2.6, Theorem 7 and Eq. (42):
  `Papers.«arxiv-2509.22618».carlitzFirstFinset`, `Papers.«arxiv-2509.22618».carlitzFirstCount`,
  `Papers.«arxiv-2509.22618».sum_carlitzFirstCount_eq_carlitzCount`,
  `Papers.«arxiv-2509.22618».carlitzFirstCount_add_self`.

## Formalization Notes

In Section 1 (line 103 of `manuscript-new.tex`), the initial condition for `p_A^o` is printed as
`p_A^o(n) = 0` where `p_A^o(0) = 0` is intended
(`Papers.«arxiv-2509.22618».oddRestrictedCount_zero`, counterexample
`Papers.«arxiv-2509.22618».oddRestrictedCount_Ioi_zero_one` showing `p_A^o(1) = 1 ≠ 0` for
`A = Set.Ioi 0`, and direct refutation
`Papers.«arxiv-2509.22618».not_forall_oddRestrictedCount_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2509_22618

open Nat.Partition Composition
open scoped BigOperators

/-! ### Standard part sets -/

/-- The set of powers of `2`, $\{1, 2, 4, 8, \dots\}$, used for binary partitions and
compositions. -/
def binaryPartSet : Set ℕ := Set.range (2 ^ ·)

theorem binaryPartSet_def : binaryPartSet = Set.range (2 ^ ·) := rfl

/-- The set of powers of `p`, $\{1, p, p^2, p^3, \dots\}$. -/
def primePowPartSet (p : ℕ) : Set ℕ := Set.range (p ^ ·)

theorem primePowPartSet_def (p : ℕ) : primePowPartSet p = Set.range (p ^ ·) := rfl

/-- The set of all prime numbers. -/
def primePartSet : Set ℕ := {p : ℕ | p.Prime}

theorem primePartSet_def : primePartSet = {p : ℕ | p.Prime} := rfl

/-- `binaryPartSet` coincides with `primePowPartSet 2`. -/
theorem binaryPartSet_eq_primePowPartSet_two : binaryPartSet = primePowPartSet 2 := rfl

@[simp, grind =]
theorem mem_binaryPartSet_iff {m : ℕ} : m ∈ binaryPartSet ↔ ∃ k : ℕ, 2 ^ k = m := Iff.rfl

@[simp, grind =]
theorem mem_primePowPartSet_iff {p m : ℕ} : m ∈ primePowPartSet p ↔ ∃ k : ℕ, p ^ k = m := Iff.rfl

@[simp, grind =]
theorem mem_primePartSet_iff {p : ℕ} : p ∈ primePartSet ↔ p.Prime := Iff.rfl

/-- Every element of `binaryPartSet` is strictly positive. -/
theorem pos_of_mem_binaryPartSet {m : ℕ} (hm : m ∈ binaryPartSet) : 0 < m := by
  rcases hm with ⟨k, rfl⟩; exact Nat.two_pow_pos k

/-- Every element of `primePowPartSet p` is strictly positive when `0 < p`. -/
theorem pos_of_mem_primePowPartSet {p m : ℕ} (hp : 0 < p) (hm : m ∈ primePowPartSet p) : 0 < m := by
  rcases hm with ⟨k, rfl⟩; exact Nat.pow_pos hp

/-- Every element of `primePartSet` is strictly positive. -/
theorem pos_of_mem_primePartSet {p : ℕ} (hp : p ∈ primePartSet) : 0 < p := hp.pos

private lemma Ioi_zero_eq_univ_diff_zero : Set.Ioi (0 : ℕ) = Set.univ \ {0} := by
  ext n; simp [Nat.pos_iff_ne_zero]

/-! ### Restricted and distinct partition finsets and counts -/

/-- The finset of partitions of `n` whose parts all lie in `A`. -/
noncomputable def restrictedFinset (A : Set ℕ) (n : ℕ) : Finset (Nat.Partition n) :=
  @Finset.filter _ (fun p ↦ ∀ a ∈ p.parts, a ∈ A) (Classical.decPred _) Finset.univ

theorem restrictedFinset_def (A : Set ℕ) (n : ℕ) :
    restrictedFinset A n =
      @Finset.filter _ (fun p ↦ ∀ a ∈ p.parts, a ∈ A) (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_restrictedFinset {A : Set ℕ} {n : ℕ} {p : Nat.Partition n} :
    p ∈ restrictedFinset A n ↔ ∀ a ∈ p.parts, a ∈ A := by
  rw [restrictedFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

/-- The cardinality of `restrictedFinset A n` equals `restrictedCount A n`. -/
@[simp, grind =]
theorem card_restrictedFinset (A : Set ℕ) (n : ℕ) :
    (restrictedFinset A n).card = restrictedCount A n := by
  classical
  rw [restrictedCount_eq_card_restricted A n, Fintype.card_coe]
  congr 1; ext p; simp [Nat.Partition.restricted]

@[simp, grind =]
theorem restrictedFinset_zero (A : Set ℕ) : restrictedFinset A 0 = Finset.univ :=
  Finset.eq_univ_of_forall fun p ↦ by simp

@[simp, grind =]
theorem restrictedFinset_univ (n : ℕ) : restrictedFinset Set.univ n = Finset.univ := by
  ext p; simp

@[simp, grind =]
theorem restrictedFinset_diff_zero (A : Set ℕ) (n : ℕ) :
    restrictedFinset (A \ {0}) n = restrictedFinset A n := by
  ext p
  simp only [mem_restrictedFinset, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h a ha ↦ (h a ha).1, fun h a ha ↦ ⟨h a ha, (p.parts_pos ha).ne'⟩⟩

@[simp, grind =]
theorem restrictedFinset_Ioi_zero (n : ℕ) : restrictedFinset (Set.Ioi 0) n = Finset.univ := by
  rw [Ioi_zero_eq_univ_diff_zero, restrictedFinset_diff_zero, restrictedFinset_univ]

/-- Allowing all positive integers recovers the unrestricted partition count $p(n)$. -/
theorem restrictedCount_Ioi_zero (n : ℕ) :
    restrictedCount (Set.Ioi 0) n = Fintype.card (Nat.Partition n) := by
  rw [← card_restrictedFinset, restrictedFinset_Ioi_zero, Finset.card_univ]

/-- The number $b(m)$ of binary partitions of `m`. -/
noncomputable def binaryCount (m : ℕ) : ℕ :=
  restrictedCount binaryPartSet m

theorem binaryCount_def (m : ℕ) :
    binaryCount m = restrictedCount binaryPartSet m := rfl

@[simp, grind =]
theorem binaryCount_zero : binaryCount 0 = 1 := restrictedCount_zero _

/-- The finset of distinct partitions of `n` whose parts all lie in `A`. -/
noncomputable def distinctFinset (A : Set ℕ) (n : ℕ) : Finset (Nat.Partition n) :=
  (restrictedFinset A n).filter fun p ↦ p.parts.Nodup

theorem distinctFinset_def (A : Set ℕ) (n : ℕ) :
    distinctFinset A n = (restrictedFinset A n).filter fun p ↦ p.parts.Nodup := rfl

@[simp, grind =]
theorem mem_distinctFinset {A : Set ℕ} {n : ℕ} {p : Nat.Partition n} :
    p ∈ distinctFinset A n ↔ (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.Nodup := by
  rw [distinctFinset_def, Finset.mem_filter, mem_restrictedFinset]

@[simp, grind =]
theorem distinctFinset_zero (A : Set ℕ) : distinctFinset A 0 = Finset.univ :=
  Finset.eq_univ_of_forall fun p ↦ by simp

@[simp, grind =]
theorem distinctFinset_univ (n : ℕ) : distinctFinset Set.univ n = Nat.Partition.distincts n := by
  ext p; simp [Nat.Partition.distincts]

@[simp, grind =]
theorem distinctFinset_diff_zero (A : Set ℕ) (n : ℕ) :
    distinctFinset (A \ {0}) n = distinctFinset A n := by
  rw [distinctFinset_def, distinctFinset_def, restrictedFinset_diff_zero]

@[simp, grind =]
theorem distinctFinset_Ioi_zero (n : ℕ) :
    distinctFinset (Set.Ioi 0) n = Nat.Partition.distincts n := by
  rw [Ioi_zero_eq_univ_diff_zero, distinctFinset_diff_zero, distinctFinset_univ]

/-- The `A`-restricted distinct partition count $q_A(n)$. -/
noncomputable def distinctCount (A : Set ℕ) (n : ℕ) : ℕ := (distinctFinset A n).card

theorem distinctCount_def (A : Set ℕ) (n : ℕ) : distinctCount A n = (distinctFinset A n).card := rfl

@[simp, grind =]
theorem distinctCount_zero (A : Set ℕ) : distinctCount A 0 = 1 := by
  rw [distinctCount_def, distinctFinset_zero, Finset.card_univ, Fintype.card_unique]

private lemma restrictedFinset_empty_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    restrictedFinset ∅ n = ∅ := by
  ext p
  simp only [mem_restrictedFinset, Set.mem_empty_iff_false, Finset.notMem_empty, iff_false]
  intro hp
  have hne : p.parts ≠ 0 := fun h0 ↦ hn (by simpa [h0] using p.parts_sum.symm)
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  exact hp a ha

@[simp, grind =]
theorem distinctCount_empty (n : ℕ) : distinctCount ∅ n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, distinctCount_def, distinctFinset_def, restrictedFinset_empty_of_ne_zero hn]

@[simp, grind =]
theorem distinctCount_univ (n : ℕ) :
    distinctCount Set.univ n = (Nat.Partition.distincts n).card := by
  rw [distinctCount_def, distinctFinset_univ]

@[simp, grind =]
theorem distinctCount_Ioi_zero (n : ℕ) :
    distinctCount (Set.Ioi 0) n = (Nat.Partition.distincts n).card := by
  rw [distinctCount_def, distinctFinset_Ioi_zero]

@[simp, grind =]
theorem distinctCount_diff_zero (A : Set ℕ) (n : ℕ) :
    distinctCount (A \ {0}) n = distinctCount A n := by
  rw [distinctCount_def, distinctCount_def, distinctFinset_diff_zero]

/-- Every distinct partition is a partition, so $q_A(n) \le p_A(n)$. -/
theorem distinctCount_le_restrictedCount (A : Set ℕ) (n : ℕ) :
    distinctCount A n ≤ restrictedCount A n := by
  rw [distinctCount_def, distinctFinset_def, ← card_restrictedFinset]
  exact Finset.card_filter_le _ _

/-! ### Even and odd part-count parity refinements -/

/-- The number $p_A^e(n)$ of `A`-restricted partitions of `n` with an even number of parts. -/
noncomputable def evenRestrictedCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((restrictedFinset A n).filter fun p ↦ Even p.parts.card).card

theorem evenRestrictedCount_def (A : Set ℕ) (n : ℕ) :
    evenRestrictedCount A n = ((restrictedFinset A n).filter fun p ↦ Even p.parts.card).card := rfl

/-- The number $p_A^o(n)$ of `A`-restricted partitions of `n` with an odd number of parts. -/
noncomputable def oddRestrictedCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((restrictedFinset A n).filter fun p ↦ Odd p.parts.card).card

theorem oddRestrictedCount_def (A : Set ℕ) (n : ℕ) :
    oddRestrictedCount A n = ((restrictedFinset A n).filter fun p ↦ Odd p.parts.card).card := rfl

/-- The number $q_A^e(n)$ of `A`-restricted distinct partitions of `n` with an even number of
parts. -/
noncomputable def evenDistinctCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((distinctFinset A n).filter fun p ↦ Even p.parts.card).card

theorem evenDistinctCount_def (A : Set ℕ) (n : ℕ) :
    evenDistinctCount A n = ((distinctFinset A n).filter fun p ↦ Even p.parts.card).card := rfl

/-- The number $q_A^o(n)$ of `A`-restricted distinct partitions of `n` with an odd number of
parts. -/
noncomputable def oddDistinctCount (A : Set ℕ) (n : ℕ) : ℕ :=
  ((distinctFinset A n).filter fun p ↦ Odd p.parts.card).card

theorem oddDistinctCount_def (A : Set ℕ) (n : ℕ) :
    oddDistinctCount A n = ((distinctFinset A n).filter fun p ↦ Odd p.parts.card).card := rfl

@[simp, grind =]
theorem evenRestrictedCount_zero (A : Set ℕ) : evenRestrictedCount A 0 = 1 := by
  rw [evenRestrictedCount_def, restrictedFinset_zero]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Even p.parts.card) = Finset.univ :=
    Finset.eq_univ_of_forall fun p ↦ by simp [Unique.eq_default p]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem oddRestrictedCount_zero (A : Set ℕ) : oddRestrictedCount A 0 = 0 := by
  rw [oddRestrictedCount_def, restrictedFinset_zero]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Odd p.parts.card) = ∅ := by ext p; simp
  rw [h, Finset.card_empty]

@[simp, grind =]
theorem evenDistinctCount_zero (A : Set ℕ) : evenDistinctCount A 0 = 1 := by
  rw [evenDistinctCount_def, distinctFinset_zero]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Even p.parts.card) = Finset.univ :=
    Finset.eq_univ_of_forall fun p ↦ by simp [Unique.eq_default p]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp, grind =]
theorem oddDistinctCount_zero (A : Set ℕ) : oddDistinctCount A 0 = 0 := by
  rw [oddDistinctCount_def, distinctFinset_zero]
  have h : (Finset.univ.filter fun p : Nat.Partition 0 ↦ Odd p.parts.card) = ∅ := by ext p; simp
  rw [h, Finset.card_empty]

@[simp, grind =]
theorem evenRestrictedCount_diff_zero (A : Set ℕ) (n : ℕ) :
    evenRestrictedCount (A \ {0}) n = evenRestrictedCount A n := by
  rw [evenRestrictedCount_def, evenRestrictedCount_def, restrictedFinset_diff_zero]

@[simp, grind =]
theorem oddRestrictedCount_diff_zero (A : Set ℕ) (n : ℕ) :
    oddRestrictedCount (A \ {0}) n = oddRestrictedCount A n := by
  rw [oddRestrictedCount_def, oddRestrictedCount_def, restrictedFinset_diff_zero]

@[simp, grind =]
theorem evenDistinctCount_diff_zero (A : Set ℕ) (n : ℕ) :
    evenDistinctCount (A \ {0}) n = evenDistinctCount A n := by
  rw [evenDistinctCount_def, evenDistinctCount_def, distinctFinset_diff_zero]

@[simp, grind =]
theorem oddDistinctCount_diff_zero (A : Set ℕ) (n : ℕ) :
    oddDistinctCount (A \ {0}) n = oddDistinctCount A n := by
  rw [oddDistinctCount_def, oddDistinctCount_def, distinctFinset_diff_zero]

@[simp, grind =]
theorem evenRestrictedCount_Ioi_zero (n : ℕ) :
    evenRestrictedCount (Set.Ioi 0) n = evenRestrictedCount Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, evenRestrictedCount_diff_zero]

@[simp, grind =]
theorem oddRestrictedCount_Ioi_zero (n : ℕ) :
    oddRestrictedCount (Set.Ioi 0) n = oddRestrictedCount Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, oddRestrictedCount_diff_zero]

@[simp, grind =]
theorem evenDistinctCount_Ioi_zero (n : ℕ) :
    evenDistinctCount (Set.Ioi 0) n = evenDistinctCount Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, evenDistinctCount_diff_zero]

@[simp, grind =]
theorem oddDistinctCount_Ioi_zero (n : ℕ) :
    oddDistinctCount (Set.Ioi 0) n = oddDistinctCount Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, oddDistinctCount_diff_zero]

/-- Witness showing that the odd-part restricted partition count does not vanish identically for
$n \ge 1$ on $A = \mathbb{N}_+$: $p_{\mathbb{N}_+}^o(1) = 1 \ne 0$ (whereas
`oddRestrictedCount A 0 = 0` at `n = 0`). -/
theorem oddRestrictedCount_Ioi_zero_one : oddRestrictedCount (Set.Ioi 0) 1 = 1 := by
  rw [oddRestrictedCount_Ioi_zero, oddRestrictedCount_def, restrictedFinset_univ]
  have hcard : (Finset.univ.filter fun p : Nat.Partition 1 ↦ Odd p.parts.card) = Finset.univ := by
    refine Finset.eq_univ_of_forall fun p ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    have hle : p.parts.card ≤ 1 := by
      have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun a ha ↦ p.parts_pos ha
      simp only [smul_eq_mul, mul_one, p.parts_sum] at h
      exact h
    have hpos : 0 < p.parts.card := by
      by_contra h0
      have hc : p.parts.card = 0 := by omega
      have he : p.parts = 0 := Multiset.card_eq_zero.mp hc
      have hs := p.parts_sum
      rw [he, Multiset.sum_zero] at hs
      omega
    have h1 : p.parts.card = 1 := by omega
    rw [h1]
    exact odd_one
  rw [hcard, Finset.card_univ, Fintype.card_unique]

/-- Direct refutation of the printed initial condition $p_A^o(n) = 0$ at line 103 of
`manuscript-new.tex`: taking $A = \mathbb{N}_+$ and $n = 1$ yields
$p_{\mathbb{N}_+}^o(1) = 1 \ne 0$. -/
theorem not_forall_oddRestrictedCount_eq_zero :
    ¬ ∀ (A : Set ℕ) (n : ℕ), oddRestrictedCount A n = 0 := by
  intro h
  have h1 := h (Set.Ioi 0) 1
  rw [oddRestrictedCount_Ioi_zero_one] at h1
  exact one_ne_zero h1

private lemma card_filter_even_add_card_filter_odd {n : ℕ} (S : Finset (Nat.Partition n)) :
    (S.filter fun p ↦ Even p.parts.card).card +
      (S.filter fun p ↦ Odd p.parts.card).card = S.card := by
  have hodd : (S.filter fun p ↦ Odd p.parts.card) = S.filter fun p ↦ ¬ Even p.parts.card := by
    ext p; simp [Nat.not_even_iff_odd]
  rw [hodd]
  exact Finset.card_filter_add_card_filter_not _

private lemma card_filter_even_sub_card_filter_odd {n : ℕ} (S : Finset (Nat.Partition n)) :
    ((S.filter fun p ↦ Even p.parts.card).card : ℤ) -
      ((S.filter fun p ↦ Odd p.parts.card).card : ℤ) =
        ∑ p ∈ S, (-1 : ℤ) ^ p.parts.card := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ Even p.parts.card)]
  have heven : ∑ p ∈ S.filter (fun p ↦ Even p.parts.card), (-1 : ℤ) ^ p.parts.card =
      ((S.filter fun p ↦ Even p.parts.card).card : ℤ) := by
    calc
      ∑ p ∈ S.filter (fun p ↦ Even p.parts.card), (-1 : ℤ) ^ p.parts.card
        = ∑ _p ∈ S.filter (fun p ↦ Even p.parts.card), (1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = ((S.filter fun p ↦ Even p.parts.card).card : ℤ) := by simp
  have hodd_set : (S.filter fun p ↦ ¬ Even p.parts.card) = S.filter fun p ↦ Odd p.parts.card := by
    ext p; simp [Nat.not_even_iff_odd]
  have hodd : ∑ p ∈ S.filter (fun p ↦ ¬ Even p.parts.card), (-1 : ℤ) ^ p.parts.card =
      -((S.filter fun p ↦ Odd p.parts.card).card : ℤ) := by
    rw [hodd_set]
    calc
      ∑ p ∈ S.filter (fun p ↦ Odd p.parts.card), (-1 : ℤ) ^ p.parts.card
        = ∑ _p ∈ S.filter (fun p ↦ Odd p.parts.card), (-1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = -((S.filter fun p ↦ Odd p.parts.card).card : ℤ) := by simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Every `A`-restricted partition has either an even or an odd number of parts:
$p_A^e(n) + p_A^o(n) = p_A(n)$. -/
theorem evenRestrictedCount_add_oddRestrictedCount (A : Set ℕ) (n : ℕ) :
    evenRestrictedCount A n + oddRestrictedCount A n = restrictedCount A n := by
  rw [evenRestrictedCount_def, oddRestrictedCount_def, ← card_restrictedFinset]
  exact card_filter_even_add_card_filter_odd _

/-- Every `A`-restricted distinct partition has either an even or an odd number of parts:
$q_A^e(n) + q_A^o(n) = q_A(n)$. -/
theorem evenDistinctCount_add_oddDistinctCount (A : Set ℕ) (n : ℕ) :
    evenDistinctCount A n + oddDistinctCount A n = distinctCount A n := by
  rw [evenDistinctCount_def, oddDistinctCount_def, distinctCount_def]
  exact card_filter_even_add_card_filter_odd _

/-- Signed-sum expression for $p_A^e(n) - p_A^o(n)$. -/
theorem evenRestrictedCount_sub_oddRestrictedCount_eq_sum (A : Set ℕ) (n : ℕ) :
    (evenRestrictedCount A n : ℤ) - (oddRestrictedCount A n : ℤ) =
      ∑ p ∈ restrictedFinset A n, (-1 : ℤ) ^ p.parts.card := by
  rw [evenRestrictedCount_def, oddRestrictedCount_def]
  exact card_filter_even_sub_card_filter_odd _

/-- Signed-sum expression for $q_A^e(n) - q_A^o(n)$. -/
theorem evenDistinctCount_sub_oddDistinctCount_eq_sum (A : Set ℕ) (n : ℕ) :
    (evenDistinctCount A n : ℤ) - (oddDistinctCount A n : ℤ) =
      ∑ p ∈ distinctFinset A n, (-1 : ℤ) ^ p.parts.card := by
  rw [evenDistinctCount_def, oddDistinctCount_def]
  exact card_filter_even_sub_card_filter_odd _

/-! ### Total number of parts and per-part occurrence counts -/

/-- The total number of parts $N_A^p(n)$ across all `A`-restricted partitions of `n`. -/
noncomputable def numParts (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ restrictedFinset A n, p.parts.card

theorem numParts_def (A : Set ℕ) (n : ℕ) :
    numParts A n = ∑ p ∈ restrictedFinset A n, p.parts.card := rfl

@[simp, grind =]
theorem numParts_zero (A : Set ℕ) : numParts A 0 = 0 := by simp [numParts_def]

@[simp, grind =]
theorem numParts_empty (n : ℕ) : numParts ∅ n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact numParts_zero ∅
  · rw [numParts_def, restrictedFinset_empty_of_ne_zero hn, Finset.sum_empty]

@[simp, grind =]
theorem numParts_diff_zero (A : Set ℕ) (n : ℕ) : numParts (A \ {0}) n = numParts A n := by
  rw [numParts_def, numParts_def, restrictedFinset_diff_zero]

@[simp, grind =]
theorem numParts_Ioi_zero (n : ℕ) : numParts (Set.Ioi 0) n = numParts Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, numParts_diff_zero]

/-- Unrestricted total part count as a sum over all partitions of `n`. -/
theorem numParts_univ (n : ℕ) : numParts Set.univ n = ∑ p : Nat.Partition n, p.parts.card := by
  rw [numParts_def, restrictedFinset_univ]

private lemma card_parts_le {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun a ha ↦ p.parts_pos ha
  simpa [p.parts_sum] using h

/-- Every partition of `n` has at most `n` parts, so $N_A^p(n) \le n\, p_A(n)$. -/
theorem numParts_le_mul_restrictedCount (A : Set ℕ) (n : ℕ) :
    numParts A n ≤ n * restrictedCount A n := by
  rw [numParts_def, ← card_restrictedFinset, mul_comm]
  calc
    ∑ p ∈ restrictedFinset A n, p.parts.card
      ≤ ∑ _p ∈ restrictedFinset A n, n := Finset.sum_le_sum fun p _ ↦ card_parts_le p
    _ = (restrictedFinset A n).card * n := by simp

/-- For a single positive allowed part `a`, $N_{\{a\}}^p(n)$ equals `n / a` when `a ∣ n` and `0`
otherwise. -/
theorem numParts_singleton {a : ℕ} (ha : 0 < a) (n : ℕ) :
    numParts {a} n = if a ∣ n then n / a else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    let p₀ : Nat.Partition (a * q) :=
      ⟨Multiset.replicate q a, fun hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact ha, by
        rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]⟩
    have hEq : restrictedFinset {a} (a * q) = {p₀} := by
      ext p
      simp only [mem_restrictedFinset, Set.mem_singleton_iff, Finset.mem_singleton]
      refine ⟨fun hp ↦ ?_, by rintro rfl x hx; exact Multiset.eq_of_mem_replicate hx⟩
      have hrep : p.parts = Multiset.replicate p.parts.card a :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ hp x hx
      have hs := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul] at hs
      have hcard : p.parts.card = q := Nat.eq_of_mul_eq_mul_right ha (by linarith)
      exact Nat.Partition.ext (hrep.trans (by rw [hcard]))
    rw [numParts_def, hEq, Finset.sum_singleton]
    simp [p₀, Nat.mul_div_cancel_left q ha]
  · have hEq : restrictedFinset {a} n = ∅ := by
      ext p
      simp only [mem_restrictedFinset, Set.mem_singleton_iff, Finset.notMem_empty, iff_false]
      intro hp
      have hrep : p.parts = Multiset.replicate p.parts.card a :=
        Multiset.eq_replicate_card.mpr fun x hx ↦ hp x hx
      have hs := p.parts_sum
      rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
      exact hdvd ⟨p.parts.card, hs.symm⟩
    rw [numParts_def, hEq, Finset.sum_empty]

@[simp, grind =]
theorem numParts_singleton_one (n : ℕ) : numParts {1} n = n := by
  simpa using numParts_singleton Nat.one_pos n

/-- The total number of parts $N_A^q(n)$ across all `A`-restricted distinct partitions of `n`. -/
noncomputable def numPartsDistinct (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ distinctFinset A n, p.parts.card

theorem numPartsDistinct_def (A : Set ℕ) (n : ℕ) :
    numPartsDistinct A n = ∑ p ∈ distinctFinset A n, p.parts.card := rfl

@[simp, grind =]
theorem numPartsDistinct_zero (A : Set ℕ) : numPartsDistinct A 0 = 0 := by
  simp [numPartsDistinct_def]

@[simp, grind =]
theorem numPartsDistinct_empty (n : ℕ) : numPartsDistinct ∅ n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact numPartsDistinct_zero ∅
  · rw [numPartsDistinct_def, distinctFinset_def, restrictedFinset_empty_of_ne_zero hn,
      Finset.filter_empty, Finset.sum_empty]

@[simp, grind =]
theorem numPartsDistinct_diff_zero (A : Set ℕ) (n : ℕ) :
    numPartsDistinct (A \ {0}) n = numPartsDistinct A n := by
  rw [numPartsDistinct_def, numPartsDistinct_def, distinctFinset_diff_zero]

@[simp, grind =]
theorem numPartsDistinct_Ioi_zero (n : ℕ) :
    numPartsDistinct (Set.Ioi 0) n = numPartsDistinct Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, numPartsDistinct_diff_zero]

/-- Unrestricted total distinct part count as a sum over `Nat.Partition.distincts n`. -/
theorem numPartsDistinct_univ (n : ℕ) :
    numPartsDistinct Set.univ n = ∑ p ∈ Nat.Partition.distincts n, p.parts.card := by
  rw [numPartsDistinct_def, distinctFinset_univ]

/-- Every distinct partition of `n` has at most `n` parts, so $N_A^q(n) \le n\, q_A(n)$. -/
theorem numPartsDistinct_le_mul_distinctCount (A : Set ℕ) (n : ℕ) :
    numPartsDistinct A n ≤ n * distinctCount A n := by
  rw [numPartsDistinct_def, distinctCount_def, mul_comm]
  calc
    ∑ p ∈ distinctFinset A n, p.parts.card
      ≤ ∑ _p ∈ distinctFinset A n, n := Finset.sum_le_sum fun p _ ↦ card_parts_le p
    _ = (distinctFinset A n).card * n := by simp

/-- The total number of occurrences $N_b^p(n)$ of part `b` across all `A`-restricted partitions of
`n`. -/
noncomputable def partCount (A : Set ℕ) (b n : ℕ) : ℕ :=
  ∑ p ∈ restrictedFinset A n, p.parts.count b

theorem partCount_def (A : Set ℕ) (b n : ℕ) :
    partCount A b n = ∑ p ∈ restrictedFinset A n, p.parts.count b := rfl

@[simp, grind =]
theorem partCount_zero (A : Set ℕ) (b : ℕ) : partCount A b 0 = 0 := by simp [partCount_def]

/-- If `b ∉ A`, then `b` never occurs in any `A`-restricted partition of `n`. -/
theorem partCount_eq_zero_of_notMem {A : Set ℕ} {b : ℕ} (hb : b ∉ A) (n : ℕ) :
    partCount A b n = 0 := by
  rw [partCount_def]
  exact Finset.sum_eq_zero fun p hp ↦
    Multiset.count_eq_zero.mpr fun hbp ↦ hb ((mem_restrictedFinset.mp hp) b hbp)

/-- If `n < b`, then `b` cannot occur in any partition of `n`. -/
theorem partCount_eq_zero_of_lt (A : Set ℕ) {b n : ℕ} (h : n < b) : partCount A b n = 0 := by
  rw [partCount_def]
  exact Finset.sum_eq_zero fun p _ ↦
    Multiset.count_eq_zero.mpr fun hbp ↦ (Nat.not_le_of_gt h) (p.le_of_mem_parts hbp)

private lemma sum_Icc_count_parts {n : ℕ} (p : Nat.Partition n) :
    ∑ b ∈ Finset.Icc 1 n, p.parts.count b = p.parts.card := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro b hb
    rw [Multiset.mem_toFinset] at hb
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hb, p.le_of_mem_parts hb⟩
  rw [← Multiset.toFinset_sum_count_eq p.parts]
  symm
  refine Finset.sum_subset hsub fun b _ hb ↦ ?_
  rw [Multiset.mem_toFinset] at hb
  exact Multiset.count_eq_zero.mpr hb

/-- Summing per-part occurrence counts over `1 ≤ b ≤ n` recovers `numParts A n`. -/
theorem sum_partCount_eq_numParts (A : Set ℕ) (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, partCount A b n = numParts A n := by
  rw [numParts_def]
  simp_rw [partCount_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ sum_Icc_count_parts p

/-- Bijective decomposition of `partCount A b n` by the multiplicity `k` of part `b`: for `b ∈ A`
with `0 < b`, $N_b^p(n) = \sum_{k=1}^{\lfloor n/b \rfloor} k\, p_{A \setminus \{b\}}(n - kb)$. -/
theorem partCount_eq_sum_restrictedCount_sdiff {A : Set ℕ} {b : ℕ} (hbA : b ∈ A) (hb : 0 < b)
    (n : ℕ) :
    partCount A b n =
      ∑ k ∈ Finset.Icc 1 (n / b), k * restrictedCount (A \ {b}) (n - k * b) := by
  rw [partCount_def]
  have hmaps : ∀ p ∈ restrictedFinset A n, p.parts.count b ∈ Finset.range (n / b + 1) := by
    intro p _
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb]
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count b)))
    have hsum := congrArg Multiset.sum hu
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∑ k ∈ Finset.range (n / b + 1),
          ∑ p ∈ (restrictedFinset A n).filter (fun p ↦ p.parts.count b = k), p.parts.count b =
        ∑ k ∈ Finset.Icc 1 (n / b),
          k * ((restrictedFinset A n).filter (fun p ↦ p.parts.count b = k)).card := by
    have hconst : ∀ k,
        ∑ p ∈ (restrictedFinset A n).filter (fun p ↦ p.parts.count b = k), p.parts.count b =
          k * ((restrictedFinset A n).filter (fun p ↦ p.parts.count b = k)).card := fun k ↦ by
      calc
        ∑ p ∈ (restrictedFinset A n).filter (fun p ↦ p.parts.count b = k), p.parts.count b
          = ∑ _p ∈ (restrictedFinset A n).filter (fun p ↦ p.parts.count b = k), k :=
            Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
        _ = k * ((restrictedFinset A n).filter (fun p ↦ p.parts.count b = k)).card := by
            simp [mul_comm]
    simp_rw [hconst]
    have hrange : ∀ m : ℕ, Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := fun m ↦ by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange (n / b), Finset.sum_insert (by simp)]
    simp
  rw [hfiber]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← card_restrictedFinset]
  congr 1
  have hk_le : k * b ≤ n := (Nat.le_div_iff_mul_le hb).mp (Finset.mem_Icc.mp hk).2
  symm
  refine Finset.card_bij
    (fun q _ ↦ ⟨q.parts + Multiset.replicate k b,
      fun {a} ha ↦ (Multiset.mem_add.mp ha).elim q.parts_pos
        (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact hb),
      by rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]; omega⟩)
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_restrictedFinset] at hq
    rw [Finset.mem_filter, mem_restrictedFinset]
    refine ⟨fun a ha ↦ (Multiset.mem_add.mp ha).elim (fun h ↦ (hq a h).1)
      (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact hbA), ?_⟩
    have hnot : b ∉ q.parts := fun h ↦ (hq b h).2 rfl
    simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot]
  · exact Nat.Partition.ext (add_right_cancel (congrArg Nat.Partition.parts hEq))
  · rw [Finset.mem_filter, mem_restrictedFinset] at hp
    let m : Multiset ℕ := p.parts.filter (· ≠ b)
    have h2 : p.parts.filter (fun x ↦ ¬ x ≠ b) = Multiset.replicate k b := by
      rw [← hp.2, ← Multiset.filter_eq]
      congr 1; ext x; simp [eq_comm]
    have hsplit : m + Multiset.replicate k b = p.parts := by
      rw [← h2]; exact Multiset.filter_add_not (· ≠ b) p.parts
    have hmsum : m.sum = n - k * b := by
      have hs := congrArg Multiset.sum hsplit
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hs
      omega
    let q : Nat.Partition (n - k * b) :=
      ⟨m, fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), hmsum⟩
    refine ⟨q, ?_, Nat.Partition.ext hsplit⟩
    rw [mem_restrictedFinset]
    intro a ha
    rcases Multiset.mem_filter.mp ha with ⟨hap, hab⟩
    exact ⟨hp.1 a hap, hab⟩

/-- The total number of occurrences $N_b^q(n)$ of part `b` across all `A`-restricted distinct
partitions of `n`. -/
noncomputable def partCountDistinct (A : Set ℕ) (b n : ℕ) : ℕ :=
  ∑ p ∈ distinctFinset A n, p.parts.count b

theorem partCountDistinct_def (A : Set ℕ) (b n : ℕ) :
    partCountDistinct A b n = ∑ p ∈ distinctFinset A n, p.parts.count b := rfl

@[simp, grind =]
theorem partCountDistinct_zero (A : Set ℕ) (b : ℕ) : partCountDistinct A b 0 = 0 := by
  simp [partCountDistinct_def]

/-- If `b ∉ A`, then `b` never occurs in any `A`-restricted distinct partition of `n`. -/
theorem partCountDistinct_eq_zero_of_notMem {A : Set ℕ} {b : ℕ} (hb : b ∉ A) (n : ℕ) :
    partCountDistinct A b n = 0 := by
  rw [partCountDistinct_def]
  exact Finset.sum_eq_zero fun p hp ↦
    Multiset.count_eq_zero.mpr fun hbp ↦ hb ((mem_distinctFinset.mp hp).1 b hbp)

/-- If `n < b`, then `b` cannot occur in any distinct partition of `n`. -/
theorem partCountDistinct_eq_zero_of_lt (A : Set ℕ) {b n : ℕ} (h : n < b) :
    partCountDistinct A b n = 0 := by
  rw [partCountDistinct_def]
  exact Finset.sum_eq_zero fun p _ ↦
    Multiset.count_eq_zero.mpr fun hbp ↦ (Nat.not_le_of_gt h) (p.le_of_mem_parts hbp)

/-- Summing per-part occurrence counts over `1 ≤ b ≤ n` recovers `numPartsDistinct A n`. -/
theorem sum_partCountDistinct_eq_numPartsDistinct (A : Set ℕ) (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n, partCountDistinct A b n = numPartsDistinct A n := by
  rw [numPartsDistinct_def]
  simp_rw [partCountDistinct_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ sum_Icc_count_parts p

/-- Bijective characterization of `partCountDistinct A b n`: for `b ∈ A` with `0 < b`,
$N_b^q(n) = q_{A \setminus \{b\}}(n - b)$ when `b ≤ n` and `0` otherwise. -/
theorem partCountDistinct_eq_distinctCount_sdiff {A : Set ℕ} {b : ℕ} (hbA : b ∈ A) (hb : 0 < b)
    (n : ℕ) :
    partCountDistinct A b n = if b ≤ n then distinctCount (A \ {b}) (n - b) else 0 := by
  split_ifs with hbn
  · rw [partCountDistinct_def, distinctCount_def]
    have hsum : ∑ p ∈ distinctFinset A n, p.parts.count b =
        ((distinctFinset A n).filter fun p ↦ b ∈ p.parts).card := by
      calc
        ∑ p ∈ distinctFinset A n, p.parts.count b
          = ∑ p ∈ distinctFinset A n, if b ∈ p.parts then 1 else 0 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            by_cases hbp : b ∈ p.parts
            · simp [hbp, Multiset.count_eq_one_of_mem (mem_distinctFinset.mp hp).2 hbp]
            · simp [hbp]
        _ = ((distinctFinset A n).filter fun p ↦ b ∈ p.parts).card := by simp
    rw [hsum]
    symm
    refine Finset.card_bij
      (fun q _ ↦ ⟨b ::ₘ q.parts,
        fun {a} ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hb) q.parts_pos,
        by rw [Multiset.sum_cons, q.parts_sum]; omega⟩)
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ hEq ↦ ?_) (fun p hp ↦ ?_)
    · rcases mem_distinctFinset.mp hq with ⟨hqA, hqnd⟩
      rw [Finset.mem_filter, mem_distinctFinset]
      have hnot : b ∉ q.parts := fun h ↦ (hqA b h).2 rfl
      refine ⟨⟨fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hbA) (fun h ↦ (hqA a h).1),
        Multiset.nodup_cons.mpr ⟨hnot, hqnd⟩⟩, Multiset.mem_cons_self b q.parts⟩
    · exact Nat.Partition.ext ((Multiset.cons_inj_right b).mp (congrArg Nat.Partition.parts hEq))
    · rw [Finset.mem_filter, mem_distinctFinset] at hp
      rcases hp with ⟨⟨hpA, hpnd⟩, hbp⟩
      have hsum_er : (p.parts.erase b).sum = n - b := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase hbp)
        rw [Multiset.sum_cons, p.parts_sum] at hs
        omega
      let q : Nat.Partition (n - b) :=
        ⟨p.parts.erase b, fun ha ↦ p.parts_pos (Multiset.erase_subset b p.parts ha), hsum_er⟩
      refine ⟨q, ?_, Nat.Partition.ext (Multiset.cons_erase hbp)⟩
      rw [mem_distinctFinset]
      have hnot : b ∉ p.parts.erase b := hpnd.notMem_erase
      refine ⟨fun a ha ↦ ⟨hpA a (Multiset.erase_subset b p.parts ha), ?_⟩, hpnd.erase b⟩
      rintro rfl
      exact hnot ha
  · exact partCountDistinct_eq_zero_of_lt A (Nat.lt_of_not_ge hbn)

/-! ### Pentagonal series coefficients -/

/-- The `m`-th coefficient $\omega(m)$ of Euler's pentagonal number series
$\prod_{k=1}^{\infty}(1 - x^k) = \sum_{j \in \mathbb{Z}} (-1)^j x^{j(3j-1)/2}$. -/
noncomputable def pentagonalCoeff (m : ℕ) : ℤ :=
  PowerSeries.coeff m (PowerSeries.pentagonalSeries ℤ)

theorem pentagonalCoeff_def (m : ℕ) :
    pentagonalCoeff m = PowerSeries.coeff m (PowerSeries.pentagonalSeries ℤ) := rfl

@[simp, grind =]
theorem pentagonalCoeff_pentagonal (k : ℤ) :
    pentagonalCoeff (pentagonal k) = (-1 : ℤ) ^ k.natAbs := by
  rw [pentagonalCoeff_def, PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]

@[simp, grind =]
theorem pentagonalCoeff_zero : pentagonalCoeff 0 = 1 := by
  have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; rfl
  simpa [h0] using pentagonalCoeff_pentagonal 0

/-- Outside the range of `pentagonal`, `pentagonalCoeff m` vanishes. -/
theorem pentagonalCoeff_eq_zero_of_notMem {m : ℕ} (hm : m ∉ Set.range pentagonal) :
    pentagonalCoeff m = 0 :=
  PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm

/-! ### Divisor-sum functions and specializations -/

/-- The restricted divisor count $\tau_A(n) = \sum_{a \mid n,\, a \in A} 1$. -/
noncomputable def tauOn (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ a ∈ n.divisors, @ite ℕ (a ∈ A) (Classical.propDecidable _) 1 0

theorem tauOn_def (A : Set ℕ) (n : ℕ) :
    tauOn A n = ∑ a ∈ n.divisors, @ite ℕ (a ∈ A) (Classical.propDecidable _) 1 0 := rfl

/-- The signed restricted divisor count
$\tau_A^s(n) = \sum_{a \mid n,\, a \in A} (-1)^{n/a - 1}$. -/
noncomputable def tauSignedOn (A : Set ℕ) (n : ℕ) : ℤ :=
  ∑ a ∈ n.divisors, @ite ℤ (a ∈ A) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1)) 0

theorem tauSignedOn_def (A : Set ℕ) (n : ℕ) :
    tauSignedOn A n =
      ∑ a ∈ n.divisors, @ite ℤ (a ∈ A) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1)) 0 :=
  rfl

/-- The restricted divisor sum $\sigma_A(n) = \sum_{a \mid n,\, a \in A} a$. -/
noncomputable def sigmaOn (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ a ∈ n.divisors, @ite ℕ (a ∈ A) (Classical.propDecidable _) a 0

theorem sigmaOn_def (A : Set ℕ) (n : ℕ) :
    sigmaOn A n = ∑ a ∈ n.divisors, @ite ℕ (a ∈ A) (Classical.propDecidable _) a 0 := rfl

/-- The signed restricted divisor sum
$\sigma_A^s(n) = \sum_{a \mid n,\, a \in A} (-1)^{n/a - 1} a$. -/
noncomputable def sigmaSignedOn (A : Set ℕ) (n : ℕ) : ℤ :=
  ∑ a ∈ n.divisors,
    @ite ℤ (a ∈ A) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1) * (a : ℤ)) 0

theorem sigmaSignedOn_def (A : Set ℕ) (n : ℕ) :
    sigmaSignedOn A n =
      ∑ a ∈ n.divisors,
        @ite ℤ (a ∈ A) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1) * (a : ℤ)) 0 :=
  rfl

@[simp, grind =]
theorem tauOn_zero (A : Set ℕ) : tauOn A 0 = 0 := by simp [tauOn_def]

@[simp, grind =]
theorem tauSignedOn_zero (A : Set ℕ) : tauSignedOn A 0 = 0 := by simp [tauSignedOn_def]

@[simp, grind =]
theorem sigmaOn_zero (A : Set ℕ) : sigmaOn A 0 = 0 := by simp [sigmaOn_def]

@[simp, grind =]
theorem sigmaSignedOn_zero (A : Set ℕ) : sigmaSignedOn A 0 = 0 := by simp [sigmaSignedOn_def]

@[simp, grind =]
theorem tauOn_empty (n : ℕ) : tauOn ∅ n = 0 := by simp [tauOn_def]

@[simp, grind =]
theorem tauSignedOn_empty (n : ℕ) : tauSignedOn ∅ n = 0 := by simp [tauSignedOn_def]

@[simp, grind =]
theorem sigmaOn_empty (n : ℕ) : sigmaOn ∅ n = 0 := by simp [sigmaOn_def]

@[simp, grind =]
theorem sigmaSignedOn_empty (n : ℕ) : sigmaSignedOn ∅ n = 0 := by simp [sigmaSignedOn_def]

@[simp, grind =]
theorem tauOn_diff_zero (A : Set ℕ) (n : ℕ) : tauOn (A \ {0}) n = tauOn A n := by
  classical
  rw [tauOn_def, tauOn_def]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [(Nat.pos_of_mem_divisors ha).ne']

@[simp, grind =]
theorem tauSignedOn_diff_zero (A : Set ℕ) (n : ℕ) :
    tauSignedOn (A \ {0}) n = tauSignedOn A n := by
  classical
  rw [tauSignedOn_def, tauSignedOn_def]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [(Nat.pos_of_mem_divisors ha).ne']

@[simp, grind =]
theorem sigmaOn_diff_zero (A : Set ℕ) (n : ℕ) : sigmaOn (A \ {0}) n = sigmaOn A n := by
  classical
  rw [sigmaOn_def, sigmaOn_def]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [(Nat.pos_of_mem_divisors ha).ne']

@[simp, grind =]
theorem sigmaSignedOn_diff_zero (A : Set ℕ) (n : ℕ) :
    sigmaSignedOn (A \ {0}) n = sigmaSignedOn A n := by
  classical
  rw [sigmaSignedOn_def, sigmaSignedOn_def]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [(Nat.pos_of_mem_divisors ha).ne']

@[simp, grind =]
theorem tauOn_univ (n : ℕ) : tauOn Set.univ n = ArithmeticFunction.sigma 0 n := by
  simp [tauOn_def, ArithmeticFunction.sigma_apply]

@[simp, grind =]
theorem tauOn_Ioi_zero (n : ℕ) : tauOn (Set.Ioi 0) n = ArithmeticFunction.sigma 0 n := by
  rw [Ioi_zero_eq_univ_diff_zero, tauOn_diff_zero, tauOn_univ]

@[simp, grind =]
theorem sigmaOn_univ (n : ℕ) : sigmaOn Set.univ n = ArithmeticFunction.sigma 1 n := by
  simp [sigmaOn_def, ArithmeticFunction.sigma_one_apply]

@[simp, grind =]
theorem sigmaOn_Ioi_zero (n : ℕ) : sigmaOn (Set.Ioi 0) n = ArithmeticFunction.sigma 1 n := by
  rw [Ioi_zero_eq_univ_diff_zero, sigmaOn_diff_zero, sigmaOn_univ]

@[simp, grind =]
theorem tauSignedOn_Ioi_zero (n : ℕ) : tauSignedOn (Set.Ioi 0) n = tauSignedOn Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, tauSignedOn_diff_zero]

@[simp, grind =]
theorem sigmaSignedOn_Ioi_zero (n : ℕ) :
    sigmaSignedOn (Set.Ioi 0) n = sigmaSignedOn Set.univ n := by
  rw [Ioi_zero_eq_univ_diff_zero, sigmaSignedOn_diff_zero]

/-- Unrestricted signed divisor count as a sum over all divisors of `n`. -/
theorem tauSignedOn_univ (n : ℕ) :
    tauSignedOn Set.univ n = ∑ a ∈ n.divisors, (-1 : ℤ) ^ (n / a - 1) := by
  simp [tauSignedOn_def]

/-- Unrestricted signed divisor sum as a sum over all divisors of `n`. -/
theorem sigmaSignedOn_univ (n : ℕ) :
    sigmaSignedOn Set.univ n = ∑ a ∈ n.divisors, (-1 : ℤ) ^ (n / a - 1) * (a : ℤ) := by
  simp [sigmaSignedOn_def]

/-- Triangle-inequality bound $|\tau_A^s(n)| \le \tau_A(n)$. -/
theorem natAbs_tauSignedOn_le_tauOn (A : Set ℕ) (n : ℕ) :
    (tauSignedOn A n).natAbs ≤ tauOn A n := by
  classical
  rw [← Int.ofNat_le, Int.natCast_natAbs, tauSignedOn_def, tauOn_def, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  split_ifs <;> simp

/-- Triangle-inequality bound $|\sigma_A^s(n)| \le \sigma_A(n)$. -/
theorem natAbs_sigmaSignedOn_le_sigmaOn (A : Set ℕ) (n : ℕ) :
    (sigmaSignedOn A n).natAbs ≤ sigmaOn A n := by
  classical
  rw [← Int.ofNat_le, Int.natCast_natAbs, sigmaSignedOn_def, sigmaOn_def, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  split_ifs <;> simp

/-- Trivial upper bound $\tau_A(n) \le n$. -/
theorem tauOn_le_self (A : Set ℕ) (n : ℕ) : tauOn A n ≤ n := by
  classical
  calc
    tauOn A n ≤ tauOn Set.univ n := by
      rw [tauOn_def, tauOn_def]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp only [Set.mem_univ, ↓reduceIte]
      split_ifs <;> omega
    _ = n.divisors.card := by rw [tauOn_univ, ArithmeticFunction.sigma_zero_apply]
    _ ≤ n := Nat.card_divisors_le_self n

/-- Trivial upper bound $\sigma_A(n) \le n^2$. -/
theorem sigmaOn_le_sq (A : Set ℕ) (n : ℕ) : sigmaOn A n ≤ n * n := by
  classical
  calc
    sigmaOn A n ≤ sigmaOn Set.univ n := by
      rw [sigmaOn_def, sigmaOn_def]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp only [Set.mem_univ, ↓reduceIte]
      split_ifs <;> omega
    _ = ArithmeticFunction.sigma 1 n := sigmaOn_univ n
    _ ≤ n ^ 2 := ArithmeticFunction.sigma_le_pow_succ 1 n
    _ = n * n := sq n

/-- Restricting `tauOn` to the primes gives the number of distinct prime divisors
`ArithmeticFunction.cardDistinctFactors n`. -/
theorem tauOn_primePartSet (n : ℕ) :
    tauOn primePartSet n = ArithmeticFunction.cardDistinctFactors n := by
  classical
  rw [tauOn_def, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1; ext a
  simp only [Finset.mem_filter, Nat.mem_divisors, mem_primePartSet_iff, Nat.mem_primeFactors]
  tauto

private lemma divisors_filter_primePowPartSet {p n : ℕ} [DecidablePred (· ∈ primePowPartSet p)]
    (hp : p.Prime) (hn : 0 < n) :
    n.divisors.filter (· ∈ primePowPartSet p) =
      (Finset.range (padicValNat p n + 1)).image (p ^ ·) := by
  ext a
  simp only [Finset.mem_filter, Nat.mem_divisors, mem_primePowPartSet_iff, Finset.mem_image,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hdvd, _⟩, k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne').mp hdvd
  · rintro ⟨k, hk, rfl⟩
    rw [Nat.padicValNat_def] at hk
    exact ⟨⟨(Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne').mpr hk, hn.ne'⟩, k, rfl⟩

/-- Restricting `tauOn` to the powers of a prime `p` gives `padicValNat p n + 1` for `0 < n`. -/
theorem tauOn_primePowPartSet {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    tauOn (primePowPartSet p) n = padicValNat p n + 1 := by
  classical
  rw [tauOn_def, ← Finset.sum_filter, divisors_filter_primePowPartSet hp hn, Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le),
    Finset.card_range]

private lemma sum_range_two_pow (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Restricting `sigmaOn` to `binaryPartSet` gives `2 ^ (padicValNat 2 n + 1) - 1` for `0 < n`. -/
theorem sigmaOn_binaryPartSet {n : ℕ} (hn : 0 < n) :
    sigmaOn binaryPartSet n = 2 ^ (padicValNat 2 n + 1) - 1 := by
  classical
  rw [binaryPartSet_eq_primePowPartSet_two, sigmaOn_def, ← Finset.sum_filter,
    divisors_filter_primePowPartSet Nat.prime_two hn,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_right_injective (le_refl 2) h)]
  exact sum_range_two_pow (padicValNat 2 n + 1)

/-- Restricting `tauSignedOn` to `binaryPartSet` gives `1 - padicValNat 2 n` for `0 < n`. -/
theorem tauSignedOn_binaryPartSet {n : ℕ} (hn : 0 < n) :
    tauSignedOn binaryPartSet n = 1 - (padicValNat 2 n : ℤ) := by
  classical
  rw [binaryPartSet_eq_primePowPartSet_two, tauSignedOn_def, ← Finset.sum_filter,
    divisors_filter_primePowPartSet Nat.prime_two hn,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.pow_right_injective (le_refl 2) h),
    Finset.sum_range_succ]
  set k : ℕ := padicValNat 2 n
  set m : ℕ := n.divMaxPow 2
  have hfac : 2 ^ k * m = n := by rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow Nat.one_lt_two hn.ne'
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · exfalso; rw [hm0, mul_zero] at hfac; exact hn.ne' hfac.symm
    · exact hmpos
  have hlast : (-1 : ℤ) ^ (n / 2 ^ k - 1) = 1 := by
    rw [← hfac, Nat.mul_div_cancel_left m (Nat.two_pow_pos k)]
    have heven : Even (m - 1) := by
      rw [Nat.even_iff]
      have hne : m % 2 ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hm_odd
      omega
    exact heven.neg_one_pow
  have hprev : ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (n / 2 ^ j - 1) = -(k : ℤ) := by
    calc
      ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (n / 2 ^ j - 1)
        = ∑ _j ∈ Finset.range k, (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hdiv : n / 2 ^ j = 2 ^ (k - j) * m := by
            have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
              rw [← pow_add, Nat.add_sub_of_le hjk.le]
            rw [← hfac, hpow, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
          rw [hdiv]
          have h2dvd : 2 ∣ 2 ^ (k - j) * m :=
            dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m
          have hpos : 0 < 2 ^ (k - j) * m := Nat.mul_pos (Nat.two_pow_pos _) hm_pos
          have hodd : Odd (2 ^ (k - j) * m - 1) := by
            rw [Nat.odd_iff]
            have hmod : (2 ^ (k - j) * m) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvd
            omega
          exact hodd.neg_one_pow
      _ = -(k : ℤ) := by simp
  rw [hprev, hlast]
  ring

/-! ### Binary distinct partitions and Hamming weight -/

/-- The unique distinct binary partition of `n`, formed from its binary `1`-bit indices via
`Finset.equivBitIndices n`. -/
def binaryDistinctPartition (n : ℕ) : Nat.Partition n where
  parts := (Finset.equivBitIndices n).val.map (2 ^ ·)
  parts_pos hi := by
    rcases Multiset.mem_map.mp hi with ⟨i, _, rfl⟩
    exact Nat.two_pow_pos i
  parts_sum := by
    simpa [Finset.sum_eq_multiset_sum] using Finset.equivBitIndices.symm_apply_apply n

theorem binaryDistinctPartition_def (n : ℕ) :
    (binaryDistinctPartition n).parts = (Finset.equivBitIndices n).val.map (2 ^ ·) := rfl

/-- The number of parts in `binaryDistinctPartition n` equals the binary Hamming weight
`n.popcount`. -/
@[simp, grind =]
theorem card_parts_binaryDistinctPartition (n : ℕ) :
    (binaryDistinctPartition n).parts.card = n.popcount := by
  rw [binaryDistinctPartition_def, Multiset.card_map, Nat.popcount_def]; rfl

/-- By uniqueness of binary representation, `binaryDistinctPartition n` is the unique distinct
binary partition of `n`. -/
@[simp, grind =]
theorem distinctFinset_binaryPartSet (n : ℕ) :
    distinctFinset binaryPartSet n = {binaryDistinctPartition n} := by
  ext p
  simp only [mem_distinctFinset, mem_binaryPartSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_bin, hp_nodup⟩
    let S : Finset ℕ := p.parts.toFinset.image (Nat.log 2)
    have hpow_log : ∀ a ∈ p.parts, 2 ^ Nat.log 2 a = a := by
      intro a ha
      rcases hp_bin a ha with ⟨i, rfl⟩
      rw [Nat.log_pow Nat.one_lt_two]
    have hS_img : S.image (2 ^ ·) = p.parts.toFinset := by
      ext a
      simp only [S, Finset.mem_image, Multiset.mem_toFinset]
      exact ⟨by rintro ⟨i, ⟨b, hb, rfl⟩, rfl⟩; rwa [hpow_log b hb],
        fun ha ↦ ⟨Nat.log 2 a, ⟨a, ha, rfl⟩, hpow_log a ha⟩⟩
    have hS_sum : Finset.equivBitIndices.symm S = n := by
      change ∑ i ∈ S, 2 ^ i = n
      have hsum_img : ∑ a ∈ S.image (2 ^ ·), a = ∑ i ∈ S, 2 ^ i :=
        Finset.sum_image (f := id) (fun _ _ _ _ h ↦ Nat.pow_right_injective (le_refl 2) h)
      rw [← hsum_img, hS_img]
      simpa [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hp_nodup.dedup] using p.parts_sum
    have hS_eq : S = Finset.equivBitIndices n := by
      rw [← hS_sum, Finset.equivBitIndices.apply_symm_apply]
    have hbd_nodup : (binaryDistinctPartition n).parts.Nodup :=
      (Finset.equivBitIndices n).nodup.map (Nat.pow_right_injective (le_refl 2))
    apply Nat.Partition.ext
    refine (Multiset.Nodup.ext hp_nodup hbd_nodup).mpr fun a ↦ ?_
    rw [binaryDistinctPartition_def, Multiset.mem_map, ← hS_eq]
    change a ∈ p.parts ↔ ∃ i ∈ S, 2 ^ i = a
    rw [← Finset.mem_image, hS_img, Multiset.mem_toFinset]
  · rintro rfl
    refine ⟨fun a ha ↦ ?_,
      (Finset.equivBitIndices n).nodup.map (Nat.pow_right_injective (le_refl 2))⟩
    rw [binaryDistinctPartition_def, Multiset.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- Every natural number has a unique distinct binary partition: $q_{\mathrm{bin}}(n) = 1$. -/
@[simp, grind =]
theorem distinctCount_binaryPartSet (n : ℕ) : distinctCount binaryPartSet n = 1 := by
  rw [distinctCount_def, distinctFinset_binaryPartSet, Finset.card_singleton]

/-- The number of parts in the distinct binary partitions of `n` is `n.popcount`. -/
@[simp, grind =]
theorem numPartsDistinct_binaryPartSet (n : ℕ) :
    numPartsDistinct binaryPartSet n = n.popcount := by
  rw [numPartsDistinct_def, distinctFinset_binaryPartSet, Finset.sum_singleton,
    card_parts_binaryDistinctPartition]

/-- Parity difference of distinct binary partitions:
$q_{\mathrm{bin}}^e(n) - q_{\mathrm{bin}}^o(n) = (-1)^{h(n)}$. -/
theorem evenDistinctCount_sub_oddDistinctCount_binaryPartSet (n : ℕ) :
    (evenDistinctCount binaryPartSet n : ℤ) - (oddDistinctCount binaryPartSet n : ℤ) =
      (-1 : ℤ) ^ n.popcount := by
  rw [evenDistinctCount_sub_oddDistinctCount_eq_sum, distinctFinset_binaryPartSet,
    Finset.sum_singleton, card_parts_binaryDistinctPartition]

/-! ### Binary and Carlitz compositions -/

/-- The finset of binary compositions of `n` (compositions whose parts are powers of `2`). -/
noncomputable def binaryCompositionFinset (n : ℕ) : Finset (Composition n) :=
  @Finset.filter _ (fun c ↦ ∀ a ∈ c.blocks, a ∈ binaryPartSet)
    (Classical.decPred _) Finset.univ

theorem binaryCompositionFinset_def (n : ℕ) :
    binaryCompositionFinset n =
      @Finset.filter _ (fun c ↦ ∀ a ∈ c.blocks, a ∈ binaryPartSet)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_binaryCompositionFinset {n : ℕ} {c : Composition n} :
    c ∈ binaryCompositionFinset n ↔ ∀ a ∈ c.blocks, a ∈ binaryPartSet := by
  rw [binaryCompositionFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

@[simp, grind =]
theorem binaryCompositionFinset_zero : binaryCompositionFinset 0 = Finset.univ := by
  ext c; simp [c.blocks_eq_nil.mpr rfl]

/-- The number of binary compositions of `n`. -/
noncomputable def binaryCompositionCount (n : ℕ) : ℕ :=
  (binaryCompositionFinset n).card

theorem binaryCompositionCount_def (n : ℕ) :
    binaryCompositionCount n = (binaryCompositionFinset n).card := rfl

@[simp, grind =]
theorem binaryCompositionCount_zero : binaryCompositionCount 0 = 1 := by
  rw [binaryCompositionCount_def, binaryCompositionFinset_zero, Finset.card_univ,
    composition_card]
  norm_num

/-- A composition is Carlitz if consecutive parts are pairwise distinct. -/
def IsCarlitz {n : ℕ} (c : Composition n) : Prop :=
  c.blocks.IsChain (· ≠ ·)

/-- Decidability of `IsCarlitz`. -/
instance instDecidablePredIsCarlitz {n : ℕ} : DecidablePred (@IsCarlitz n) :=
  fun c ↦ inferInstanceAs (Decidable (c.blocks.IsChain (· ≠ ·)))

theorem isCarlitz_def {n : ℕ} (c : Composition n) :
    IsCarlitz c ↔ c.blocks.IsChain (· ≠ ·) := Iff.rfl

/-- A composition is Carlitz if and only if consecutive parts `c.blocks[i]` and
`c.blocks[i + 1]` are distinct for all `i + 1 < c.blocks.length`. -/
theorem isCarlitz_iff_getElem {n : ℕ} (c : Composition n) :
    IsCarlitz c ↔ ∀ i (hi : i + 1 < c.blocks.length), c.blocks[i] ≠ c.blocks[i + 1] :=
  List.isChain_iff_getElem

@[simp, grind .]
theorem isCarlitz_zero (c : Composition 0) : IsCarlitz c := by
  rw [isCarlitz_def, c.blocks_eq_nil.mpr rfl]
  exact List.isChain_nil

/-- The finset of Carlitz compositions of `n` whose parts all lie in `A`. -/
noncomputable def carlitzFinset (A : Set ℕ) (n : ℕ) : Finset (Composition n) :=
  @Finset.filter _ (fun c ↦ IsCarlitz c ∧ ∀ a ∈ c.blocks, a ∈ A)
    (Classical.decPred _) Finset.univ

theorem carlitzFinset_def (A : Set ℕ) (n : ℕ) :
    carlitzFinset A n =
      @Finset.filter _ (fun c ↦ IsCarlitz c ∧ ∀ a ∈ c.blocks, a ∈ A)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp, grind =]
theorem mem_carlitzFinset {A : Set ℕ} {n : ℕ} {c : Composition n} :
    c ∈ carlitzFinset A n ↔ IsCarlitz c ∧ ∀ a ∈ c.blocks, a ∈ A := by
  rw [carlitzFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

@[simp, grind =]
theorem carlitzFinset_zero (A : Set ℕ) : carlitzFinset A 0 = Finset.univ := by
  ext c; simp [c.blocks_eq_nil.mpr rfl]

@[simp, grind =]
theorem carlitzFinset_diff_zero (A : Set ℕ) (n : ℕ) :
    carlitzFinset (A \ {0}) n = carlitzFinset A n := by
  ext c
  simp only [mem_carlitzFinset, Set.mem_sdiff, Set.mem_singleton_iff, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h a ha ↦ (h a ha).1, fun h a ha ↦ ⟨h a ha, (c.blocks_pos ha).ne'⟩⟩

/-- The number $cl_A(n)$ of Carlitz compositions of `n` with parts in `A`. -/
noncomputable def carlitzCount (A : Set ℕ) (n : ℕ) : ℕ := (carlitzFinset A n).card

theorem carlitzCount_def (A : Set ℕ) (n : ℕ) : carlitzCount A n = (carlitzFinset A n).card := rfl

@[simp, grind =]
theorem carlitzCount_zero (A : Set ℕ) : carlitzCount A 0 = 1 := by
  rw [carlitzCount_def, carlitzFinset_zero, Finset.card_univ, composition_card]; norm_num

@[simp, grind =]
theorem carlitzCount_empty (n : ℕ) : carlitzCount ∅ n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte, carlitzCount_def]
    have hEq : carlitzFinset ∅ n = ∅ := by
      ext c
      simp only [mem_carlitzFinset, Set.mem_empty_iff_false, Finset.notMem_empty, iff_false]
      rintro ⟨_, hA⟩
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (mt c.blocks_eq_nil.mp hn)
      exact hA a (hl ▸ List.mem_cons_self)
    rw [hEq, Finset.card_empty]

@[simp, grind =]
theorem carlitzCount_diff_zero (A : Set ℕ) (n : ℕ) :
    carlitzCount (A \ {0}) n = carlitzCount A n := by
  rw [carlitzCount_def, carlitzCount_def, carlitzFinset_diff_zero]

/-- The finset of Carlitz-binary compositions of `n`. -/
noncomputable def carlitzBinaryFinset (n : ℕ) : Finset (Composition n) :=
  carlitzFinset binaryPartSet n

theorem carlitzBinaryFinset_def (n : ℕ) :
    carlitzBinaryFinset n = carlitzFinset binaryPartSet n := rfl

@[simp, grind =]
theorem carlitzBinaryFinset_zero : carlitzBinaryFinset 0 = Finset.univ :=
  carlitzFinset_zero _

/-- The number $cl_b(n)$ of Carlitz-binary compositions of `n`. -/
noncomputable def carlitzBinaryCount (n : ℕ) : ℕ :=
  carlitzCount binaryPartSet n

theorem carlitzBinaryCount_def (n : ℕ) :
    carlitzBinaryCount n = carlitzCount binaryPartSet n := rfl

@[simp, grind =]
theorem carlitzBinaryCount_zero : carlitzBinaryCount 0 = 1 := carlitzCount_zero _

/-- Carlitz-binary compositions are the Carlitz elements of `binaryCompositionFinset n`. -/
theorem carlitzBinaryFinset_eq_filter (n : ℕ) :
    carlitzBinaryFinset n = (binaryCompositionFinset n).filter IsCarlitz := by
  ext c
  simp [carlitzBinaryFinset_def, and_comm]

/-- The finset of `A`-restricted Carlitz compositions of `n` whose first part is `a`. -/
noncomputable def carlitzFirstFinset (A : Set ℕ) (a n : ℕ) : Finset (Composition n) :=
  (carlitzFinset A n).filter fun c ↦ c.blocks.head? = some a

theorem carlitzFirstFinset_def (A : Set ℕ) (a n : ℕ) :
    carlitzFirstFinset A a n = (carlitzFinset A n).filter fun c ↦ c.blocks.head? = some a := rfl

@[simp, grind =]
theorem mem_carlitzFirstFinset {A : Set ℕ} {a n : ℕ} {c : Composition n} :
    c ∈ carlitzFirstFinset A a n ↔
      IsCarlitz c ∧ (∀ x ∈ c.blocks, x ∈ A) ∧ c.blocks.head? = some a := by
  rw [carlitzFirstFinset_def, Finset.mem_filter, mem_carlitzFinset, and_assoc]

@[simp, grind =]
theorem carlitzFirstFinset_zero (A : Set ℕ) (a : ℕ) : carlitzFirstFinset A a 0 = ∅ := by
  ext c; simp [c.blocks_eq_nil.mpr rfl]

/-- The number of `A`-restricted Carlitz compositions of `n` whose first part is `a`. -/
noncomputable def carlitzFirstCount (A : Set ℕ) (a n : ℕ) : ℕ :=
  (carlitzFirstFinset A a n).card

theorem carlitzFirstCount_def (A : Set ℕ) (a n : ℕ) :
    carlitzFirstCount A a n = (carlitzFirstFinset A a n).card := rfl

@[simp, grind =]
theorem carlitzFirstCount_zero (A : Set ℕ) (a : ℕ) : carlitzFirstCount A a 0 = 0 := by
  rw [carlitzFirstCount_def, carlitzFirstFinset_zero, Finset.card_empty]

/-- If `n < a`, no composition of `n` can start with `a`. -/
theorem carlitzFirstCount_eq_zero_of_lt (A : Set ℕ) {a n : ℕ} (h : n < a) :
    carlitzFirstCount A a n = 0 := by
  rw [carlitzFirstCount_def]
  have hEq : carlitzFirstFinset A a n = ∅ := by
    ext c
    simp only [mem_carlitzFirstFinset, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, hhead⟩
    exact (Nat.not_le_of_gt h) (c.blocks_le (List.mem_of_head? hhead))
  rw [hEq, Finset.card_empty]

/-- If `a ∉ A`, no `A`-restricted Carlitz composition can start with `a`. -/
theorem carlitzFirstCount_eq_zero_of_notMem {A : Set ℕ} {a : ℕ} (ha : a ∉ A) (n : ℕ) :
    carlitzFirstCount A a n = 0 := by
  rw [carlitzFirstCount_def]
  have hEq : carlitzFirstFinset A a n = ∅ := by
    ext c
    simp only [mem_carlitzFirstFinset, Finset.notMem_empty, iff_false]
    rintro ⟨_, hA, hhead⟩
    exact ha (hA a (List.mem_of_head? hhead))
  rw [hEq, Finset.card_empty]

/-- Partitioning nonempty Carlitz compositions of `n` (`1 ≤ n`) by their first part recovers
`carlitzCount A n`. -/
theorem sum_carlitzFirstCount_eq_carlitzCount (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ a ∈ Finset.Icc 1 n, carlitzFirstCount A a n = carlitzCount A n := by
  rw [carlitzCount_def]
  simp_rw [carlitzFirstCount_def]
  have hmaps : ∀ c ∈ carlitzFinset A n, c.blocks.headD 0 ∈ Finset.Icc 1 n := by
    intro c _
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (mt c.blocks_eq_nil.mp (by omega))
    rw [hl, List.headD_cons]
    exact Finset.mem_Icc.mpr ⟨c.one_le_blocks (hl ▸ List.mem_cons_self),
      c.blocks_le (hl ▸ List.mem_cons_self)⟩
  have hfilt_all :
      (carlitzFinset A n).filter (fun c ↦ c.blocks.headD 0 ∈ Finset.Icc 1 n) =
        carlitzFinset A n :=
    Finset.filter_true_of_mem hmaps
  rw [← hfilt_all, ← Finset.sum_card_fiberwise_eq_card_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  congr 1; ext c
  rw [carlitzFirstFinset_def, Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  cases h : c.blocks with
  | nil => have : n = 0 := c.blocks_eq_nil.mp h; omega
  | cons b l => simp

/-- Prepending `a` bijects `A`-restricted Carlitz compositions of `n - a` not starting with `a`
onto those of `n` starting with `a`, yielding the fundamental Carlitz recurrence. -/
theorem carlitzFirstCount_add_self {A : Set ℕ} {a n : ℕ} (haA : a ∈ A) (ha : 0 < a) (han : a ≤ n) :
    carlitzFirstCount A a n + carlitzFirstCount A a (n - a) = carlitzCount A (n - a) := by
  rw [carlitzFirstCount_def, carlitzFirstCount_def, carlitzCount_def, carlitzFirstFinset_def]
  have hsplit :
      ((carlitzFinset A (n - a)).filter fun c ↦ c.blocks.head? ≠ some a).card +
        ((carlitzFinset A (n - a)).filter fun c ↦ c.blocks.head? = some a).card =
          (carlitzFinset A (n - a)).card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  rw [← hsplit]
  congr 1
  symm
  refine Finset.card_bij
    (fun c _ ↦ ⟨a :: c.blocks,
      fun {x} hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) c.blocks_pos,
      by rw [List.sum_cons, c.blocks_sum]; omega⟩)
    (fun c hc ↦ ?_) (fun c₁ _ c₂ _ hEq ↦ ?_) (fun c hc ↦ ?_)
  · rw [Finset.mem_filter, mem_carlitzFinset] at hc
    rcases hc with ⟨⟨hc_carl, hc_A⟩, hc_head⟩
    rw [Finset.mem_filter, mem_carlitzFinset]
    refine ⟨⟨?_, fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ haA) (hc_A x)⟩, rfl⟩
    rw [isCarlitz_def] at hc_carl ⊢
    dsimp only
    cases h : c.blocks with
    | nil => exact List.isChain_singleton a
    | cons b l =>
      rw [h] at hc_carl hc_head
      have hab : a ≠ b := fun heq ↦ hc_head (by simp [heq])
      exact List.isChain_cons_cons.mpr ⟨hab, hc_carl⟩
  · exact Composition.ext (List.cons.inj (congrArg Composition.blocks hEq)).2
  · rw [Finset.mem_filter, mem_carlitzFinset] at hc
    rcases hc with ⟨⟨hc_carl, hc_A⟩, hc_head⟩
    cases h : c.blocks with
    | nil => simp [h] at hc_head
    | cons b l =>
      rw [h] at hc_head
      have hba : b = a := Option.some.inj hc_head
      rw [hba] at h
      have hl_sum : l.sum = n - a := by
        have hs := c.blocks_sum
        rw [h, List.sum_cons] at hs
        omega
      let c' : Composition (n - a) :=
        ⟨l, fun {x} hx ↦ c.blocks_pos (h ▸ List.mem_cons_of_mem a hx), hl_sum⟩
      refine ⟨c', ?_, Composition.ext h.symm⟩
      rw [Finset.mem_filter, mem_carlitzFinset]
      rw [isCarlitz_def, h] at hc_carl
      refine ⟨⟨?_, fun x hx ↦ hc_A x (h ▸ List.mem_cons_of_mem a hx)⟩, ?_⟩
      · rw [isCarlitz_def]
        cases l with
        | nil => exact List.isChain_nil
        | cons d t => exact (List.isChain_cons_cons.mp hc_carl).2
      · cases l with
        | nil => simp [c']
        | cons d t =>
          have had : a ≠ d := (List.isChain_cons_cons.mp hc_carl).1
          simp [c', had.symm]

end Papers.arxiv_2509_22618
