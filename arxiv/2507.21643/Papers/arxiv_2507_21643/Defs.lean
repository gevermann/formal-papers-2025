module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Levent Kargın, Mümün Can,
   "Partial Deranged Bell Numbers and Their Combinatorial Properties", arXiv:2507.21643 (v1),
   https://arxiv.org/abs/2507.21643. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Partition.Finpartition

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Partial Deranged Bell Numbers, Partition Enumerations, and Polynomials

This module formalizes the foundational combinatorial carriers, definitions, example block-fixing
table, double-counting enumerations, and polynomial expansions for `arXiv:2507.21643v1` under
standard Lean axioms:

1. **Ordered block partitions, deranged partitions, and $r$-partial deranged partitions**: Over a
   finite set `s : Finset α`, we define `OrderedBlockPartition s` as a finite set partition
   `P : Finpartition s` paired with a permutation `σ : Equiv.Perm P.parts` of its nonempty blocks,
   prove its total count equals `(#s).orderedBell`, define `partialDerangedPartitions s r` and
   `derangedPartitions s`, and establish the fiberwise double-counting formulas over block counts.
2. **$r$-partial deranged Bell numbers, deranged Bell numbers, and the `[5]` partition example**:
   On `[n] = Finset.Icc 1 n`, we define `partialDerangedBell n r` and `derangedBell n`, prove the
   Stirling–rencontre and Stirling–derangement expansions by double counting, transport counts to
   arbitrary finite sets and `Fin n`, record boundary and small-value evaluations, and verify the
   fixed-block table `2, 3, 0, 1` on the $3$-block partition `{{1, 2}, {3, 4}, {5}}` of `[5]`.
3. **Truncated ordered Bell numbers and $r$-partial deranged Bell polynomials**: We define
   `truncatedOrderedBell r n`, `partialDerangedBellPoly R n r`, and `derangedBellPoly R n`, along
   with coefficient, evaluation, degree, specialization at $y = 1$, and ring-map APIs.

## Main declarations

- `Papers.«arxiv-2507.21643».OrderedBlockPartition`,
  `Papers.«arxiv-2507.21643».card_orderedBlockPartition`,
  `Papers.«arxiv-2507.21643».partialDerangedPartitions`,
  `Papers.«arxiv-2507.21643».derangedPartitions`,
  `Papers.«arxiv-2507.21643».card_partialDerangedPartitions`,
  `Papers.«arxiv-2507.21643».card_derangedPartitions`: ordered block partitions and fixed-block
  filtered finsets over an arbitrary `Finset α`.
- `Papers.«arxiv-2507.21643».partialDerangedBell`,
  `Papers.«arxiv-2507.21643».derangedBell`,
  `Papers.«arxiv-2507.21643».partialDerangedBell_eq_sum`,
  `Papers.«arxiv-2507.21643».derangedBell_eq_sum`,
  `Papers.«arxiv-2507.21643».examplePartitionFive`,
  `Papers.«arxiv-2507.21643».card_rencontres_examplePartitionFive_table`: $r$-partial deranged Bell
  numbers, deranged Bell numbers, double-counting sum formulas, and concrete `[5]` block example.
- `Papers.«arxiv-2507.21643».truncatedOrderedBell`,
  `Papers.«arxiv-2507.21643».partialDerangedBellPoly`,
  `Papers.«arxiv-2507.21643».derangedBellPoly`: truncated ordered Bell numbers and $r$-partial
  deranged Bell polynomials over an arbitrary semiring.

## Source correspondence

Source file: `DKC-.tex` (`arXiv:2507.21643v1`):

- Section 1.2–1.3 (`DKC-.tex` L168–207): `OrderedBlockPartition`, `card_orderedBlockPartition`,
  `orderedBell_eq_sum`, `derangedPartitions`, `derangedBell`, `derangedBell_eq_sum`.
- Section 2, Definition 1 (`DKC-.tex` L250–259 & L292–293): `partialDerangedPartitions`,
  `partialDerangedBell`.
- Section 2, `[5]` 3-block example table (`DKC-.tex` L261–291): `examplePartitionFive`,
  `card_rencontres_examplePartitionFive_zero`, `card_rencontres_examplePartitionFive_one`,
  `card_rencontres_examplePartitionFive_two`, `card_rencontres_examplePartitionFive_three`,
  `card_rencontres_examplePartitionFive_table`.
- Section 2, Proposition 1 (`\label{Prop:PDB}`, `DKC-.tex` L295–309):
  `card_partialDerangedPartitions`, `partialDerangedBell_eq_sum`.
- Section 2, truncated ordered Bell numbers (`DKC-.tex` L347–351): `truncatedOrderedBell`,
  `truncatedOrderedBell_zero_left`, `truncatedOrderedBell_eq_zero_of_lt`.
- Section 3, eq. `(\ref{eq:B})` (`DKC-.tex` L675–681): `partialDerangedBellPoly`,
  `derangedBellPoly`, `eval_one_partialDerangedBellPoly`, `partialDerangedBellPoly_zero_right`.
-/

public section

namespace Papers.arxiv_2507_21643

open scoped Finset
open Polynomial

/-! ### Ordered block partitions, deranged partitions, and $r$-partial deranged partitions -/

/-- The ordered Bell number $w_n$ expressed in the summand order
$\sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} k!$. -/
theorem orderedBell_eq_sum (n : ℕ) :
    n.orderedBell = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k * k.factorial := by
  rw [Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- An ordered block partition of a finite set `s`: a partition `P : Finpartition s` into nonempty
pairwise-disjoint blocks paired with a permutation `σ : Equiv.Perm P.parts` ordering its blocks. -/
abbrev OrderedBlockPartition {α : Type*} [DecidableEq α] (s : Finset α) : Type _ :=
  (P : Finpartition s) × Equiv.Perm P.parts

private lemma sum_finpartition_by_card_parts {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (g : ℕ → M) :
    ∑ P : Finpartition s, g #P.parts =
      ∑ k ∈ Finset.range (#s + 1), (#s).stirlingSecond k • g k := by
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)),
      #P.parts ∈ Finset.range (#s + 1) :=
    fun P _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le P.card_parts_le_card)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun P hP ↦ congrArg g (Finset.mem_filter.1 hP).2,
    Finset.sum_const, Finpartition.card_filter_card_parts_eq]

/-- The total number of ordered block partitions of `s` equals the ordered Bell number
`(#s).orderedBell`. -/
theorem card_orderedBlockPartition {α : Type*} [DecidableEq α] (s : Finset α) :
    Fintype.card (OrderedBlockPartition s) = (#s).orderedBell := by
  rw [Fintype.card_sigma]
  have hperm : ∀ P : Finpartition s, Fintype.card (Equiv.Perm P.parts) = (#P.parts).factorial :=
    fun P ↦ by rw [Fintype.card_perm, Fintype.card_coe]
  simp_rw [hperm]
  rw [sum_finpartition_by_card_parts s Nat.factorial, orderedBell_eq_sum]
  rfl

/-- The finset of $r$-partial deranged partitions of `s`: ordered block partitions `(P, σ)` of `s`
in which the block permutation `σ` fixes exactly `r` blocks of `P`. -/
def partialDerangedPartitions {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    Finset (OrderedBlockPartition s) :=
  Finset.univ.filter fun π ↦ Equiv.Perm.fixedPointCount π.2 = r

theorem partialDerangedPartitions_def {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    partialDerangedPartitions s r =
      Finset.univ.filter fun π ↦ Equiv.Perm.fixedPointCount π.2 = r := by
  rfl

@[simp, grind =]
theorem mem_partialDerangedPartitions {α : Type*} [DecidableEq α] {s : Finset α} {r : ℕ}
    {π : OrderedBlockPartition s} :
    π ∈ partialDerangedPartitions s r ↔ Equiv.Perm.fixedPointCount π.2 = r := by
  simp [partialDerangedPartitions]

/-- Decomposition of `partialDerangedPartitions s r` as the sigma finset over partitions
`P : Finpartition s` of the rencontre finsets `Equiv.Perm.rencontres P.parts r`. -/
theorem partialDerangedPartitions_eq_sigma_rencontres {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    partialDerangedPartitions s r =
      (Finset.univ : Finset (Finpartition s)).sigma fun P ↦ Equiv.Perm.rencontres P.parts r := by
  ext ⟨P, σ⟩
  simp [Equiv.Perm.mem_rencontres_iff]

/-- The finset of deranged partitions of `s`: ordered block partitions `(P, σ)` of `s` whose block
permutation `σ` is a derangement (fixes no block of `P`). -/
def derangedPartitions {α : Type*} [DecidableEq α] (s : Finset α) :
    Finset (OrderedBlockPartition s) :=
  Finset.univ.filter fun π ↦ π.2 ∈ derangements π.1.parts

theorem derangedPartitions_def {α : Type*} [DecidableEq α] (s : Finset α) :
    derangedPartitions s = Finset.univ.filter fun π ↦ π.2 ∈ derangements π.1.parts := by
  rfl

@[simp, grind =]
theorem mem_derangedPartitions {α : Type*} [DecidableEq α] {s : Finset α}
    {π : OrderedBlockPartition s} :
    π ∈ derangedPartitions s ↔ π.2 ∈ derangements π.1.parts := by
  simp [derangedPartitions]

@[simp]
theorem partialDerangedPartitions_zero {α : Type*} [DecidableEq α] (s : Finset α) :
    partialDerangedPartitions s 0 = derangedPartitions s := by
  ext π
  simp [Equiv.Perm.mem_derangements_iff_fixedPointCount_eq_zero]

/-- No ordered block partition of `s` can fix strictly more than `#s` blocks. -/
theorem partialDerangedPartitions_eq_empty_of_lt {α : Type*} [DecidableEq α] {s : Finset α}
    {r : ℕ} (h : #s < r) :
    partialDerangedPartitions s r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_partialDerangedPartitions] at hπ
  have hle : Equiv.Perm.fixedPointCount π.2 ≤ #s := by
    calc
      Equiv.Perm.fixedPointCount π.2 ≤ Fintype.card π.1.parts :=
        Equiv.Perm.fixedPointCount_le_card π.2
      _ = #π.1.parts := Fintype.card_coe _
      _ ≤ #s := π.1.card_parts_le_card
  omega

/-- Fiberwise double-counting enumeration of $r$-partial deranged partitions of `s`: partitioning
`s` into `k` blocks in `(#s).stirlingSecond k` ways and permuting those `k` blocks with `r` fixed
points in `Nat.rencontreNumber k r` ways. -/
theorem card_partialDerangedPartitions {α : Type*} [DecidableEq α] (s : Finset α) (r : ℕ) :
    #(partialDerangedPartitions s r) =
      ∑ k ∈ Finset.range (#s + 1), (#s).stirlingSecond k * Nat.rencontreNumber k r := by
  rw [partialDerangedPartitions_eq_sigma_rencontres, Finset.card_sigma]
  have hrenc : ∀ P : Finpartition s,
      #(Equiv.Perm.rencontres P.parts r) = Nat.rencontreNumber #P.parts r := fun P ↦ by
    rw [Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements, Fintype.card_coe,
      Nat.rencontreNumber_eq_choose_mul_numDerangements]
  simp_rw [hrenc]
  rw [sum_finpartition_by_card_parts s (fun k ↦ Nat.rencontreNumber k r)]
  rfl

/-- Fiberwise double-counting enumeration of deranged partitions of `s` in terms of Stirling
numbers of the second kind and derangement numbers. -/
theorem card_derangedPartitions {α : Type*} [DecidableEq α] (s : Finset α) :
    #(derangedPartitions s) =
      ∑ k ∈ Finset.range (#s + 1), (#s).stirlingSecond k * numDerangements k := by
  rw [← partialDerangedPartitions_zero, card_partialDerangedPartitions]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.rencontreNumber_zero]

/-- Summing the counts of $r$-partial deranged partitions of `s` over all `0 ≤ r ≤ #s` recovers
the ordered Bell number `(#s).orderedBell`. -/
theorem sum_card_partialDerangedPartitions {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ r ∈ Finset.range (#s + 1), #(partialDerangedPartitions s r) = (#s).orderedBell := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (OrderedBlockPartition s)),
      Equiv.Perm.fixedPointCount π.2 ∈ Finset.range (#s + 1) := fun π _ ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Equiv.Perm.fixedPointCount_le_card π.2).trans
      ((Fintype.card_coe _).le.trans π.1.card_parts_le_card)
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, card_orderedBlockPartition] at hfib
  exact hfib.symm.trans (Finset.sum_congr rfl fun r _ ↦ rfl)

/-! ### $r$-partial deranged Bell numbers, deranged Bell numbers, and the `[5]` block example -/

/-- The $r$-partial deranged Bell number $\tilde{w}_{n, r}$: the number of $r$-partial deranged
partitions of `[n] = {1, ..., n}` (`Finset.Icc 1 n`). -/
def partialDerangedBell (n r : ℕ) : ℕ :=
  #(partialDerangedPartitions (Finset.Icc 1 n) r)

theorem partialDerangedBell_def (n r : ℕ) :
    partialDerangedBell n r = #(partialDerangedPartitions (Finset.Icc 1 n) r) := by
  rfl

/-- The deranged Bell number $\tilde{w}_n$: the number of deranged partitions of
`[n] = {1, ..., n}` (`Finset.Icc 1 n`). -/
def derangedBell (n : ℕ) : ℕ :=
  #(derangedPartitions (Finset.Icc 1 n))

theorem derangedBell_def (n : ℕ) :
    derangedBell n = #(derangedPartitions (Finset.Icc 1 n)) := by
  rfl

@[simp]
theorem partialDerangedBell_zero_right (n : ℕ) :
    partialDerangedBell n 0 = derangedBell n := by
  rw [partialDerangedBell_def, derangedBell_def, partialDerangedPartitions_zero]

private lemma card_Icc_one (n : ℕ) : #(Finset.Icc 1 n) = n := by
  simp

/-- Double-counting formula for the $r$-partial deranged Bell numbers:
$\tilde{w}_{n, r} = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} d_{k, r}$. -/
theorem partialDerangedBell_eq_sum (n r : ℕ) :
    partialDerangedBell n r =
      ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k * Nat.rencontreNumber k r := by
  rw [partialDerangedBell_def, card_partialDerangedPartitions, card_Icc_one]

/-- Summation form of `partialDerangedBell n r` restricted to `k ∈ Finset.Icc r n`, since
`Nat.rencontreNumber k r = 0` for `k < r`. -/
theorem partialDerangedBell_eq_sum_Icc (n r : ℕ) :
    partialDerangedBell n r =
      ∑ k ∈ Finset.Icc r n, n.stirlingSecond k * Nat.rencontreNumber k r := by
  rw [partialDerangedBell_eq_sum]
  symm
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.mem_Icc.1 hk).2)) fun k hk hnot ↦ ?_
  have hlt : k < r := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mem_Icc, not_and_or] at hnot
    omega
  rw [Nat.rencontreNumber_eq_zero_of_lt hlt, mul_zero]

/-- Double-counting formula for the deranged Bell numbers:
$\tilde{w}_n = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} d_k$. -/
theorem derangedBell_eq_sum (n : ℕ) :
    derangedBell n = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k * numDerangements k := by
  rw [derangedBell_def, card_derangedPartitions, card_Icc_one]

/-- On any finite set `s`, the number of $r$-partial deranged partitions depends only on `#s` and
equals `partialDerangedBell (#s) r`. -/
theorem card_partialDerangedPartitions_eq_partialDerangedBell {α : Type*} [DecidableEq α]
    (s : Finset α) (r : ℕ) :
    #(partialDerangedPartitions s r) = partialDerangedBell (#s) r := by
  rw [card_partialDerangedPartitions, partialDerangedBell_eq_sum]

/-- On any finite set `s`, the number of deranged partitions depends only on `#s` and equals
`derangedBell (#s)`. -/
theorem card_derangedPartitions_eq_derangedBell {α : Type*} [DecidableEq α] (s : Finset α) :
    #(derangedPartitions s) = derangedBell (#s) := by
  rw [card_derangedPartitions, derangedBell_eq_sum]

/-- Transport of $r$-partial deranged partition counts to `Fin n`. -/
theorem card_partialDerangedPartitions_fin (n r : ℕ) :
    #(partialDerangedPartitions (Finset.univ : Finset (Fin n)) r) = partialDerangedBell n r := by
  rw [card_partialDerangedPartitions_eq_partialDerangedBell, Finset.card_univ, Fintype.card_fin]

/-- Transport of deranged partition counts to `Fin n`. -/
theorem card_derangedPartitions_fin (n : ℕ) :
    #(derangedPartitions (Finset.univ : Finset (Fin n))) = derangedBell n := by
  rw [card_derangedPartitions_eq_derangedBell, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem partialDerangedBell_zero_left (r : ℕ) :
    partialDerangedBell 0 r = if r = 0 then 1 else 0 := by
  rw [partialDerangedBell_eq_sum, Finset.range_one, Finset.sum_singleton, Nat.stirlingSecond_zero,
    one_mul]
  split_ifs with hr
  · subst hr
    exact Nat.rencontreNumber_self 0
  · exact Nat.rencontreNumber_eq_zero_of_lt (Nat.pos_of_ne_zero hr)

@[simp]
theorem derangedBell_zero : derangedBell 0 = 1 := by
  rw [← partialDerangedBell_zero_right, partialDerangedBell_zero_left]
  simp

/-- Base evaluation $\tilde{w}_{0, 0} = 1$. -/
theorem partialDerangedBell_zero_zero : partialDerangedBell 0 0 = 1 := by
  simp

/-- Vanishing of $\tilde{w}_{n, r}$ whenever $n < r$. -/
theorem partialDerangedBell_eq_zero_of_lt {n r : ℕ} (h : n < r) :
    partialDerangedBell n r = 0 := by
  rw [partialDerangedBell_def, Finset.card_eq_zero]
  exact partialDerangedPartitions_eq_empty_of_lt (by simpa using h)

@[simp]
theorem partialDerangedBell_self (n : ℕ) : partialDerangedBell n n = 1 := by
  rw [partialDerangedBell_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton,
    Nat.stirlingSecond_self, Nat.rencontreNumber_self, mul_one]

@[simp]
theorem derangedBell_one : derangedBell 1 = 0 := by
  rw [derangedBell_eq_sum, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.stirlingSecond_succ_zero, zero_mul, zero_add, Nat.stirlingSecond_self,
    numDerangements_one, mul_zero]

/-- Explicit evaluation $\tilde{w}_2 = 1$. -/
theorem derangedBell_two : derangedBell 2 = 1 := by
  rw [derangedBell_eq_sum]
  decide

/-- Explicit evaluation $\tilde{w}_3 = 5$. -/
theorem derangedBell_three : derangedBell 3 = 5 := by
  rw [derangedBell_eq_sum]
  decide

/-- Summing $\tilde{w}_{n, r}$ over $0 \le r \le n$ yields the ordered Bell number $w_n$. -/
theorem sum_partialDerangedBell (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), partialDerangedBell n r = n.orderedBell := by
  simpa [partialDerangedBell_def, card_Icc_one] using
    sum_card_partialDerangedPartitions (Finset.Icc 1 n)

/-- The concrete $3$-block partition `{{1, 2}, {3, 4}, {5}}` of `[5] = Finset.Icc 1 5`. -/
def examplePartitionFive : Finpartition (Finset.Icc 1 5) where
  parts := {{1, 2}, {3, 4}, {5}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe]
    decide
  sup_parts := by decide
  bot_notMem := by decide

@[simp]
theorem examplePartitionFive_parts :
    examplePartitionFive.parts = {{1, 2}, {3, 4}, {5}} := by
  rfl

/-- The partition `examplePartitionFive` of `[5]` has `3` blocks. -/
theorem card_examplePartitionFive_parts : #examplePartitionFive.parts = 3 := by
  decide

private lemma card_rencontres_examplePartitionFive (r : ℕ) :
    #(Equiv.Perm.rencontres examplePartitionFive.parts r) = Nat.rencontreNumber 3 r := by
  rw [Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements, Fintype.card_coe,
    card_examplePartitionFive_parts, Nat.rencontreNumber_eq_choose_mul_numDerangements]

/-- On `{{1, 2}, {3, 4}, {5}}`, exactly `2` block permutations fix `0` blocks. -/
theorem card_rencontres_examplePartitionFive_zero :
    #(Equiv.Perm.rencontres examplePartitionFive.parts 0) = 2 := by
  rw [card_rencontres_examplePartitionFive, Nat.rencontreNumber_three_zero]

/-- On `{{1, 2}, {3, 4}, {5}}`, exactly `3` block permutations fix `1` block. -/
theorem card_rencontres_examplePartitionFive_one :
    #(Equiv.Perm.rencontres examplePartitionFive.parts 1) = 3 := by
  rw [card_rencontres_examplePartitionFive, Nat.rencontreNumber_three_one]

/-- On `{{1, 2}, {3, 4}, {5}}`, `0` block permutations fix `2` blocks. -/
theorem card_rencontres_examplePartitionFive_two :
    #(Equiv.Perm.rencontres examplePartitionFive.parts 2) = 0 := by
  rw [card_rencontres_examplePartitionFive, Nat.rencontreNumber_three_two]

/-- On `{{1, 2}, {3, 4}, {5}}`, exactly `1` block permutation fixes all `3` blocks. -/
theorem card_rencontres_examplePartitionFive_three :
    #(Equiv.Perm.rencontres examplePartitionFive.parts 3) = 1 := by
  rw [card_rencontres_examplePartitionFive, Nat.rencontreNumber_three_three]

/-- Complete verification of the fixed-block classification table on `{{1, 2}, {3, 4}, {5}}` of
`[5]`, giving counts `2, 3, 0, 1` for `r = 0, 1, 2, 3` fixed blocks respectively. -/
theorem card_rencontres_examplePartitionFive_table :
    #examplePartitionFive.parts = 3 ∧
      #(Equiv.Perm.rencontres examplePartitionFive.parts 0) = 2 ∧
      #(Equiv.Perm.rencontres examplePartitionFive.parts 1) = 3 ∧
      #(Equiv.Perm.rencontres examplePartitionFive.parts 2) = 0 ∧
      #(Equiv.Perm.rencontres examplePartitionFive.parts 3) = 1 :=
  ⟨card_examplePartitionFive_parts,
    card_rencontres_examplePartitionFive_zero,
    card_rencontres_examplePartitionFive_one,
    card_rencontres_examplePartitionFive_two,
    card_rencontres_examplePartitionFive_three⟩

/-! ### Truncated ordered Bell numbers -/

/-- The truncated ordered Bell number ${}_r w_n = \sum_{k=r}^n \genfrac{\{}{\}}{0pt}{}{n}{k} k!$. -/
def truncatedOrderedBell (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc r n, n.stirlingSecond k * k.factorial

theorem truncatedOrderedBell_def (r n : ℕ) :
    truncatedOrderedBell r n = ∑ k ∈ Finset.Icc r n, n.stirlingSecond k * k.factorial := by
  rfl

@[simp]
theorem truncatedOrderedBell_zero_left (n : ℕ) :
    truncatedOrderedBell 0 n = n.orderedBell := by
  rw [truncatedOrderedBell_def, ← Nat.range_succ_eq_Icc_zero, orderedBell_eq_sum]

/-- Vanishing of the truncated ordered Bell number ${}_r w_n$ when $n < r$. -/
theorem truncatedOrderedBell_eq_zero_of_lt {r n : ℕ} (h : n < r) :
    truncatedOrderedBell r n = 0 := by
  rw [truncatedOrderedBell_def, Finset.Icc_eq_empty (not_le.2 h), Finset.sum_empty]

@[simp]
theorem truncatedOrderedBell_self (n : ℕ) :
    truncatedOrderedBell n n = n.factorial := by
  rw [truncatedOrderedBell_def, Finset.Icc_self, Finset.sum_singleton, Nat.stirlingSecond_self,
    one_mul]

/-! ### $r$-partial deranged Bell polynomials and deranged Bell polynomials -/

/-- The $r$-partial deranged Bell polynomial
$\tilde{w}_{n, r}(y) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} d_{k, r} y^k$ over `R`. -/
noncomputable def partialDerangedBellPoly (R : Type*) [Semiring R] (n r : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.stirlingSecond k * Nat.rencontreNumber k r : ℕ) : R) * Polynomial.X ^ k

theorem partialDerangedBellPoly_def (R : Type*) [Semiring R] (n r : ℕ) :
    partialDerangedBellPoly R n r =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.stirlingSecond k * Nat.rencontreNumber k r : ℕ) : R) *
          Polynomial.X ^ k := by
  rfl

/-- Summation form of `partialDerangedBellPoly R n r` restricted to `k ∈ Finset.Icc r n`, since
`Nat.rencontreNumber k r = 0` for `k < r`. -/
theorem partialDerangedBellPoly_eq_sum_Icc (R : Type*) [Semiring R] (n r : ℕ) :
    partialDerangedBellPoly R n r =
      ∑ k ∈ Finset.Icc r n,
        Polynomial.C ((n.stirlingSecond k * Nat.rencontreNumber k r : ℕ) : R) *
          Polynomial.X ^ k := by
  rw [partialDerangedBellPoly_def]
  symm
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.mem_Icc.1 hk).2)) fun k hk hnot ↦ ?_
  have hlt : k < r := by
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Finset.mem_Icc, not_and_or] at hnot
    omega
  rw [Nat.rencontreNumber_eq_zero_of_lt hlt, mul_zero, Nat.cast_zero, C_0, zero_mul]

/-- The deranged Bell polynomial $\tilde{w}_n(y) = \tilde{w}_{n, 0}(y)$ over `R`. -/
noncomputable def derangedBellPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R :=
  partialDerangedBellPoly R n 0

theorem derangedBellPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    derangedBellPoly R n = partialDerangedBellPoly R n 0 := by
  rfl

/-- Explicit monomial expansion of the deranged Bell polynomial
$\tilde{w}_n(y) = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k} d_k y^k$. -/
theorem derangedBellPoly_eq_sum (R : Type*) [Semiring R] (n : ℕ) :
    derangedBellPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.stirlingSecond k * numDerangements k : ℕ) : R) * Polynomial.X ^ k := by
  rw [derangedBellPoly_def, partialDerangedBellPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.rencontreNumber_zero]

@[simp]
theorem partialDerangedBellPoly_zero_right (R : Type*) [Semiring R] (n : ℕ) :
    partialDerangedBellPoly R n 0 = derangedBellPoly R n := by
  rfl

@[simp, grind =]
theorem coeff_partialDerangedBellPoly (R : Type*) [Semiring R] (n r k : ℕ) :
    (partialDerangedBellPoly R n r).coeff k =
      (n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R) := by
  rw [partialDerangedBellPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff, Nat.cast_mul]
  split_ifs with hkn
  · rfl
  · rw [Nat.stirlingSecond_eq_zero_of_lt (not_le.1 hkn), Nat.cast_zero, zero_mul]

@[simp, grind =]
theorem coeff_derangedBellPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (derangedBellPoly R n).coeff k = (n.stirlingSecond k : R) * (numDerangements k : R) := by
  rw [derangedBellPoly_def, coeff_partialDerangedBellPoly, Nat.rencontreNumber_zero]

private lemma eval_sum_poly {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (y : R) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- Pointwise evaluation of the $r$-partial deranged Bell polynomial at `y : R`. -/
theorem eval_partialDerangedBellPoly {R : Type*} [Semiring R] (n r : ℕ) (y : R) :
    (partialDerangedBellPoly R n r).eval y =
      ∑ k ∈ Finset.range (n + 1),
        (n.stirlingSecond k : R) * (Nat.rencontreNumber k r : R) * y ^ k := by
  rw [partialDerangedBellPoly_def, eval_sum_poly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul]

/-- Pointwise evaluation of the deranged Bell polynomial at `y : R`. -/
theorem eval_derangedBellPoly {R : Type*} [Semiring R] (n : ℕ) (y : R) :
    (derangedBellPoly R n).eval y =
      ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : R) * (numDerangements k : R) * y ^ k := by
  rw [derangedBellPoly_def, eval_partialDerangedBellPoly]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.rencontreNumber_zero]

@[simp]
theorem partialDerangedBellPoly_zero_left (R : Type*) [Semiring R] (r : ℕ) :
    partialDerangedBellPoly R 0 r = if r = 0 then 1 else 0 := by
  rw [partialDerangedBellPoly_def, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    Nat.stirlingSecond_zero, one_mul]
  split_ifs with hr
  · subst hr
    simp
  · rw [Nat.rencontreNumber_eq_zero_of_lt (Nat.pos_of_ne_zero hr), Nat.cast_zero, C_0]

@[simp]
theorem derangedBellPoly_zero (R : Type*) [Semiring R] :
    derangedBellPoly R 0 = 1 := by
  rw [derangedBellPoly_def, partialDerangedBellPoly_zero_left]
  simp

/-- Vanishing of the $r$-partial deranged Bell polynomial when $n < r$. -/
theorem partialDerangedBellPoly_eq_zero_of_lt {R : Type*} [Semiring R] {n r : ℕ} (h : n < r) :
    partialDerangedBellPoly R n r = 0 := by
  ext k
  rw [coeff_partialDerangedBellPoly, coeff_zero]
  rcases le_or_gt k n with hkn | hnk
  · rw [Nat.rencontreNumber_eq_zero_of_lt (lt_of_le_of_lt hkn h), Nat.cast_zero, mul_zero]
  · rw [Nat.stirlingSecond_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul]

/-- Diagonal specialization $\tilde{w}_{n, n}(y) = y^n$. -/
theorem partialDerangedBellPoly_self (R : Type*) [Semiring R] (n : ℕ) :
    partialDerangedBellPoly R n n = Polynomial.X ^ n := by
  ext k
  rw [coeff_partialDerangedBellPoly, coeff_X_pow]
  split_ifs with hkn
  · subst hkn
    rw [Nat.stirlingSecond_self, Nat.rencontreNumber_self, Nat.cast_one, one_mul]
  · rcases lt_or_gt_of_ne hkn with hlt | hgt
    · rw [Nat.rencontreNumber_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · rw [Nat.stirlingSecond_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]

/-- The degree of `partialDerangedBellPoly R n r` is at most `n`. -/
theorem natDegree_partialDerangedBellPoly_le (R : Type*) [Semiring R] (n r : ℕ) :
    (partialDerangedBellPoly R n r).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hnk
  rw [coeff_partialDerangedBellPoly, Nat.stirlingSecond_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul]

/-- The degree of `derangedBellPoly R n` is at most `n`. -/
theorem natDegree_derangedBellPoly_le (R : Type*) [Semiring R] (n : ℕ) :
    (derangedBellPoly R n).natDegree ≤ n :=
  natDegree_partialDerangedBellPoly_le R n 0

@[simp]
theorem eval_one_partialDerangedBellPoly {R : Type*} [Semiring R] (n r : ℕ) :
    (partialDerangedBellPoly R n r).eval 1 = (partialDerangedBell n r : R) := by
  rw [eval_partialDerangedBellPoly, partialDerangedBell_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Nat.cast_mul]

@[simp]
theorem eval_one_derangedBellPoly {R : Type*} [Semiring R] (n : ℕ) :
    (derangedBellPoly R n).eval 1 = (derangedBell n : R) := by
  rw [derangedBellPoly_def, eval_one_partialDerangedBellPoly, partialDerangedBell_zero_right]

@[simp]
theorem map_partialDerangedBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n r : ℕ) :
    (partialDerangedBellPoly R n r).map f = partialDerangedBellPoly S n r := by
  ext k
  simp

@[simp]
theorem map_derangedBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (derangedBellPoly R n).map f = derangedBellPoly S n := by
  rw [derangedBellPoly_def, map_partialDerangedBellPoly, partialDerangedBellPoly_zero_right]

end Papers.arxiv_2507_21643
