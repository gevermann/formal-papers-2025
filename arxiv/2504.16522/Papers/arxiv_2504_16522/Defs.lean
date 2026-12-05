module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Nazmiye Alemdar, Mariam
   Zaarour, Hüseyin Altındiş, "On Bell numbers of type $D$", arXiv:2504.16522 (v1),
   https://arxiv.org/abs/2504.16522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TypeBStirling.SignedBell
public import PaperLib.Combinatorics.TypeBStirling.SignedEnumeration

import Mathlib.Tactic.NormNum

/-!
# Definitions and Basic Identities for Bell Numbers of Type $D$ (`arXiv:2504.16522v1`)

This module introduces the type $D$ Bell numbers `bellTypeD` ($D(n)$) as the cardinality of all
type $D$ finite set partitions on the symmetric integer interval $\langle n \rangle =
\{-n, \dots, 0, \dots, n\}$, proves the row-sum expression $D(n) = \sum_{k=0}^{n} S_D(n, k)$
(Definition 2.1 of `arXiv:2504.16522v1`), relates $D(n)$ to the type $B$ Bell numbers $B(n)$ via
the count of signed partitions with a singleton positive zero-block, and evaluates $D(n)$ for
$0 \le n \le 7$ (Table 3).

## Main declarations

- `Papers.arxiv_2504_16522.bellTypeD`: Bell number $D(n)$ of type $D$, counting all type $D$ set
  partitions of `Finset.signedIcc n`.
- `Papers.arxiv_2504_16522.bellTypeD_eq_sum_stirlingSecondD`: Definition 2.1 identity
  $D(n) = \sum_{k=0}^{n} S_D(n, k)$.
- `Papers.arxiv_2504_16522.bellTypeD_add_eq_bellB`,
  `Papers.arxiv_2504_16522.cast_bellTypeD_int`: relation
  $D(n) + n \sum_{k=0}^{n - 1} 2^{n - 1 - k} S(n - 1, k) = B(n)$ and its integer subtraction form.
- `Papers.arxiv_2504_16522.bellTypeD_zero` through `Papers.arxiv_2504_16522.bellTypeD_seven`:
  exact values $D(0) = 1$, $D(1) = 1$, $D(2) = 4$, $D(3) = 15$, $D(4) = 72$, $D(5) = 403$,
  $D(6) = 2546$, and $D(7) = 17867$ from Table 3.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.16522v1`):

- Section 2, Definition 2.1 (lines 258--261): `bellTypeD`, `bellTypeD_def`,
  `bellTypeD_eq_sum_stirlingSecondD`.
- Section 1, lines 181--182 & Section 2, line 306: `bellTypeD_add_eq_bellB`,
  `cast_bellTypeD_int`.
- Section 1, Table 3 (`\label{tab3}`, lines 187--206): `bellTypeD_zero`, `bellTypeD_one`,
  `bellTypeD_two`, `bellTypeD_three`, `bellTypeD_four`, `bellTypeD_five`, `bellTypeD_six`,
  `bellTypeD_seven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_16522

open Finset

/-- Bell number $D(n)$ of type $D$, defined as the number of all type $D$ set partitions of
$\langle n \rangle = \{-n, \dots, 0, \dots, n\}$. -/
def bellTypeD (n : ℕ) : ℕ :=
  #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD}

/-- Unfolding identity for `bellTypeD`. -/
theorem bellTypeD_def (n : ℕ) :
    bellTypeD n = #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD} := by
  rfl

private lemma card_parts_le_signedIcc {n : ℕ} (P : Finpartition (Finset.signedIcc n)) :
    #P.parts ≤ #(Finset.signedIcc n) := by
  have hsum : ∑ B ∈ P.parts, #B = #(Finset.signedIcc n) := by
    simpa [P.biUnion_parts] using
      (Finset.card_biUnion (s := P.parts) (t := id)
        (fun A hA B hB hne ↦ P.disjoint hA hB hne)).symm
  calc
    #P.parts = ∑ _B ∈ P.parts, 1 := by simp
    _ ≤ ∑ B ∈ P.parts, #B :=
      Finset.sum_le_sum fun B hB ↦ Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    _ = #(Finset.signedIcc n) := hsum

/-- Row-sum identity $D(n) = \sum_{k=0}^{n} S_D(n, k)$ for all $n \in \mathbb{N}$. -/
theorem bellTypeD_eq_sum_stirlingSecondD (n : ℕ) :
    bellTypeD n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondD n k := by
  rw [bellTypeD_def]
  let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
    {P : Finpartition (Finset.signedIcc n) | P.IsTypeD}
  have hfiber :
      #S₀ = ∑ k ∈ Finset.range (n + 1), #{P ∈ S₀ | P.pairedBlockCount = k} := by
    refine Finset.card_eq_sum_card_fiberwise (s := S₀) (f := Finpartition.pairedBlockCount)
      fun P hP ↦ Finset.mem_range.mpr ?_
    have hPsig := (Finset.mem_filter.mp hP).2.isSigned
    have hle := card_parts_le_signedIcc P
    rw [hPsig.card_parts_eq_two_mul_pairedBlockCount_add_one, Finset.card_signedIcc] at hle
    omega
  change #S₀ = _
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.stirlingSecondD_def]
  refine congrArg Finset.card ?_
  ext P
  simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Partitioning signed partitions of $\langle n \rangle$ into type $D$ partitions and those whose
zero-block contains a unique positive element gives
$D(n) + n \sum_{k=0}^{n - 1} 2^{n - 1 - k} S(n - 1, k) = B(n)$. -/
theorem bellTypeD_add_eq_bellB (n : ℕ) :
    bellTypeD n +
        n * ∑ k ∈ Finset.range n, 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k =
      Nat.bellB n := by
  rw [bellTypeD_def, Nat.bellB_def, ← Finpartition.card_isSigned_posZeroBlock_card_one_total]
  let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
    {P : Finpartition (Finset.signedIcc n) | P.IsSigned}
  have hD :
      #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD} =
        #(S₀.filter fun P ↦ #P.posZeroBlock ≠ 1) := by
    refine congrArg Finset.card ?_
    ext P
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.isTypeD_iff]
  have h1 :
      #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ #P.posZeroBlock = 1} =
        #(S₀.filter fun P ↦ #P.posZeroBlock = 1) := by
    refine congrArg Finset.card ?_
    ext P
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hD, h1, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := S₀) (fun P ↦ #P.posZeroBlock = 1)

/-- Integer subtraction identity
$D(n) = B(n) - n \sum_{k=0}^{n - 1} 2^{n - 1 - k} S(n - 1, k)$ in $\mathbb{Z}$. -/
theorem cast_bellTypeD_int (n : ℕ) :
    (bellTypeD n : ℤ) =
      (Nat.bellB n : ℤ) -
        (n : ℤ) * ∑ k ∈ Finset.range n,
          (2 : ℤ) ^ (n - 1 - k) * ((n - 1).stirlingSecond k : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (bellTypeD_add_eq_bellB n)
  push_cast at h
  omega

/-- Evaluation $D(0) = 1$. -/
@[simp]
theorem bellTypeD_zero : bellTypeD 0 = 1 := by
  simp [bellTypeD_eq_sum_stirlingSecondD]

/-- Evaluation $D(1) = 1$. -/
@[simp]
theorem bellTypeD_one : bellTypeD 1 = 1 := by
  simp [bellTypeD_eq_sum_stirlingSecondD, Finset.sum_range_succ]

private lemma bellB_three : Nat.bellB 3 = 24 := by
  rw [Nat.bellB_succ 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [Nat.bellB_two, Nat.bellB_one, Nat.bellB_zero]

private lemma bellB_four : Nat.bellB 4 = 116 := by
  rw [Nat.bellB_succ 3]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [bellB_three, Nat.bellB_two, Nat.bellB_one, Nat.bellB_zero]

private lemma bellB_five : Nat.bellB 5 = 648 := by
  rw [Nat.bellB_succ 4]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self]
  norm_num [bellB_four, bellB_three, Nat.bellB_two, Nat.bellB_one, Nat.bellB_zero]

private lemma bellB_six : Nat.bellB 6 = 4088 := by
  rw [Nat.bellB_succ 5]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self]
  norm_num [bellB_five, bellB_four, bellB_three, Nat.bellB_two, Nat.bellB_one, Nat.bellB_zero]

private lemma bellB_seven : Nat.bellB 7 = 28640 := by
  rw [Nat.bellB_succ 6]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self]
  norm_num [bellB_six, bellB_five, bellB_four, bellB_three, Nat.bellB_two, Nat.bellB_one,
    Nat.bellB_zero]

private lemma stirling_sum_one :
    ∑ k ∈ Finset.range 2, 2 ^ (1 - k) * (1 : ℕ).stirlingSecond k = 1 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

private lemma stirling_sum_two :
    ∑ k ∈ Finset.range 3, 2 ^ (2 - k) * (2 : ℕ).stirlingSecond k = 3 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

private lemma stirling_sum_three :
    ∑ k ∈ Finset.range 4, 2 ^ (3 - k) * (3 : ℕ).stirlingSecond k = 11 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

private lemma stirling_sum_four :
    ∑ k ∈ Finset.range 5, 2 ^ (4 - k) * (4 : ℕ).stirlingSecond k = 49 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

private lemma stirling_sum_five :
    ∑ k ∈ Finset.range 6, 2 ^ (5 - k) * (5 : ℕ).stirlingSecond k = 257 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

private lemma stirling_sum_six :
    ∑ k ∈ Finset.range 7, 2 ^ (6 - k) * (6 : ℕ).stirlingSecond k = 1539 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_self]
  norm_num

/-- Evaluation $D(2) = 4$. -/
theorem bellTypeD_two : bellTypeD 2 = 4 := by
  have h := bellTypeD_add_eq_bellB 2
  norm_num [Nat.bellB_two, stirling_sum_one] at h
  exact h

/-- Evaluation $D(3) = 15$. -/
theorem bellTypeD_three : bellTypeD 3 = 15 := by
  have h := bellTypeD_add_eq_bellB 3
  norm_num [bellB_three, stirling_sum_two] at h
  exact h

/-- Evaluation $D(4) = 72$. -/
theorem bellTypeD_four : bellTypeD 4 = 72 := by
  have h := bellTypeD_add_eq_bellB 4
  norm_num [bellB_four, stirling_sum_three] at h
  exact h

/-- Evaluation $D(5) = 403$. -/
theorem bellTypeD_five : bellTypeD 5 = 403 := by
  have h := bellTypeD_add_eq_bellB 5
  norm_num [bellB_five, stirling_sum_four] at h
  exact h

/-- Evaluation $D(6) = 2546$. -/
theorem bellTypeD_six : bellTypeD 6 = 2546 := by
  have h := bellTypeD_add_eq_bellB 6
  norm_num [bellB_six, stirling_sum_five] at h
  exact h

/-- Evaluation $D(7) = 17867$. -/
theorem bellTypeD_seven : bellTypeD 7 = 17867 := by
  have h := bellTypeD_add_eq_bellB 7
  norm_num [bellB_seven, stirling_sum_six] at h
  exact h

end Papers.arxiv_2504_16522
