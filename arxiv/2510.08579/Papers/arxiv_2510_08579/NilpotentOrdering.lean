module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08579.Defs

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank-Certificate for Nilpotent Part Ordering

This module formalizes Section 4 of Shih-Yu Chang,
*Spectral and Nilpotent Matrix Orderings: Comparison and Applications in Dynamic Systems*
(`arXiv:2510.08579v1`):

1. **Jordan block size counts, conjugate partitions, and shifted-power ranks**:
   the block-count function `jordanBlockCountGe` ($d_\ell^A$), its kernel-dimension difference
   formula (`jordanBlockCountGe_eq_finrank_ker_sub`), partial sum identification with
   `finrank ℂ (ker ((A - μ I) ^ l))` (`sum_jordanBlockCountGe_eq_finrank_ker_pow`), shifted-power
   rank formula (`rank_sub_pow_eq_sub_sum_jordanBlockCountGe`), and equality with partial sums of
   the conjugate partition (`sum_jordanBlockCountGe_eq_partitionPartialSum_conjugate`).
2. **Dominance order equivalence via shifted-power ranks**:
   equivalence of `PartitionDominanceLe`, equality of Jordan block multisets, and
   `PartitionDominanceLt` at an eigenvalue `μ` of equal algebraic multiplicity with pointwise
   inequalities, equalities, and strict inequalities of `((A - μ I) ^ l).rank`
   (`partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le`,
   `eigenJordanPartition_parts_eq_iff_forall_rank_eq`,
   `partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt`).
3. **Rank-Certificate Theorem**:
   characterizations of `NilpotentOrderLiteral`, `NilpotentLt`, and `NilpotentLexLe` between
   isospectral matrices (`sortedEigenvalues A = sortedEigenvalues B`) purely in terms of ranks of
   shifted matrix powers (`nilpotentOrderLiteral_iff_rank_certificate`,
   `nilpotentLt_iff_rank_certificate`, `nilpotentLexLe_iff_rank_certificate`).
4. **Worked `4 × 4` nilpotent example**:
   explicit verification for `example4A = diag(J_2(0), J_2(0))` and
   `example4B = diag(J_3(0), J_1(0))` certifying `PartitionDominanceLt` and `NilpotentLt` from
   the shifted-power ranks `(2, 0, 0, ...)` and `(2, 1, 0, ...)`.

## Main declarations

* `Papers.arxiv_2510_08579.jordanBlockCountGe`,
  `Papers.arxiv_2510_08579.jordanBlockCountGe_eq_finrank_ker_sub`,
  `Papers.arxiv_2510_08579.sum_jordanBlockCountGe_eq_finrank_ker_pow`,
  `Papers.arxiv_2510_08579.rank_sub_pow_eq_sub_sum_jordanBlockCountGe`,
  `Papers.arxiv_2510_08579.sum_jordanBlockCountGe_eq_partitionPartialSum_conjugate`.
* `Papers.arxiv_2510_08579.partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le`,
  `Papers.arxiv_2510_08579.eigenJordanPartition_parts_eq_iff_forall_rank_eq`,
  `Papers.arxiv_2510_08579.partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt`.
* `Papers.arxiv_2510_08579.nilpotentOrderLiteral_iff_rank_certificate`,
  `Papers.arxiv_2510_08579.nilpotentLt_iff_rank_certificate`,
  `Papers.arxiv_2510_08579.nilpotentLexLe_iff_rank_certificate`.
* `Papers.arxiv_2510_08579.example4A`,
  `Papers.arxiv_2510_08579.example4B`,
  `Papers.arxiv_2510_08579.sortedEigenvalues_example4A_eq_example4B`,
  `Papers.arxiv_2510_08579.forall_rank_example4A_pow_le_example4B_pow`,
  `Papers.arxiv_2510_08579.partitionDominanceLt_eigenJordanPartition_example4`,
  `Papers.arxiv_2510_08579.nilpotentLt_example4`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`:
* Section `\label{sec:Nilpotent Part Ordering}`:
  * Subsection `\label{sec:Certificate for Nilpotent Part Ordering}`
    (`Theorem \label{thm:Rank-Certificate for Nilpotent Part Ordering}`, Steps 1–3):
    `jordanBlockCountGe`, `jordanBlockCountGe_eq_finrank_ker_sub`,
    `sum_jordanBlockCountGe_eq_finrank_ker_pow`, `rank_sub_pow_eq_sub_sum_jordanBlockCountGe`,
    `sum_jordanBlockCountGe_eq_partitionPartialSum_conjugate`,
    `partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le`,
    `eigenJordanPartition_parts_eq_iff_forall_rank_eq`,
    `partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt`,
    `nilpotentOrderLiteral_iff_rank_certificate`, `nilpotentLt_iff_rank_certificate`,
    `nilpotentLexLe_iff_rank_certificate`.
  * Subsection `\label{sec:Example}`:
    `example4A`, `example4B`, `sortedEigenvalues_example4A_eq_example4B`,
    `rank_example4A_pow_one`, `rank_example4A_pow_two`, `rank_example4B_pow_one`,
    `rank_example4B_pow_two`, `rank_example4B_pow_three`,
    `forall_rank_example4A_pow_le_example4B_pow`,
    `partitionDominanceLt_eigenJordanPartition_example4`, `nilpotentLt_example4`.

## Formalization Notes

* Following the convention documented in `Papers.arxiv_2510_08579.Defs` for `\label{def: SNO}`,
  Theorem `\label{thm:Rank-Certificate for Nilpotent Part Ordering}` characterizes the literal
  existential relation `NilpotentOrderLiteral` using non-strict rank inequality at index `k`
  (`nilpotentOrderLiteral_iff_rank_certificate`), whereas the strict nilpotent order `NilpotentLt`
  requires strict rank inequality for at least one power (`nilpotentLt_iff_rank_certificate`) and
  the transitive lexicographic preorder `NilpotentLexLe` is the reflexive closure
  (`nilpotentLexLe_iff_rank_certificate`).
* In `\label{sec:Example}`, the narrative text mixes the bound variables `k` and `\ell` when
  stating universal quantification over matrix powers (`\mathrm{rank}(\bm{N}_A^\ell) \le
  \mathrm{rank}(\bm{N}_B^\ell)`); the mathematical statements quantify over all powers `l : ℕ`.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2510_08579

/-! ### 1. Jordan block size counts, conjugate partitions, and shifted-power ranks -/

/-- The number `d_l^A` of Jordan blocks of `A : Matrix (Fin n) (Fin n) ℂ` at eigenvalue `μ` of
size at least `l`. For `l ≥ 1`, this equals the `l`-th part of the conjugate partition
`(eigenJordanPartition A μ).conjugate`. -/
noncomputable def jordanBlockCountGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (l : ℕ) : ℕ :=
  ((eigenJordanPartition A μ).parts.filter (l ≤ ·)).card

/-- Definitional expansion of `jordanBlockCountGe`. -/
theorem jordanBlockCountGe_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (l : ℕ) :
    jordanBlockCountGe A μ l = ((eigenJordanPartition A μ).parts.filter (l ≤ ·)).card := by
  rfl

private theorem sum_map_min_succ_eq_add_card_filter_le (s : Multiset ℕ) (k : ℕ) :
    (s.map (min (k + 1))).sum = (s.map (min k)).sum + (s.filter (k + 1 ≤ ·)).card := by
  have hfilter :
      ((s.filter (k + 1 ≤ ·)).map (fun _ ↦ (1 : ℕ))).sum =
        (s.map (fun x ↦ if k + 1 ≤ x then 1 else 0)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      by_cases ha : k + 1 ≤ a
      · rw [Multiset.filter_cons_of_pos t ha, Multiset.map_cons, Multiset.sum_cons, ih,
          Multiset.map_cons, Multiset.sum_cons]
        simp only [ha, ↓reduceIte]
      · rw [Multiset.filter_cons_of_neg t ha, ih, Multiset.map_cons, Multiset.sum_cons]
        simp only [ha, ↓reduceIte, zero_add]
  have hcard : (s.filter (k + 1 ≤ ·)).card =
      ((s.filter (k + 1 ≤ ·)).map (fun _ ↦ (1 : ℕ))).sum := by simp
  rw [hcard, hfilter, ← Multiset.sum_map_add]
  congr 1
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  split_ifs <;> omega

private theorem finrank_ker_sub_pow_succ_eq_add_jordanBlockCountGe {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ) :
    Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ (k + 1)).mulVecLin)) =
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ k).mulVecLin)) +
      jordanBlockCountGe A μ (k + 1) := by
  rw [← sum_map_min_eigenJordanPartition A μ (k + 1),
    ← sum_map_min_eigenJordanPartition A μ k, jordanBlockCountGe_def]
  exact sum_map_min_succ_eq_add_card_filter_le (eigenJordanPartition A μ).parts k

/-- For `1 ≤ l`, `jordanBlockCountGe A μ l` equals
`finrank ℂ (ker ((A - μ I) ^ l)) - finrank ℂ (ker ((A - μ I) ^ (l - 1)))`. -/
theorem jordanBlockCountGe_eq_finrank_ker_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    {l : ℕ} (hl : 1 ≤ l) :
    jordanBlockCountGe A μ l =
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).mulVecLin)) -
      Module.finrank ℂ
        (LinearMap.ker
          (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ (l - 1)).mulVecLin)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Nat.succ_eq_add_one, finrank_ker_sub_pow_succ_eq_add_jordanBlockCountGe A μ k]
  simp

/-- Partial sums `∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i` equal the kernel dimension
`finrank ℂ (ker ((A - μ I) ^ l))` for every `l : ℕ`. -/
theorem sum_jordanBlockCountGe_eq_finrank_ker_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (l : ℕ) :
    ∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i =
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).mulVecLin)) := by
  induction l with
  | zero =>
    rw [pow_zero, Matrix.mulVecLin_one, LinearMap.ker_id]
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, add_comm,
      finrank_ker_sub_pow_succ_eq_add_jordanBlockCountGe A μ k]

/-- Rank-nullity identity for shifted powers `(A - μ I) ^ l`. -/
theorem rank_sub_pow_add_finrank_ker_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (l : ℕ) :
    ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank +
      Module.finrank ℂ
        (LinearMap.ker (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).mulVecLin)) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).mulVecLin)
  rw [Module.finrank_fin_fun] at h
  exact h

/-- For every `l : ℕ`,
`rank ((A - μ I) ^ l) = n - ∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i`. -/
theorem rank_sub_pow_eq_sub_sum_jordanBlockCountGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (l : ℕ) :
    ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank =
      n - ∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i := by
  rw [sum_jordanBlockCountGe_eq_finrank_ker_pow]
  have h := rank_sub_pow_add_finrank_ker_eq A μ l
  omega

private theorem list_sum_take_succ (L : List ℕ) (k : ℕ) :
    (L.take (k + 1)).sum = (L.take k).sum + L.getD k 0 := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih k, add_assoc]

/-- The partial sum `∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i` equals `partitionPartialSum`
of the conjugate partition `(eigenJordanPartition A μ).conjugate`. -/
theorem sum_jordanBlockCountGe_eq_partitionPartialSum_conjugate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (l : ℕ) :
    ∑ i ∈ Finset.Icc 1 l, jordanBlockCountGe A μ i =
      partitionPartialSum (eigenJordanPartition A μ).conjugate l := by
  induction l with
  | zero =>
    simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, add_comm, partitionPartialSum_def,
      partitionPartialSum_def, partitionSortedParts_def, list_sum_take_succ,
      Nat.Partition.conjugate_parts_sort, YoungDiagram.getD_rowLens,
      YoungDiagram.rowLen_transpose, YoungDiagram.colLen_ofPartition, jordanBlockCountGe_def]
    rfl

/-! ### 2. Dominance order equivalence via shifted-power ranks -/

/-- When `A` and `B` have the same algebraic multiplicity at `μ`,
`PartitionDominanceLe (eigenJordanPartition A μ) (eigenJordanPartition B μ)` holds if and only if
`((A - μ I) ^ l).rank ≤ ((B - μ I) ^ l).rank` for every `l : ℕ`. -/
theorem partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hm : A.charpoly.rootMultiplicity μ = B.charpoly.rootMultiplicity μ) :
    PartitionDominanceLe (eigenJordanPartition A μ) (eigenJordanPartition B μ) ↔
      ∀ l : ℕ,
        ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank ≤
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank := by
  let pA : Nat.Partition (B.charpoly.rootMultiplicity μ) :=
    Equiv.cast (congrArg Nat.Partition hm) (eigenJordanPartition A μ)
  have hpA_parts : pA.parts = (eigenJordanPartition A μ).parts :=
    TauCeti.parts_equivCast hm (eigenJordanPartition A μ)
  have hdom_cast :
      PartitionDominanceLe (eigenJordanPartition A μ) (eigenJordanPartition B μ) ↔
        PartitionDominanceLe pA (eigenJordanPartition B μ) :=
    partitionDominanceLe_congr_of_parts_eq hpA_parts.symm rfl
  rw [hdom_cast, partitionDominanceLe_iff_dominates,
    Nat.Partition.dominates_iff_forall_sum_map_min_le]
  refine forall_congr' fun l ↦ ?_
  rw [hpA_parts, sum_map_min_eigenJordanPartition A μ l, sum_map_min_eigenJordanPartition B μ l]
  have hA := rank_sub_pow_add_finrank_ker_eq A μ l
  have hB := rank_sub_pow_add_finrank_ker_eq B μ l
  omega

/-- When `A` and `B` have the same algebraic multiplicity at `μ`, their Jordan block multisets at
`μ` agree if and only if `((A - μ I) ^ l).rank = ((B - μ I) ^ l).rank` for every `l : ℕ`. -/
theorem eigenJordanPartition_parts_eq_iff_forall_rank_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hm : A.charpoly.rootMultiplicity μ = B.charpoly.rootMultiplicity μ) :
    (eigenJordanPartition A μ).parts = (eigenJordanPartition B μ).parts ↔
      ∀ l : ℕ,
        ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank =
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank := by
  let pA : Nat.Partition (B.charpoly.rootMultiplicity μ) :=
    Equiv.cast (congrArg Nat.Partition hm) (eigenJordanPartition A μ)
  have hpA_parts : pA.parts = (eigenJordanPartition A μ).parts :=
    TauCeti.parts_equivCast hm (eigenJordanPartition A μ)
  have hparts_iff :
      (eigenJordanPartition A μ).parts = (eigenJordanPartition B μ).parts ↔
        PartitionDominanceLe (eigenJordanPartition A μ) (eigenJordanPartition B μ) ∧
          PartitionDominanceLe (eigenJordanPartition B μ) (eigenJordanPartition A μ) := by
    refine ⟨fun heq ↦ ?_, fun ⟨hle₁, hle₂⟩ ↦ ?_⟩
    · simp only [partitionDominanceLe_iff, partitionPartialSum_eq_of_parts_eq heq]
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · have hdom₁ : (eigenJordanPartition B μ).Dominates pA :=
        (partitionDominanceLe_iff_dominates pA (eigenJordanPartition B μ)).mp
          ((partitionDominanceLe_congr_of_parts_eq hpA_parts.symm rfl).mp hle₁)
      have hdom₂ : pA.Dominates (eigenJordanPartition B μ) :=
        (partitionDominanceLe_iff_dominates (eigenJordanPartition B μ) pA).mp
          ((partitionDominanceLe_congr_of_parts_eq rfl hpA_parts.symm).mp hle₂)
      rw [← hpA_parts]
      exact congrArg Nat.Partition.parts (hdom₂.antisymm hdom₁)
  rw [hparts_iff, partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le hm,
    partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le hm.symm]
  exact ⟨fun ⟨h₁, h₂⟩ l ↦ le_antisymm (h₁ l) (h₂ l),
    fun heq ↦ ⟨fun l ↦ (heq l).le, fun l ↦ (heq l).ge⟩⟩

/-- Strict partition dominance `PartitionDominanceLt (eigenJordanPartition A μ)
(eigenJordanPartition B μ)` at an eigenvalue `μ` of equal algebraic multiplicity holds if and only
if `((A - μ I) ^ l).rank ≤ ((B - μ I) ^ l).rank` for all `l` and strictly `<` for at least one
`l`. -/
theorem partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hm : A.charpoly.rootMultiplicity μ = B.charpoly.rootMultiplicity μ) :
    PartitionDominanceLt (eigenJordanPartition A μ) (eigenJordanPartition B μ) ↔
      (∀ l : ℕ,
        ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank ≤
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank) ∧
      ∃ l : ℕ,
        ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank <
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ) ^ l).rank := by
  rw [partitionDominanceLt_iff, partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le hm,
    ne_eq, eigenJordanPartition_parts_eq_iff_forall_rank_eq hm]
  constructor
  · rintro ⟨hle, hne⟩
    refine ⟨hle, ?_⟩
    by_contra! hall
    exact hne fun l ↦ le_antisymm (hle l) (hall l)
  · rintro ⟨hle, l, hlt⟩
    refine ⟨hle, fun heq ↦ ?_⟩
    have := heq l
    omega

/-! ### 3. Theorem: Rank-Certificate for Nilpotent Part Ordering -/

private theorem distinctEigenvalues_eq_of_sortedEigenvalues_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B) :
    distinctEigenvalues A = distinctEigenvalues B := by
  apply distinctEigenvalues_eq_of_roots_eq
  rw [← map_sortedEigenvalues_eq_roots A, ← map_sortedEigenvalues_eq_roots B, hspec]

private theorem rootMultiplicity_eq_of_sortedEigenvalues_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    (μ : ℂ) :
    A.charpoly.rootMultiplicity μ = B.charpoly.rootMultiplicity μ := by
  have hroots : A.charpoly.roots = B.charpoly.roots := by
    rw [← map_sortedEigenvalues_eq_roots A, ← map_sortedEigenvalues_eq_roots B, hspec]
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, hroots]

private theorem sigmaPartition_eq_of_parts_eq :
    ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (q₁ : Nat.Partition m₁) (q₂ : Nat.Partition m₂),
      q₁.parts = q₂.parts → (⟨m₁, q₁⟩ : Σ m, Nat.Partition m) = ⟨m₂, q₂⟩
  | _, _, rfl, _, _, hp => congrArg (Sigma.mk _) (Nat.Partition.ext hp)

private lemma jordanPartitionAt_eq_of_sortedEigenvalues_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    {k : ℕ} (hk : k < (distinctEigenvalues A).length) :
    jordanPartitionAt B k =
      ⟨B.charpoly.rootMultiplicity ((distinctEigenvalues A)[k]'hk),
        eigenJordanPartition B ((distinctEigenvalues A)[k]'hk)⟩ := by
  have hdist : distinctEigenvalues A = distinctEigenvalues B :=
    distinctEigenvalues_eq_of_sortedEigenvalues_eq hspec
  have hkB : k < (distinctEigenvalues B).length := hdist ▸ hk
  have hgetB : (distinctEigenvalues B)[k]'hkB = (distinctEigenvalues A)[k]'hk := by
    simp only [hdist]
  rw [jordanPartitionAt_of_lt B hkB, hgetB]

private theorem jordanPartitionAt_eq_iff_parts_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    {k : ℕ} (hk : k < (distinctEigenvalues A).length) :
    jordanPartitionAt A k = jordanPartitionAt B k ↔
      (eigenJordanPartition A ((distinctEigenvalues A)[k]'hk)).parts =
        (eigenJordanPartition B ((distinctEigenvalues A)[k]'hk)).parts := by
  rw [jordanPartitionAt_of_lt A hk, jordanPartitionAt_eq_of_sortedEigenvalues_eq hspec hk]
  set μ := (distinctEigenvalues A)[k]'hk
  have hm : A.charpoly.rootMultiplicity μ = B.charpoly.rootMultiplicity μ :=
    rootMultiplicity_eq_of_sortedEigenvalues_eq hspec μ
  exact ⟨fun heq ↦ congrArg (fun x : Σ m, Nat.Partition m ↦ x.2.parts) heq,
    fun hparts ↦ sigmaPartition_eq_of_parts_eq hm _ _ hparts⟩

private theorem jordanPartitionAt_eq_of_length_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    {k : ℕ} (hk : (distinctEigenvalues A).length ≤ k) :
    jordanPartitionAt A k = jordanPartitionAt B k := by
  have hdist : distinctEigenvalues A = distinctEigenvalues B :=
    distinctEigenvalues_eq_of_sortedEigenvalues_eq hspec
  rw [jordanPartitionAt_of_not_lt A (not_lt.mpr hk),
    jordanPartitionAt_of_not_lt B (not_lt.mpr (hdist ▸ hk))]

private theorem sigmaPartitionDomLe_jordanPartitionAt_iff {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    {k : ℕ} (hk : k < (distinctEigenvalues A).length) :
    SigmaPartitionDomLe (jordanPartitionAt A k) (jordanPartitionAt B k) ↔
      PartitionDominanceLe (eigenJordanPartition A ((distinctEigenvalues A)[k]'hk))
        (eigenJordanPartition B ((distinctEigenvalues A)[k]'hk)) := by
  rw [jordanPartitionAt_of_lt A hk, jordanPartitionAt_eq_of_sortedEigenvalues_eq hspec hk,
    sigmaPartitionDomLe_iff]

private theorem sigmaPartitionDomLt_jordanPartitionAt_iff {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℂ} (hspec : sortedEigenvalues A = sortedEigenvalues B)
    {k : ℕ} (hk : k < (distinctEigenvalues A).length) :
    SigmaPartitionDomLt (jordanPartitionAt A k) (jordanPartitionAt B k) ↔
      PartitionDominanceLt (eigenJordanPartition A ((distinctEigenvalues A)[k]'hk))
        (eigenJordanPartition B ((distinctEigenvalues A)[k]'hk)) := by
  rw [jordanPartitionAt_of_lt A hk, jordanPartitionAt_eq_of_sortedEigenvalues_eq hspec hk,
    sigmaPartitionDomLt_iff]

/-- **Rank-Certificate for Nilpotent Part Ordering (literal form):**
For isospectral matrices `A, B : Matrix (Fin n) (Fin n) ℂ` (`sortedEigenvalues A =
sortedEigenvalues B`), `NilpotentOrderLiteral A B` holds if and only if there exists an index `k`
of a distinct eigenvalue such that preceding eigenvalues `λ_j` (`j < k`) have equal shifted-power
ranks and `λ_k` satisfies `rank ((A - λ_k I) ^ l) ≤ rank ((B - λ_k I) ^ l)` for all `l : ℕ`. -/
theorem nilpotentOrderLiteral_iff_rank_certificate {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hspec : sortedEigenvalues A = sortedEigenvalues B) :
    NilpotentOrderLiteral A B ↔
      ∃ (k : ℕ) (hk : k < (distinctEigenvalues A).length),
        (∀ (j : ℕ) (hj : j < k), ∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank =
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank) ∧
        (∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank ≤
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank) := by
  have hdist : distinctEigenvalues A = distinctEigenvalues B :=
    distinctEigenvalues_eq_of_sortedEigenvalues_eq hspec
  have hmax : max (distinctEigenvalues A).length (distinctEigenvalues B).length =
      (distinctEigenvalues A).length := by
    rw [← hdist, max_self]
  rw [nilpotentOrderLiteral_iff, hmax]
  refine ⟨fun ⟨k, hk, heq, hdom⟩ ↦ ?_, fun ⟨k, hk, heq, hle⟩ ↦ ?_⟩
  · refine ⟨k, hk, fun j hj ↦ ?_, ?_⟩
    · rw [← eigenJordanPartition_parts_eq_iff_forall_rank_eq
        (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _),
        ← jordanPartitionAt_eq_iff_parts_eq hspec (hj.trans hk)]
      exact heq j hj
    · rw [← partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le
        (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _),
        ← sigmaPartitionDomLe_jordanPartitionAt_iff hspec hk]
      exact hdom
  · refine ⟨k, hk, fun j hj ↦ ?_, ?_⟩
    · rw [jordanPartitionAt_eq_iff_parts_eq hspec (hj.trans hk),
        eigenJordanPartition_parts_eq_iff_forall_rank_eq
          (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _)]
      exact heq j hj
    · rw [sigmaPartitionDomLe_jordanPartitionAt_iff hspec hk,
        partitionDominanceLe_eigenJordanPartition_iff_forall_rank_le
          (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _)]
      exact hle

/-- **Rank-Certificate for strict nilpotent ordering `NilpotentLt` (`≺_N`):**
For isospectral matrices `A, B : Matrix (Fin n) (Fin n) ℂ`, `NilpotentLt A B` holds if and only if
there exists a distinct eigenvalue index `k` where all preceding eigenvalues have equal
shifted-power ranks and `λ_k` satisfies `rank ((A - λ_k I) ^ l) ≤ rank ((B - λ_k I) ^ l)` for all
`l` with strict inequality `<` for at least one `l`. -/
theorem nilpotentLt_iff_rank_certificate {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hspec : sortedEigenvalues A = sortedEigenvalues B) :
    NilpotentLt A B ↔
      ∃ (k : ℕ) (hk : k < (distinctEigenvalues A).length),
        (∀ (j : ℕ) (hj : j < k), ∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank =
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank) ∧
        (∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank ≤
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank) ∧
        (∃ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank <
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank) := by
  rw [nilpotentLt_iff]
  refine ⟨fun ⟨k, heq, hdom⟩ ↦ ?_, fun ⟨k, hk, heq, hle, hlt⟩ ↦ ?_⟩
  · have hk : k < (distinctEigenvalues A).length := by
      by_contra hnot
      have hpad := jordanPartitionAt_eq_of_length_le hspec (not_lt.mp hnot)
      rw [sigmaPartitionDomLt_iff, partitionDominanceLt_iff, hpad] at hdom
      exact hdom.2 rfl
    refine ⟨k, hk, fun j hj ↦ ?_, ?_⟩
    · rw [← eigenJordanPartition_parts_eq_iff_forall_rank_eq
        (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _),
        ← jordanPartitionAt_eq_iff_parts_eq hspec (hj.trans hk)]
      exact heq j hj
    · rw [← partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt
        (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _),
        ← sigmaPartitionDomLt_jordanPartitionAt_iff hspec hk]
      exact hdom
  · refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · rw [jordanPartitionAt_eq_iff_parts_eq hspec (hj.trans hk),
        eigenJordanPartition_parts_eq_iff_forall_rank_eq
          (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _)]
      exact heq j hj
    · rw [sigmaPartitionDomLt_jordanPartitionAt_iff hspec hk,
        partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt
          (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _)]
      exact ⟨hle, hlt⟩

/-- **Rank-Certificate for lexicographic nilpotent ordering `NilpotentLexLe` (`≼_N`):**
For isospectral matrices `A, B : Matrix (Fin n) (Fin n) ℂ`, `NilpotentLexLe A B` holds if and only
if either all distinct eigenvalues have identical shifted-power ranks across all powers `l : ℕ`, or
the strict rank certificate for `NilpotentLt A B` holds. -/
theorem nilpotentLexLe_iff_rank_certificate {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hspec : sortedEigenvalues A = sortedEigenvalues B) :
    NilpotentLexLe A B ↔
      (∀ (k : ℕ) (hk : k < (distinctEigenvalues A).length) (l : ℕ),
        ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
          ((distinctEigenvalues A)[k]'hk)) ^ l).rank =
        ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
          ((distinctEigenvalues A)[k]'hk)) ^ l).rank) ∨
      (∃ (k : ℕ) (hk : k < (distinctEigenvalues A).length),
        (∀ (j : ℕ) (hj : j < k), ∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank =
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[j]'(hj.trans hk))) ^ l).rank) ∧
        (∀ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank ≤
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank) ∧
        (∃ l : ℕ,
          ((A - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank <
          ((B - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
            ((distinctEigenvalues A)[k]'hk)) ^ l).rank)) := by
  rw [nilpotentLexLe_iff, nilpotentLt_iff_rank_certificate hspec]
  refine or_congr ?_ Iff.rfl
  constructor
  · intro hall k hk
    rw [← eigenJordanPartition_parts_eq_iff_forall_rank_eq
      (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _),
      ← jordanPartitionAt_eq_iff_parts_eq hspec hk]
    exact hall k
  · intro hall k
    by_cases hk : k < (distinctEigenvalues A).length
    · rw [jordanPartitionAt_eq_iff_parts_eq hspec hk,
        eigenJordanPartition_parts_eq_iff_forall_rank_eq
          (rootMultiplicity_eq_of_sortedEigenvalues_eq hspec _)]
      exact hall k hk
    · exact jordanPartitionAt_eq_of_length_le hspec (not_lt.mp hk)

/-! ### 4. Worked 4 × 4 Nilpotent Example -/

/-- Jordan block sizes `(2, 2)` for `example4A`. -/
def example4SizesA : Fin 2 → ℕ := ![2, 2]

/-- Definitional expansion of `example4SizesA`. -/
theorem example4SizesA_def : example4SizesA = ![2, 2] := by
  rfl

/-- Jordan block sizes `(3, 1)` for `example4B`. -/
def example4SizesB : Fin 2 → ℕ := ![3, 1]

/-- Definitional expansion of `example4SizesB`. -/
theorem example4SizesB_def : example4SizesB = ![3, 1] := by
  rfl

/-- Eigenvalues `(0, 0)` for the Jordan blocks of `example4A` and `example4B`. -/
def example4Eigs : Fin 2 → ℂ := ![0, 0]

/-- Definitional expansion of `example4Eigs`. -/
theorem example4Eigs_def : example4Eigs = ![0, 0] := by
  rfl

/-- Sum of block sizes in `example4SizesA` equals `4`. -/
theorem example4SizesA_sum : ∑ i, example4SizesA i = 4 := by decide

/-- Sum of block sizes in `example4SizesB` equals `4`. -/
theorem example4SizesB_sum : ∑ i, example4SizesB i = 4 := by decide

/-- First `4 × 4` nilpotent block-diagonal matrix `A = diag(J_2(0), J_2(0))`. -/
def example4A : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.jordanNormalMatrix example4SizesA example4Eigs example4SizesA_sum

/-- Definitional expansion of `example4A`. -/
theorem example4A_def :
    example4A = Matrix.jordanNormalMatrix example4SizesA example4Eigs example4SizesA_sum := by
  rfl

/-- Second `4 × 4` nilpotent block-diagonal matrix `B = diag(J_3(0), J_1(0))`. -/
def example4B : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.jordanNormalMatrix example4SizesB example4Eigs example4SizesB_sum

/-- Definitional expansion of `example4B`. -/
theorem example4B_def :
    example4B = Matrix.jordanNormalMatrix example4SizesB example4Eigs example4SizesB_sum := by
  rfl

private lemma jordanNormalMatrix_example4Eigs_diag_zero {r : Fin 2 → ℕ}
    (hsum : ∑ i, r i = 4) (a : Fin 4) :
    Matrix.jordanNormalMatrix r example4Eigs hsum a a = 0 := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective a
  change Matrix.jordanNormalMatrix r example4Eigs hsum
    (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))
    (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩)) = 0
  rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  fin_cases k <;> simp [example4Eigs_def]

private theorem charpoly_example4A : example4A.charpoly = Polynomial.X ^ 4 := by
  rw [example4A_def, Matrix.charpoly_of_isUpperTriangular _
    (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _), Fin.prod_univ_four]
  simp only [jordanNormalMatrix_example4Eigs_diag_zero, map_zero, sub_zero]
  ring

private theorem charpoly_example4B : example4B.charpoly = Polynomial.X ^ 4 := by
  rw [example4B_def, Matrix.charpoly_of_isUpperTriangular _
    (Matrix.isUpperTriangular_jordanNormalMatrix _ _ _), Fin.prod_univ_four]
  simp only [jordanNormalMatrix_example4Eigs_diag_zero, map_zero, sub_zero]
  ring

/-- `example4A` and `example4B` have identical sorted eigenvalues `(0, 0, 0, 0)`. -/
theorem sortedEigenvalues_example4A_eq_example4B :
    sortedEigenvalues example4A = sortedEigenvalues example4B :=
  sortedEigenvalues_eq_of_charpoly_eq (charpoly_example4A.trans charpoly_example4B.symm)

private theorem finrank_ker_example4A_pow (l : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((example4A ^ l).mulVecLin)) = min l 2 + min l 2 := by
  classical
  have hsub : example4A - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) 0 = example4A := by simp
  have h := Matrix.finrank_ker_jordanNormalMatrix_sub_pow
    example4SizesA example4Eigs example4SizesA_sum (0 : ℂ) l
  rw [← example4A_def, hsub] at h
  have hf : Finset.univ.filter (fun i : Fin 2 ↦ example4Eigs i = 0) = Finset.univ := by
    ext i
    fin_cases i <;> simp [example4Eigs_def]
  rw [hf, Fin.sum_univ_two] at h
  simpa [example4SizesA_def] using h

private theorem finrank_ker_example4B_pow (l : ℕ) :
    Module.finrank ℂ (LinearMap.ker ((example4B ^ l).mulVecLin)) = min l 3 + min l 1 := by
  classical
  have hsub : example4B - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) 0 = example4B := by simp
  have h := Matrix.finrank_ker_jordanNormalMatrix_sub_pow
    example4SizesB example4Eigs example4SizesB_sum (0 : ℂ) l
  rw [← example4B_def, hsub] at h
  have hf : Finset.univ.filter (fun i : Fin 2 ↦ example4Eigs i = 0) = Finset.univ := by
    ext i
    fin_cases i <;> simp [example4Eigs_def]
  rw [hf, Fin.sum_univ_two] at h
  simpa [example4SizesB_def] using h

private theorem rank_example4A_pow (l : ℕ) :
    (example4A ^ l).rank = 4 - (min l 2 + min l 2) := by
  have h := rank_sub_pow_add_finrank_ker_eq example4A 0 l
  rw [show example4A - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) 0 = example4A by simp,
    finrank_ker_example4A_pow] at h
  omega

private theorem rank_example4B_pow (l : ℕ) :
    (example4B ^ l).rank = 4 - (min l 3 + min l 1) := by
  have h := rank_sub_pow_add_finrank_ker_eq example4B 0 l
  rw [show example4B - algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) 0 = example4B by simp,
    finrank_ker_example4B_pow] at h
  omega

/-- `rank (example4A ^ 1) = 2`. -/
theorem rank_example4A_pow_one : (example4A ^ 1).rank = 2 := by
  rw [rank_example4A_pow]
  decide

/-- `rank (example4A ^ 2) = 0`. -/
theorem rank_example4A_pow_two : (example4A ^ 2).rank = 0 := by
  rw [rank_example4A_pow]
  decide

/-- `rank (example4B ^ 1) = 2`. -/
theorem rank_example4B_pow_one : (example4B ^ 1).rank = 2 := by
  rw [rank_example4B_pow]
  decide

/-- `rank (example4B ^ 2) = 1`. -/
theorem rank_example4B_pow_two : (example4B ^ 2).rank = 1 := by
  rw [rank_example4B_pow]
  decide

/-- `rank (example4B ^ 3) = 0`. -/
theorem rank_example4B_pow_three : (example4B ^ 3).rank = 0 := by
  rw [rank_example4B_pow]
  decide

/-- For every power `l : ℕ`, `rank (example4A ^ l) ≤ rank (example4B ^ l)`. -/
theorem forall_rank_example4A_pow_le_example4B_pow :
    ∀ l : ℕ, (example4A ^ l).rank ≤ (example4B ^ l).rank := by
  intro l
  rw [rank_example4A_pow, rank_example4B_pow]
  omega

/-- Strict dominance `PartitionDominanceLt (eigenJordanPartition example4A 0)
(eigenJordanPartition example4B 0)` certified by the shifted-power ranks. -/
theorem partitionDominanceLt_eigenJordanPartition_example4 :
    PartitionDominanceLt
      (eigenJordanPartition example4A 0) (eigenJordanPartition example4B 0) := by
  have hm : example4A.charpoly.rootMultiplicity 0 = example4B.charpoly.rootMultiplicity 0 := by
    rw [charpoly_example4A, charpoly_example4B]
  rw [partitionDominanceLt_eigenJordanPartition_iff_rank_le_and_exists_lt hm]
  refine ⟨?_, 2, ?_⟩
  · intro l
    simpa only [map_zero, sub_zero] using forall_rank_example4A_pow_le_example4B_pow l
  · simp only [map_zero, sub_zero, rank_example4A_pow_two, rank_example4B_pow_two]
    decide

/-- Strict nilpotent ordering `NilpotentLt example4A example4B` (`example4A ≺_N example4B`)
deduced via `nilpotentLt_iff_rank_certificate`. -/
theorem nilpotentLt_example4 : NilpotentLt example4A example4B := by
  have hdist : distinctEigenvalues example4A = [0] := by
    refine (eq_distinctEigenvalues_of_pairwise_lexLt example4A [0] (by simp) fun μ ↦ ?_).symm
    rw [charpoly_example4A, Polynomial.roots_X_pow]
    simp
  have hk : 0 < (distinctEigenvalues example4A).length := by simp [hdist]
  have h0 : (distinctEigenvalues example4A)[0]'hk = 0 := by simp [hdist]
  rw [nilpotentLt_iff_rank_certificate sortedEigenvalues_example4A_eq_example4B]
  refine ⟨0, hk, fun j hj ↦ by omega, ?_, 2, ?_⟩
  · intro l
    simpa only [h0, map_zero, sub_zero] using forall_rank_example4A_pow_le_example4B_pow l
  · simp only [h0, map_zero, sub_zero, rank_example4A_pow_two, rank_example4B_pow_two]
    decide

end Papers.arxiv_2510_08579
