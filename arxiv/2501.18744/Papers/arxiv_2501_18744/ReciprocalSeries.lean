module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2501_18744.PowerSeriesProduct

/-!
# Reciprocal Power Series Formula and Combinatorial Partition Convolution Lemma

This module formalizes the reciprocal power series coefficient formula of Schneider and Sills
(`[ss22, p. 3, Lemma 1]`) and Lemma 4.1 of Schneider, Sills, and Waldron relating the logarithmic
partition sum at degree $n$ to a convolution with reciprocal partition sums.

## Main declarations

- `Papers.arxiv_2501_18744.recipPartitionCoeff`,
  `Papers.arxiv_2501_18744.mk_recipPartitionCoeff_mul_qFactorSeries`,
  `Papers.arxiv_2501_18744.mk_recipPartitionCoeff_eq_inv`,
  `Papers.arxiv_2501_18744.coeff_inv_qFactorSeries`,
  `Papers.arxiv_2501_18744.coeff_unit_inv_qFactorSeries`,
  `Papers.arxiv_2501_18744.coeff_inv_mk_eq_recipPartitionCoeff`: reciprocal power-series
  coefficients in terms of integer partitions (`[ss22, p. 3, Lemma 1]`) and their algebraic
  inversion identities.
- `Papers.arxiv_2501_18744.logPartitionCoeff`,
  `Papers.arxiv_2501_18744.mul_logPartitionCoeff_eq_sum_recip`,
  `Papers.arxiv_2501_18744.lemma_four_one`,
  `Papers.arxiv_2501_18744.lemma_four_one_toFinset`: logarithmic partition-sum coefficients and
  the combinatorial convolution identity for $n \ge 0$.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Lemma `\ref{lem}` (Lemma 4.1): `lemma_four_one`, `lemma_four_one_toFinset`,
  `mul_logPartitionCoeff_eq_sum_recip`.
- Reciprocal power series representation (`[ss22, p. 3, Lemma 1]`, cited in the proof of
  Theorem `\ref{thm2}` and in Section 5): `recipPartitionCoeff`,
  `mk_recipPartitionCoeff_mul_qFactorSeries`, `mk_recipPartitionCoeff_eq_inv`,
  `coeff_inv_qFactorSeries`, `coeff_inv_mk_eq_recipPartitionCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators

/-! ### Section 1: Partition helpers and the reciprocal power series formula -/

section PartitionHelpers

private lemma toFinset_partition_subset_Icc {n : ℕ} (p : n.Partition) :
    p.parts.toFinset ⊆ Finset.Icc 1 n := fun _ hi ↦
  Finset.mem_Icc.mpr
    ⟨p.parts_pos (Multiset.mem_toFinset.mp hi), p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩

private lemma card_partition_eq_sum_count {n : ℕ} (p : n.Partition) :
    p.parts.card = ∑ j ∈ Finset.Icc 1 n, p.parts.count j := by
  rw [← p.parts.toFinset_sum_count_eq]
  exact Finset.sum_subset (toFinset_partition_subset_Icc p) fun i _ hi ↦
    Multiset.count_eq_zero.mpr (by simpa using hi)

private lemma sum_mul_count_partition {n : ℕ} (p : n.Partition) :
    n = ∑ j ∈ Finset.Icc 1 n, j * p.parts.count j := by
  conv_lhs => rw [← p.parts_sum, Finset.sum_multiset_count]
  refine (Finset.sum_subset (toFinset_partition_subset_Icc p) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [Multiset.count_eq_zero.mpr (by simpa using hi), zero_smul]
  · rw [smul_eq_mul, mul_comm]

private lemma card_pos_of_partition_succ {n : ℕ} (p : (n + 1).Partition) : 1 ≤ p.parts.card := by
  by_contra h
  rw [not_le, Nat.lt_one_iff, Multiset.card_eq_zero] at h
  have hs := p.parts_sum
  rw [h, Multiset.sum_zero] at hs
  exact absurd hs (Nat.succ_ne_zero n).symm

private def partitionTwoOnes : (2 : ℕ).Partition :=
  ⟨{1, 1}, by decide, by decide⟩

private lemma partition_two_univ :
    (Finset.univ : Finset (2 : ℕ).Partition) =
      {Nat.Partition.indiscrete 2, partitionTwoOnes} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h2 : 2 ∈ p.parts
  · left
    let q := Nat.Partition.partitionWithPartEquiv (by norm_num) (le_refl 2) ⟨p, h2⟩
    have hq : q.parts = 0 := Nat.Partition.partition_zero_parts q
    have herase : p.parts.erase 2 = 0 := by
      rw [← Nat.Partition.partitionWithPartEquiv_apply_parts (by norm_num) (le_refl 2) ⟨p, h2⟩]
      exact hq
    have hp : p.parts = {2} := by
      have hcons := (Multiset.cons_erase h2).symm
      simpa [herase] using hcons
    exact Nat.Partition.ext (by rw [hp, Nat.Partition.indiscrete_parts (by norm_num)])
  · right
    have h1 : ∀ i ∈ p.parts, i = 1 := fun i hi ↦ by
      have hpos := p.parts_pos hi
      have hle := p.le_of_mem_parts hi
      have hne : i ≠ 2 := fun heq ↦ h2 (heq ▸ hi)
      omega
    have hrep : p.parts = Multiset.replicate p.parts.card 1 := Multiset.eq_replicate_card.mpr h1
    have hcard : p.parts.card = 2 := by
      have hs := congrArg Multiset.sum hrep
      rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    have hp : p.parts = {1, 1} := by
      rw [hrep, hcard]
      rfl
    exact Nat.Partition.ext hp

private lemma partition_two_ne :
    Nat.Partition.indiscrete 2 ≠ partitionTwoOnes := by
  intro h
  have hmem : 2 ∈ (Nat.Partition.indiscrete 2).parts := by
    rw [Nat.Partition.indiscrete_parts (by norm_num)]
    simp
  rw [h] at hmem
  exact absurd hmem (by decide)

private lemma prod_Icc_eq_prod_toFinset {K : Type*} [CommMonoid K] {k : ℕ} (p : k.Partition)
    {f : ℕ → K} (hf0 : f 0 = 1) :
    ∏ i ∈ Finset.Icc 1 k, f (p.parts.count i) = ∏ i ∈ p.parts.toFinset, f (p.parts.count i) := by
  refine (Finset.prod_subset (toFinset_partition_subset_Icc p) fun i _ hi ↦ ?_).symm
  rw [Multiset.count_eq_zero.mpr (by simpa using hi), hf0]

private lemma prod_Icc_pow_eq_prod_toFinset {K : Type*} [CommMonoid K] {k : ℕ} (p : k.Partition)
    (r : ℕ → K) :
    ∏ i ∈ Finset.Icc 1 k, r i ^ p.parts.count i =
      ∏ i ∈ p.parts.toFinset, r i ^ p.parts.count i := by
  refine (Finset.prod_subset (toFinset_partition_subset_Icc p) fun i _ hi ↦ ?_).symm
  rw [Multiset.count_eq_zero.mpr (by simpa using hi), pow_zero]

end PartitionHelpers

section ReciprocalSeries

/-- Coefficient of $X^k$ in the reciprocal power series
$\left(1 + \sum_{n=1}^{\infty} r(n) X^n\right)^{-1}$ over a field $K$:
$$\sum_{\lambda \vdash k}
\frac{(-1)^{\ell(\lambda)} \ell(\lambda)!\, \prod_{i=1}^k r(i)^{m_i(\lambda)}}
{\prod_{i=1}^k m_i(\lambda)!}.$$
Never inspects `r 0` (agrees with the true reciprocal Taylor series whenever $K$ has
characteristic zero). -/
noncomputable def recipPartitionCoeff {K : Type*} [Field K] (r : ℕ → K) (k : ℕ) : K :=
  ∑ p : k.Partition,
    ((-1 : K) ^ p.parts.card * (p.parts.card.factorial : K) *
      ∏ i ∈ Finset.Icc 1 k, r i ^ p.parts.count i) /
    ∏ i ∈ Finset.Icc 1 k, ((p.parts.count i).factorial : K)

/-- Definition lemma for `recipPartitionCoeff`. -/
theorem recipPartitionCoeff_def {K : Type*} [Field K] (r : ℕ → K) (k : ℕ) :
    recipPartitionCoeff r k =
      ∑ p : k.Partition,
        ((-1 : K) ^ p.parts.card * (p.parts.card.factorial : K) *
          ∏ i ∈ Finset.Icc 1 k, r i ^ p.parts.count i) /
        ∏ i ∈ Finset.Icc 1 k, ((p.parts.count i).factorial : K) := rfl

/-- Constant term `recipPartitionCoeff r 0 = 1`. -/
@[simp, grind =]
theorem recipPartitionCoeff_zero {K : Type*} [Field K] (r : ℕ → K) :
    recipPartitionCoeff r 0 = 1 := by
  rw [recipPartitionCoeff_def, Fintype.sum_unique]
  simp [Nat.Partition.partition_zero_parts]

/-- Degree-one reciprocal coefficient `recipPartitionCoeff r 1 = -r 1`. -/
@[simp, grind =]
theorem recipPartitionCoeff_one {K : Type*} [Field K] (r : ℕ → K) :
    recipPartitionCoeff r 1 = -r 1 := by
  rw [recipPartitionCoeff_def, Fintype.sum_unique]
  simp [Nat.Partition.partition_one_parts]

/-- Degree-two reciprocal coefficient `recipPartitionCoeff r 2 = r 1 ^ 2 - r 2`. -/
theorem recipPartitionCoeff_two {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    recipPartitionCoeff r 2 = r 1 ^ 2 - r 2 := by
  rw [recipPartitionCoeff_def, partition_two_univ, Finset.sum_pair partition_two_ne]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h1 : (Nat.Partition.indiscrete 2).parts = {2} :=
    Nat.Partition.indiscrete_parts (by norm_num)
  have h2 : partitionTwoOnes.parts = {1, 1} := rfl
  simp only [hIcc, h1, h2, Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have hc1 : Multiset.count 1 ({2} : Multiset ℕ) = 0 := by decide
  have hc2 : Multiset.count 2 ({2} : Multiset ℕ) = 1 := by decide
  have hd1 : Multiset.count 1 ({1, 1} : Multiset ℕ) = 2 := by decide
  have hd2 : Multiset.count 2 ({1, 1} : Multiset ℕ) = 0 := by decide
  rw [hc1, hc2, hd1, hd2]
  norm_num
  ring

/-- `recipPartitionCoeff r k` depends only on `r i` for $1 \le i \le k$ (never reading `r 0`). -/
theorem recipPartitionCoeff_congr {K : Type*} [Field K]
    {r₁ r₂ : ℕ → K} {k : ℕ} (h : ∀ i, 1 ≤ i → i ≤ k → r₁ i = r₂ i) :
    recipPartitionCoeff r₁ k = recipPartitionCoeff r₂ k := by
  rw [recipPartitionCoeff_def, recipPartitionCoeff_def]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [h i hi.1 hi.2]

/-- Base change along a field homomorphism commutes with `recipPartitionCoeff`. -/
@[simp]
theorem map_recipPartitionCoeff {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (r : ℕ → K) (k : ℕ) :
    φ (recipPartitionCoeff r k) = recipPartitionCoeff (fun i ↦ φ (r i)) k := by
  simp [recipPartitionCoeff_def, map_sum, map_div₀, map_mul, map_pow, map_prod]

/-- Support-restricted product form of `recipPartitionCoeff` over `p.parts.toFinset`. -/
theorem recipPartitionCoeff_toFinset {K : Type*} [Field K] (r : ℕ → K) (k : ℕ) :
    recipPartitionCoeff r k =
      ∑ p : k.Partition,
        ((-1 : K) ^ p.parts.card * (p.parts.card.factorial : K) *
          ∏ i ∈ p.parts.toFinset, r i ^ p.parts.count i) /
        ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : K) := by
  rw [recipPartitionCoeff_def]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [prod_Icc_pow_eq_prod_toFinset p r,
    prod_Icc_eq_prod_toFinset p (f := fun m ↦ ((m.factorial : K))) (by simp)]

private lemma single_partition_count_step {K : Type*} [Field K] [CharZero K]
    (r : ℕ → K) {n j : ℕ} (hj : j ∈ Finset.Icc 1 n)
    (p : {p : n.Partition // j ∈ p.parts}) :
    (p.1.parts.count j : K) *
      (((-1 : K) ^ (p.1.parts.card - 1) * ((p.1.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 n, r i ^ p.1.parts.count i) /
      ∏ i ∈ Finset.Icc 1 n, ((p.1.parts.count i).factorial : K)) =
    r j *
      (((-1 : K) ^ (Nat.Partition.partitionWithPartEquiv (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2 p).parts.card *
        ((Nat.Partition.partitionWithPartEquiv (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2 p).parts.card.factorial : K) *
        ∏ i ∈ Finset.Icc 1 (n - j),
          r i ^ (Nat.Partition.partitionWithPartEquiv (Finset.mem_Icc.mp hj).1
            (Finset.mem_Icc.mp hj).2 p).parts.count i) /
      ∏ i ∈ Finset.Icc 1 (n - j),
        (((Nat.Partition.partitionWithPartEquiv (Finset.mem_Icc.mp hj).1
          (Finset.mem_Icc.mp hj).2 p).parts.count i).factorial : K)) := by
  classical
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ n := (Finset.mem_Icc.mp hj).2
  set q : (n - j).Partition := Nat.Partition.partitionWithPartEquiv hj1 hj2 p
  have hqparts : q.parts = p.1.parts.erase j :=
    Nat.Partition.partitionWithPartEquiv_apply_parts hj1 hj2 p
  have hqcard : q.parts.card = p.1.parts.card - 1 := by
    rw [hqparts, Multiset.card_erase_of_mem p.2, Nat.pred_eq_sub_one]
  have hcnt_pos : 0 < p.1.parts.count j := Multiset.count_pos.mpr p.2
  have hcnt_j : p.1.parts.count j = q.parts.count j + 1 := by
    rw [hqparts, Multiset.count_erase_self]; omega
  have hcnt_ne : ∀ i ≠ j, p.1.parts.count i = q.parts.count i := fun i hi ↦ by
    rw [hqparts, Multiset.count_erase_of_ne hi]
  have hq_zero : ∀ i ∈ Finset.Icc 1 n, i ∉ Finset.Icc 1 (n - j) → q.parts.count i = 0 := by
    intro i hi1 hi2
    rw [Finset.mem_Icc] at hi1 hi2
    exact Multiset.count_eq_zero.mpr fun hmem ↦ hi2 ⟨hi1.1, q.le_of_mem_parts hmem⟩
  have hprod_r_sub :
      ∏ i ∈ Finset.Icc 1 (n - j), r i ^ q.parts.count i =
        ∏ i ∈ Finset.Icc 1 n, r i ^ q.parts.count i :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n j)) fun i hi1 hi2 ↦ by
      rw [hq_zero i hi1 hi2, pow_zero]
  have hprod_fac_sub :
      ∏ i ∈ Finset.Icc 1 (n - j), ((q.parts.count i).factorial : K) =
        ∏ i ∈ Finset.Icc 1 n, ((q.parts.count i).factorial : K) :=
    Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n j)) fun i hi1 hi2 ↦ by
      rw [hq_zero i hi1 hi2, Nat.factorial_zero, Nat.cast_one]
  have hprod_r_eq :
      ∏ i ∈ Finset.Icc 1 n, r i ^ p.1.parts.count i =
        r j * ∏ i ∈ Finset.Icc 1 n, r i ^ q.parts.count i := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ r i ^ p.1.parts.count i) hj,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ r i ^ q.parts.count i) hj,
      hcnt_j, pow_succ', mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hcnt_ne i (Finset.ne_of_mem_erase hi)]
  have hprod_fac_eq :
      ∏ i ∈ Finset.Icc 1 n, ((p.1.parts.count i).factorial : K) =
        (p.1.parts.count j : K) * ∏ i ∈ Finset.Icc 1 n, ((q.parts.count i).factorial : K) := by
    rw [← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ ((p.1.parts.count i).factorial : K)) hj,
      ← Finset.mul_prod_erase (Finset.Icc 1 n) (fun i ↦ ((q.parts.count i).factorial : K)) hj,
      hcnt_j, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hcnt_ne i (Finset.ne_of_mem_erase hi)]
  have hden_q : ∏ i ∈ Finset.Icc 1 n, ((q.parts.count i).factorial : K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcnt_ne0 : (p.1.parts.count j : K) ≠ 0 := Nat.cast_ne_zero.mpr hcnt_pos.ne'
  rw [hqcard, hprod_r_sub, hprod_fac_sub, hprod_r_eq, hprod_fac_eq]
  field_simp

private lemma sum_partition_weighted_count_mul {K : Type*} [Field K] [CharZero K]
    (r w : ℕ → K) (n : ℕ) :
    ∑ p : n.Partition, ∑ j ∈ Finset.Icc 1 n,
      w j * (p.parts.count j : K) *
        (((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
          ∏ i ∈ Finset.Icc 1 n, r i ^ p.parts.count i) /
        ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : K)) =
      ∑ j ∈ Finset.Icc 1 n, w j * r j * recipPartitionCoeff r (n - j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj2 : j ≤ n := (Finset.mem_Icc.mp hj).2
  let f : n.Partition → K := fun p ↦
    w j * (p.parts.count j : K) *
      (((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 n, r i ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : K))
  have hite : ∑ p : n.Partition, f p = ∑ p : n.Partition, if j ∈ p.parts then f p else 0 := by
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    split_ifs with hpj
    · rfl
    · simp [f, Multiset.count_eq_zero.mpr hpj]
  rw [hite, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    recipPartitionCoeff_def, Finset.mul_sum]
  refine Finset.sum_equiv (Nat.Partition.partitionWithPartEquiv hj1 hj2)
    (fun p ↦ by simp) fun p _ ↦ ?_
  dsimp only [f]
  rw [mul_assoc (w j), single_partition_count_step r hj p]
  ring

/-- Generating-series reciprocal identity (Schneider--Sills):
$\left(\sum_{k=0}^{\infty} \mathrm{recipPartitionCoeff}(r, k)\, X^k\right)
\left(1 + \sum_{n=1}^{\infty} r(n)\, X^n\right) = 1$. -/
theorem mk_recipPartitionCoeff_mul_qFactorSeries {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    mk (recipPartitionCoeff r) * qFactorSeries r = 1 := by
  ext m
  rcases m with _ | n
  · simp [coeff_mul]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), Finset.sum_range_succ]
    simp only [coeff_mk, coeff_qFactorSeries, tsub_self, ite_true, mul_one]
    have hreindex :
        ∑ k ∈ Finset.range (n + 1),
          recipPartitionCoeff r k * (if n + 1 - k = 0 then 1 else r (n + 1 - k)) =
          ∑ j ∈ Finset.Icc 1 (n + 1), 1 * r j * recipPartitionCoeff r (n + 1 - j) := by
      refine Finset.sum_bij (fun k _ ↦ n + 1 - k)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, Nat.sub_le _ _⟩)
        (fun a ha b hb h ↦ by
          have ha' := Finset.mem_range.mp ha
          have hb' := Finset.mem_range.mp hb
          omega)
        (fun j hj ↦ ⟨n + 1 - j, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        fun k hk ↦ ?_
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      rw [ite_eq_right (by omega), one_mul, mul_comm, show n + 1 - (n + 1 - k) = k by omega]
    have hsum_neg :
        ∑ j ∈ Finset.Icc 1 (n + 1), 1 * r j * recipPartitionCoeff r (n + 1 - j) =
          -recipPartitionCoeff r (n + 1) := by
      rw [← sum_partition_weighted_count_mul r (fun _ ↦ (1 : K)) (n + 1), recipPartitionCoeff_def,
        ← Finset.sum_neg_distrib]
      refine Fintype.sum_congr _ _ fun p ↦ ?_
      have hcard_pos : 1 ≤ p.parts.card := card_pos_of_partition_succ p
      have hcard_sum : (∑ j ∈ Finset.Icc 1 (n + 1), (p.parts.count j : K)) = (p.parts.card : K) :=
        by norm_cast; exact (card_partition_eq_sum_count p).symm
      simp_rw [one_mul, ← Finset.sum_mul, hcard_sum]
      have hsplit : p.parts.card = (p.parts.card - 1) + 1 := (Nat.sub_add_cancel hcard_pos).symm
      have hpow : (-1 : K) ^ p.parts.card = -(-1 : K) ^ (p.parts.card - 1) := by
        conv_lhs => rw [hsplit, pow_succ]
        ring
      have hfac : (p.parts.card.factorial : K) =
          (p.parts.card : K) * ((p.parts.card - 1).factorial : K) := by
        conv_lhs => rw [hsplit, Nat.factorial_succ, Nat.cast_mul, ← hsplit]
      rw [hpow, hfac]
      ring
    rw [hreindex, hsum_neg, neg_add_cancel]

/-- Commuted reciprocal identity `(1 + ∑ r(n) X^n) * mk (recipPartitionCoeff r) = 1`. -/
theorem qFactorSeries_mul_mk_recipPartitionCoeff {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    qFactorSeries r * mk (recipPartitionCoeff r) = 1 := by
  rw [mul_comm, mk_recipPartitionCoeff_mul_qFactorSeries]

/-- Multiplicative inverse of `qFactorSeries r` in `K⟦X⟧`. -/
theorem mk_recipPartitionCoeff_eq_inv {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    mk (recipPartitionCoeff r) = (qFactorSeries r)⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (mk_recipPartitionCoeff_mul_qFactorSeries r)

/-- Exact coefficient formula for `(qFactorSeries r)⁻¹`. -/
theorem coeff_inv_qFactorSeries {K : Type*} [Field K] [CharZero K] (r : ℕ → K) (k : ℕ) :
    coeff k (qFactorSeries r)⁻¹ = recipPartitionCoeff r k := by
  rw [← mk_recipPartitionCoeff_eq_inv, coeff_mk]

/-- Exact coefficient formula for the unit inverse `(isUnit_qFactorSeries r).unit⁻¹`. -/
theorem coeff_unit_inv_qFactorSeries {K : Type*} [Field K] [CharZero K] (r : ℕ → K) (k : ℕ) :
    coeff k (((isUnit_qFactorSeries r).unit⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) = recipPartitionCoeff r k := by
  have h1 : (((isUnit_qFactorSeries r).unit⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) * qFactorSeries r = 1 :=
    (isUnit_qFactorSeries r).unit.inv_mul
  rw [(PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr h1, coeff_inv_qFactorSeries]

/-- Multiplicative inverse of `mk r` when `r 0 = 1`. -/
theorem inv_mk_eq_mk_recipPartitionCoeff {K : Type*} [Field K] [CharZero K] {r : ℕ → K}
    (hr0 : r 0 = 1) :
    (mk r)⁻¹ = mk (recipPartitionCoeff r) := by
  have hmk : mk r = qFactorSeries r := by ext n; rcases n with _ | n <;> simp [hr0]
  rw [hmk, ← mk_recipPartitionCoeff_eq_inv]

/-- Coefficient formula for `(mk r)⁻¹` when `r 0 = 1`. -/
theorem coeff_inv_mk_eq_recipPartitionCoeff {K : Type*} [Field K] [CharZero K] {r : ℕ → K}
    (hr0 : r 0 = 1) (k : ℕ) :
    coeff k (mk r)⁻¹ = recipPartitionCoeff r k := by
  rw [inv_mk_eq_mk_recipPartitionCoeff hr0, coeff_mk]

end ReciprocalSeries

/-! ### Section 2: Combinatorial logarithmic partition identity -/

section LogPartitionIdentity

/-- Partition sum appearing in the $d$-th coefficient of $\log(1 + \sum_{n=1}^{\infty} r(n) X^n)$:
$$\sum_{\lambda \vdash d} \frac{(-1)^{\ell(\lambda) - 1} (\ell(\lambda) - 1)!\,
\prod_{i=1}^d r(i)^{m_i(\lambda)}}{\prod_{i=1}^d m_i(\lambda)!}.$$
Because natural-number subtraction gives `0 - 1 = 0`, `logPartitionCoeff r 0 = 1`; this agrees
with `[X^d] log (qFactorSeries r)` for all $d \ge 1$, while `(d : K) * logPartitionCoeff r d`
matches $d \cdot [X^d] \log(\mathrm{qFactorSeries}\; r)$ for every $d \in \mathbb{N}$. Never
inspects `r 0`. -/
noncomputable def logPartitionCoeff {K : Type*} [Field K] (r : ℕ → K) (d : ℕ) : K :=
  ∑ p : d.Partition,
    ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
      ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
    ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K)

/-- Definition lemma for `logPartitionCoeff`. -/
theorem logPartitionCoeff_def {K : Type*} [Field K] (r : ℕ → K) (d : ℕ) :
    logPartitionCoeff r d =
      ∑ p : d.Partition,
        ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
          ∏ i ∈ Finset.Icc 1 d, r i ^ p.parts.count i) /
        ∏ i ∈ Finset.Icc 1 d, ((p.parts.count i).factorial : K) := rfl

/-- Boundary value `logPartitionCoeff r 0 = 1` (by natural-number subtraction `0 - 1 = 0`). -/
@[simp, grind =]
theorem logPartitionCoeff_zero {K : Type*} [Field K] (r : ℕ → K) :
    logPartitionCoeff r 0 = 1 := by
  rw [logPartitionCoeff_def, Fintype.sum_unique]
  simp [Nat.Partition.partition_zero_parts]

/-- Degree-one value `logPartitionCoeff r 1 = r 1`. -/
@[simp, grind =]
theorem logPartitionCoeff_one {K : Type*} [Field K] (r : ℕ → K) :
    logPartitionCoeff r 1 = r 1 := by
  rw [logPartitionCoeff_def, Fintype.sum_unique]
  simp [Nat.Partition.partition_one_parts]

/-- Degree-two value `logPartitionCoeff r 2 = r 2 - r 1 ^ 2 / 2`. -/
theorem logPartitionCoeff_two {K : Type*} [Field K] [CharZero K] (r : ℕ → K) :
    logPartitionCoeff r 2 = r 2 - r 1 ^ 2 / 2 := by
  rw [logPartitionCoeff_def, partition_two_univ, Finset.sum_pair partition_two_ne]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have h1 : (Nat.Partition.indiscrete 2).parts = {2} :=
    Nat.Partition.indiscrete_parts (by norm_num)
  have h2 : partitionTwoOnes.parts = {1, 1} := rfl
  simp only [hIcc, h1, h2, Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have hc1 : Multiset.count 1 ({2} : Multiset ℕ) = 0 := by decide
  have hc2 : Multiset.count 2 ({2} : Multiset ℕ) = 1 := by decide
  have hd1 : Multiset.count 1 ({1, 1} : Multiset ℕ) = 2 := by decide
  have hd2 : Multiset.count 2 ({1, 1} : Multiset ℕ) = 0 := by decide
  rw [hc1, hc2, hd1, hd2]
  norm_num
  ring

/-- `logPartitionCoeff r d` depends only on `r i` for $1 \le i \le d$ (never reading `r 0`). -/
theorem logPartitionCoeff_congr {K : Type*} [Field K]
    {r₁ r₂ : ℕ → K} {d : ℕ} (h : ∀ i, 1 ≤ i → i ≤ d → r₁ i = r₂ i) :
    logPartitionCoeff r₁ d = logPartitionCoeff r₂ d := by
  rw [logPartitionCoeff_def, logPartitionCoeff_def]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [h i hi.1 hi.2]

/-- Base change along a field homomorphism commutes with `logPartitionCoeff`. -/
@[simp]
theorem map_logPartitionCoeff {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (r : ℕ → K) (d : ℕ) :
    φ (logPartitionCoeff r d) = logPartitionCoeff (fun i ↦ φ (r i)) d := by
  simp [logPartitionCoeff_def, map_sum, map_div₀, map_mul, map_pow, map_prod]

/-- Support-restricted product form of `logPartitionCoeff` over `p.parts.toFinset`. -/
theorem logPartitionCoeff_toFinset {K : Type*} [Field K] (r : ℕ → K) (d : ℕ) :
    logPartitionCoeff r d =
      ∑ p : d.Partition,
        ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
          ∏ i ∈ p.parts.toFinset, r i ^ p.parts.count i) /
        ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : K) := by
  rw [logPartitionCoeff_def]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [prod_Icc_pow_eq_prod_toFinset p r,
    prod_Icc_eq_prod_toFinset p (f := fun m ↦ ((m.factorial : K))) (by simp)]

/-- Convolution relation `n * logPartitionCoeff r n = ∑ j ∈ Icc 1 n, j * r j *
recipPartitionCoeff r (n - j)`, valid for all $n \in \mathbb{N}$ (including $n = 0$). -/
theorem mul_logPartitionCoeff_eq_sum_recip {K : Type*} [Field K] [CharZero K]
    (r : ℕ → K) (n : ℕ) :
    (n : K) * logPartitionCoeff r n =
      ∑ j ∈ Finset.Icc 1 n, (j : K) * r j * recipPartitionCoeff r (n - j) := by
  rw [← sum_partition_weighted_count_mul r (fun j ↦ (j : K)) n, logPartitionCoeff_def,
    Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  have hsum : (∑ j ∈ Finset.Icc 1 n, (j : K) * (p.parts.count j : K)) = (n : K) := by
    norm_cast
    exact (sum_mul_count_partition p).symm
  simp_rw [← Finset.sum_mul, hsum]

/-- Combinatorial partition convolution identity relating the logarithmic partition sum at $n$ to
the weighted sum of reciprocal partition sums at $n - j$, valid for all $n \in \mathbb{N}$
(both sides vanish at $n = 0$). -/
theorem lemma_four_one {K : Type*} [Field K] [CharZero K] (r : ℕ → K) (n : ℕ) :
    (n : K) * ∑ p : n.Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ Finset.Icc 1 n, r i ^ p.parts.count i) /
      ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : K) =
    ∑ j ∈ Finset.Icc 1 n, (j : K) * r j *
      ∑ q : (n - j).Partition,
        ((-1 : K) ^ q.parts.card * (q.parts.card.factorial : K) *
          ∏ i ∈ Finset.Icc 1 (n - j), r i ^ q.parts.count i) /
        ∏ i ∈ Finset.Icc 1 (n - j), ((q.parts.count i).factorial : K) := by
  rw [← logPartitionCoeff_def]
  simp_rw [← recipPartitionCoeff_def]
  exact mul_logPartitionCoeff_eq_sum_recip r n

/-- Support-restricted `toFinset` form of the combinatorial partition convolution identity, valid
for all $n \in \mathbb{N}$. -/
theorem lemma_four_one_toFinset {K : Type*} [Field K] [CharZero K] (r : ℕ → K) (n : ℕ) :
    (n : K) * ∑ p : n.Partition,
      ((-1 : K) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : K) *
        ∏ i ∈ p.parts.toFinset, r i ^ p.parts.count i) /
      ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : K) =
    ∑ j ∈ Finset.Icc 1 n, (j : K) * r j *
      ∑ q : (n - j).Partition,
        ((-1 : K) ^ q.parts.card * (q.parts.card.factorial : K) *
          ∏ i ∈ q.parts.toFinset, r i ^ q.parts.count i) /
        ∏ i ∈ q.parts.toFinset, ((q.parts.count i).factorial : K) := by
  rw [← logPartitionCoeff_toFinset]
  simp_rw [← recipPartitionCoeff_toFinset]
  exact mul_logPartitionCoeff_eq_sum_recip r n

end LogPartitionIdentity

end Papers.arxiv_2501_18744
