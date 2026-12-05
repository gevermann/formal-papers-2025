module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E Andrews, Moshe Newman, "A
   Refinement of the Crank-Mex Theorem", arXiv:2508.17491, https://arxiv.org/abs/2508.17491,
   DOI: https://doi.org/10.1007/s11139-025-01236-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17491.Defs

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Weighted Partition Euler Product and Generating-Function Helpers

Euler infinite product identity for multiplicative partition weights `partWeight w` with
bounded complex weights `‖w m‖ ≤ 1`, together with dominated Fubini summation helpers and the
no-ones partition generating series (`arXiv:2508.17491`, Section 2).

## Main declarations

* `Papers.arxiv_2508_17491.partWeight`: multiplicative part weight on `Nat.Partition n`.
* `Papers.arxiv_2508_17491.summable_norm_sum_partWeight_mul_pow`: absolute summability of the
  weighted partition generating series on `‖q‖ < 1`.
* `Papers.arxiv_2508_17491.hasSum_partWeight_eq_tprod`: Euler product identity for weighted
  integer partitions with bounded complex weights `‖w m‖ ≤ 1`.
* `Papers.arxiv_2508_17491.hasSum_sum_finset_eq_tsum_tsum`: Fubini exchange lemma for finitary
  partition-bounded double series.
* `Papers.arxiv_2508_17491.partWeight_indicator`,
  `Papers.arxiv_2508_17491.partWeight_nonOne_of_notMem`,
  `Papers.arxiv_2508_17491.sum_filter_nonOne_card_mul_pow`: evaluation lemmas for
  `nonOnePartsCount` weights.
* `Papers.arxiv_2508_17491.hasSum_noOnes`: generating function `(z * q ^ 2; q)_∞⁻¹` for
  partitions containing no `1`s.

## Source correspondence

* `Crank-Mex_Theorem.tex`:
  - No-ones generating term in Eq. and Section 2: `hasSum_partWeight_eq_tprod`,
    `hasSum_noOnes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17491

open Filter
open scoped Topology BigOperators

/-! ### Weighted partition Euler product -/

/-- Multiplicative partition weight $\prod_{m \in \pi} w(m)$ associated to a weight function
`w : ℕ → ℂ`. -/
def partWeight (w : ℕ → ℂ) {n : ℕ} (p : n.Partition) : ℂ :=
  (p.parts.map w).prod

/-- Definitional unfolding of `partWeight`. -/
theorem partWeight_def (w : ℕ → ℂ) {n : ℕ} (p : n.Partition) :
    partWeight w p = (p.parts.map w).prod := by
  rfl

private lemma summable_norm_card_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Fintype.card n.Partition : ℝ) * ‖q‖ ^ n := by
  have h := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one (q := ‖q‖)
    (by rwa [abs_of_nonneg (norm_nonneg q)])
  simpa only [Combinatorics.weightedPartitionCount_const_one] using h

private def truncW (w : ℕ → ℂ) (M m : ℕ) : ℂ :=
  if m ≤ M then w m else 0

private lemma norm_mul_pow_succ_lt_one {c q : ℂ} (hc : ‖c‖ ≤ 1) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖c * q ^ (k + 1)‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hc).trans_lt
    (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k))

private lemma norm_multiset_prod_le_one {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1)
    (s : Multiset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) : ‖(s.map w).prod‖ ≤ 1 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw a hs.1)).trans (ih hs.2)

private lemma norm_partWeight_le_one {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1)
    {n : ℕ} (p : n.Partition) : ‖partWeight w p‖ ≤ 1 := by
  rw [partWeight_def]
  exact norm_multiset_prod_le_one hw p.parts fun _ hm ↦ p.parts_pos hm

private lemma norm_truncW_le_one {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1) (M m : ℕ)
    (hm : 1 ≤ m) : ‖truncW w M m‖ ≤ 1 := by
  dsimp only [truncW]; split_ifs <;> [exact hw m hm; simp]

private lemma norm_sum_partWeight_le {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1)
    (n : ℕ) : ‖∑ p : n.Partition, partWeight w p‖ ≤ (Fintype.card n.Partition : ℝ) := by
  calc ‖∑ p : n.Partition, partWeight w p‖
      ≤ ∑ p : n.Partition, ‖partWeight w p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : n.Partition, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ norm_partWeight_le_one hw p
    _ = (Fintype.card n.Partition : ℝ) := by simp

/-- Absolute summability of the weighted partition generating series for any complex weight
`w : ℕ → ℂ` satisfying `‖w m‖ ≤ 1` for `1 ≤ m` on `‖q‖ < 1`. -/
theorem summable_norm_sum_partWeight_mul_pow {w : ℕ → ℂ}
    (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(∑ p : n.Partition, partWeight w p) * q ^ n‖ := by
  refine (summable_norm_card_partition_mul_pow hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_sum_partWeight_le hw n) (pow_nonneg (norm_nonneg q) n)

private lemma partWeight_truncW_eq_of_forall_le (w : ℕ → ℂ) (M : ℕ) {n : ℕ} {p : n.Partition}
    (h : ∀ m ∈ p.parts, m ≤ M) : partWeight (truncW w M) p = partWeight w p := by
  rw [partWeight_def, partWeight_def]
  congr 1
  exact Multiset.map_congr rfl fun m hm ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (h m hm) hnot

private lemma partWeight_truncW_eq_zero_of_exists (w : ℕ → ℂ) (M : ℕ) {n : ℕ} {p : n.Partition}
    (h : ∃ m ∈ p.parts, M < m) : partWeight (truncW w M) p = 0 := by
  obtain ⟨m, hm, hMm⟩ := h
  rw [partWeight_def]
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨m, hm, ?_⟩)
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hMm)

private lemma hasSum_single_partWeight (c : ℂ) (hc : ‖c‖ ≤ 1) (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (if M + 1 ∣ k then c ^ (k / (M + 1)) else 0) * q ^ k)
      (1 - c * q ^ (M + 1))⁻¹ := by
  have hgeom : HasSum (fun j : ℕ ↦ (c * q ^ (M + 1)) ^ j) (1 - c * q ^ (M + 1))⁻¹ := by
    simpa only [Ring.inverse_eq_inv'] using
      hasSum_geometric_of_norm_lt_one (norm_mul_pow_succ_lt_one hc hq M)
  have hinj : Function.Injective (fun j : ℕ ↦ (M + 1) * j) :=
    mul_right_injective₀ (Nat.succ_ne_zero M)
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ (M + 1) * j) →
      (if M + 1 ∣ k then c ^ (k / (M + 1)) else 0) * q ^ k = 0 := fun k hk ↦ by
    have hndvd : ¬ M + 1 ∣ k := fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), zero_mul]
  rw [← hinj.hasSum_iff hsupp]
  refine hgeom.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right (M + 1) j) h),
    Nat.mul_div_cancel_left j (Nat.succ_pos M), mul_pow, ← pow_mul]

private lemma summable_norm_single_partWeight (c : ℂ) (hc : ‖c‖ ≤ 1) (M : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖(if M + 1 ∣ k then c ^ (k / (M + 1)) else 0) * q ^ k‖ := by
  have hgeom : Summable fun j : ℕ ↦ ‖(c * q ^ (M + 1)) ^ j‖ :=
    (summable_geometric_of_lt_one (norm_nonneg _)
      (norm_mul_pow_succ_lt_one hc hq M)).congr fun j ↦ by rw [norm_pow]
  have hinj : Function.Injective (fun j : ℕ ↦ (M + 1) * j) :=
    mul_right_injective₀ (Nat.succ_ne_zero M)
  refine (hinj.summable_iff (fun k hk ↦ ?_)).mp ?_
  · have hndvd : ¬ M + 1 ∣ k := fun ⟨j, hj⟩ ↦ hk ⟨j, hj.symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), zero_mul, norm_zero]
  · refine hgeom.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_right (M + 1) j) h),
      Nat.mul_div_cancel_left j (Nat.succ_pos M), mul_pow, ← pow_mul]

private lemma filter_eq_replicate_count (s : Multiset ℕ) (a : ℕ) :
    s.filter (· = a) = Multiset.replicate (s.count a) a := by
  refine Multiset.eq_replicate.mpr ⟨?_, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
  have hcongr : s.filter (· = a) = s.filter (a = ·) := Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [hcongr, ← Multiset.count_eq_card_filter_eq]

private lemma filter_not_ne_eq_replicate (s : Multiset ℕ) (a : ℕ) :
    s.filter (fun x ↦ ¬ x ≠ a) = Multiset.replicate (s.count a) a := by
  rw [Multiset.filter_congr (p := fun x ↦ ¬ x ≠ a) (q := (· = a)) (fun _ _ ↦ not_not),
    filter_eq_replicate_count]

private lemma sum_filter_ne_add_mul_count (s : Multiset ℕ) (a : ℕ) :
    (s.filter (· ≠ a)).sum + a * s.count a = s.sum := by
  have h := congrArg Multiset.sum (Multiset.filter_add_not (· ≠ a) s)
  rw [Multiset.sum_add, filter_not_ne_eq_replicate, Multiset.sum_replicate, smul_eq_mul,
    mul_comm] at h
  exact h

private lemma sum_partWeight_truncW_succ (w : ℕ → ℂ) (M n : ℕ) :
    (∑ p : n.Partition, partWeight (truncW w (M + 1)) p) =
      ∑ ij ∈ Finset.antidiagonal n,
        (∑ p' : ij.1.Partition, partWeight (truncW w M) p') *
          (if M + 1 ∣ ij.2 then w (M + 1) ^ (ij.2 / (M + 1)) else 0) := by
  classical
  have hLHS :
      (∑ p : n.Partition, partWeight (truncW w (M + 1)) p) =
        ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ∀ m ∈ p.parts, m ≤ M + 1),
          partWeight w p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · exact partWeight_truncW_eq_of_forall_le w (M + 1) hp
    · push Not at hp; exact partWeight_truncW_eq_zero_of_exists w (M + 1) hp
  have hmaps : ∀ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ∀ m ∈ p.parts, m ≤ M + 1),
      p.parts.count (M + 1) ∈ (Finset.range (n + 1)).filter (fun j ↦ (M + 1) * j ≤ n) := by
    intro p _
    have hs := sum_filter_ne_add_mul_count p.parts (M + 1)
    rw [p.parts_sum] at hs
    have hj : (M + 1) * p.parts.count (M + 1) ≤ n := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hj⟩
  rw [hLHS, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber :
      ∀ j ∈ (Finset.range (n + 1)).filter (fun j ↦ (M + 1) * j ≤ n),
        (∑ p ∈ (Finset.univ.filter (fun p : n.Partition ↦ ∀ m ∈ p.parts, m ≤ M + 1)).filter
            (fun p ↦ p.parts.count (M + 1) = j), partWeight w p) =
          (∑ p' : (n - (M + 1) * j).Partition, partWeight (truncW w M) p') *
            w (M + 1) ^ j := by
    intro j hj
    have hj_le : (M + 1) * j ≤ n := (Finset.mem_filter.mp hj).2
    have hRHS_filt :
        (∑ p' : (n - (M + 1) * j).Partition, partWeight (truncW w M) p') * w (M + 1) ^ j =
          ∑ p' ∈ Finset.univ.filter (fun p' : (n - (M + 1) * j).Partition ↦
            ∀ m ∈ p'.parts, m ≤ M), partWeight w p' * w (M + 1) ^ j := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      split_ifs with hp'
      · rw [partWeight_truncW_eq_of_forall_le w M hp']
      · push Not at hp'; rw [partWeight_truncW_eq_zero_of_exists w M hp', zero_mul]
    rw [hRHS_filt]
    refine Finset.sum_bij (fun p hp ↦
      { parts := p.parts.filter (· ≠ M + 1)
        parts_pos := fun hm ↦ p.parts_pos (Multiset.mem_filter.mp hm).1
        parts_sum := by
          have hs := sum_filter_ne_add_mul_count p.parts (M + 1)
          rw [p.parts_sum, (Finset.mem_filter.mp hp).2] at hs
          omega }) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hp1 := (Finset.mem_filter.mp hp.1).2
      refine ⟨Finset.mem_univ _, fun m hm ↦ ?_⟩
      have hmem := Multiset.mem_filter.mp hm
      have hle := hp1 m hmem.1; have hne := hmem.2; omega
    · intro p₁ hp₁ p₂ hp₂ h
      rw [Finset.mem_filter] at hp₁ hp₂
      have hparts : p₁.parts.filter (· ≠ M + 1) = p₂.parts.filter (· ≠ M + 1) :=
        congrArg Nat.Partition.parts h
      apply Nat.Partition.ext
      have hs1 := Multiset.filter_add_not (· ≠ M + 1) p₁.parts
      have hs2 := Multiset.filter_add_not (· ≠ M + 1) p₂.parts
      rw [filter_not_ne_eq_replicate, hp₁.2] at hs1
      rw [filter_not_ne_eq_replicate, hp₂.2] at hs2
      rw [← hs1, ← hs2, hparts]
    · intro p' hp'
      have hp'_le : ∀ m ∈ p'.parts, m ≤ M := (Finset.mem_filter.mp hp').2
      let p : n.Partition :=
        { parts := p'.parts + Multiset.replicate j (M + 1)
          parts_pos := fun {a} ha ↦ by
            rcases Multiset.mem_add.mp ha with ha1 | ha2
            · exact p'.parts_pos ha1
            · rw [(Multiset.mem_replicate.mp ha2).2]; exact Nat.succ_pos M
          parts_sum := by
            rw [Multiset.sum_add, p'.parts_sum, Multiset.sum_replicate, smul_eq_mul,
              mul_comm j (M + 1), Nat.sub_add_cancel hj_le] }
      have hnot : M + 1 ∉ p'.parts := fun hmem ↦ by have := hp'_le (M + 1) hmem; omega
      have hcnt : p.parts.count (M + 1) = j := by
        dsimp only [p]
        rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, zero_add,
          Multiset.count_replicate, ite_eq_left rfl]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm ↦ ?_⟩,
        hcnt⟩, ?_⟩
      · rcases Multiset.mem_add.mp hm with hm1 | hm2
        · exact (hp'_le m hm1).trans (Nat.le_succ M)
        · rw [(Multiset.mem_replicate.mp hm2).2]
      · apply Nat.Partition.ext
        dsimp only [p]
        rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun a ha ↦ by
          have := hp'_le a ha; omega),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            rw [Multiset.mem_replicate] at ha; exact not_not_intro ha.2), add_zero]
    · intro p hp
      have hsplit := Multiset.filter_add_not (· ≠ M + 1) p.parts
      rw [filter_not_ne_eq_replicate, (Finset.mem_filter.mp hp).2] at hsplit
      rw [partWeight_def, partWeight_def]
      conv_lhs => rw [← hsplit]
      rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  rw [Finset.sum_congr rfl hfiber]
  symm
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter (p := fun ij : ℕ × ℕ ↦ M + 1 ∣ ij.2)]
  refine Finset.sum_bij (fun ij _ ↦ ij.2 / (M + 1)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    obtain ⟨j, hj⟩ := hij.2
    rw [hj, Nat.mul_div_cancel_left j (Nat.succ_pos M)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), by omega⟩
  · intro ij₁ hij₁ ij₂ hij₂ hdiv
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij₁ hij₂
    have h2 : ij₁.2 = ij₂.2 := by
      calc ij₁.2 = (M + 1) * (ij₁.2 / (M + 1)) := (Nat.mul_div_cancel' hij₁.2).symm
        _ = (M + 1) * (ij₂.2 / (M + 1)) := by rw [hdiv]
        _ = ij₂.2 := Nat.mul_div_cancel' hij₂.2
    exact Prod.ext (by omega) h2
  · intro j hj
    have hj_le : (M + 1) * j ≤ n := (Finset.mem_filter.mp hj).2
    refine ⟨(n - (M + 1) * j, (M + 1) * j), Finset.mem_filter.mpr
      ⟨Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hj_le), dvd_mul_right (M + 1) j⟩,
      Nat.mul_div_cancel_left j (Nat.succ_pos M)⟩
  · intro ij hij
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hij
    have hmul := Nat.mul_div_cancel' hij.2
    have h1 : ij.1 = n - (M + 1) * (ij.2 / (M + 1)) := by omega
    rw [h1]

private lemma hasSum_truncW {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1) {q : ℂ}
    (hq : ‖q‖ < 1) (M : ℕ) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, partWeight (truncW w M) p) * q ^ n)
      (∏ m ∈ Finset.range M, (1 - w (m + 1) * q ^ (m + 1))⁻¹) := by
  induction M with
  | zero =>
    rw [Finset.prod_range_zero]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero =>
      simp only [↓reduceIte, pow_zero, mul_one]
      rw [Finset.sum_eq_single (default : Nat.Partition 0)]
      · rw [partWeight_def, Nat.Partition.partition_zero_parts, Multiset.map_zero,
          Multiset.prod_zero]
      · intro p _ hp; exact absurd (Subsingleton.elim p default) hp
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
      have hzero : (∑ p : (k + 1).Partition, partWeight (truncW w 0) p) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ partWeight_truncW_eq_zero_of_exists w 0 ?_
        have hne : p.parts ≠ 0 := fun h0 ↦ by
          have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
        obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
        exact ⟨m, hm, p.parts_pos hm⟩
      rw [hzero, zero_mul]
  | succ M ih =>
    have hsingle := hasSum_single_partWeight (w (M + 1)) (hw (M + 1) (Nat.succ_pos M)) M hq
    have hnorm_ih := summable_norm_sum_partWeight_mul_pow (norm_truncW_le_one hw M) hq
    have hnorm_single :=
      summable_norm_single_partWeight (w (M + 1)) (hw (M + 1) (Nat.succ_pos M)) M hq
    have hsum_anti := summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm hnorm_ih hnorm_single)
    have hprod_eq :
        (∏ m ∈ Finset.range (M + 1), (1 - w (m + 1) * q ^ (m + 1))⁻¹) =
          ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
            ((∑ p : ij.1.Partition, partWeight (truncW w M) p) * q ^ ij.1) *
              ((if M + 1 ∣ ij.2 then w (M + 1) ^ (ij.2 / (M + 1)) else 0) * q ^ ij.2) := by
      rw [Finset.prod_range_succ, ← ih.tsum_eq, ← hsingle.tsum_eq]
      exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm_ih hnorm_single
    rw [hprod_eq]
    refine hsum_anti.hasSum.congr_fun fun n ↦ ?_
    rw [sum_partWeight_truncW_succ w M n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hij, pow_add]; ring

private lemma multipliable_inv_one_sub_partWeight {w : ℕ → ℂ}
    (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun m : ℕ ↦ (1 - w (m + 1) * q ^ (m + 1))⁻¹ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hgeom : Summable fun m : ℕ ↦ ‖q‖ ^ (m + 1) / (1 - ‖q‖) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
      Nat.succ_injective).div_const _
  have hsum : Summable fun m : ℕ ↦ ‖(1 - w (m + 1) * q ^ (m + 1))⁻¹ - 1‖ := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hzm : ‖w (m + 1) * q ^ (m + 1)‖ ≤ ‖q‖ ^ (m + 1) := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) (hw (m + 1) (Nat.succ_pos m))
    have hqm : ‖q‖ ^ (m + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero m)
    have hden : 1 - ‖q‖ ≤ ‖1 - w (m + 1) * q ^ (m + 1)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (w (m + 1) * q ^ (m + 1))
      rw [norm_one] at h; linarith
    have hne : 1 - w (m + 1) * q ^ (m + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hden; linarith
    have hid : (1 - w (m + 1) * q ^ (m + 1))⁻¹ - 1 =
        (w (m + 1) * q ^ (m + 1)) / (1 - w (m + 1) * q ^ (m + 1)) := by
      field_simp [hne]; ring
    rw [hid, norm_div]
    exact div_le_div₀ (pow_nonneg (norm_nonneg q) _) hzm h1q hden
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum

/-- Euler infinite product identity for `partWeight w`: whenever `‖w m‖ ≤ 1` for all `m ≥ 1`
and `‖q‖ < 1`, the weighted partition generating series converges to
`∏' m : ℕ, (1 - w (m + 1) * q ^ (m + 1))⁻¹`. -/
theorem hasSum_partWeight_eq_tprod {w : ℕ → ℂ} (hw : ∀ m : ℕ, 1 ≤ m → ‖w m‖ ≤ 1)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition, partWeight w p) * q ^ n)
      (∏' m : ℕ, (1 - w (m + 1) * q ^ (m + 1))⁻¹) := by
  have hbound := summable_norm_card_partition_mul_pow hq
  have hsum := (summable_norm_sum_partWeight_mul_pow hw hq).of_norm
  have htend_sum : Tendsto
      (fun M : ℕ ↦ ∑' n : ℕ, (∑ p : n.Partition, partWeight (truncW w M) p) * q ^ n)
      atTop (𝓝 (∑' n : ℕ, (∑ p : n.Partition, partWeight w p) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with M hM
      congr 1
      exact Finset.sum_congr rfl fun p _ ↦
        (partWeight_truncW_eq_of_forall_le w M fun _ hm ↦ (p.le_of_mem_parts hm).trans hM).symm
    · intro M n
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (norm_sum_partWeight_le (norm_truncW_le_one hw M) n)
        (pow_nonneg (norm_nonneg q) n)
  have htend_trunc : Tendsto
      (fun M : ℕ ↦ ∏ m ∈ Finset.range M, (1 - w (m + 1) * q ^ (m + 1))⁻¹)
      atTop (𝓝 (∑' n : ℕ, (∑ p : n.Partition, partWeight w p) * q ^ n)) :=
    htend_sum.congr fun M ↦ (hasSum_truncW hw hq M).tsum_eq
  have htend_prod := (multipliable_inv_one_sub_partWeight hw hq).hasProd.tendsto_prod_nat
  have heq : (∑' n : ℕ, (∑ p : n.Partition, partWeight w p) * q ^ n) =
      ∏' m : ℕ, (1 - w (m + 1) * q ^ (m + 1))⁻¹ :=
    tendsto_nhds_unique htend_trunc htend_prod
  rw [← heq]
  exact hsum.hasSum

/-! ### Shared double-sum, indicator, and no-ones generating-function lemmas -/

/-- Dominated Fubini exchange for a double series `F : α → ℕ → ℂ` supported on finite slices
`s N` and bounded in `ℓ¹` norm by `p(N) ‖q‖ ^ N` with `‖q‖ < 1`. -/
theorem hasSum_sum_finset_eq_tsum_tsum {α : Type*} {q : ℂ} (hq : ‖q‖ < 1)
    (F : α → ℕ → ℂ) (s : ℕ → Finset α)
    (hsupp : ∀ N a, a ∉ s N → F a N = 0)
    (hbound : ∀ N, ∑ a ∈ s N, ‖F a N‖ ≤ (Fintype.card N.Partition : ℝ) * ‖q‖ ^ N) :
    Summable (fun p : α × ℕ ↦ F p.1 p.2) ∧
      HasSum (fun N : ℕ ↦ ∑ a ∈ s N, F a N) (∑' a : α, ∑' N : ℕ, F a N) := by
  have hnorm_row : ∀ N : ℕ, Summable fun a : α ↦ ‖F a N‖ := fun N ↦
    summable_of_ne_finset_zero (s := s N) fun a ha ↦ by rw [hsupp N a ha, norm_zero]
  have hnorm_outer : Summable fun N : ℕ ↦ ∑' a : α, ‖F a N‖ := by
    refine (summable_norm_card_partition_mul_pow hq).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun N ↦ ?_
    rw [tsum_eq_sum fun a ha ↦ by rw [hsupp N a ha, norm_zero]]
    exact hbound N
  have hnorm_prod : Summable fun p : ℕ × α ↦ ‖F p.2 p.1‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hnorm_row, hnorm_outer⟩
  have hsum_swap : Summable fun p : ℕ × α ↦ F p.2 p.1 := hnorm_prod.of_norm
  have hsum_prod : Summable fun p : α × ℕ ↦ F p.1 p.2 :=
    (Equiv.prodComm α ℕ).summable_iff.mpr hsum_swap
  refine ⟨hsum_prod, ?_⟩
  have hfib : HasSum (fun N : ℕ ↦ ∑ a ∈ s N, F a N) (∑' p : ℕ × α, F p.2 p.1) :=
    hsum_swap.hasSum.prod_fiberwise fun N ↦ by
      have hts : (∑' a : α, F a N) = ∑ a ∈ s N, F a N := tsum_eq_sum (hsupp N)
      rw [← hts]
      exact (hsum_swap.prod_factor N).hasSum
  have heq : (∑' p : ℕ × α, F p.2 p.1) = ∑' a : α, ∑' N : ℕ, F a N := by
    rw [← (Equiv.prodComm α ℕ).tsum_eq (fun p : ℕ × α ↦ F p.2 p.1)]
    exact hsum_prod.tsum_prod
  rwa [heq] at hfib

/-- Evaluation of `partWeight` for a constant weight `c` supported on a predicate `P`. -/
theorem partWeight_indicator (P : ℕ → Prop) [DecidablePred P] (c : ℂ) {n : ℕ}
    (p : n.Partition) :
    partWeight (fun a ↦ if P a then c else 0) p =
      if ∀ a ∈ p.parts, P a then c ^ p.parts.card else 0 := by
  by_cases h : ∀ a ∈ p.parts, P a
  · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'), partWeight_def]
    have hmap : p.parts.map (fun a ↦ if P a then c else 0) =
        Multiset.replicate p.parts.card c := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      exact ite_eq_left_iff.mpr fun h' ↦ absurd (h a ha) h'
    rw [hmap, Multiset.prod_replicate]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    have hex : ∃ a ∈ p.parts, ¬ P a := by
      by_contra hnone
      exact h fun a ha ↦ by by_contra hna; exact hnone ⟨a, ha, hna⟩
    obtain ⟨a, ha, hna⟩ := hex
    rw [partWeight_def]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨a, ha, ite_eq_right_iff.mpr fun h' ↦ absurd h' hna⟩)

/-- Evaluation of `partWeight w p` as `z ^ nonOnePartsCount p` when `w 1 = 1` and `w a = z` on
all parts `1 < a` appearing in `p`. -/
theorem partWeight_nonOne_of_notMem {z : ℂ} {n : ℕ} {p : n.Partition}
    (w : ℕ → ℂ) (hw1 : w 1 = 1) (hw : ∀ a ∈ p.parts, 1 < a → w a = z) :
    partWeight w p = z ^ nonOnePartsCount p := by
  rw [partWeight_def, nonOnePartsCount_def]
  have hsplit := Multiset.filter_add_not (1 < ·) p.parts
  have hones : p.parts.filter (fun a ↦ ¬ 1 < a) = p.parts.filter (· = 1) :=
    Multiset.filter_congr fun a ha ↦ by have := p.parts_pos ha; omega
  have hmap1 : (p.parts.filter (· = 1)).map w =
      Multiset.replicate (p.parts.filter (· = 1)).card 1 := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    rw [(Multiset.mem_filter.mp ha).2, hw1]
  have hmap2 : (p.parts.filter (1 < ·)).map w =
      Multiset.replicate (p.parts.filter (1 < ·)).card z := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    have hmem := Multiset.mem_filter.mp ha
    exact hw a hmem.1 hmem.2
  conv_lhs => rw [← hsplit, hones]
  rw [Multiset.map_add, Multiset.prod_add, hmap1, hmap2, Multiset.prod_replicate,
    Multiset.prod_replicate, one_pow, mul_one]

/-- Rewriting the `k`-sum of filtered partition counts times `z ^ k` as a sum over `n.Partition`
of `z ^ nonOnePartsCount p`. -/
theorem sum_filter_nonOne_card_mul_pow (n : ℕ) (P : n.Partition → Prop) [DecidablePred P]
    (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1),
      ((Finset.univ.filter fun p : n.Partition ↦ P p ∧ nonOnePartsCount p = k).card : ℂ) *
        z ^ k) =
      ∑ p : n.Partition, if P p then z ^ nonOnePartsCount p else 0 := by
  have hterm : ∀ k : ℕ,
      ((Finset.univ.filter fun p : n.Partition ↦ P p ∧ nonOnePartsCount p = k).card : ℂ) *
        z ^ k =
      ∑ p ∈ (Finset.univ.filter P).filter (fun p ↦ nonOnePartsCount p = k),
        z ^ nonOnePartsCount p := by
    intro k
    have hfilt : (Finset.univ.filter fun p : n.Partition ↦ P p ∧ nonOnePartsCount p = k) =
        (Finset.univ.filter P).filter (fun p ↦ nonOnePartsCount p = k) := by
      ext p; simp [Finset.mem_filter]
    rw [hfilt, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (nonOnePartsCount_le p))), Finset.sum_filter]

private lemma tprod_inv_one_sub_noOnes {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    (∏' m : ℕ, (1 - (if m + 1 = 1 then (0 : ℂ) else z) * q ^ (m + 1))⁻¹) =
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
  have hzq2 : ‖z * q ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  have hne : TauCeti.qPochhammerInf (z * q ^ 2) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hzq2
  have hm := TauCeti.multipliable_one_sub_pow_mul hq (z * q)
  have hprod_eq : (∏' j : ℕ, (1 - q ^ (j + 1) * (z * q))) =
      TauCeti.qPochhammerInf (z * q ^ 2) q := by
    rw [TauCeti.tprod_one_sub_pow_mul_eq hq (z * q), TauCeti.qPochhammerInf_def]
    have hq2 : q * (z * q) = z * q ^ 2 := by ring
    rw [hq2]
  have hp1 : HasProd (fun j : ℕ ↦ 1 - q ^ (j + 1) * (z * q))
      (TauCeti.qPochhammerInf (z * q ^ 2) q) := hprod_eq ▸ hm.hasProd
  have hp2 : HasProd (fun j : ℕ ↦ (1 - z * q ^ (j + 2))⁻¹)
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
    refine (hp1.inv₀ hne).congr_fun fun j ↦ ?_
    have hring : q ^ (j + 1) * (z * q) = z * q ^ (j + 2) := by ring
    rw [hring]
  have hp3 : HasProd (fun m : ℕ ↦ (1 - (if m + 1 = 1 then (0 : ℂ) else z) * q ^ (m + 1))⁻¹)
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
    refine (Nat.succ_injective.hasProd_iff fun m hm ↦ ?_).mp ?_
    · cases m with
      | zero => simp
      | succ k => exact absurd ⟨k, rfl⟩ hm
    · refine hp2.congr_fun fun j ↦ ?_
      dsimp only [Function.comp_apply]
      rw [ite_eq_right_iff.mpr (by omega)]
  exact hp3.tprod_eq

/-- Generating function `(z * q ^ 2; q)_∞⁻¹` for partitions containing no parts equal to `1`. -/
theorem hasSum_noOnes {z q : ℂ} (hz : ‖z‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (∑ p : n.Partition,
        if 1 ∉ p.parts then z ^ nonOnePartsCount p else 0) * q ^ n)
      (TauCeti.qPochhammerInf (z * q ^ 2) q)⁻¹ := by
  let w₀ : ℕ → ℂ := fun m ↦ if m ≠ 1 then z else 0
  have hw₀ : ∀ m : ℕ, 1 ≤ m → ‖w₀ m‖ ≤ 1 := fun m _ ↦ by
    dsimp only [w₀]; split_ifs <;> [exact hz.le; simp]
  have hpart : ∀ n : ℕ, ∀ p : n.Partition,
      partWeight w₀ p = if 1 ∉ p.parts then z ^ nonOnePartsCount p else 0 := fun n p ↦ by
    dsimp only [w₀]
    rw [partWeight_indicator (· ≠ 1) z p]
    have hiff : (∀ a ∈ p.parts, a ≠ 1) ↔ 1 ∉ p.parts :=
      ⟨fun h h1 ↦ h 1 h1 rfl, fun h a ha h1 ↦ h (h1 ▸ ha)⟩
    simp only [hiff]
    by_cases h1 : 1 ∉ p.parts
    · have hc := nonOnePartsCount_add_onesCount p
      rw [onesCount_def, Multiset.count_eq_zero.mpr h1, add_zero] at hc
      simp [h1, hc]
    · simp [h1]
  have hs := hasSum_partWeight_eq_tprod hw₀ hq
  have hwt : (fun m : ℕ ↦ (1 - w₀ (m + 1) * q ^ (m + 1))⁻¹) =
      fun m : ℕ ↦ (1 - (if m + 1 = 1 then (0 : ℂ) else z) * q ^ (m + 1))⁻¹ := by
    ext m; dsimp only [w₀]; split_ifs <;> simp_all
  rw [hwt, tprod_inv_one_sub_noOnes hz hq] at hs
  refine hs.congr_fun fun n ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ (hpart n p).symm

end Papers.arxiv_2508_17491
