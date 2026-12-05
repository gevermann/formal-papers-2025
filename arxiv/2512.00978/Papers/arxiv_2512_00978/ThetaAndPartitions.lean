module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2512_00978.Defs

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Partition-Pair Carriers, Monotonicity of $\mathrm{pod}_{-2}(n)$, and Analytic Evaluation Bridges

This module introduces the combinatorial carriers for overpartition pairs $\overline{pp}(n)$
and bipartitions with odd parts distinct $\mathrm{pod}_{-2}(n)$, establishes the monotonicity of
$\mathrm{pod}_{-2}(n)$, and proves absolute convergence and `HasEvalAt` evaluation bridges on
`‖q‖ < 1` over arbitrary complete normed fields for all partition and Ramanujan theta series
appearing in Merca's Section 1 and Section 5.

## Main declarations (in `Papers.arxiv_2512_00978`)

* Overpartition pairs: `overpartitionPairs`, `overpartitionPairCount`, `overpartitionPairSeries`,
  `overpartitionPairCount_eq_sum_range`, `overpartitionPairCount_eq_sum_antidiagonal`,
  `overpartitionPairCount_zero`, `overpartitionPairCount_one`, `overpartitionPairSeries_eq_sq`.
* Bipartitions with odd parts distinct: `podBipartitions`, `podBipartitionCount`,
  `podBipartitionSeries`, `podBipartitionCount_eq_sum_range`,
  `podBipartitionCount_eq_sum_antidiagonal`, `podBipartitionCount_zero`,
  `podBipartitionSeries_eq_sq`.
* Monotonicity of `podBipartitionCount`: `oddDistinctsSeries_eq_one_add_X_mul`,
  `one_sub_X_mul_partitionSeries_nonneg`, `one_sub_X_mul_podBipartitionSeries_nonneg`,
  `podBipartitionCount_mono`, `podBipartitionCount_le_of_le`.
* `HasEvalAt` evaluation bridges across `‖q‖ < 1`: `hasEvalAt_pentagonalSeries`,
  `hasEvalAt_distinctsSeries`, `hasEvalAt_partitionSeries`, `hasEvalAt_overpartitionSeries`,
  `hasEvalAt_overpartitionPairSeries`, `hasEvalAt_oddDistinctsSeries`, `hasEvalAt_podSeries`,
  `hasEvalAt_podBipartitionSeries`, `hasEvalAt_rescale_neg_one_ramanujanPhi`,
  `hasSum_rescale_neg_one_ramanujanPhi_eval`, `tsum_rescale_neg_one_ramanujanPhi_eq`,
  `tsum_neg_mul_pow_sq_eq`, `hasEvalAt_ramanujanPsi`, `hasSum_ramanujanPsi_eval`,
  `tsum_ramanujanPsi_eq`.

## Source correspondence

* Section 1 (`elsarticle-template-num-names_1.tex`, lines 397–485): generating functions for
  $\overline{pp}(n)$ and $\mathrm{pod}_{-2}(n)$ (`overpartitionPairs`,
  `overpartitionPairSeries_eq_sq`, `podBipartitions`, `podBipartitionSeries_eq_sq`),
  nonnegativity/monotonicity ingredients for $\mathrm{pod}_{-2}(n)$ (`podBipartitionCount_mono`),
  and product representations for $\varphi(-q)$ and $\psi(q)$
  (`hasEvalAt_rescale_neg_one_ramanujanPhi`, `hasEvalAt_ramanujanPsi`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_00978

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Overpartition Pairs and `pod_{-2}` Bipartitions -/

section PartitionPairs

/-- The finite set of overpartition pairs `(μ, λ)` of total sum `n`. -/
def overpartitionPairs (n : ℕ) :
    Finset ((k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (n - k.1) × Finset ℕ)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
    Nat.Partition.overpartitions k.1 ×ˢ Nat.Partition.overpartitions (n - k.1)

theorem overpartitionPairs_def (n : ℕ) :
    overpartitionPairs n =
      (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
        Nat.Partition.overpartitions k.1 ×ˢ Nat.Partition.overpartitions (n - k.1) := by
  rfl

@[simp, grind =]
theorem mem_overpartitionPairs {n : ℕ}
    {x : (k : Fin (n + 1)) × (Nat.Partition k.1 × Finset ℕ) ×
      (Nat.Partition (n - k.1) × Finset ℕ)} :
    x ∈ overpartitionPairs n ↔
      Nat.Partition.IsOverpartition x.2.1.1 x.2.1.2 ∧
        Nat.Partition.IsOverpartition x.2.2.1 x.2.2.2 := by
  simp [overpartitionPairs_def]

/-- The counting function `\overline{pp}(n)` of overpartition pairs of `n`. -/
def overpartitionPairCount (n : ℕ) : ℕ := (overpartitionPairs n).card

theorem overpartitionPairCount_def (n : ℕ) :
    overpartitionPairCount n = (overpartitionPairs n).card := by rfl

/-- Convolution formula for `\overline{pp}(n)` over `Finset.range (n + 1)`. -/
theorem overpartitionPairCount_eq_sum_range (n : ℕ) :
    overpartitionPairCount n =
      ∑ k ∈ Finset.range (n + 1),
        Nat.Partition.overpartitionCount k * Nat.Partition.overpartitionCount (n - k) := by
  rw [overpartitionPairCount_def, overpartitionPairs_def, Finset.card_sigma]
  simp only [Finset.card_product, Nat.Partition.overpartitionCount_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (Nat.Partition.overpartitions k).card * (Nat.Partition.overpartitions (n - k)).card)
    (n + 1)

/-- Convolution formula for `\overline{pp}(n)` in antidiagonal form. -/
theorem overpartitionPairCount_eq_sum_antidiagonal (n : ℕ) :
    overpartitionPairCount n =
      ∑ x ∈ Finset.antidiagonal n,
        Nat.Partition.overpartitionCount x.1 * Nat.Partition.overpartitionCount x.2 := by
  rw [overpartitionPairCount_eq_sum_range,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Nat.Partition.overpartitionCount a * Nat.Partition.overpartitionCount b)]

@[simp, grind =]
theorem overpartitionPairCount_zero : overpartitionPairCount 0 = 1 := by
  simp [overpartitionPairCount_eq_sum_range]

@[simp, grind =]
theorem overpartitionPairCount_one : overpartitionPairCount 1 = 4 := by
  rw [overpartitionPairCount_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Ordinary generating series `∑_{n ≥ 0} \overline{pp}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def overpartitionPairSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionPairCount n : R)

theorem overpartitionPairSeries_def (R : Type*) [Semiring R] :
    overpartitionPairSeries R = PowerSeries.mk fun n ↦ (overpartitionPairCount n : R) := by rfl

@[simp, grind =]
theorem coeff_overpartitionPairSeries (R : Type*) [Semiring R] (n : ℕ) :
    (overpartitionPairSeries R).coeff n = (overpartitionPairCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_overpartitionPairSeries (R : Type*) [Semiring R] :
    (overpartitionPairSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_overpartitionPairSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (overpartitionPairSeries R) = overpartitionPairSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Generating-series identity `overpartitionPairSeries R = overpartitionSeries R ^ 2`. -/
theorem overpartitionPairSeries_eq_sq (R : Type*) [Semiring R] :
    overpartitionPairSeries R = Nat.Partition.overpartitionSeries R ^ 2 := by
  ext n
  rw [coeff_overpartitionPairSeries, sq, PowerSeries.coeff_mul,
    overpartitionPairCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [Nat.cast_mul, Nat.Partition.coeff_overpartitionSeries]

/-- The finite set of bipartitions of `n` with odd parts distinct (`pod_{-2}`). -/
def podBipartitions (n : ℕ) :
    Finset ((k : Fin (n + 1)) × Nat.Partition k.1 × Nat.Partition (n - k.1)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
    Nat.Partition.oddDistinctParts k.1 ×ˢ Nat.Partition.oddDistinctParts (n - k.1)

theorem podBipartitions_def (n : ℕ) :
    podBipartitions n =
      (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦
        Nat.Partition.oddDistinctParts k.1 ×ˢ Nat.Partition.oddDistinctParts (n - k.1) := by
  rfl

@[simp, grind =]
theorem mem_podBipartitions {n : ℕ}
    {x : (k : Fin (n + 1)) × Nat.Partition k.1 × Nat.Partition (n - k.1)} :
    x ∈ podBipartitions n ↔
      Nat.Partition.IsOddDistinctPart x.2.1 ∧ Nat.Partition.IsOddDistinctPart x.2.2 := by
  simp [podBipartitions_def]

/-- The counting function `pod_{-2}(n)` of bipartitions of `n` with odd parts distinct. -/
def podBipartitionCount (n : ℕ) : ℕ := (podBipartitions n).card

theorem podBipartitionCount_def (n : ℕ) :
    podBipartitionCount n = (podBipartitions n).card := by rfl

/-- Convolution formula for `pod_{-2}(n)` over `Finset.range (n + 1)`. -/
theorem podBipartitionCount_eq_sum_range (n : ℕ) :
    podBipartitionCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.Partition.podCount k * Nat.Partition.podCount (n - k) := by
  rw [podBipartitionCount_def, podBipartitions_def, Finset.card_sigma]
  simp only [Finset.card_product, Nat.Partition.podCount_def]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (Nat.Partition.oddDistinctParts k).card *
      (Nat.Partition.oddDistinctParts (n - k)).card) (n + 1)

/-- Convolution formula for `pod_{-2}(n)` in antidiagonal form. -/
theorem podBipartitionCount_eq_sum_antidiagonal (n : ℕ) :
    podBipartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, Nat.Partition.podCount x.1 * Nat.Partition.podCount x.2 := by
  rw [podBipartitionCount_eq_sum_range,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Nat.Partition.podCount a * Nat.Partition.podCount b)]

@[simp, grind =]
theorem podBipartitionCount_zero : podBipartitionCount 0 = 1 := by
  simp [podBipartitionCount_eq_sum_range]

/-- Ordinary generating series `∑_{n ≥ 0} pod_{-2}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def podBipartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (podBipartitionCount n : R)

theorem podBipartitionSeries_def (R : Type*) [Semiring R] :
    podBipartitionSeries R = PowerSeries.mk fun n ↦ (podBipartitionCount n : R) := by rfl

@[simp, grind =]
theorem coeff_podBipartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (podBipartitionSeries R).coeff n = (podBipartitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_podBipartitionSeries (R : Type*) [Semiring R] :
    (podBipartitionSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_podBipartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (podBipartitionSeries R) = podBipartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Generating-series identity `podBipartitionSeries R = podSeries R ^ 2`. -/
theorem podBipartitionSeries_eq_sq (R : Type*) [Semiring R] :
    podBipartitionSeries R = Nat.Partition.podSeries R ^ 2 := by
  ext n
  rw [coeff_podBipartitionSeries, sq, PowerSeries.coeff_mul,
    podBipartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp only [Nat.cast_mul, Nat.Partition.coeff_podSeries]

end PartitionPairs

/-! ### Monotonicity of `podBipartitionCount` -/

section Monotonicity

private lemma mem_oddDistincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.oddDistincts n ↔ (∀ a ∈ p.parts, ¬ Even a) ∧ p.parts.Nodup := by
  simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.distincts,
    Nat.Partition.restricted]

private lemma card_oddDistincts_hasOne (m : ℕ) :
    ((Nat.Partition.oddDistincts (m + 1)).filter fun p ↦ 1 ∈ p.parts).card =
      ((Nat.Partition.oddDistincts m).filter fun q ↦ 1 ∉ q.parts).card := by
  let e := Nat.Partition.partitionWithPartEquiv (n := m + 1) (a := 1) le_rfl (Nat.le_add_left 1 m)
  refine Finset.card_bij' (fun p hp ↦ e ⟨p, (Finset.mem_filter.mp hp).2⟩)
    (fun q _ ↦ (e.symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_odd, hp1⟩
    rw [mem_oddDistincts_iff] at hp_odd
    simp only [Finset.mem_filter, mem_oddDistincts_iff]
    have hparts : (e ⟨p, hp1⟩).parts = p.parts.erase 1 :=
      Nat.Partition.partitionWithPartEquiv_apply_parts le_rfl (Nat.le_add_left 1 m) ⟨p, hp1⟩
    rw [hparts]
    refine ⟨⟨fun a ha ↦ hp_odd.1 a (Multiset.mem_of_mem_erase ha), hp_odd.2.erase 1⟩, ?_⟩
    exact (Multiset.Nodup.mem_erase_iff hp_odd.2).not.mpr (by simp)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_odd, hq1⟩
    rw [mem_oddDistincts_iff] at hq_odd
    simp only [Finset.mem_filter, mem_oddDistincts_iff]
    have hparts : (e.symm q).1.parts = 1 ::ₘ q.parts :=
      Nat.Partition.partitionWithPartEquiv_symm_apply_parts (n := m + 1) le_rfl
        (Nat.le_add_left 1 m) q
    rw [hparts]
    refine ⟨⟨fun a ha ↦ ?_, Multiset.nodup_cons.mpr ⟨hq1, hq_odd.2⟩⟩, Multiset.mem_cons_self 1 _⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact Nat.not_even_one
    · exact hq_odd.1 a ha'
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (Finset.mem_filter.mp hp).2⟩)
  · intro q _
    exact e.apply_symm_apply q

/-- Factorization of `Nat.Partition.oddDistinctsSeries ℤ` as `(1 + X) * F` with `F ≥ 0`. -/
theorem oddDistinctsSeries_eq_one_add_X_mul :
    ∃ F : ℤ⟦X⟧, (∀ n : ℕ, 0 ≤ F.coeff n) ∧
      Nat.Partition.oddDistinctsSeries ℤ = (1 + PowerSeries.X) * F := by
  let noOne : ℕ → ℕ := fun n ↦ ((Nat.Partition.oddDistincts n).filter fun p ↦ 1 ∉ p.parts).card
  let F : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (noOne n : ℤ)
  refine ⟨F, fun n ↦ by simp [F], ?_⟩
  ext n
  rw [Nat.Partition.coeff_oddDistinctsSeries, add_mul, one_mul, map_add, PowerSeries.coeff_mk]
  rcases n with _ | m
  · have hemp : ((Nat.Partition.oddDistincts 0).filter fun p ↦ 1 ∈ p.parts) = ∅ := by
      ext p; simp [Nat.Partition.partition_zero_parts]
    have hsplit := Finset.card_filter_add_card_filter_not (fun p ↦ 1 ∈ p.parts)
      (s := Nat.Partition.oddDistincts 0)
    rw [hemp, Finset.card_empty, zero_add] at hsplit
    simp [F, noOne, hsplit]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hsplit := Finset.card_filter_add_card_filter_not (fun p ↦ 1 ∈ p.parts)
      (s := Nat.Partition.oddDistincts (m + 1))
    rw [card_oddDistincts_hasOne m, add_comm] at hsplit
    exact_mod_cast hsplit.symm

/-- Nonnegativity of all coefficients of `(1 - X) * Nat.Partition.partitionSeries ℤ`. -/
theorem one_sub_X_mul_partitionSeries_nonneg (n : ℕ) :
    0 ≤ ((1 - PowerSeries.X) * Nat.Partition.partitionSeries ℤ).coeff n := by
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, Nat.Partition.coeff_partitionSeries,
      Nat.Partition.coeff_partitionSeries, sub_nonneg]
    let e := Nat.Partition.partitionWithPartEquiv (n := m + 1) (a := 1) le_rfl
      (Nat.le_add_left 1 m)
    exact_mod_cast (Fintype.card_congr e.symm).trans_le
      (Fintype.card_subtype_le fun p : Nat.Partition (m + 1) ↦ 1 ∈ p.parts)

private lemma coeff_mul_nonneg {F G : ℤ⟦X⟧} (hF : ∀ n, 0 ≤ F.coeff n) (hG : ∀ n, 0 ≤ G.coeff n)
    (n : ℕ) : 0 ≤ (F * G).coeff n := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hF x.1) (hG x.2)

private lemma coeff_expand_nonneg {p : ℕ} (hp : p ≠ 0) {F : ℤ⟦X⟧} (hF : ∀ n, 0 ≤ F.coeff n)
    (n : ℕ) : 0 ≤ (PowerSeries.expand p hp F).coeff n := by
  rw [PowerSeries.coeff_expand]
  split_ifs
  · exact hF (n / p)
  · exact le_rfl

/-- Nonnegativity of all coefficients of `(1 - X) * podBipartitionSeries ℤ`. -/
theorem one_sub_X_mul_podBipartitionSeries_nonneg (n : ℕ) :
    0 ≤ ((1 - PowerSeries.X) * podBipartitionSeries ℤ).coeff n := by
  obtain ⟨F, hF_nonneg, hodd⟩ := oddDistinctsSeries_eq_one_add_X_mul
  let P : ℤ⟦X⟧ := Nat.Partition.partitionSeries ℤ
  have h12 : (1 - PowerSeries.X : ℤ⟦X⟧) * (1 + PowerSeries.X) =
      PowerSeries.expand 2 (NeZero.ne 2) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.expand_X]; ring
  have hfac : (1 - PowerSeries.X : ℤ⟦X⟧) * podBipartitionSeries ℤ =
      PowerSeries.expand 2 (NeZero.ne 2) ((1 - PowerSeries.X) * P) *
        ((1 + PowerSeries.X) * (F * F) * PowerSeries.expand 2 (NeZero.ne 2) P) := by
    rw [podBipartitionSeries_eq_sq,
      Nat.Partition.podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries, hodd]
    change (1 - PowerSeries.X) *
      ((1 + PowerSeries.X) * F * PowerSeries.expand 2 (NeZero.ne 2) P) ^ 2 = _
    rw [map_mul]
    calc
      (1 - PowerSeries.X) * ((1 + PowerSeries.X) * F * PowerSeries.expand 2 (NeZero.ne 2) P) ^ 2
          = ((1 - PowerSeries.X) * (1 + PowerSeries.X)) *
              PowerSeries.expand 2 (NeZero.ne 2) P *
              ((1 + PowerSeries.X) * (F * F) * PowerSeries.expand 2 (NeZero.ne 2) P) := by ring
      _ = PowerSeries.expand 2 (NeZero.ne 2) (1 - PowerSeries.X) *
            PowerSeries.expand 2 (NeZero.ne 2) P *
            ((1 + PowerSeries.X) * (F * F) * PowerSeries.expand 2 (NeZero.ne 2) P) := by
          rw [h12]
  have h1X : ∀ k : ℕ, 0 ≤ ((1 + PowerSeries.X : ℤ⟦X⟧)).coeff k := fun k ↦ by
    rcases k with _ | _ | k <;> simp [PowerSeries.coeff_X]
  have hP : ∀ k : ℕ, 0 ≤ P.coeff k := fun k ↦ by
    rw [Nat.Partition.coeff_partitionSeries]; exact Nat.cast_nonneg _
  rw [hfac]
  exact coeff_mul_nonneg (coeff_expand_nonneg (NeZero.ne 2) one_sub_X_mul_partitionSeries_nonneg)
    (coeff_mul_nonneg (coeff_mul_nonneg h1X (coeff_mul_nonneg hF_nonneg hF_nonneg))
      (coeff_expand_nonneg (NeZero.ne 2) hP)) n

/-- Monotonicity of `podBipartitionCount`: `pod_{-2}(m) ≤ pod_{-2}(n)` whenever `m ≤ n`. -/
theorem podBipartitionCount_mono : Monotone podBipartitionCount := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h := one_sub_X_mul_podBipartitionSeries_nonneg (n + 1)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_podBipartitionSeries,
    coeff_podBipartitionSeries, sub_nonneg] at h
  exact_mod_cast h

/-- Pointwise monotonicity `pod_{-2}(m) ≤ pod_{-2}(n)` for `m ≤ n`. -/
theorem podBipartitionCount_le_of_le {m n : ℕ} (h : m ≤ n) :
    podBipartitionCount m ≤ podBipartitionCount n :=
  podBipartitionCount_mono h

end Monotonicity

/-! ### Canonical `HasEvalAt` Bridges over Complete Normed Fields -/

section EvalBridges

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private lemma norm_neg_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖-q‖ < 1 := by
  simpa only [norm_neg] using hq

private lemma norm_intCast_le_natAbs (z : ℤ) : ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩ <;> simpa using Nat.norm_cast_le (α := 𝕜) m

private lemma count_mul_le_sum (s : Multiset ℕ) (a : ℕ) : s.count a * a ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    by_cases h : b = a
    · subst h; simp only [Multiset.count_cons_self, Multiset.sum_cons, add_mul, one_mul]; omega
    · simp only [Multiset.count_cons_of_ne (Ne.symm h), Multiset.sum_cons]; omega

private lemma sum_count_mul_eq_sum {N : ℕ} (s : Multiset ℕ) (hs : ∀ a ∈ s, 1 ≤ a ∧ a ≤ N) :
    (∑ i : Fin N, (i.1 + 1) * s.count (i.1 + 1)) = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons, ← ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
    let j : Fin N := ⟨a - 1, by omega⟩
    have hj : j.1 + 1 = a := by dsimp [j]; omega
    calc
      (∑ i : Fin N, (i.1 + 1) * (a ::ₘ s).count (i.1 + 1))
          = ∑ i : Fin N, ((i.1 + 1) * s.count (i.1 + 1) + if i = j then a else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp [hj, Multiset.count_cons_self, mul_add]
            · have hne : a ≠ i.1 + 1 := fun h ↦ hij (Fin.ext (by dsimp [j]; omega))
              simp [hij, Multiset.count_cons_of_ne hne.symm]
      _ = a + ∑ i : Fin N, (i.1 + 1) * s.count (i.1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, add_comm]

private lemma sum_card_partition_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n ≤
      (TauCeti.qPochhammerInf r r)⁻¹ := by
  let toCount : (Σ n : Fin N, Nat.Partition n.1) → (Fin N → Fin N) := fun x i ↦
    ⟨x.2.parts.count (i.1 + 1), by
      have h1 := count_mul_le_sum x.2.parts (i.1 + 1)
      have h2 := x.2.parts_sum
      have h3 : x.2.parts.count (i.1 + 1) ≤ x.2.parts.count (i.1 + 1) * (i.1 + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h4 := x.1.2
      omega⟩
  have hinj : Function.Injective toCount := by
    rintro ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ heq
    have hparts : p₁.parts = p₂.parts := by
      rw [Multiset.ext]; intro a
      by_cases ha0 : a = 0
      · subst ha0
        rw [Multiset.count_eq_zero.mpr fun h ↦ (p₁.parts_pos h).ne' rfl,
          Multiset.count_eq_zero.mpr fun h ↦ (p₂.parts_pos h).ne' rfl]
      · by_cases haN : a ≤ N
        · let i : Fin N := ⟨a - 1, by omega⟩
          have hi : i.1 + 1 = a := by dsimp [i]; omega
          have hc := congrArg Fin.val (congrFun heq i)
          simpa [toCount, hi] using hc
        · have h1 : a ∉ p₁.parts := fun h ↦
            haN ((Nat.Partition.le_of_mem_parts h).trans n₁.2.le)
          have h2 : a ∉ p₂.parts := fun h ↦
            haN ((Nat.Partition.le_of_mem_parts h).trans n₂.2.le)
          rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
    have hn : n₁ = n₂ := Fin.ext (by rw [← p₁.parts_sum, ← p₂.parts_sum, hparts])
    subst hn
    exact congrArg (Sigma.mk n₁) (Nat.Partition.ext hparts)
  have hterm : ∀ x : (Σ n : Fin N, Nat.Partition n.1),
      r ^ x.1.1 = ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (toCount x i).1 := fun x ↦ by
    have hsum : (∑ i : Fin N, (i.1 + 1) * (toCount x i).1) = x.1.1 := by
      have h := sum_count_mul_eq_sum x.2.parts fun a ha ↦
        ⟨x.2.parts_pos ha, (Nat.Partition.le_of_mem_parts ha).trans x.1.2.le⟩
      simpa [toCount, x.2.parts_sum] using h
    conv_lhs => rw [← hsum]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦ pow_mul r (i.1 + 1) _
  have hsum1 : ∑ n ∈ Finset.range N, (Fintype.card (Nat.Partition n) : ℝ) * r ^ n =
      ∑ x : (Σ n : Fin N, Nat.Partition n.1), r ^ x.1.1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ (Fintype.card (Nat.Partition n) : ℝ) * r ^ n) N,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ x : (Σ n : Fin N, Nat.Partition n.1), r ^ x.1.1 ≤
      ∑ m : (Fin N → Fin N), ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (m i).1 := by
    calc
      ∑ x : (Σ n : Fin N, Nat.Partition n.1), r ^ x.1.1
          = ∑ x : (Σ n : Fin N, Nat.Partition n.1),
              ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (toCount x i).1 :=
            Finset.sum_congr rfl fun x _ ↦ hterm x
      _ = ∑ m ∈ Finset.univ.image toCount, ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (m i).1 :=
            (Finset.sum_image (f := fun m : Fin N → Fin N ↦
              ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (m i).1) fun a _ b _ hab ↦ hinj hab).symm
      _ ≤ ∑ m : (Fin N → Fin N), ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (m i).1 :=
            Finset.sum_le_univ_sum_of_nonneg fun m ↦
              Finset.prod_nonneg fun i _ ↦ pow_nonneg (pow_nonneg hr0 _) _
  have hprod : ∑ m : (Fin N → Fin N), ∏ i : Fin N, (r ^ (i.1 + 1)) ^ (m i).1 ≤
      (TauCeti.qPochhammer r r N)⁻¹ := by
    rw [← Fintype.prod_sum (fun (i j : Fin N) ↦ (r ^ (i.1 + 1)) ^ j.1),
      TauCeti.qPochhammer_def, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀
      (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hr0 _) _) fun i _ ↦ ?_
    have hri1 : r ^ (i.1 + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero i.1)
    have hri0 : 0 ≤ r ^ (i.1 + 1) := pow_nonneg hr0 _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (r ^ (i.1 + 1)) ^ j) N,
      ← pow_succ', ← tsum_geometric_of_lt_one hri0 hri1]
    exact (summable_geometric_of_lt_one hri0 hri1).sum_le_tsum (Finset.range N)
      fun j _ ↦ pow_nonneg hri0 j
  have hqP : TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r N := by
    have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r) ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [TauCeti.qPochhammer_add]
    have hk_le : TauCeti.qPochhammer (r * r ^ N) r k ≤ 1 := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr ?_)
        (fun j _ ↦ sub_le_self 1 (by positivity))
      have h1 : r * r ^ N ≤ 1 := by
        nlinarith [pow_le_one₀ hr0 hr1.le (n := N)]
      have h2 : r ^ j ≤ 1 := pow_le_one₀ hr0 hr1.le
      nlinarith [mul_nonneg hr0 (pow_nonneg hr0 N), pow_nonneg hr0 j]
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hr1 hr0 hr1.le N).le hk_le
  have hqInf_pos : 0 < TauCeti.qPochhammerInf r r := by
    have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
    have hnn : 0 ≤ TauCeti.qPochhammerInf r r :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r)
        (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le m).le)
    exact lt_of_le_of_ne hnn (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm).symm
  exact hsum1.symm ▸ hsum2.trans (hprod.trans (inv_anti₀ hqInf_pos hqP))

private lemma summable_partition_mul_norm_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n :=
  summable_of_sum_range_le
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) n))
    (sum_card_partition_mul_pow_le (norm_nonneg q) hq)

private lemma norm_card_le_partition_card {n : ℕ} (s : Finset (Nat.Partition n)) :
    ‖(s.card : 𝕜)‖ ≤ (Fintype.card (Nat.Partition n) : ℝ) := by
  have h1 : ‖(s.card : 𝕜)‖ ≤ (s.card : ℝ) := by simpa using Nat.norm_cast_le (α := 𝕜) s.card
  exact h1.trans (Nat.cast_le.mpr (Finset.card_le_univ s))

private lemma summable_norm_partitionSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((Nat.Partition.partitionSeries ℤ).coeff n : 𝕜) * q ^ n‖ := by
  refine (summable_partition_mul_norm_pow hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Nat.Partition.coeff_partitionSeries, Int.cast_natCast]
  have hnat : ‖((Fintype.card (Nat.Partition n) : ℕ) : 𝕜)‖ ≤
      (Fintype.card (Nat.Partition n) : ℝ) := by
    simpa using Nat.norm_cast_le (α := 𝕜) (Fintype.card (Nat.Partition n))
  exact mul_le_mul_of_nonneg_right hnat (pow_nonneg (norm_nonneg q) n)

private lemma summable_norm_distinctsSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((Nat.Partition.distinctsSeries ℤ).coeff n : 𝕜) * q ^ n‖ := by
  refine (summable_partition_mul_norm_pow hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Nat.Partition.coeff_distinctsSeries, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (norm_card_le_partition_card _) (pow_nonneg (norm_nonneg q) n)

private lemma summable_norm_oddDistinctsSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((Nat.Partition.oddDistinctsSeries ℤ).coeff n : 𝕜) * q ^ n‖ := by
  refine (summable_partition_mul_norm_pow hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow, Nat.Partition.coeff_oddDistinctsSeries, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_right (norm_card_le_partition_card _) (pow_nonneg (norm_nonneg q) n)

private lemma summable_norm_neg_one_pow_natAbs_mul_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℤ ↦ ‖(-1 : 𝕜) ^ k.natAbs * q ^ (k.natAbs ^ 2)‖ := by
  have hnat : ∀ s : ℕ,
      Summable fun m : ℕ ↦ ‖(-1 : 𝕜) ^ (m + s) * q ^ ((m + s) ^ 2)‖ := fun s ↦ by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      ((Nat.le_add_right m s).trans (Nat.le_self_pow two_ne_zero (m + s)))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat 0,
    (hnat 0).congr fun m ↦ by simp only [add_zero, Int.natAbs_neg, Int.natAbs_natCast]⟩

private lemma neg_one_pow_sq (m : ℕ) : (-1 : 𝕜) ^ (m ^ 2) = (-1 : 𝕜) ^ m := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [hr, (show Even ((r + r) ^ 2) from ⟨2 * r ^ 2, by ring⟩).neg_one_pow,
      (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow]
  · rw [hr, (show Odd ((2 * r + 1) ^ 2) from ⟨2 * r ^ 2 + 2 * r, by ring⟩).neg_one_pow,
      (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]

section CompleteBridges

variable [CompleteSpace 𝕜]

private lemma hasEvalAt_of_summable_norm {F : ℤ⟦X⟧} {q : 𝕜}
    (h : Summable fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖) :
    HasEvalAt F q (∑' n : ℕ, (F.coeff n : 𝕜) * q ^ n) :=
  ⟨h, h.of_norm.hasSum⟩

/-- Analytic evaluation bridge for Euler's pentagonal series over complete normed fields. -/
theorem hasEvalAt_pentagonalSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (PowerSeries.pentagonalSeries ℤ) q (TauCeti.qPochhammerInf q q) := by
  have hnorm : Summable fun n : ℕ ↦ ‖((PowerSeries.pentagonalSeries ℤ).coeff n : 𝕜) * q ^ n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have hcoeff : ‖((PowerSeries.pentagonalSeries ℤ).coeff n : 𝕜)‖ ≤ 1 := by
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hn
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal ℤ k, Int.coe_negOnePow ℤ k,
          Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, norm_zero]
        exact zero_le_one
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) hcoeff
  refine ⟨hnorm, ?_⟩
  have hs := hnorm.of_norm
  have hhas : HasSum (fun k : ℤ ↦ ((PowerSeries.pentagonalSeries ℤ).coeff (pentagonal k) : 𝕜) *
      q ^ pentagonal k) (∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : 𝕜) * q ^ n) :=
    (pentagonal_injective.hasSum_iff fun n hn ↦ by
      rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]).mpr hs.hasSum
  have hts : (∑' n : ℕ, ((PowerSeries.pentagonalSeries ℤ).coeff n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf q q := by
    rw [← hhas.tsum_eq, ← QCalculus.tsum_pentagonal_eq_qPochhammerInf hq]
    refine tsum_congr fun k ↦ ?_
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal ℤ k, Int.coe_negOnePow ℤ k,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ← zpow_natCast q (pentagonal k),
      natCast_pentagonal]
    have hneg : (-1 : 𝕜) ^ k.natAbs = (-1 : 𝕜) ^ k := by
      cases k with
      | ofNat m => simp
      | negSucc m =>
        rw [Int.natAbs_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one,
          zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hneg]
  exact hts ▸ hs.hasSum

/-- Analytic evaluation bridge for `Nat.Partition.distinctsSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_distinctsSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (Nat.Partition.distinctsSeries ℤ) q (TauCeti.qPochhammerInf (-q) q) := by
  have hev := hasEvalAt_of_summable_norm (summable_norm_distinctsSeries hq)
  set v := ∑' n : ℕ, ((Nat.Partition.distinctsSeries ℤ).coeff n : 𝕜) * q ^ n
  have hmul : HasEvalAt (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) q
      (v * TauCeti.qPochhammerInf q q) := hev.mul (hasEvalAt_pentagonalSeries hq)
  rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries] at hmul
  have hexp := (hasEvalAt_pentagonalSeries (norm_sq_lt_one hq)).expand (NeZero.ne 2)
  have heq := hmul.unique hexp
  rw [QCalculus.qPochhammerInf_sq_eq_mul_neg q hq] at heq
  have hv : v = TauCeti.qPochhammerInf (-q) q :=
    mul_right_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (heq.trans (mul_comm _ _))
  exact hv ▸ hev

/-- Analytic evaluation bridge for `Nat.Partition.partitionSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_partitionSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (Nat.Partition.partitionSeries ℤ) q (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hev := hasEvalAt_of_summable_norm (summable_norm_partitionSeries hq)
  set v := ∑' n : ℕ, ((Nat.Partition.partitionSeries ℤ).coeff n : 𝕜) * q ^ n
  have hmul := hev.mul (hasEvalAt_pentagonalSeries hq)
  rw [Nat.Partition.partitionSeries_mul_pentagonalSeries] at hmul
  have heq := hmul.unique (HasEvalAt.one q)
  have hv : v = (TauCeti.qPochhammerInf q q)⁻¹ :=
    eq_inv_of_mul_eq_one_left heq
  exact hv ▸ hev

/-- Analytic evaluation bridge for `Nat.Partition.overpartitionSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_overpartitionSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (Nat.Partition.overpartitionSeries ℤ) q
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) := by
  rw [Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries, div_eq_mul_inv]
  exact (hasEvalAt_distinctsSeries hq).mul (hasEvalAt_partitionSeries hq)

/-- Analytic evaluation bridge for `overpartitionPairSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_overpartitionPairSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (overpartitionPairSeries ℤ) q
      ((TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) ^ 2) := by
  rw [overpartitionPairSeries_eq_sq]
  exact (hasEvalAt_overpartitionSeries hq).pow 2

/-- Analytic evaluation bridge for `Nat.Partition.oddDistinctsSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_oddDistinctsSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (Nat.Partition.oddDistinctsSeries ℤ) q (TauCeti.qPochhammerInf (-q) (q ^ 2)) := by
  have hev := hasEvalAt_of_summable_norm (summable_norm_oddDistinctsSeries hq)
  set v := ∑' n : ℕ, ((Nat.Partition.oddDistinctsSeries ℤ).coeff n : 𝕜) * q ^ n
  have hq2 := norm_sq_lt_one hq
  have hexp := (hasEvalAt_distinctsSeries hq2).expand (NeZero.ne 2)
  have hmul := hev.mul hexp
  rw [← Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand] at hmul
  have heq := hmul.unique (hasEvalAt_distinctsSeries hq)
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -(q ^ 2) by ring] at hsplit
  rw [hsplit] at heq
  have hne : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (norm_neg_lt_one hq2)
  have hv : v = TauCeti.qPochhammerInf (-q) (q ^ 2) := mul_right_cancel₀ hne heq
  exact hv ▸ hev

/-- Analytic evaluation bridge for `Nat.Partition.podSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_podSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (Nat.Partition.podSeries ℤ) q
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  rw [Nat.Partition.podSeries_eq_oddDistinctsSeries_mul_expand_partitionSeries, div_eq_mul_inv]
  exact (hasEvalAt_oddDistinctsSeries hq).mul
    ((hasEvalAt_partitionSeries (norm_sq_lt_one hq)).expand (NeZero.ne 2))

/-- Analytic evaluation bridge for `podBipartitionSeries ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_podBipartitionSeries {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (podBipartitionSeries ℤ) q
      ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2) := by
  rw [podBipartitionSeries_eq_sq]
  exact (hasEvalAt_podSeries hq).pow 2

private lemma distinctsSeries_mul_rescale_neg_one_ramanujanPhi :
    Nat.Partition.distinctsSeries ℤ *
        PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ) =
      PowerSeries.pentagonalSeries ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [Nat.Partition.distinctsSeries_eq_tprod,
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, sq]
  calc
    (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) *
        ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ))
        = ((∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)))) *
          ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) := by ring
    _ = 1 * PowerSeries.pentagonalSeries ℤ := by
          rw [PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd,
            PowerSeries.tprod_one_sub_odd_mul_expand_two]
    _ = PowerSeries.pentagonalSeries ℤ := one_mul _

/-- Analytic evaluation bridge for `PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)` across
`‖q‖ < 1`. -/
theorem hasEvalAt_rescale_neg_one_ramanujanPhi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)) q
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) := by
  have hnorm : Summable fun n : ℕ ↦
      ‖((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff n : 𝕜) * q ^ n‖ := by
    refine ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have hcoeff :
        ((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff n).natAbs ≤ 2 := by
      rw [PowerSeries.coeff_rescale, Int.natAbs_mul, Int.natAbs_pow,
        show (-1 : ℤ).natAbs = 1 by rfl, one_pow, one_mul, PowerSeries.coeff_ramanujanPhi]
      split_ifs <;> norm_num
    have hle := (norm_intCast_le_natAbs (𝕜 := 𝕜) _).trans (by exact_mod_cast hcoeff : (_ : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg q) n)
  have hev := hasEvalAt_of_summable_norm hnorm
  set v := ∑' n : ℕ,
    ((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff n : 𝕜) * q ^ n
  have hmul := (hasEvalAt_distinctsSeries hq).mul hev
  rw [distinctsSeries_mul_rescale_neg_one_ramanujanPhi] at hmul
  have heq := hmul.unique (hasEvalAt_pentagonalSeries hq)
  have hne : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (norm_neg_lt_one hq)
  have hv : v = TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q :=
    eq_div_of_mul_eq hne (mul_comm v _ ▸ heq)
  exact hv ▸ hev

/-- Bilateral `HasSum` evaluation for Ramanujan's theta function `\varphi(-q)` on `‖q‖ < 1`. -/
theorem hasSum_rescale_neg_one_ramanujanPhi_eval {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℤ ↦ (-1 : 𝕜) ^ k.natAbs * q ^ (k.natAbs ^ 2))
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q) := by
  have hnorm := summable_norm_neg_one_pow_natAbs_mul_sq hq
  have hs := hnorm.of_norm
  let f : ℤ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k.natAbs * q ^ (k.natAbs ^ 2)
  have hpos : Summable fun m : ℕ ↦ f (m : ℤ) :=
    (summable_int_iff_summable_nat_and_neg.mp hs).1
  have hsplit_int : (∑' k : ℤ, f k) = f 0 + 2 * ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) := by
    have hint : (∑' k : ℤ, f k) = (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (Int.negSucc m) := by
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim Int.ofNat Int.negSucc
          invFun := fun k ↦ match k with
            | Int.ofNat n => Sum.inl n
            | Int.negSucc n => Sum.inr n
          left_inv := by rintro (n | n) <;> rfl
          right_inv := by rintro (n | n) <;> rfl }
      have hse : Summable fun x : ℕ ⊕ ℕ ↦ f (e x) := e.summable_iff.mpr hs
      rw [← e.tsum_eq,
        (hse.comp_injective Sum.inl_injective).tsum_sum
          (hse.comp_injective Sum.inr_injective)]
      rfl
    have heq_neg : (∑' m : ℕ, f (Int.negSucc m)) = ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) :=
      tsum_congr fun m ↦ by simp only [f, Int.natAbs_negSucc, Int.natAbs_natCast]
    rw [hint, hpos.tsum_eq_zero_add, heq_neg, Nat.cast_zero, two_mul, add_assoc]
  let g : ℕ → 𝕜 := fun n ↦
    ((PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi ℤ)).coeff n : 𝕜) * q ^ n
  have hg_sum := (hasEvalAt_rescale_neg_one_ramanujanPhi hq).summable
  have hstep : (∑' n : ℕ, g n) = f 0 + 2 * ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) := by
    rw [hg_sum.tsum_eq_zero_add]
    have hg0 : g 0 = f 0 := by simp [g, f]
    have hinj : Function.Injective (fun m : ℕ ↦ (m + 1) ^ 2 - 1) := by
      intro a b hab
      dsimp only at hab
      have ha : 1 ≤ (a + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos a)
      have hb : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos b)
      have hsq : (a + 1) ^ 2 = (b + 1) ^ 2 := by omega
      exact Nat.succ.inj (Nat.pow_left_injective two_ne_zero hsq)
    have hzero : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ ↦ (m + 1) ^ 2 - 1) → g (n + 1) = 0 := by
      intro n hn
      dsimp only [g]
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi_eq_zero]
      · simp
      · rintro ⟨m, hm⟩
        rcases m with _ | m
        · simp at hm
        · refine hn ⟨m, ?_⟩
          dsimp only
          rw [← sq] at hm
          have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos m)
          omega
    have hsub : (∑' m : ℕ, g ((m + 1) ^ 2 - 1 + 1)) = ∑' n : ℕ, g (n + 1) :=
      hinj.tsum_eq (f := fun n ↦ g (n + 1)) fun n hn ↦ by
        by_contra hmem
        exact hn (hzero n hmem)
    have hterm : ∀ m : ℕ, g ((m + 1) ^ 2 - 1 + 1) = 2 * f ((m + 1 : ℕ) : ℤ) := by
      intro m
      rw [Nat.sub_add_cancel (Nat.one_le_pow 2 _ (Nat.succ_pos m))]
      dsimp only [g, f]
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi_sq _ (Nat.add_one_ne_zero m)]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        Int.natAbs_natCast, Nat.succ_eq_add_one, neg_one_pow_sq]
      ring
    change g 0 + ∑' n : ℕ, g (n + 1) = _
    rw [hg0, ← hsub]
    simp_rw [hterm, tsum_mul_left]
  rw [← (hasEvalAt_rescale_neg_one_ramanujanPhi hq).tsum_eq, hstep, ← hsplit_int]
  exact hs.hasSum

/-- Bilateral `tsum` evaluation for Ramanujan's theta function `\varphi(-q)` across `‖q‖ < 1`. -/
theorem tsum_rescale_neg_one_ramanujanPhi_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k.natAbs * q ^ (k.natAbs ^ 2)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q :=
  (hasSum_rescale_neg_one_ramanujanPhi_eval hq).tsum_eq

/-- Bilateral `tsum` evaluation `∑' k : ℤ, (-q) ^ (k.natAbs ^ 2) = (q; q)_∞ / (-q; q)_∞`. -/
theorem tsum_neg_mul_pow_sq_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℤ, (-q) ^ (k.natAbs ^ 2)) =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (-q) q := by
  rw [← tsum_rescale_neg_one_ramanujanPhi_eq hq]
  exact tsum_congr fun k ↦ by rw [neg_eq_neg_one_mul q, mul_pow, neg_one_pow_sq]

/-- Analytic evaluation bridge for `PowerSeries.ramanujanPsi ℤ` across `‖q‖ < 1`. -/
theorem hasEvalAt_ramanujanPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalAt (PowerSeries.ramanujanPsi ℤ) q
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hnorm : Summable fun n : ℕ ↦ ‖((PowerSeries.ramanujanPsi ℤ).coeff n : 𝕜) * q ^ n‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have hcoeff : ‖((PowerSeries.ramanujanPsi ℤ).coeff n : 𝕜)‖ ≤ 1 := by
      rw [PowerSeries.coeff_ramanujanPsi]
      dsimp only
      split_ifs <;> simp
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) hcoeff
  have hev := hasEvalAt_of_summable_norm hnorm
  set v := ∑' n : ℕ, ((PowerSeries.ramanujanPsi ℤ).coeff n : 𝕜) * q ^ n
  have hq2 := norm_sq_lt_one hq
  have hmul := (hasEvalAt_pentagonalSeries hq).mul hev
  rw [PowerSeries.pentagonalSeries_mul_ramanujanPsi] at hmul
  have hexp := ((hasEvalAt_pentagonalSeries hq2).expand (NeZero.ne 2)).pow 2
  have heq := hmul.unique hexp
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [show q * q = q ^ 2 by ring] at hsplit
  rw [hsplit] at heq
  have hne1 : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hne2 : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hv : v = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [eq_div_iff hne1]
    apply mul_left_cancel₀ hne2
    calc
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * (v * TauCeti.qPochhammerInf q (q ^ 2))
          = TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * v := by
            ring
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := heq
      _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := sq _
  exact hv ▸ hev

/-- `HasSum` evaluation for Ramanujan's theta function `\psi(q)` across `‖q‖ < 1`. -/
theorem hasSum_ramanujanPsi_eval {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ q ^ (k * (k + 1) / 2))
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  let tri : ℕ → ℕ := fun k ↦ k * (k + 1) / 2
  have htri_mono : StrictMono tri := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 : 2 * tri k = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2 : 2 * tri (k + 1) = (k + 1) * (k + 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
    nlinarith
  have hhas := (htri_mono.injective.hasSum_iff fun n hn ↦ by
    rw [PowerSeries.coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ hn ⟨k, hk⟩, Int.cast_zero,
      zero_mul]).mpr (hasEvalAt_ramanujanPsi hq).hasSum
  exact hhas.congr_fun fun k ↦ by
    simp [tri, PowerSeries.coeff_ramanujanPsi_tri]

/-- `tsum` evaluation for Ramanujan's theta function `\psi(q)` across `‖q‖ < 1`. -/
theorem tsum_ramanujanPsi_eq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' k : ℕ, q ^ (k * (k + 1) / 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) :=
  (hasSum_ramanujanPsi_eval hq).tsum_eq

end CompleteBridges

end EvalBridges

end Papers.arxiv_2512_00978
