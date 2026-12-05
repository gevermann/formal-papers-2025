module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Bettina Klinz, Sonja
   Wogrin, "What Are We Clustering For? Establishing Performance Guarantees for Time Series
   Aggregation in Generation Expansion Planning", arXiv:2510.09357,
   https://arxiv.org/abs/2510.09357v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09357.Algorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Partition Refinement and Monotonicity of Aggregated Lower Bounds

Formalizes recursive chronological cluster partition refinement (`IsClusterRefinement`),
inter-level decision aggregation (`refineAggregateDecision`, `refineAggregateAvgStateDecision`),
and monotonicity of aggregated MILP and repaired MIQP optimal lower bounds across refined
clusterings under standard Lean axioms:

1. **Hierarchical chronological refinement**: `IsClusterRefinement`, equivalence with disjoint
   `biUnion` cover (`isClusterRefinement_iff_exists_biUnion`), induced chronological partition
   `fineClustersOf` (`isChronologicalClustering_fineClustersOf`), and weighted fine-cluster average
   operator `weightedFineAvg`.
2. **Inter-level feasibility & objective inequalities**: `refineAggregateDecision` preserves
   aggregated feasibility and exact MILP objective value (`aggMILPObj_refineAggregateDecision_eq`),
   and never increases `aggMIQPObj` under `IsStateIndependentMatrix A`, while
   `refineAggregateAvgStateDecision` preserves `IsAggAvgStateFeasible` and never increases
   `aggAvgStateMIQPObj` for arbitrary `A`.
3. **Monotone lower-bound chains**: pointwise and `sInf` monotonicity across any two-step or
   recursive refinement sequence (`aggMILPObj_min_mono_of_isClusterRefinement`,
   `sInf_aggMILPObj_mono_of_isClusterRefinement`, `sInf_aggMILPObj_chain_mono`,
   `sInf_aggMIQPObj_chain_mono_of_isStateIndependentMatrix`,
   `sInf_aggAvgStateMIQPObj_chain_mono`).

## Main declarations

- **Refinement partitions & inter-level maps**: `IsClusterRefinement`, `isClusterRefinement_refl`,
  `isClusterRefinement_trans`, `isClusterRefinement_iff_exists_biUnion`, `fineClustersOf`,
  `isChronologicalClustering_fineClustersOf`, `weightedFineAvg`, `weightedFineAvg_clusterAvg`,
  `refineAggregateDecision`, `isAggContinuousFeasible_refineAggregateDecision`,
  `isAggFeasible_refineAggregateDecision`, `aggMILPObj_refineAggregateDecision_eq`,
  `aggMIQPObj_refineAggregateDecision_le_of_isStateIndependentMatrix`,
  `refineAggregateAvgStateDecision`, `isAggAvgStateFeasible_refineAggregateAvgStateDecision`,
  `aggAvgStateMIQPObj_refineAggregateAvgStateDecision_le`.
- **Refinement monotonicity**: `aggMILPObj_min_mono_of_isClusterRefinement`,
  `sInf_aggMILPObj_mono_of_isClusterRefinement`,
  `aggMIQPObj_min_mono_of_isClusterRefinement_of_isStateIndependentMatrix`,
  `aggAvgStateMIQPObj_min_mono_of_isClusterRefinement`, `sInf_aggMILPObj_chain_mono`,
  `sInf_aggMIQPObj_chain_mono_of_isStateIndependentMatrix`, `sInf_aggAvgStateMIQPObj_chain_mono`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.6: `\label{subsec:comparison_benders_decomposition}`.

## Formalization Notes

Refinement monotonicity for the literal initial-state MIQP objective `aggMIQPObj` requires either
`IsStateIndependentMatrix A` or the cluster-average-state formulation `aggAvgStateMIQPObj` (see
`RefinementGuarantees.lean` for the strict non-monotonicity counterexample and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Recursive clustering refinement partitions and weighted fine averages -/

section ClusterRefinement

variable {G N T K₁ K₂ K₃ R : ℕ}

/-- A fine clustering `clusters₂ : Fin K₂ → Finset (Fin T)` refines a coarse clustering
`clusters₁ : Fin K₁ → Finset (Fin T)` if every fine cluster is contained in some coarse cluster.
-/
def IsClusterRefinement (clusters₁ : Fin K₁ → Finset (Fin T))
    (clusters₂ : Fin K₂ → Finset (Fin T)) : Prop :=
  ∀ k₂ : Fin K₂, ∃ k₁ : Fin K₁, clusters₂ k₂ ⊆ clusters₁ k₁

lemma isClusterRefinement_def (clusters₁ : Fin K₁ → Finset (Fin T))
    (clusters₂ : Fin K₂ → Finset (Fin T)) :
    IsClusterRefinement clusters₁ clusters₂ =
      (∀ k₂ : Fin K₂, ∃ k₁ : Fin K₁, clusters₂ k₂ ⊆ clusters₁ k₁) := rfl

@[simp, grind =] lemma isClusterRefinement_iff {clusters₁ : Fin K₁ → Finset (Fin T)}
    {clusters₂ : Fin K₂ → Finset (Fin T)} :
    IsClusterRefinement clusters₁ clusters₂ ↔
      ∀ k₂ : Fin K₂, ∃ k₁ : Fin K₁, clusters₂ k₂ ⊆ clusters₁ k₁ := Iff.rfl

/-- Reflexivity of `IsClusterRefinement`. -/
theorem isClusterRefinement_refl (clusters : Fin K₁ → Finset (Fin T)) :
    IsClusterRefinement clusters clusters := fun k ↦ ⟨k, Finset.Subset.refl _⟩

/-- Transitivity of `IsClusterRefinement`. -/
theorem isClusterRefinement_trans {clusters₁ : Fin K₁ → Finset (Fin T)}
    {clusters₂ : Fin K₂ → Finset (Fin T)} {clusters₃ : Fin K₃ → Finset (Fin T)}
    (h₁₂ : IsClusterRefinement clusters₁ clusters₂)
    (h₂₃ : IsClusterRefinement clusters₂ clusters₃) :
    IsClusterRefinement clusters₁ clusters₃ := fun k₃ ↦ by
  obtain ⟨k₂, hk₂⟩ := h₂₃ k₃; obtain ⟨k₁, hk₁⟩ := h₁₂ k₂; exact ⟨k₁, hk₂.trans hk₁⟩

/-- Under chronological clustering, `IsClusterRefinement clusters₁ clusters₂` is equivalent to
every coarse cluster `clusters₁ k₁` being a union of fine clusters from `clusters₂`. -/
theorem isClusterRefinement_iff_exists_biUnion
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂) :
    IsClusterRefinement clusters₁ clusters₂ ↔
      ∀ k₁ : Fin K₁, ∃ S : Finset (Fin K₂), clusters₁ k₁ = S.biUnion clusters₂ := by
  constructor
  · intro hRef k₁
    refine ⟨Finset.univ.filter (fun k₂ ↦ clusters₂ k₂ ⊆ clusters₁ k₁), ?_⟩
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      obtain ⟨k₂, hk₂⟩ := hC₂.cover t; obtain ⟨k₁', hk₁'⟩ := hRef k₂
      have hEq : k₁' = k₁ := hC₁.eq_of_mem_of_mem (hk₁' hk₂) ht
      subst hEq; exact ⟨k₂, hk₁', hk₂⟩
    · rintro ⟨k₂, hSub, ht⟩; exact hSub ht
  · intro hUnion k₂
    obtain ⟨t, ht⟩ := hC₂.nonempty k₂; obtain ⟨k₁, hk₁⟩ := hC₁.cover t; obtain ⟨S, hS⟩ := hUnion k₁
    rcases Finset.mem_biUnion.mp (hS ▸ hk₁) with ⟨k₂', hk₂'S, htk₂'⟩
    have hEq : k₂' = k₂ := hC₂.eq_of_mem_of_mem htk₂' ht
    subst hEq
    refine ⟨k₁, fun u hu ↦ ?_⟩
    rw [hS]; exact Finset.mem_biUnion.mpr ⟨k₂', hk₂'S, hu⟩

/-- Induced cluster partition on `Fin K₂` grouping all fine clusters contained in `clusters₁ k₁`.
-/
def fineClustersOf (clusters₁ : Fin K₁ → Finset (Fin T))
    (clusters₂ : Fin K₂ → Finset (Fin T)) (k₁ : Fin K₁) : Finset (Fin K₂) :=
  Finset.univ.filter (fun k₂ ↦ clusters₂ k₂ ⊆ clusters₁ k₁)

@[simp, grind =] lemma mem_fineClustersOf_iff {clusters₁ : Fin K₁ → Finset (Fin T)}
    {clusters₂ : Fin K₂ → Finset (Fin T)} {k₁ : Fin K₁} {k₂ : Fin K₂} :
    k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁ ↔ clusters₂ k₂ ⊆ clusters₁ k₁ := by
  simp [fineClustersOf]

/-- Whenever `clusters₂` chronologically refines a chronological clustering `clusters₁`, the
induced partition `fineClustersOf clusters₁ clusters₂` is a chronological clustering of `Fin K₂`.
-/
theorem isChronologicalClustering_fineClustersOf
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) :
    IsChronologicalClustering (fineClustersOf clusters₁ clusters₂) where
  nonempty k₁ := by
    obtain ⟨t, ht⟩ := hC₁.nonempty k₁; obtain ⟨k₂, hk₂⟩ := hC₂.cover t
    obtain ⟨k₁', hk₁'⟩ := hRef k₂
    have hEq : k₁' = k₁ := hC₁.eq_of_mem_of_mem (hk₁' hk₂) ht
    subst hEq; exact ⟨k₂, mem_fineClustersOf_iff.mpr hk₁'⟩
  cover k₂ := by obtain ⟨k₁, hk₁⟩ := hRef k₂; exact ⟨k₁, mem_fineClustersOf_iff.mpr hk₁⟩
  chronological k₁ k₁' hkLt k₂ hk₂ k₂' hk₂' := by
    rw [mem_fineClustersOf_iff] at hk₂ hk₂'
    obtain ⟨t₁, ht₁⟩ := hC₂.nonempty k₂; obtain ⟨t₂, ht₂⟩ := hC₂.nonempty k₂'
    have htLt : t₁ < t₂ := hC₁.chronological hkLt (hk₂ ht₁) (hk₂' ht₂)
    by_contra hNotLt
    rcases lt_or_eq_of_le (not_lt.mp hNotLt) with hGt | rfl
    · exact absurd (hC₂.chronological hGt ht₂ ht₁) (not_lt_of_gt htLt)
    · exact absurd (hC₁.eq_of_mem_of_mem (hk₂ ht₁) (hk₂' ht₁)) hkLt.ne

/-- Decomposition of every coarse cluster `clusters₁ k₁` as the disjoint `biUnion` of its fine
subclusters. -/
theorem biUnion_fineClustersOf_eq
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (k₁ : Fin K₁) :
    (fineClustersOf clusters₁ clusters₂ k₁).biUnion clusters₂ = clusters₁ k₁ := by
  ext t; simp only [Finset.mem_biUnion, mem_fineClustersOf_iff]
  constructor
  · rintro ⟨k₂, hSub, ht⟩; exact hSub ht
  · intro ht
    obtain ⟨k₂, hk₂⟩ := hC₂.cover t; obtain ⟨k₁', hk₁'⟩ := hRef k₂
    have hEq : k₁' = k₁ := hC₁.eq_of_mem_of_mem (hk₁' hk₂) ht
    subst hEq; exact ⟨k₂, hk₁', hk₂⟩

/-- Coarse cluster size equals the sum of fine cluster sizes inside `fineClustersOf`. -/
theorem sum_clusterSize_fineClustersOf
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (k₁ : Fin K₁) :
    (∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, clusterSize clusters₂ k₂) =
      clusterSize clusters₁ k₁ := by
  have hDisj :
      ((fineClustersOf clusters₁ clusters₂ k₁ : Finset (Fin K₂)) : Set (Fin K₂)).PairwiseDisjoint
        clusters₂ := fun a _ b _ hne ↦ hC₂.disjoint_of_ne hne
  simp only [clusterSize_apply]
  rw [← Finset.card_biUnion hDisj, biUnion_fineClustersOf_eq hC₁ hC₂ hRef k₁]

/-- Real-valued sum of fine cluster sizes inside `fineClustersOf`. -/
theorem sum_cast_clusterSize_fineClustersOf
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (k₁ : Fin K₁) :
    (∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ)) =
      (clusterSize clusters₁ k₁ : ℝ) := by
  exact_mod_cast sum_clusterSize_fineClustersOf hC₁ hC₂ hRef k₁

/-- Cluster-size-weighted average over the fine subclusters forming coarse cluster `k₁`. -/
noncomputable def weightedFineAvg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters₁ : Fin K₁ → Finset (Fin T)) (clusters₂ : Fin K₂ → Finset (Fin T))
    (f : Fin K₂ → V) (k₁ : Fin K₁) : V :=
  (1 / (clusterSize clusters₁ k₁ : ℝ)) •
    ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) • f k₂

@[simp, grind =] lemma weightedFineAvg_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters₁ : Fin K₁ → Finset (Fin T)) (clusters₂ : Fin K₂ → Finset (Fin T))
    (f : Fin K₂ → V) (k₁ : Fin K₁) :
    weightedFineAvg clusters₁ clusters₂ f k₁ =
      (1 / (clusterSize clusters₁ k₁ : ℝ)) •
        ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) • f k₂ := rfl

@[simp] theorem weightedFineAvg_pi_apply {ι : Type*}
    (clusters₁ : Fin K₁ → Finset (Fin T)) (clusters₂ : Fin K₂ → Finset (Fin T))
    (f : Fin K₂ → ι → ℝ) (k₁ : Fin K₁) (i : ι) :
    weightedFineAvg clusters₁ clusters₂ f k₁ i =
      weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ f k₂ i) k₁ := by simp [weightedFineAvg]

theorem clusterSize_smul_weightedFineAvg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    (clusters₂ : Fin K₂ → Finset (Fin T)) (f : Fin K₂ → V) (k₁ : Fin K₁) :
    (clusterSize clusters₁ k₁ : ℝ) • weightedFineAvg clusters₁ clusters₂ f k₁ =
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) • f k₂ := by
  rw [weightedFineAvg_apply, smul_smul, mul_one_div_cancel (hC₁.clusterSize_cast_ne_zero k₁),
    one_smul]

theorem clusterSize_mul_weightedFineAvg
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    (clusters₂ : Fin K₂ → Finset (Fin T)) (f : Fin K₂ → ℝ) (k₁ : Fin K₁) :
    (clusterSize clusters₁ k₁ : ℝ) * weightedFineAvg clusters₁ clusters₂ f k₁ =
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) * f k₂ :=
  clusterSize_smul_weightedFineAvg hC₁ clusters₂ f k₁

theorem weightedFineAvg_clusterAvg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (f : Fin T → V) (k₁ : Fin K₁) :
    weightedFineAvg clusters₁ clusters₂ (clusterAvg clusters₂ f) k₁ =
      clusterAvg clusters₁ f k₁ := by
  rw [weightedFineAvg_apply, clusterAvg_apply]
  congr 1
  rw [Finset.sum_congr rfl fun k₂ _ ↦ clusterSize_smul_clusterAvg hC₂ f k₂]
  have hDisj :
      ((fineClustersOf clusters₁ clusters₂ k₁ : Finset (Fin K₂)) : Set (Fin K₂)).PairwiseDisjoint
        clusters₂ := fun a _ b _ hne ↦ hC₂.disjoint_of_ne hne
  rw [← Finset.sum_biUnion hDisj, biUnion_fineClustersOf_eq hC₁ hC₂ hRef k₁]

theorem le_weightedFineAvg_of_le
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) {f : Fin K₂ → ℝ} {lb : ℝ} (k₁ : Fin K₁)
    (h : ∀ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, lb ≤ f k₂) :
    lb ≤ weightedFineAvg clusters₁ clusters₂ f k₁ := by
  rw [weightedFineAvg_apply, smul_eq_mul, one_div_mul_eq_div,
    le_div_iff₀ (hC₁.clusterSize_cast_pos k₁)]
  have hSum : lb * (clusterSize clusters₁ k₁ : ℝ) =
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) * lb := by
    rw [← Finset.sum_mul, sum_cast_clusterSize_fineClustersOf hC₁ hC₂ hRef k₁, mul_comm]
  rw [hSum]
  exact Finset.sum_le_sum fun k₂ hk₂ ↦
    mul_le_mul_of_nonneg_left (h k₂ hk₂) (Nat.cast_nonneg _)

theorem weightedFineAvg_le_of_le
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) {f : Fin K₂ → ℝ} {ub : ℝ} (k₁ : Fin K₁)
    (h : ∀ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, f k₂ ≤ ub) :
    weightedFineAvg clusters₁ clusters₂ f k₁ ≤ ub := by
  rw [weightedFineAvg_apply, smul_eq_mul, one_div_mul_eq_div,
    div_le_iff₀ (hC₁.clusterSize_cast_pos k₁)]
  have hSum : ub * (clusterSize clusters₁ k₁ : ℝ) =
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) * ub := by
    rw [← Finset.sum_mul, sum_cast_clusterSize_fineClustersOf hC₁ hC₂ hRef k₁, mul_comm]
  rw [hSum]
  exact Finset.sum_le_sum fun k₂ hk₂ ↦
    mul_le_mul_of_nonneg_left (h k₂ hk₂) (Nat.cast_nonneg _)

private theorem weighted_sq_sum_le_total_mul_sum_sq {α : Type*} (S : Finset α)
    (w : α → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) (f : α → ℝ) :
    (∑ a ∈ S, w a * f a) ^ 2 ≤ (∑ a ∈ S, w a) * ∑ a ∈ S, w a * (f a) ^ 2 := by
  have hNonneg : 0 ≤ ∑ a₁ ∈ S, ∑ a₂ ∈ S, w a₁ * w a₂ * (f a₁ - f a₂) ^ 2 :=
    Finset.sum_nonneg fun a₁ ha₁ ↦ Finset.sum_nonneg fun a₂ ha₂ ↦
      mul_nonneg (mul_nonneg (hw a₁ ha₁) (hw a₂ ha₂)) (sq_nonneg _)
  have hExpand : (∑ a₁ ∈ S, ∑ a₂ ∈ S, w a₁ * w a₂ * (f a₁ - f a₂) ^ 2) =
      2 * ((∑ a ∈ S, w a) * (∑ a ∈ S, w a * (f a) ^ 2) - (∑ a ∈ S, w a * f a) ^ 2) := by
    have hSub : ∀ a₁ : α, (∑ a₂ ∈ S, w a₁ * w a₂ * (f a₁ - f a₂) ^ 2) =
        w a₁ * (f a₁) ^ 2 * (∑ a₂ ∈ S, w a₂) - 2 * (w a₁ * f a₁) * (∑ a₂ ∈ S, w a₂ * f a₂) +
          w a₁ * (∑ a₂ ∈ S, w a₂ * (f a₂) ^ 2) := by
      intro a₁
      have hTerm : ∀ a₂ : α, w a₁ * w a₂ * (f a₁ - f a₂) ^ 2 =
          w a₁ * (f a₁) ^ 2 * w a₂ - 2 * (w a₁ * f a₁) * (w a₂ * f a₂) +
            w a₁ * (w a₂ * (f a₂) ^ 2) := fun _ ↦ by ring
      simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hSub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]; ring
  linarith

private theorem weighted_norm_toLp_two_sq_avg_le {α ι : Type*} [Fintype ι] (S : Finset α)
    (w : α → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) (f : α → ι → ℝ) :
    (∑ a ∈ S, w a) *
        ‖(WithLp.toLp 2 ((1 / ∑ a ∈ S, w a) • ∑ a ∈ S, w a • f a) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
      ∑ a ∈ S, w a * ‖(WithLp.toLp 2 (f a) : EuclideanSpace ℝ ι)‖ ^ 2 := by
  set W : ℝ := ∑ a ∈ S, w a
  have hWNonneg : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hWNonneg with hW0 | hWPos
  · rw [← hW0, zero_mul]
    exact Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (sq_nonneg _)
  · simp only [norm_toLp_two_sq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hEq : W * ((1 / W) * ∑ a ∈ S, w a * f a i) ^ 2 =
        (∑ a ∈ S, w a * f a i) ^ 2 / W := by field_simp [hWPos.ne']
    rw [hEq, div_le_iff₀ hWPos]
    linarith [weighted_sq_sum_le_total_mul_sum_sq S w hw (fun a ↦ f a i)]

private lemma weightedFineAvg_opVec
    (clusters₁ : Fin K₁ → Finset (Fin T)) (clusters₂ : Fin K₂ → Finset (Fin T))
    (p : Fin K₂ → Fin G → ℝ) (dNs : Fin K₂ → ℝ) (s pC pD : Fin K₂ → Fin N → ℝ) (k₁ : Fin K₁) :
    opVec (weightedFineAvg clusters₁ clusters₂ p k₁)
        (weightedFineAvg clusters₁ clusters₂ dNs k₁)
        (weightedFineAvg clusters₁ clusters₂ s k₁)
        (weightedFineAvg clusters₁ clusters₂ pC k₁)
        (weightedFineAvg clusters₁ clusters₂ pD k₁) =
      weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ opVec (p k₂) (dNs k₂) (s k₂) (pC k₂) (pD k₂))
        k₁ := by
  simp only [weightedFineAvg_apply, smul_eq_mul]
  change opVec ((1 / (clusterSize clusters₁ k₁ : ℝ)) • _)
    ((1 / (clusterSize clusters₁ k₁ : ℝ)) * _)
    ((1 / (clusterSize clusters₁ k₁ : ℝ)) • _)
    ((1 / (clusterSize clusters₁ k₁ : ℝ)) • _)
    ((1 / (clusterSize clusters₁ k₁ : ℝ)) • _) = _
  rw [opVec_smul, opVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  change opVec ((clusterSize clusters₂ k₂ : ℝ) • p k₂) ((clusterSize clusters₂ k₂ : ℝ) * dNs k₂)
    ((clusterSize clusters₂ k₂ : ℝ) • s k₂) ((clusterSize clusters₂ k₂ : ℝ) • pC k₂)
    ((clusterSize clusters₂ k₂ : ℝ) • pD k₂) = _
  rw [opVec_smul]

/-- Inter-level aggregation map sending a fine aggregated decision `zHat₂ : AggDecision G N K₂`
to a coarse aggregated decision in `AggDecision G N K₁` along a chronological refinement. -/
noncomputable def refineAggregateDecision
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    AggDecision G N K₁ where
  xP := zHat₂.xP
  xS := zHat₂.xS
  b := zHat₂.b
  p := weightedFineAvg clusters₁ clusters₂ zHat₂.p
  s := aggregateState (fineClustersOf clusters₁ clusters₂)
    (isChronologicalClustering_fineClustersOf hC₁ hC₂ hRef) zHat₂.s
  pC := weightedFineAvg clusters₁ clusters₂ zHat₂.pC
  pD := weightedFineAvg clusters₁ clusters₂ zHat₂.pD
  dNs := weightedFineAvg clusters₁ clusters₂ zHat₂.dNs

@[simp] lemma refineAggregateDecision_xP
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).xP = zHat₂.xP := rfl
@[simp] lemma refineAggregateDecision_xS
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).xS = zHat₂.xS := rfl
@[simp] lemma refineAggregateDecision_x
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).x = zHat₂.x := rfl
@[simp] lemma refineAggregateDecision_b
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).b = zHat₂.b := rfl
@[simp] lemma refineAggregateDecision_p
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).p =
      weightedFineAvg clusters₁ clusters₂ zHat₂.p := rfl
@[simp] lemma refineAggregateDecision_s
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).s =
      aggregateState (fineClustersOf clusters₁ clusters₂)
        (isChronologicalClustering_fineClustersOf hC₁ hC₂ hRef) zHat₂.s := rfl
@[simp] lemma refineAggregateDecision_pC
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).pC =
      weightedFineAvg clusters₁ clusters₂ zHat₂.pC := rfl
@[simp] lemma refineAggregateDecision_pD
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).pD =
      weightedFineAvg clusters₁ clusters₂ zHat₂.pD := rfl
@[simp] lemma refineAggregateDecision_dNs
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    (refineAggregateDecision hC₁ hC₂ hRef zHat₂).dNs =
      weightedFineAvg clusters₁ clusters₂ zHat₂.dNs := rfl

/-- Preservation of continuous aggregated feasibility along `refineAggregateDecision`. -/
theorem isAggContinuousFeasible_refineAggregateDecision {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {zHat₂ : AggDecision G N K₂} (hz : IsAggContinuousFeasible P clusters₂ zHat₂) :
    IsAggContinuousFeasible P clusters₁ (refineAggregateDecision hC₁ hC₂ hRef zHat₂) where
  xP_nonneg := hz.xP_nonneg
  xS_nonneg := hz.xS_nonneg
  b_nonneg := hz.b_nonneg
  pC_nonneg k₁ n := by
    rw [refineAggregateDecision_pC, weightedFineAvg_pi_apply]
    exact le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ hz.pC_nonneg k₂ n
  pD_nonneg k₁ n := by
    rw [refineAggregateDecision_pD, weightedFineAvg_pi_apply]
    exact le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ hz.pD_nonneg k₂ n
  dNs_nonneg k₁ := by
    rw [refineAggregateDecision_dNs]
    exact le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ hz.dNs_nonneg k₂
  power_balance k₁ := by
    rw [refineAggregateDecision_p, refineAggregateDecision_pD, refineAggregateDecision_pC,
      refineAggregateDecision_dNs, ← weightedFineAvg_clusterAvg hC₁ hC₂ hRef P.demand k₁]
    simp only [weightedFineAvg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact weighted_power_balance (fineClustersOf clusters₁ clusters₂ k₁)
      (fun k₂ ↦ (clusterSize clusters₂ k₂ : ℝ)) (clusterSize clusters₁ k₁ : ℝ)
      P.delta zHat₂.p zHat₂.pC zHat₂.pD zHat₂.dNs (clusterAvg clusters₂ P.demand)
      fun k₂ _ ↦ hz.power_balance k₂
  storage_state k₁ := by
    refine sub_eq_iff_eq_add'.mp ?_
    rw [refineAggregateDecision_s, refineAggregateDecision_pC, refineAggregateDecision_pD,
      aggregateState_succ_sub_castSucc]
    ext n
    have hStep : ∀ k₂ : Fin K₂, (zHat₂.s k₂.succ - zHat₂.s k₂.castSucc) n =
        (clusterSize clusters₂ k₂ : ℝ) * P.delta *
          (P.etaC n * zHat₂.pC k₂ n - P.etaD n * zHat₂.pD k₂ n) := fun k₂ ↦ by
      have hk₂ := congrFun (hz.storage_state k₂) n
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at hk₂ ⊢
      linarith
    simp only [Finset.sum_apply, hStep, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
      weightedFineAvg_pi_apply, smul_eq_mul]
    have hFactor :
        (∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁,
          (clusterSize clusters₂ k₂ : ℝ) * P.delta *
            (P.etaC n * zHat₂.pC k₂ n - P.etaD n * zHat₂.pD k₂ n)) =
        P.delta * (P.etaC n *
            (∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁,
              (clusterSize clusters₂ k₂ : ℝ) * zHat₂.pC k₂ n) -
          P.etaD n *
            (∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁,
              (clusterSize clusters₂ k₂ : ℝ) * zHat₂.pD k₂ n)) := by
      have hTerm : ∀ k₂ : Fin K₂,
          (clusterSize clusters₂ k₂ : ℝ) * P.delta *
            (P.etaC n * zHat₂.pC k₂ n - P.etaD n * zHat₂.pD k₂ n) =
          P.delta * (P.etaC n * ((clusterSize clusters₂ k₂ : ℝ) * zHat₂.pC k₂ n) -
            P.etaD n * ((clusterSize clusters₂ k₂ : ℝ) * zHat₂.pD k₂ n)) := fun _ ↦ by ring
      simp_rw [hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hFactor, ← clusterSize_mul_weightedFineAvg hC₁ clusters₂ (fun k₂ ↦ zHat₂.pC k₂ n) k₁,
      ← clusterSize_mul_weightedFineAvg hC₁ clusters₂ (fun k₂ ↦ zHat₂.pD k₂ n) k₁]
    ring
  storage_init := by rw [refineAggregateDecision_s, aggregateState_zero, hz.storage_init]
  storage_power_limits k₁ := by
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, AggDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff,
      refineAggregateDecision_pC, refineAggregateDecision_pD]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
    · rw [weightedFineAvg_pi_apply]
      refine le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ ?_
      have h := (hz.storage_power_limits k₂).1 (Fin.castAdd N n)
      rwa [GEPProgram.pSLower_castAdd, AggDecision.pS_castAdd] at h
    · rw [weightedFineAvg_pi_apply]
      refine le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ ?_
      have h := (hz.storage_power_limits k₂).1 (Fin.natAdd N n)
      rwa [GEPProgram.pSLower_natAdd, AggDecision.pS_natAdd] at h
    · rw [weightedFineAvg_pi_apply]
      refine weightedFineAvg_le_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ ?_
      have h := (hz.storage_power_limits k₂).2 (Fin.castAdd N n)
      rwa [AggDecision.pS_castAdd, GEPProgram.pSUpper_castAdd] at h
    · rw [weightedFineAvg_pi_apply]
      refine weightedFineAvg_le_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ ?_
      have h := (hz.storage_power_limits k₂).2 (Fin.natAdd N n)
      rwa [AggDecision.pS_natAdd, GEPProgram.pSUpper_natAdd] at h
  storage_limits k₁ := by
    obtain ⟨k₂, hk₂⟩ := exists_eq_aggregateState (fineClustersOf clusters₁ clusters₂)
      (isChronologicalClustering_fineClustersOf hC₁ hC₂ hRef) zHat₂.s k₁
    rw [refineAggregateDecision_s, refineAggregateDecision_xS, hk₂]; exact hz.storage_limits k₂
  gen_limits k₁ := by
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · rw [refineAggregateDecision_p, weightedFineAvg_pi_apply]
      exact le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ (hz.gen_limits k₂).1 g
    · rw [refineAggregateDecision_p, refineAggregateDecision_xP, Pi.mul_apply,
        weightedFineAvg_pi_apply, clusterAvg_pi_apply,
        ← weightedFineAvg_clusterAvg hC₁ hC₂ hRef (fun t ↦ P.capFactor t g) k₁]
      have hUpper : ∀ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁,
          zHat₂.p k₂ g ≤ zHat₂.xP g * clusterAvg clusters₂ (fun t ↦ P.capFactor t g) k₂ :=
        fun k₂ _ ↦ by simpa [clusterAvg_pi_apply] using (hz.gen_limits k₂).2 g
      calc weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ zHat₂.p k₂ g) k₁
          ≤ weightedFineAvg clusters₁ clusters₂
              (fun k₂ ↦ zHat₂.xP g * clusterAvg clusters₂ (fun t ↦ P.capFactor t g) k₂) k₁ := by
            simp only [weightedFineAvg_apply, smul_eq_mul, one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun k₂ hk₂ ↦
              mul_le_mul_of_nonneg_left (hUpper k₂ hk₂) (Nat.cast_nonneg _))
              (hC₁.clusterSize_cast_pos k₁).le
        _ = zHat₂.xP g * weightedFineAvg clusters₁ clusters₂
              (fun k₂ ↦ clusterAvg clusters₂ (fun t ↦ P.capFactor t g) k₂) k₁ := by
            simp only [weightedFineAvg_apply, smul_eq_mul]
            have hPull : ∀ k₂ : Fin K₂, (clusterSize clusters₂ k₂ : ℝ) *
                (zHat₂.xP g * clusterAvg clusters₂ (fun t ↦ P.capFactor t g) k₂) =
                zHat₂.xP g * ((clusterSize clusters₂ k₂ : ℝ) *
                  clusterAvg clusters₂ (fun t ↦ P.capFactor t g) k₂) := fun _ ↦ by ring
            simp_rw [hPull, ← Finset.mul_sum]; ring
  inv_limits := by rw [refineAggregateDecision_b, refineAggregateDecision_x]; exact hz.inv_limits

/-- Preservation of aggregated MILP/MIQP feasibility under `refineAggregateDecision`. -/
theorem isAggFeasible_refineAggregateDecision {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {zHat₂ : AggDecision G N K₂} (hz : zHat₂ ∈ aggFeasibleSet P clusters₂) :
    refineAggregateDecision hC₁ hC₂ hRef zHat₂ ∈ aggFeasibleSet P clusters₁ := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff] at hz ⊢
  exact ⟨isAggContinuousFeasible_refineAggregateDecision hC₁ hC₂ hRef hz.1, hz.2⟩

/-- Exact MILP objective preservation under inter-level aggregation `refineAggregateDecision`. -/
theorem aggMILPObj_refineAggregateDecision_eq (P : GEPProgram G N T)
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (zHat₂ : AggDecision G N K₂) :
    aggMILPObj P clusters₁ (refineAggregateDecision hC₁ hC₂ hRef zHat₂) =
      aggMILPObj P clusters₂ zHat₂ := by
  rw [aggMILPObj_apply, aggMILPObj_apply, refineAggregateDecision_x]
  congr 1
  have hSub := isChronologicalClustering_fineClustersOf hC₁ hC₂ hRef
  have hTerm : ∀ k₁ : Fin K₁,
      (clusterSize clusters₁ k₁ : ℝ) *
        (dotProduct P.cP ((refineAggregateDecision hC₁ hC₂ hRef zHat₂).p k₁) * P.delta +
          P.cNs * (refineAggregateDecision hC₁ hC₂ hRef zHat₂).dNs k₁) =
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) *
        (dotProduct P.cP (zHat₂.p k₂) * P.delta + P.cNs * zHat₂.dNs k₂) := fun k₁ ↦ by
    rw [refineAggregateDecision_p, refineAggregateDecision_dNs, weightedFineAvg_apply,
      weightedFineAvg_apply, smul_eq_mul]
    exact weighted_milp_obj_term (fineClustersOf clusters₁ clusters₂ k₁)
      (fun k₂ ↦ (clusterSize clusters₂ k₂ : ℝ)) (clusterSize clusters₁ k₁ : ℝ)
      P.delta P.cNs P.cP zHat₂.p zHat₂.dNs (hC₁.clusterSize_cast_ne_zero k₁)
  simp_rw [hTerm]; exact hSub.sum_cluster_eq_sum _

private lemma refine_quad_sum_le
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (zCoarse : Fin K₁ → Fin (G + 3 * N + 1) → ℝ)
    (zFine : Fin K₂ → Fin (G + 3 * N + 1) → ℝ)
    (hEq : ∀ k₁ : Fin K₁,
      A.mulVec (zCoarse k₁) = A.mulVec (weightedFineAvg clusters₁ clusters₂ zFine k₁)) :
    (∑ k₁ : Fin K₁, (clusterSize clusters₁ k₁ : ℝ) *
      ‖(WithLp.toLp 2 (A.mulVec (zCoarse k₁) - clusterAvg clusters₁ zRef k₁) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2) ≤
      ∑ k₂ : Fin K₂, (clusterSize clusters₂ k₂ : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := by
  have hSub := isChronologicalClustering_fineClustersOf hC₁ hC₂ hRef
  have hClusterLe : ∀ k₁ : Fin K₁,
      (clusterSize clusters₁ k₁ : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (zCoarse k₁) - clusterAvg clusters₁ zRef k₁) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 ≤
      ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁, (clusterSize clusters₂ k₂ : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := by
    intro k₁
    let S₁ := fineClustersOf clusters₁ clusters₂ k₁
    have hMulW : A.mulVec (weightedFineAvg clusters₁ clusters₂ zFine k₁) =
        weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ A.mulVec (zFine k₂)) k₁ := by
      simp only [weightedFineAvg_apply, Matrix.mulVec_smul, Matrix.mulVec_sum]
    have hSubW : weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ A.mulVec (zFine k₂)) k₁ -
        clusterAvg clusters₁ zRef k₁ =
        weightedFineAvg clusters₁ clusters₂
          (fun k₂ ↦ A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂) k₁ := by
      rw [← weightedFineAvg_clusterAvg hC₁ hC₂ hRef zRef k₁]
      simp only [weightedFineAvg_apply, Finset.sum_sub_distrib, smul_sub]
    have hDiff : A.mulVec (zCoarse k₁) - clusterAvg clusters₁ zRef k₁ =
        (1 / ∑ k₂ ∈ S₁, (clusterSize clusters₂ k₂ : ℝ)) •
          ∑ k₂ ∈ S₁, (clusterSize clusters₂ k₂ : ℝ) •
            (A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂) := by
      rw [hEq k₁, hMulW, hSubW, weightedFineAvg_apply,
        sum_cast_clusterSize_fineClustersOf hC₁ hC₂ hRef k₁]
    rw [hDiff, ← sum_cast_clusterSize_fineClustersOf hC₁ hC₂ hRef k₁]
    exact weighted_norm_toLp_two_sq_avg_le S₁ (fun k₂ ↦ (clusterSize clusters₂ k₂ : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (fun k₂ ↦ A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂)
  calc (∑ k₁ : Fin K₁, _)
      ≤ ∑ k₁ : Fin K₁, ∑ k₂ ∈ fineClustersOf clusters₁ clusters₂ k₁,
          (clusterSize clusters₂ k₂ : ℝ) *
            ‖(WithLp.toLp 2 (A.mulVec (zFine k₂) - clusterAvg clusters₂ zRef k₂) :
              EuclideanSpace ℝ (Fin R))‖ ^ 2 := Finset.sum_le_sum fun k₁ _ ↦ hClusterLe k₁
    _ = _ := hSub.sum_cluster_eq_sum _

/-- Under `IsStateIndependentMatrix A`, inter-level aggregation never increases `aggMIQPObj`. -/
theorem aggMIQPObj_refineAggregateDecision_le_of_isStateIndependentMatrix (P : GEPProgram G N T)
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ) (zHat₂ : AggDecision G N K₂) :
    aggMIQPObj P clusters₁ A zRef (refineAggregateDecision hC₁ hC₂ hRef zHat₂) ≤
      aggMIQPObj P clusters₂ A zRef zHat₂ := by
  rw [aggMIQPObj_apply, aggMIQPObj_apply,
    aggMILPObj_refineAggregateDecision_eq P hC₁ hC₂ hRef zHat₂]
  refine add_le_add_right (refine_quad_sum_le hC₁ hC₂ hRef A zRef _ zHat₂.zOp fun k₁ ↦ ?_) _
  have hSwap := (isStateIndependentMatrix_iff_mulVec_opVec_eq A).mp hA
    (weightedFineAvg clusters₁ clusters₂ zHat₂.p k₁)
    (weightedFineAvg clusters₁ clusters₂ zHat₂.dNs k₁)
    ((refineAggregateDecision hC₁ hC₂ hRef zHat₂).s k₁.castSucc)
    (weightedFineAvg clusters₁ clusters₂ (fun k₂ ↦ zHat₂.s k₂.castSucc) k₁)
    (weightedFineAvg clusters₁ clusters₂ zHat₂.pC k₁)
    (weightedFineAvg clusters₁ clusters₂ zHat₂.pD k₁)
  rw [AggDecision.zOp_def, refineAggregateDecision_p, refineAggregateDecision_dNs,
    refineAggregateDecision_pC, refineAggregateDecision_pD, hSwap,
    weightedFineAvg_opVec clusters₁ clusters₂]; rfl

/-- Inter-level aggregation map for the cluster-average-state model `AggAvgStateDecision`. -/
noncomputable def refineAggregateAvgStateDecision
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (w₂ : AggAvgStateDecision G N K₂) :
    AggAvgStateDecision G N K₁ where
  base := refineAggregateDecision hC₁ hC₂ hRef w₂.base
  sAvg := weightedFineAvg clusters₁ clusters₂ w₂.sAvg

@[simp] lemma refineAggregateAvgStateDecision_base
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (w₂ : AggAvgStateDecision G N K₂) :
    (refineAggregateAvgStateDecision hC₁ hC₂ hRef w₂).base =
      refineAggregateDecision hC₁ hC₂ hRef w₂.base := rfl

@[simp] lemma refineAggregateAvgStateDecision_sAvg
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂) (w₂ : AggAvgStateDecision G N K₂) :
    (refineAggregateAvgStateDecision hC₁ hC₂ hRef w₂).sAvg =
      weightedFineAvg clusters₁ clusters₂ w₂.sAvg := rfl

/-- Preservation of cluster-average-state aggregated feasibility under
`refineAggregateAvgStateDecision`. -/
theorem isAggAvgStateFeasible_refineAggregateAvgStateDecision {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {w₂ : AggAvgStateDecision G N K₂} (hw : w₂ ∈ aggAvgStateFeasibleSet P clusters₂) :
    refineAggregateAvgStateDecision hC₁ hC₂ hRef w₂ ∈ aggAvgStateFeasibleSet P clusters₁ := by
  rw [mem_aggAvgStateFeasibleSet_iff, isAggAvgStateFeasible_iff] at hw ⊢
  refine ⟨(mem_aggFeasibleSet_iff).mp (isAggFeasible_refineAggregateDecision hC₁ hC₂ hRef
    ((mem_aggFeasibleSet_iff).mpr hw.1)), fun k₁ ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · rw [refineAggregateAvgStateDecision_sAvg, weightedFineAvg_pi_apply]
    exact le_weightedFineAvg_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ (hw.2 k₂).1 n
  · rw [refineAggregateAvgStateDecision_sAvg, weightedFineAvg_pi_apply,
      refineAggregateAvgStateDecision_base, refineAggregateDecision_xS]
    exact weightedFineAvg_le_of_le hC₁ hC₂ hRef k₁ fun k₂ _ ↦ (hw.2 k₂).2 n

/-- For arbitrary matrix `A`, `refineAggregateAvgStateDecision` never increases
`aggAvgStateMIQPObj`. -/
theorem aggAvgStateMIQPObj_refineAggregateAvgStateDecision_le (P : GEPProgram G N T)
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (w₂ : AggAvgStateDecision G N K₂) :
    aggAvgStateMIQPObj P clusters₁ A zRef (refineAggregateAvgStateDecision hC₁ hC₂ hRef w₂) ≤
      aggAvgStateMIQPObj P clusters₂ A zRef w₂ := by
  rw [aggAvgStateMIQPObj_apply, aggAvgStateMIQPObj_apply, refineAggregateAvgStateDecision_base,
    aggMILPObj_refineAggregateDecision_eq P hC₁ hC₂ hRef w₂.base]
  refine add_le_add_right (refine_quad_sum_le hC₁ hC₂ hRef A zRef _ w₂.zOpAvg fun k₁ ↦ ?_) _
  rw [AggAvgStateDecision.zOpAvg_def, refineAggregateAvgStateDecision_base,
    refineAggregateAvgStateDecision_sAvg, refineAggregateDecision_p, refineAggregateDecision_dNs,
    refineAggregateDecision_pC, refineAggregateDecision_pD, weightedFineAvg_opVec]; rfl

/-- Monotonicity of raw aggregated MILP optimal values under hierarchical partition refinement. -/
theorem aggMILPObj_min_mono_of_isClusterRefinement {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {zHat₁ : AggDecision G N K₁}
    (hMin₁ : IsMinOn (aggMILPObj P clusters₁) (aggFeasibleSet P clusters₁) zHat₁)
    {zHat₂ : AggDecision G N K₂} (hzHat₂ : zHat₂ ∈ aggFeasibleSet P clusters₂) :
    aggMILPObj P clusters₁ zHat₁ ≤ aggMILPObj P clusters₂ zHat₂ := by
  rw [← aggMILPObj_refineAggregateDecision_eq P hC₁ hC₂ hRef zHat₂]
  exact hMin₁ (isAggFeasible_refineAggregateDecision hC₁ hC₂ hRef hzHat₂)

/-- Point-free `sInf` monotonicity of aggregated MILP lower bounds under hierarchical partition
refinement. -/
theorem sInf_aggMILPObj_mono_of_isClusterRefinement {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    (hNe₂ : (aggFeasibleSet P clusters₂).Nonempty)
    (hBdd₁ : BddBelow (aggMILPObj P clusters₁ '' aggFeasibleSet P clusters₁)) :
    sInf (aggMILPObj P clusters₁ '' aggFeasibleSet P clusters₁) ≤
      sInf (aggMILPObj P clusters₂ '' aggFeasibleSet P clusters₂) := by
  refine le_csInf (hNe₂.image _) ?_
  rintro _ ⟨zHat₂, hzHat₂, rfl⟩
  rw [← aggMILPObj_refineAggregateDecision_eq P hC₁ hC₂ hRef zHat₂]
  exact csInf_le hBdd₁
    ⟨refineAggregateDecision hC₁ hC₂ hRef zHat₂,
      isAggFeasible_refineAggregateDecision hC₁ hC₂ hRef hzHat₂, rfl⟩

/-- Monotonicity of raw aggregated MIQP optimal values under hierarchical partition refinement
when `IsStateIndependentMatrix A`. -/
theorem aggMIQPObj_min_mono_of_isClusterRefinement_of_isStateIndependentMatrix
    {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    {zRef : Fin T → Fin R → ℝ}
    {zHat₁ : AggDecision G N K₁}
    (hMin₁ : IsMinOn (aggMIQPObj P clusters₁ A zRef) (aggFeasibleSet P clusters₁) zHat₁)
    {zHat₂ : AggDecision G N K₂} (hzHat₂ : zHat₂ ∈ aggFeasibleSet P clusters₂) :
    aggMIQPObj P clusters₁ A zRef zHat₁ ≤ aggMIQPObj P clusters₂ A zRef zHat₂ :=
  le_trans (hMin₁ (isAggFeasible_refineAggregateDecision hC₁ hC₂ hRef hzHat₂))
    (aggMIQPObj_refineAggregateDecision_le_of_isStateIndependentMatrix P hC₁ hC₂ hRef hA zRef zHat₂)

/-- Point-free `sInf` monotonicity of aggregated MIQP lower bounds under partition refinement when
`IsStateIndependentMatrix A`. -/
theorem sInf_aggMIQPObj_mono_of_isClusterRefinement_of_isStateIndependentMatrix
    {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ) (hNe₂ : (aggFeasibleSet P clusters₂).Nonempty)
    (hBdd₁ : BddBelow (aggMIQPObj P clusters₁ A zRef '' aggFeasibleSet P clusters₁)) :
    sInf (aggMIQPObj P clusters₁ A zRef '' aggFeasibleSet P clusters₁) ≤
      sInf (aggMIQPObj P clusters₂ A zRef '' aggFeasibleSet P clusters₂) := by
  refine le_csInf (hNe₂.image _) ?_
  rintro _ ⟨zHat₂, hzHat₂, rfl⟩
  exact le_trans (csInf_le hBdd₁ ⟨refineAggregateDecision hC₁ hC₂ hRef zHat₂,
      isAggFeasible_refineAggregateDecision hC₁ hC₂ hRef hzHat₂, rfl⟩)
    (aggMIQPObj_refineAggregateDecision_le_of_isStateIndependentMatrix P hC₁ hC₂ hRef hA zRef zHat₂)

/-- Monotonicity of raw cluster-average-state aggregated MIQP optimal values under hierarchical
partition refinement for arbitrary `A`. -/
theorem aggAvgStateMIQPObj_min_mono_of_isClusterRefinement {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {w₁ : AggAvgStateDecision G N K₁}
    (hMin₁ : IsMinOn (aggAvgStateMIQPObj P clusters₁ A zRef)
      (aggAvgStateFeasibleSet P clusters₁) w₁)
    {w₂ : AggAvgStateDecision G N K₂} (hw₂ : w₂ ∈ aggAvgStateFeasibleSet P clusters₂) :
    aggAvgStateMIQPObj P clusters₁ A zRef w₁ ≤ aggAvgStateMIQPObj P clusters₂ A zRef w₂ :=
  le_trans (hMin₁ (isAggAvgStateFeasible_refineAggregateAvgStateDecision hC₁ hC₂ hRef hw₂))
    (aggAvgStateMIQPObj_refineAggregateAvgStateDecision_le P hC₁ hC₂ hRef A zRef w₂)

/-- Point-free `sInf` monotonicity of cluster-average-state aggregated MIQP lower bounds under
partition refinement for arbitrary `A`. -/
theorem sInf_aggAvgStateMIQPObj_mono_of_isClusterRefinement {P : GEPProgram G N T}
    {clusters₁ : Fin K₁ → Finset (Fin T)} (hC₁ : IsChronologicalClustering clusters₁)
    {clusters₂ : Fin K₂ → Finset (Fin T)} (hC₂ : IsChronologicalClustering clusters₂)
    (hRef : IsClusterRefinement clusters₁ clusters₂)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (hNe₂ : (aggAvgStateFeasibleSet P clusters₂).Nonempty)
    (hBdd₁ : BddBelow (aggAvgStateMIQPObj P clusters₁ A zRef ''
      aggAvgStateFeasibleSet P clusters₁)) :
    sInf (aggAvgStateMIQPObj P clusters₁ A zRef '' aggAvgStateFeasibleSet P clusters₁) ≤
      sInf (aggAvgStateMIQPObj P clusters₂ A zRef '' aggAvgStateFeasibleSet P clusters₂) := by
  refine le_csInf (hNe₂.image _) ?_
  rintro _ ⟨w₂, hw₂, rfl⟩
  exact le_trans (csInf_le hBdd₁ ⟨refineAggregateAvgStateDecision hC₁ hC₂ hRef w₂,
      isAggAvgStateFeasible_refineAggregateAvgStateDecision hC₁ hC₂ hRef hw₂, rfl⟩)
    (aggAvgStateMIQPObj_refineAggregateAvgStateDecision_le P hC₁ hC₂ hRef A zRef w₂)

/-- Recursive chronological refinement chain: raw aggregated MILP optimal values are monotonically
non-decreasing across all steps `i ≤ j` without needing a `max` filter, matching
`Optimization.bendersMasterLowerBound_mono_cuts`. -/
theorem sInf_aggMILPObj_chain_mono {P : GEPProgram G N T} {K : ℕ → ℕ}
    (clusters : (i : ℕ) → Fin (K i) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (hRef : ∀ i : ℕ, IsClusterRefinement (clusters i) (clusters (i + 1)))
    (hNe : ∀ i : ℕ, (aggFeasibleSet P (clusters i)).Nonempty)
    (hBdd : ∀ i : ℕ, BddBelow (aggMILPObj P (clusters i) '' aggFeasibleSet P (clusters i))) :
    Monotone (fun i : ℕ ↦ sInf (aggMILPObj P (clusters i) '' aggFeasibleSet P (clusters i))) := by
  intro i j hij
  have aux : ∀ d : ℕ,
      sInf (aggMILPObj P (clusters i) '' aggFeasibleSet P (clusters i)) ≤
        sInf (aggMILPObj P (clusters (i + d)) '' aggFeasibleSet P (clusters (i + d))) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact le_trans ih
        (sInf_aggMILPObj_mono_of_isClusterRefinement (hC (i + d)) (hC (i + d + 1))
          (hRef (i + d)) (hNe (i + d + 1)) (hBdd (i + d)))
  have hEq : i + (j - i) = j := Nat.add_sub_cancel' hij
  rw [← hEq]; exact aux (j - i)

/-- Recursive chronological refinement chain for MIQP under `IsStateIndependentMatrix A`. -/
theorem sInf_aggMIQPObj_chain_mono_of_isStateIndependentMatrix {P : GEPProgram G N T} {K : ℕ → ℕ}
    (clusters : (i : ℕ) → Fin (K i) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (hRef : ∀ i : ℕ, IsClusterRefinement (clusters i) (clusters (i + 1)))
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ)
    (hNe : ∀ i : ℕ, (aggFeasibleSet P (clusters i)).Nonempty)
    (hBdd : ∀ i : ℕ,
      BddBelow (aggMIQPObj P (clusters i) A zRef '' aggFeasibleSet P (clusters i))) :
    Monotone (fun i : ℕ ↦
      sInf (aggMIQPObj P (clusters i) A zRef '' aggFeasibleSet P (clusters i))) := by
  intro i j hij
  have aux : ∀ d : ℕ,
      sInf (aggMIQPObj P (clusters i) A zRef '' aggFeasibleSet P (clusters i)) ≤
        sInf (aggMIQPObj P (clusters (i + d)) A zRef '' aggFeasibleSet P (clusters (i + d))) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact le_trans ih
        (sInf_aggMIQPObj_mono_of_isClusterRefinement_of_isStateIndependentMatrix (hC (i + d))
          (hC (i + d + 1)) (hRef (i + d)) hA zRef (hNe (i + d + 1)) (hBdd (i + d)))
  have hEq : i + (j - i) = j := Nat.add_sub_cancel' hij
  rw [← hEq]; exact aux (j - i)

/-- Recursive chronological refinement chain for cluster-average-state MIQP with arbitrary `A`. -/
theorem sInf_aggAvgStateMIQPObj_chain_mono {P : GEPProgram G N T} {K : ℕ → ℕ}
    (clusters : (i : ℕ) → Fin (K i) → Finset (Fin T))
    (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
    (hRef : ∀ i : ℕ, IsClusterRefinement (clusters i) (clusters (i + 1)))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (hNe : ∀ i : ℕ, (aggAvgStateFeasibleSet P (clusters i)).Nonempty)
    (hBdd : ∀ i : ℕ, BddBelow (aggAvgStateMIQPObj P (clusters i) A zRef ''
      aggAvgStateFeasibleSet P (clusters i))) :
    Monotone (fun i : ℕ ↦ sInf (aggAvgStateMIQPObj P (clusters i) A zRef ''
      aggAvgStateFeasibleSet P (clusters i))) := by
  intro i j hij
  have aux : ∀ d : ℕ,
      sInf (aggAvgStateMIQPObj P (clusters i) A zRef '' aggAvgStateFeasibleSet P (clusters i)) ≤
        sInf (aggAvgStateMIQPObj P (clusters (i + d)) A zRef ''
          aggAvgStateFeasibleSet P (clusters (i + d))) := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact le_trans ih
        (sInf_aggAvgStateMIQPObj_mono_of_isClusterRefinement (hC (i + d)) (hC (i + d + 1))
          (hRef (i + d)) A zRef (hNe (i + d + 1)) (hBdd (i + d)))
  have hEq : i + (j - i) = j := Nat.add_sub_cancel' hij
  rw [← hEq]; exact aux (j - i)

end ClusterRefinement

end Papers.arxiv_2510_09357
