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

public import Papers.arxiv_2510_09357.FullScale

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Chronological Time-Series Clustering and Aggregated GEP Formulations

Formalizes chronological time-period clustering, variable aggregation maps, the aggregated MILP and
MIQP Generation Expansion Planning (GEP) formulations, and the cluster-average-state aggregated
MIQP variant under standard Lean axioms:

1. **Chronological time-period clustering**: `IsChronologicalClustering` (nonempty partition cover
   preserving strict temporal order across clusters), discrete-interval characterization
   (`clusters_eq_Icc`), initial-cluster minimum identity (`clusterMin_zero`), inter-cluster
   contiguity, and exact telescoping sums of state increments across every cluster
   (`sum_sub_succ_cluster`, `aggregateState_succ_sub_castSucc`).
2. **Aggregated MILP and MIQP formulations**: `AggDecision`, variable aggregation map
   `aggregateDecision`, aggregated feasibility predicates and sets (`IsAggContinuousFeasible`,
   `IsAggFeasible`, `IsAggLPRelaxFeasible`, `aggFeasibleSet`, `aggLPRelaxFeasibleSet`), aggregated
   objectives `aggMILPObj` ($\hat{J}$) and `aggMIQPObj` ($\hat{\bar{J}}$), and the
   cluster-average-state variant `AggAvgStateDecision` / `aggAvgStateMIQPObj`.

## Main declarations

- **Chronological clustering**: `clusterSize`, `IsChronologicalClustering`, `clusterMin`,
  `clusterMax`, `clusterEnd`, `clusters_eq_Icc`, `clusterMin_zero`, `sum_sub_succ_cluster`,
  `aggregateState`, `clusterAvg`.
- **Aggregated GEP**: `AggDecision`, `aggregateDecision`, `IsAggContinuousFeasible`,
  `IsAggFeasible`, `IsAggLPRelaxFeasible`, `aggFeasibleSet`, `aggLPRelaxFeasibleSet`,
  `aggMILPObj`, `aggMIQPObj`, `IsStateIndependentMatrix.mulVec_aggZOp`,
  `AggAvgStateDecision`, `IsAggAvgStateFeasible`, `aggAvgStateFeasibleSet`,
  `aggAvgStateMIQPObj`, `aggregateAvgStateDecision`, `aggregateAvgStateDecision_zOpAvg`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.3: `\label{subsec:aggregated_models}`,
and `\label{MIQP_aggregated_investment_model_obj}`.

## Formalization Notes

In `\label{MIQP_aggregated_investment_model_obj}`, the aggregated operational vector
$\boldsymbol{\hat{z}}^{\mathrm{op}}_k$ uses the cluster-initial storage state
$\boldsymbol{\hat{s}}_k = \boldsymbol{s}_{\min(\boldsymbol{T}_k)}$ from `\label{agg_vars:sto}`
rather than the cluster-mean storage state $\frac{1}{T_k} \sum_{t \in \boldsymbol{T}_k}
\boldsymbol{s}_t$. Both `aggMIQPObj` and `AggAvgStateDecision` / `aggAvgStateMIQPObj` are defined
here; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Chronological time-period clustering and telescoping identities -/

section ChronologicalClustering

/-- Cardinality $T_k = |\boldsymbol{T}_k|$ of the $k$-th time-period cluster. -/
def clusterSize {T K : ℕ} (clusters : Fin K → Finset (Fin T)) (k : Fin K) : ℕ := (clusters k).card
lemma clusterSize_def {T K : ℕ} (clusters : Fin K → Finset (Fin T)) (k : Fin K) :
    clusterSize clusters k = (clusters k).card := rfl
@[simp, grind =] lemma clusterSize_apply {T K : ℕ} (clusters : Fin K → Finset (Fin T)) (k : Fin K) :
    clusterSize clusters k = (clusters k).card := rfl

/-- A clustering `clusters : Fin K → Finset (Fin T)` is chronological if every cluster is nonempty,
the clusters cover `Fin T`, and cluster indices strictly preserve temporal order. -/
structure IsChronologicalClustering {T K : ℕ} (clusters : Fin K → Finset (Fin T)) : Prop where
  /-- Every representative cluster $\boldsymbol{T}_k$ is nonempty ($T_k \ge 1$). -/
  nonempty : ∀ k : Fin K, (clusters k).Nonempty
  /-- Every time period $t \in \boldsymbol{T}$ belongs to at least one cluster. -/
  cover : ∀ t : Fin T, ∃ k : Fin K, t ∈ clusters k
  /-- Strict chronological ordering across distinct clusters. -/
  chronological : ∀ ⦃k₁ k₂ : Fin K⦄, k₁ < k₂ →
    ∀ ⦃t₁ : Fin T⦄, t₁ ∈ clusters k₁ → ∀ ⦃t₂ : Fin T⦄, t₂ ∈ clusters k₂ → t₁ < t₂

@[simp, grind =] lemma isChronologicalClustering_iff {T K : ℕ}
    {clusters : Fin K → Finset (Fin T)} :
    IsChronologicalClustering clusters ↔
      (∀ k : Fin K, (clusters k).Nonempty) ∧ (∀ t : Fin T, ∃ k : Fin K, t ∈ clusters k) ∧
      (∀ ⦃k₁ k₂ : Fin K⦄, k₁ < k₂ →
        ∀ ⦃t₁ : Fin T⦄, t₁ ∈ clusters k₁ → ∀ ⦃t₂ : Fin T⦄, t₂ ∈ clusters k₂ → t₁ < t₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsChronologicalClustering
variable {T K : ℕ} {clusters : Fin K → Finset (Fin T)}

/-- Positive cluster size $T_k > 0$ for every cluster `k`. -/
theorem clusterSize_pos (hC : IsChronologicalClustering clusters) (k : Fin K) :
    0 < clusterSize clusters k := (hC.nonempty k).card_pos

/-- Positive real cluster size `(T_k : ℝ) > 0` for every cluster `k`. -/
theorem clusterSize_cast_pos (hC : IsChronologicalClustering clusters) (k : Fin K) :
    (0 : ℝ) < (clusterSize clusters k : ℝ) := Nat.cast_pos.mpr (hC.clusterSize_pos k)

/-- Nonzero real cluster size `(T_k : ℝ) ≠ 0` for every cluster `k`. -/
theorem clusterSize_cast_ne_zero (hC : IsChronologicalClustering clusters) (k : Fin K) :
    (clusterSize clusters k : ℝ) ≠ 0 := (hC.clusterSize_cast_pos k).ne'

/-- Positivity of `K` implies positivity of `T`. -/
theorem pos_horizon_of_pos_clusters (hC : IsChronologicalClustering clusters) (hK : 0 < K) :
    0 < T := by obtain ⟨t, _⟩ := hC.nonempty ⟨0, hK⟩; exact Nat.zero_lt_of_lt t.2

/-- Positivity of `T` implies positivity of `K`. -/
theorem pos_clusters_of_pos_horizon (hC : IsChronologicalClustering clusters) (hT : 0 < T) :
    0 < K := by obtain ⟨k, _⟩ := hC.cover ⟨0, hT⟩; exact Nat.zero_lt_of_lt k.2

/-- Equivalence between `K = 0` and `T = 0` under `IsChronologicalClustering`. -/
theorem clusters_eq_zero_iff (hC : IsChronologicalClustering clusters) : K = 0 ↔ T = 0 := by
  refine ⟨fun hK ↦ ?_, fun hT ↦ ?_⟩
  · by_contra hT; exact absurd (hC.pos_clusters_of_pos_horizon (Nat.pos_of_ne_zero hT)) (by omega)
  · by_contra hK; exact absurd (hC.pos_horizon_of_pos_clusters (Nat.pos_of_ne_zero hK)) (by omega)

/-- Each time period belongs to a unique cluster. -/
theorem eq_of_mem_of_mem (hC : IsChronologicalClustering clusters) {k₁ k₂ : Fin K} {t : Fin T}
    (h₁ : t ∈ clusters k₁) (h₂ : t ∈ clusters k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact False.elim ((lt_irrefl t) (hC.chronological hlt h₁ h₂))
  · rfl
  · exact False.elim ((lt_irrefl t) (hC.chronological hgt h₂ h₁))

/-- Distinct clusters are pairwise disjoint. -/
theorem disjoint_of_ne (hC : IsChronologicalClustering clusters) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    Disjoint (clusters k₁) (clusters k₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (hC.eq_of_mem_of_mem h₁ h₂)

/-- `clusters` is pairwise disjoint on `Finset.univ`. -/
theorem pairwiseDisjoint (hC : IsChronologicalClustering clusters) :
    ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint clusters :=
  fun _ _ _ _ hne ↦ hC.disjoint_of_ne hne

/-- The disjoint union of all clusters equals `Finset.univ : Finset (Fin T)`. -/
theorem biUnion_eq_univ (hC : IsChronologicalClustering clusters) :
    Finset.univ.biUnion clusters = Finset.univ := by
  ext t; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact hC.cover t

/-- Decomposition of any horizon sum over `Fin T` into iterated cluster sums. -/
theorem sum_cluster_eq_sum {M : Type*} [AddCommMonoid M] (hC : IsChronologicalClustering clusters)
    (f : Fin T → M) : (∑ k : Fin K, ∑ t ∈ clusters k, f t) = ∑ t : Fin T, f t := by
  rw [← Finset.sum_biUnion hC.pairwiseDisjoint, hC.biUnion_eq_univ]

/-- The cluster sizes $T_k$ sum to the full horizon length $T$. -/
theorem sum_clusterSize (hC : IsChronologicalClustering clusters) :
    (∑ k : Fin K, clusterSize clusters k) = T := by
  simpa [clusterSize] using hC.sum_cluster_eq_sum (fun _ ↦ (1 : ℕ))

/-- Order-convexity of every chronological cluster. -/
theorem mem_of_le_of_le (hC : IsChronologicalClustering clusters) {k : Fin K} {t₁ t t₂ : Fin T}
    (ht₁ : t₁ ∈ clusters k) (ht₂ : t₂ ∈ clusters k) (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂) :
    t ∈ clusters k := by
  obtain ⟨k', hk'⟩ := hC.cover t
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exact False.elim (not_lt_of_ge h₁ (hC.chronological hlt hk' ht₁))
  · exact hk'
  · exact False.elim (not_lt_of_ge h₂ (hC.chronological hgt ht₂ hk'))

end IsChronologicalClustering

section ClusterIntervals
variable {T K N : ℕ} {clusters : Fin K → Finset (Fin T)}

/-- First (minimum) time period $\min(\boldsymbol{T}_k)$ in cluster `k`. -/
def clusterMin (hC : IsChronologicalClustering clusters) (k : Fin K) : Fin T :=
  (clusters k).min' (hC.nonempty k)
lemma clusterMin_def (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterMin hC k = (clusters k).min' (hC.nonempty k) := rfl

/-- Last (maximum) time period $\max(\boldsymbol{T}_k)$ in cluster `k`. -/
def clusterMax (hC : IsChronologicalClustering clusters) (k : Fin K) : Fin T :=
  (clusters k).max' (hC.nonempty k)
lemma clusterMax_def (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterMax hC k = (clusters k).max' (hC.nonempty k) := rfl

/-- Membership of `clusterMin hC k` in `clusters k`. -/
theorem clusterMin_mem (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterMin hC k ∈ clusters k := Finset.min'_mem (clusters k) (hC.nonempty k)

/-- Membership of `clusterMax hC k` in `clusters k`. -/
theorem clusterMax_mem (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterMax hC k ∈ clusters k := Finset.max'_mem (clusters k) (hC.nonempty k)

/-- Minimality of `clusterMin hC k` among elements of `clusters k`. -/
theorem clusterMin_le (hC : IsChronologicalClustering clusters) (k : Fin K) {t : Fin T}
    (ht : t ∈ clusters k) : clusterMin hC k ≤ t := Finset.min'_le (clusters k) t ht

/-- Maximality of `clusterMax hC k` among elements of `clusters k`. -/
theorem le_clusterMax (hC : IsChronologicalClustering clusters) (k : Fin K) {t : Fin T}
    (ht : t ∈ clusters k) : t ≤ clusterMax hC k := Finset.le_max' (clusters k) t ht

/-- Ordering `clusterMin hC k ≤ clusterMax hC k` for every cluster `k`. -/
theorem clusterMin_le_clusterMax (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterMin hC k ≤ clusterMax hC k := clusterMin_le hC k (clusterMax_mem hC k)

/-- Every chronological cluster is the closed discrete interval
`Finset.Icc (clusterMin hC k) (clusterMax hC k)`. -/
theorem clusters_eq_Icc (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusters k = Finset.Icc (clusterMin hC k) (clusterMax hC k) := by
  ext t; simp only [Finset.mem_Icc]
  exact ⟨fun ht ↦ ⟨clusterMin_le hC k ht, le_clusterMax hC k ht⟩,
    fun ⟨h₁, h₂⟩ ↦ hC.mem_of_le_of_le (clusterMin_mem hC k) (clusterMax_mem hC k) h₁ h₂⟩

/-- Under chronological clustering, $\min(\boldsymbol{T}_0) = 0$. -/
@[simp] theorem clusterMin_zero (hC : IsChronologicalClustering clusters) (hK : 0 < K) :
    clusterMin hC ⟨0, hK⟩ = ⟨0, hC.pos_horizon_of_pos_clusters hK⟩ := by
  let t₀ : Fin T := ⟨0, hC.pos_horizon_of_pos_clusters hK⟩
  obtain ⟨k', hk'⟩ := hC.cover t₀
  have hk0 : k' = ⟨0, hK⟩ := by
    by_contra hne
    have hPos : (⟨0, hK⟩ : Fin K) < k' :=
      Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    exact Nat.not_lt_zero _ (hC.chronological hPos (clusterMin_mem hC ⟨0, hK⟩) hk')
  subst hk0; exact le_antisymm (clusterMin_le hC ⟨0, hK⟩ hk') (Fin.le_def.mpr (Nat.zero_le _))

/-- Contiguity between consecutive clusters: $\max(\boldsymbol{T}_k) + 1 =
\min(\boldsymbol{T}_{k+1})$ for $k + 1 < K$. -/
theorem clusterMax_succ_eq_clusterMin (hC : IsChronologicalClustering clusters) {k : Fin K}
    (hk : k.1 + 1 < K) : (clusterMax hC k).succ = (clusterMin hC ⟨k.1 + 1, hk⟩).castSucc := by
  have hklt : k < ⟨k.1 + 1, hk⟩ := Fin.lt_def.mpr (Nat.lt_succ_self k.1)
  have hlt : clusterMax hC k < clusterMin hC ⟨k.1 + 1, hk⟩ :=
    hC.chronological hklt (clusterMax_mem hC k) (clusterMin_mem hC ⟨k.1 + 1, hk⟩)
  let u : Fin T := ⟨(clusterMax hC k).1 + 1, by omega⟩
  obtain ⟨k', hk'⟩ := hC.cover u
  have hkEq : k' = ⟨k.1 + 1, hk⟩ := by
    rcases lt_trichotomy k' ⟨k.1 + 1, hk⟩ with h1 | rfl | h2
    · exfalso
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Fin.lt_def.mp h1)) with hltK | heqK
      · exact absurd (Fin.lt_def.mp
          (hC.chronological (Fin.lt_def.mpr hltK) hk' (clusterMax_mem hC k))) (by simp [u])
      · have hk'Eq : k' = k := Fin.ext heqK; subst hk'Eq
        exact absurd (Fin.le_def.mp (le_clusterMax hC k' hk')) (by simp [u])
    · rfl
    · exfalso
      have hv := Fin.lt_def.mp (hC.chronological h2 (clusterMin_mem hC ⟨k.1 + 1, hk⟩) hk')
      have hv2 := Fin.lt_def.mp hlt; simp only [u] at hv; omega
  subst hkEq
  have hMinLe := Fin.le_def.mp (clusterMin_le hC ⟨k.1 + 1, hk⟩ hk')
  have hv2 := Fin.lt_def.mp hlt
  simp only [u] at hMinLe; ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega

/-- The final cluster ends at the last time period $T - 1$. -/
theorem clusterMax_last (hC : IsChronologicalClustering clusters) {k : Fin K} (hk : k.1 + 1 = K) :
    (clusterMax hC k).succ = Fin.last T := by
  by_contra hne
  have hltT : (clusterMax hC k).1 + 1 < T := by
    refine lt_of_le_of_ne (clusterMax hC k).2 fun hEq ↦ hne ?_
    ext; simpa [Fin.val_succ, Fin.val_last] using hEq
  let u : Fin T := ⟨(clusterMax hC k).1 + 1, hltT⟩
  obtain ⟨k', hk'⟩ := hC.cover u
  rcases Nat.lt_or_eq_of_le (show k'.1 ≤ k.1 by omega) with hltK | heqK
  · exact absurd (Fin.lt_def.mp
      (hC.chronological (Fin.lt_def.mpr hltK) hk' (clusterMax_mem hC k))) (by simp [u])
  · have hk'Eq : k' = k := Fin.ext heqK; subst hk'Eq
    exact absurd (Fin.le_def.mp (le_clusterMax hC k' hk')) (by simp [u])

/-- Right boundary time point in `Fin (T + 1)` of cluster `k`. -/
def clusterEnd (hC : IsChronologicalClustering clusters) (k : Fin K) : Fin (T + 1) :=
  if hk : k.1 + 1 < K then (clusterMin hC ⟨k.1 + 1, hk⟩).castSucc else Fin.last T
lemma clusterEnd_def (hC : IsChronologicalClustering clusters) (k : Fin K) :
    clusterEnd hC k =
      if hk : k.1 + 1 < K then (clusterMin hC ⟨k.1 + 1, hk⟩).castSucc else Fin.last T := rfl

/-- Uniform identity `(clusterMax hC k).succ = clusterEnd hC k` for every cluster `k`. -/
theorem clusterMax_succ_eq_clusterEnd (hC : IsChronologicalClustering clusters) (k : Fin K) :
    (clusterMax hC k).succ = clusterEnd hC k := by
  by_cases hk : k.1 + 1 < K
  · simp [clusterEnd, hk, clusterMax_succ_eq_clusterMin hC hk]
  · have hEq : k.1 + 1 = K := by omega
    simp [clusterEnd, hk, clusterMax_last hC hEq]

private lemma sum_Icc_fin_sub {M : Type*} [AddCommGroup M] (a b : Fin T) (hab : a ≤ b)
    (f : Fin (T + 1) → M) :
    (∑ t ∈ Finset.Icc a b, (f t.succ - f t.castSucc)) = f b.succ - f a.castSucc := by
  obtain ⟨aVal, ha⟩ := a; obtain ⟨bVal, hb⟩ := b
  have habNat : aVal ≤ bVal := Fin.le_def.mp hab
  let g : ℕ → M := fun i ↦ if hi : i < T + 1 then f ⟨i, hi⟩ else 0
  have hEval : ∀ (i : ℕ) (hi : i < T + 1), g i = f ⟨i, hi⟩ := by
    intro i hi; dsimp [g]; split_ifs; rfl
  have hMap : (∑ t ∈ Finset.Icc (⟨aVal, ha⟩ : Fin T) ⟨bVal, hb⟩, (f t.succ - f t.castSucc)) =
      ∑ i ∈ Finset.Ico aVal (bVal + 1), (g (i + 1) - g i) := by
    refine Finset.sum_bij (fun t _ ↦ t.1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc, Fin.le_def] at ht; simp only [Finset.mem_Ico]; omega
    · intro _ _ _ _ h; exact Fin.ext h
    · intro i hi; simp only [Finset.mem_Ico] at hi
      exact ⟨⟨i, by omega⟩, by simp only [Finset.mem_Icc, Fin.le_def]; omega, rfl⟩
    · intro t _; rw [hEval (t.1 + 1) (by omega), hEval t.1 (by omega)]; rfl
  rw [hMap, Finset.sum_Ico_sub g (Nat.le_succ_of_le habNat),
    hEval (bVal + 1) (by omega), hEval aVal (by omega)]
  rfl

/-- Exact telescoping identity over every chronological cluster `k`. -/
theorem sum_sub_succ_cluster {M : Type*} [AddCommGroup M] (hC : IsChronologicalClustering clusters)
    (f : Fin (T + 1) → M) (k : Fin K) :
    (∑ t ∈ clusters k, (f t.succ - f t.castSucc)) =
      f (clusterEnd hC k) - f (clusterMin hC k).castSucc := by
  rw [clusters_eq_Icc hC k, sum_Icc_fin_sub _ _ (clusterMin_le_clusterMax hC k),
    clusterMax_succ_eq_clusterEnd]

/-- Aggregated storage state trajectory mapping $k < K$ to $\boldsymbol{s}_{\min(\boldsymbol{T}_k)}$
and terminal index $K$ to $\boldsymbol{s}_T$. -/
def aggregateState (clusters : Fin K → Finset (Fin T)) (hC : IsChronologicalClustering clusters)
    (s : Fin (T + 1) → Fin N → ℝ) : Fin (K + 1) → Fin N → ℝ :=
  fun k ↦ if hk : k.1 < K then s (clusterMin hC ⟨k.1, hk⟩).castSucc else s (Fin.last T)
lemma aggregateState_def (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) :
    aggregateState clusters hC s = fun k ↦
      if hk : k.1 < K then s (clusterMin hC ⟨k.1, hk⟩).castSucc else s (Fin.last T) := rfl

@[simp, grind =] theorem aggregateState_castSucc (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) (k : Fin K) :
    aggregateState clusters hC s k.castSucc = s (clusterMin hC k).castSucc := by
  simp [aggregateState, k.2]
@[simp, grind =] theorem aggregateState_last (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) :
    aggregateState clusters hC s (Fin.last K) = s (Fin.last T) := by simp [aggregateState]
@[simp, grind =] theorem aggregateState_zero (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) :
    aggregateState clusters hC s 0 = s 0 := by
  by_cases hK : 0 < K
  · simp [aggregateState, hK, clusterMin_zero hC hK]
  · have hK0 : K = 0 := by omega
    have hT0 : T = 0 := hC.clusters_eq_zero_iff.mp hK0
    subst hK0 hT0; simp [aggregateState]

/-- Successor evaluation of `aggregateState` at `k.succ` equals `s (clusterEnd hC k)`. -/
theorem aggregateState_succ (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) (k : Fin K) :
    aggregateState clusters hC s k.succ = s (clusterEnd hC k) := by
  by_cases hk : k.1 + 1 < K <;> simp [aggregateState, clusterEnd, hk]

/-- Increment of `aggregateState` across cluster `k` equals the sum of full-scale increments. -/
theorem aggregateState_succ_sub_castSucc (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) (k : Fin K) :
    aggregateState clusters hC s k.succ - aggregateState clusters hC s k.castSucc =
      ∑ t ∈ clusters k, (s t.succ - s t.castSucc) := by
  rw [aggregateState_succ, aggregateState_castSucc, sum_sub_succ_cluster]

/-- Every state vector along `aggregateState` coincides with `s t` at some time point `t`. -/
theorem exists_eq_aggregateState (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (s : Fin (T + 1) → Fin N → ℝ) (k : Fin (K + 1)) :
    ∃ t : Fin (T + 1), aggregateState clusters hC s k = s t := by
  by_cases hk : k.1 < K
  · exact ⟨(clusterMin hC ⟨k.1, hk⟩).castSucc, by simp [aggregateState, hk]⟩
  · exact ⟨Fin.last T, by simp [aggregateState, hk]⟩

end ClusterIntervals

section ClusterAverages
variable {T K : ℕ}

/-- Cluster-mean operator $\frac{1}{T_k} \sum_{t \in \boldsymbol{T}_k} f_t$ on any real module. -/
noncomputable def clusterAvg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters : Fin K → Finset (Fin T)) (f : Fin T → V) (k : Fin K) : V :=
  (1 / (clusterSize clusters k : ℝ)) • ∑ t ∈ clusters k, f t
lemma clusterAvg_def {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters : Fin K → Finset (Fin T)) (f : Fin T → V) (k : Fin K) :
    clusterAvg clusters f k = (1 / (clusterSize clusters k : ℝ)) • ∑ t ∈ clusters k, f t := rfl
@[simp, grind =] lemma clusterAvg_apply {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters : Fin K → Finset (Fin T)) (f : Fin T → V) (k : Fin K) :
    clusterAvg clusters f k = (1 / (clusterSize clusters k : ℝ)) • ∑ t ∈ clusters k, f t := rfl

/-- Multiplying `clusterAvg` by $T_k$ recovers the cluster sum when $T_k > 0$. -/
theorem clusterSize_smul_clusterAvg {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    (f : Fin T → V) (k : Fin K) :
    (clusterSize clusters k : ℝ) • clusterAvg clusters f k = ∑ t ∈ clusters k, f t := by
  rw [clusterAvg_apply, smul_smul, mul_one_div_cancel (hC.clusterSize_cast_ne_zero k), one_smul]

/-- Scalar version of `clusterSize_smul_clusterAvg`. -/
theorem clusterSize_mul_clusterAvg {clusters : Fin K → Finset (Fin T)}
    (hC : IsChronologicalClustering clusters) (f : Fin T → ℝ) (k : Fin K) :
    (clusterSize clusters k : ℝ) * clusterAvg clusters f k = ∑ t ∈ clusters k, f t :=
  clusterSize_smul_clusterAvg hC f k

/-- Evaluation of `clusterAvg` on a Pi vector space commutes with coordinate projection. -/
@[simp] theorem clusterAvg_pi_apply {ι : Type*} (clusters : Fin K → Finset (Fin T))
    (f : Fin T → ι → ℝ) (k : Fin K) (i : ι) :
    clusterAvg clusters f k i = clusterAvg clusters (fun t ↦ f t i) k := by simp [clusterAvg]

/-- Additivity of `clusterAvg`. -/
theorem clusterAvg_add {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (clusters : Fin K → Finset (Fin T)) (f g : Fin T → V) (k : Fin K) :
    clusterAvg clusters (fun t ↦ f t + g t) k =
      clusterAvg clusters f k + clusterAvg clusters g k := by
  simp [clusterAvg, Finset.sum_add_distrib, smul_add]

/-- Subtraction linearity of `clusterAvg`. -/
theorem clusterAvg_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (clusters : Fin K → Finset (Fin T)) (f g : Fin T → V) (k : Fin K) :
    clusterAvg clusters (fun t ↦ f t - g t) k =
      clusterAvg clusters f k - clusterAvg clusters g k := by
  simp [clusterAvg, Finset.sum_sub_distrib, smul_sub]

/-- Dot product commutes with `clusterAvg`. -/
theorem dotProduct_clusterAvg {ι : Type*} [Fintype ι] (clusters : Fin K → Finset (Fin T))
    (c : ι → ℝ) (f : Fin T → ι → ℝ) (k : Fin K) :
    dotProduct c (clusterAvg clusters f k) =
      clusterAvg clusters (fun t ↦ dotProduct c (f t)) k := by
  simp only [dotProduct, clusterAvg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hInner :
      (∑ i : ι, c i * ((1 / (clusterSize clusters k : ℝ)) * ∑ t ∈ clusters k, f t i)) =
        (1 / (clusterSize clusters k : ℝ)) * ∑ i : ι, ∑ t ∈ clusters k, c i * f t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (c i), mul_assoc, Finset.mul_sum]
  rw [hInner, Finset.sum_comm]

/-- Matrix–vector multiplication commutes with `clusterAvg`. -/
theorem mulVec_clusterAvg {m n : ℕ} (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin m) (Fin n) ℝ) (f : Fin T → Fin n → ℝ) (k : Fin K) :
    A.mulVec (clusterAvg clusters f k) = clusterAvg clusters (fun t ↦ A.mulVec (f t)) k := by
  ext r; simpa [Matrix.mulVec] using dotProduct_clusterAvg clusters (A r) f k

/-- Scalar lower bound preservation by `clusterAvg` on nonempty clusters. -/
theorem le_clusterAvg_of_le {clusters : Fin K → Finset (Fin T)}
    (hC : IsChronologicalClustering clusters) {f : Fin T → ℝ} {lb : ℝ} (k : Fin K)
    (h : ∀ t ∈ clusters k, lb ≤ f t) : lb ≤ clusterAvg clusters f k := by
  rw [clusterAvg_apply, smul_eq_mul, one_div_mul_eq_div, le_div_iff₀ (hC.clusterSize_cast_pos k)]
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum h

/-- Scalar upper bound preservation by `clusterAvg` on nonempty clusters. -/
theorem clusterAvg_le_of_le {clusters : Fin K → Finset (Fin T)}
    (hC : IsChronologicalClustering clusters) {f : Fin T → ℝ} {ub : ℝ} (k : Fin K)
    (h : ∀ t ∈ clusters k, f t ≤ ub) : clusterAvg clusters f k ≤ ub := by
  rw [clusterAvg_apply, smul_eq_mul, one_div_mul_eq_div, div_le_iff₀ (hC.clusterSize_cast_pos k)]
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum h

end ClusterAverages
end ChronologicalClustering

/-! ### Aggregated MILP and MIQP GEP optimization formulations -/

section AggregatedGEP

/-- Decision variables $\boldsymbol{\hat{z}}$ of the aggregated GEP optimization formulations over
`G` generators, `N` storage units, and `K` representative time-period clusters. -/
@[ext] structure AggDecision (G N K : ℕ) where
  /-- Aggregated installed generator capacities $\boldsymbol{\hat{x}}^{\mathrm{p}}$. -/
  xP : Fin G → ℝ
  /-- Aggregated installed storage capacities $\boldsymbol{\hat{x}}^{\mathrm{s}}$. -/
  xS : Fin N → ℝ
  /-- Aggregated binary investment indicators $\boldsymbol{\hat{b}} \in \mathbb{R}^{G + N}$. -/
  b : Fin (G + N) → ℝ
  /-- Representative generator power dispatch $\boldsymbol{\hat{p}}_k \in \mathbb{R}^G$. -/
  p : Fin K → Fin G → ℝ
  /-- Representative storage state $\boldsymbol{\hat{s}}_k$ at $k \in \{0, \dots, K\}$. -/
  s : Fin (K + 1) → Fin N → ℝ
  /-- Representative storage charging power $\boldsymbol{\hat{p}}^{\mathrm{c}}_k$. -/
  pC : Fin K → Fin N → ℝ
  /-- Representative storage discharging power $\boldsymbol{\hat{p}}^{\mathrm{d}}_k$. -/
  pD : Fin K → Fin N → ℝ
  /-- Representative non-supplied demand $\hat{d}^{\mathrm{ns}}_k \in \mathbb{R}$. -/
  dNs : Fin K → ℝ

/-- Stacked installed capacity vector $\boldsymbol{\hat{x}}$. -/
def AggDecision.x {G N K : ℕ} (zHat : AggDecision G N K) : Fin (G + N) → ℝ :=
  concatCap zHat.xP zHat.xS
lemma AggDecision.x_def {G N K : ℕ} (zHat : AggDecision G N K) :
    zHat.x = concatCap zHat.xP zHat.xS := rfl
@[simp, grind =] lemma AggDecision.x_castAdd {G N K : ℕ} (zHat : AggDecision G N K) (g : Fin G) :
    zHat.x (Fin.castAdd N g) = zHat.xP g := concatCap_castAdd _ _ g
@[simp, grind =] lemma AggDecision.x_natAdd {G N K : ℕ} (zHat : AggDecision G N K) (n : Fin N) :
    zHat.x (Fin.natAdd G n) = zHat.xS n := concatCap_natAdd _ _ n

/-- Stacked storage power vector $\boldsymbol{\hat{p}}^{\mathrm{s}}_k$. -/
def AggDecision.pS {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K) : Fin (N + N) → ℝ :=
  concatStoPower (zHat.pC k) (zHat.pD k)
lemma AggDecision.pS_def {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K) :
    zHat.pS k = concatStoPower (zHat.pC k) (zHat.pD k) := rfl
@[simp, grind =] lemma AggDecision.pS_castAdd {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K)
    (n : Fin N) : zHat.pS k (Fin.castAdd N n) = zHat.pC k n := concatStoPower_castAdd _ _ n
@[grind =] lemma AggDecision.pS_natAdd {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K)
    (n : Fin N) : zHat.pS k (Fin.natAdd N n) = zHat.pD k n := concatStoPower_natAdd _ _ n
@[simp, grind =] lemma AggDecision.pS_addNat {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K)
    (n : Fin N) : zHat.pS k (Fin.addNat n N) = zHat.pD k n := concatStoPower_addNat _ _ n

/-- Stacked aggregated operational vector $\boldsymbol{\hat{z}}^{\mathrm{op}}_k$. -/
def AggDecision.zOp {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K) :
    Fin (G + 3 * N + 1) → ℝ :=
  opVec (zHat.p k) (zHat.dNs k) (zHat.s k.castSucc) (zHat.pC k) (zHat.pD k)
lemma AggDecision.zOp_def {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K) :
    zHat.zOp k = opVec (zHat.p k) (zHat.dNs k) (zHat.s k.castSucc) (zHat.pC k) (zHat.pD k) := rfl
@[simp, grind =] lemma AggDecision.zOp_opStoIdx {G N K : ℕ} (zHat : AggDecision G N K) (k : Fin K)
    (n : Fin N) : zHat.zOp k (opStoIdx G N n) = zHat.s k.castSucc n := opVec_opStoIdx _ _ _ _ _ n

section AggMapAndObjectives
variable {G N T K R : ℕ}

/-- Variable aggregation map deriving $\boldsymbol{\hat{z}}$ from $\boldsymbol{z}$ under `hC`. -/
noncomputable def aggregateDecision (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) : AggDecision G N K :=
  { xP := z.xP, xS := z.xS, b := z.b, p := clusterAvg clusters z.p,
    s := aggregateState clusters hC z.s, pC := clusterAvg clusters z.pC,
    pD := clusterAvg clusters z.pD, dNs := clusterAvg clusters z.dNs }
lemma aggregateDecision_def (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    aggregateDecision clusters hC z =
      { xP := z.xP, xS := z.xS, b := z.b, p := clusterAvg clusters z.p,
        s := aggregateState clusters hC z.s, pC := clusterAvg clusters z.pC,
        pD := clusterAvg clusters z.pD, dNs := clusterAvg clusters z.dNs } := rfl
@[simp, grind =] lemma aggregateDecision_xP (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).xP = z.xP := rfl
@[simp, grind =] lemma aggregateDecision_xS (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).xS = z.xS := rfl
@[simp, grind =] lemma aggregateDecision_x (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).x = z.x := rfl
@[simp, grind =] lemma aggregateDecision_b (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).b = z.b := rfl
@[simp, grind =] lemma aggregateDecision_p (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).p = clusterAvg clusters z.p := rfl
@[simp, grind =] lemma aggregateDecision_s (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).s = aggregateState clusters hC z.s := rfl
@[simp, grind =] lemma aggregateDecision_pC (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).pC = clusterAvg clusters z.pC := rfl
@[simp, grind =] lemma aggregateDecision_pD (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).pD = clusterAvg clusters z.pD := rfl
@[simp, grind =] lemma aggregateDecision_dNs (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateDecision clusters hC z).dNs = clusterAvg clusters z.dNs := rfl
@[simp, grind =] lemma aggregateDecision_pS (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) (k : Fin K) :
    (aggregateDecision clusters hC z).pS k = clusterAvg clusters z.pS k := by
  ext i; refine Fin.addCases (fun n ↦ ?_) (fun n ↦ ?_) i <;> simp

/-- When `IsStateIndependentMatrix A` holds, `A.mulVec` on the aggregated operational vector equals
the cluster average of `A.mulVec (z.zOp t)`. -/
theorem IsStateIndependentMatrix.mulVec_aggZOp
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (clusters : Fin K → Finset (Fin T)) (hC : IsChronologicalClustering clusters)
    (z : FullDecision G N T) (k : Fin K) :
    A.mulVec ((aggregateDecision clusters hC z).zOp k) =
      clusterAvg clusters (fun t ↦ A.mulVec (z.zOp t)) k := by
  have hSwap := (isStateIndependentMatrix_iff_mulVec_opVec_eq A).mp hA
    (clusterAvg clusters z.p k) (clusterAvg clusters z.dNs k)
    ((aggregateState clusters hC z.s) k.castSucc)
    (clusterAvg clusters (fun t ↦ z.s t.castSucc) k)
    (clusterAvg clusters z.pC k) (clusterAvg clusters z.pD k)
  have hOpAvg : opVec (clusterAvg clusters z.p k) (clusterAvg clusters z.dNs k)
      (clusterAvg clusters (fun t ↦ z.s t.castSucc) k)
      (clusterAvg clusters z.pC k) (clusterAvg clusters z.pD k) = clusterAvg clusters z.zOp k := by
    simp only [clusterAvg_apply, FullDecision.zOp_def]; rw [← opVec_sum, ← opVec_smul]; rfl
  rw [AggDecision.zOp_def, aggregateDecision_p, aggregateDecision_dNs, aggregateDecision_s,
    aggregateDecision_pC, aggregateDecision_pD, hSwap, hOpAvg, mulVec_clusterAvg]

/-- Continuous constraints of the aggregated GEP formulations over `K` representative clusters. -/
structure IsAggContinuousFeasible (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) : Prop where
  /-- Non-negativity of installed generator capacities $\boldsymbol{\hat{x}}^{\mathrm{p}} \ge 0$. -/
  xP_nonneg : 0 ≤ zHat.xP
  /-- Non-negativity of installed storage capacities $\boldsymbol{\hat{x}}^{\mathrm{s}} \ge 0$. -/
  xS_nonneg : 0 ≤ zHat.xS
  /-- Non-negativity of investment indicator variables $\boldsymbol{\hat{b}} \ge 0$. -/
  b_nonneg : 0 ≤ zHat.b
  /-- Non-negativity of representative charging power $\boldsymbol{\hat{p}}^{\mathrm{c}}_k \ge 0$.
  -/
  pC_nonneg : ∀ k : Fin K, 0 ≤ zHat.pC k
  /-- Non-negativity of representative discharging power $\boldsymbol{\hat{p}}^{\mathrm{d}}_k \ge
  0$. -/
  pD_nonneg : ∀ k : Fin K, 0 ≤ zHat.pD k
  /-- Non-negativity of representative non-supplied demand $\hat{d}^{\mathrm{ns}}_k \ge 0$. -/
  dNs_nonneg : ∀ k : Fin K, 0 ≤ zHat.dNs k
  /-- Cluster energy balance. -/
  power_balance : ∀ k : Fin K,
    (∑ g : Fin G, zHat.p k g) * P.delta +
      (∑ n : Fin N, (zHat.pD k n - zHat.pC k n)) * P.delta + zHat.dNs k =
      clusterAvg clusters P.demand k
  /-- Aggregated inter-cluster storage dynamics. -/
  storage_state : ∀ k : Fin K,
    zHat.s k.succ = zHat.s k.castSucc +
      ((clusterSize clusters k : ℝ) * P.delta) • (P.etaC * zHat.pC k - P.etaD * zHat.pD k)
  /-- Initial storage state $\boldsymbol{\hat{s}}_0 = \boldsymbol{S}^0$. -/
  storage_init : zHat.s 0 = P.sInit
  /-- Storage charging and discharging power bounds. -/
  storage_power_limits : ∀ k : Fin K, P.pSLower ≤ zHat.pS k ∧ zHat.pS k ≤ P.pSUpper
  /-- Storage energy capacity bounds $0 \le \boldsymbol{\hat{s}}_k \le
  \boldsymbol{\hat{x}}^{\mathrm{s}} \Delta$. -/
  storage_limits : ∀ k : Fin (K + 1), 0 ≤ zHat.s k ∧ zHat.s k ≤ P.delta • zHat.xS
  /-- Generator dispatch bounds against cluster-averaged availability factors. -/
  gen_limits : ∀ k : Fin K,
    0 ≤ zHat.p k ∧ zHat.p k ≤ zHat.xP * clusterAvg clusters P.capFactor k
  /-- Investment capacity bounds $\boldsymbol{\hat{b}} \circ \underline{\boldsymbol{X}} \le
  \boldsymbol{\hat{x}} \le \boldsymbol{\hat{b}} \circ \overline{\boldsymbol{X}}$. -/
  inv_limits : zHat.b * P.xLower ≤ zHat.x ∧ zHat.x ≤ zHat.b * P.xUpper

/-- Aggregated MILP and MIQP feasibility with binary $\boldsymbol{\hat{b}} \in \{0, 1\}^{G + N}$. -/
def IsAggFeasible (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) : Prop :=
  IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsBinaryVec zHat.b
lemma isAggFeasible_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) :
    IsAggFeasible P clusters zHat =
      (IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsBinaryVec zHat.b) := rfl
@[simp, grind =] lemma isAggFeasible_iff {P : GEPProgram G N T} {clusters : Fin K → Finset (Fin T)}
    {zHat : AggDecision G N K} :
    IsAggFeasible P clusters zHat ↔
      IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsBinaryVec zHat.b := Iff.rfl

/-- Unit-interval relaxation feasibility of the aggregated GEP formulations. -/
def IsAggLPRelaxFeasible (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) : Prop :=
  IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsUnitIntervalVec zHat.b
lemma isAggLPRelaxFeasible_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) :
    IsAggLPRelaxFeasible P clusters zHat =
      (IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsUnitIntervalVec zHat.b) := rfl
@[simp, grind =] lemma isAggLPRelaxFeasible_iff {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K} :
    IsAggLPRelaxFeasible P clusters zHat ↔
      IsAggContinuousFeasible P clusters zHat ∧ Optimization.IsUnitIntervalVec zHat.b := Iff.rfl

/-- Feasible set of the aggregated MILP and MIQP GEP formulations. -/
def aggFeasibleSet (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    Set (AggDecision G N K) := {zHat | IsAggFeasible P clusters zHat}
lemma aggFeasibleSet_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    aggFeasibleSet P clusters = {zHat | IsAggFeasible P clusters zHat} := rfl
@[simp, grind =] lemma mem_aggFeasibleSet_iff {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K} :
    zHat ∈ aggFeasibleSet P clusters ↔ IsAggFeasible P clusters zHat := Iff.rfl

/-- Feasible set of the unit-interval relaxation of the aggregated GEP formulations. -/
def aggLPRelaxFeasibleSet (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    Set (AggDecision G N K) := {zHat | IsAggLPRelaxFeasible P clusters zHat}
lemma aggLPRelaxFeasibleSet_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    aggLPRelaxFeasibleSet P clusters = {zHat | IsAggLPRelaxFeasible P clusters zHat} := rfl
@[simp, grind =] lemma mem_aggLPRelaxFeasibleSet_iff {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {zHat : AggDecision G N K} :
    zHat ∈ aggLPRelaxFeasibleSet P clusters ↔ IsAggLPRelaxFeasible P clusters zHat := Iff.rfl

/-- Aggregated MILP objective functional $\hat{J}(\boldsymbol{\hat{z}})$. -/
def aggMILPObj (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) : ℝ :=
  dotProduct P.cInv zHat.x +
    ∑ k : Fin K,
      (clusterSize clusters k : ℝ) * (dotProduct P.cP (zHat.p k) * P.delta + P.cNs * zHat.dNs k)
lemma aggMILPObj_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) :
    aggMILPObj P clusters zHat = dotProduct P.cInv zHat.x +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        (dotProduct P.cP (zHat.p k) * P.delta + P.cNs * zHat.dNs k) := rfl
@[simp, grind =] lemma aggMILPObj_apply (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (zHat : AggDecision G N K) :
    aggMILPObj P clusters zHat = dotProduct P.cInv zHat.x +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        (dotProduct P.cP (zHat.p k) * P.delta + P.cNs * zHat.dNs k) := rfl

/-- Aggregated MIQP objective functional $\hat{\bar{J}}(\boldsymbol{\hat{z}})$. -/
noncomputable def aggMIQPObj (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (zHat : AggDecision G N K) : ℝ :=
  aggMILPObj P clusters zHat +
    ∑ k : Fin K, (clusterSize clusters k : ℝ) *
      ‖(WithLp.toLp 2 (A.mulVec (zHat.zOp k) - clusterAvg clusters zRef k) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma aggMIQPObj_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (zHat : AggDecision G N K) :
    aggMIQPObj P clusters A zRef zHat = aggMILPObj P clusters zHat +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (zHat.zOp k) - clusterAvg clusters zRef k) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma aggMIQPObj_apply (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (zHat : AggDecision G N K) :
    aggMIQPObj P clusters A zRef zHat = aggMILPObj P clusters zHat +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (zHat.zOp k) - clusterAvg clusters zRef k) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

end AggMapAndObjectives

/-- Augmented aggregated decision pairing `base : AggDecision G N K` with an explicit cluster-mean
storage state variable `sAvg : Fin K → Fin N → ℝ` used in the operational regularization vector. -/
@[ext] structure AggAvgStateDecision (G N K : ℕ) where
  /-- Underlying aggregated GEP decision variables. -/
  base : AggDecision G N K
  /-- Cluster-mean storage state vector $\boldsymbol{\hat{s}}^{\mathrm{avg}}_k \in \mathbb{R}^N$. -/
  sAvg : Fin K → Fin N → ℝ

/-- Operational vector of `w : AggAvgStateDecision G N K` formed using `w.sAvg k`. -/
def AggAvgStateDecision.zOpAvg {G N K : ℕ} (w : AggAvgStateDecision G N K) (k : Fin K) :
    Fin (G + 3 * N + 1) → ℝ :=
  opVec (w.base.p k) (w.base.dNs k) (w.sAvg k) (w.base.pC k) (w.base.pD k)
lemma AggAvgStateDecision.zOpAvg_def {G N K : ℕ} (w : AggAvgStateDecision G N K) (k : Fin K) :
    w.zOpAvg k = opVec (w.base.p k) (w.base.dNs k) (w.sAvg k) (w.base.pC k) (w.base.pD k) := rfl

section AggAvgStateAPI
variable {G N T K R : ℕ}

/-- Feasibility of `w : AggAvgStateDecision G N K` with $0 \le \boldsymbol{\hat{s}}^{\mathrm{avg}}_k
\le \boldsymbol{\hat{x}}^{\mathrm{s}} \Delta$. -/
def IsAggAvgStateFeasible (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (w : AggAvgStateDecision G N K) : Prop :=
  IsAggFeasible P clusters w.base ∧ ∀ k : Fin K, 0 ≤ w.sAvg k ∧ w.sAvg k ≤ P.delta • w.base.xS
lemma isAggAvgStateFeasible_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (w : AggAvgStateDecision G N K) :
    IsAggAvgStateFeasible P clusters w =
      (IsAggFeasible P clusters w.base ∧
        ∀ k : Fin K, 0 ≤ w.sAvg k ∧ w.sAvg k ≤ P.delta • w.base.xS) := rfl
@[simp, grind =] lemma isAggAvgStateFeasible_iff {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {w : AggAvgStateDecision G N K} :
    IsAggAvgStateFeasible P clusters w ↔
      IsAggFeasible P clusters w.base ∧
        ∀ k : Fin K, 0 ≤ w.sAvg k ∧ w.sAvg k ≤ P.delta • w.base.xS := Iff.rfl

/-- Feasible set of the cluster-average-state aggregated MIQP formulation. -/
def aggAvgStateFeasibleSet (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    Set (AggAvgStateDecision G N K) := {w | IsAggAvgStateFeasible P clusters w}
lemma aggAvgStateFeasibleSet_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T)) :
    aggAvgStateFeasibleSet P clusters = {w | IsAggAvgStateFeasible P clusters w} := rfl
@[simp, grind =] lemma mem_aggAvgStateFeasibleSet_iff {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} {w : AggAvgStateDecision G N K} :
    w ∈ aggAvgStateFeasibleSet P clusters ↔ IsAggAvgStateFeasible P clusters w := Iff.rfl

/-- Aggregated MIQP objective functional evaluated with `w.sAvg` in `w.zOpAvg`. -/
noncomputable def aggAvgStateMIQPObj (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (w : AggAvgStateDecision G N K) : ℝ :=
  aggMILPObj P clusters w.base +
    ∑ k : Fin K, (clusterSize clusters k : ℝ) *
      ‖(WithLp.toLp 2 (A.mulVec (w.zOpAvg k) - clusterAvg clusters zRef k) :
        EuclideanSpace ℝ (Fin R))‖ ^ 2
lemma aggAvgStateMIQPObj_def (P : GEPProgram G N T) (clusters : Fin K → Finset (Fin T))
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (w : AggAvgStateDecision G N K) :
    aggAvgStateMIQPObj P clusters A zRef w = aggMILPObj P clusters w.base +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (w.zOpAvg k) - clusterAvg clusters zRef k) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl
@[simp, grind =] lemma aggAvgStateMIQPObj_apply (P : GEPProgram G N T)
    (clusters : Fin K → Finset (Fin T)) (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
    (zRef : Fin T → Fin R → ℝ) (w : AggAvgStateDecision G N K) :
    aggAvgStateMIQPObj P clusters A zRef w = aggMILPObj P clusters w.base +
      ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec (w.zOpAvg k) - clusterAvg clusters zRef k) :
          EuclideanSpace ℝ (Fin R))‖ ^ 2 := rfl

/-- Aggregation map into `AggAvgStateDecision` setting `sAvg` to the cluster mean of `z.s`. -/
noncomputable def aggregateAvgStateDecision (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    AggAvgStateDecision G N K :=
  { base := aggregateDecision clusters hC z, sAvg := clusterAvg clusters (fun t ↦ z.s t.castSucc) }
lemma aggregateAvgStateDecision_def (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    aggregateAvgStateDecision clusters hC z =
      { base := aggregateDecision clusters hC z
        sAvg := clusterAvg clusters (fun t ↦ z.s t.castSucc) } := rfl
@[simp, grind =] lemma aggregateAvgStateDecision_base (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateAvgStateDecision clusters hC z).base = aggregateDecision clusters hC z := rfl
@[simp, grind =] lemma aggregateAvgStateDecision_sAvg (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    (aggregateAvgStateDecision clusters hC z).sAvg =
      clusterAvg clusters (fun t ↦ z.s t.castSucc) := rfl

/-- Exact cluster-average identity for the operational vector of `aggregateAvgStateDecision`. -/
@[simp, grind =] theorem aggregateAvgStateDecision_zOpAvg (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) (k : Fin K) :
    (aggregateAvgStateDecision clusters hC z).zOpAvg k = clusterAvg clusters z.zOp k := by
  simp only [AggAvgStateDecision.zOpAvg_def, aggregateAvgStateDecision_base,
    aggregateAvgStateDecision_sAvg, aggregateDecision_p, aggregateDecision_dNs,
    aggregateDecision_pC, aggregateDecision_pD, clusterAvg_apply, FullDecision.zOp_def]
  rw [← opVec_sum, ← opVec_smul]; rfl

end AggAvgStateAPI
end AggregatedGEP

end Papers.arxiv_2510_09357
