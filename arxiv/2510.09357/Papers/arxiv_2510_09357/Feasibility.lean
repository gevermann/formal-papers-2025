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

public import Papers.arxiv_2510_09357.Aggregation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Aggregated Feasibility Preservation, Chronology Sharpness, and Benchmark Inhabitation

Formalizes feasibility preservation from the full-scale MILP and MIQP Generation Expansion Planning
(GEP) models to their time-series-aggregated counterparts under chronological clustering, sharpness
of the chronological ordering condition, and non-degenerate multi-technology benchmark inhabitation
under standard Lean axioms:

1. **Weighted aggregation identities**: `weighted_power_balance` and `weighted_milp_obj_term`
   shared across full-to-aggregated and fine-to-coarse hierarchical aggregation proofs.
2. **Aggregated feasibility preservation**: `isAggContinuousFeasible_aggregateDecision`,
   `isAggFeasible_aggregateDecision`, `isAggLPRelaxFeasible_aggregateDecision`, and
   `isAggAvgStateFeasible_aggregateAvgStateDecision`, together with explicit cluster-summed
   identities matching each step of the source feasibility proof.
3. **Sharpness of temporal chronology**: `aggregateDecisionNonempty` and
   `exists_nonChronological_not_isAggContinuousFeasible`, proving that dropping strict temporal
   ordering across clusters breaks aggregated storage dynamics on a strictly positive instance.
4. **Non-degenerate multi-technology benchmark inhabitation**: `benchmarkProgram` (`G = 2`,
   `N = 1`, `T = 3`), `benchmarkClusters` (`K = 2`), `benchmarkFullDecision`, and
   `benchmarkAggDecision`, verifying joint satisfiability of all full-scale and aggregated GEP
   constraints and exact objective evaluations.

## Main declarations

- **Weighted helpers**: `weighted_power_balance`, `weighted_milp_obj_term`.
- **Feasibility preservation**: `cluster_sum_power_balance`, `cluster_storage_state_step`,
  `cluster_avg_storage_power_limits`, `cluster_min_storage_limits`, `cluster_sum_gen_limits`,
  `isAggContinuousFeasible_aggregateDecision`, `isAggFeasible_aggregateDecision`,
  `aggregateDecision_mem_aggFeasibleSet`, `isAggLPRelaxFeasible_aggregateDecision`,
  `aggregateDecision_mem_aggLPRelaxFeasibleSet`,
  `isAggAvgStateFeasible_aggregateAvgStateDecision`,
  `aggregateAvgStateDecision_mem_aggAvgStateFeasibleSet`.
- **Chronology sharpness**: `aggregateDecisionNonempty`,
  `aggregateDecisionNonempty_eq_aggregateDecision`,
  `exists_nonChronological_not_isAggContinuousFeasible`.
- **Benchmark inhabitation**: `benchmarkProgram`, `benchmarkClusters`, `benchmarkFullDecision`,
  `benchmarkAggDecision`, `isChronologicalClustering_benchmarkClusters`,
  `isFullFeasible_benchmarkFullDecision`, `isAggFeasible_benchmarkAggDecision`,
  `fullFeasibleSet_benchmark_nonempty`, `aggFeasibleSet_benchmark_nonempty`,
  `fullInvCost_benchmark`, `fullOpCost_benchmark`, `fullMILPObj_benchmark`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.4: `\label{subsec:properties_aggregated_models}`, and
`\label{lemma:feasible_aggregated_sol_proof5}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Shared weighted-aggregation identities -/

section WeightedHelpers

/-- Weighted linear combination of period energy-balance equations over a finite index set `S`. -/
theorem weighted_power_balance {α : Type*} {G N : ℕ} (S : Finset α)
    (w : α → ℝ) (W delta : ℝ)
    (p : α → Fin G → ℝ) (pC pD : α → Fin N → ℝ) (dNs dem : α → ℝ)
    (hBal : ∀ a ∈ S,
      (∑ g : Fin G, p a g) * delta + (∑ n : Fin N, (pD a n - pC a n)) * delta + dNs a = dem a) :
    (∑ g : Fin G, (1 / W) * ∑ a ∈ S, w a * p a g) * delta +
        (∑ n : Fin N, ((1 / W) * ∑ a ∈ S, w a * pD a n - (1 / W) * ∑ a ∈ S, w a * pC a n)) *
          delta + (1 / W) * ∑ a ∈ S, w a * dNs a =
      (1 / W) * ∑ a ∈ S, w a * dem a := by
  have hGen : (∑ g : Fin G, (1 / W) * ∑ a ∈ S, w a * p a g) * delta =
      (1 / W) * ∑ a ∈ S, w a * ((∑ g : Fin G, p a g) * delta) := by
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
    refine congrArg (fun x ↦ (1 / W) * x) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← Finset.mul_sum, mul_assoc]
  have hSto : (∑ n : Fin N,
        ((1 / W) * ∑ a ∈ S, w a * pD a n - (1 / W) * ∑ a ∈ S, w a * pC a n)) * delta =
      (1 / W) * ∑ a ∈ S, w a * ((∑ n : Fin N, (pD a n - pC a n)) * delta) := by
    have hSub : ∀ n : Fin N, (1 / W) * ∑ a ∈ S, w a * pD a n -
        (1 / W) * ∑ a ∈ S, w a * pC a n = (1 / W) * ∑ a ∈ S, w a * (pD a n - pC a n) := by
      intro n; simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    simp_rw [hSub]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, Finset.sum_mul]
    refine congrArg (fun x ↦ (1 / W) * x) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← Finset.mul_sum, mul_assoc]
  rw [hGen, hSto, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (fun x ↦ (1 / W) * x) (Finset.sum_congr rfl fun a ha ↦ ?_)
  rw [← mul_add, ← mul_add, hBal a ha]

/-- Exact cancellation of nonzero total weight `W` in a weighted operational-cost term. -/
theorem weighted_milp_obj_term {α : Type*} {G : ℕ} (S : Finset α) (w : α → ℝ)
    (W delta cNs : ℝ) (cP : Fin G → ℝ) (p : α → Fin G → ℝ) (dNs : α → ℝ)
    (hW : W ≠ 0) :
    W * (dotProduct cP ((1 / W) • ∑ a ∈ S, w a • p a) * delta +
        cNs * ((1 / W) * ∑ a ∈ S, w a * dNs a)) =
      ∑ a ∈ S, w a * (dotProduct cP (p a) * delta + cNs * dNs a) := by
  have hDot : dotProduct cP ((1 / W) • ∑ a ∈ S, w a • p a) =
      (1 / W) * ∑ a ∈ S, w a * dotProduct cP (p a) := by
    simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hIn : (∑ g : Fin G, cP g * ((1 / W) * ∑ a ∈ S, w a * p a g)) =
        (1 / W) * ∑ g : Fin G, ∑ a ∈ S, w a * (cP g * p a g) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [← mul_assoc, mul_comm (cP g), mul_assoc, Finset.mul_sum]
      refine congrArg (fun x ↦ (1 / W) * x) (Finset.sum_congr rfl fun a _ ↦ by ring)
    rw [hIn, Finset.sum_comm]
    refine congrArg (fun x ↦ (1 / W) * x) (Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum])
  rw [hDot]
  have hCancel : ∀ x : ℝ, W * ((1 / W) * x) = x := fun x ↦ by field_simp [hW]
  have hSplit :
      W * (((1 / W) * ∑ a ∈ S, w a * dotProduct cP (p a)) * delta +
          cNs * ((1 / W) * ∑ a ∈ S, w a * dNs a)) =
        W * ((1 / W) * ∑ a ∈ S, w a * (dotProduct cP (p a) * delta)) +
          W * ((1 / W) * ∑ a ∈ S, w a * (cNs * dNs a)) := by
    rw [mul_add]; congr 1
    · rw [mul_assoc (1 / W), Finset.sum_mul]
      refine congrArg (fun x ↦ W * ((1 / W) * x)) (Finset.sum_congr rfl fun a _ ↦ by ring)
    · rw [← mul_assoc cNs, mul_comm cNs (1 / W), mul_assoc (1 / W), Finset.mul_sum]
      refine congrArg (fun x ↦ W * ((1 / W) * x)) (Finset.sum_congr rfl fun a _ ↦ by ring)
  rw [hSplit, hCancel, hCancel, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

end WeightedHelpers

/-! ### Aggregated feasibility preservation and chronology sharpness -/

section AggregatedFeasibility

variable {G N T K : ℕ}

/-- Cluster-summed energy balance across cluster `k` for any continuous full-scale feasible `z`. -/
theorem cluster_sum_power_balance {P : GEPProgram G N T} (clusters : Fin K → Finset (Fin T))
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) (k : Fin K) :
    (∑ t ∈ clusters k,
      ((∑ g : Fin G, z.p t g) * P.delta +
        (∑ n : Fin N, (z.pD t n - z.pC t n)) * P.delta + z.dNs t)) =
      ∑ t ∈ clusters k, P.demand t :=
  Finset.sum_congr rfl fun t _ ↦ hz.power_balance t

/-- Telescoped storage-state transition across cluster `k` under chronological clustering. -/
theorem cluster_storage_state_step {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) (k : Fin K) :
    z.s (clusterEnd hC k) =
      z.s (clusterMin hC k).castSucc +
        (∑ t ∈ clusters k, (P.etaC * z.pC t)) * (fun _ ↦ P.delta) -
        (∑ t ∈ clusters k, (P.etaD * z.pD t)) * (fun _ ↦ P.delta) := by
  have hTel := sum_sub_succ_cluster hC z.s k
  ext n
  have hStep : ∀ t : Fin T, (z.s t.succ - z.s t.castSucc) n =
      P.etaC n * z.pC t n * P.delta - P.etaD n * z.pD t n * P.delta := fun t ↦ by
    have ht := congrFun (hz.storage_state t) n
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at ht ⊢
    linarith
  have hTelN := congrFun hTel n
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hStep] at hTelN ⊢
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hTelN
  linarith

/-- Cluster-averaged storage charging and discharging power bounds across cluster `k`. -/
theorem cluster_avg_storage_power_limits {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) (k : Fin K) :
    P.pSLower ≤ clusterAvg clusters z.pS k ∧ clusterAvg clusters z.pS k ≤ P.pSUpper := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [clusterAvg_pi_apply]
    exact le_clusterAvg_of_le hC k fun t _ ↦ (hz.storage_power_limits t).1 i
  · rw [clusterAvg_pi_apply]
    exact clusterAvg_le_of_le hC k fun t _ ↦ (hz.storage_power_limits t).2 i

/-- Cluster-initial storage energy capacity bounds $0 \le \boldsymbol{s}_{\min(\boldsymbol{T}_k)}
\le \boldsymbol{x}^{\mathrm{s}} \Delta$ for every cluster `k`. -/
theorem cluster_min_storage_limits {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) (k : Fin K) :
    0 ≤ z.s (clusterMin hC k).castSucc ∧ z.s (clusterMin hC k).castSucc ≤ P.delta • z.xS :=
  hz.storage_limits (clusterMin hC k).castSucc

/-- Cluster-summed generator dispatch bounds across cluster `k`. -/
theorem cluster_sum_gen_limits {P : GEPProgram G N T} (clusters : Fin K → Finset (Fin T))
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) (k : Fin K) :
    0 ≤ ∑ t ∈ clusters k, z.p t ∧
      (∑ t ∈ clusters k, z.p t) ≤ ∑ t ∈ clusters k, (z.xP * P.capFactor t) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun t _ ↦ (hz.gen_limits t).1 g
  · simp only [Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_le_sum fun t _ ↦ by simpa [mul_comm] using (hz.gen_limits t).2 g

/-- Continuous full-scale GEP feasibility is preserved under variable aggregation along any
chronological clustering. -/
theorem isAggContinuousFeasible_aggregateDecision {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullContinuousFeasible P z) :
    IsAggContinuousFeasible P clusters (aggregateDecision clusters hC z) where
  xP_nonneg := hz.xP_nonneg
  xS_nonneg := hz.xS_nonneg
  b_nonneg := hz.b_nonneg
  pC_nonneg k n := by
    rw [aggregateDecision_pC, clusterAvg_pi_apply]
    exact le_clusterAvg_of_le hC k fun t _ ↦ hz.pC_nonneg t n
  pD_nonneg k n := by
    rw [aggregateDecision_pD, clusterAvg_pi_apply]
    exact le_clusterAvg_of_le hC k fun t _ ↦ hz.pD_nonneg t n
  dNs_nonneg k := by
    rw [aggregateDecision_dNs]
    exact le_clusterAvg_of_le hC k fun t _ ↦ hz.dNs_nonneg t
  power_balance k := by
    rw [aggregateDecision_p, aggregateDecision_pD, aggregateDecision_pC, aggregateDecision_dNs]
    simp only [clusterAvg_apply, smul_eq_mul]
    simpa [one_mul] using weighted_power_balance (clusters k) (fun _ ↦ 1)
      (clusterSize clusters k : ℝ) P.delta z.p z.pC z.pD z.dNs P.demand
      fun t _ ↦ hz.power_balance t
  storage_state k := by
    refine sub_eq_iff_eq_add'.mp ?_
    rw [aggregateDecision_s, aggregateDecision_pC, aggregateDecision_pD,
      aggregateState_succ_sub_castSucc]
    ext n
    have hStep : ∀ t : Fin T, (z.s t.succ - z.s t.castSucc) n =
        P.delta * (P.etaC n * z.pC t n - P.etaD n * z.pD t n) := fun t ↦ by
      have ht := congrFun (hz.storage_state t) n
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at ht ⊢
      linarith
    simp only [Finset.sum_apply, hStep, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
      clusterAvg_pi_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← clusterSize_mul_clusterAvg hC (fun t ↦ z.pC t n) k,
      ← clusterSize_mul_clusterAvg hC (fun t ↦ z.pD t n) k]
    ring
  storage_init := by rw [aggregateDecision_s, aggregateState_zero, hz.storage_init]
  storage_power_limits k := by
    rw [aggregateDecision_pS]
    exact cluster_avg_storage_power_limits hC hz k
  storage_limits k := by
    obtain ⟨t, ht⟩ := exists_eq_aggregateState clusters hC z.s k
    rw [aggregateDecision_s, aggregateDecision_xS, ht]; exact hz.storage_limits t
  gen_limits k := by
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · rw [aggregateDecision_p, clusterAvg_pi_apply]
      exact le_clusterAvg_of_le hC k fun t _ ↦ (hz.gen_limits t).1 g
    · rw [aggregateDecision_p, aggregateDecision_xP, Pi.mul_apply, clusterAvg_pi_apply,
        clusterAvg_pi_apply]
      have hUpper : ∀ t ∈ clusters k, z.p t g ≤ z.xP g * P.capFactor t g := fun t _ ↦ by
        simpa [mul_comm] using (hz.gen_limits t).2 g
      calc
        clusterAvg clusters (fun t ↦ z.p t g) k
            ≤ clusterAvg clusters (fun t ↦ z.xP g * P.capFactor t g) k := by
              simp only [clusterAvg_apply, smul_eq_mul, one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right (Finset.sum_le_sum hUpper)
                (hC.clusterSize_cast_pos k).le
        _ = z.xP g * clusterAvg clusters (fun t ↦ P.capFactor t g) k := by
              simp only [clusterAvg_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  inv_limits := by rw [aggregateDecision_b, aggregateDecision_x]; exact hz.inv_limits

/-- Full-scale MILP and MIQP feasibility is preserved by `aggregateDecision` under chronological
clustering. -/
theorem isAggFeasible_aggregateDecision {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullFeasible P z) :
    IsAggFeasible P clusters (aggregateDecision clusters hC z) :=
  (isAggFeasible_iff).mpr ⟨isAggContinuousFeasible_aggregateDecision hC hz.1, hz.2⟩

/-- Membership form: `aggregateDecision` maps `fullFeasibleSet P` into
`aggFeasibleSet P clusters`. -/
theorem aggregateDecision_mem_aggFeasibleSet {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P) :
    aggregateDecision clusters hC z ∈ aggFeasibleSet P clusters :=
  (mem_aggFeasibleSet_iff).mpr
    (isAggFeasible_aggregateDecision hC ((mem_fullFeasibleSet_iff).mp hz))

/-- Full-scale unit-interval LP/QP relaxation feasibility is preserved by `aggregateDecision`
under chronological clustering. -/
theorem isAggLPRelaxFeasible_aggregateDecision {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullLPRelaxFeasible P z) :
    IsAggLPRelaxFeasible P clusters (aggregateDecision clusters hC z) :=
  (isAggLPRelaxFeasible_iff).mpr ⟨isAggContinuousFeasible_aggregateDecision hC hz.1, hz.2⟩

/-- Membership form of aggregated LP/QP relaxation feasibility preservation. -/
theorem aggregateDecision_mem_aggLPRelaxFeasibleSet {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : z ∈ fullLPRelaxFeasibleSet P) :
    aggregateDecision clusters hC z ∈ aggLPRelaxFeasibleSet P clusters :=
  (mem_aggLPRelaxFeasibleSet_iff).mpr
    (isAggLPRelaxFeasible_aggregateDecision hC ((mem_fullLPRelaxFeasibleSet_iff).mp hz))

/-- Full-scale feasibility is preserved by `aggregateAvgStateDecision` under chronological
clustering, with cluster-mean storage states satisfying the capacity bounds. -/
theorem isAggAvgStateFeasible_aggregateAvgStateDecision {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : IsFullFeasible P z) :
    IsAggAvgStateFeasible P clusters (aggregateAvgStateDecision clusters hC z) := by
  rw [isAggAvgStateFeasible_iff, aggregateAvgStateDecision_base, aggregateAvgStateDecision_sAvg,
    aggregateDecision_xS]
  refine ⟨isAggFeasible_aggregateDecision hC hz, fun k ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · rw [clusterAvg_pi_apply]
    exact le_clusterAvg_of_le hC k fun t _ ↦ (hz.1.storage_limits t.castSucc).1 n
  · rw [clusterAvg_pi_apply]
    exact clusterAvg_le_of_le hC k fun t _ ↦ (hz.1.storage_limits t.castSucc).2 n

/-- Membership form of cluster-average-state aggregated feasibility preservation. -/
theorem aggregateAvgStateDecision_mem_aggAvgStateFeasibleSet {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P) :
    aggregateAvgStateDecision clusters hC z ∈ aggAvgStateFeasibleSet P clusters :=
  (mem_aggAvgStateFeasibleSet_iff).mpr
    (isAggAvgStateFeasible_aggregateAvgStateDecision hC ((mem_fullFeasibleSet_iff).mp hz))

/-! #### Sharpness of the chronological clustering condition -/

/-- Variable aggregation map defined for any family of nonempty clusters using each cluster's
minimum element, without assuming temporal chronology. -/
noncomputable def aggregateDecisionNonempty (clusters : Fin K → Finset (Fin T))
    (hNe : ∀ k : Fin K, (clusters k).Nonempty) (z : FullDecision G N T) : AggDecision G N K where
  xP := z.xP
  xS := z.xS
  b := z.b
  p := clusterAvg clusters z.p
  s k := if hk : k.1 < K then z.s ((clusters ⟨k.1, hk⟩).min' (hNe ⟨k.1, hk⟩)).castSucc
    else z.s (Fin.last T)
  pC := clusterAvg clusters z.pC
  pD := clusterAvg clusters z.pD
  dNs := clusterAvg clusters z.dNs

@[simp, grind =] lemma aggregateDecisionNonempty_s (clusters : Fin K → Finset (Fin T))
    (hNe : ∀ k : Fin K, (clusters k).Nonempty) (z : FullDecision G N T) (k : Fin (K + 1)) :
    (aggregateDecisionNonempty clusters hNe z).s k =
      if hk : k.1 < K then z.s ((clusters ⟨k.1, hk⟩).min' (hNe ⟨k.1, hk⟩)).castSucc
      else z.s (Fin.last T) := rfl

@[simp, grind =] lemma aggregateDecisionNonempty_pC (clusters : Fin K → Finset (Fin T))
    (hNe : ∀ k : Fin K, (clusters k).Nonempty) (z : FullDecision G N T) :
    (aggregateDecisionNonempty clusters hNe z).pC = clusterAvg clusters z.pC := rfl

@[simp, grind =] lemma aggregateDecisionNonempty_pD (clusters : Fin K → Finset (Fin T))
    (hNe : ∀ k : Fin K, (clusters k).Nonempty) (z : FullDecision G N T) :
    (aggregateDecisionNonempty clusters hNe z).pD = clusterAvg clusters z.pD := rfl

/-- When `clusters` is chronological, `aggregateDecisionNonempty` coincides with
`aggregateDecision`. -/
theorem aggregateDecisionNonempty_eq_aggregateDecision (clusters : Fin K → Finset (Fin T))
    (hC : IsChronologicalClustering clusters) (z : FullDecision G N T) :
    aggregateDecisionNonempty clusters hC.nonempty z = aggregateDecision clusters hC z := by
  ext <;> simp only [aggregateDecision_xP, aggregateDecision_xS, aggregateDecision_b,
    aggregateDecision_p, aggregateDecision_s, aggregateDecision_pC, aggregateDecision_pD,
    aggregateDecision_dNs]
  · rfl
  · rfl
  · rfl
  · rfl
  · next k n =>
    rw [aggregateDecisionNonempty_s, aggregateState_def]
    dsimp only
    split_ifs with hk
    · rw [clusterMin_def]
    · rfl
  · rfl
  · rfl
  · rfl

private def nonChronClusters : Fin 2 → Finset (Fin 3) :=
  ![({0, 2} : Finset (Fin 3)), ({1} : Finset (Fin 3))]

private lemma nonChronClusters_nonempty : ∀ k : Fin 2, (nonChronClusters k).Nonempty := by
  intro k; fin_cases k <;> simp [nonChronClusters]

private def nonChronProgram : GEPProgram 1 1 3 where
  cInv := ![1, 1]
  cP := ![1]
  cNs := 10
  delta := 1
  etaC := ![1]
  etaD := ![1]
  sInit := ![0]
  pCLower := ![0]
  pCUpper := ![1]
  pDLower := ![0]
  pDUpper := ![1]
  xLower := ![1, 1]
  xUpper := ![2, 2]
  demand := ![0, 0, 1]
  capFactor := ![![1], ![1], ![1]]

private def nonChronFullDecision : FullDecision 1 1 3 where
  xP := ![1]
  xS := ![2]
  b := ![1, 1]
  p := ![![1], ![0], ![0]]
  s := ![![0], ![1], ![1], ![0]]
  pC := ![![1], ![0], ![0]]
  pD := ![![0], ![0], ![1]]
  dNs := ![0, 0, 0]

/-- Sharpness of the chronological clustering condition: even for a valid nonempty disjoint
partition of `Fin 3` into `2` clusters (`T₀ = {0, 2}`, `T₁ = {1}`) and a strictly positive
full-scale feasible GEP instance, dropping temporal chronology can cause the aggregated storage
dynamics to fail. -/
theorem exists_nonChronological_not_isAggContinuousFeasible :
    ∃ (P : GEPProgram 1 1 3) (clusters : Fin 2 → Finset (Fin 3))
      (hNe : ∀ k : Fin 2, (clusters k).Nonempty) (z : FullDecision 1 1 3),
      (∀ t : Fin 3, ∃ k : Fin 2, t ∈ clusters k) ∧
      Disjoint (clusters 0) (clusters 1) ∧
      ¬ IsChronologicalClustering clusters ∧
      0 < P.delta ∧ (∀ i, 0 < P.cInv i) ∧ (∀ g, 0 < P.cP g) ∧ 0 < P.cNs ∧
      (∀ n, 0 < P.etaC n) ∧ (∀ n, 0 < P.etaD n) ∧
      IsFullFeasible P z ∧
      ¬ IsAggContinuousFeasible P clusters (aggregateDecisionNonempty clusters hNe z) := by
  refine ⟨nonChronProgram, nonChronClusters, nonChronClusters_nonempty, nonChronFullDecision,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
  · decide
  · intro hC
    have h := hC.chronological (k₁ := 0) (k₂ := 1) (by decide) (t₁ := 2) (by decide)
      (t₂ := 1) (by decide)
    exact absurd h (by decide)
  · norm_num [nonChronProgram]
  · intro i; fin_cases i <;> norm_num [nonChronProgram]
  · intro g; fin_cases g; norm_num [nonChronProgram]
  · norm_num [nonChronProgram]
  · intro n; fin_cases n; norm_num [nonChronProgram]
  · intro n; fin_cases n; norm_num [nonChronProgram]
  · rw [isFullFeasible_iff]
    refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
    constructor
    · intro g; fin_cases g; norm_num [nonChronFullDecision]
    · intro n; fin_cases n; norm_num [nonChronFullDecision]
    · intro i; fin_cases i <;> norm_num [nonChronFullDecision]
    · intro t n; fin_cases t <;> fin_cases n <;> norm_num [nonChronFullDecision]
    · intro t n; fin_cases t <;> fin_cases n <;> norm_num [nonChronFullDecision]
    · intro t; fin_cases t <;> norm_num [nonChronFullDecision]
    · intro t; fin_cases t <;> simp [nonChronProgram, nonChronFullDecision]
    · intro t; ext n; fin_cases n; fin_cases t <;> simp [nonChronProgram, nonChronFullDecision]
    · ext n; fin_cases n; simp [nonChronProgram, nonChronFullDecision]
    · intro t
      rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
        concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
      refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
        (fin_cases t <;> fin_cases n <;> norm_num [nonChronProgram, nonChronFullDecision])
    · intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
        (fin_cases t <;> fin_cases n <;> norm_num [nonChronProgram, nonChronFullDecision])
    · intro t; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
        (fin_cases t <;> fin_cases g <;> norm_num [nonChronProgram, nonChronFullDecision])
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
        norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
          nonChronProgram, nonChronFullDecision])
  · intro hAgg
    have hDyn := congrFun (hAgg.storage_state 0) 0
    simp only [aggregateDecisionNonempty_s, aggregateDecisionNonempty_pC,
      aggregateDecisionNonempty_pD, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
      clusterAvg_apply, clusterSize_apply, smul_eq_mul] at hDyn
    have hMin0 : (nonChronClusters 0).min' (nonChronClusters_nonempty 0) = 0 := by decide
    have hMin1 : (nonChronClusters 1).min' (nonChronClusters_nonempty 1) = 1 := by decide
    have hCard0 : (nonChronClusters 0).card = 2 := by decide
    have hSet0 : nonChronClusters 0 = ({0, 2} : Finset (Fin 3)) := rfl
    change nonChronFullDecision.s
        ((nonChronClusters 1).min' (nonChronClusters_nonempty 1)).castSucc 0 =
      nonChronFullDecision.s
        ((nonChronClusters 0).min' (nonChronClusters_nonempty 0)).castSucc 0 +
        ((nonChronClusters 0).card : ℝ) * nonChronProgram.delta *
          (nonChronProgram.etaC 0 *
              ((1 / ((nonChronClusters 0).card : ℝ)) *
                (∑ x ∈ nonChronClusters 0, nonChronFullDecision.pC x) 0) -
            nonChronProgram.etaD 0 *
              ((1 / ((nonChronClusters 0).card : ℝ)) *
                (∑ x ∈ nonChronClusters 0, nonChronFullDecision.pD x) 0)) at hDyn
    rw [hMin0, hMin1, hCard0, hSet0, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      at hDyn
    norm_num [nonChronProgram, nonChronFullDecision] at hDyn

end AggregatedFeasibility

/-! ### Non-degenerate multi-technology GEP benchmark inhabitation -/

section BenchmarkInhabitation

/-- Concrete multi-technology GEP program (`G = 2` thermal + wind generators, `N = 1` battery
storage system, `T = 3` periods) with strictly positive costs and storage efficiencies. -/
noncomputable def benchmarkProgram : GEPProgram 2 1 3 :=
  { cInv := ![40, 30, 35], cP := ![5, 1], cNs := 500, delta := 1, etaC := ![9 / 10],
    etaD := ![11 / 10], sInit := ![0], pCLower := ![0], pCUpper := ![10], pDLower := ![0],
    pDUpper := ![10], xLower := ![1, 1, 1], xUpper := ![20, 20, 20], demand := ![5, 5, 12],
    capFactor := ![![1, 1], ![1, 1 / 2], ![1, 0]] }

/-- Two-cluster chronological partition `T₀ = {0, 1}`, `T₁ = {2}` of `Fin 3`. -/
def benchmarkClusters : Fin 2 → Finset (Fin 3) :=
  ![({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))]

/-- `benchmarkClusters` is a valid chronological clustering of `Fin 3` into `2` clusters. -/
theorem isChronologicalClustering_benchmarkClusters :
    IsChronologicalClustering benchmarkClusters where
  nonempty k := by fin_cases k <;> simp [benchmarkClusters]
  cover t := by fin_cases t <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  chronological := by decide

/-- Feasible full-scale multi-technology GEP schedule on `benchmarkProgram`. -/
noncomputable def benchmarkFullDecision : FullDecision 2 1 3 :=
  { xP := ![10, 10], xS := ![10], b := ![1, 1, 1], p := ![![0, 10], ![2, 5], ![9, 0]],
    s := ![![0], ![9 / 2], ![63 / 10], ![3]], pC := ![![5], ![2], ![0]],
    pD := ![![0], ![0], ![3]], dNs := ![0, 0, 0] }

@[simp] lemma benchmarkFullDecision_xP_zero : benchmarkFullDecision.xP 0 = 10 := rfl
@[simp] lemma benchmarkFullDecision_xP_one : benchmarkFullDecision.xP 1 = 10 := rfl
@[simp] lemma benchmarkFullDecision_xS_zero : benchmarkFullDecision.xS 0 = 10 := rfl

/-- Exact investment cost evaluation `1050` on `benchmarkProgram` and `benchmarkFullDecision`. -/
theorem fullInvCost_benchmark :
    fullInvCost benchmarkProgram benchmarkFullDecision = 1050 := by
  rw [fullInvCost_apply, FullDecision.x_def, dotProduct_concatCap]
  simp [dotProduct, capGen_apply, capSto_apply, Fin.sum_univ_two, benchmarkProgram,
    benchmarkFullDecision]
  norm_num

/-- Exact operational cost evaluation `70` on `benchmarkProgram` and `benchmarkFullDecision`. -/
theorem fullOpCost_benchmark :
    fullOpCost benchmarkProgram benchmarkFullDecision = 70 := by
  rw [fullOpCost_apply, Fin.sum_univ_three]
  simp [dotProduct, Fin.sum_univ_two, benchmarkProgram, benchmarkFullDecision]
  norm_num

/-- Exact MILP objective evaluation `1120` on `benchmarkProgram` and `benchmarkFullDecision`. -/
theorem fullMILPObj_benchmark :
    fullMILPObj benchmarkProgram benchmarkFullDecision = 1120 := by
  rw [fullMILPObj_eq_invCost_add_opCost, fullInvCost_benchmark, fullOpCost_benchmark]
  norm_num

/-- Joint satisfiability of all full-scale GEP constraints on `benchmarkFullDecision`. -/
theorem isFullFeasible_benchmarkFullDecision :
    IsFullFeasible benchmarkProgram benchmarkFullDecision := by
  refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
  constructor
  · intro g; fin_cases g <;> norm_num [benchmarkFullDecision]
  · intro n; fin_cases n; norm_num [benchmarkFullDecision]
  · intro i; fin_cases i <;> norm_num [benchmarkFullDecision]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [benchmarkFullDecision]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [benchmarkFullDecision]
  · intro t; fin_cases t <;> norm_num [benchmarkFullDecision]
  · intro t
    fin_cases t <;> simp [Fin.sum_univ_two, benchmarkProgram, benchmarkFullDecision] <;> norm_num
  · intro t; ext n; fin_cases n
    fin_cases t <;> simp [benchmarkProgram, benchmarkFullDecision] <;> norm_num
  · ext n; fin_cases n; simp [benchmarkProgram, benchmarkFullDecision]
  · intro t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [benchmarkProgram, benchmarkFullDecision])
  · intro t
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [benchmarkProgram, benchmarkFullDecision])
  · intro t
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases g <;> norm_num [benchmarkProgram, benchmarkFullDecision])
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i <;>
        norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases, benchmarkProgram,
          benchmarkFullDecision])

/-- Concrete aggregated GEP schedule derived from `benchmarkFullDecision`. -/
noncomputable def benchmarkAggDecision : AggDecision 2 1 2 :=
  aggregateDecision benchmarkClusters isChronologicalClustering_benchmarkClusters
    benchmarkFullDecision

lemma benchmarkAggDecision_def :
    benchmarkAggDecision =
      aggregateDecision benchmarkClusters isChronologicalClustering_benchmarkClusters
        benchmarkFullDecision := rfl

/-- Joint satisfiability of all aggregated GEP constraints on `benchmarkAggDecision`. -/
theorem isAggFeasible_benchmarkAggDecision :
    IsAggFeasible benchmarkProgram benchmarkClusters benchmarkAggDecision :=
  isAggFeasible_aggregateDecision isChronologicalClustering_benchmarkClusters
    isFullFeasible_benchmarkFullDecision

/-- Nonemptiness of the full-scale feasible set on `benchmarkProgram`. -/
theorem fullFeasibleSet_benchmark_nonempty : (fullFeasibleSet benchmarkProgram).Nonempty :=
  ⟨benchmarkFullDecision, isFullFeasible_benchmarkFullDecision⟩

/-- Nonemptiness of the aggregated feasible set on `benchmarkProgram` and `benchmarkClusters`. -/
theorem aggFeasibleSet_benchmark_nonempty :
    (aggFeasibleSet benchmarkProgram benchmarkClusters).Nonempty :=
  ⟨benchmarkAggDecision, isAggFeasible_benchmarkAggDecision⟩

end BenchmarkInhabitation

end Papers.arxiv_2510_09357
