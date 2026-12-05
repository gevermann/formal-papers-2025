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

public import PaperLib.Optimization.Benders.Basic
public import Papers.arxiv_2510_09357.Feasibility

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Aggregated Lower Bounds, MIQP Storage-State Counterexample, and Sharp Repairs

Formalizes the lower-bound relationship between the aggregated and full-scale Generation Expansion
Planning (GEP) MILP and MIQP formulations under chronological clustering, under standard Lean
axioms:

1. **Exact MILP lower bound**: `aggMILPObj_aggregateDecision_eq`,
   `aggMILPObj_le_fullMILPObj_of_isMinOn`, `sInf_aggMILPObj_le_sInf_fullMILPObj`, and
   `aggMILPObj_min_le_fullMILPObj`, proving that $\hat{J}(\boldsymbol{\hat{z}}^\star) \le
   J(\boldsymbol{z}^\star)$ holds unconditionally for every chronological clustering.
2. **Repaired MIQP lower bounds**:
   - `aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix` (for the literal initial-state
     aggregated MIQP model when `IsStateIndependentMatrix A` holds), and
   - `aggAvgStateMIQPObj_min_le_fullMIQPObj` (for arbitrary penalty matrices `A` when the quadratic
     operational regularization evaluates at the cluster-mean storage state `sAvg`).
3. **Verified MIQP counterexample**: `miqpErratumProgram` (`G = 1`, `N = 1`, `T = 3`, `K = 2`) with
   strictly positive parameters (`miqpErratumProgram_pos`), global full-scale minimizer
   `miqpErratumFullMin` achieving `21 / 20`, global aggregated minimizer `miqpErratumAggMin`
   achieving `47 / 40`, and `miqpErratum_fullMIQPObj_lt_aggMIQPObj` proving
   $\bar{J}(\boldsymbol{\bar{z}}^\star) < \hat{\bar{J}}(\boldsymbol{\hat{\bar{z}}}^\star)$ under
   `storagePenaltyMatrix 1 1`.

## Main declarations

- **MILP lower bounds**: `aggMILPObj_aggregateDecision_eq`, `aggMILPObj_le_fullMILPObj_of_isMinOn`,
  `sInf_aggMILPObj_le_sInf_fullMILPObj`, `aggMILPObj_min_le_fullMILPObj`.
- **Repaired MIQP lower bounds**: `aggMIQPObj_aggregateDecision_le_of_isStateIndependentMatrix`,
  `aggMIQPObj_le_fullMIQPObj_of_isMinOn_of_isStateIndependentMatrix`,
  `sInf_aggMIQPObj_le_sInf_fullMIQPObj_of_isStateIndependentMatrix`,
  `aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix`,
  `aggAvgStateMIQPObj_aggregateAvgStateDecision_le`,
  `aggAvgStateMIQPObj_le_fullMIQPObj_of_isMinOn`, `sInf_aggAvgStateMIQPObj_le_sInf_fullMIQPObj`,
  `aggAvgStateMIQPObj_min_le_fullMIQPObj`.
- **MIQP discrepancy counterexample**: `miqpErratumProgram`, `miqpErratumClusters`,
  `miqpErratumZRef`, `miqpErratumProgram_pos`, `miqpErratumFullMin`, `miqpErratumAggMin`,
  `isFullFeasible_miqpErratumFullMin`, `fullMIQPObj_miqpErratumFullMin`,
  `isMinOn_miqpErratumFullMin`, `isAggFeasible_miqpErratumAggMin`, `aggMIQPObj_miqpErratumAggMin`,
  `isMinOn_miqpErratumAggMin`, `miqpErratum_fullMIQPObj_lt_aggMIQPObj`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.4: `\label{prop:aggregated_bound}`, and
`\label{prop:aggregated_bound_result_MIQP}`.

## Formalization Notes

Inequality `\label{prop:aggregated_bound_result_MIQP}`
($\hat{\bar{J}}(\boldsymbol{\hat{\bar{z}}}^\star) \le \bar{J}(\boldsymbol{\bar{z}}^\star)$) fails
in general for `\label{MIQP_aggregated_investment_model}` when $\mathbf{A}$ has nonzero columns on
the storage-state block (including `\label{storage_quadratic_penalty}`), as certified by
`miqpErratum_fullMIQPObj_lt_aggMIQPObj`. Both sharp repairs are proved above; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

section AggregatedLowerBounds

variable {G N T K R : ℕ}

/-! ### Exact MILP lower bound -/

/-- Exact preservation of the MILP objective functional under `aggregateDecision` for any
chronological clustering. -/
theorem aggMILPObj_aggregateDecision_eq (P : GEPProgram G N T)
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    (z : FullDecision G N T) :
    aggMILPObj P clusters (aggregateDecision clusters hC z) = fullMILPObj P z := by
  rw [aggMILPObj_apply, fullMILPObj_apply, aggregateDecision_x]
  congr 1
  have hTerm : ∀ k : Fin K,
      (clusterSize clusters k : ℝ) *
        (dotProduct P.cP ((aggregateDecision clusters hC z).p k) * P.delta +
          P.cNs * (aggregateDecision clusters hC z).dNs k) =
      ∑ t ∈ clusters k, (dotProduct P.cP (z.p t) * P.delta + P.cNs * z.dNs t) := fun k ↦ by
    rw [aggregateDecision_p, aggregateDecision_dNs, clusterAvg_apply, clusterAvg_apply,
      smul_eq_mul]
    simpa [one_mul] using weighted_milp_obj_term (clusters k) (fun _ ↦ 1)
      (clusterSize clusters k : ℝ) P.delta P.cNs P.cP z.p z.dNs
      (hC.clusterSize_cast_ne_zero k)
  simp_rw [hTerm]
  exact hC.sum_cluster_eq_sum _

/-- Any optimal solution of the aggregated MILP lower-bounds `fullMILPObj P z` for every
full-scale feasible decision `z`. -/
theorem aggMILPObj_le_fullMILPObj_of_isMinOn {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {zHatStar : AggDecision G N K}
    (hMinAgg : IsMinOn (aggMILPObj P clusters) (aggFeasibleSet P clusters) zHatStar)
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P) :
    aggMILPObj P clusters zHatStar ≤ fullMILPObj P z := by
  rw [← aggMILPObj_aggregateDecision_eq P hC z]
  exact hMinAgg (aggregateDecision_mem_aggFeasibleSet hC hz)

/-- Point-free `sInf` form of the aggregated MILP lower bound. -/
theorem sInf_aggMILPObj_le_sInf_fullMILPObj {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    (hNe : (fullFeasibleSet P).Nonempty)
    (hBdd : BddBelow (aggMILPObj P clusters '' aggFeasibleSet P clusters)) :
    sInf (aggMILPObj P clusters '' aggFeasibleSet P clusters) ≤
      sInf (fullMILPObj P '' fullFeasibleSet P) := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← aggMILPObj_aggregateDecision_eq P hC z]
  exact csInf_le hBdd ⟨aggregateDecision clusters hC z,
    aggregateDecision_mem_aggFeasibleSet hC hz, rfl⟩

/-- Aggregated MILP lower bound theorem: for any chronological clustering, optimal solutions
`zStar` and `zHatStar` of the full-scale and aggregated MILP models satisfy
$\hat{J}(\boldsymbol{\hat{z}}^\star) \le J(\boldsymbol{z}^\star)$, and coincide with the
respective optimal `sInf` values. -/
theorem aggMILPObj_min_le_fullMILPObj {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {zStar : FullDecision G N T} (hzStar : zStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)
    {zHatStar : AggDecision G N K} (hzHatStar : zHatStar ∈ aggFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggMILPObj P clusters) (aggFeasibleSet P clusters) zHatStar) :
    sInf (aggMILPObj P clusters '' aggFeasibleSet P clusters) = aggMILPObj P clusters zHatStar ∧
      sInf (fullMILPObj P '' fullFeasibleSet P) = fullMILPObj P zStar ∧
      aggMILPObj P clusters zHatStar ≤ fullMILPObj P zStar :=
  ⟨Optimization.sInf_eq_value_of_isMinOn hMinAgg hzHatStar,
    Optimization.sInf_eq_value_of_isMinOn hMinFull hzStar,
    aggMILPObj_le_fullMILPObj_of_isMinOn hC hMinAgg hzStar⟩

/-! ### Repaired MIQP lower bounds -/

/-- When `IsStateIndependentMatrix A` holds, the aggregated MIQP objective evaluated at
`aggregateDecision clusters hC z` never exceeds `fullMIQPObj P A zRef z`. -/
theorem aggMIQPObj_aggregateDecision_le_of_isStateIndependentMatrix (P : GEPProgram G N T)
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ) (z : FullDecision G N T) :
    aggMIQPObj P clusters A zRef (aggregateDecision clusters hC z) ≤ fullMIQPObj P A zRef z := by
  rw [aggMIQPObj_apply, fullMIQPObj_apply, aggMILPObj_aggregateDecision_eq P hC z]
  refine add_le_add_right ?_ _
  have hClusterLe : ∀ k : Fin K,
      (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec ((aggregateDecision clusters hC z).zOp k) -
          clusterAvg clusters zRef k) : EuclideanSpace ℝ (Fin R))‖ ^ 2 ≤
      ∑ t ∈ clusters k,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := by
    intro k
    rw [hA.mulVec_aggZOp clusters hC z k, ← clusterAvg_sub, clusterAvg_apply, clusterSize_apply]
    exact card_mul_norm_toLp_two_sq_avg_le (clusters k) (fun t ↦ A.mulVec (z.zOp t) - zRef t)
  calc
    ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec ((aggregateDecision clusters hC z).zOp k) -
          clusterAvg clusters zRef k) : EuclideanSpace ℝ (Fin R))‖ ^ 2
        ≤ ∑ k : Fin K, ∑ t ∈ clusters k,
            ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hClusterLe k
    _ = ∑ t : Fin T,
          ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 :=
        hC.sum_cluster_eq_sum _

/-- Pointwise MIQP lower bound under `IsStateIndependentMatrix A`. -/
theorem aggMIQPObj_le_fullMIQPObj_of_isMinOn_of_isStateIndependentMatrix {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    {zRef : Fin T → Fin R → ℝ} {zHatBarStar : AggDecision G N K}
    (hMinAgg : IsMinOn (aggMIQPObj P clusters A zRef) (aggFeasibleSet P clusters) zHatBarStar)
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P) :
    aggMIQPObj P clusters A zRef zHatBarStar ≤ fullMIQPObj P A zRef z :=
  le_trans (hMinAgg (aggregateDecision_mem_aggFeasibleSet hC hz))
    (aggMIQPObj_aggregateDecision_le_of_isStateIndependentMatrix P hC hA zRef z)

/-- Point-free `sInf` MIQP lower bound under `IsStateIndependentMatrix A`. -/
theorem sInf_aggMIQPObj_le_sInf_fullMIQPObj_of_isStateIndependentMatrix {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    (zRef : Fin T → Fin R → ℝ) (hNe : (fullFeasibleSet P).Nonempty)
    (hBdd : BddBelow (aggMIQPObj P clusters A zRef '' aggFeasibleSet P clusters)) :
    sInf (aggMIQPObj P clusters A zRef '' aggFeasibleSet P clusters) ≤
      sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact le_trans (csInf_le hBdd ⟨aggregateDecision clusters hC z,
      aggregateDecision_mem_aggFeasibleSet hC hz, rfl⟩)
    (aggMIQPObj_aggregateDecision_le_of_isStateIndependentMatrix P hC hA zRef z)

/-- Repaired aggregated MIQP lower bound theorem under `IsStateIndependentMatrix A`. -/
theorem aggMIQPObj_min_le_fullMIQPObj_of_isStateIndependentMatrix {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} (hA : IsStateIndependentMatrix A)
    {zRef : Fin T → Fin R → ℝ}
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    {zHatBarStar : AggDecision G N K}
    (hzHatBarStar : zHatBarStar ∈ aggFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggMIQPObj P clusters A zRef) (aggFeasibleSet P clusters) zHatBarStar) :
    sInf (aggMIQPObj P clusters A zRef '' aggFeasibleSet P clusters) =
        aggMIQPObj P clusters A zRef zHatBarStar ∧
      sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) = fullMIQPObj P A zRef zBarStar ∧
      aggMIQPObj P clusters A zRef zHatBarStar ≤ fullMIQPObj P A zRef zBarStar :=
  ⟨Optimization.sInf_eq_value_of_isMinOn hMinAgg hzHatBarStar,
    Optimization.sInf_eq_value_of_isMinOn hMinFull hzBarStar,
    aggMIQPObj_le_fullMIQPObj_of_isMinOn_of_isStateIndependentMatrix hC hA hMinAgg hzBarStar⟩

/-- Replacing the cluster-initial storage state by `sAvg` in the operational regularization vector
makes `aggAvgStateMIQPObj` underestimate `fullMIQPObj` at `aggregateAvgStateDecision clusters hC z`
for every penalty matrix `A`. -/
theorem aggAvgStateMIQPObj_aggregateAvgStateDecision_le (P : GEPProgram G N T)
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (z : FullDecision G N T) :
    aggAvgStateMIQPObj P clusters A zRef (aggregateAvgStateDecision clusters hC z) ≤
      fullMIQPObj P A zRef z := by
  rw [aggAvgStateMIQPObj_apply, fullMIQPObj_apply, aggregateAvgStateDecision_base,
    aggMILPObj_aggregateDecision_eq P hC z]
  refine add_le_add_right ?_ _
  have hClusterLe : ∀ k : Fin K,
      (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec ((aggregateAvgStateDecision clusters hC z).zOpAvg k) -
          clusterAvg clusters zRef k) : EuclideanSpace ℝ (Fin R))‖ ^ 2 ≤
      ∑ t ∈ clusters k,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 := by
    intro k
    rw [aggregateAvgStateDecision_zOpAvg, mulVec_clusterAvg, ← clusterAvg_sub, clusterAvg_apply,
      clusterSize_apply]
    exact card_mul_norm_toLp_two_sq_avg_le (clusters k) (fun t ↦ A.mulVec (z.zOp t) - zRef t)
  calc
    ∑ k : Fin K, (clusterSize clusters k : ℝ) *
        ‖(WithLp.toLp 2 (A.mulVec ((aggregateAvgStateDecision clusters hC z).zOpAvg k) -
          clusterAvg clusters zRef k) : EuclideanSpace ℝ (Fin R))‖ ^ 2
        ≤ ∑ k : Fin K, ∑ t ∈ clusters k,
            ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hClusterLe k
    _ = ∑ t : Fin T,
          ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin R))‖ ^ 2 :=
        hC.sum_cluster_eq_sum _

/-- Pointwise cluster-average-state MIQP lower bound for arbitrary `A`. -/
theorem aggAvgStateMIQPObj_le_fullMIQPObj_of_isMinOn {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {wStar : AggAvgStateDecision G N K}
    (hMinAgg : IsMinOn (aggAvgStateMIQPObj P clusters A zRef)
      (aggAvgStateFeasibleSet P clusters) wStar)
    {z : FullDecision G N T} (hz : z ∈ fullFeasibleSet P) :
    aggAvgStateMIQPObj P clusters A zRef wStar ≤ fullMIQPObj P A zRef z :=
  le_trans (hMinAgg (aggregateAvgStateDecision_mem_aggAvgStateFeasibleSet hC hz))
    (aggAvgStateMIQPObj_aggregateAvgStateDecision_le P hC A zRef z)

/-- Point-free `sInf` cluster-average-state MIQP lower bound for arbitrary `A`. -/
theorem sInf_aggAvgStateMIQPObj_le_sInf_fullMIQPObj {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ) (zRef : Fin T → Fin R → ℝ)
    (hNe : (fullFeasibleSet P).Nonempty)
    (hBdd : BddBelow (aggAvgStateMIQPObj P clusters A zRef '' aggAvgStateFeasibleSet P clusters)) :
    sInf (aggAvgStateMIQPObj P clusters A zRef '' aggAvgStateFeasibleSet P clusters) ≤
      sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) := by
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact le_trans (csInf_le hBdd ⟨aggregateAvgStateDecision clusters hC z,
      aggregateAvgStateDecision_mem_aggAvgStateFeasibleSet hC hz, rfl⟩)
    (aggAvgStateMIQPObj_aggregateAvgStateDecision_le P hC A zRef z)

/-- Repaired cluster-average-state MIQP lower bound theorem for arbitrary `A`. -/
theorem aggAvgStateMIQPObj_min_le_fullMIQPObj {P : GEPProgram G N T}
    {clusters : Fin K → Finset (Fin T)} (hC : IsChronologicalClustering clusters)
    {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ} {zRef : Fin T → Fin R → ℝ}
    {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
    (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)
    {wStar : AggAvgStateDecision G N K} (hwStar : wStar ∈ aggAvgStateFeasibleSet P clusters)
    (hMinAgg : IsMinOn (aggAvgStateMIQPObj P clusters A zRef)
      (aggAvgStateFeasibleSet P clusters) wStar) :
    sInf (aggAvgStateMIQPObj P clusters A zRef '' aggAvgStateFeasibleSet P clusters) =
        aggAvgStateMIQPObj P clusters A zRef wStar ∧
      sInf (fullMIQPObj P A zRef '' fullFeasibleSet P) = fullMIQPObj P A zRef zBarStar ∧
      aggAvgStateMIQPObj P clusters A zRef wStar ≤ fullMIQPObj P A zRef zBarStar :=
  ⟨Optimization.sInf_eq_value_of_isMinOn hMinAgg hwStar,
    Optimization.sInf_eq_value_of_isMinOn hMinFull hzBarStar,
    aggAvgStateMIQPObj_le_fullMIQPObj_of_isMinOn hC hMinAgg hzBarStar⟩

/-! ### Verified MIQP discrepancy counterexample -/

/-- Strictly positive GEP program (`G = 1`, `N = 1`, `T = 3`) demonstrating that the literal
initial-state aggregated MIQP optimal value can strictly exceed the full-scale MIQP optimum. -/
noncomputable def miqpErratumProgram : GEPProgram 1 1 3 where
  cInv := ![1, 1]
  cP := ![1 / 10]
  cNs := 100
  delta := 1
  etaC := ![1]
  etaD := ![1]
  sInit := ![0]
  pCLower := ![0]
  pCUpper := ![1 / 2]
  pDLower := ![0]
  pDUpper := ![1 / 2]
  xLower := ![1 / 2, 1 / 2]
  xUpper := ![1, 1]
  demand := ![0, 0, 1 / 2]
  capFactor := ![![1], ![1], ![0]]

/-- Chronological two-cluster partition `T₀ = {0, 1}`, `T₁ = {2}` for the MIQP counterexample. -/
def miqpErratumClusters : Fin 2 → Finset (Fin 3) :=
  ![({0, 1} : Finset (Fin 3)), ({2} : Finset (Fin 3))]

/-- Reference storage-state trajectory `[0, 1/2, 1/2]` for the MIQP counterexample. -/
noncomputable def miqpErratumZRef : Fin 3 → Fin 1 → ℝ := ![![0], ![1 / 2], ![1 / 2]]

/-- `miqpErratumClusters` satisfies `IsChronologicalClustering`. -/
theorem isChronologicalClustering_miqpErratumClusters :
    IsChronologicalClustering miqpErratumClusters where
  nonempty k := by fin_cases k <;> simp [miqpErratumClusters]
  cover t := by fin_cases t <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  chronological := by decide

/-- Verification that all standing positivity and bound assumptions hold on `miqpErratumProgram`. -/
theorem miqpErratumProgram_pos :
    (∀ i, 0 < miqpErratumProgram.cInv i) ∧ (∀ g, 0 < miqpErratumProgram.cP g) ∧
      0 < miqpErratumProgram.cNs ∧ 0 < miqpErratumProgram.delta ∧
      (∀ n, 0 < miqpErratumProgram.etaC n) ∧ (∀ n, 0 < miqpErratumProgram.etaD n) ∧
      (∀ n, 0 ≤ miqpErratumProgram.sInit n) ∧
      (∀ n, 0 ≤ miqpErratumProgram.pCLower n ∧
        miqpErratumProgram.pCLower n ≤ miqpErratumProgram.pCUpper n) ∧
      (∀ n, 0 ≤ miqpErratumProgram.pDLower n ∧
        miqpErratumProgram.pDLower n ≤ miqpErratumProgram.pDUpper n) ∧
      (∀ i, 0 < miqpErratumProgram.xLower i ∧
        miqpErratumProgram.xLower i ≤ miqpErratumProgram.xUpper i) ∧
      (∀ t, 0 ≤ miqpErratumProgram.demand t) ∧
      (∀ t g, 0 ≤ miqpErratumProgram.capFactor t g) := by
  refine ⟨fun i ↦ ?_, fun g ↦ ?_, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ ?_, fun n ↦ ?_, fun i ↦ ?_, fun t ↦ ?_, fun t g ↦ ?_⟩
  · fin_cases i <;> norm_num [miqpErratumProgram]
  · fin_cases g; norm_num [miqpErratumProgram]
  · norm_num [miqpErratumProgram]
  · norm_num [miqpErratumProgram]
  · fin_cases n; norm_num [miqpErratumProgram]
  · fin_cases n; norm_num [miqpErratumProgram]
  · fin_cases n; norm_num [miqpErratumProgram]
  · fin_cases n; norm_num [miqpErratumProgram]
  · fin_cases n; norm_num [miqpErratumProgram]
  · fin_cases i <;> norm_num [miqpErratumProgram]
  · fin_cases t <;> norm_num [miqpErratumProgram]
  · fin_cases t <;> fin_cases g <;> norm_num [miqpErratumProgram]

/-- Exact global minimizer of the full-scale MIQP model on `miqpErratumProgram`. -/
noncomputable def miqpErratumFullMin : FullDecision 1 1 3 where
  xP := ![1 / 2]
  xS := ![1 / 2]
  b := ![1, 1]
  p := ![![1 / 2], ![0], ![0]]
  s := ![![0], ![1 / 2], ![1 / 2], ![0]]
  pC := ![![1 / 2], ![0], ![0]]
  pD := ![![0], ![0], ![1 / 2]]
  dNs := ![0, 0, 0]

/-- `miqpErratumFullMin` belongs to `fullFeasibleSet miqpErratumProgram`. -/
theorem isFullFeasible_miqpErratumFullMin :
    miqpErratumFullMin ∈ fullFeasibleSet miqpErratumProgram := by
  rw [mem_fullFeasibleSet_iff, isFullFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
  constructor
  · intro g; fin_cases g; norm_num [miqpErratumFullMin]
  · intro n; fin_cases n; norm_num [miqpErratumFullMin]
  · intro i; fin_cases i <;> norm_num [miqpErratumFullMin]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [miqpErratumFullMin]
  · intro t n; fin_cases t <;> fin_cases n <;> norm_num [miqpErratumFullMin]
  · intro t; fin_cases t <;> norm_num [miqpErratumFullMin]
  · intro t; fin_cases t <;> simp [miqpErratumProgram, miqpErratumFullMin]
  · intro t; ext n; fin_cases n; fin_cases t <;> simp [miqpErratumProgram, miqpErratumFullMin]
  · ext n; fin_cases n; simp [miqpErratumProgram, miqpErratumFullMin]
  · intro t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [miqpErratumProgram, miqpErratumFullMin])
  · intro t; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases n <;> norm_num [miqpErratumProgram, miqpErratumFullMin])
  · intro t; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
      (fin_cases t <;> fin_cases g <;> norm_num [miqpErratumProgram, miqpErratumFullMin])
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
      norm_num [FullDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
        miqpErratumProgram, miqpErratumFullMin])

/-- Exact full-scale MILP objective value `21 / 20` at `miqpErratumFullMin`. -/
theorem fullMILPObj_miqpErratumFullMin :
    fullMILPObj miqpErratumProgram miqpErratumFullMin = 21 / 20 := by
  rw [fullMILPObj_apply]
  have hInv : dotProduct miqpErratumProgram.cInv miqpErratumFullMin.x = 1 := by
    simp [dotProduct, Fin.sum_univ_two, FullDecision.x_def, concatCap_def, Fin.append,
      Fin.addCases, miqpErratumProgram, miqpErratumFullMin]; norm_num
  have hOp : (∑ t : Fin 3,
      (dotProduct miqpErratumProgram.cP (miqpErratumFullMin.p t) * miqpErratumProgram.delta +
        miqpErratumProgram.cNs * miqpErratumFullMin.dNs t)) = 1 / 20 := by
    simp [Fin.sum_univ_three, dotProduct, miqpErratumProgram, miqpErratumFullMin]; norm_num
  rw [hInv, hOp]; norm_num

/-- Exact full-scale MIQP objective value `21 / 20` at `miqpErratumFullMin`. -/
theorem fullMIQPObj_miqpErratumFullMin :
    fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
      miqpErratumFullMin = 21 / 20 := by
  rw [fullMIQPObj_apply, storage_quadratic_penalty, fullMILPObj_miqpErratumFullMin]
  have hQuad : (∑ t : Fin 3,
      ‖(WithLp.toLp 2 (miqpErratumFullMin.s t.castSucc - miqpErratumZRef t) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2) = 0 := by
    simp [Fin.sum_univ_three, miqpErratumFullMin, miqpErratumZRef]
  rw [hQuad]; norm_num

/-- Global MILP optimality of `miqpErratumFullMin` on `fullFeasibleSet miqpErratumProgram`. -/
theorem isMinOn_miqpErratumFullMin_milp :
    IsMinOn (fullMILPObj miqpErratumProgram)
      (fullFeasibleSet miqpErratumProgram) miqpErratumFullMin := by
  intro z hz
  change fullMILPObj miqpErratumProgram miqpErratumFullMin ≤ fullMILPObj miqpErratumProgram z
  rw [fullMILPObj_miqpErratumFullMin]
  rw [mem_fullFeasibleSet_iff, isFullFeasible_iff] at hz
  rcases hz with ⟨hz1, hz2⟩
  rw [fullMILPObj_apply]
  have hx0 : z.x 0 = z.xP 0 := FullDecision.x_castAdd z 0
  have hx1 : z.x 1 = z.xS 0 := FullDecision.x_natAdd z 0
  have hInvEq : dotProduct miqpErratumProgram.cInv z.x = z.xP 0 + z.xS 0 := by
    simp [dotProduct, Fin.sum_univ_two, miqpErratumProgram, hx0, hx1]
  have hOpEq : (∑ t : Fin 3, (dotProduct miqpErratumProgram.cP (z.p t) *
      miqpErratumProgram.delta + miqpErratumProgram.cNs * z.dNs t)) =
      (1 / 10 : ℝ) * (z.p 0 0 + z.p 1 0 + z.p 2 0) +
        100 * (z.dNs 0 + z.dNs 1 + z.dNs 2) := by
    simp [Fin.sum_univ_three, dotProduct, miqpErratumProgram]; ring
  have hBal0 : z.p 0 0 + (z.pD 0 0 - z.pC 0 0) + z.dNs 0 = 0 := by
    simpa [miqpErratumProgram] using hz1.power_balance 0
  have hBal1 : z.p 1 0 + (z.pD 1 0 - z.pC 1 0) + z.dNs 1 = 0 := by
    simpa [miqpErratumProgram] using hz1.power_balance 1
  have hBal2 : z.p 2 0 + (z.pD 2 0 - z.pC 2 0) + z.dNs 2 = 1 / 2 := by
    simpa [miqpErratumProgram] using hz1.power_balance 2
  have hS0 : z.s 0 0 = 0 := by simpa [miqpErratumProgram] using congrFun hz1.storage_init 0
  have hS1 : z.s 1 0 = z.s 0 0 + (z.pC 0 0 - z.pD 0 0) := by
    simpa [miqpErratumProgram] using congrFun (hz1.storage_state 0) 0
  have hS2 : z.s 2 0 = z.s 1 0 + (z.pC 1 0 - z.pD 1 0) := by
    simpa [miqpErratumProgram] using congrFun (hz1.storage_state 1) 0
  have hS3 : z.s 3 0 = z.s 2 0 + (z.pC 2 0 - z.pD 2 0) := by
    simpa [miqpErratumProgram] using congrFun (hz1.storage_state 2) 0
  have hS2Ge : 0 ≤ z.s 2 0 := (hz1.storage_limits 2).1 0
  have hS2Le : z.s 2 0 ≤ z.xS 0 := by simpa [miqpErratumProgram] using (hz1.storage_limits 2).2 0
  have hS3Ge : 0 ≤ z.s 3 0 := (hz1.storage_limits 3).1 0
  have hS3Le : z.s 3 0 ≤ z.xS 0 := by simpa [miqpErratumProgram] using (hz1.storage_limits 3).2 0
  have hP0Ge : 0 ≤ z.p 0 0 := (hz1.gen_limits 0).1 0
  have hP1Ge : 0 ≤ z.p 1 0 := (hz1.gen_limits 1).1 0
  have hP2Ge : 0 ≤ z.p 2 0 := (hz1.gen_limits 2).1 0
  have hP2Le : z.p 2 0 ≤ 0 := by simpa [miqpErratumProgram] using (hz1.gen_limits 2).2 0
  have hD0Ge : 0 ≤ z.dNs 0 := hz1.dNs_nonneg 0
  have hD1Ge : 0 ≤ z.dNs 1 := hz1.dNs_nonneg 1
  have hD2Ge : 0 ≤ z.dNs 2 := hz1.dNs_nonneg 2
  have hInvLow0 : z.b 0 * (1 / 2) ≤ z.xP 0 := by
    have h : z.b 0 * miqpErratumProgram.xLower 0 ≤ z.x 0 := hz1.inv_limits.1 0
    rw [hx0] at h; simpa [miqpErratumProgram] using h
  have hInvLow1 : z.b 1 * (1 / 2) ≤ z.xS 0 := by
    have h : z.b 1 * miqpErratumProgram.xLower 1 ≤ z.x 1 := hz1.inv_limits.1 1
    rw [hx1] at h; simpa [miqpErratumProgram] using h
  have hInvUp1 : z.xS 0 ≤ z.b 1 * 1 := by
    have h : z.x 1 ≤ z.b 1 * miqpErratumProgram.xUpper 1 := hz1.inv_limits.2 1
    rw [hx1] at h; simpa [miqpErratumProgram] using h
  have hXPGe : 0 ≤ z.xP 0 := hz1.xP_nonneg 0
  have hXSGe : 0 ≤ z.xS 0 := hz1.xS_nonneg 0
  rw [hInvEq, hOpEq]
  rcases hz2 1 with hb1 | hb1
  · rw [hb1] at hInvUp1; linarith
  · rcases hz2 0 with hb0 | hb0
    · have hInvUp0 : z.xP 0 ≤ z.b 0 * 1 := by
        have h : z.x 0 ≤ z.b 0 * miqpErratumProgram.xUpper 0 := hz1.inv_limits.2 0
        rw [hx0] at h; simpa [miqpErratumProgram] using h
      have hP0Le : z.p 0 0 ≤ 1 * z.xP 0 := by
        simpa [miqpErratumProgram] using (hz1.gen_limits 0).2 0
      have hP1Le : z.p 1 0 ≤ 1 * z.xP 0 := by
        simpa [miqpErratumProgram] using (hz1.gen_limits 1).2 0
      rw [hb0] at hInvUp0; linarith
    · rw [hb0] at hInvLow0; rw [hb1] at hInvLow1; linarith

/-- Global optimality of `miqpErratumFullMin` on `fullFeasibleSet miqpErratumProgram`. -/
theorem isMinOn_miqpErratumFullMin :
    IsMinOn (fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef)
      (fullFeasibleSet miqpErratumProgram) miqpErratumFullMin := by
  intro z hz
  change fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
      miqpErratumFullMin ≤
    fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef z
  rw [fullMIQPObj_miqpErratumFullMin, fullMIQPObj_apply]
  have hMilp := isMinOn_miqpErratumFullMin_milp hz
  change fullMILPObj miqpErratumProgram miqpErratumFullMin ≤
    fullMILPObj miqpErratumProgram z at hMilp
  rw [fullMILPObj_miqpErratumFullMin] at hMilp
  have hQuadNonneg : 0 ≤ ∑ t : Fin 3,
      ‖(WithLp.toLp 2 ((storagePenaltyMatrix 1 1).mulVec (z.zOp t) - miqpErratumZRef t) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Exact global minimizer of the literal initial-state aggregated MIQP model on
`miqpErratumProgram` and `miqpErratumClusters`. -/
noncomputable def miqpErratumAggMin : AggDecision 1 1 2 where
  xP := ![1 / 2]
  xS := ![1 / 2]
  b := ![1, 1]
  p := ![![1 / 4], ![0]]
  s := ![![0], ![1 / 2], ![0]]
  pC := ![![1 / 4], ![0]]
  pD := ![![0], ![1 / 2]]
  dNs := ![0, 0]

private lemma miqpErratumClusters_size0 : clusterSize miqpErratumClusters 0 = 2 := by
  rw [clusterSize_apply]; decide

private lemma miqpErratumClusters_size1 : clusterSize miqpErratumClusters 1 = 1 := by
  rw [clusterSize_apply]; decide

private lemma miqpErratumClusters_avg0 (f : Fin 3 → ℝ) :
    clusterAvg miqpErratumClusters f 0 = (f 0 + f 1) / 2 := by
  rw [clusterAvg_apply, miqpErratumClusters_size0, smul_eq_mul]
  have hSet : miqpErratumClusters 0 = ({0, 1} : Finset (Fin 3)) := rfl
  rw [hSet, Finset.sum_pair (by decide)]; ring

private lemma miqpErratumClusters_avg1 (f : Fin 3 → ℝ) :
    clusterAvg miqpErratumClusters f 1 = f 2 := by
  rw [clusterAvg_apply, miqpErratumClusters_size1, smul_eq_mul]
  have hSet : miqpErratumClusters 1 = ({2} : Finset (Fin 3)) := by decide
  rw [hSet, Finset.sum_singleton]; norm_num

/-- `miqpErratumAggMin` belongs to `aggFeasibleSet miqpErratumProgram miqpErratumClusters`. -/
theorem isAggFeasible_miqpErratumAggMin :
    miqpErratumAggMin ∈ aggFeasibleSet miqpErratumProgram miqpErratumClusters := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
  constructor
  · intro g; fin_cases g; norm_num [miqpErratumAggMin]
  · intro n; fin_cases n; norm_num [miqpErratumAggMin]
  · intro i; fin_cases i <;> norm_num [miqpErratumAggMin]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [miqpErratumAggMin]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [miqpErratumAggMin]
  · intro k; fin_cases k <;> norm_num [miqpErratumAggMin]
  · intro k; fin_cases k
    · change (∑ g : Fin 1, miqpErratumAggMin.p 0 g) * miqpErratumProgram.delta +
          (∑ n : Fin 1, (miqpErratumAggMin.pD 0 n - miqpErratumAggMin.pC 0 n)) *
            miqpErratumProgram.delta + miqpErratumAggMin.dNs 0 =
        clusterAvg miqpErratumClusters miqpErratumProgram.demand 0
      rw [miqpErratumClusters_avg0]; simp [miqpErratumProgram, miqpErratumAggMin]
    · change (∑ g : Fin 1, miqpErratumAggMin.p 1 g) * miqpErratumProgram.delta +
          (∑ n : Fin 1, (miqpErratumAggMin.pD 1 n - miqpErratumAggMin.pC 1 n)) *
            miqpErratumProgram.delta + miqpErratumAggMin.dNs 1 =
        clusterAvg miqpErratumClusters miqpErratumProgram.demand 1
      rw [miqpErratumClusters_avg1]; simp [miqpErratumProgram, miqpErratumAggMin]
  · intro k; ext n; fin_cases n; fin_cases k
    · change miqpErratumAggMin.s 1 0 = miqpErratumAggMin.s 0 0 +
        (clusterSize miqpErratumClusters 0 : ℝ) * miqpErratumProgram.delta *
          (miqpErratumProgram.etaC 0 * miqpErratumAggMin.pC 0 0 -
            miqpErratumProgram.etaD 0 * miqpErratumAggMin.pD 0 0)
      rw [miqpErratumClusters_size0]; norm_num [miqpErratumProgram, miqpErratumAggMin]
    · change miqpErratumAggMin.s 2 0 = miqpErratumAggMin.s 1 0 +
        (clusterSize miqpErratumClusters 1 : ℝ) * miqpErratumProgram.delta *
          (miqpErratumProgram.etaC 0 * miqpErratumAggMin.pC 1 0 -
            miqpErratumProgram.etaD 0 * miqpErratumAggMin.pD 1 0)
      rw [miqpErratumClusters_size1]; norm_num [miqpErratumProgram, miqpErratumAggMin]
  · ext n; fin_cases n; simp [miqpErratumProgram, miqpErratumAggMin]
  · intro k
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, AggDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [miqpErratumProgram, miqpErratumAggMin])
  · intro k; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [miqpErratumProgram, miqpErratumAggMin])
  · intro k; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;> fin_cases g <;> fin_cases k
    · norm_num [miqpErratumAggMin]
    · norm_num [miqpErratumAggMin]
    · change miqpErratumAggMin.p 0 0 ≤ miqpErratumAggMin.xP 0 *
        clusterAvg miqpErratumClusters miqpErratumProgram.capFactor 0 0
      rw [clusterAvg_pi_apply, miqpErratumClusters_avg0]
      norm_num [miqpErratumProgram, miqpErratumAggMin]
    · change miqpErratumAggMin.p 1 0 ≤ miqpErratumAggMin.xP 0 *
        clusterAvg miqpErratumClusters miqpErratumProgram.capFactor 1 0
      rw [clusterAvg_pi_apply, miqpErratumClusters_avg1]
      norm_num [miqpErratumProgram, miqpErratumAggMin]
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
      norm_num [AggDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
        miqpErratumProgram, miqpErratumAggMin])

/-- The binary indicator vector of `miqpErratumAggMin` equals that of `miqpErratumFullMin`. -/
theorem miqpErratumAggMin_b_eq_fullMin : miqpErratumAggMin.b = miqpErratumFullMin.b := rfl

/-- Exact aggregated MILP objective value `21 / 20` at `miqpErratumAggMin`. -/
theorem aggMILPObj_miqpErratumAggMin :
    aggMILPObj miqpErratumProgram miqpErratumClusters miqpErratumAggMin = 21 / 20 := by
  rw [aggMILPObj_apply]
  have hInv : dotProduct miqpErratumProgram.cInv miqpErratumAggMin.x = 1 := by
    simp [dotProduct, Fin.sum_univ_two, AggDecision.x_def, concatCap_def, Fin.append,
      Fin.addCases, miqpErratumProgram, miqpErratumAggMin]; norm_num
  have hOp : (∑ k : Fin 2, (clusterSize miqpErratumClusters k : ℝ) *
      (dotProduct miqpErratumProgram.cP (miqpErratumAggMin.p k) * miqpErratumProgram.delta +
        miqpErratumProgram.cNs * miqpErratumAggMin.dNs k)) = 1 / 20 := by
    rw [Fin.sum_univ_two, miqpErratumClusters_size0, miqpErratumClusters_size1]
    simp [dotProduct, miqpErratumProgram, miqpErratumAggMin]; norm_num
  rw [hInv, hOp]; norm_num

/-- Exact literal aggregated MIQP objective value `47 / 40` at `miqpErratumAggMin`. -/
theorem aggMIQPObj_miqpErratumAggMin :
    aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef miqpErratumAggMin = 47 / 40 := by
  rw [aggMIQPObj_apply, aggMILPObj_miqpErratumAggMin]
  have hRef0 : clusterAvg miqpErratumClusters miqpErratumZRef 0 0 = 1 / 4 := by
    rw [clusterAvg_pi_apply, miqpErratumClusters_avg0]; norm_num [miqpErratumZRef]
  have hRef1 : clusterAvg miqpErratumClusters miqpErratumZRef 1 0 = 1 / 2 := by
    rw [clusterAvg_pi_apply, miqpErratumClusters_avg1]; norm_num [miqpErratumZRef]
  have hQ0 : (storagePenaltyMatrix 1 1).mulVec (miqpErratumAggMin.zOp 0) =
      miqpErratumAggMin.s 0 := by rw [AggDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]; rfl
  have hQ1 : (storagePenaltyMatrix 1 1).mulVec (miqpErratumAggMin.zOp 1) =
      miqpErratumAggMin.s 1 := by rw [AggDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]; rfl
  have hQuad : (∑ k : Fin 2, (clusterSize miqpErratumClusters k : ℝ) *
      ‖(WithLp.toLp 2 ((storagePenaltyMatrix 1 1).mulVec (miqpErratumAggMin.zOp k) -
         clusterAvg miqpErratumClusters miqpErratumZRef k) : EuclideanSpace ℝ (Fin 1))‖ ^ 2) =
      1 / 8 := by
    rw [Fin.sum_univ_two, miqpErratumClusters_size0, miqpErratumClusters_size1, hQ0, hQ1]
    simp only [norm_toLp_two_sq, Fin.sum_univ_one, Pi.sub_apply]
    rw [hRef0, hRef1]; norm_num [miqpErratumAggMin]
  rw [hQuad]; norm_num

/-- Global MILP optimality of `miqpErratumAggMin` on
`aggFeasibleSet miqpErratumProgram miqpErratumClusters`. -/
theorem isMinOn_miqpErratumAggMin_milp :
    IsMinOn (aggMILPObj miqpErratumProgram miqpErratumClusters)
      (aggFeasibleSet miqpErratumProgram miqpErratumClusters) miqpErratumAggMin := by
  intro zHat hzHat
  change aggMILPObj miqpErratumProgram miqpErratumClusters miqpErratumAggMin ≤
    aggMILPObj miqpErratumProgram miqpErratumClusters zHat
  rw [aggMILPObj_miqpErratumAggMin]
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff] at hzHat
  rcases hzHat with ⟨hz1, hz2⟩
  rw [aggMILPObj_apply]
  have hx0 : zHat.x 0 = zHat.xP 0 := AggDecision.x_castAdd zHat 0
  have hx1 : zHat.x 1 = zHat.xS 0 := AggDecision.x_natAdd zHat 0
  have hInvEq : dotProduct miqpErratumProgram.cInv zHat.x = zHat.xP 0 + zHat.xS 0 := by
    simp [dotProduct, Fin.sum_univ_two, miqpErratumProgram, hx0, hx1]
  have hOpEq : (∑ k : Fin 2, (clusterSize miqpErratumClusters k : ℝ) *
      (dotProduct miqpErratumProgram.cP (zHat.p k) * miqpErratumProgram.delta +
        miqpErratumProgram.cNs * zHat.dNs k)) =
      (1 / 10 : ℝ) * (2 * zHat.p 0 0 + zHat.p 1 0) +
        100 * (2 * zHat.dNs 0 + zHat.dNs 1) := by
    rw [Fin.sum_univ_two, miqpErratumClusters_size0, miqpErratumClusters_size1]
    simp [dotProduct, miqpErratumProgram]; ring
  have hBal0 : zHat.p 0 0 + (zHat.pD 0 0 - zHat.pC 0 0) + zHat.dNs 0 = 0 := by
    have h := hz1.power_balance 0
    rw [miqpErratumClusters_avg0] at h
    simpa [miqpErratumProgram] using h
  have hBal1 : zHat.p 1 0 + (zHat.pD 1 0 - zHat.pC 1 0) + zHat.dNs 1 = 1 / 2 := by
    have h := hz1.power_balance 1
    rw [miqpErratumClusters_avg1] at h
    simpa [miqpErratumProgram] using h
  have hS0 : zHat.s 0 0 = 0 := by
    have h := congrFun hz1.storage_init 0
    simpa [miqpErratumProgram] using h
  have hS1 : zHat.s 1 0 = zHat.s 0 0 + 2 * (zHat.pC 0 0 - zHat.pD 0 0) := by
    have h := congrFun (hz1.storage_state 0) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [miqpErratumClusters_size0] at h
    simpa [miqpErratumProgram] using h
  have hS2 : zHat.s 2 0 = zHat.s 1 0 + (zHat.pC 1 0 - zHat.pD 1 0) := by
    have h := congrFun (hz1.storage_state 1) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [miqpErratumClusters_size1] at h
    simpa [miqpErratumProgram] using h
  have hS1Ge : 0 ≤ zHat.s 1 0 := (hz1.storage_limits 1).1 0
  have hS1Le : zHat.s 1 0 ≤ zHat.xS 0 := by
    simpa [miqpErratumProgram] using (hz1.storage_limits 1).2 0
  have hS2Ge : 0 ≤ zHat.s 2 0 := (hz1.storage_limits 2).1 0
  have hS2Le : zHat.s 2 0 ≤ zHat.xS 0 := by
    simpa [miqpErratumProgram] using (hz1.storage_limits 2).2 0
  have hP0Ge : 0 ≤ zHat.p 0 0 := (hz1.gen_limits 0).1 0
  have hP1Ge : 0 ≤ zHat.p 1 0 := (hz1.gen_limits 1).1 0
  have hP1Le : zHat.p 1 0 ≤ 0 := by
    have h := (hz1.gen_limits 1).2 0
    rw [Pi.mul_apply, clusterAvg_pi_apply, miqpErratumClusters_avg1] at h
    simpa [miqpErratumProgram] using h
  have hD0Ge : 0 ≤ zHat.dNs 0 := hz1.dNs_nonneg 0
  have hD1Ge : 0 ≤ zHat.dNs 1 := hz1.dNs_nonneg 1
  have hInvLow0 : zHat.b 0 * (1 / 2) ≤ zHat.xP 0 := by
    have h : zHat.b 0 * miqpErratumProgram.xLower 0 ≤ zHat.x 0 := hz1.inv_limits.1 0
    rw [hx0] at h; simpa [miqpErratumProgram] using h
  have hInvLow1 : zHat.b 1 * (1 / 2) ≤ zHat.xS 0 := by
    have h : zHat.b 1 * miqpErratumProgram.xLower 1 ≤ zHat.x 1 := hz1.inv_limits.1 1
    rw [hx1] at h; simpa [miqpErratumProgram] using h
  have hInvUp1 : zHat.xS 0 ≤ zHat.b 1 * 1 := by
    have h : zHat.x 1 ≤ zHat.b 1 * miqpErratumProgram.xUpper 1 := hz1.inv_limits.2 1
    rw [hx1] at h; simpa [miqpErratumProgram] using h
  have hXPGe : 0 ≤ zHat.xP 0 := hz1.xP_nonneg 0
  have hXSGe : 0 ≤ zHat.xS 0 := hz1.xS_nonneg 0
  rw [hInvEq, hOpEq]
  rcases hz2 1 with hb1 | hb1
  · rw [hb1] at hInvUp1; linarith
  · rcases hz2 0 with hb0 | hb0
    · have hInvUp0 : zHat.xP 0 ≤ zHat.b 0 * 1 := by
        have h : zHat.x 0 ≤ zHat.b 0 * miqpErratumProgram.xUpper 0 := hz1.inv_limits.2 0
        rw [hx0] at h; simpa [miqpErratumProgram] using h
      have hP0Le : zHat.p 0 0 ≤ zHat.xP 0 * 1 := by
        have h := (hz1.gen_limits 0).2 0
        rw [Pi.mul_apply, clusterAvg_pi_apply, miqpErratumClusters_avg0] at h
        simpa [miqpErratumProgram] using h
      rw [hb0] at hInvUp0; linarith
    · rw [hb0] at hInvLow0; rw [hb1] at hInvLow1; linarith

/-- Global optimality of `miqpErratumAggMin` on `aggFeasibleSet miqpErratumProgram
miqpErratumClusters`. -/
theorem isMinOn_miqpErratumAggMin :
    IsMinOn (aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
        miqpErratumZRef)
      (aggFeasibleSet miqpErratumProgram miqpErratumClusters) miqpErratumAggMin := by
  intro zHat hzHat
  change aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef miqpErratumAggMin ≤
    aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef zHat
  rw [aggMIQPObj_miqpErratumAggMin, aggMIQPObj_apply]
  have hMilp := isMinOn_miqpErratumAggMin_milp hzHat
  change aggMILPObj miqpErratumProgram miqpErratumClusters miqpErratumAggMin ≤
    aggMILPObj miqpErratumProgram miqpErratumClusters zHat at hMilp
  rw [aggMILPObj_miqpErratumAggMin] at hMilp
  have hz1 : IsAggContinuousFeasible miqpErratumProgram miqpErratumClusters zHat :=
    ((mem_aggFeasibleSet_iff).mp hzHat).1
  have hRef0 : clusterAvg miqpErratumClusters miqpErratumZRef 0 0 = 1 / 4 := by
    rw [clusterAvg_pi_apply, miqpErratumClusters_avg0]; norm_num [miqpErratumZRef]
  have hQ0 : (storagePenaltyMatrix 1 1).mulVec (zHat.zOp 0) = zHat.s 0 := by
    rw [AggDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]; rfl
  have hS0 : zHat.s 0 0 = 0 := by
    have h := congrFun hz1.storage_init 0
    simpa [miqpErratumProgram] using h
  have hQuadGe : (1 / 8 : ℝ) ≤ ∑ k : Fin 2, (clusterSize miqpErratumClusters k : ℝ) *
      ‖(WithLp.toLp 2 ((storagePenaltyMatrix 1 1).mulVec (zHat.zOp k) -
        clusterAvg miqpErratumClusters miqpErratumZRef k) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 := by
    rw [Fin.sum_univ_two, miqpErratumClusters_size0, hQ0]
    have h1Nonneg : 0 ≤ (clusterSize miqpErratumClusters 1 : ℝ) *
        ‖(WithLp.toLp 2 ((storagePenaltyMatrix 1 1).mulVec (zHat.zOp 1) -
          clusterAvg miqpErratumClusters miqpErratumZRef 1) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have h0Eq : (2 : ℝ) * ‖(WithLp.toLp 2 (zHat.s 0 -
        clusterAvg miqpErratumClusters miqpErratumZRef 0) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        1 / 8 := by
      simp only [norm_toLp_two_sq, Fin.sum_univ_one, Pi.sub_apply]
      rw [hS0, hRef0]; norm_num
    linarith
  linarith

/-- Strict reversal of the claimed aggregated MIQP lower bound under `storagePenaltyMatrix 1 1`:
on `miqpErratumProgram`, `miqpErratumClusters`, and `miqpErratumZRef`, the full-scale MIQP
optimum `21 / 20` is strictly smaller than the literal aggregated MIQP optimum `47 / 40`. -/
theorem miqpErratum_fullMIQPObj_lt_aggMIQPObj :
    fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef miqpErratumFullMin <
        aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
          miqpErratumZRef miqpErratumAggMin ∧
      ¬ (aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
          miqpErratumZRef miqpErratumAggMin ≤
        fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
          miqpErratumFullMin) := by
  rw [fullMIQPObj_miqpErratumFullMin, aggMIQPObj_miqpErratumAggMin]
  constructor <;> norm_num

end AggregatedLowerBounds

end Papers.arxiv_2510_09357
