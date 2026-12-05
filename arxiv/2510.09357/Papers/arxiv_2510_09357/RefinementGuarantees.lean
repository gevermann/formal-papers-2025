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

public import Papers.arxiv_2510_09357.Refinement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Refining and Initial-State MIQP Refinement Counterexamples

Formalizes two strict counterexamples accompanying the hierarchical refinement guarantees under
standard Lean axioms:

1. **Non-refining strict lower-bound decrease**: `nonRefiningProgram` (`G = 1`, `N = 1`, `T = 4`)
   with strictly positive parameters (`nonRefiningProgram_pos`), coarse chronological clustering
   `nonRefiningClusters₁` (`K₁ = 2`, optimal aggregated MILP cost `12`), and non-refining finer
   chronological clustering `nonRefiningClusters₂` (`K₂ = 3`, optimal aggregated MILP cost `2`).
   This demonstrates why increasing the cluster count without partition refinement can strictly
   decrease raw aggregated lower bounds and why Algorithm 1 retains the running `max` filter
   (`tsaRun`).
2. **Literal initial-state MIQP refinement non-monotonicity**: on `miqpErratumProgram` (`G = 1`,
   `N = 1`, `T = 3`), the singleton clustering `miqpErratumFineClusters` (`K₂ = 3`) is a strict
   chronological refinement of `miqpErratumClusters` (`K₁ = 2`), yet the optimal literal
   initial-state aggregated MIQP objective `aggMIQPObj` strictly decreases from `47 / 40` to
   `21 / 20` under `storagePenaltyMatrix 1 1` (`miqpErratum_refinement_strict_decrease`).

## Main declarations

- **Non-refining MILP counterexample**: `nonRefiningProgram`, `nonRefiningClusters₁`,
  `nonRefiningClusters₂`, `isChronologicalClustering_nonRefiningClusters₁`,
  `isChronologicalClustering_nonRefiningClusters₂`, `not_isClusterRefinement_nonRefining`,
  `nonRefiningProgram_pos`, `nonRefiningSol₁`, `nonRefiningSol₂`, `isMinOn_nonRefiningSol₁`,
  `isMinOn_nonRefiningSol₂`, `nonRefining_strict_decrease`.
- **MIQP refinement counterexample**: `miqpErratumFineClusters`,
  `isChronologicalClustering_miqpErratumFineClusters`,
  `isClusterRefinement_miqpErratum_fine`, `miqpErratumFineMin`,
  `isAggFeasible_miqpErratumFineMin`, `aggMIQPObj_miqpErratumFineMin`,
  `isMinOn_miqpErratumFineMin`, `miqpErratum_refinement_strict_decrease`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Section 2.6 and complements the repaired MIQP
refinement monotonicity theorems in `Refinement.lean`.

## Formalization Notes

Demonstrates that without `IsStateIndependentMatrix A` or `AggAvgStateDecision`, the literal
initial-state aggregated MIQP objective `aggMIQPObj` can strictly decrease even under exact
chronological partition refinement (`miqpErratum_refinement_strict_decrease`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_09357

/-! ### Non-refining chronological clusterings with strict lower-bound decrease -/

section NonRefiningCounterexample

/-- Strictly positive four-period GEP program (`G = 1`, `N = 1`, `T = 4`) illustrating strict
decrease of aggregated MILP optimal values when increasing cluster count without refinement. -/
noncomputable def nonRefiningProgram : GEPProgram 1 1 4 where
  cInv := ![1, 10]
  cP := ![1]
  cNs := 100
  delta := 1
  etaC := ![1]
  etaD := ![1]
  sInit := ![0]
  pCLower := ![0]
  pCUpper := ![10]
  pDLower := ![0]
  pDUpper := ![10]
  xLower := ![1, 1]
  xUpper := ![10, 10]
  demand := ![0, 0, 0, 1]
  capFactor := ![![1], ![1], ![1], ![0]]

/-- Coarse chronological clustering `T₀ = {0, 1, 2}`, `T₁ = {3}` (`K₁ = 2`). -/
def nonRefiningClusters₁ : Fin 2 → Finset (Fin 4) :=
  ![({0, 1, 2} : Finset (Fin 4)), ({3} : Finset (Fin 4))]

/-- Non-refining finer chronological clustering `T'₀ = {0}`, `T'₁ = {1}`, `T'₂ = {2, 3}`
(`K₂ = 3`). -/
def nonRefiningClusters₂ : Fin 3 → Finset (Fin 4) :=
  ![({0} : Finset (Fin 4)), ({1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))]

/-- `nonRefiningClusters₁` satisfies `IsChronologicalClustering`. -/
theorem isChronologicalClustering_nonRefiningClusters₁ :
    IsChronologicalClustering nonRefiningClusters₁ where
  nonempty k := by fin_cases k <;> simp [nonRefiningClusters₁]
  cover t := by
    fin_cases t <;>
      [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩]
  chronological := by decide

/-- `nonRefiningClusters₂` satisfies `IsChronologicalClustering`. -/
theorem isChronologicalClustering_nonRefiningClusters₂ :
    IsChronologicalClustering nonRefiningClusters₂ where
  nonempty k := by fin_cases k <;> simp [nonRefiningClusters₂]
  cover t := by
    fin_cases t <;>
      [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩; exact ⟨2, by decide⟩]
  chronological := by decide

/-- `nonRefiningClusters₂` does not refine `nonRefiningClusters₁` because `{2, 3}` straddles `{0,
1, 2}` and `{3}`. -/
theorem not_isClusterRefinement_nonRefining :
    ¬ IsClusterRefinement nonRefiningClusters₁ nonRefiningClusters₂ := by
  intro hRef
  obtain ⟨k₁, hk₁⟩ := hRef 2
  have h2 : (2 : Fin 4) ∈ nonRefiningClusters₁ k₁ := hk₁ (by decide)
  have h3 : (3 : Fin 4) ∈ nonRefiningClusters₁ k₁ := hk₁ (by decide)
  fin_cases k₁ <;> simp [nonRefiningClusters₁] at h2 h3

/-- Verification of all standing positivity and bound assumptions on `nonRefiningProgram`. -/
theorem nonRefiningProgram_pos :
    (∀ i, 0 < nonRefiningProgram.cInv i) ∧ (∀ g, 0 < nonRefiningProgram.cP g) ∧
      0 < nonRefiningProgram.cNs ∧ 0 < nonRefiningProgram.delta ∧
      (∀ n, 0 < nonRefiningProgram.etaC n) ∧ (∀ n, 0 < nonRefiningProgram.etaD n) ∧
      (∀ n, 0 ≤ nonRefiningProgram.sInit n) ∧
      (∀ n, 0 ≤ nonRefiningProgram.pCLower n ∧
        nonRefiningProgram.pCLower n ≤ nonRefiningProgram.pCUpper n) ∧
      (∀ n, 0 ≤ nonRefiningProgram.pDLower n ∧
        nonRefiningProgram.pDLower n ≤ nonRefiningProgram.pDUpper n) ∧
      (∀ i, 0 < nonRefiningProgram.xLower i ∧
        nonRefiningProgram.xLower i ≤ nonRefiningProgram.xUpper i) ∧
      (∀ t, 0 ≤ nonRefiningProgram.demand t) ∧
      (∀ t g, 0 ≤ nonRefiningProgram.capFactor t g) := by
  refine ⟨fun i ↦ ?_, fun g ↦ ?_, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ ?_, fun n ↦ ?_, fun i ↦ ?_, fun t ↦ ?_, fun t g ↦ ?_⟩
  · fin_cases i <;> norm_num [nonRefiningProgram]
  · fin_cases g; norm_num [nonRefiningProgram]
  · norm_num [nonRefiningProgram]
  · norm_num [nonRefiningProgram]
  · fin_cases n; norm_num [nonRefiningProgram]
  · fin_cases n; norm_num [nonRefiningProgram]
  · fin_cases n; norm_num [nonRefiningProgram]
  · fin_cases n; norm_num [nonRefiningProgram]
  · fin_cases n; norm_num [nonRefiningProgram]
  · fin_cases i <;> norm_num [nonRefiningProgram]
  · fin_cases t <;> norm_num [nonRefiningProgram]
  · fin_cases t <;> fin_cases g <;> norm_num [nonRefiningProgram]

private lemma nonRefiningClusters₁_size0 : clusterSize nonRefiningClusters₁ 0 = 3 := by
  rw [clusterSize_apply]; decide
private lemma nonRefiningClusters₁_size1 : clusterSize nonRefiningClusters₁ 1 = 1 := by
  rw [clusterSize_apply]; decide

private lemma nonRefiningClusters₁_avg0 (f : Fin 4 → ℝ) :
    clusterAvg nonRefiningClusters₁ f 0 = (f 0 + f 1 + f 2) / 3 := by
  rw [clusterAvg_apply, nonRefiningClusters₁_size0, smul_eq_mul]
  have hSet : nonRefiningClusters₁ 0 = insert 0 ({1, 2} : Finset (Fin 4)) := rfl
  rw [hSet, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

private lemma nonRefiningClusters₁_avg1 (f : Fin 4 → ℝ) :
    clusterAvg nonRefiningClusters₁ f 1 = f 3 := by
  rw [clusterAvg_apply, nonRefiningClusters₁_size1, smul_eq_mul]
  have hSet : nonRefiningClusters₁ 1 = ({3} : Finset (Fin 4)) := rfl
  rw [hSet, Finset.sum_singleton]; norm_num

private lemma nonRefiningClusters₂_size0 : clusterSize nonRefiningClusters₂ 0 = 1 := by
  rw [clusterSize_apply]; decide
private lemma nonRefiningClusters₂_size1 : clusterSize nonRefiningClusters₂ 1 = 1 := by
  rw [clusterSize_apply]; decide
private lemma nonRefiningClusters₂_size2 : clusterSize nonRefiningClusters₂ 2 = 2 := by
  rw [clusterSize_apply]; decide

private lemma nonRefiningClusters₂_avg0 (f : Fin 4 → ℝ) :
    clusterAvg nonRefiningClusters₂ f 0 = f 0 := by
  rw [clusterAvg_apply, nonRefiningClusters₂_size0, smul_eq_mul]
  have hSet : nonRefiningClusters₂ 0 = ({0} : Finset (Fin 4)) := rfl
  rw [hSet, Finset.sum_singleton]; norm_num

private lemma nonRefiningClusters₂_avg1 (f : Fin 4 → ℝ) :
    clusterAvg nonRefiningClusters₂ f 1 = f 1 := by
  rw [clusterAvg_apply, nonRefiningClusters₂_size1, smul_eq_mul]
  have hSet : nonRefiningClusters₂ 1 = ({1} : Finset (Fin 4)) := rfl
  rw [hSet, Finset.sum_singleton]; norm_num

private lemma nonRefiningClusters₂_avg2 (f : Fin 4 → ℝ) :
    clusterAvg nonRefiningClusters₂ f 2 = (f 2 + f 3) / 2 := by
  rw [clusterAvg_apply, nonRefiningClusters₂_size2, smul_eq_mul]
  have hSet : nonRefiningClusters₂ 2 = ({2, 3} : Finset (Fin 4)) := rfl
  rw [hSet, Finset.sum_pair (by decide)]; ring

/-- Optimal aggregated MILP solution for `nonRefiningClusters₁` (`K₁ = 2`, cost `12`). -/
noncomputable def nonRefiningSol₁ : AggDecision 1 1 2 where
  xP := ![1]
  xS := ![1]
  b := ![1, 1]
  p := ![![1 / 3], ![0]]
  s := ![![0], ![1], ![0]]
  pC := ![![1 / 3], ![0]]
  pD := ![![0], ![1]]
  dNs := ![0, 0]

/-- Optimal aggregated MILP solution for `nonRefiningClusters₂` (`K₂ = 3`, cost `2`). -/
noncomputable def nonRefiningSol₂ : AggDecision 1 1 3 where
  xP := ![1]
  xS := ![0]
  b := ![1, 0]
  p := ![![0], ![0], ![1 / 2]]
  s := ![![0], ![0], ![0], ![0]]
  pC := ![![0], ![0], ![0]]
  pD := ![![0], ![0], ![0]]
  dNs := ![0, 0, 0]

/-- Feasibility of `nonRefiningSol₁` in `aggFeasibleSet nonRefiningProgram nonRefiningClusters₁`.
-/
theorem isAggFeasible_nonRefiningSol₁ :
    nonRefiningSol₁ ∈ aggFeasibleSet nonRefiningProgram nonRefiningClusters₁ := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;> exact Optimization.isBinary_one⟩
  constructor
  · intro g; fin_cases g; norm_num [nonRefiningSol₁]
  · intro n; fin_cases n; norm_num [nonRefiningSol₁]
  · intro i; fin_cases i <;> norm_num [nonRefiningSol₁]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [nonRefiningSol₁]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [nonRefiningSol₁]
  · intro k; fin_cases k <;> norm_num [nonRefiningSol₁]
  · intro k; fin_cases k
    · change (∑ g : Fin 1, nonRefiningSol₁.p 0 g) * nonRefiningProgram.delta +
          (∑ n : Fin 1, (nonRefiningSol₁.pD 0 n - nonRefiningSol₁.pC 0 n)) *
            nonRefiningProgram.delta + nonRefiningSol₁.dNs 0 =
        clusterAvg nonRefiningClusters₁ nonRefiningProgram.demand 0
      rw [nonRefiningClusters₁_avg0]; simp [nonRefiningProgram, nonRefiningSol₁]
    · change (∑ g : Fin 1, nonRefiningSol₁.p 1 g) * nonRefiningProgram.delta +
          (∑ n : Fin 1, (nonRefiningSol₁.pD 1 n - nonRefiningSol₁.pC 1 n)) *
            nonRefiningProgram.delta + nonRefiningSol₁.dNs 1 =
        clusterAvg nonRefiningClusters₁ nonRefiningProgram.demand 1
      rw [nonRefiningClusters₁_avg1]; simp [nonRefiningProgram, nonRefiningSol₁]
  · intro k; ext n; fin_cases n; fin_cases k
    · change nonRefiningSol₁.s 1 0 = nonRefiningSol₁.s 0 0 +
        (clusterSize nonRefiningClusters₁ 0 : ℝ) * nonRefiningProgram.delta *
          (nonRefiningProgram.etaC 0 * nonRefiningSol₁.pC 0 0 -
            nonRefiningProgram.etaD 0 * nonRefiningSol₁.pD 0 0)
      rw [nonRefiningClusters₁_size0]; norm_num [nonRefiningProgram, nonRefiningSol₁]
    · change nonRefiningSol₁.s 2 0 = nonRefiningSol₁.s 1 0 +
        (clusterSize nonRefiningClusters₁ 1 : ℝ) * nonRefiningProgram.delta *
          (nonRefiningProgram.etaC 0 * nonRefiningSol₁.pC 1 0 -
            nonRefiningProgram.etaD 0 * nonRefiningSol₁.pD 1 0)
      rw [nonRefiningClusters₁_size1]; norm_num [nonRefiningProgram, nonRefiningSol₁]
  · ext n; fin_cases n; simp [nonRefiningProgram, nonRefiningSol₁]
  · intro k
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, AggDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [nonRefiningProgram, nonRefiningSol₁])
  · intro k; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [nonRefiningProgram, nonRefiningSol₁])
  · intro k; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;> fin_cases g <;> fin_cases k
    · norm_num [nonRefiningSol₁]
    · norm_num [nonRefiningSol₁]
    · change nonRefiningSol₁.p 0 0 ≤ nonRefiningSol₁.xP 0 *
        clusterAvg nonRefiningClusters₁ nonRefiningProgram.capFactor 0 0
      rw [clusterAvg_pi_apply, nonRefiningClusters₁_avg0]
      norm_num [nonRefiningProgram, nonRefiningSol₁]
    · change nonRefiningSol₁.p 1 0 ≤ nonRefiningSol₁.xP 0 *
        clusterAvg nonRefiningClusters₁ nonRefiningProgram.capFactor 1 0
      rw [clusterAvg_pi_apply, nonRefiningClusters₁_avg1]
      norm_num [nonRefiningProgram, nonRefiningSol₁]
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
      norm_num [AggDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
        nonRefiningProgram, nonRefiningSol₁])

/-- Exact objective value `12` of `nonRefiningSol₁` under `nonRefiningClusters₁`. -/
theorem aggMILPObj_nonRefiningSol₁ :
    aggMILPObj nonRefiningProgram nonRefiningClusters₁ nonRefiningSol₁ = 12 := by
  rw [aggMILPObj_apply]
  have hInv : dotProduct nonRefiningProgram.cInv nonRefiningSol₁.x = 11 := by
    simp [dotProduct, Fin.sum_univ_two, AggDecision.x_def, concatCap_def, Fin.append,
      Fin.addCases, nonRefiningProgram, nonRefiningSol₁]; norm_num
  have hOp : (∑ k : Fin 2, (clusterSize nonRefiningClusters₁ k : ℝ) *
      (dotProduct nonRefiningProgram.cP (nonRefiningSol₁.p k) * nonRefiningProgram.delta +
        nonRefiningProgram.cNs * nonRefiningSol₁.dNs k)) = 1 := by
    rw [Fin.sum_univ_two, nonRefiningClusters₁_size0, nonRefiningClusters₁_size1]
    simp [dotProduct, nonRefiningProgram, nonRefiningSol₁]
  rw [hInv, hOp]; norm_num

/-- Global optimality of `nonRefiningSol₁` on `aggFeasibleSet nonRefiningProgram
nonRefiningClusters₁`. -/
theorem isMinOn_nonRefiningSol₁ :
    IsMinOn (aggMILPObj nonRefiningProgram nonRefiningClusters₁)
      (aggFeasibleSet nonRefiningProgram nonRefiningClusters₁) nonRefiningSol₁ := by
  intro zHat hzHat
  change aggMILPObj nonRefiningProgram nonRefiningClusters₁ nonRefiningSol₁ ≤
    aggMILPObj nonRefiningProgram nonRefiningClusters₁ zHat
  rw [aggMILPObj_nonRefiningSol₁, aggMILPObj_apply]
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff] at hzHat
  rcases hzHat with ⟨hz1, hz2⟩
  have hx0 : zHat.x 0 = zHat.xP 0 := AggDecision.x_castAdd zHat 0
  have hx1 : zHat.x 1 = zHat.xS 0 := AggDecision.x_natAdd zHat 0
  have hInvEq : dotProduct nonRefiningProgram.cInv zHat.x = zHat.xP 0 + 10 * zHat.xS 0 := by
    simp [dotProduct, Fin.sum_univ_two, nonRefiningProgram, hx0, hx1]
  have hOpEq : (∑ k : Fin 2, (clusterSize nonRefiningClusters₁ k : ℝ) *
      (dotProduct nonRefiningProgram.cP (zHat.p k) * nonRefiningProgram.delta +
        nonRefiningProgram.cNs * zHat.dNs k)) =
      (3 * zHat.p 0 0 + zHat.p 1 0) + 100 * (3 * zHat.dNs 0 + zHat.dNs 1) := by
    rw [Fin.sum_univ_two, nonRefiningClusters₁_size0, nonRefiningClusters₁_size1]
    simp [dotProduct, nonRefiningProgram]; ring
  have hBal0 : zHat.p 0 0 + (zHat.pD 0 0 - zHat.pC 0 0) + zHat.dNs 0 = 0 := by
    have h := hz1.power_balance 0
    rw [nonRefiningClusters₁_avg0] at h
    simpa [nonRefiningProgram] using h
  have hBal1 : zHat.p 1 0 + (zHat.pD 1 0 - zHat.pC 1 0) + zHat.dNs 1 = 1 := by
    have h := hz1.power_balance 1
    rw [nonRefiningClusters₁_avg1] at h
    simpa [nonRefiningProgram] using h
  have hS0 : zHat.s 0 0 = 0 := by simpa [nonRefiningProgram] using congrFun hz1.storage_init 0
  have hS1 : zHat.s 1 0 = zHat.s 0 0 + 3 * (zHat.pC 0 0 - zHat.pD 0 0) := by
    have h := congrFun (hz1.storage_state 0) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [nonRefiningClusters₁_size0] at h
    simpa [nonRefiningProgram] using h
  have hS2 : zHat.s 2 0 = zHat.s 1 0 + (zHat.pC 1 0 - zHat.pD 1 0) := by
    have h := congrFun (hz1.storage_state 1) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [nonRefiningClusters₁_size1] at h
    simpa [nonRefiningProgram] using h
  have hS1Le : zHat.s 1 0 ≤ zHat.xS 0 := by
    simpa [nonRefiningProgram] using (hz1.storage_limits 1).2 0
  have hS2Ge : 0 ≤ zHat.s 2 0 := (hz1.storage_limits 2).1 0
  have hP0Ge : 0 ≤ zHat.p 0 0 := (hz1.gen_limits 0).1 0
  have hP1Ge : 0 ≤ zHat.p 1 0 := (hz1.gen_limits 1).1 0
  have hP1Le : zHat.p 1 0 ≤ 0 := by
    have h := (hz1.gen_limits 1).2 0
    rw [Pi.mul_apply, clusterAvg_pi_apply, nonRefiningClusters₁_avg1] at h
    simpa [nonRefiningProgram] using h
  have hD0Ge : 0 ≤ zHat.dNs 0 := hz1.dNs_nonneg 0
  have hD1Ge : 0 ≤ zHat.dNs 1 := hz1.dNs_nonneg 1
  have hXPGe : 0 ≤ zHat.xP 0 := hz1.xP_nonneg 0
  have hXSGe : 0 ≤ zHat.xS 0 := hz1.xS_nonneg 0
  have hInvLow0 : zHat.b 0 * 1 ≤ zHat.xP 0 := by
    have h := hz1.inv_limits.1 0; rw [hx0] at h; simpa [nonRefiningProgram] using h
  have hInvUp0 : zHat.xP 0 ≤ zHat.b 0 * 10 := by
    have h := hz1.inv_limits.2 0; rw [hx0] at h; simpa [nonRefiningProgram] using h
  have hInvLow1 : zHat.b 1 * 1 ≤ zHat.xS 0 := by
    have h := hz1.inv_limits.1 1; rw [hx1] at h; simpa [nonRefiningProgram] using h
  have hInvUp1 : zHat.xS 0 ≤ zHat.b 1 * 10 := by
    have h := hz1.inv_limits.2 1; rw [hx1] at h; simpa [nonRefiningProgram] using h
  rw [hInvEq, hOpEq]
  rcases hz2 1 with hb1 | hb1
  · rw [hb1] at hInvUp1; linarith
  · rcases hz2 0 with hb0 | hb0
    · have hP0Le : zHat.p 0 0 ≤ zHat.xP 0 := by
        have h := (hz1.gen_limits 0).2 0
        rw [Pi.mul_apply, clusterAvg_pi_apply, nonRefiningClusters₁_avg0] at h
        norm_num [nonRefiningProgram] at h; exact h
      rw [hb0] at hInvUp0; linarith
    · rw [hb0] at hInvLow0; rw [hb1] at hInvLow1; linarith

/-- Feasibility of `nonRefiningSol₂` in `aggFeasibleSet nonRefiningProgram nonRefiningClusters₂`.
-/
theorem isAggFeasible_nonRefiningSol₂ :
    nonRefiningSol₂ ∈ aggFeasibleSet nonRefiningProgram nonRefiningClusters₂ := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff]
  refine ⟨?_, fun i ↦ by fin_cases i <;>
    [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]⟩
  constructor
  · intro g; fin_cases g; norm_num [nonRefiningSol₂]
  · intro n; fin_cases n; norm_num [nonRefiningSol₂]
  · intro i; fin_cases i <;> norm_num [nonRefiningSol₂]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [nonRefiningSol₂]
  · intro k n; fin_cases k <;> fin_cases n <;> norm_num [nonRefiningSol₂]
  · intro k; fin_cases k <;> norm_num [nonRefiningSol₂]
  · intro k; fin_cases k
    · change (∑ g : Fin 1, nonRefiningSol₂.p 0 g) * nonRefiningProgram.delta +
          (∑ n : Fin 1, (nonRefiningSol₂.pD 0 n - nonRefiningSol₂.pC 0 n)) *
            nonRefiningProgram.delta + nonRefiningSol₂.dNs 0 =
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.demand 0
      rw [nonRefiningClusters₂_avg0]; simp [nonRefiningProgram, nonRefiningSol₂]
    · change (∑ g : Fin 1, nonRefiningSol₂.p 1 g) * nonRefiningProgram.delta +
          (∑ n : Fin 1, (nonRefiningSol₂.pD 1 n - nonRefiningSol₂.pC 1 n)) *
            nonRefiningProgram.delta + nonRefiningSol₂.dNs 1 =
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.demand 1
      rw [nonRefiningClusters₂_avg1]; simp [nonRefiningProgram, nonRefiningSol₂]
    · change (∑ g : Fin 1, nonRefiningSol₂.p 2 g) * nonRefiningProgram.delta +
          (∑ n : Fin 1, (nonRefiningSol₂.pD 2 n - nonRefiningSol₂.pC 2 n)) *
            nonRefiningProgram.delta + nonRefiningSol₂.dNs 2 =
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.demand 2
      rw [nonRefiningClusters₂_avg2]; simp [nonRefiningProgram, nonRefiningSol₂]
  · intro k; ext n; fin_cases n; fin_cases k
    · change nonRefiningSol₂.s 1 0 = nonRefiningSol₂.s 0 0 +
        (clusterSize nonRefiningClusters₂ 0 : ℝ) * nonRefiningProgram.delta *
          (nonRefiningProgram.etaC 0 * nonRefiningSol₂.pC 0 0 -
            nonRefiningProgram.etaD 0 * nonRefiningSol₂.pD 0 0)
      rw [nonRefiningClusters₂_size0]; norm_num [nonRefiningProgram, nonRefiningSol₂]
    · change nonRefiningSol₂.s 2 0 = nonRefiningSol₂.s 1 0 +
        (clusterSize nonRefiningClusters₂ 1 : ℝ) * nonRefiningProgram.delta *
          (nonRefiningProgram.etaC 0 * nonRefiningSol₂.pC 1 0 -
            nonRefiningProgram.etaD 0 * nonRefiningSol₂.pD 1 0)
      rw [nonRefiningClusters₂_size1]; norm_num [nonRefiningProgram, nonRefiningSol₂]
    · change nonRefiningSol₂.s 3 0 = nonRefiningSol₂.s 2 0 +
        (clusterSize nonRefiningClusters₂ 2 : ℝ) * nonRefiningProgram.delta *
          (nonRefiningProgram.etaC 0 * nonRefiningSol₂.pC 2 0 -
            nonRefiningProgram.etaD 0 * nonRefiningSol₂.pD 2 0)
      rw [nonRefiningClusters₂_size2]; norm_num [nonRefiningProgram, nonRefiningSol₂]
  · ext n; fin_cases n; simp [nonRefiningProgram, nonRefiningSol₂]
  · intro k
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, AggDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [nonRefiningProgram, nonRefiningSol₂])
  · intro k; refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases k <;> fin_cases n <;> norm_num [nonRefiningProgram, nonRefiningSol₂])
  · intro k; refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;> fin_cases g <;> fin_cases k
    · norm_num [nonRefiningSol₂]
    · norm_num [nonRefiningSol₂]
    · norm_num [nonRefiningSol₂]
    · change nonRefiningSol₂.p 0 0 ≤ nonRefiningSol₂.xP 0 *
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.capFactor 0 0
      rw [clusterAvg_pi_apply, nonRefiningClusters₂_avg0]
      norm_num [nonRefiningProgram, nonRefiningSol₂]
    · change nonRefiningSol₂.p 1 0 ≤ nonRefiningSol₂.xP 0 *
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.capFactor 1 0
      rw [clusterAvg_pi_apply, nonRefiningClusters₂_avg1]
      norm_num [nonRefiningProgram, nonRefiningSol₂]
    · change nonRefiningSol₂.p 2 0 ≤ nonRefiningSol₂.xP 0 *
        clusterAvg nonRefiningClusters₂ nonRefiningProgram.capFactor 2 0
      rw [clusterAvg_pi_apply, nonRefiningClusters₂_avg2]
      norm_num [nonRefiningProgram, nonRefiningSol₂]
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i <;>
      norm_num [AggDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
        nonRefiningProgram, nonRefiningSol₂])

/-- Exact objective value `2` of `nonRefiningSol₂` under `nonRefiningClusters₂`. -/
theorem aggMILPObj_nonRefiningSol₂ :
    aggMILPObj nonRefiningProgram nonRefiningClusters₂ nonRefiningSol₂ = 2 := by
  rw [aggMILPObj_apply]
  have hInv : dotProduct nonRefiningProgram.cInv nonRefiningSol₂.x = 1 := by
    simp [dotProduct, AggDecision.x_def, concatCap_def, Fin.append, Fin.addCases,
      nonRefiningProgram, nonRefiningSol₂]
  have hOp : (∑ k : Fin 3, (clusterSize nonRefiningClusters₂ k : ℝ) *
      (dotProduct nonRefiningProgram.cP (nonRefiningSol₂.p k) * nonRefiningProgram.delta +
        nonRefiningProgram.cNs * nonRefiningSol₂.dNs k)) = 1 := by
    rw [Fin.sum_univ_three, nonRefiningClusters₂_size0, nonRefiningClusters₂_size1,
      nonRefiningClusters₂_size2]
    simp [dotProduct, nonRefiningProgram, nonRefiningSol₂]
  rw [hInv, hOp]; norm_num

/-- Global optimality of `nonRefiningSol₂` on `aggFeasibleSet nonRefiningProgram
nonRefiningClusters₂`. -/
theorem isMinOn_nonRefiningSol₂ :
    IsMinOn (aggMILPObj nonRefiningProgram nonRefiningClusters₂)
      (aggFeasibleSet nonRefiningProgram nonRefiningClusters₂) nonRefiningSol₂ := by
  intro zHat hzHat
  change aggMILPObj nonRefiningProgram nonRefiningClusters₂ nonRefiningSol₂ ≤
    aggMILPObj nonRefiningProgram nonRefiningClusters₂ zHat
  rw [aggMILPObj_nonRefiningSol₂, aggMILPObj_apply]
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff] at hzHat
  rcases hzHat with ⟨hz1, hz2⟩
  have hx0 : zHat.x 0 = zHat.xP 0 := AggDecision.x_castAdd zHat 0
  have hx1 : zHat.x 1 = zHat.xS 0 := AggDecision.x_natAdd zHat 0
  have hInvEq : dotProduct nonRefiningProgram.cInv zHat.x = zHat.xP 0 + 10 * zHat.xS 0 := by
    simp [dotProduct, Fin.sum_univ_two, nonRefiningProgram, hx0, hx1]
  have hOpEq : (∑ k : Fin 3, (clusterSize nonRefiningClusters₂ k : ℝ) *
      (dotProduct nonRefiningProgram.cP (zHat.p k) * nonRefiningProgram.delta +
        nonRefiningProgram.cNs * zHat.dNs k)) =
      (zHat.p 0 0 + zHat.p 1 0 + 2 * zHat.p 2 0) +
        100 * (zHat.dNs 0 + zHat.dNs 1 + 2 * zHat.dNs 2) := by
    rw [Fin.sum_univ_three, nonRefiningClusters₂_size0, nonRefiningClusters₂_size1,
      nonRefiningClusters₂_size2]
    simp [dotProduct, nonRefiningProgram]; ring
  have hBal0 : zHat.p 0 0 + (zHat.pD 0 0 - zHat.pC 0 0) + zHat.dNs 0 = 0 := by
    have h := hz1.power_balance 0
    rw [nonRefiningClusters₂_avg0] at h
    simpa [nonRefiningProgram] using h
  have hBal1 : zHat.p 1 0 + (zHat.pD 1 0 - zHat.pC 1 0) + zHat.dNs 1 = 0 := by
    have h := hz1.power_balance 1
    rw [nonRefiningClusters₂_avg1] at h
    simpa [nonRefiningProgram] using h
  have hBal2 : zHat.p 2 0 + (zHat.pD 2 0 - zHat.pC 2 0) + zHat.dNs 2 = 1 / 2 := by
    have h := hz1.power_balance 2
    rw [nonRefiningClusters₂_avg2] at h
    simpa [nonRefiningProgram] using h
  have hS0 : zHat.s 0 0 = 0 := by simpa [nonRefiningProgram] using congrFun hz1.storage_init 0
  have hS1 : zHat.s 1 0 = zHat.s 0 0 + (zHat.pC 0 0 - zHat.pD 0 0) := by
    have h := congrFun (hz1.storage_state 0) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [nonRefiningClusters₂_size0] at h
    simpa [nonRefiningProgram] using h
  have hS2 : zHat.s 2 0 = zHat.s 1 0 + (zHat.pC 1 0 - zHat.pD 1 0) := by
    have h := congrFun (hz1.storage_state 1) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [nonRefiningClusters₂_size1] at h
    simpa [nonRefiningProgram] using h
  have hS3 : zHat.s 3 0 = zHat.s 2 0 + 2 * (zHat.pC 2 0 - zHat.pD 2 0) := by
    have h := congrFun (hz1.storage_state 2) 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul] at h
    rw [nonRefiningClusters₂_size2] at h
    simpa [nonRefiningProgram] using h
  have hS3Ge : 0 ≤ zHat.s 3 0 := (hz1.storage_limits 3).1 0
  have hP0Ge : 0 ≤ zHat.p 0 0 := (hz1.gen_limits 0).1 0
  have hP1Ge : 0 ≤ zHat.p 1 0 := (hz1.gen_limits 1).1 0
  have hP2Ge : 0 ≤ zHat.p 2 0 := (hz1.gen_limits 2).1 0
  have hD0Ge : 0 ≤ zHat.dNs 0 := hz1.dNs_nonneg 0
  have hD1Ge : 0 ≤ zHat.dNs 1 := hz1.dNs_nonneg 1
  have hD2Ge : 0 ≤ zHat.dNs 2 := hz1.dNs_nonneg 2
  have hXPGe : 0 ≤ zHat.xP 0 := hz1.xP_nonneg 0
  have hXSGe : 0 ≤ zHat.xS 0 := hz1.xS_nonneg 0
  have hInvLow0 : zHat.b 0 * 1 ≤ zHat.xP 0 := by
    have h := hz1.inv_limits.1 0; rw [hx0] at h; simpa [nonRefiningProgram] using h
  have hInvUp0 : zHat.xP 0 ≤ zHat.b 0 * 10 := by
    have h := hz1.inv_limits.2 0; rw [hx0] at h; simpa [nonRefiningProgram] using h
  rw [hInvEq, hOpEq]
  rcases hz2 0 with hb0 | hb0
  · have hP0Le : zHat.p 0 0 ≤ zHat.xP 0 * 1 := by
      have h := (hz1.gen_limits 0).2 0
      rw [Pi.mul_apply, clusterAvg_pi_apply, nonRefiningClusters₂_avg0] at h
      simpa [nonRefiningProgram] using h
    have hP1Le : zHat.p 1 0 ≤ zHat.xP 0 * 1 := by
      have h := (hz1.gen_limits 1).2 0
      rw [Pi.mul_apply, clusterAvg_pi_apply, nonRefiningClusters₂_avg1] at h
      simpa [nonRefiningProgram] using h
    have hP2Le : zHat.p 2 0 ≤ zHat.xP 0 * (1 / 2) := by
      have h := (hz1.gen_limits 2).2 0
      rw [Pi.mul_apply, clusterAvg_pi_apply, nonRefiningClusters₂_avg2] at h
      simpa [nonRefiningProgram] using h
    rw [hb0] at hInvUp0; linarith
  · rw [hb0] at hInvLow0; linarith

/-- Increasing the number of chronological clusters (`K₁ = 2 < K₂ = 3`) without partition
refinement can strictly decrease the optimal aggregated MILP lower bound (`2 < 12`). -/
theorem nonRefining_strict_decrease :
    (2 : ℕ) < 3 ∧
      IsChronologicalClustering nonRefiningClusters₁ ∧
      IsChronologicalClustering nonRefiningClusters₂ ∧
      ¬ IsClusterRefinement nonRefiningClusters₁ nonRefiningClusters₂ ∧
      sInf (aggMILPObj nonRefiningProgram nonRefiningClusters₂ ''
          aggFeasibleSet nonRefiningProgram nonRefiningClusters₂) <
        sInf (aggMILPObj nonRefiningProgram nonRefiningClusters₁ ''
          aggFeasibleSet nonRefiningProgram nonRefiningClusters₁) := by
  have hInf₁ : sInf (aggMILPObj nonRefiningProgram nonRefiningClusters₁ ''
      aggFeasibleSet nonRefiningProgram nonRefiningClusters₁) = 12 := by
    rw [Optimization.sInf_eq_value_of_isMinOn isMinOn_nonRefiningSol₁ isAggFeasible_nonRefiningSol₁,
      aggMILPObj_nonRefiningSol₁]
  have hInf₂ : sInf (aggMILPObj nonRefiningProgram nonRefiningClusters₂ ''
      aggFeasibleSet nonRefiningProgram nonRefiningClusters₂) = 2 := by
    rw [Optimization.sInf_eq_value_of_isMinOn isMinOn_nonRefiningSol₂ isAggFeasible_nonRefiningSol₂,
      aggMILPObj_nonRefiningSol₂]
  refine ⟨by decide, isChronologicalClustering_nonRefiningClusters₁,
    isChronologicalClustering_nonRefiningClusters₂, not_isClusterRefinement_nonRefining, ?_⟩
  rw [hInf₁, hInf₂]; norm_num

end NonRefiningCounterexample

/-! ### Strict MIQP non-monotonicity under chronological refinement -/

section MIQPRefinementCounterexample

/-- Singleton fine clustering `T'₀ = {0}`, `T'₁ = {1}`, `T'₂ = {2}` of `Fin 3` (`K₂ = 3`). -/
def miqpErratumFineClusters : Fin 3 → Finset (Fin 3) :=
  ![({0} : Finset (Fin 3)), ({1} : Finset (Fin 3)), ({2} : Finset (Fin 3))]

/-- `miqpErratumFineClusters` satisfies `IsChronologicalClustering`. -/
theorem isChronologicalClustering_miqpErratumFineClusters :
    IsChronologicalClustering miqpErratumFineClusters where
  nonempty k := by fin_cases k <;> simp [miqpErratumFineClusters]
  cover t := by fin_cases t <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]
  chronological := by decide

/-- `miqpErratumFineClusters` is a chronological refinement of `miqpErratumClusters`. -/
theorem isClusterRefinement_miqpErratum_fine :
    IsClusterRefinement miqpErratumClusters miqpErratumFineClusters := by
  intro k₂
  fin_cases k₂
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private lemma miqpErratumFineClusters_size (k : Fin 3) :
    clusterSize miqpErratumFineClusters k = 1 := by
  fin_cases k <;> (rw [clusterSize_apply]; decide)

private lemma miqpErratumFineClusters_avg (f : Fin 3 → ℝ) (k : Fin 3) :
    clusterAvg miqpErratumFineClusters f k = f k := by
  rw [clusterAvg_apply, miqpErratumFineClusters_size k, smul_eq_mul]
  fin_cases k <;> simp [miqpErratumFineClusters]

/-- Aggregated decision on the singleton refinement `miqpErratumFineClusters` corresponding to
`miqpErratumFullMin`. -/
noncomputable def miqpErratumFineMin : AggDecision 1 1 3 :=
  aggregateDecision miqpErratumFineClusters isChronologicalClustering_miqpErratumFineClusters
    miqpErratumFullMin

/-- `miqpErratumFineMin` belongs to
`aggFeasibleSet miqpErratumProgram miqpErratumFineClusters`. -/
theorem isAggFeasible_miqpErratumFineMin :
    miqpErratumFineMin ∈ aggFeasibleSet miqpErratumProgram miqpErratumFineClusters :=
  aggregateDecision_mem_aggFeasibleSet isChronologicalClustering_miqpErratumFineClusters
    isFullFeasible_miqpErratumFullMin

private def fineAggToFull {G N : ℕ} (zHat : AggDecision G N 3) : FullDecision G N 3 where
  xP := zHat.xP
  xS := zHat.xS
  b := zHat.b
  p := zHat.p
  s := zHat.s
  pC := zHat.pC
  pD := zHat.pD
  dNs := zHat.dNs

private lemma fineAggToFull_feasible (zHat : AggDecision 1 1 3)
    (hzHat : zHat ∈ aggFeasibleSet miqpErratumProgram miqpErratumFineClusters) :
    fineAggToFull zHat ∈ fullFeasibleSet miqpErratumProgram := by
  rw [mem_aggFeasibleSet_iff, isAggFeasible_iff] at hzHat
  rw [mem_fullFeasibleSet_iff, isFullFeasible_iff]
  refine ⟨?_, hzHat.2⟩
  rcases hzHat.1 with ⟨hxp, hxs, hb, hpc, hpd, hd, hbal, hst, hinit, hpow, hsto, hgen, hinv⟩
  refine ⟨hxp, hxs, hb, hpc, hpd, hd, ?_, ?_, hinit, hpow, hsto, ?_, hinv⟩
  · intro t; have h := hbal t; rwa [miqpErratumFineClusters_avg] at h
  · intro t; have h := hst t; rwa [miqpErratumFineClusters_size, Nat.cast_one, one_mul] at h
  · intro t
    have hg := hgen t
    refine ⟨hg.1, fun g ↦ ?_⟩
    have h2 := hg.2 g
    rw [Pi.mul_apply, clusterAvg_pi_apply, miqpErratumFineClusters_avg] at h2
    change zHat.p t g ≤ miqpErratumProgram.capFactor t g * zHat.xP g
    linarith

/-- Exact literal aggregated MIQP objective value `21 / 20` on `miqpErratumFineMin`. -/
theorem aggMIQPObj_miqpErratumFineMin :
    aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef miqpErratumFineMin = 21 / 20 := by
  rw [aggMIQPObj_apply, miqpErratumFineMin, aggMILPObj_aggregateDecision_eq,
    fullMILPObj_miqpErratumFullMin]
  have hQuad : (∑ k : Fin 3, (clusterSize miqpErratumFineClusters k : ℝ) *
      ‖(WithLp.toLp 2 ((storagePenaltyMatrix 1 1).mulVec
          ((aggregateDecision miqpErratumFineClusters
            isChronologicalClustering_miqpErratumFineClusters miqpErratumFullMin).zOp k) -
        clusterAvg miqpErratumFineClusters miqpErratumZRef k) :
        EuclideanSpace ℝ (Fin 1))‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hRef : clusterAvg miqpErratumFineClusters miqpErratumZRef k = miqpErratumZRef k := by
      ext i; rw [clusterAvg_pi_apply, miqpErratumFineClusters_avg]
    have hS : (aggregateDecision miqpErratumFineClusters
        isChronologicalClustering_miqpErratumFineClusters miqpErratumFullMin).s k.castSucc =
        miqpErratumFullMin.s k.castSucc := by
      rw [aggregateDecision_s, aggregateState_castSucc]
      congr 1; ext
      fin_cases k <;> exact congrArg Fin.val (by decide : _ = _)
    have hQ : (storagePenaltyMatrix 1 1).mulVec
        ((aggregateDecision miqpErratumFineClusters
          isChronologicalClustering_miqpErratumFineClusters miqpErratumFullMin).zOp k) =
        miqpErratumFullMin.s k.castSucc := by
      rw [AggDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec, hS]
    have hEq : miqpErratumFullMin.s k.castSucc = miqpErratumZRef k := by
      fin_cases k <;> rfl
    rw [hQ, hRef, hEq, sub_self]; simp
  rw [hQuad, add_zero]

/-- Global optimality of `miqpErratumFineMin` on
`aggFeasibleSet miqpErratumProgram miqpErratumFineClusters`. -/
theorem isMinOn_miqpErratumFineMin :
    IsMinOn (aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
        miqpErratumZRef)
      (aggFeasibleSet miqpErratumProgram miqpErratumFineClusters) miqpErratumFineMin := by
  intro zHat hzHat
  change aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef miqpErratumFineMin ≤
    aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef zHat
  rw [aggMIQPObj_miqpErratumFineMin]
  have hFull := isMinOn_miqpErratumFullMin (fineAggToFull_feasible zHat hzHat)
  change fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
      miqpErratumFullMin ≤
    fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
      (fineAggToFull zHat) at hFull
  rw [fullMIQPObj_miqpErratumFullMin] at hFull
  have hObjEq : fullMIQPObj miqpErratumProgram (storagePenaltyMatrix 1 1) miqpErratumZRef
      (fineAggToFull zHat) =
      aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
        miqpErratumZRef zHat := by
    rw [fullMIQPObj_apply, aggMIQPObj_apply, fullMILPObj_apply, aggMILPObj_apply]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [miqpErratumFineClusters_size k, Nat.cast_one, one_mul]; rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [miqpErratumFineClusters_size k, Nat.cast_one, one_mul]
      have hQFull : (storagePenaltyMatrix 1 1).mulVec ((fineAggToFull zHat).zOp k) =
          zHat.s k.castSucc := by
        rw [FullDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]; rfl
      have hQ : (storagePenaltyMatrix 1 1).mulVec (zHat.zOp k) = zHat.s k.castSucc := by
        rw [AggDecision.zOp_def, storagePenaltyMatrix_mulVec_opVec]
      have hRef : clusterAvg miqpErratumFineClusters miqpErratumZRef k = miqpErratumZRef k := by
        ext i; rw [clusterAvg_pi_apply, miqpErratumFineClusters_avg]
      rw [hQFull, hQ, hRef]
  linarith

/-- Strict MIQP non-monotonicity under exact chronological refinement: `miqpErratumFineClusters`
refines `miqpErratumClusters`, yet the optimal literal initial-state aggregated MIQP value
strictly drops from `47 / 40` to `21 / 20` under `storagePenaltyMatrix 1 1`. -/
theorem miqpErratum_refinement_strict_decrease :
    IsChronologicalClustering miqpErratumClusters ∧
      IsChronologicalClustering miqpErratumFineClusters ∧
      IsClusterRefinement miqpErratumClusters miqpErratumFineClusters ∧
      sInf (aggMIQPObj miqpErratumProgram miqpErratumFineClusters (storagePenaltyMatrix 1 1)
          miqpErratumZRef '' aggFeasibleSet miqpErratumProgram miqpErratumFineClusters) <
        sInf (aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
          miqpErratumZRef '' aggFeasibleSet miqpErratumProgram miqpErratumClusters) := by
  have hCoarse : sInf (aggMIQPObj miqpErratumProgram miqpErratumClusters (storagePenaltyMatrix 1 1)
      miqpErratumZRef '' aggFeasibleSet miqpErratumProgram miqpErratumClusters) = 47 / 40 := by
    rw [Optimization.sInf_eq_value_of_isMinOn isMinOn_miqpErratumAggMin
      isAggFeasible_miqpErratumAggMin, aggMIQPObj_miqpErratumAggMin]
  have hFine : sInf (aggMIQPObj miqpErratumProgram miqpErratumFineClusters
      (storagePenaltyMatrix 1 1) miqpErratumZRef ''
        aggFeasibleSet miqpErratumProgram miqpErratumFineClusters) = 21 / 20 := by
    rw [Optimization.sInf_eq_value_of_isMinOn isMinOn_miqpErratumFineMin
      isAggFeasible_miqpErratumFineMin, aggMIQPObj_miqpErratumFineMin]
  refine ⟨isChronologicalClustering_miqpErratumClusters,
    isChronologicalClustering_miqpErratumFineClusters, isClusterRefinement_miqpErratum_fine, ?_⟩
  rw [hCoarse, hFine]; norm_num

end MIQPRefinementCounterexample

end Papers.arxiv_2510_09357
