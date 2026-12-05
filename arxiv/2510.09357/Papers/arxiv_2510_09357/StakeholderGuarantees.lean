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

public import Papers.arxiv_2510_09357.StakeholderMetrics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End TSA Stakeholder Metric Guarantees, Counterexamples, and Benchmark

Wires stakeholder-specific metric optimization programs and no-regret interval bounds directly to
the Time Series Aggregation (TSA) loop (`tsaRun` and `tsaTerminationIter`), constructs strict
fixed-binary maximization counterexamples, and certifies concrete metric evaluations on
`benchmarkProgram` under standard Lean axioms:

1. **End-to-end TSA loop wiring**: nonemptiness via incumbent warm-start, iterative interval
   narrowing (`monotone_sInf_milpMetric_tsaRun`, `antitone_sSup_milpMetric_tsaRun`,
   `monotone_sInf_stoCap_milp_tsaRun`, `antitone_sSup_stoCap_milp_tsaRun`), and no-regret
   generator/storage capacity brackets across `tsaRun` and at `tsaTerminationIter` for MILP,
   state-independent MIQP, and cluster-average-state MIQP.
2. **Sharpness counterexamples**: `counterexampleProgram` (`G = 2`, `N = 1`, `T = 1`) with two
   symmetric global optima proving that fixing binary variables in stakeholder-metric
   maximization can strictly underestimate both `M zStar` and `M^UB`
   (`exists_fixedBinary_metric_max_lt_opt_MILP`, `exists_fixedBinary_metric_max_lt_opt_MIQP`).
3. **Benchmark inhabitation**: `benchmarkFullDecision_mem_milpMetricFeasibleSet` on
   `benchmarkProgram`.

## Main declarations

- **TSA loop wiring**: `monotone_sInf_milpMetric_tsaRun`, `antitone_sSup_milpMetric_tsaRun`,
  `milpMetricFeasibleSet_nonempty_of_tsaRun`, `monotone_sInf_stoCap_milp_tsaRun`,
  `antitone_sSup_stoCap_milp_tsaRun`, `noRegret_genCap_milp_tsaRun`, `noRegret_stoCap_milp_tsaRun`,
  `noRegret_genCap_milp_tsaTerminationIter`, `noRegret_stoCap_milp_tsaTerminationIter`,
  `miqpMetricFeasibleSet_nonempty_of_tsaRun`, `noRegret_genCap_miqp_tsaRun`,
  `noRegret_stoCap_miqp_tsaRun`, `noRegret_stoCap_miqp_tsaTerminationIter`,
  `miqpMetricFeasibleSet_nonempty_of_tsaRun_avgState`, `noRegret_genCap_miqp_avgState_tsaRun`,
  `noRegret_stoCap_miqp_avgState_tsaRun`.
- **Counterexamples & benchmark**: `counterexampleProgram`, `counterexampleSol₁`,
  `counterexampleSol₂`, `isFullFeasible_counterexampleSol₁`, `isFullFeasible_counterexampleSol₂`,
  `counterexample_isMinOn_MILP`, `exists_fixedBinary_metric_max_lt_opt_MILP`,
  `exists_fixedBinary_metric_max_lt_opt_MIQP`, `benchmarkFullDecision_mem_milpMetricFeasibleSet`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.09357v1`),
Sections 2.7 and 3.3: `\label{subsec:what_are_we_clustering_for}`, and
`\label{subsec:what_are_we_clustering_for_results}`.

## Formalization Notes

`\label{subsec:what_are_we_clustering_for}` claims that fixing binary variables in
`\label{metric_max_MILP}` / `\label{metric_max_MIQP}` (e.g., from `\label{alg:TSA_algorithm}`)
gives an upper bound on maximization. Restricting variables yields an inner lower bound on
maximization and can strictly underestimate `M^UB` and `M zStar`
(`exists_fixedBinary_metric_max_lt_opt_MILP`, `exists_fixedBinary_metric_max_lt_opt_MIQP`).
-/

@[expose] public section

namespace Papers.arxiv_2510_09357

/-! ### Stakeholder metric guarantees wired to the iterative TSA loop -/

section Algorithm1MetricWiring

variable {G N T R : ℕ}

/-- Monotonicity of `sInf` of any bounded stakeholder metric across positive iterations of `tsaRun`.
-/
theorem monotone_sInf_milpMetric_tsaRun {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    (K0 rho : ℕ) (lbCands : ℕ → ℝ) (zCands : ℕ → FullDecision G N T)
    (hNe : ∀ i : ℕ,
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      (milpMetricFeasibleSet P st.lb st.ub).Nonempty)
    (hBdd : ∀ i : ℕ,
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      BddBelow (M '' milpMetricFeasibleSet P st.lb st.ub)) :
    Monotone (fun i : ℕ ↦
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      sInf (M '' milpMetricFeasibleSet P st.lb st.ub)) :=
  monotone_sInf_milpMetric_seq M
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho lbCands zCands (Nat.succ_pos a)
      (Nat.succ_le_succ hab)).1)
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho lbCands zCands (Nat.succ_pos a)
      (Nat.succ_le_succ hab)).2) hNe hBdd

/-- Antitonicity of `sSup` of any bounded stakeholder metric across positive iterations of `tsaRun`.
-/
theorem antitone_sSup_milpMetric_tsaRun {P : GEPProgram G N T} (M : FullDecision G N T → ℝ)
    (K0 rho : ℕ) (lbCands : ℕ → ℝ) (zCands : ℕ → FullDecision G N T)
    (hNe : ∀ i : ℕ,
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      (milpMetricFeasibleSet P st.lb st.ub).Nonempty)
    (hBdd : ∀ i : ℕ,
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      BddAbove (M '' milpMetricFeasibleSet P st.lb st.ub)) :
    Antitone (fun i : ℕ ↦
      let st := tsaRun (fullMILPObj P) K0 rho lbCands zCands (i + 1)
      sSup (M '' milpMetricFeasibleSet P st.lb st.ub)) :=
  antitone_sSup_milpMetric_seq M
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho lbCands zCands (Nat.succ_pos a)
      (Nat.succ_le_succ hab)).1)
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho lbCands zCands (Nat.succ_pos a)
      (Nat.succ_le_succ hab)).2) hNe hBdd

section MILPAlgorithmWiring
variable {P : GEPProgram G N T} (K0 rho : ℕ)
  (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
  (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
  (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
  (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
  (hMinAgg : ∀ i : ℕ, IsMinOn (aggMILPObj P (clusters i)) (aggFeasibleSet P (clusters i)) (zHat i))
  (zCand : ℕ → FullDecision G N T)
  (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
  {zStar : FullDecision G N T} (hzStar : zStar ∈ fullFeasibleSet P)
  (hMinFull : IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar)

include hC hzHat hMinAgg hzSub hzStar hMinFull

/-- At every positive iteration `m` of the MILP TSA loop `tsaRun`, the incumbent `(run m).zBest`
warm-starts and witnesses nonemptiness of `milpMetricFeasibleSet P (run m).lb (run m).ub`. -/
theorem milpMetricFeasibleSet_nonempty_of_tsaRun {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMILPObj P) K0 rho (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
    (run m).zBest ∈ milpMetricFeasibleSet P (run m).lb (run m).ub ∧
      (milpMetricFeasibleSet P (run m).lb (run m).ub).Nonempty := by
  intro run
  obtain ⟨_, hzBest, _, hObj, hLb, hUb, _⟩ :=
    tsaRun_milp_sound K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzStar hMinFull m hm
  have hMem : (run m).zBest ∈ milpMetricFeasibleSet P (run m).lb (run m).ub :=
    ⟨hzBest, by rw [hObj]; exact hLb.trans hUb, hObj.le⟩
  exact ⟨hMem, ⟨(run m).zBest, hMem⟩⟩

/-- Monotonic tightening of the storage-capacity lower bound across positive iterations of the MILP
TSA loop `tsaRun`. -/
theorem monotone_sInf_stoCap_milp_tsaRun (n : Fin N) :
    let run := tsaRun (fullMILPObj P) K0 rho (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
    Monotone (fun i : ℕ ↦
      sInf (stoCapMetric n '' milpMetricFeasibleSet P (run (i + 1)).lb (run (i + 1)).ub)) :=
  monotone_sInf_stoCap_milp_seq n
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho _ zCand (Nat.succ_pos a) (Nat.succ_le_succ hab)).1)
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho _ zCand (Nat.succ_pos a) (Nat.succ_le_succ hab)).2)
    fun i ↦ (milpMetricFeasibleSet_nonempty_of_tsaRun K0 rho clusters hC zHat hzHat hMinAgg zCand
      hzSub hzStar hMinFull (Nat.succ_pos i)).2

/-- Antitone tightening of the storage-capacity upper bound across positive iterations of the MILP
TSA loop `tsaRun`. -/
theorem antitone_sSup_stoCap_milp_tsaRun (n : Fin N) :
    let run := tsaRun (fullMILPObj P) K0 rho (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
    Antitone (fun i : ℕ ↦
      sSup (stoCapMetric n '' milpMetricFeasibleSet P (run (i + 1)).lb (run (i + 1)).ub)) :=
  antitone_sSup_stoCap_milp_seq n
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho _ zCand (Nat.succ_pos a) (Nat.succ_le_succ hab)).1)
    (fun a _ hab ↦ (tsaRun_mono_bounds _ K0 rho _ zCand (Nat.succ_pos a) (Nat.succ_le_succ hab)).2)
    fun i ↦ (milpMetricFeasibleSet_nonempty_of_tsaRun K0 rho clusters hC zHat hzHat hMinAgg zCand
      hzSub hzStar hMinFull (Nat.succ_pos i)).2

/-- No-regret generator-capacity bracket at every positive iteration `m` of the MILP TSA loop
`tsaRun`. -/
theorem noRegret_genCap_milp_tsaRun (g : Fin G) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMILPObj P) K0 rho (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
    sInf (genCapMetric g '' milpMetricFeasibleSet P (run m).lb (run m).ub) ≤ zStar.xP g ∧
      zStar.xP g ≤ sSup (genCapMetric g '' milpMetricFeasibleSet P (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_milp_sound K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzStar hMinFull m hm
  have hSub := (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P (run m).lb (run m).ub).trans
    (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_milp (genCapMetric g) ⟨hzStar, hLb, hUb⟩
    (bddBelow_image_genCapMetric_of_subset_lpRelax hSub g)
    (bddAbove_image_genCapMetric_of_subset_lpRelax hSub g)

/-- No-regret storage-capacity bracket at every positive iteration `m` of the MILP TSA loop
`tsaRun`. -/
theorem noRegret_stoCap_milp_tsaRun (n : Fin N) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMILPObj P) K0 rho (fun i ↦ aggMILPObj P (clusters i) (zHat i)) zCand
    sInf (stoCapMetric n '' milpMetricFeasibleSet P (run m).lb (run m).ub) ≤ zStar.xS n ∧
      zStar.xS n ≤ sSup (stoCapMetric n '' milpMetricFeasibleSet P (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_milp_sound K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzStar hMinFull m hm
  have hSub := (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet P (run m).lb (run m).ub).trans
    (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_milp (stoCapMetric n) ⟨hzStar, hLb, hUb⟩
    (bddBelow_image_stoCapMetric_of_subset_lpRelax hSub n)
    (bddAbove_image_stoCapMetric_of_subset_lpRelax hSub n)

/-- No-regret generator-capacity bracket upon termination of `tsaTerminationIter` (MILP). -/
theorem noRegret_genCap_milp_tsaTerminationIter (g : Fin G) (epsThr : ℝ) (maxIter : ℕ) :
    let lbCands := fun i ↦ aggMILPObj P (clusters i) (zHat i)
    let m := tsaTerminationIter (fullMILPObj P) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMILPObj P) K0 rho lbCands zCand m
    sInf (genCapMetric g '' milpMetricFeasibleSet P st.lb st.ub) ≤ zStar.xP g ∧
      zStar.xP g ≤ sSup (genCapMetric g '' milpMetricFeasibleSet P st.lb st.ub) := by
  intro lbCands m st
  have hm := (tsaTerminationIter_spec (fullMILPObj P) K0 rho lbCands zCand epsThr maxIter).1
  exact noRegret_genCap_milp_tsaRun K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzStar
    hMinFull g hm

/-- No-regret storage-capacity bracket upon termination of the bounded MILP TSA loop
`tsaTerminationIter`. -/
theorem noRegret_stoCap_milp_tsaTerminationIter (n : Fin N) (epsThr : ℝ) (maxIter : ℕ) :
    let lbCands := fun i ↦ aggMILPObj P (clusters i) (zHat i)
    let m := tsaTerminationIter (fullMILPObj P) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMILPObj P) K0 rho lbCands zCand m
    sInf (stoCapMetric n '' milpMetricFeasibleSet P st.lb st.ub) ≤ zStar.xS n ∧
      zStar.xS n ≤ sSup (stoCapMetric n '' milpMetricFeasibleSet P st.lb st.ub) := by
  intro lbCands m st
  have hm := (tsaTerminationIter_spec (fullMILPObj P) K0 rho lbCands zCand epsThr maxIter).1
  exact noRegret_stoCap_milp_tsaRun K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzStar
    hMinFull n hm
end MILPAlgorithmWiring

section MIQPAlgorithmWiring
variable {P : GEPProgram G N T} {A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ}
  (hA : IsStateIndependentMatrix A) (zRef : Fin T → Fin R → ℝ) (K0 rho : ℕ)
  (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
  (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
  (zHat : (i : ℕ) → AggDecision G N (K0 + i * rho))
  (hzHat : ∀ i : ℕ, zHat i ∈ aggFeasibleSet P (clusters i))
  (hMinAgg : ∀ i : ℕ,
    IsMinOn (aggMIQPObj P (clusters i) A zRef) (aggFeasibleSet P (clusters i)) (zHat i))
  (zCand : ℕ → FullDecision G N T)
  (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (zHat i).b)
  {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
  (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)

include hA hC hzHat hMinAgg hzSub hzBarStar hMinFull

/-- At every positive iteration `m` of the MIQP TSA loop `tsaRun` under
`IsStateIndependentMatrix A`, the incumbent `(run m).zBest` witnesses nonemptiness of
`miqpMetricFeasibleSet`. -/
theorem miqpMetricFeasibleSet_nonempty_of_tsaRun {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand
    (run m).zBest ∈ miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub ∧
      (miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub).Nonempty := by
  intro run
  obtain ⟨_, hzBest, _, hObj, hLb, hUb, _⟩ :=
    tsaRun_miqp_sound hA zRef K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzBarStar hMinFull
      m hm
  have hMem : (run m).zBest ∈ miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub :=
    ⟨hzBest, by rw [hObj]; exact hLb.trans hUb, hObj.le⟩
  exact ⟨hMem, ⟨(run m).zBest, hMem⟩⟩

/-- No-regret generator-capacity bracket at every positive iteration `m` of the MIQP TSA loop
`tsaRun` under `IsStateIndependentMatrix A`. -/
theorem noRegret_genCap_miqp_tsaRun (g : Fin G) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand
    sInf (genCapMetric g '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) ≤
        zBarStar.xP g ∧
      zBarStar.xP g ≤
        sSup (genCapMetric g '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_miqp_sound hA zRef K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzBarStar hMinFull
      m hm
  have hSub :=
    (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef (run m).lb (run m).ub).trans
      (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_miqp A zRef (genCapMetric g) ⟨hzBarStar, hLb, hUb⟩
    (bddBelow_image_genCapMetric_of_subset_lpRelax hSub g)
    (bddAbove_image_genCapMetric_of_subset_lpRelax hSub g)

/-- No-regret storage-capacity bracket at every positive iteration `m` of the MIQP TSA loop
`tsaRun` under `IsStateIndependentMatrix A`. -/
theorem noRegret_stoCap_miqp_tsaRun (n : Fin N) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)) zCand
    sInf (stoCapMetric n '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) ≤
        zBarStar.xS n ∧
      zBarStar.xS n ≤
        sSup (stoCapMetric n '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_miqp_sound hA zRef K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub hzBarStar hMinFull
      m hm
  have hSub :=
    (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef (run m).lb (run m).ub).trans
      (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_miqp A zRef (stoCapMetric n) ⟨hzBarStar, hLb, hUb⟩
    (bddBelow_image_stoCapMetric_of_subset_lpRelax hSub n)
    (bddAbove_image_stoCapMetric_of_subset_lpRelax hSub n)

/-- No-regret storage-capacity bracket upon termination of `tsaTerminationIter` (MIQP under
`IsStateIndependentMatrix A`). -/
theorem noRegret_stoCap_miqp_tsaTerminationIter (n : Fin N) (epsThr : ℝ) (maxIter : ℕ) :
    let lbCands := fun i ↦ aggMIQPObj P (clusters i) A zRef (zHat i)
    let m := tsaTerminationIter (fullMIQPObj P A zRef) K0 rho lbCands zCand epsThr maxIter
    let st := tsaRun (fullMIQPObj P A zRef) K0 rho lbCands zCand m
    sInf (stoCapMetric n '' miqpMetricFeasibleSet P A zRef st.lb st.ub) ≤ zBarStar.xS n ∧
      zBarStar.xS n ≤ sSup (stoCapMetric n '' miqpMetricFeasibleSet P A zRef st.lb st.ub) := by
  intro lbCands m st
  have hm := (tsaTerminationIter_spec (fullMIQPObj P A zRef) K0 rho lbCands zCand epsThr maxIter).1
  exact noRegret_stoCap_miqp_tsaRun hA zRef K0 rho clusters hC zHat hzHat hMinAgg zCand hzSub
    hzBarStar hMinFull n hm
end MIQPAlgorithmWiring

section AvgStateMIQPAlgorithmWiring
variable {P : GEPProgram G N T} (A : Matrix (Fin R) (Fin (G + 3 * N + 1)) ℝ)
  (zRef : Fin T → Fin R → ℝ) (K0 rho : ℕ)
  (clusters : (i : ℕ) → Fin (K0 + i * rho) → Finset (Fin T))
  (hC : ∀ i : ℕ, IsChronologicalClustering (clusters i))
  (wHat : (i : ℕ) → AggAvgStateDecision G N (K0 + i * rho))
  (hwHat : ∀ i : ℕ, wHat i ∈ aggAvgStateFeasibleSet P (clusters i))
  (hMinAgg : ∀ i : ℕ, IsMinOn (aggAvgStateMIQPObj P (clusters i) A zRef)
    (aggAvgStateFeasibleSet P (clusters i)) (wHat i))
  (zCand : ℕ → FullDecision G N T)
  (hzSub : ∀ i : ℕ, zCand i ∈ fullFixedBinaryFeasibleSet P (wHat i).base.b)
  {zBarStar : FullDecision G N T} (hzBarStar : zBarStar ∈ fullFeasibleSet P)
  (hMinFull : IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zBarStar)

include hC hwHat hMinAgg hzSub hzBarStar hMinFull

/-- At every positive iteration `m` of the cluster-average-state MIQP TSA loop `tsaRun` (arbitrary
`A`), the incumbent `(run m).zBest` witnesses nonemptiness of `miqpMetricFeasibleSet`. -/
theorem miqpMetricFeasibleSet_nonempty_of_tsaRun_avgState {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand
    (run m).zBest ∈ miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub ∧
      (miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub).Nonempty := by
  intro run
  obtain ⟨_, hzBest, _, hObj, hLb, hUb, _⟩ :=
    tsaRun_miqp_avgState_sound A zRef K0 rho clusters hC wHat hwHat hMinAgg zCand hzSub hzBarStar
      hMinFull m hm
  have hMem : (run m).zBest ∈ miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub :=
    ⟨hzBest, by rw [hObj]; exact hLb.trans hUb, hObj.le⟩
  exact ⟨hMem, ⟨(run m).zBest, hMem⟩⟩

/-- No-regret generator-capacity bracket at every positive iteration `m` of the
cluster-average-state MIQP TSA loop `tsaRun` (arbitrary `A`). -/
theorem noRegret_genCap_miqp_avgState_tsaRun (g : Fin G) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand
    sInf (genCapMetric g '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) ≤
        zBarStar.xP g ∧
      zBarStar.xP g ≤
        sSup (genCapMetric g '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_miqp_avgState_sound A zRef K0 rho clusters hC wHat hwHat hMinAgg zCand hzSub hzBarStar
      hMinFull m hm
  have hSub :=
    (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef (run m).lb (run m).ub).trans
      (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_miqp A zRef (genCapMetric g) ⟨hzBarStar, hLb, hUb⟩
    (bddBelow_image_genCapMetric_of_subset_lpRelax hSub g)
    (bddAbove_image_genCapMetric_of_subset_lpRelax hSub g)

/-- No-regret storage-capacity bracket at every positive iteration `m` of the cluster-average-state
MIQP TSA loop `tsaRun` (arbitrary `A`). -/
theorem noRegret_stoCap_miqp_avgState_tsaRun (n : Fin N) {m : ℕ} (hm : 0 < m) :
    let run := tsaRun (fullMIQPObj P A zRef) K0 rho
      (fun i ↦ aggAvgStateMIQPObj P (clusters i) A zRef (wHat i)) zCand
    sInf (stoCapMetric n '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) ≤
        zBarStar.xS n ∧
      zBarStar.xS n ≤
        sSup (stoCapMetric n '' miqpMetricFeasibleSet P A zRef (run m).lb (run m).ub) := by
  intro run
  obtain ⟨_, _, _, _, hLb, hUb, _⟩ :=
    tsaRun_miqp_avgState_sound A zRef K0 rho clusters hC wHat hwHat hMinAgg zCand hzSub hzBarStar
      hMinFull m hm
  have hSub :=
    (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet P A zRef (run m).lb (run m).ub).trans
      (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet P A zRef (run m).lb (run m).ub)
  exact sInf_le_metric_le_sSup_miqp A zRef (stoCapMetric n) ⟨hzBarStar, hLb, hUb⟩
    (bddBelow_image_stoCapMetric_of_subset_lpRelax hSub n)
    (bddAbove_image_stoCapMetric_of_subset_lpRelax hSub n)
end AvgStateMIQPAlgorithmWiring

end Algorithm1MetricWiring

/-! ### Fixed-binary maximization counterexample and benchmark inhabitation -/

section CounterexampleAndBenchmark
/-- Strictly positive symmetric two-generator, one-storage, single-period GEP instance
(`G = 2`, `N = 1`, `T = 1`) with two distinct optimal capacity investments achieving cost `11`. -/
noncomputable def counterexampleProgram : GEPProgram 2 1 1 :=
  { cInv := ![10, 10, 10], cP := ![1, 1], cNs := 100, delta := 1, etaC := ![1], etaD := ![1],
    sInit := ![0], pCLower := ![0], pCUpper := ![1], pDLower := ![0], pDUpper := ![1],
    xLower := ![1, 1, 1], xUpper := ![2, 2, 2], demand := ![1], capFactor := ![![1, 1]] }

/-- First optimal schedule investing solely in generator `0`. -/
noncomputable def counterexampleSol₁ : FullDecision 2 1 1 :=
  { xP := ![1, 0], xS := ![0], b := ![1, 0, 0], p := ![![1, 0]], s := ![![0], ![0]],
    pC := ![![0]], pD := ![![0]], dNs := ![0] }

/-- Second optimal schedule investing solely in generator `1`. -/
noncomputable def counterexampleSol₂ : FullDecision 2 1 1 :=
  { xP := ![0, 1], xS := ![0], b := ![0, 1, 0], p := ![![0, 1]], s := ![![0], ![0]],
    pC := ![![0]], pD := ![![0]], dNs := ![0] }

private theorem isFullFeasible_counterexampleSol_of_spec (xP : Fin 2 → ℝ) (b : Fin 3 → ℝ)
    (p : Fin 1 → Fin 2 → ℝ) (hxP : ∀ g, 0 ≤ xP g) (hb0 : ∀ i, 0 ≤ b i)
    (hbBin : Optimization.IsBinaryVec b) (hBal : p 0 0 + p 0 1 = 1)
    (hp0 : ∀ g, 0 ≤ p 0 g ∧ p 0 g ≤ xP g)
    (hInv : ∀ i, b i * counterexampleProgram.xLower i ≤ concatCap xP ![0] i ∧
      concatCap xP ![0] i ≤ b i * counterexampleProgram.xUpper i) :
    IsFullFeasible counterexampleProgram
      { xP := xP, xS := ![0], b := b, p := p, s := ![![0], ![0]], pC := ![![0]],
        pD := ![![0]], dNs := ![0] } := by
  rw [isFullFeasible_iff]
  refine ⟨⟨hxP, fun n ↦ by fin_cases n; norm_num, hb0,
    fun t n ↦ by fin_cases t; fin_cases n; norm_num,
    fun t n ↦ by fin_cases t; fin_cases n; norm_num, fun t ↦ by fin_cases t; norm_num,
    fun t ↦ by fin_cases t; simpa [Fin.sum_univ_two, counterexampleProgram] using hBal,
    fun t ↦ by fin_cases t; ext n; fin_cases n; simp [counterexampleProgram],
    by ext n; fin_cases n; simp [counterexampleProgram], ?_, ?_, ?_, ?_⟩, hbBin⟩
  · intro t; fin_cases t
    rw [GEPProgram.pSLower_def, GEPProgram.pSUpper_def, FullDecision.pS_def,
      concatStoPower_le_concatStoPower_iff, concatStoPower_le_concatStoPower_iff]
    refine ⟨⟨fun n ↦ ?_, fun n ↦ ?_⟩, ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
      (fin_cases n; norm_num [counterexampleProgram])
  · intro t; fin_cases t <;> refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩ <;>
      (fin_cases n; norm_num [counterexampleProgram])
  · intro t; fin_cases t; refine ⟨fun g ↦ (hp0 g).1, fun g ↦ ?_⟩
    fin_cases g <;> simpa [counterexampleProgram] using (hp0 _).2
  · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (rw [FullDecision.x_def]; first | exact (hInv i).1 | exact (hInv i).2)

/-- Feasibility of `counterexampleSol₁` for `counterexampleProgram`. -/
theorem isFullFeasible_counterexampleSol₁ :
    IsFullFeasible counterexampleProgram counterexampleSol₁ :=
  isFullFeasible_counterexampleSol_of_spec ![1, 0] ![1, 0, 0] ![![1, 0]]
    (fun g ↦ by fin_cases g <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> [exact Optimization.isBinary_one;
      exact Optimization.isBinary_zero; exact Optimization.isBinary_zero])
    (by norm_num) (fun g ↦ by fin_cases g <;> norm_num) fun i ↦ by
      fin_cases i <;> norm_num [concatCap_def, Fin.append, Fin.addCases, counterexampleProgram]

/-- Feasibility of `counterexampleSol₂` for `counterexampleProgram`. -/
theorem isFullFeasible_counterexampleSol₂ :
    IsFullFeasible counterexampleProgram counterexampleSol₂ :=
  isFullFeasible_counterexampleSol_of_spec ![0, 1] ![0, 1, 0] ![![0, 1]]
    (fun g ↦ by fin_cases g <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> [exact Optimization.isBinary_zero;
      exact Optimization.isBinary_one; exact Optimization.isBinary_zero])
    (by norm_num) (fun g ↦ by fin_cases g <;> norm_num) fun i ↦ by
      fin_cases i <;> norm_num [concatCap_def, Fin.append, Fin.addCases, counterexampleProgram]

private theorem counterexample_fullMILPObj_ge_eleven {z : FullDecision 2 1 1}
    (hz : z ∈ fullFeasibleSet counterexampleProgram) :
    11 ≤ fullMILPObj counterexampleProgram z := by
  have hc := hz.1
  have hInit : z.s 0 0 = 0 := congrFun hc.storage_init 0
  have hState := congrFun (hc.storage_state 0) 0
  have hS1Nonneg : 0 ≤ z.s 1 0 := (hc.storage_limits 1).1 0
  have hBal := hc.power_balance 0
  have hGen := hc.gen_limits 0
  have hp0Nonneg : 0 ≤ z.p 0 0 := hGen.1 0
  have hp1Nonneg : 0 ≤ z.p 0 1 := hGen.1 1
  have hp0Le : z.p 0 0 ≤ z.xP 0 := by simpa [counterexampleProgram] using hGen.2 0
  have hp1Le : z.p 0 1 ≤ z.xP 1 := by simpa [counterexampleProgram] using hGen.2 1
  have hxSNonneg : 0 ≤ z.xS 0 := hc.xS_nonneg 0
  have hdNsNonneg : 0 ≤ z.dNs 0 := hc.dNs_nonneg 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, counterexampleProgram, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.mul_apply, smul_eq_mul, one_mul, Matrix.cons_val_zero] at hInit hState hBal
  change z.s 1 0 = z.s 0 0 + (z.pC 0 0 - z.pD 0 0) at hState
  have hLoad : 1 ≤ z.p 0 0 + z.p 0 1 + z.dNs 0 := by linarith
  rw [fullMILPObj_apply, FullDecision.x_def, dotProduct_concatCap]
  simp only [dotProduct, capGen_apply, capSto_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    counterexampleProgram]
  have h0 : (Fin.castAdd 1 (0 : Fin 2) : Fin 3) = 0 := rfl
  have h1 : (Fin.castAdd 1 (1 : Fin 2) : Fin 3) = 1 := rfl
  have h2 : (Fin.natAdd 2 (0 : Fin 1) : Fin 3) = 2 := rfl
  rw [h0, h1, h2]; norm_num; nlinarith

/-- Global MILP optimality of `counterexampleSol₁` and `counterexampleSol₂` with cost `11`. -/
theorem counterexample_isMinOn_MILP :
    IsMinOn (fullMILPObj counterexampleProgram) (fullFeasibleSet counterexampleProgram)
      counterexampleSol₁ ∧
      IsMinOn (fullMILPObj counterexampleProgram) (fullFeasibleSet counterexampleProgram)
        counterexampleSol₂ ∧
      fullMILPObj counterexampleProgram counterexampleSol₁ = 11 ∧
      fullMILPObj counterexampleProgram counterexampleSol₂ = 11 := by
  have h1 : fullMILPObj counterexampleProgram counterexampleSol₁ = 11 := by
    rw [fullMILPObj_apply, FullDecision.x_def, dotProduct_concatCap]
    simp [dotProduct, capGen_apply, capSto_apply, Fin.sum_univ_two, counterexampleProgram,
      counterexampleSol₁]; norm_num
  have h2 : fullMILPObj counterexampleProgram counterexampleSol₂ = 11 := by
    rw [fullMILPObj_apply, FullDecision.x_def, dotProduct_concatCap]
    simp [dotProduct, capGen_apply, capSto_apply, Fin.sum_univ_two, counterexampleProgram,
      counterexampleSol₂]; norm_num
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, h1, h2⟩ <;>
    (change _ ≤ _; (first | rw [h1] | rw [h2]); exact counterexample_fullMILPObj_ge_eleven hz)

private lemma counterexample_fixedBinary_genCap_eq_zero {z : FullDecision 2 1 1}
    (hz : IsFullFixedBinaryFeasible counterexampleProgram counterexampleSol₁.b z) :
    genCapMetric 1 z = 0 := by
  have hB : z.b (Fin.castAdd 1 1) = 0 := by rw [hz.2]; simp [counterexampleSol₁]
  have hUp : z.x (Fin.castAdd 1 1) ≤
      z.b (Fin.castAdd 1 1) * counterexampleProgram.xUpper (Fin.castAdd 1 1) :=
    hz.1.inv_limits.2 (Fin.castAdd 1 1)
  rw [FullDecision.x_castAdd, hB, zero_mul] at hUp
  exact le_antisymm hUp (hz.1.xP_nonneg 1)

/-- Counterexample showing that fixing binary variables in the MILP stakeholder-metric
maximization model can strictly underestimate both `M zStar` and `M^UB`. -/
theorem exists_fixedBinary_metric_max_lt_opt_MILP :
    ∃ (P : GEPProgram 2 1 1) (zFeas zStar : FullDecision 2 1 1),
      IsMinOn (fullMILPObj P) (fullFeasibleSet P) zFeas ∧
      IsMinOn (fullMILPObj P) (fullFeasibleSet P) zStar ∧
      zFeas ∈ fullFeasibleSet P ∧ zStar ∈ fullFeasibleSet P ∧
      sSup (genCapMetric 1 ''
        milpMetricFixedBinarySet P zFeas.b (fullMILPObj P zFeas) (fullMILPObj P zFeas)) <
        genCapMetric 1 zStar ∧
      genCapMetric 1 zStar ≤ sSup (genCapMetric 1 ''
        milpMetricFeasibleSet P (fullMILPObj P zFeas) (fullMILPObj P zFeas)) := by
  obtain ⟨hMin1, hMin2, hVal1, hVal2⟩ := counterexample_isMinOn_MILP
  refine ⟨counterexampleProgram, counterexampleSol₁, counterexampleSol₂, hMin1, hMin2,
    isFullFeasible_counterexampleSol₁, isFullFeasible_counterexampleSol₂, ?_, ?_⟩
  · have hIn : counterexampleSol₁ ∈
        milpMetricFixedBinarySet counterexampleProgram counterexampleSol₁.b 11 11 :=
      ⟨⟨isFullFeasible_counterexampleSol₁.1, rfl⟩, hVal1.ge, hVal1.le⟩
    have hImg : (genCapMetric 1 ''
        milpMetricFixedBinarySet counterexampleProgram counterexampleSol₁.b 11 11) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ counterexample_fixedBinary_genCap_eq_zero hz.1,
        fun hy ↦ ⟨counterexampleSol₁, hIn, by simp [hy, counterexampleSol₁]⟩⟩
    rw [hVal1, hImg, csSup_singleton]; norm_num [counterexampleSol₂]
  · have hSub :=
      (milpMetricFeasibleSet_subset_milpMetricLPRelaxSet counterexampleProgram 11 11).trans
        (milpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet counterexampleProgram 11 11)
    rw [hVal1]
    exact le_csSup (bddAbove_image_genCapMetric_of_subset_lpRelax hSub 1)
      ⟨counterexampleSol₂, ⟨isFullFeasible_counterexampleSol₂, hVal2.ge, hVal2.le⟩, rfl⟩

/-- Counterexample showing that fixing binary variables in the MIQP stakeholder-metric
maximization model can strictly underestimate both `M zStar` and `M^UB`. -/
theorem exists_fixedBinary_metric_max_lt_opt_MIQP :
    ∃ (P : GEPProgram 2 1 1) (A : Matrix (Fin 1) (Fin (2 + 3 * 1 + 1)) ℝ)
      (zRef : Fin 1 → Fin 1 → ℝ) (zFeas zStar : FullDecision 2 1 1),
      IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zFeas ∧
      IsMinOn (fullMIQPObj P A zRef) (fullFeasibleSet P) zStar ∧
      zFeas ∈ fullFeasibleSet P ∧ zStar ∈ fullFeasibleSet P ∧
      sSup (genCapMetric 1 '' miqpMetricFixedBinarySet P A zRef zFeas.b
        (fullMIQPObj P A zRef zFeas) (fullMIQPObj P A zRef zFeas)) <
        genCapMetric 1 zStar ∧
      genCapMetric 1 zStar ≤ sSup (genCapMetric 1 '' miqpMetricFeasibleSet P A zRef
        (fullMIQPObj P A zRef zFeas) (fullMIQPObj P A zRef zFeas)) := by
  let A : Matrix (Fin 1) (Fin (2 + 3 * 1 + 1)) ℝ := storagePenaltyMatrix 2 1
  let zRef : Fin 1 → Fin 1 → ℝ := 0
  obtain ⟨_, _, hVal1, hVal2⟩ := counterexample_isMinOn_MILP
  have hQ1 : fullMIQPObj counterexampleProgram A zRef counterexampleSol₁ = 11 := by
    rw [fullMIQPObj_apply, storage_quadratic_penalty, Fin.sum_univ_one, hVal1]
    simp [counterexampleSol₁, zRef, norm_toLp_two_sq]
  have hQ2 : fullMIQPObj counterexampleProgram A zRef counterexampleSol₂ = 11 := by
    rw [fullMIQPObj_apply, storage_quadratic_penalty, Fin.sum_univ_one, hVal2]
    simp [counterexampleSol₂, zRef, norm_toLp_two_sq]
  have hGe : ∀ z ∈ fullFeasibleSet counterexampleProgram,
      11 ≤ fullMIQPObj counterexampleProgram A zRef z := fun z hz ↦ by
    rw [fullMIQPObj_apply]
    have hNonneg : 0 ≤ ∑ t : Fin 1,
        ‖(WithLp.toLp 2 (A.mulVec (z.zOp t) - zRef t) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [counterexample_fullMILPObj_ge_eleven hz]
  refine ⟨counterexampleProgram, A, zRef, counterexampleSol₁, counterexampleSol₂,
    fun z hz ↦ by change _ ≤ _; rw [hQ1]; exact hGe z hz,
    fun z hz ↦ by change _ ≤ _; rw [hQ2]; exact hGe z hz,
    isFullFeasible_counterexampleSol₁, isFullFeasible_counterexampleSol₂, ?_, ?_⟩
  · have hIn : counterexampleSol₁ ∈
        miqpMetricFixedBinarySet counterexampleProgram A zRef counterexampleSol₁.b 11 11 :=
      ⟨⟨isFullFeasible_counterexampleSol₁.1, rfl⟩, hQ1.ge, hQ1.le⟩
    have hImg : (genCapMetric 1 '' miqpMetricFixedBinarySet counterexampleProgram A zRef
        counterexampleSol₁.b 11 11) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ hy ▸ counterexample_fixedBinary_genCap_eq_zero hz.1,
        fun hy ↦ ⟨counterexampleSol₁, hIn, by simp [hy, counterexampleSol₁]⟩⟩
    rw [hQ1, hImg, csSup_singleton]; norm_num [counterexampleSol₂]
  · have hSub := (miqpMetricFeasibleSet_subset_miqpMetricLPRelaxSet
        counterexampleProgram A zRef 11 11).trans
      (miqpMetricLPRelaxSet_subset_fullLPRelaxFeasibleSet counterexampleProgram A zRef 11 11)
    rw [hQ1]
    exact le_csSup (bddAbove_image_genCapMetric_of_subset_lpRelax hSub 1)
      ⟨counterexampleSol₂, ⟨isFullFeasible_counterexampleSol₂, hQ2.ge, hQ2.le⟩, rfl⟩

/-- Benchmark inhabitation of `milpMetricFeasibleSet` on `benchmarkProgram` and
`benchmarkFullDecision`, together with exact metric evaluations. -/
theorem benchmarkFullDecision_mem_milpMetricFeasibleSet :
    benchmarkFullDecision ∈
      milpMetricFeasibleSet benchmarkProgram 0
        (fullMILPObj benchmarkProgram benchmarkFullDecision) ∧
      genCapMetric 0 benchmarkFullDecision = 10 ∧
      genCapMetric 1 benchmarkFullDecision = 10 ∧
      stoCapMetric 0 benchmarkFullDecision = 10 ∧
      invCostMetric benchmarkProgram benchmarkFullDecision = 1050 ∧
      opCostMetric benchmarkProgram benchmarkFullDecision = 70 := by
  have hInv : invCostMetric benchmarkProgram benchmarkFullDecision = 1050 := by
    rw [invCostMetric_apply, fullInvCost_benchmark]
  have hOp : opCostMetric benchmarkProgram benchmarkFullDecision = 70 := by
    rw [opCostMetric_apply, fullOpCost_benchmark]
  have hObj : fullMILPObj benchmarkProgram benchmarkFullDecision = 1120 := fullMILPObj_benchmark
  refine ⟨⟨isFullFeasible_benchmarkFullDecision, by rw [hObj]; norm_num, le_rfl⟩, ?_, ?_, ?_,
    hInv, hOp⟩
  · rw [genCapMetric_apply, benchmarkFullDecision_xP_zero]
  · rw [genCapMetric_apply, benchmarkFullDecision_xP_one]
  · rw [stoCapMetric_apply, benchmarkFullDecision_xS_zero]
end CounterexampleAndBenchmark

end Papers.arxiv_2510_09357
