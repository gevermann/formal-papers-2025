module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2506_20325.Defs

import Papers.arxiv_2506_20325.MartingaleTransitions
import Papers.arxiv_2506_20325.PaulinEnsemble

/-!
# Nonasymptotic Error Bounds, Corruption Robustness, and Large-Scale Consistency

This module establishes the main statistical estimation guarantees for empirical Markov transition
matrices and empirical state-visit distributions from multiple heterogeneous, nonstationary, or
partially corrupted sample paths, together with clean-data and misspecified-mixture specializations
and large-scale asymptotic consistency corollaries, under standard Lean axioms.

## Main declarations

* **Transition matrix nonasymptotic error bounds**:
  `norm_meanTransitionMatrix_sub_le`, `transition_matrix_error_explicit`,
  `transition_matrix_error`.
* **Stationary distribution nonasymptotic error bounds**:
  `stationary_distribution_error_explicit`, `stationary_distribution_error`,
  `stationary_distribution_target_error_explicit`, `stationary_distribution_target_error`.
* **Clean-data and misspecified-mixture specializations**:
  `avgStationaryDist_const`, `avgMinStationaryDist_const`, `meanDeviation_self`,
  `maxDeviation_self`, `clean_data_transition_matrix_error`,
  `clean_data_stationary_distribution_error`, `mixtureEnsemble`,
  `meanDeviation_mixtureEnsemble`, `maxDeviation_mixtureEnsemble_le`,
  `maxDeviation_mixtureEnsemble_eq`, `norm_avgStationaryDist_mixtureEnsemble_sub`,
  `mixture_transition_matrix_error`, `mixture_stationary_distribution_error`.
* **Robust estimation under fully corrupted rows**:
  `norm_empiricalTransitionMatrix_corrupted_sub_le`,
  `transition_matrix_error_corrupted_explicit`, `transition_matrix_error_corrupted`.
* **Consistency in large-scale regimes**:
  `transition_matrix_consistency`, `stationary_distribution_consistency`.

## Source correspondence

In `Paper-2025-12-04-Revision1-Submitted.tex` (`arXiv:2506.20325v2`):
* `\label{sec:NonasymptoticErrorBoundsNew}`:
  `norm_meanTransitionMatrix_sub_le`, `transition_matrix_error_explicit`,
  `transition_matrix_error`, `clean_data_transition_matrix_error`.
* `\label{the:StationaryDistributionError}`, and
  `\label{eq:StationaryDistributionErrorTriangle}`:
  `stationary_distribution_error_explicit`, `stationary_distribution_error`,
  `stationary_distribution_target_error_explicit`, `stationary_distribution_target_error`,
  `clean_data_stationary_distribution_error`, `mixtureEnsemble`,
  `meanDeviation_mixtureEnsemble`, `maxDeviation_mixtureEnsemble_le`,
  `maxDeviation_mixtureEnsemble_eq`, `norm_avgStationaryDist_mixtureEnsemble_sub`,
  `mixture_transition_matrix_error`, `mixture_stationary_distribution_error`.
* `\label{sec:FullyCorrupted}`:
  `norm_empiricalTransitionMatrix_corrupted_sub_le`,
  `transition_matrix_error_corrupted_explicit`, `transition_matrix_error_corrupted`.
* `\label{sec:Consistency}`:
  `transition_matrix_consistency`, `stationary_distribution_consistency`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.Operator

namespace Papers.arxiv_2506_20325

/-! ### Measure-Theoretic Probability Helpers -/

section MeasureHelpers

private lemma measureReal_mono_of_subset {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] {A B : Set E} (h : A ⊆ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono h)

private lemma measureReal_iUnion_fintype_le {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (A : ι → Set E) :
    μ.real (⋃ i : ι, A i) ≤ ∑ i : ι, μ.real (A i) := by
  have hlt : (∑ i : ι, μ (A i)) < ∞ := ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top μ (A i)
  refine (ENNReal.toReal_mono hlt.ne (measure_iUnion_fintype_le μ A)).trans_eq ?_
  simp only [Measure.real]
  exact ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (A i)

private lemma one_sub_le_measureReal_of_compl_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {A B : Set E} (hA : MeasurableSet A) (hcompl : Aᶜ ⊆ B) {ε : ℝ}
    (hB : μ.real B ≤ ε) : 1 - ε ≤ μ.real A := by
  have hAc : μ.real Aᶜ ≤ ε := (measureReal_mono_of_subset μ hcompl).trans hB
  have htot : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
  have hreal : μ.real A + μ.real Aᶜ = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ), htot, ENNReal.toReal_one]
  linarith

private lemma measureReal_le_of_one_sub_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {A B : Set E} (hA : MeasurableSet A) (hdisj : B ⊆ Aᶜ) {ε : ℝ}
    (hA_prob : 1 - ε ≤ μ.real A) : μ.real B ≤ ε := by
  have hB : μ.real B ≤ μ.real Aᶜ := measureReal_mono_of_subset μ hdisj
  have htot : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
  have hreal : μ.real A + μ.real Aᶜ = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ), htot, ENNReal.toReal_one]
  linarith

private lemma norm_sub_triangle {α : Type*} [SeminormedAddCommGroup α] (a b c : α) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)

end MeasureHelpers

/-! ### Part 1: Transition Matrix Nonasymptotic Error Bounds -/

section TransitionMatrixError

/-- Deterministic bias bound for the visit-weighted ensemble mean transition matrix $\tilde{P}$
around a target matrix $P$ whenever every state $i \in \Omega$ receives at least
$\frac{1}{2} \bar{\pi}_i M T$ visits:
$\|\tilde{P} - P\|_\infty \le \min(2 \Delta_1 / \bar{\pi}_{\min}, \Delta_\infty)$. -/
theorem norm_meanTransitionMatrix_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M T : ℕ}
    (hM : 0 < M) (hT : 0 < T) {P_ens : Fin M → Matrix Ω Ω ℝ} (P : Matrix Ω Ω ℝ)
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (hIrr : ∀ m, (P_ens m).IsIrreducible)
    (x : Fin M → Fin (T + 1) → Ω)
    (hVisit : ∀ i : Ω,
      (1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤ (stateCount x i : ℝ)) :
    ‖meanTransitionMatrix P_ens x - P‖ ≤
      min (2 * meanDeviation P_ens P / avgMinStationaryDist P_ens) (maxDeviation P_ens P) := by
  have hπ_min_pos : 0 < avgMinStationaryDist P_ens := avgMinStationaryDist_pos hM hP hIrr
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrhs_nn : 0 ≤ min (2 * meanDeviation P_ens P / avgMinStationaryDist P_ens)
      (maxDeviation P_ens P) :=
    le_min (div_nonneg (mul_nonneg zero_le_two (meanDeviation_nonneg P_ens P)) hπ_min_pos.le)
      (maxDeviation_nonneg P_ens P)
  rw [linfty_opNorm_le_iff_of_nonneg _ hrhs_nn]
  intro i
  have hπi_pos : 0 < avgStationaryDist P_ens i := avgStationaryDist_pos hM hP hIrr i
  have hNi_ge := hVisit i
  have hNi_pos_real : 0 < (stateCount x i : ℝ) := lt_of_lt_of_le (by positivity) hNi_ge
  have hNi_pos : 0 < stateCount x i := Nat.cast_pos.mp hNi_pos_real
  have hNi_ne : (stateCount x i : ℝ) ≠ 0 := hNi_pos_real.ne'
  have hw_sum : ∑ m : Fin M, (rowStateCount x m i : ℝ) / (stateCount x i : ℝ) = 1 := by
    rw [← Finset.sum_div, ← cast_stateCount, div_self hNi_ne]
  have hentry (j : Ω) : (meanTransitionMatrix P_ens x - P) i j =
      ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) *
        (P_ens m i j - P i j) := by
    rw [Matrix.sub_apply, meanTransitionMatrix_apply, ite_eq_left hNi_pos]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hrow_le : ∑ j : Ω, |(meanTransitionMatrix P_ens x - P) i j| ≤
      ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * ‖P_ens m - P‖ := by
    calc ∑ j : Ω, |(meanTransitionMatrix P_ens x - P) i j|
        ≤ ∑ j : Ω, ∑ m : Fin M,
            ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * |P_ens m i j - P i j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hentry j]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ = ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) *
            ∑ j : Ω, |(P_ens m - P) i j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      _ ≤ ∑ m : Fin M, ((rowStateCount x m i : ℝ) / (stateCount x i : ℝ)) * ‖P_ens m - P‖ :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (row_sum_abs_le_linfty_opNorm (P_ens m - P) i) (by positivity)
  refine le_min ?_ ?_
  · have hw_le (m : Fin M) : (rowStateCount x m i : ℝ) / (stateCount x i : ℝ) ≤
        2 / (avgMinStationaryDist P_ens * (M : ℝ)) := by
      have hm_le : (rowStateCount x m i : ℝ) ≤ (T : ℝ) := by exact_mod_cast rowStateCount_le x m i
      have hNi_min : (1 / 2 : ℝ) * avgMinStationaryDist P_ens * (M : ℝ) * (T : ℝ) ≤
          (stateCount x i : ℝ) := by nlinarith [avgMinStationaryDist_le P_ens i]
      refine (div_le_div₀ hT_pos.le hm_le (by positivity) hNi_min).trans_eq ?_
      field_simp [hπ_min_pos.ne', hM_pos.ne', hT_pos.ne']
    refine hrow_le.trans ((Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hw_le m) (norm_nonneg _)).trans_eq ?_)
    rw [← Finset.mul_sum, meanDeviation_def]
    field_simp [hπ_min_pos.ne', hM_pos.ne']
  · refine hrow_le.trans ((Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (norm_sub_le_maxDeviation P_ens P m) (by positivity)).trans_eq ?_)
    rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma algebra_transition_exponent {N β π_i M T : ℝ}
    (hN : 1 ≤ N) (hβ_pos : 0 < β) (hβ_le : β ≤ 1 / 144) (hπ_pos : 0 < π_i)
    (hM : 0 < M) (hT : 0 < T) {π_min : ℝ} (hπ_min_pos : 0 < π_min) (hπ_ge : π_min ≤ π_i) :
    let δ := 7 * Real.sqrt (N * β)
    2 * β * π_min * M * T ≤
      (3 * δ ^ 2 * ((1 / 2 : ℝ) * π_i * M * T)) /
        (6 * Real.sqrt 2 * N * (((3 / 2 : ℝ) * π_i * M * T) / ((1 / 2 : ℝ) * π_i * M * T)) +
          2 * Real.sqrt 2 * Real.sqrt N * δ) := by
  intro δ
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hsβ_le : Real.sqrt β ≤ 1 / 12 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [Real.sq_sqrt hβ_pos.le]; linarith
  have hratio : ((3 / 2 : ℝ) * π_i * M * T) / ((1 / 2 : ℝ) * π_i * M * T) = 3 := by
    field_simp [hπ_pos.ne', hM.ne', hT.ne']
  rw [hratio]
  have hδ_eq : δ = 7 * Real.sqrt N * Real.sqrt β := by
    dsimp only [δ]; rw [Real.sqrt_mul hN_pos.le]; ring
  have hδ_sq : δ ^ 2 = 49 * N * β := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hβ_pos.le)]; ring
  have hsqrtN_mul : Real.sqrt N * δ = 7 * N * Real.sqrt β := by
    rw [hδ_eq]; have hsq := Real.mul_self_sqrt hN_pos.le; nlinarith
  have hden_pos : 0 < 6 * Real.sqrt 2 * N * 3 + 2 * Real.sqrt 2 * Real.sqrt N * δ := by positivity
  rw [le_div_iff₀ hden_pos, hδ_sq, mul_assoc (2 * Real.sqrt 2) (Real.sqrt N) δ, hsqrtN_mul]
  have hsqrt2_le : 230 * Real.sqrt 2 ≤ 441 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hden_bound : 6 * Real.sqrt 2 * N * 3 + 2 * Real.sqrt 2 * (7 * N * Real.sqrt β) ≤
      (345 / 18 : ℝ) * Real.sqrt 2 * N := by
    have hsqrt2_nn : 0 ≤ Real.sqrt 2 * N := by positivity
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hden_bound (by positivity : 0 ≤ 2 * β * π_min * M * T)
  have h2 : (2 * β * π_min * M * T) * ((345 / 18 : ℝ) * Real.sqrt 2 * N) ≤
      3 * (49 * N * β) * ((1 / 2 : ℝ) * π_min * M * T) := by
    have hpos_prod : 0 ≤ β * π_min * M * T * N := by positivity
    nlinarith
  have h3 : 3 * (49 * N * β) * ((1 / 2 : ℝ) * π_min * M * T) ≤
      3 * (49 * N * β) * ((1 / 2 : ℝ) * π_i * M * T) := by
    have hpos_lhs : 0 ≤ 3 * (49 * N * β) * ((1 / 2 : ℝ) * M * T) := by positivity
    nlinarith
  linarith

private theorem good_event_transition_and_dist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} (P : Matrix Ω Ω ℝ)
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hSample : 144 * ((Real.log (4 * (Fintype.card Ω : ℝ) / ε) +
        (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
      avgMinStationaryDist P_ens) ≤ (M : ℝ) * effectiveTime P_ens T) :
    ∃ G : Set E, MeasurableSet G ∧ 1 - ε ≤ P₀.real G ∧
      ∀ e ∈ G,
        (∀ i : Ω, (1 / 2 : ℝ) * avgStationaryDist P_ens i ≤ empiricalDist (X e) i) ∧
        ‖empiricalTransitionMatrix (X e) - P‖ ≤
          7 * Real.sqrt ((Fintype.card Ω : ℝ) * Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
            (avgMinStationaryDist P_ens * (M : ℝ) * (T : ℝ))) +
          min (2 * meanDeviation P_ens P / avgMinStationaryDist P_ens)
            (maxDeviation P_ens P) := by
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hN_ge1 : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set π_min : ℝ := avgMinStationaryDist P_ens
  have hπ_min_pos : 0 < π_min := avgMinStationaryDist_pos hM hP hIrr
  set η : ℝ := renyiNonstationarity μ_ens P_ens
  have hη_nn : 0 ≤ η := renyiNonstationarity_nonneg μ_ens P_ens
  have hlog_pos : 0 < Real.log (4 * N / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  set β : ℝ := Real.log (4 * N / ε) / (π_min * (M : ℝ) * (T : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hT'_le_T : effectiveTime P_ens T ≤ (T : ℝ) := effectiveTime_le hM hP hIrr hAper T
  have hSample_mul : 144 * (Real.log (4 * N / ε) + (M : ℝ) * η) ≤
      π_min * (M : ℝ) * effectiveTime P_ens T := by
    have h := mul_le_mul_of_nonneg_right hSample hπ_min_pos.le
    have hrew : 144 * ((Real.log (4 * N / ε) + (M : ℝ) * η) / π_min) * π_min =
        144 * (Real.log (4 * N / ε) + (M : ℝ) * η) := by field_simp [hπ_min_pos.ne']
    linarith
  have hβ_le : β ≤ 1 / 144 := by
    dsimp only [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hMT'_le : π_min * (M : ℝ) * effectiveTime P_ens T ≤ π_min * (M : ℝ) * (T : ℝ) :=
      mul_le_mul_of_nonneg_left hT'_le_T (by positivity)
    linarith [mul_nonneg hM_pos.le hη_nn]
  set δ : ℝ := 7 * Real.sqrt (N * β)
  have hδ_pos : 0 < δ := by positivity
  let S_good : Set (Fin M → Fin (T + 1) → Ω) := {x | ∀ i : Ω,
    ((1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤ (stateCount x i : ℝ) ∧
      (stateCount x i : ℝ) ≤ (3 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)) ∧
    ∑ j : Ω, |empiricalTransitionMatrix x i j - meanTransitionMatrix P_ens x i j| ≤ δ}
  let G : Set E := X ⁻¹' S_good
  obtain ⟨hX_meas, _⟩ := map_eq_ensemblePathLaw hIndep hMC
  have hG_meas : MeasurableSet G := MeasurableSet.of_discrete.preimage hX_meas
  refine ⟨G, hG_meas, ?_, ?_⟩
  · let E_bad (i : Ω) : Set E := {e | (1 / 2 : ℝ) * avgStationaryDist P_ens i ≤
      |(stateCount (X e) i : ℝ) / ((M : ℝ) * (T : ℝ)) - avgStationaryDist P_ens i|}
    let F_bad (i : Ω) : Set E := {e |
      δ ≤ ∑ j : Ω, |empiricalTransitionMatrix (X e) i j - meanTransitionMatrix P_ens (X e) i j| ∧
      (1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤ (stateCount (X e) i : ℝ) ∧
      (stateCount (X e) i : ℝ) ≤ (3 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)}
    have hcompl : Gᶜ ⊆ (⋃ i : Ω, E_bad i) ∪ (⋃ i : Ω, F_bad i) := by
      intro e he
      simp only [G, S_good, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq] at he
      push Not at he
      obtain ⟨i, hi⟩ := he
      by_cases hEi : (1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤
          (stateCount (X e) i : ℝ) ∧
          (stateCount (X e) i : ℝ) ≤ (3 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, (hi hEi).le, hEi.1, hEi.2⟩)
      · left
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        dsimp only [E_bad]; rw [Set.mem_ofPred_eq, le_abs]
        have hMT_pos : 0 < (M : ℝ) * (T : ℝ) := mul_pos hM_pos hT_pos
        by_cases hlow : (1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤
            (stateCount (X e) i : ℝ)
        · left
          have hup := lt_of_not_ge fun h ↦ hEi ⟨hlow, h⟩
          have hdiv := (lt_div_iff₀ hMT_pos).mpr
            (show (3 / 2 : ℝ) * avgStationaryDist P_ens i * ((M : ℝ) * (T : ℝ)) <
              (stateCount (X e) i : ℝ) by linarith)
          linarith
        · right
          push Not at hlow
          have hdiv := (div_lt_iff₀ hMT_pos).mpr
            (show (stateCount (X e) i : ℝ) <
              (1 / 2 : ℝ) * avgStationaryDist P_ens i * ((M : ℝ) * (T : ℝ)) by linarith)
          linarith
    have hp1 (i : Ω) : P₀.real (E_bad i) ≤ ε / (2 * N) := by
      have hπi_pos : 0 < avgStationaryDist P_ens i := avgStationaryDist_pos hM hP hIrr i
      have hπi_ge : π_min ≤ avgStationaryDist P_ens i := avgMinStationaryDist_le P_ens i
      have hs_pos : 0 < (1 / 2 : ℝ) * avgStationaryDist P_ens i := by positivity
      refine (state_frequency_concentration hM hT hμ hP hIrr hAper hIndep hMC i hs_pos).trans ?_
      have hγ_pos : 0 < minPseudoSpectralGap P_ens := minPseudoSpectralGap_pos hM hP hIrr hAper
      set c_gap : ℝ := 1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))
      have hc_gap_gt1 : 1 < c_gap := by
        dsimp only [c_gap]; linarith [div_pos one_pos (mul_pos hγ_pos hT_pos)]
      have hfrac_ge : π_min * (M : ℝ) * effectiveTime P_ens T / 144 ≤
          (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) *
            ((1 / 2 : ℝ) * avgStationaryDist P_ens i) ^ 2) /
          (16 * c_gap * avgStationaryDist P_ens i +
            40 * ((1 / 2 : ℝ) * avgStationaryDist P_ens i)) := by
        have hrew : (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) *
              ((1 / 2 : ℝ) * avgStationaryDist P_ens i) ^ 2) /
            (16 * c_gap * avgStationaryDist P_ens i +
              40 * ((1 / 2 : ℝ) * avgStationaryDist P_ens i)) =
            (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * avgStationaryDist P_ens i) /
              (64 * c_gap + 80) := by
          have hd1 : 16 * c_gap * avgStationaryDist P_ens i +
              40 * ((1 / 2 : ℝ) * avgStationaryDist P_ens i) ≠ 0 := by positivity
          have hd2 : 64 * c_gap + 80 ≠ 0 := by positivity
          field_simp [hπi_pos.ne', hd1, hd2]; ring
        have hlhs : π_min * (M : ℝ) * effectiveTime P_ens T / 144 =
            (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * π_min) / (144 * c_gap) := by
          rw [effectiveTime_def]; dsimp only [c_gap]
          field_simp [(by positivity : 1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ)) ≠ 0)]
        rw [hrew, hlhs]
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_left hπi_ge (by positivity)
      have hexp_le : - (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) *
            ((1 / 2 : ℝ) * avgStationaryDist P_ens i) ^ 2) /
          (16 * c_gap * avgStationaryDist P_ens i +
            40 * ((1 / 2 : ℝ) * avgStationaryDist P_ens i)) +
          (1 / 2 : ℝ) * (M : ℝ) * η ≤ - Real.log (4 * N / ε) := by
        rw [neg_div]; linarith [mul_nonneg hM_pos.le hη_nn]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hN_pos.ne', hε_pos.ne']; ring
    have hp2 (i : Ω) : P₀.real (F_bad i) ≤ ε / (2 * N) := by
      have hπi_pos : 0 < avgStationaryDist P_ens i := avgStationaryDist_pos hM hP hIrr i
      have hπi_ge : π_min ≤ avgStationaryDist P_ens i := avgMinStationaryDist_le P_ens i
      have hMC' : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m) :=
        fun m ↦ (hMC m).isMarkovChain (hμ m) (hP m)
      set s₁ := (1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)
      set s₂ := (3 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)
      have hs₁_pos : 0 < s₁ := by positivity
      have hs₁₂ : s₁ ≤ s₂ := by
        have hprod : 0 ≤ avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) := by positivity
        dsimp only [s₁, s₂]; linarith
      refine (transition_frequency_concentration hIndep hP hMC' i hδ_pos hs₁_pos hs₁₂).trans ?_
      have halg := algebra_transition_exponent hN_ge1 hβ_pos hβ_le hπi_pos hM_pos hT_pos
        hπ_min_pos hπi_ge
      have hlog_sq : Real.log (4 * N ^ 2 / ε) ≤ 2 * β * π_min * (M : ℝ) * (T : ℝ) := by
        have h2β : 2 * β * π_min * (M : ℝ) * (T : ℝ) = 2 * Real.log (4 * N / ε) := by
          dsimp only [β]; field_simp [hπ_min_pos.ne', hM_pos.ne', hT_pos.ne']
        rw [h2β, ← Real.log_rpow (by positivity), Real.rpow_two]
        refine Real.log_le_log (by positivity) ?_
        rw [div_pow, div_le_div_iff₀ hε_pos (sq_pos_of_pos hε_pos)]
        have hε_sq : ε ^ 2 ≤ ε := by nlinarith
        nlinarith [sq_nonneg N]
      have hexp_le : - (3 * δ ^ 2 * s₁) /
          (6 * Real.sqrt 2 * N * (s₂ / s₁) + 2 * Real.sqrt 2 * Real.sqrt N * δ) ≤
          - Real.log (4 * N ^ 2 / ε) := by rw [neg_div]; linarith
      refine (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le
        (by positivity : 0 ≤ 2 * N)).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hN_pos.ne', hε_pos.ne']; ring
    have hbad_bound : P₀.real ((⋃ i : Ω, E_bad i) ∪ (⋃ i : Ω, F_bad i)) ≤ ε := by
      have hu := measureReal_union_le (μ := P₀) (⋃ i : Ω, E_bad i) (⋃ i : Ω, F_bad i)
      have h1 := (measureReal_iUnion_fintype_le P₀ E_bad).trans
        ((Finset.sum_le_sum fun i _ ↦ hp1 i).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change N * (ε / (2 * N)) = ε / 2; field_simp [hN_pos.ne']))
      have h2 := (measureReal_iUnion_fintype_le P₀ F_bad).trans
        ((Finset.sum_le_sum fun i _ ↦ hp2 i).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change N * (ε / (2 * N)) = ε / 2; field_simp [hN_pos.ne']))
      linarith
    exact one_sub_le_measureReal_of_compl_le P₀ hG_meas hcompl hbad_bound
  · intro e he
    have he_mem : ∀ i : Ω,
        ((1 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ) ≤ (stateCount (X e) i : ℝ) ∧
          (stateCount (X e) i : ℝ) ≤ (3 / 2 : ℝ) * avgStationaryDist P_ens i * (M : ℝ) * (T : ℝ)) ∧
        ∑ j : Ω, |empiricalTransitionMatrix (X e) i j - meanTransitionMatrix P_ens (X e) i j| ≤
          δ := he
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [empiricalDist_apply, le_div_iff₀ (mul_pos hM_pos hT_pos)]
      linarith [(he_mem i).1.1]
    · have hbias := norm_meanTransitionMatrix_sub_le hM hT P hP hIrr (X e)
        (fun i ↦ (he_mem i).1.1)
      have hvar : ‖empiricalTransitionMatrix (X e) - meanTransitionMatrix P_ens (X e)‖ ≤ δ := by
        rw [linfty_opNorm_le_iff_of_nonneg _ hδ_pos.le]
        exact fun i ↦ (he_mem i).2
      have htri := norm_sub_triangle (empiricalTransitionMatrix (X e))
        (meanTransitionMatrix P_ens (X e)) P
      have hδ_form : δ = 7 * Real.sqrt (N * Real.log (4 * N / ε) /
          (π_min * (M : ℝ) * (T : ℝ))) := by
        dsimp only [δ, β]; rw [← mul_div_assoc N]
      rw [hδ_form] at hvar
      dsimp only [N, π_min] at hvar
      linarith

/-- Nonasymptotic $\ell_\infty$-operator-norm error bound for the empirical transition matrix
$\hat{P}$ around a target matrix $P$ with explicit admissible constants $(C_1, C_2, C_3) =
(7, 2, 144)$. -/
theorem transition_matrix_error_explicit {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} (P : Matrix Ω Ω ℝ)
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hSample : 144 * ((Real.log (4 * (Fintype.card Ω : ℝ) / ε) +
        (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
      avgMinStationaryDist P_ens) ≤ (M : ℝ) * effectiveTime P_ens T) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalTransitionMatrix (X e) - P‖ ≤
        7 * Real.sqrt ((Fintype.card Ω : ℝ) * Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
          (avgMinStationaryDist P_ens * (M : ℝ) * (T : ℝ))) +
        2 * min (meanDeviation P_ens P / avgMinStationaryDist P_ens)
          (maxDeviation P_ens P)} := by
  obtain ⟨G, _, hG_prob, hG⟩ := good_event_transition_and_dist hM hT P hμ hP hIrr hAper
    hIndep hMC hε_pos hε_le hSample
  refine hG_prob.trans (measureReal_mono_of_subset P₀ fun e he ↦ ?_)
  have hbound := (hG e he).2
  have hmin_le : min (2 * meanDeviation P_ens P / avgMinStationaryDist P_ens)
      (maxDeviation P_ens P) ≤
      2 * min (meanDeviation P_ens P / avgMinStationaryDist P_ens) (maxDeviation P_ens P) := by
    have h2 : 0 ≤ maxDeviation P_ens P := maxDeviation_nonneg P_ens P
    rw [mul_min_of_nonneg _ _ zero_le_two, mul_div_assoc]
    exact min_le_min_left _ (by linarith)
  change ‖empiricalTransitionMatrix (X e) - P‖ ≤ _
  linarith

/-- Universal-constants nonasymptotic $\ell_\infty$-operator-norm error bound for estimating a
transition matrix $P$ from an ensemble of $M$ independent heterogeneous and nonstationary Markov
chains. -/
theorem transition_matrix_error.{u, v} :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ),
      ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
        {E : Type v} [MeasurableSpace E] {P₀ : Measure E} [IsProbabilityMeasure P₀]
        {M T : ℕ}, 0 < M → 0 < T →
        ∀ {X : E → Fin M → Fin (T + 1) → Ω} (P : Matrix Ω Ω ℝ)
        {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ},
        (∀ m, IsProbDist (μ_ens m)) → (∀ m, IsStochasticMatrix (P_ens m)) →
        (∀ m, (P_ens m).IsIrreducible) → (∀ m, (P_ens m).IsAperiodic) →
        ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀ →
        (∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m)) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        C₃ * ((Real.log (4 * (Fintype.card Ω : ℝ) / ε) +
            (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
          avgMinStationaryDist P_ens) ≤ (M : ℝ) * effectiveTime P_ens T →
        1 - ε ≤ P₀.real {e |
          ‖empiricalTransitionMatrix (X e) - P‖ ≤
            C₁ * Real.sqrt ((Fintype.card Ω : ℝ) *
              Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
              (avgMinStationaryDist P_ens * (M : ℝ) * (T : ℝ))) +
            C₂ * min (meanDeviation P_ens P / avgMinStationaryDist P_ens)
              (maxDeviation P_ens P)} := by
  refine ⟨7, by norm_num, 2, by norm_num, 144, by norm_num, ?_⟩
  intro Ω _ _ _ _ _ E _ P₀ _ M T hM hT X P μ_ens P_ens hμ hP hIrr hAper hIndep hMC ε hε_pos
    hε_le hSample
  exact transition_matrix_error_explicit hM hT P hμ hP hIrr hAper hIndep hMC hε_pos hε_le hSample

end TransitionMatrixError

/-! ### Part 2: Stationary Distribution Nonasymptotic Error Bounds -/

section StationaryDistributionError

private lemma norm_sub_le_one_of_isProbDist {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : ‖p - q‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hp0 : 0 ≤ p i := hp.nonneg i
  have hp1 : p i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)).trans_eq hp.sum_eq_one
  have hq0 : 0 ≤ q i := hq.nonneg i
  have hq1 : q i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ hq.nonneg j) (Finset.mem_univ i)).trans_eq hq.sum_eq_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Nonasymptotic supremum-norm error bound for the empirical state-visit distribution $\hat{\pi}$
around the ensemble-averaged stationary distribution $\bar{\pi}$ with explicit admissible constant
$C_1 = \sqrt{56}$. -/
theorem stationary_distribution_error_explicit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalDist (X e) - avgStationaryDist P_ens‖ ≤
        Real.sqrt 56 * Real.sqrt ((Real.log (2 * (Fintype.card Ω : ℝ) / ε) +
          (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
          ((M : ℝ) * effectiveTime P_ens T))} := by
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hN_ge1 : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hγ_pos : 0 < minPseudoSpectralGap P_ens := minPseudoSpectralGap_pos hM hP hIrr hAper
  have hT'_pos : 0 < effectiveTime P_ens T := effectiveTime_pos hγ_pos hT
  set η : ℝ := renyiNonstationarity μ_ens P_ens
  have hη_nn : 0 ≤ η := renyiNonstationarity_nonneg μ_ens P_ens
  have hlog_pos : 0 < Real.log (2 * N / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hnum_pos : 0 < Real.log (2 * N / ε) + (M : ℝ) * η :=
    add_pos_of_pos_of_nonneg hlog_pos (by positivity)
  have hrad_pos : 0 < (Real.log (2 * N / ε) + (M : ℝ) * η) / ((M : ℝ) * effectiveTime P_ens T) :=
    div_pos hnum_pos (mul_pos hM_pos hT'_pos)
  set δ : ℝ := Real.sqrt 56 * Real.sqrt ((Real.log (2 * N / ε) + (M : ℝ) * η) /
    ((M : ℝ) * effectiveTime P_ens T))
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hrad_pos)
  by_cases hδ_ge1 : 1 ≤ δ
  · have huniv : {e : E | ‖empiricalDist (X e) - avgStationaryDist P_ens‖ ≤ δ} = Set.univ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (norm_sub_le_one_of_isProbDist (empiricalDist_isProbDist hM hT (X e))
        (avgStationaryDist_isProbDist hM P_ens)).trans hδ_ge1
    rw [huniv, probReal_univ]; linarith
  · push Not at hδ_ge1
    let A : Set E := X ⁻¹' {x | ‖empiricalDist x - avgStationaryDist P_ens‖ ≤ δ}
    obtain ⟨hX_meas, _⟩ := map_eq_ensemblePathLaw hIndep hMC
    have hA_meas : MeasurableSet A := MeasurableSet.of_discrete.preimage hX_meas
    let B (i : Ω) : Set E := {e | δ ≤ |empiricalDist (X e) i - avgStationaryDist P_ens i|}
    have hcompl : Aᶜ ⊆ ⋃ i : Ω, B i := by
      intro e he
      simp only [A, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at he
      rw [pi_norm_eq_sup_abs, Finset.lt_sup'_iff] at he
      obtain ⟨i, _, hi⟩ := he
      exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
    have hBi (i : Ω) : P₀.real (B i) ≤ ε / N := by
      refine (empiricalDist_concentration hM hT hμ hP hIrr hAper hIndep hMC i hδ_pos).trans ?_
      set c_gap : ℝ := 1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ))
      have hc_gap_gt1 : 1 < c_gap := by
        dsimp only [c_gap]; linarith [div_pos one_pos (mul_pos hγ_pos hT_pos)]
      have hπi_nn : 0 ≤ avgStationaryDist P_ens i := avgStationaryDist_nonneg P_ens i
      have hπi_le1 : avgStationaryDist P_ens i ≤ 1 := avgStationaryDist_le_one hM P_ens i
      have hden_le : 16 * c_gap * avgStationaryDist P_ens i + 40 * δ ≤ 56 * c_gap := by nlinarith
      have hden_pos : 0 < 16 * c_gap * avgStationaryDist P_ens i + 40 * δ := by nlinarith
      have hδ_sq : δ ^ 2 = 56 * ((Real.log (2 * N / ε) + (M : ℝ) * η) /
          ((M : ℝ) * effectiveTime P_ens T)) := by
        dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hrad_pos.le]
      have hquot : (M : ℝ) * effectiveTime P_ens T * δ ^ 2 / 56 ≤
          (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * δ ^ 2) /
            (16 * c_gap * avgStationaryDist P_ens i + 40 * δ) := by
        have hlhs_eq : (M : ℝ) * effectiveTime P_ens T * δ ^ 2 / 56 =
            (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * δ ^ 2) / (56 * c_gap) := by
          rw [effectiveTime_def]; dsimp only [c_gap]
          field_simp [(by positivity : 1 + 1 / (minPseudoSpectralGap P_ens * (T : ℝ)) ≠ 0)]
        rw [hlhs_eq]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hval : (M : ℝ) * effectiveTime P_ens T * δ ^ 2 / 56 =
          Real.log (2 * N / ε) + (M : ℝ) * η := by
        rw [hδ_sq]; field_simp [hM_pos.ne', hT'_pos.ne']
      have hexp_le : - (minPseudoSpectralGap P_ens * (M : ℝ) * (T : ℝ) * δ ^ 2) /
          (16 * c_gap * avgStationaryDist P_ens i + 40 * δ) + (1 / 2 : ℝ) * (M : ℝ) * η ≤
          - Real.log (2 * N / ε) := by
        rw [neg_div]; linarith [mul_nonneg hM_pos.le hη_nn]
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hN_pos.ne', hε_pos.ne']
    have hbad : P₀.real (⋃ i : Ω, B i) ≤ ε :=
      (measureReal_iUnion_fintype_le P₀ B).trans
        ((Finset.sum_le_sum fun i _ ↦ hBi i).trans_eq (by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change N * (ε / N) = ε; field_simp [hN_pos.ne']))
    exact one_sub_le_measureReal_of_compl_le P₀ hA_meas hcompl hbad

/-- Universal-constant nonasymptotic supremum-norm error bound for the empirical state-visit
distribution $\hat{\pi}$ around the ensemble-averaged stationary distribution $\bar{\pi}$. -/
theorem stationary_distribution_error.{u, v} :
    ∃ C₁ > (0 : ℝ),
      ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
        {E : Type v} [MeasurableSpace E] {P₀ : Measure E} [IsProbabilityMeasure P₀]
        {M T : ℕ}, 0 < M → 0 < T →
        ∀ {X : E → Fin M → Fin (T + 1) → Ω}
        {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ},
        (∀ m, IsProbDist (μ_ens m)) → (∀ m, IsStochasticMatrix (P_ens m)) →
        (∀ m, (P_ens m).IsIrreducible) → (∀ m, (P_ens m).IsAperiodic) →
        ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀ →
        (∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m)) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        1 - ε ≤ P₀.real {e |
          ‖empiricalDist (X e) - avgStationaryDist P_ens‖ ≤
            C₁ * Real.sqrt ((Real.log (2 * (Fintype.card Ω : ℝ) / ε) +
              (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
              ((M : ℝ) * effectiveTime P_ens T))} := by
  refine ⟨Real.sqrt 56, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  intro Ω _ _ _ _ _ E _ P₀ _ M T hM hT X μ_ens P_ens hμ hP hIrr hAper hIndep hMC ε hε_pos hε_le
  exact stationary_distribution_error_explicit hM hT hμ hP hIrr hAper hIndep hMC hε_pos hε_le

/-- Triangle-inequality error bound for estimating a target stationary distribution $\pi$ via
$\hat{\pi}$ with explicit admissible constant $C_1 = \sqrt{56}$:
$\|\hat{\pi} - \pi\|_\infty \le \sqrt{56}\sqrt{(\log(2|\Omega|/\varepsilon) + M\eta)/(M T')} +
\|\bar{\pi} - \pi\|_\infty$ with probability at least $1 - \varepsilon$. -/
theorem stationary_distribution_target_error_explicit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} (P : Matrix Ω Ω ℝ)
    {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hIrr : ∀ m, (P_ens m).IsIrreducible) (hAper : ∀ m, (P_ens m).IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalDist (X e) - stationaryDist P‖ ≤
        Real.sqrt 56 * Real.sqrt ((Real.log (2 * (Fintype.card Ω : ℝ) / ε) +
          (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
          ((M : ℝ) * effectiveTime P_ens T)) +
        ‖avgStationaryDist P_ens - stationaryDist P‖} := by
  refine (stationary_distribution_error_explicit hM hT hμ hP hIrr hAper hIndep hMC
    hε_pos hε_le).trans (measureReal_mono_of_subset P₀ fun e he ↦ ?_)
  change ‖empiricalDist (X e) - avgStationaryDist P_ens‖ ≤ _ at he
  change ‖empiricalDist (X e) - stationaryDist P‖ ≤ _
  have htri := norm_sub_triangle (empiricalDist (X e)) (avgStationaryDist P_ens) (stationaryDist P)
  linarith

/-- Universal-constant triangle-inequality error bound for estimating a target stationary
distribution $\pi$ via $\hat{\pi}$. -/
theorem stationary_distribution_target_error.{u, v} :
    ∃ C₁ > (0 : ℝ),
      ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
        {E : Type v} [MeasurableSpace E] {P₀ : Measure E} [IsProbabilityMeasure P₀]
        {M T : ℕ}, 0 < M → 0 < T →
        ∀ {X : E → Fin M → Fin (T + 1) → Ω} (P : Matrix Ω Ω ℝ)
        {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ},
        (∀ m, IsProbDist (μ_ens m)) → (∀ m, IsStochasticMatrix (P_ens m)) →
        (∀ m, (P_ens m).IsIrreducible) → (∀ m, (P_ens m).IsAperiodic) →
        ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀ →
        (∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m)) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        1 - ε ≤ P₀.real {e |
          ‖empiricalDist (X e) - stationaryDist P‖ ≤
            C₁ * Real.sqrt ((Real.log (2 * (Fintype.card Ω : ℝ) / ε) +
              (M : ℝ) * renyiNonstationarity μ_ens P_ens) /
              ((M : ℝ) * effectiveTime P_ens T)) +
            ‖avgStationaryDist P_ens - stationaryDist P‖} := by
  refine ⟨Real.sqrt 56, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  intro Ω _ _ _ _ _ E _ P₀ _ M T hM hT X P μ_ens P_ens hμ hP hIrr hAper hIndep hMC ε hε_pos hε_le
  exact stationary_distribution_target_error_explicit hM hT P hμ hP hIrr hAper hIndep hMC
    hε_pos hε_le

end StationaryDistributionError

/-! ### Part 3: Clean-Data and Misspecified-Mixture Examples -/

section CleanAndMixtureExamples

/-- For a homogeneous ensemble of $M > 0$ identical transition matrices $P$, the ensemble-averaged
stationary distribution equals `stationaryDist P`. -/
theorem avgStationaryDist_const {Ω : Type*} [Fintype Ω] {M : ℕ} (hM : 0 < M)
    (P : Matrix Ω Ω ℝ) : avgStationaryDist (fun _ : Fin M ↦ P) = stationaryDist P := by
  ext i
  rw [avgStationaryDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne')]

/-- For a homogeneous ensemble of $M > 0$ identical transition matrices $P$ on a nonempty finite
state space, `avgMinStationaryDist` equals $\min_i \pi(i)$. -/
theorem avgMinStationaryDist_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ} (hM : 0 < M)
    (P : Matrix Ω Ω ℝ) : avgMinStationaryDist (fun _ : Fin M ↦ P) =
      Finset.univ.inf' Finset.univ_nonempty (stationaryDist P) := by
  rw [avgMinStationaryDist_def, avgStationaryDist_const hM]

/-- The mean transition-matrix deviation $\Delta_1$ of a homogeneous ensemble equal to $P$
vanishes. -/
@[simp, grind =]
theorem meanDeviation_self {Ω : Type*} [Fintype Ω] {M : ℕ} (P : Matrix Ω Ω ℝ) :
    meanDeviation (fun _ : Fin M ↦ P) P = 0 := by simp [meanDeviation_def]

/-- The maximum transition-matrix deviation $\Delta_\infty$ of a homogeneous ensemble equal to $P$
vanishes. -/
@[simp, grind =]
theorem maxDeviation_self {Ω : Type*} [Fintype Ω] {M : ℕ} (P : Matrix Ω Ω ℝ) :
    maxDeviation (fun _ : Fin M ↦ P) P = 0 := by simp [maxDeviation_def]

/-- Clean-data specialization of the transition-matrix error bound when all $M$ rows are mutually
independent stationary Markov chains with common irreducible and aperiodic transition matrix $P$:
$\Delta_1 = \Delta_\infty = \eta = 0$ and $\bar{\pi} = \pi$. -/
theorem clean_data_transition_matrix_error {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAper : P.IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (stationaryDist P) P)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hSample : 144 * (Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
        Finset.univ.inf' Finset.univ_nonempty (stationaryDist P)) ≤
      (M : ℝ) * effectiveTime (fun _ : Fin M ↦ P) T) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalTransitionMatrix (X e) - P‖ ≤
        7 * Real.sqrt ((Fintype.card Ω : ℝ) * Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
          (Finset.univ.inf' Finset.univ_nonempty (stationaryDist P) * (M : ℝ) * (T : ℝ)))} := by
  have hη : renyiNonstationarity (fun _ : Fin M ↦ stationaryDist P) (fun _ : Fin M ↦ P) = 0 :=
    renyiNonstationarity_stationary_eq_zero rfl
  have hπ_min := avgMinStationaryDist_const hM P
  have hSample' : 144 * ((Real.log (4 * (Fintype.card Ω : ℝ) / ε) +
        (M : ℝ) * renyiNonstationarity (fun _ : Fin M ↦ stationaryDist P) (fun _ : Fin M ↦ P)) /
      avgMinStationaryDist (fun _ : Fin M ↦ P)) ≤
      (M : ℝ) * effectiveTime (fun _ : Fin M ↦ P) T := by
    rwa [hη, mul_zero, add_zero, hπ_min]
  have hmain := transition_matrix_error_explicit hM hT P
    (fun _ ↦ stationaryDist_isProbDist P) (fun _ ↦ hP) (fun _ ↦ hIrr) (fun _ ↦ hAper)
    hIndep hMC hε_pos hε_le hSample'
  rwa [hπ_min, meanDeviation_self, zero_div, maxDeviation_self, min_self, mul_zero, add_zero]
    at hmain

/-- Clean-data specialization of the stationary-distribution error bound when all $M$ rows are
mutually independent stationary Markov chains with common irreducible and aperiodic transition
matrix $P$. -/
theorem clean_data_stationary_distribution_error {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    {X : E → Fin M → Fin (T + 1) → Ω} {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hAper : P.IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (stationaryDist P) P)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalDist (X e) - stationaryDist P‖ ≤
        Real.sqrt 56 * Real.sqrt (Real.log (2 * (Fintype.card Ω : ℝ) / ε) /
          ((M : ℝ) * effectiveTime (fun _ : Fin M ↦ P) T))} := by
  have hη : renyiNonstationarity (fun _ : Fin M ↦ stationaryDist P) (fun _ : Fin M ↦ P) = 0 :=
    renyiNonstationarity_stationary_eq_zero rfl
  have hmain := stationary_distribution_error_explicit hM hT
    (fun _ ↦ stationaryDist_isProbDist P) (fun _ ↦ hP) (fun _ ↦ hIrr) (fun _ ↦ hAper)
    hIndep hMC hε_pos hε_le
  rwa [avgStationaryDist_const hM P, hη, mul_zero, add_zero] at hmain

/-- Two-component transition-matrix ensemble assigning the misspecified matrix $Q$ to row indices in
$\mathcal{M}_1$ and the target matrix $P$ to row indices outside $\mathcal{M}_1$. -/
@[expose]
def mixtureEnsemble {Ω : Type*} {M : ℕ} (𝓜₁ : Finset (Fin M))
    (P Q : Matrix Ω Ω ℝ) : Fin M → Matrix Ω Ω ℝ :=
  fun m ↦ if m ∈ 𝓜₁ then Q else P

lemma mixtureEnsemble_def {Ω : Type*} {M : ℕ} (𝓜₁ : Finset (Fin M))
    (P Q : Matrix Ω Ω ℝ) : mixtureEnsemble 𝓜₁ P Q = fun m ↦ if m ∈ 𝓜₁ then Q else P := rfl

@[simp, grind =]
lemma mixtureEnsemble_apply {Ω : Type*} {M : ℕ} (𝓜₁ : Finset (Fin M))
    (P Q : Matrix Ω Ω ℝ) (m : Fin M) :
    mixtureEnsemble 𝓜₁ P Q m = if m ∈ 𝓜₁ then Q else P := rfl

/-- Mean transition-matrix deviation of `mixtureEnsemble 𝓜₁ P Q` from $P$:
$\Delta_1 = (|\mathcal{M}_1| / M) \|P - Q\|_\infty$. -/
theorem meanDeviation_mixtureEnsemble {Ω : Type*} [Fintype Ω] {M : ℕ}
    (𝓜₁ : Finset (Fin M)) (P Q : Matrix Ω Ω ℝ) :
    meanDeviation (mixtureEnsemble 𝓜₁ P Q) P = ((𝓜₁.card : ℝ) / (M : ℝ)) * ‖P - Q‖ := by
  rw [meanDeviation_def]
  have hterm (m : Fin M) :
      ‖mixtureEnsemble 𝓜₁ P Q m - P‖ = if m ∈ 𝓜₁ then ‖P - Q‖ else 0 := by
    rw [mixtureEnsemble_apply]
    split_ifs
    · exact norm_sub_rev Q P
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Unconditional upper bound $\Delta_\infty \le \|P - Q\|_\infty$ for `mixtureEnsemble 𝓜₁ P Q`. -/
theorem maxDeviation_mixtureEnsemble_le {Ω : Type*} [Fintype Ω] {M : ℕ}
    (𝓜₁ : Finset (Fin M)) (P Q : Matrix Ω Ω ℝ) :
    maxDeviation (mixtureEnsemble 𝓜₁ P Q) P ≤ ‖P - Q‖ := by
  rw [maxDeviation_def, ← coe_nnNorm, NNReal.coe_le_coe]
  refine Finset.sup_le fun m _ ↦ ?_
  rw [mixtureEnsemble_apply]
  split_ifs
  · exact (Subtype.ext (norm_sub_rev Q P)).le
  · simp

/-- When $\mathcal{M}_1$ is nonempty, $\Delta_\infty = \|P - Q\|_\infty$ for
`mixtureEnsemble 𝓜₁ P Q`. -/
theorem maxDeviation_mixtureEnsemble_eq {Ω : Type*} [Fintype Ω] {M : ℕ}
    {𝓜₁ : Finset (Fin M)} (h𝓜₁ : 𝓜₁.Nonempty) (P Q : Matrix Ω Ω ℝ) :
    maxDeviation (mixtureEnsemble 𝓜₁ P Q) P = ‖P - Q‖ := by
  refine le_antisymm (maxDeviation_mixtureEnsemble_le 𝓜₁ P Q) ?_
  obtain ⟨m₀, hm₀⟩ := h𝓜₁
  have hle := norm_sub_le_maxDeviation (mixtureEnsemble 𝓜₁ P Q) P m₀
  rwa [mixtureEnsemble_apply, ite_eq_left hm₀, norm_sub_rev] at hle

/-- Stationary-distribution bias identity for `mixtureEnsemble 𝓜₁ P Q`:
$\|\bar{\pi} - \pi\|_\infty = (|\mathcal{M}_1| / M) \|\pi - \rho\|_\infty$ for $M > 0$. -/
theorem norm_avgStationaryDist_mixtureEnsemble_sub {Ω : Type*} [Fintype Ω] {M : ℕ}
    (hM : 0 < M) (𝓜₁ : Finset (Fin M)) (P Q : Matrix Ω Ω ℝ) :
    ‖avgStationaryDist (mixtureEnsemble 𝓜₁ P Q) - stationaryDist P‖ =
      ((𝓜₁.card : ℝ) / (M : ℝ)) * ‖stationaryDist P - stationaryDist Q‖ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hvec : avgStationaryDist (mixtureEnsemble 𝓜₁ P Q) - stationaryDist P =
      (((𝓜₁.card : ℝ) / (M : ℝ)) • (stationaryDist Q - stationaryDist P)) := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, avgStationaryDist_apply]
    have hconst : stationaryDist P i = (M : ℝ)⁻¹ * ∑ _ : Fin M, stationaryDist P i := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hM_ne]
    conv_lhs => rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm (m : Fin M) : stationaryDist (mixtureEnsemble 𝓜₁ P Q m) i - stationaryDist P i =
        if m ∈ 𝓜₁ then stationaryDist Q i - stationaryDist P i else 0 := by
      rw [mixtureEnsemble_apply]; split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev (stationaryDist Q)]

/-- Transition-matrix error bound for a stationary mixture ensemble with target matrix $P$ outside
$\mathcal{M}_1$ and misspecified matrix $Q$ on $\mathcal{M}_1$. -/
theorem mixture_transition_matrix_error {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (𝓜₁ : Finset (Fin M)) {X : E → Fin M → Fin (T + 1) → Ω}
    {P Q : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hAperP : P.IsAperiodic) (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hAperQ : Q.IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m)
      (stationaryDist (mixtureEnsemble 𝓜₁ P Q m)) (mixtureEnsemble 𝓜₁ P Q m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hSample : 144 * (Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
        avgMinStationaryDist (mixtureEnsemble 𝓜₁ P Q)) ≤
      (M : ℝ) * effectiveTime (mixtureEnsemble 𝓜₁ P Q) T) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalTransitionMatrix (X e) - P‖ ≤
        7 * Real.sqrt ((Fintype.card Ω : ℝ) * Real.log (4 * (Fintype.card Ω : ℝ) / ε) /
          (avgMinStationaryDist (mixtureEnsemble 𝓜₁ P Q) * (M : ℝ) * (T : ℝ))) +
        2 * min (((𝓜₁.card : ℝ) / (M : ℝ)) / avgMinStationaryDist (mixtureEnsemble 𝓜₁ P Q)) 1 *
          ‖P - Q‖} := by
  let P_ens := mixtureEnsemble 𝓜₁ P Q
  let μ_ens := fun m ↦ stationaryDist (P_ens m)
  have hP_ens : ∀ m, IsStochasticMatrix (P_ens m) := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hIrr_ens : ∀ m, (P_ens m).IsIrreducible := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hAper_ens : ∀ m, (P_ens m).IsAperiodic := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hμ_ens : ∀ m, IsProbDist (μ_ens m) := fun m ↦ stationaryDist_isProbDist (P_ens m)
  have hη : renyiNonstationarity μ_ens P_ens = 0 := renyiNonstationarity_stationary_eq_zero rfl
  have hSample' : 144 * ((Real.log (4 * (Fintype.card Ω : ℝ) / ε) +
        (M : ℝ) * renyiNonstationarity μ_ens P_ens) / avgMinStationaryDist P_ens) ≤
      (M : ℝ) * effectiveTime P_ens T := by rwa [hη, mul_zero, add_zero]
  refine (transition_matrix_error_explicit hM hT P hμ_ens hP_ens hIrr_ens hAper_ens
    hIndep hMC hε_pos hε_le hSample').trans (measureReal_mono_of_subset P₀ fun e he ↦ ?_)
  change ‖empiricalTransitionMatrix (X e) - P‖ ≤ _ at he ⊢
  have hbias : 2 * min (meanDeviation P_ens P / avgMinStationaryDist P_ens)
        (maxDeviation P_ens P) ≤
      2 * min (((𝓜₁.card : ℝ) / (M : ℝ)) / avgMinStationaryDist P_ens) 1 * ‖P - Q‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [min_mul_of_nonneg _ _ (norm_nonneg (P - Q)), one_mul]
    refine min_le_min ?_ (maxDeviation_mixtureEnsemble_le 𝓜₁ P Q)
    rw [show meanDeviation P_ens P = ((𝓜₁.card : ℝ) / (M : ℝ)) * ‖P - Q‖ from
      meanDeviation_mixtureEnsemble 𝓜₁ P Q, mul_div_right_comm]
  linarith

/-- Stationary-distribution error bound for a stationary mixture ensemble with target matrix $P$
outside $\mathcal{M}_1$ and misspecified matrix $Q$ on $\mathcal{M}_1$. -/
theorem mixture_stationary_distribution_error {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (𝓜₁ : Finset (Fin M)) {X : E → Fin M → Fin (T + 1) → Ω}
    {P Q : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrrP : P.IsIrreducible)
    (hAperP : P.IsAperiodic) (hQ : IsStochasticMatrix Q) (hIrrQ : Q.IsIrreducible)
    (hAperQ : Q.IsAperiodic)
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hMC : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m)
      (stationaryDist (mixtureEnsemble 𝓜₁ P Q m)) (mixtureEnsemble 𝓜₁ P Q m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalDist (X e) - stationaryDist P‖ ≤
        Real.sqrt 56 * Real.sqrt (Real.log (2 * (Fintype.card Ω : ℝ) / ε) /
          ((M : ℝ) * effectiveTime (mixtureEnsemble 𝓜₁ P Q) T)) +
        ((𝓜₁.card : ℝ) / (M : ℝ)) * ‖stationaryDist P - stationaryDist Q‖} := by
  let P_ens := mixtureEnsemble 𝓜₁ P Q
  let μ_ens := fun m ↦ stationaryDist (P_ens m)
  have hP_ens : ∀ m, IsStochasticMatrix (P_ens m) := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hIrr_ens : ∀ m, (P_ens m).IsIrreducible := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hAper_ens : ∀ m, (P_ens m).IsAperiodic := fun m ↦ by
    dsimp only [P_ens]; rw [mixtureEnsemble_apply]; split_ifs <;> assumption
  have hμ_ens : ∀ m, IsProbDist (μ_ens m) := fun m ↦ stationaryDist_isProbDist (P_ens m)
  have hη : renyiNonstationarity μ_ens P_ens = 0 := renyiNonstationarity_stationary_eq_zero rfl
  have hmain := stationary_distribution_target_error_explicit hM hT P hμ_ens hP_ens hIrr_ens
    hAper_ens hIndep hMC hε_pos hε_le
  rwa [hη, mul_zero, add_zero, norm_avgStationaryDist_mixtureEnsemble_sub hM 𝓜₁ P Q] at hmain

end CleanAndMixtureExamples

/-! ### Part 4: Robust Estimation Under Fully Corrupted Rows -/

section FullyCorruptedRows

/-- Deterministic perturbation bound comparing the empirical transition matrix $\hat{P}$ of an
$M \times (T + 1)$ array $x$ with the empirical transition matrix $\hat{P}^{(0)}$ of an
$M_0$-row subarray indexed by $\iota \colon \mathrm{Fin}\, M_0 \hookrightarrow \mathrm{Fin}\, M$
around any row-stochastic matrix $P$, whenever $\hat{\pi}^{(0)}_{\min} > 0$:
$\|\hat{P} - P\|_\infty \le \|\hat{P}^{(0)} - P\|_\infty +
2 ((M - M_0) / M) / \hat{\pi}^{(0)}_{\min}$. -/
theorem norm_empiricalTransitionMatrix_corrupted_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {M₀ M T : ℕ} (hM₀ : 0 < M₀) (hT : 0 < T) (ι : Fin M₀ ↪ Fin M)
    (x : Fin M → Fin (T + 1) → Ω) {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    (hπ₀_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (empiricalDist (fun m ↦ x (ι m)))) :
    ‖empiricalTransitionMatrix x - P‖ ≤
      ‖empiricalTransitionMatrix (fun m ↦ x (ι m)) - P‖ +
        2 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) /
          Finset.univ.inf' Finset.univ_nonempty (empiricalDist (fun m ↦ x (ι m)))) := by
  classical
  let x₀ : Fin M₀ → Fin (T + 1) → Ω := fun m ↦ x (ι m)
  set π₀_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (empiricalDist x₀)
  have hM₀_le_M : M₀ ≤ M := by simpa using Fintype.card_le_of_injective ι ι.injective
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀ hM₀_le_M
  have hM₀_pos_real : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM₀
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hT_pos_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hrhs_nn : 0 ≤ ‖empiricalTransitionMatrix x₀ - P‖ +
      2 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / π₀_min) :=
    add_nonneg (norm_nonneg _) (by positivity)
  rw [linfty_opNorm_le_iff_of_nonneg _ hrhs_nn]
  intro i
  let 𝓜₀ : Finset (Fin M) := Finset.univ.map ι
  let 𝓜₁ : Finset (Fin M) := Finset.univ \ 𝓜₀
  have h𝓜₀_sub : 𝓜₀ ⊆ Finset.univ := Finset.subset_univ 𝓜₀
  have hcard_𝓜₀ : 𝓜₀.card = M₀ := by simp [𝓜₀]
  have hcard_𝓜₁ : 𝓜₁.card = M - M₀ := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_𝓜₀]
  let N₀_i : ℕ := stateCount x₀ i
  let N₁_i : ℕ := ∑ k ∈ 𝓜₁, rowStateCount x k i
  have hN₀_eq : N₀_i = ∑ k ∈ 𝓜₀, rowStateCount x k i := by
    dsimp only [N₀_i, 𝓜₀]; rw [stateCount_def, Finset.sum_map]; rfl
  have hN_split : stateCount x i = N₀_i + N₁_i := by
    rw [stateCount_def, hN₀_eq, add_comm]; exact (Finset.sum_sdiff h𝓜₀_sub).symm
  have hπ₀_i_ge : π₀_min ≤ empiricalDist x₀ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hπ₀_i_pos : 0 < empiricalDist x₀ i := hπ₀_pos.trans_le hπ₀_i_ge
  have hπ₀_i_le1 : empiricalDist x₀ i ≤ 1 := by
    have hprob := empiricalDist_isProbDist hM₀ hT x₀
    exact (Finset.single_le_sum (fun j _ ↦ hprob.nonneg j) (Finset.mem_univ i)).trans_eq
      hprob.sum_eq_one
  have hN₀_pos_real : 0 < (N₀_i : ℝ) := by
    have h := hπ₀_i_pos; rw [empiricalDist_apply] at h
    exact (div_pos_iff_of_pos_right (mul_pos hM₀_pos_real hT_pos_real)).mp h
  have hN₀_pos : 0 < N₀_i := Nat.cast_pos.mp hN₀_pos_real
  have hNi_pos : 0 < stateCount x i := by omega
  have hNi_pos_real : 0 < (stateCount x i : ℝ) := Nat.cast_pos.mpr hNi_pos
  have hNi_ne : (stateCount x i : ℝ) ≠ 0 := hNi_pos_real.ne'
  have hN₀_ne : (N₀_i : ℝ) ≠ 0 := hN₀_pos_real.ne'
  let N₁_ij : Ω → ℕ := fun j ↦ ∑ k ∈ 𝓜₁, rowTransitionCount x k i j
  have htrans_split (j : Ω) : transitionCount x i j = transitionCount x₀ i j + N₁_ij j := by
    have h0 : transitionCount x₀ i j = ∑ k ∈ 𝓜₀, rowTransitionCount x k i j := by
      rw [transitionCount_def, Finset.sum_map]; rfl
    rw [transitionCount_def, h0, add_comm]; exact (Finset.sum_sdiff h𝓜₀_sub).symm
  have hsum_N₁_ij : ∑ j : Ω, N₁_ij j = N₁_i := by
    dsimp only [N₁_ij, N₁_i]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ sum_rowTransitionCount_eq_rowStateCount x k i
  have hentry_le (j : Ω) : |(empiricalTransitionMatrix x - P) i j| ≤
      |(empiricalTransitionMatrix x₀ - P) i j| +
        (N₁_ij j : ℝ) / (stateCount x i : ℝ) +
        ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j := by
    rw [Matrix.sub_apply, Matrix.sub_apply, empiricalTransitionMatrix_apply,
      ite_eq_left hNi_pos, empiricalTransitionMatrix_apply, ite_eq_left hN₀_pos]
    have hN₀_mul : (transitionCount x₀ i j : ℝ) =
        (N₀_i : ℝ) * ((transitionCount x₀ i j : ℝ) / (N₀_i : ℝ)) :=
      (mul_div_cancel₀ _ hN₀_ne).symm
    have hNi_cast : (stateCount x i : ℝ) = (N₀_i : ℝ) + (N₁_i : ℝ) := by exact_mod_cast hN_split
    have htr_cast : (transitionCount x i j : ℝ) =
        (transitionCount x₀ i j : ℝ) + (N₁_ij j : ℝ) := by exact_mod_cast htrans_split j
    have hident : (transitionCount x i j : ℝ) / (stateCount x i : ℝ) - P i j =
        ((N₀_i : ℝ) / (stateCount x i : ℝ)) *
          ((transitionCount x₀ i j : ℝ) / (N₀_i : ℝ) - P i j) +
        ((N₁_ij j : ℝ) / (stateCount x i : ℝ) -
          ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j) := by
      rw [htr_cast]; conv_lhs => rw [hN₀_mul]
      field_simp [hNi_ne]; rw [hNi_cast]; ring
    rw [hident]
    have hfrac_le1 : (N₀_i : ℝ) / (stateCount x i : ℝ) ≤ 1 :=
      (div_le_one hNi_pos_real).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N₁_i])
    have h1 : |((N₀_i : ℝ) / (stateCount x i : ℝ)) *
          ((transitionCount x₀ i j : ℝ) / (N₀_i : ℝ) - P i j)| ≤
        |(transitionCount x₀ i j : ℝ) / (N₀_i : ℝ) - P i j| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hfrac_le1 (abs_nonneg _)).trans_eq (one_mul _)
    have h2 : |(N₁_ij j : ℝ) / (stateCount x i : ℝ) -
          ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j| ≤
        (N₁_ij j : ℝ) / (stateCount x i : ℝ) +
          ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j := by
      have ha : 0 ≤ (N₁_ij j : ℝ) / (stateCount x i : ℝ) := by positivity
      have hb : 0 ≤ ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j :=
        mul_nonneg (by positivity) (hP.nonneg i j)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [abs_add_le
      (((N₀_i : ℝ) / (stateCount x i : ℝ)) * ((transitionCount x₀ i j : ℝ) / (N₀_i : ℝ) - P i j))
      ((N₁_ij j : ℝ) / (stateCount x i : ℝ) - ((N₁_i : ℝ) / (stateCount x i : ℝ)) * P i j)]
  have hsum_le : ∑ j : Ω, |(empiricalTransitionMatrix x - P) i j| ≤
      ‖empiricalTransitionMatrix x₀ - P‖ + 2 * ((N₁_i : ℝ) / (stateCount x i : ℝ)) := by
    have hs1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hentry_le j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      show (∑ j : Ω, (N₁_ij j : ℝ)) = (N₁_i : ℝ) by exact_mod_cast hsum_N₁_ij,
      hP.row_sum i, mul_one] at hs1
    linarith [row_sum_abs_le_linfty_opNorm (empiricalTransitionMatrix x₀ - P) i]
  have hN₁_le_real : (N₁_i : ℝ) ≤ ((M - M₀ : ℕ) : ℝ) * (T : ℝ) := by
    exact_mod_cast (Finset.sum_le_sum fun k _ ↦ rowStateCount_le x k i).trans_eq
      (by rw [Finset.sum_const, hcard_𝓜₁, smul_eq_mul])
  have hN₀_pi : (N₀_i : ℝ) = (M₀ : ℝ) * (T : ℝ) * empiricalDist x₀ i := by
    dsimp only [N₀_i]; rw [empiricalDist_apply]; field_simp [hM₀_pos_real.ne', hT_pos_real.ne']
  have hM_split_real : (M₀ : ℝ) + ((M - M₀ : ℕ) : ℝ) = (M : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hM₀_le_M
  have hstep1 : (N₁_i : ℝ) / (stateCount x i : ℝ) ≤
      (((M - M₀ : ℕ) : ℝ) * (T : ℝ)) / ((N₀_i : ℝ) + ((M - M₀ : ℕ) : ℝ) * (T : ℝ)) := by
    have hNi_cast : (stateCount x i : ℝ) = (N₀_i : ℝ) + (N₁_i : ℝ) := by exact_mod_cast hN_split
    rw [hNi_cast, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hstep2 : (((M - M₀ : ℕ) : ℝ) * (T : ℝ)) /
        ((N₀_i : ℝ) + ((M - M₀ : ℕ) : ℝ) * (T : ℝ)) ≤
      (((M - M₀ : ℕ) : ℝ) * (T : ℝ)) / ((M : ℝ) * (T : ℝ) * empiricalDist x₀ i) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [hN₀_pi, ← hM_split_real]
    have hM₁T_nn : 0 ≤ ((M - M₀ : ℕ) : ℝ) * (T : ℝ) := by positivity
    nlinarith
  have hstep3 : (((M - M₀ : ℕ) : ℝ) * (T : ℝ)) / ((M : ℝ) * (T : ℝ) * empiricalDist x₀ i) ≤
      (((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / π₀_min := by
    have heq : (((M - M₀ : ℕ) : ℝ) * (T : ℝ)) / ((M : ℝ) * (T : ℝ) * empiricalDist x₀ i) =
        (((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / empiricalDist x₀ i := by
      field_simp [hM_pos_real.ne', hT_pos_real.ne', hπ₀_i_pos.ne']
    rw [heq]; exact div_le_div_of_nonneg_left (by positivity) hπ₀_pos hπ₀_i_ge
  linarith [hstep1.trans (hstep2.trans hstep3)]

/-- Nonasymptotic $\ell_\infty$-operator-norm error bound for $\hat{P}$ around a row-stochastic
target matrix $P$ when $M_0$ rows indexed by $\iota \colon \mathrm{Fin}\, M_0 \hookrightarrow
\mathrm{Fin}\, M$ form an independent heterogeneous Markov ensemble and the remaining $M - M_0$
rows are arbitrary (fully corrupted), with explicit admissible constants
$(C_1, C_2, C_3, C_4) = (7, 2, 4, 144)$. -/
theorem transition_matrix_error_corrupted_explicit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M₀ M T : ℕ} (hM₀ : 0 < M₀) (hT : 0 < T)
    (ι : Fin M₀ ↪ Fin M) {X : E → Fin M → Fin (T + 1) → Ω} {P : Matrix Ω Ω ℝ}
    (hP_target : IsStochasticMatrix P) {μ_ens₀ : Fin M₀ → Ω → ℝ}
    {P_ens₀ : Fin M₀ → Matrix Ω Ω ℝ} (hμ₀ : ∀ m, IsProbDist (μ_ens₀ m))
    (hP₀ : ∀ m, IsStochasticMatrix (P_ens₀ m)) (hIrr₀ : ∀ m, (P_ens₀ m).IsIrreducible)
    (hAper₀ : ∀ m, (P_ens₀ m).IsAperiodic)
    (hIndep₀ : ProbabilityTheory.iIndepFun (fun m e ↦ X e (ι m)) P₀)
    (hMC₀ : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e (ι m)) (μ_ens₀ m) (P_ens₀ m))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hSample₀ : 144 * ((Real.log (8 * (Fintype.card Ω : ℝ) / ε) +
        (M₀ : ℝ) * renyiNonstationarity μ_ens₀ P_ens₀) /
      (avgMinStationaryDist P_ens₀) ^ 2) ≤ (M₀ : ℝ) * effectiveTime P_ens₀ T) :
    1 - ε ≤ P₀.real {e |
      ‖empiricalTransitionMatrix (X e) - P‖ ≤
        7 * Real.sqrt ((Fintype.card Ω : ℝ) * Real.log (8 * (Fintype.card Ω : ℝ) / ε) /
          (avgMinStationaryDist P_ens₀ * (M₀ : ℝ) * (T : ℝ))) +
        2 * min (meanDeviation P_ens₀ P / avgMinStationaryDist P_ens₀)
          (maxDeviation P_ens₀ P) +
        4 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / avgMinStationaryDist P_ens₀)} := by
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hN_ge1 : 1 ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
  set π₀_min : ℝ := avgMinStationaryDist P_ens₀
  have hπ₀_min_pos : 0 < π₀_min := avgMinStationaryDist_pos hM₀ hP₀ hIrr₀
  have hπ₀_min_le1 : π₀_min ≤ 1 := avgMinStationaryDist_le_one hM₀ P_ens₀
  have hlog_le : Real.log (4 * N / ε) ≤ Real.log (8 * N / ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε_pos.le)
  have hlog4_pos : 0 < Real.log (4 * N / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hη₀_nn : 0 ≤ renyiNonstationarity μ_ens₀ P_ens₀ :=
    renyiNonstationarity_nonneg μ_ens₀ P_ens₀
  have hnum_nn : 0 ≤ Real.log (8 * N / ε) + (M₀ : ℝ) * renyiNonstationarity μ_ens₀ P_ens₀ :=
    add_nonneg (hlog4_pos.le.trans hlog_le) (mul_nonneg (Nat.cast_nonneg M₀) hη₀_nn)
  have hSample_uncorr : 144 * ((Real.log (4 * N / ε) +
        (M₀ : ℝ) * renyiNonstationarity μ_ens₀ P_ens₀) / π₀_min) ≤
      (M₀ : ℝ) * effectiveTime P_ens₀ T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hSample₀
    have hsq_le : π₀_min ^ 2 ≤ π₀_min := by nlinarith
    exact (div_le_div_of_nonneg_right (by linarith) hπ₀_min_pos.le).trans
      (div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hπ₀_min_pos) hsq_le)
  obtain ⟨G₀, _, hG₀_prob, hG₀⟩ := good_event_transition_and_dist hM₀ hT P hμ₀ hP₀ hIrr₀ hAper₀
    hIndep₀ hMC₀ hε_pos hε_le hSample_uncorr
  refine hG₀_prob.trans (measureReal_mono_of_subset P₀ fun e he ↦ ?_)
  obtain ⟨hdist_ge, hnorm_X₀⟩ := hG₀ e he
  have hinf_ge : (1 / 2 : ℝ) * π₀_min ≤
      Finset.univ.inf' Finset.univ_nonempty (empiricalDist (fun m ↦ X e (ι m))) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (mul_le_mul_of_nonneg_left (avgMinStationaryDist_le P_ens₀ i) (by positivity)).trans
        (hdist_ge i)
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (empiricalDist (fun m ↦ X e (ι m))) :=
    lt_of_lt_of_le (by positivity) hinf_ge
  have hcorr := norm_empiricalTransitionMatrix_corrupted_sub_le hM₀ hT ι (X e) hP_target hinf_pos
  have hsqrt_le : Real.sqrt (N * Real.log (4 * N / ε) / (π₀_min * (M₀ : ℝ) * (T : ℝ))) ≤
      Real.sqrt (N * Real.log (8 * N / ε) / (π₀_min * (M₀ : ℝ) * (T : ℝ))) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le hN_pos.le) (by positivity))
  have hmin_le : min (2 * meanDeviation P_ens₀ P / π₀_min) (maxDeviation P_ens₀ P) ≤
      2 * min (meanDeviation P_ens₀ P / π₀_min) (maxDeviation P_ens₀ P) := by
    have h2 : 0 ≤ maxDeviation P_ens₀ P := maxDeviation_nonneg P_ens₀ P
    rw [mul_min_of_nonneg _ _ zero_le_two, mul_div_assoc]
    exact min_le_min_left _ (by linarith)
  have hpen_le : 2 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) /
        Finset.univ.inf' Finset.univ_nonempty (empiricalDist (fun m ↦ X e (ι m)))) ≤
      4 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / π₀_min) := by
    have hfrac := div_le_div_of_nonneg_left (by positivity : 0 ≤ ((M - M₀ : ℕ) : ℝ) / (M : ℝ))
      (by positivity : 0 < (1 / 2 : ℝ) * π₀_min) hinf_ge
    have hrew : 2 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / ((1 / 2 : ℝ) * π₀_min)) =
        4 * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / π₀_min) := by
      field_simp [hπ₀_min_pos.ne']; ring
    linarith
  change ‖empiricalTransitionMatrix (X e) - P‖ ≤ _
  dsimp only [N, π₀_min] at hsqrt_le hmin_le hpen_le
  linarith

/-- Universal-constants nonasymptotic $\ell_\infty$-operator-norm error bound for estimating a
row-stochastic transition matrix $P$ when $M_0$ rows are independent Markov chains and the
remaining $M - M_0$ rows are arbitrarily corrupted. -/
theorem transition_matrix_error_corrupted.{u, v} :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∃ C₃ > (0 : ℝ), ∃ C₄ > (0 : ℝ),
      ∀ {Ω : Type u} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
        [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
        {E : Type v} [MeasurableSpace E] {P₀ : Measure E} [IsProbabilityMeasure P₀]
        {M₀ M T : ℕ}, 0 < M₀ → 0 < T →
        ∀ (ι : Fin M₀ ↪ Fin M) {X : E → Fin M → Fin (T + 1) → Ω}
        {P : Matrix Ω Ω ℝ}, IsStochasticMatrix P →
        ∀ {μ_ens₀ : Fin M₀ → Ω → ℝ} {P_ens₀ : Fin M₀ → Matrix Ω Ω ℝ},
        (∀ m, IsProbDist (μ_ens₀ m)) → (∀ m, IsStochasticMatrix (P_ens₀ m)) →
        (∀ m, (P_ens₀ m).IsIrreducible) → (∀ m, (P_ens₀ m).IsAperiodic) →
        ProbabilityTheory.iIndepFun (fun m e ↦ X e (ι m)) P₀ →
        (∀ m, IsMarkovChainRow P₀ (fun e ↦ X e (ι m)) (μ_ens₀ m) (P_ens₀ m)) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        C₄ * ((Real.log (8 * (Fintype.card Ω : ℝ) / ε) +
            (M₀ : ℝ) * renyiNonstationarity μ_ens₀ P_ens₀) /
          (avgMinStationaryDist P_ens₀) ^ 2) ≤ (M₀ : ℝ) * effectiveTime P_ens₀ T →
        1 - ε ≤ P₀.real {e |
          ‖empiricalTransitionMatrix (X e) - P‖ ≤
            C₁ * Real.sqrt ((Fintype.card Ω : ℝ) *
              Real.log (8 * (Fintype.card Ω : ℝ) / ε) /
              (avgMinStationaryDist P_ens₀ * (M₀ : ℝ) * (T : ℝ))) +
            C₂ * min (meanDeviation P_ens₀ P / avgMinStationaryDist P_ens₀)
              (maxDeviation P_ens₀ P) +
            C₃ * ((((M - M₀ : ℕ) : ℝ) / (M : ℝ)) / avgMinStationaryDist P_ens₀)} := by
  refine ⟨7, by norm_num, 2, by norm_num, 4, by norm_num, 144, by norm_num, ?_⟩
  intro Ω _ _ _ _ _ E _ P₀ _ M₀ M T hM₀ hT ι X P hP_target μ_ens₀ P_ens₀ hμ₀ hP₀ hIrr₀ hAper₀
    hIndep₀ hMC₀ ε hε_pos hε_le hSample₀
  exact transition_matrix_error_corrupted_explicit hM₀ hT ι hP_target hμ₀ hP₀ hIrr₀ hAper₀
    hIndep₀ hMC₀ hε_pos hε_le hSample₀

end FullyCorruptedRows

/-! ### Part 5: Consistency in Large-Scale Regimes -/

section LargeScaleConsistency

private lemma eq_of_isStochasticMatrix_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω]
    {P Q : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hQ : IsStochasticMatrix Q) : P = Q := by
  ext i j
  have hPi : P i j = 1 := by have hs := hP.row_sum i; rwa [Fintype.sum_subsingleton _ j] at hs
  have hQi : Q i j = 1 := by have hs := hQ.row_sum i; rwa [Fintype.sum_subsingleton _ j] at hs
  rw [hPi, hQi]

private lemma eq_of_isProbDist_subsingleton {Ω : Type*} [Fintype Ω] [Subsingleton Ω]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) : p = q := by
  ext i
  have hpi : p i = 1 := by have hs := hp.sum_eq_one; rwa [Fintype.sum_subsingleton _ i] at hs
  have hqi : q i = 1 := by have hs := hq.sum_eq_one; rwa [Fintype.sum_subsingleton _ i] at hs
  rw [hpi, hqi]

private lemma log_const_mul_div_le_mul_log {N c ε : ℝ} (hN : 2 ≤ N) (hc : 1 < c)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    Real.log (c * N / ε) ≤ (Real.log (c / ε) / Real.log 2 + 1) * Real.log N := by
  have hN_pos : 0 < N := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc_pos : 0 < Real.log (c / ε) := Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith)
  have hlogN_ge : Real.log 2 ≤ Real.log N := Real.log_le_log zero_lt_two hN
  have hsplit : Real.log (c * N / ε) = Real.log (c / ε) + Real.log N := by
    rw [show c * N / ε = (c / ε) * N by ring, Real.log_mul (by positivity) hN_pos.ne']
  rw [hsplit, add_mul, one_mul]
  have hmul : Real.log (c / ε) ≤ (Real.log (c / ε) / Real.log 2) * Real.log N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlogN_ge hlogc_pos.le
  linarith

/-- Large-scale consistency in probability of the empirical transition matrix $\hat{P}_\nu$ for a
sequence of row-stochastic target matrices $P_\nu$ as $\nu \to \infty$, provided
$M_\nu T'_\nu \gg |\Omega_\nu| \log |\Omega_\nu| / \bar{\pi}_{\min,\nu}$,
$T'_\nu \gg \eta_\nu / \bar{\pi}_{\min,\nu}$, and
$\min(\Delta_{1,\nu} / \bar{\pi}_{\min,\nu}, \Delta_{\infty,\nu}) \to 0$. -/
theorem transition_matrix_consistency.{u, v} {Ω : ℕ → Type u}
    [∀ ν, Fintype (Ω ν)] [∀ ν, DecidableEq (Ω ν)] [∀ ν, Nonempty (Ω ν)]
    [∀ ν, MeasurableSpace (Ω ν)] [∀ ν, DiscreteMeasurableSpace (Ω ν)]
    {E : ℕ → Type v} [∀ ν, MeasurableSpace (E ν)] {P₀ : ∀ ν, Measure (E ν)}
    [∀ ν, IsProbabilityMeasure (P₀ ν)]
    {M T : ℕ → ℕ} (hM : ∀ ν, 0 < M ν) (hT : ∀ ν, 0 < T ν)
    {X : ∀ ν, E ν → Fin (M ν) → Fin (T ν + 1) → Ω ν}
    {P : ∀ ν, Matrix (Ω ν) (Ω ν) ℝ} (hP_target : ∀ ν, IsStochasticMatrix (P ν))
    {μ_ens : ∀ ν, Fin (M ν) → Ω ν → ℝ}
    {P_ens : ∀ ν, Fin (M ν) → Matrix (Ω ν) (Ω ν) ℝ}
    (hμ : ∀ ν m, IsProbDist (μ_ens ν m))
    (hP : ∀ ν m, IsStochasticMatrix (P_ens ν m))
    (hIrr : ∀ ν m, (P_ens ν m).IsIrreducible)
    (hAper : ∀ ν m, (P_ens ν m).IsAperiodic)
    (hIndep : ∀ ν, ProbabilityTheory.iIndepFun (fun m e ↦ X ν e m) (P₀ ν))
    (hMC : ∀ ν m, IsMarkovChainRow (P₀ ν) (fun e ↦ X ν e m) (μ_ens ν m) (P_ens ν m))
    (hMT : Filter.Tendsto (fun ν ↦
        (Fintype.card (Ω ν) : ℝ) * Real.log (Fintype.card (Ω ν)) /
          (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * effectiveTime (P_ens ν) (T ν)))
      Filter.atTop (nhds 0))
    (hT_eta : Filter.Tendsto (fun ν ↦
        renyiNonstationarity (μ_ens ν) (P_ens ν) /
          (avgMinStationaryDist (P_ens ν) * effectiveTime (P_ens ν) (T ν)))
      Filter.atTop (nhds 0))
    (hBias : Filter.Tendsto (fun ν ↦
        min (meanDeviation (P_ens ν) (P ν) / avgMinStationaryDist (P_ens ν))
          (maxDeviation (P_ens ν) (P ν)))
      Filter.atTop (nhds 0)) :
    ∀ δ > 0, Filter.Tendsto (fun ν ↦
        (P₀ ν).real {e | δ ≤ ‖empiricalTransitionMatrix (X ν e) - P ν‖})
      Filter.atTop (nhds 0) := by
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  let ε : ℝ := min (ε' / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε') zero_lt_one
  have hε_le : ε ≤ 1 := min_le_right _ _
  have hε_lt : ε < ε' := (min_le_left _ _).trans_lt (half_lt_self hε')
  let K : ℝ := Real.log (4 / ε) / Real.log 2 + 1
  have hK_pos : 0 < K := add_pos (div_pos (Real.log_pos (by rw [lt_div_iff₀ hε_pos]; linarith))
    (Real.log_pos one_lt_two)) zero_lt_one
  let a : ℕ → ℝ := fun ν ↦ (Fintype.card (Ω ν) : ℝ) * Real.log (Fintype.card (Ω ν)) /
    (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * effectiveTime (P_ens ν) (T ν))
  let b : ℕ → ℝ := fun ν ↦ renyiNonstationarity (μ_ens ν) (P_ens ν) /
    (avgMinStationaryDist (P_ens ν) * effectiveTime (P_ens ν) (T ν))
  let c : ℕ → ℝ := fun ν ↦
    min (meanDeviation (P_ens ν) (P ν) / avgMinStationaryDist (P_ens ν))
      (maxDeviation (P_ens ν) (P ν))
  have h1 : Filter.Tendsto (fun ν ↦ 144 * (K * a ν + b ν)) Filter.atTop (nhds 0) := by
    simpa using (hMT.const_mul K |>.add hT_eta).const_mul 144
  have hKa : Filter.Tendsto (fun ν ↦ K * a ν) Filter.atTop (nhds 0) := by
    simpa using hMT.const_mul K
  have hsqrt : Filter.Tendsto (fun ν ↦ Real.sqrt (K * a ν)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hKa
  have h2 : Filter.Tendsto (fun ν ↦ 7 * Real.sqrt (K * a ν) + 2 * c ν) Filter.atTop (nhds 0) := by
    simpa using (hsqrt.const_mul 7).add (hBias.const_mul 2)
  filter_upwards [h1.eventually (gt_mem_nhds zero_lt_one),
    h2.eventually (gt_mem_nhds (half_pos hδ))] with ν hν1 hν2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  by_cases hcard : Fintype.card (Ω ν) ≤ 1
  · have hsub : Subsingleton (Ω ν) := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hempty : {e : E ν | δ ≤ ‖empiricalTransitionMatrix (X ν e) - P ν‖} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [eq_of_isStochasticMatrix_subsingleton
        (empiricalTransitionMatrix_isStochasticMatrix (X ν e)) (hP_target ν), sub_self, norm_zero]
      exact hδ
    rw [hempty, measureReal_empty]; exact hε'
  · push Not at hcard
    have hN_ge2 : (2 : ℝ) ≤ (Fintype.card (Ω ν) : ℝ) := by exact_mod_cast hcard
    have hN_ge1 : (1 : ℝ) ≤ (Fintype.card (Ω ν) : ℝ) := by linarith
    have hN_pos : (0 : ℝ) < (Fintype.card (Ω ν) : ℝ) := by linarith
    have hM_pos : (0 : ℝ) < (M ν : ℝ) := Nat.cast_pos.mpr (hM ν)
    have hπ_pos : 0 < avgMinStationaryDist (P_ens ν) :=
      avgMinStationaryDist_pos (hM ν) (hP ν) (hIrr ν)
    have hT'_pos : 0 < effectiveTime (P_ens ν) (T ν) :=
      effectiveTime_pos (minPseudoSpectralGap_pos (hM ν) (hP ν) (hIrr ν) (hAper ν)) (hT ν)
    have hT'_le_T : effectiveTime (P_ens ν) (T ν) ≤ (T ν : ℝ) :=
      effectiveTime_le (hM ν) (hP ν) (hIrr ν) (hAper ν) (T ν)
    have hlog_bound := log_const_mul_div_le_mul_log hN_ge2 (by norm_num : (1 : ℝ) < 4) hε_pos hε_le
    have hlogN_pos : 0 < Real.log (Fintype.card (Ω ν)) := Real.log_pos (by linarith)
    have hlog_bound_N : Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) ≤
        K * ((Fintype.card (Ω ν) : ℝ) * Real.log (Fintype.card (Ω ν))) :=
      hlog_bound.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hlogN_pos.le hN_ge1) hK_pos.le)
    have hSample : 144 * ((Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) +
          (M ν : ℝ) * renyiNonstationarity (μ_ens ν) (P_ens ν)) /
        avgMinStationaryDist (P_ens ν)) ≤ (M ν : ℝ) * effectiveTime (P_ens ν) (T ν) := by
      rw [← div_le_one (mul_pos hM_pos hT'_pos)]
      have hrew : 144 * ((Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) +
            (M ν : ℝ) * renyiNonstationarity (μ_ens ν) (P_ens ν)) /
          avgMinStationaryDist (P_ens ν)) / ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν)) =
          144 * (Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) /
            (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * effectiveTime (P_ens ν) (T ν)) +
            b ν) := by dsimp only [b]; field_simp [hπ_pos.ne', hM_pos.ne', hT'_pos.ne']
      have hdiv_le : Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) /
          (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * effectiveTime (P_ens ν) (T ν)) ≤
          K * a ν := by
        dsimp only [a]; rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog_bound_N (by positivity)
      rw [hrew]; linarith
    have hgood := transition_matrix_error_explicit (hM ν) (hT ν) (P ν) (hμ ν) (hP ν) (hIrr ν)
      (hAper ν) (hIndep ν) (hMC ν) hε_pos hε_le hSample
    set B_ν : ℝ := 7 * Real.sqrt ((Fintype.card (Ω ν) : ℝ) *
        Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) /
        (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * (T ν : ℝ))) + 2 * c ν
    have hB_lt_δ : B_ν < δ := by
      have hrad : (Fintype.card (Ω ν) : ℝ) * Real.log (4 * (Fintype.card (Ω ν) : ℝ) / ε) /
          (avgMinStationaryDist (P_ens ν) * (M ν : ℝ) * (T ν : ℝ)) ≤ K * a ν := by
        refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_bound hN_pos.le)
          (by positivity) (mul_le_mul_of_nonneg_left hT'_le_T (by positivity))).trans_eq ?_
        dsimp only [a]; ring
      have hsqrt_le := Real.sqrt_le_sqrt hrad
      have hB_le : B_ν ≤ 7 * Real.sqrt (K * a ν) + 2 * c ν := by dsimp only [B_ν]; linarith
      exact (hB_le.trans_lt hν2).trans (half_lt_self hδ)
    obtain ⟨hX_meas, _⟩ := map_eq_ensemblePathLaw (hIndep ν) (hMC ν)
    have hA_meas : MeasurableSet {e : E ν | ‖empiricalTransitionMatrix (X ν e) - P ν‖ ≤ B_ν} :=
      (MeasurableSet.of_discrete
        (s := {x : Fin (M ν) → Fin (T ν + 1) → Ω ν |
          ‖empiricalTransitionMatrix x - P ν‖ ≤ B_ν})).preimage hX_meas
    have hdisj : {e : E ν | δ ≤ ‖empiricalTransitionMatrix (X ν e) - P ν‖} ⊆
        {e : E ν | ‖empiricalTransitionMatrix (X ν e) - P ν‖ ≤ B_ν}ᶜ := fun e he ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le] at he ⊢
      exact hB_lt_δ.trans_le he
    exact (measureReal_le_of_one_sub_le (P₀ ν) hA_meas hdisj hgood).trans_lt hε_lt

/-- Large-scale consistency in probability of the empirical state-visit distribution $\hat{\pi}_\nu$
for the stationary distribution $\pi_\nu$ of $P_\nu$ as $\nu \to \infty$, provided
$M_\nu T'_\nu \gg \log |\Omega_\nu|$, $T'_\nu \gg \eta_\nu$, and
$\|\bar{\pi}_\nu - \pi_\nu\|_\infty \to 0$. -/
theorem stationary_distribution_consistency.{u, v} {Ω : ℕ → Type u}
    [∀ ν, Fintype (Ω ν)] [∀ ν, DecidableEq (Ω ν)] [∀ ν, Nonempty (Ω ν)]
    [∀ ν, MeasurableSpace (Ω ν)] [∀ ν, DiscreteMeasurableSpace (Ω ν)]
    {E : ℕ → Type v} [∀ ν, MeasurableSpace (E ν)] {P₀ : ∀ ν, Measure (E ν)}
    [∀ ν, IsProbabilityMeasure (P₀ ν)]
    {M T : ℕ → ℕ} (hM : ∀ ν, 0 < M ν) (hT : ∀ ν, 0 < T ν)
    {X : ∀ ν, E ν → Fin (M ν) → Fin (T ν + 1) → Ω ν}
    (P : ∀ ν, Matrix (Ω ν) (Ω ν) ℝ)
    {μ_ens : ∀ ν, Fin (M ν) → Ω ν → ℝ}
    {P_ens : ∀ ν, Fin (M ν) → Matrix (Ω ν) (Ω ν) ℝ}
    (hμ : ∀ ν m, IsProbDist (μ_ens ν m))
    (hP : ∀ ν m, IsStochasticMatrix (P_ens ν m))
    (hIrr : ∀ ν m, (P_ens ν m).IsIrreducible)
    (hAper : ∀ ν m, (P_ens ν m).IsAperiodic)
    (hIndep : ∀ ν, ProbabilityTheory.iIndepFun (fun m e ↦ X ν e m) (P₀ ν))
    (hMC : ∀ ν m, IsMarkovChainRow (P₀ ν) (fun e ↦ X ν e m) (μ_ens ν m) (P_ens ν m))
    (hMT : Filter.Tendsto (fun ν ↦
        Real.log (Fintype.card (Ω ν)) / ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν)))
      Filter.atTop (nhds 0))
    (hT_eta : Filter.Tendsto (fun ν ↦
        renyiNonstationarity (μ_ens ν) (P_ens ν) / effectiveTime (P_ens ν) (T ν))
      Filter.atTop (nhds 0))
    (hBias : Filter.Tendsto (fun ν ↦ ‖avgStationaryDist (P_ens ν) - stationaryDist (P ν)‖)
      Filter.atTop (nhds 0)) :
    ∀ δ > 0, Filter.Tendsto (fun ν ↦
        (P₀ ν).real {e | δ ≤ ‖empiricalDist (X ν e) - stationaryDist (P ν)‖})
      Filter.atTop (nhds 0) := by
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  let ε : ℝ := min (ε' / 2) 1
  have hε_pos : 0 < ε := lt_min (half_pos hε') zero_lt_one
  have hε_le : ε ≤ 1 := min_le_right _ _
  have hε_lt : ε < ε' := (min_le_left _ _).trans_lt (half_lt_self hε')
  let L : ℝ := Real.log (2 / ε) / Real.log 2 + 1
  let a : ℕ → ℝ := fun ν ↦
    Real.log (Fintype.card (Ω ν)) / ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν))
  let b : ℕ → ℝ := fun ν ↦
    renyiNonstationarity (μ_ens ν) (P_ens ν) / effectiveTime (P_ens ν) (T ν)
  let c : ℕ → ℝ := fun ν ↦ ‖avgStationaryDist (P_ens ν) - stationaryDist (P ν)‖
  have hLab : Filter.Tendsto (fun ν ↦ L * a ν + b ν) Filter.atTop (nhds 0) := by
    simpa using (hMT.const_mul L).add hT_eta
  have hsqrt : Filter.Tendsto (fun ν ↦ Real.sqrt (L * a ν + b ν)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hLab
  have hconv : Filter.Tendsto
      (fun ν ↦ Real.sqrt 56 * Real.sqrt (L * a ν + b ν) + c ν) Filter.atTop (nhds 0) := by
    simpa using (hsqrt.const_mul (Real.sqrt 56)).add hBias
  filter_upwards [hconv.eventually (gt_mem_nhds (half_pos hδ))] with ν hν
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  by_cases hcard : Fintype.card (Ω ν) ≤ 1
  · have hsub : Subsingleton (Ω ν) := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hempty : {e : E ν | δ ≤ ‖empiricalDist (X ν e) - stationaryDist (P ν)‖} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [eq_of_isProbDist_subsingleton (empiricalDist_isProbDist (hM ν) (hT ν) (X ν e))
        (stationaryDist_isProbDist (P ν)), sub_self, norm_zero]
      exact hδ
    rw [hempty, measureReal_empty]; exact hε'
  · push Not at hcard
    have hN_ge2 : (2 : ℝ) ≤ (Fintype.card (Ω ν) : ℝ) := by exact_mod_cast hcard
    have hM_pos : (0 : ℝ) < (M ν : ℝ) := Nat.cast_pos.mpr (hM ν)
    have hT'_pos : 0 < effectiveTime (P_ens ν) (T ν) :=
      effectiveTime_pos (minPseudoSpectralGap_pos (hM ν) (hP ν) (hIrr ν) (hAper ν)) (hT ν)
    have hlog_bound := log_const_mul_div_le_mul_log hN_ge2 one_lt_two hε_pos hε_le
    have hgood := stationary_distribution_target_error_explicit (hM ν) (hT ν) (P ν) (hμ ν) (hP ν)
      (hIrr ν) (hAper ν) (hIndep ν) (hMC ν) hε_pos hε_le
    set B_ν : ℝ := Real.sqrt 56 * Real.sqrt ((Real.log (2 * (Fintype.card (Ω ν) : ℝ) / ε) +
        (M ν : ℝ) * renyiNonstationarity (μ_ens ν) (P_ens ν)) /
        ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν))) + c ν
    have hB_lt_δ : B_ν < δ := by
      have hrad : (Real.log (2 * (Fintype.card (Ω ν) : ℝ) / ε) +
            (M ν : ℝ) * renyiNonstationarity (μ_ens ν) (P_ens ν)) /
          ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν)) ≤ L * a ν + b ν := by
        have hrew : (L * Real.log (Fintype.card (Ω ν)) +
              (M ν : ℝ) * renyiNonstationarity (μ_ens ν) (P_ens ν)) /
            ((M ν : ℝ) * effectiveTime (P_ens ν) (T ν)) = L * a ν + b ν := by
          dsimp only [a, b]; field_simp [hM_pos.ne', hT'_pos.ne']
        rw [← hrew]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg 56)
      have hB_le : B_ν ≤ Real.sqrt 56 * Real.sqrt (L * a ν + b ν) + c ν := by
        dsimp only [B_ν]; linarith
      exact (hB_le.trans_lt hν).trans (half_lt_self hδ)
    obtain ⟨hX_meas, _⟩ := map_eq_ensemblePathLaw (hIndep ν) (hMC ν)
    have hA_meas :
        MeasurableSet {e : E ν | ‖empiricalDist (X ν e) - stationaryDist (P ν)‖ ≤ B_ν} :=
      (MeasurableSet.of_discrete
        (s := {x : Fin (M ν) → Fin (T ν + 1) → Ω ν |
          ‖empiricalDist x - stationaryDist (P ν)‖ ≤ B_ν})).preimage hX_meas
    have hdisj : {e : E ν | δ ≤ ‖empiricalDist (X ν e) - stationaryDist (P ν)‖} ⊆
        {e : E ν | ‖empiricalDist (X ν e) - stationaryDist (P ν)‖ ≤ B_ν}ᶜ := fun e he ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le] at he ⊢
      exact hB_lt_δ.trans_le he
    exact (measureReal_le_of_one_sub_le (P₀ ν) hA_meas hdisj hgood).trans_lt hε_lt

end LargeScaleConsistency

end Papers.arxiv_2506_20325
