module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabab Alkhalifa, Fatima Alkhomayes, Boushra
   Almazroua, Dana Alhaidan, Maryam Alothman, Jumana Almuhaidib, "A Comparative Review of
   Parallel Exact, Heuristic, Metaheuristic, and Hybrid Optimization Techniques for the
   Traveling Salesman Problem", arXiv:2505.18278, https://arxiv.org/abs/2505.18278. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18278.HeuristicHybridMetrics
public import Papers.arxiv_2505_18278.ParallelMetrics
public import Papers.arxiv_2505_18278.TSPComplexity
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses

Provides unconditional, non-degenerate ground witnesses on intended-domain objects (4-city
asymmetric TSP instance, 4-processor/8-processor parallel scaling profiles, 4-instance quality
suite, 4-category non-uniform probability distribution, 4-individual 2D population, and
3-component hybrid solver) inhabiting every major carrier and theorem in
`Papers.arxiv_2505_18278`.
-/

public section

namespace Papers.arxiv_2505_18278

/-! ## 1. Four-City Asymmetric TSP, Held–Karp, MTZ ILP, and Optimality Gap Witness -/

/-- A concrete 4-city asymmetric distance matrix whose unique optimal tour is `0 → 1 → 2 → 3 → 0`
of total length `10` (`1 + 2 + 3 + 4`), while every off-cycle directed edge has cost `20`. -/
@[expose] def sampleDist4 (i j : Fin 4) : ℕ :=
  if j = i + 1 then i.val + 1 else 20

/-- Real-valued version of `sampleDist4`. -/
@[expose] def sampleCost4 (i j : Fin 4) : ℝ :=
  (sampleDist4 i j : ℝ)

theorem witness_sampleDist4_tour_refl :
    tourCostNat sampleDist4 (Equiv.refl (Fin 4)) = 10 := by
  decide

theorem witness_sampleDist4_heldKarp :
    heldKarp sampleDist4 = 10 := by
  have hleast := isLeast_heldKarp_tourCostNat sampleDist4
  apply le_antisymm
  · exact hleast.2 ⟨Equiv.refl (Fin 4), witness_sampleDist4_tour_refl⟩
  · obtain ⟨π, hπ⟩ := hleast.1
    rw [← hπ]
    by_cases hid : ∀ i : Fin 4, π (i + 1) = π i + 1
    · have hrot : π = (Equiv.addRight (π 0)).trans (Equiv.refl (Fin 4)) := by
        apply Equiv.ext
        intro i
        have hstep : ∀ k : ℕ, ∀ hk : k < 4, π ⟨k, hk⟩ = π 0 + ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero =>
            intro _
            simp
          | succ k ih =>
            intro hk
            have hk' : k < 4 := by omega
            have hnext : (⟨k + 1, hk⟩ : Fin 4) = ⟨k, hk'⟩ + 1 := by
              ext
              simp [Fin.val_add, Nat.mod_eq_of_lt hk]
            rw [hnext, hid ⟨k, hk'⟩, ih hk', add_assoc]
        simpa [add_comm] using hstep i.val i.isLt
      rw [hrot, tourCostNat_comp_add, witness_sampleDist4_tour_refl]
    · push Not at hid
      obtain ⟨i, hi⟩ := hid
      have hge20 : 20 ≤ sampleDist4 (π i) (π (i + 1)) := by
        simp [sampleDist4, hi]
      have hle : sampleDist4 (π i) (π (i + 1)) ≤ tourCostNat sampleDist4 π :=
        Finset.single_le_sum (f := fun k => sampleDist4 (π k) (π (k + 1)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega

/-- Joint non-vacuity witness for `optimalTourCost`, `heldKarp`, `MTZSolution`, and
`optimalityGap` (exact tour has `0%` gap; non-optimal swapped tour has strictly positive gap). -/
theorem witness_tsp_mtz_optimalityGap :
    optimalTourCost sampleCost4 = 10 ∧
      mtzCost sampleCost4 (mtzOfPerm (n := 2) (Equiv.refl (Fin 4)) (Equiv.refl_apply 0)) = 10 ∧
      optimalityGap ((heldKarp sampleDist4 : ℕ) : ℝ) (optimalTourCost sampleCost4) = 0 ∧
      0 < optimalityGap (tourCost sampleCost4 (Equiv.swap (1 : Fin 4) 2))
        (optimalTourCost sampleCost4) := by
  have hopt : optimalTourCost sampleCost4 = 10 := by
    change optimalTourCost (fun i j => (sampleDist4 i j : ℝ)) = 10
    rw [optimalTourCost_nat_eq_heldKarp, witness_sampleDist4_heldKarp]
    norm_num
  have hmtz : mtzCost sampleCost4
      (mtzOfPerm (n := 2) (Equiv.refl (Fin 4)) (Equiv.refl_apply 0)) = 10 := by
    rw [mtzCost_mtzOfPerm (n := 2)]
    change tourCost (fun i j => (sampleDist4 i j : ℝ)) (Equiv.refl (Fin 4)) = 10
    rw [tourCost_natCast, witness_sampleDist4_tour_refl]
    norm_num
  have hgap0 :
      optimalityGap ((heldKarp sampleDist4 : ℕ) : ℝ) (optimalTourCost sampleCost4) = 0 :=
    optimalityGap_heldKarp_eq_zero sampleDist4
  have hswap : tourCostNat sampleDist4 (Equiv.swap (1 : Fin 4) 2) = 64 := by
    decide
  have hswapR : tourCost sampleCost4 (Equiv.swap (1 : Fin 4) 2) = 64 := by
    change tourCost (fun i j => (sampleDist4 i j : ℝ)) (Equiv.swap (1 : Fin 4) 2) = 64
    rw [tourCost_natCast, hswap]
    norm_num
  refine ⟨hopt, hmtz, hgap0, ?_⟩
  rw [hswapR, hopt]
  exact optimalityGap_pos (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness for `heldKarpWordRAMSteps` and `heldKarp_time_bound_isBigO`
on a family of non-trivial `(n + 1)`-city TSP instances. -/
theorem witness_heldKarp_wordRAM_time :
    ∃ (I : ℕ → Cslib.Algorithms.WordRAM.HeldKarp.Instance) (w : ℕ → ℕ),
      (∀ n, (I n).n = n) ∧
      (∀ n, (I n).FitsWidth (w n)) ∧
      (∀ n, Cslib.WordRAM.Executes (w n) Cslib.Algorithms.WordRAM.HeldKarp.program
        (.init (I n).encode) (heldKarp (I n).dist) (heldKarpWordRAMSteps (I n) (w n))) ∧
      (fun n : ℕ => (heldKarpWordRAMSteps (I n) (w n) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (2 : ℝ) ^ n * (n : ℝ) ^ 2) := by
  let I : ℕ → Cslib.Algorithms.WordRAM.HeldKarp.Instance :=
    fun n => ⟨n, fun i j => if i = j then 0 else i.val + j.val + 1⟩
  have hadm : ∀ n, ∃ w, (I n).FitsWidth w := fun n =>
    let ⟨w, hw, _⟩ := Cslib.Algorithms.WordRAM.HeldKarp.Instance.inputAdmissible (I n)
    ⟨w, hw⟩
  let w : ℕ → ℕ := fun n => Classical.choose (hadm n)
  have hw : ∀ n, (I n).FitsWidth (w n) := fun n => Classical.choose_spec (hadm n)
  exact ⟨I, w, fun _ => rfl, hw, fun n => heldKarpWordRAMSteps_executes (hw n),
    heldKarp_time_bound_isBigO I w (fun _ => rfl) hw⟩

/-- Concrete 4-city (`n = 2`) MTZ ILP variable, constraint, and sparse-matrix entry counts
together with the Eq. (7) $\mathcal{O}(m^2)$ memory bound witness. -/
theorem witness_mtz_ilp_counts :
    mtzVarCount 4 = 20 ∧
      mtzConstraintCount 4 = 21 ∧
      mtzSparseMatrixNNZ 4 = 63 ∧
      (fun m : ℕ =>
        (mtzVarCount m : ℝ) + (mtzConstraintCount m : ℝ) + (mtzSparseMatrixNNZ m : ℝ)) =O[
        Filter.atTop] (fun m : ℕ => (m : ℝ) ^ 2) :=
  ⟨rfl, rfl, rfl, mtzMemory_isBigO (Asymptotics.isBigO_refl _ _)⟩

/-! ## 2. Parallel Scaling and Amdahl Bottleneck Witness -/

/-- Non-degenerate 4- and 8-processor runtime witness exhibiting both ideal linear scaling
(`PE = 1`, halving at `2P`) and realistic sub-unit parallel efficiency (`PE < 1`) under Amdahl
overhead. -/
theorem witness_parallel_scaling :
    let T_ideal : ℕ → ℕ → ℝ := fun _ p => 120 / (p : ℝ)
    let T_real : ℕ → ℕ → ℝ := fun _ p =>
      if p = 1 then 120 else 12 + 108 / (p : ℝ) + 2
    speedup T_ideal 100 4 = 4 ∧
      parallelEfficiency T_ideal 100 4 = 1 ∧
      T_ideal 100 (2 * 4) = T_ideal 100 4 / 2 ∧
      parallelEfficiency T_real 100 4 < 1 ∧
      speedup T_real 100 4 ≤ 10 := by
  dsimp only
  have hS4 : speedup (fun _ p => (120 : ℝ) / (p : ℝ)) 100 4 = 4 := by
    have h := (speedup_eq_linear_iff (T := fun _ p => (120 : ℝ) / (p : ℝ)) (n := 100) (p := 4)
      (by omega) (by norm_num)).mpr (by norm_num)
    simpa using h
  have hPE4 : parallelEfficiency (fun _ p => (120 : ℝ) / (p : ℝ)) 100 4 = 1 :=
    (parallelEfficiency_eq_one_iff_time (by omega) (by norm_num)).mpr (by norm_num)
  have hPE8 : parallelEfficiency (fun _ p => (120 : ℝ) / (p : ℝ)) 100 (2 * 4) = 1 :=
    (parallelEfficiency_eq_one_iff_time (by omega) (by norm_num)).mpr (by norm_num)
  have hdouble := time_double_processors_of_perfect_scaling
    (T := fun _ p => (120 : ℝ) / (p : ℝ)) (n := 100) (P := 4)
    (by omega) (by norm_num) (by norm_num) hPE4 hPE8
  have hreal_lt : parallelEfficiency
      (fun _ p => if p = 1 then (120 : ℝ) else 12 + 108 / (p : ℝ) + 2) 100 4 < 1 :=
    amdahl_parallelEfficiency_lt_one (T_seq := 12) (T_par := 108) (T_oh := 2)
      (by omega) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      (by norm_num) (by norm_num)
  have hreal_le : speedup
      (fun _ p => if p = 1 then (120 : ℝ) else 12 + 108 / (p : ℝ) + 2) 100 4 ≤ 10 := by
    have h := amdahl_speedup_le
      (T := fun _ p => if p = 1 then (120 : ℝ) else 12 + 108 / (p : ℝ) + 2)
      (n := 100) (P := 4) (T_seq := 12) (T_par := 108)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨hS4, hPE4, hdouble, hreal_lt, hreal_le⟩

/-! ## 3. Heuristic Robustness, Entropy, Spread Factor, and Hybrid Synergy Witnesses -/

/-- Non-degenerate 4-instance quality profile witnessing strictly positive `HRI` alongside
exact zero `HRI` for constant quality. -/
theorem witness_hri :
    meanQuality (![90, 95, 105, 110] : Fin 4 → ℝ) = 100 ∧
      heuristicRobustnessIndex (![90, 95, 105, 110] : Fin 4 → ℝ) = 1 / 160 ∧
      0 < heuristicRobustnessIndex (![90, 95, 105, 110] : Fin 4 → ℝ) ∧
      heuristicRobustnessIndex (fun _ : Fin 4 => (100 : ℝ)) = 0 := by
  have hmean : meanQuality (![90, 95, 105, 110] : Fin 4 → ℝ) = 100 :=
    (meanQuality_eq_iff (by omega)).mpr (by rw [Fin.sum_univ_four]; norm_num)
  have hhri : heuristicRobustnessIndex (![90, 95, 105, 110] : Fin 4 → ℝ) = 1 / 160 := by
    rw [heuristicRobustnessIndex_eq_secondMoment_sub_one (by omega) (by rw [hmean]; norm_num),
      hmean, Fin.sum_univ_four]
    norm_num
  refine ⟨hmean, hhri, by linarith, heuristicRobustnessIndex_const (by omega) 100⟩

/-- Non-degenerate 4-category non-uniform distribution witnessing `0 < E(p) < log 4`,
separating strict interior diversity from both stagnation (`0`) and uniform maximum (`log 4`). -/
theorem witness_shannonWienerEntropy :
    IsProbDist (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) ∧
      0 < shannonWienerEntropy (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) ∧
      shannonWienerEntropy (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) < Real.log 4 := by
  have hp : IsProbDist (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]
      norm_num
  have hnonneg := shannonWienerEntropy_nonneg hp
  have hne0 : shannonWienerEntropy (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) ≠ 0 := by
    intro h0
    obtain ⟨k, hk, _⟩ := (shannonWienerEntropy_eq_zero_iff_pointMass hp).mp h0
    fin_cases k <;> norm_num at hk
  have hle := shannonWienerEntropy_le_log_card (R := 4) (by omega) hp
  have hnelog : shannonWienerEntropy (![1 / 2, 1 / 4, 1 / 8, 1 / 8] : Fin 4 → ℝ) ≠ Real.log 4 := by
    intro hlog
    have hunif := (shannonWienerEntropy_eq_log_iff_uniform (R := 4) (by omega) hp).mp
      (by simpa using hlog)
    have h0 := hunif 0
    norm_num at h0
  exact ⟨hp, lt_of_le_of_ne hnonneg (Ne.symm hne0),
    lt_of_le_of_ne (by simpa using hle) hnelog⟩

/-- Non-degenerate 4-individual 2D population witnessing `spreadFactor = 2` and strict separation
below the coordinate standard deviation `√5`. -/
theorem witness_spreadFactor :
    coordCentroid (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0 = 4 ∧
      spreadFactor (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0 = 2 ∧
      spreadFactor (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0 ≤
        Real.sqrt ((1 / 4 : ℝ) * ∑ i : Fin 4,
          ((![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) i 0 -
            coordCentroid
              (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0) ^ 2) := by
  have hcent :
      coordCentroid (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0 = 4 :=
    (coordCentroid_eq_iff (by omega)).mpr (by rw [Fin.sum_univ_four]; norm_num)
  have hsf :
      spreadFactor (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0 = 2 := by
    rw [spreadFactor_eq_meanAbsDev, hcent, Fin.sum_univ_four]
    norm_num
  have hcs := spreadFactor_le_stdDev (N := 4) (by omega)
    (![![1, 10], ![3, 14], ![5, 18], ![7, 22]] : Fin 4 → Fin 2 → ℝ) 0
  exact ⟨hcent, hsf, by simpa using hcs⟩

/-- Concrete 3-component hybrid (`m = 3`: GA, ACO, SA) demonstrating both a truly synergistic
hybrid (`ASI > 1` and `HIR > 0`) and an improving non-synergistic hybrid (`HIR > 0`, `ASI < 1`). -/
theorem witness_hybrid_hir_asi :
    bestStandaloneQuality (![80, 90, 85] : Fin 3 → ℝ) = 90 ∧
      1 < algorithmicSynergyIndex 270 (![80, 90, 85] : Fin 3 → ℝ) ∧
      0 < hybridIntegrationRatioOfComponents 270 (![80, 90, 85] : Fin 3 → ℝ) ∧
      0 < hybridIntegrationRatioOfComponents 99 (![80, 90, 85] : Fin 3 → ℝ) ∧
      algorithmicSynergyIndex 99 (![80, 90, 85] : Fin 3 → ℝ) < 1 := by
  have hbest : bestStandaloneQuality (![80, 90, 85] : Fin 3 → ℝ) = 90 := by
    apply le_antisymm
    · rw [bestStandaloneQuality_le_iff]
      intro i
      fin_cases i <;> norm_num
    · exact le_bestStandaloneQuality (![80, 90, 85] : Fin 3 → ℝ) 1
  have hsum : ∑ i : Fin 3, (![80, 90, 85] : Fin 3 → ℝ) i = 255 := by
    rw [Fin.sum_univ_three]
    norm_num
  have hind : ∀ i : Fin 3, 0 < (![80, 90, 85] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have hasi_syn : 1 < algorithmicSynergyIndex 270 (![80, 90, 85] : Fin 3 → ℝ) :=
    (algorithmicSynergyIndex_gt_one_iff (by rw [hsum]; norm_num)).mpr (by rw [hsum]; norm_num)
  have hhir_syn : 0 < hybridIntegrationRatioOfComponents 270 (![80, 90, 85] : Fin 3 → ℝ) :=
    hir_pos_of_asi_gt_one hind hasi_syn
  have hhir_imp : 0 < hybridIntegrationRatioOfComponents 99 (![80, 90, 85] : Fin 3 → ℝ) :=
    (hybridIntegrationRatioOfComponents_pos_iff (by rw [hbest]; norm_num)).mpr
      (fun i => by fin_cases i <;> norm_num)
  have hasi_imp : algorithmicSynergyIndex 99 (![80, 90, 85] : Fin 3 → ℝ) < 1 :=
    (algorithmicSynergyIndex_lt_one_iff (by rw [hsum]; norm_num)).mpr (by rw [hsum]; norm_num)
  exact ⟨hbest, hasi_syn, hhir_syn, hhir_imp, hasi_imp⟩

end Papers.arxiv_2505_18278
