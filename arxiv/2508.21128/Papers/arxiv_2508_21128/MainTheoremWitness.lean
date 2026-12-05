module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyin Zhang, Florian Pein, Idris A. Eckley,
   "Detection of collective and point anomalies in the presence of trend and seasonality",
   arXiv:2508.21128 (v1), https://arxiv.org/abs/2508.21128. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21128.MainTheorem
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witness for `Theorem 1`

This module constructs an explicit, non-degenerate family of STAD models (`K_bound = 1`,
`P_per = 2`, `Q = 2`, quadratic trend `β = ![1, 2, 1]`, nonzero zero-mean periodic seasonality
`θ`, single collective anomaly of magnitude `2` and proportional length `2 * (n / 1000)`, lag
`D n = 10 * (n / 1000)`, i.i.d. `N(0, 1)` Gaussian noise, and i.i.d. uniform subsampling variables
on explicit product probability spaces) and proves that all hypotheses and non-degeneracy
conditions of `theorem_main` hold jointly under standard Lean axioms
(`exists_theorem_main_intended_witness`).
-/

public section

namespace Papers.arxiv_2508_21128

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix NNReal Topology

section IntendedDomainWitness

private lemma isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hcard : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa using ENNReal.div_self hcard (ENNReal.natCast_ne_top (Fintype.card α))

private lemma indepFun_of_measurePreserving {Ω Ω' α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'}
    {proj : Ω → Ω'} (hproj : MeasurePreserving proj μ ν) {f : Ω' → α} {g : Ω' → β}
    (hf : Measurable f) (hg : Measurable g) (hind : f ⟂ᵢ[ν] g) :
    (f ∘ proj) ⟂ᵢ[μ] (g ∘ proj) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hproj.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hproj.measure_preimage (hf hs).nullMeasurableSet,
    hproj.measure_preimage (hg ht).nullMeasurableSet]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

private lemma iIndepFun_of_measurePreserving {ι Ω Ω' : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} {ν : Measure Ω'} {proj : Ω → Ω'} (hproj : MeasurePreserving proj μ ν)
    {X : ∀ i, Ω' → β i} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X ν) :
    iIndepFun (fun i ↦ X i ∘ proj) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets H
  have hmeas : MeasurableSet (⋂ i ∈ S, (X i) ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hX i) (H i hi)
  have hpre : (⋂ i ∈ S, (X i ∘ proj) ⁻¹' sets i) = proj ⁻¹' (⋂ i ∈ S, (X i) ⁻¹' sets i) := by
    ext ω; simp
  rw [hpre, hproj.measure_preimage hmeas.nullMeasurableSet,
    hind.measure_inter_preimage_eq_mul S H]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Set.preimage_comp, hproj.measure_preimage ((hX i) (H i hi)).nullMeasurableSet]

private def witnessPartition (n : ℕ) : AnomalyPartition n where
  K := if 1000 ≤ n then 1 else 0
  start _ := 400 * (n / 1000)
  stop _ := 402 * (n / 1000)
  lt_of k := by
    split_ifs at k with h
    · omega
    · exact Fin.elim0 k
  ordered k hk := by split_ifs at hk <;> omega
  stop_le k := by
    split_ifs at k with h
    · omega
    · exact Fin.elim0 k

private lemma witnessPartition_K {n : ℕ} (hn : 1000 ≤ n) :
    (witnessPartition n).K = 1 := by
  simp [witnessPartition, hn]

private lemma witnessPartition_start {n : ℕ} (k : Fin (witnessPartition n).K) :
    (witnessPartition n).start k = 400 * (n / 1000) := by rfl

private lemma witnessPartition_stop {n : ℕ} (k : Fin (witnessPartition n).K) :
    (witnessPartition n).stop k = 402 * (n / 1000) := by rfl

private lemma witnessPartition_stats {n : ℕ} (hn : 1000 ≤ n) :
    let A := witnessPartition n
    (Finset.univ.sup fun j : Fin A.K ↦ A.stop j - A.start j) = 2 * (n / 1000) ∧
    A.gapStop 0 - A.gapStart 0 = 400 * (n / 1000) ∧
    A.gapStop 1 - A.gapStart 1 = n - 402 * (n / 1000) ∧
    A.totalLength = 2 * (n / 1000) := by
  intro A
  have hK : A.K = 1 := witnessPartition_K hn
  have hs : ∀ j : Fin A.K, A.stop j - A.start j = 2 * (n / 1000) := fun j ↦ by
    rw [witnessPartition_stop, witnessPartition_start]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm (Finset.sup_le fun j _ ↦ (hs j).le)
    exact (hs ⟨0, by omega⟩).symm.le.trans
      (Finset.le_sup (f := fun j : Fin A.K ↦ A.stop j - A.start j)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin A.K)))
  · rw [A.gapStart_zero, A.gapStop_lt (by omega : 0 < A.K), witnessPartition_start]
    exact Nat.sub_zero _
  · rw [show (1 : ℕ) = A.K from hK.symm, A.gapStop_K, hK, A.gapStart_succ (by omega : 0 < A.K),
      witnessPartition_stop]
  · rw [AnomalyPartition.totalLength_def]
    have hsum : ∑ j : Fin A.K, (A.stop j - A.start j) = ∑ _j : Fin A.K, 2 * (n / 1000) :=
      Finset.sum_congr rfl fun j _ ↦ hs j
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hK, one_nsmul]

private lemma witness_log_cube_le :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.log n) ^ 3 ≤ (n : ℝ) / 1000 := by
  filter_upwards [Filter.eventually_ge_atTop (64000 ^ 4)] with n hn
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 64000 ^ 4) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog_le := Real.log_le_rpow_div hn_pos.le (show (0 : ℝ) < 1 / 4 by norm_num)
  let r : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hn_pos.le _
  have hlog_4r : Real.log n ≤ 4 * r := by linarith
  have hcube : (Real.log n) ^ 3 ≤ 64 * r ^ 3 := by
    calc
      (Real.log n) ^ 3 ≤ (4 * r) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_4r 3
      _ = 64 * r ^ 3 := by ring
  have hr_ge : (64000 : ℝ) ≤ r := by
    have hpow4 : ((64000 : ℝ) ^ (4 : ℝ)) ≤ (n : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hcast : ((64000 ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact_mod_cast hcast
    have h1 : (64000 : ℝ) = ((64000 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
  have hr4 : r ^ 4 = (n : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hmul : 64 * r ^ 3 ≤ (r / 1000) * r ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_nn 3)
  linarith [show (r / 1000) * r ^ 3 = r ^ 4 / 1000 by ring, hr4]

private def evenSeasonCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (i.1 + 1) % 2 = 0).card

private def oddSeasonCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (i.1 + 1) % 2 = 1).card

private noncomputable def witnessTheta (n : ℕ) : Fin 2 → ℝ :=
  ![(oddSeasonCount n : ℝ) / (n : ℝ), -((evenSeasonCount n : ℝ) / (n : ℝ))]

private lemma witnessTheta_zero_mean (n : ℕ) :
    IsZeroMeanSeason (seasonVector n 2 (witnessTheta n)) := by
  rw [isZeroMeanSeason_iff]
  let E : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i.1 + 1) % 2 = 0
  let O : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i.1 + 1) % 2 = 1
  have hdisj : Disjoint E O := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : E ∪ O = Finset.univ := by
    ext i
    simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hm := Nat.mod_two_eq_zero_or_one (i.1 + 1)
    tauto
  have hE_sum : ∑ i ∈ E, seasonVector n 2 (witnessTheta n) i =
      (evenSeasonCount n : ℝ) * ((oddSeasonCount n : ℝ) / (n : ℝ)) := by
    have hpt : ∀ i ∈ E, seasonVector n 2 (witnessTheta n) i =
        (oddSeasonCount n : ℝ) / (n : ℝ) := fun i hi ↦ by
      have hm : (i.1 + 1) % 2 = 0 := (Finset.mem_filter.mp hi).2
      have hidx : seasonIndex 2 (i.1 + 1) = (0 : Fin 2) := Fin.ext (by simp [hm])
      rw [seasonVector_apply, hidx]
      simp [witnessTheta]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, evenSeasonCount]
  have hO_sum : ∑ i ∈ O, seasonVector n 2 (witnessTheta n) i =
      (oddSeasonCount n : ℝ) * (-((evenSeasonCount n : ℝ) / (n : ℝ))) := by
    have hpt : ∀ i ∈ O, seasonVector n 2 (witnessTheta n) i =
        -((evenSeasonCount n : ℝ) / (n : ℝ)) := fun i hi ↦ by
      have hm : (i.1 + 1) % 2 = 1 := (Finset.mem_filter.mp hi).2
      have hidx : seasonIndex 2 (i.1 + 1) = (1 : Fin 2) := Fin.ext (by simp [hm])
      rw [seasonVector_apply, hidx]
      simp [witnessTheta]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, oddSeasonCount]
  rw [← hunion, Finset.sum_union hdisj, hE_sum, hO_sum]
  ring

private lemma witnessTheta_abs_le_one {n : ℕ} (hn : 0 < n) (p : Fin 2) :
    |witnessTheta n p| ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have he : evenSeasonCount n ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have ho : oddSeasonCount n ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  have h0 : witnessTheta n 0 = (oddSeasonCount n : ℝ) / (n : ℝ) := rfl
  have h1 : witnessTheta n 1 = -((evenSeasonCount n : ℝ) / (n : ℝ)) := rfl
  fin_cases p
  · dsimp only
    rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, h0, abs_of_nonneg (by positivity),
      div_le_one hn_pos]
    exact_mod_cast ho
  · dsimp only
    rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, h1, abs_neg, abs_of_nonneg (by positivity),
      div_le_one hn_pos]
    exact_mod_cast he

/-- Joint non-degenerate intended-domain witness verifying that all hypotheses of `theorem_main`
are jointly consistent and satisfied by a non-trivial quadratic-trend, alternating-seasonal,
collective-anomaly STAD model with `K_bound = 1`, `P_per = 2`, `Q = 2`, `σ₀ = 1`, and i.i.d.
Gaussian noise and uniform subsampling variables, yielding the end-to-end asymptotic consistency
conclusions of Theorem 1. -/
theorem exists_theorem_main_intended_witness :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (model : ∀ n, STADNoiseModel (P n) n)
      (B_grid Q_grid : Finset ℕ) (_hB : B_grid.Nonempty) (_hQ : Q_grid.Nonempty)
      (J : ℕ → ℕ) (_hJ_nz : ∀ n, NeZero (J n))
      (l_rng_diff : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
      (mk_rng_diff : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
      (l_rng_full : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
      (mk_rng_full : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
      (K_bound P_per Q : ℕ) (_hP_nz : NeZero P_per) (D : ℕ → ℕ)
      (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
      (θ : ℕ → Fin P_per → ℝ) (β : ℕ → Fin (Q + 1) → ℝ)
      (y : ∀ n, Ω n → Fin n → ℝ)
      (C₁ C₂ lamColl δ deltaTilde γ σ_min c_D : ℝ),
      0 < K_bound ∧ 0 < Q ∧
      (∀ᶠ n : ℕ in Filter.atTop, (A n).K = 1 ∧ 0 < (A n).totalLength ∧
        trendDesignMatrix n Q *ᵥ β n ≠ 0 ∧ seasonVector n P_per (θ n) ≠ 0 ∧
        ∃ j : Fin (A n).K, μ n j ≠ 0) ∧
      Filter.Tendsto J Filter.atTop Filter.atTop ∧
      (∀ n ω, y n ω = (A n).signal (μ n) + trendDesignMatrix n Q *ᵥ β n +
        seasonVector n P_per (θ n) + (model n).ε ω) ∧
      0 < lamColl ∧ 0 < σ_min ∧ (∀ᶠ n : ℕ in Filter.atTop, σ_min ≤ (model n).σ₀) ∧
      0 < c_D ∧ (∀ᶠ n : ℕ in Filter.atTop, c_D * (n : ℝ) ≤ (D n : ℝ)) ∧
      (lamColl * varianceUpperConst C₂ ^ 2 + 2) / missCpConst (Q_grid.sup id) ≤ C₁ ∧
      (∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng_diff n ω B (Q - 1) j)
        (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (Q - 1 + 1),
        HasLaw (fun ω ↦ mk_rng_diff n ω B hBp (Q - 1) j k)
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
        (fun ω ↦ l_rng_diff n ω B (Q - 1) j) ⟂ᵢ[P n]
          (fun ω ↦ mk_rng_diff n ω B hBp (Q - 1) j)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
        iIndepFun (fun k ω ↦ mk_rng_diff n ω B hBp (Q - 1) j k) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
        iIndepFun (fun j ω ↦ (l_rng_diff n ω B (Q - 1) j, mk_rng_diff n ω B hBp (Q - 1) j))
          (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ j : Fin (J n), HasLaw (fun ω ↦ l_rng_full n ω B Q j)
        (Measure.uniformOfFinset (Finset.univ : Finset Bool)) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n), ∀ k : Fin (Q + 1),
        HasLaw (fun ω ↦ mk_rng_full n ω B hBp Q j k)
          (Measure.uniformOfFinset (Finset.univ : Finset (Fin B))) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
        (fun ω ↦ l_rng_full n ω B Q j) ⟂ᵢ[P n] (fun ω ↦ mk_rng_full n ω B hBp Q j)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B, ∀ j : Fin (J n),
        iIndepFun (fun k ω ↦ mk_rng_full n ω B hBp Q j k) (P n)) ∧
      (∀ n, ∀ B ∈ B_grid, ∀ hBp : 0 < B,
        iIndepFun (fun j ω ↦ (l_rng_full n ω B Q j, mk_rng_full n ω B hBp Q j)) (P n)) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (A n).K ≤ K_bound) ∧
      (∀ᶠ n : ℕ in Filter.atTop, IsZeroMeanSeason (seasonVector n P_per (θ n))) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        SegmentLengthAssump (A n) (μ n) (model n).σ₀ δ deltaTilde P_per (D n)) ∧
      (∀ᶠ n : ℕ in Filter.atTop, AnomalyLengthCombinedAssump (A n) Q γ) ∧
      (∀ᶠ n : ℕ in Filter.atTop, GridBandQAssump (A n) Q B_grid Q_grid γ) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ∀ hseg_n : SegmentLengthAssump (A n) (μ n) (model n).σ₀ δ deltaTilde P_per (D n),
          GridBandQAssump
            (diffAnomalyPartition (D n) (A n) hseg_n.stop_sub_start_le_lag hseg_n.lag_le_gap)
            (Q - 1) B_grid (Q_grid.image (fun q : ℕ ↦ q - 1)) γ) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        TrendSeasonalBoundAssump (trendDesignMatrix n Q *ᵥ β n) (seasonVector n P_per (θ n))
          (model n).σ₀ C₂) ∧
      (∀ᶠ n : ℕ in Filter.atTop, (max 2 (Q + 1)) * D n ≤ n) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        ∀ j : Fin (A n).K, 3 * 4 ^ (Q_grid.sup id + 1) ≤ (A n).stop j - (A n).start j) := by
  let μBool : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let μFin8 : Measure (Fin 8) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 8))
  have : IsProbabilityMeasure μBool := isProbabilityMeasure_uniformOfFinset_univ
  have : IsProbabilityMeasure μFin8 := isProbabilityMeasure_uniformOfFinset_univ
  let μDiffSingle : Measure (Bool × (Fin 2 → Fin 8)) := μBool.prod (Measure.pi fun _ ↦ μFin8)
  let μFullSingle : Measure (Bool × (Fin 3 → Fin 8)) := μBool.prod (Measure.pi fun _ ↦ μFin8)
  let J : ℕ → ℕ := fun n ↦ n + 1
  let Ω : ℕ → Type := fun n ↦
    (Fin n → ℝ) × (Fin (J n) → Bool × (Fin 2 → Fin 8)) × (Fin (J n) → Bool × (Fin 3 → Fin 8))
  let mΩ : ∀ n, MeasurableSpace (Ω n) := fun _ ↦ inferInstance
  let με : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ ↦ gaussianReal 0 1
  let μDiff : ∀ n, Measure (Fin (J n) → Bool × (Fin 2 → Fin 8)) :=
    fun n ↦ Measure.pi fun _ ↦ μDiffSingle
  let μFull : ∀ n, Measure (Fin (J n) → Bool × (Fin 3 → Fin 8)) :=
    fun n ↦ Measure.pi fun _ ↦ μFullSingle
  let P : ∀ n, Measure (Ω n) := fun n ↦ (με n).prod ((μDiff n).prod (μFull n))
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ inferInstance
  let model : ∀ n, STADNoiseModel (P n) n := fun n ↦
    { σ₀ := 1
      hσ₀ := zero_lt_one
      ε := fun ω i ↦ ω.1 i
      hmeas := fun i ↦ (measurable_pi_apply i).comp measurable_fst
      hlaw := fun i ↦ by
        have hproj : HasLaw (fun x : Fin n → ℝ ↦ x i) (gaussianReal 0 1) (με n) :=
          ⟨(measurable_pi_apply i).aemeasurable, by simp [με, Measure.pi_map_eval]⟩
        have hfst : HasLaw (Prod.fst : Ω n → Fin n → ℝ) (με n) (P n) :=
          ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
        have hcomp : HasLaw (fun ω : Ω n ↦ ω.1 i) (gaussianReal 0 1) (P n) := hproj.comp hfst
        rwa [show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 from by ext; norm_num]
      hindep := iIndepFun_of_measurePreserving (measurePreserving_fst (μ := με n)
        (ν := (μDiff n).prod (μFull n))) measurable_pi_apply
        (iIndepFun_pi fun _ ↦ aemeasurable_id) }
  let B_grid : Finset ℕ := {8}
  let Q_grid : Finset ℕ := {0, 1, 2}
  let l_rng_diff : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool :=
    fun _ ω _ _ j ↦ (ω.2.1 j).1
  let mk_rng_diff : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → Fin (d + 1) → Fin B :=
    fun _ ω B hBp d j k ↦
      if h : B = 8 ∧ d = 1 then ((ω.2.1 j).2 (k.cast (by rw [h.2]))).cast h.1.symm
      else ⟨0, hBp⟩
  let l_rng_full : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool :=
    fun _ ω _ _ j ↦ (ω.2.2 j).1
  let mk_rng_full : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → Fin (d + 1) → Fin B :=
    fun _ ω B hBp d j k ↦
      if h : B = 8 ∧ d = 2 then ((ω.2.2 j).2 (k.cast (by rw [h.2]))).cast h.1.symm
      else ⟨0, hBp⟩
  let K_bound : ℕ := 1
  let P_per : ℕ := 2
  let Q : ℕ := 2
  let D : ℕ → ℕ := fun n ↦ 10 * (n / 1000)
  let A : ∀ n, AnomalyPartition n := witnessPartition
  let μ : ∀ n, Fin (A n).K → ℝ := fun _ _ ↦ 2
  let θ : ℕ → Fin P_per → ℝ := witnessTheta
  let β : ℕ → Fin (Q + 1) → ℝ := fun _ ↦ ![1, 2, 1]
  let y : ∀ n, Ω n → Fin n → ℝ := fun n ω ↦
    (A n).signal (μ n) + trendDesignMatrix n Q *ᵥ β n + seasonVector n P_per (θ n) +
      (model n).ε ω
  let C₂ : ℝ := 4
  let lamColl : ℝ := 4
  let δ : ℝ := 1
  let deltaTilde : ℝ := 1
  let γ : ℝ := 1 / 2
  let σ_min : ℝ := 1
  let c_D : ℝ := 1 / 200
  let C₁ : ℝ := (lamColl * varianceUpperConst C₂ ^ 2 + 2) / missCpConst (Q_grid.sup id)
  refine ⟨Ω, mΩ, P, hP_prob, model, B_grid, Q_grid, ⟨8, by simp [B_grid]⟩, ⟨2, by simp [Q_grid]⟩,
    J, fun n ↦ inferInstance, l_rng_diff, mk_rng_diff, l_rng_full, mk_rng_full, K_bound, P_per,
    Q, inferInstance, D, A, μ, θ, β, y, C₁, C₂, lamColl, δ, deltaTilde, γ, σ_min, c_D,
    by decide, by decide, ?_, ?_, fun _ _ ↦ rfl, by norm_num [lamColl], by norm_num [σ_min],
    Filter.Eventually.of_forall fun _ ↦ by simp [model, σ_min], by norm_num [c_D], ?_, le_rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    have hK : (A n).K = 1 := witnessPartition_K hn
    have htot := (witnessPartition_stats hn).2.2.2
    have hT_ne : trendDesignMatrix n Q *ᵥ β n ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 ⟨0, by omega⟩
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hi
      simp only [trendDesignMatrix_apply, Fin.isValue, Fin.val_zero, pow_zero, one_mul,
        Fin.val_one, pow_one, Fin.val_two, β, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hi
      have hx : (0 : ℝ) < ((1 : ℝ) / (n : ℝ)) := by positivity
      nlinarith
    have hS_ne : seasonVector n P_per (θ n) ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 ⟨0, by omega⟩
      have hidx : seasonIndex P_per (0 + 1) = (1 : Fin 2) := Fin.ext (by simp [P_per])
      rw [Pi.zero_apply, seasonVector_apply, hidx] at hi
      have hE_pos : 0 < evenSeasonCount n := Finset.card_pos.mpr
        ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      have hdiv_pos : 0 < (evenSeasonCount n : ℝ) / (n : ℝ) := by positivity
      simp only [θ, witnessTheta, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero] at hi
      exact hdiv_pos.ne' hi
    refine ⟨hK, by dsimp [A]; rw [htot]; omega, hT_ne, hS_ne,
      ⟨⟨0, by omega⟩, by simp [μ]⟩⟩
  · exact Filter.tendsto_add_atTop_nat 1
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    have h1 : n ≤ 2000 * (n / 1000) := by omega
    have h1R : (n : ℝ) ≤ 200 * (10 * ((n / 1000 : ℕ) : ℝ)) := by
      have hcast : (n : ℝ) ≤ ((2000 * (n / 1000) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at hcast ⊢
      linarith
    have hDR : (D n : ℝ) = 10 * ((n / 1000 : ℕ) : ℝ) := by
      dsimp only [D]; push_cast; ring
    rw [hDR]
    dsimp only [c_D]
    linarith
  · intro n B hBm j
    have hm_diff : MeasurePreserving (fun ω : Ω n ↦ ω.2.1) (P n) (μDiff n) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.1 j) (P n) μDiffSingle :=
      (measurePreserving_eval (fun _ ↦ μDiffSingle) j).comp hm_diff
    have hfst : MeasurePreserving (fun ω : Ω n ↦ (ω.2.1 j).1) (P n) μBool :=
      measurePreserving_fst.comp hj_mp
    exact ⟨hfst.measurable.aemeasurable, hfst.map_eq⟩
  · intro n B hBm hBp j k
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_diff : MeasurePreserving (fun ω : Ω n ↦ ω.2.1) (P n) (μDiff n) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.1 j) (P n) μDiffSingle :=
      (measurePreserving_eval (fun _ ↦ μDiffSingle) j).comp hm_diff
    have hsnd : MeasurePreserving (fun ω : Ω n ↦ (ω.2.1 j).2) (P n) (Measure.pi fun _ ↦ μFin8) :=
      measurePreserving_snd.comp hj_mp
    have hk_mp : MeasurePreserving (fun ω : Ω n ↦ (ω.2.1 j).2 (k.cast rfl)) (P n) μFin8 :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μFin8) (k.cast rfl)).comp hsnd
    have heq : (fun ω ↦ mk_rng_diff n ω 8 hBp (Q - 1) j k) =
        fun ω ↦ (ω.2.1 j).2 (k.cast rfl) := by
      ext ω
      simp [mk_rng_diff, Q]
    rw [heq]
    exact ⟨hk_mp.measurable.aemeasurable, hk_mp.map_eq⟩
  · intro n B hBm hBp j
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_diff : MeasurePreserving (fun ω : Ω n ↦ ω.2.1) (P n) (μDiff n) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.1 j) (P n) μDiffSingle :=
      (measurePreserving_eval (fun _ ↦ μDiffSingle) j).comp hm_diff
    have hind_single : (Prod.fst : Bool × (Fin 2 → Fin 8) → Bool) ⟂ᵢ[μDiffSingle]
        (Prod.snd : Bool × (Fin 2 → Fin 8) → Fin 2 → Fin 8) :=
      indepFun_prod measurable_id measurable_id
    have heq : (fun ω ↦ mk_rng_diff n ω 8 hBp (Q - 1) j) = fun ω ↦ (ω.2.1 j).2 := by
      ext ω k
      simp [mk_rng_diff, Q]
    rw [heq]
    exact indepFun_of_measurePreserving hj_mp measurable_fst measurable_snd hind_single
  · intro n B hBm hBp j
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_diff : MeasurePreserving (fun ω : Ω n ↦ ω.2.1) (P n) (μDiff n) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.1 j) (P n) μDiffSingle :=
      (measurePreserving_eval (fun _ ↦ μDiffSingle) j).comp hm_diff
    have hsnd : MeasurePreserving (fun ω : Ω n ↦ (ω.2.1 j).2) (P n) (Measure.pi fun _ ↦ μFin8) :=
      measurePreserving_snd.comp hj_mp
    have hind := iIndepFun_of_measurePreserving hsnd (fun k ↦ measurable_pi_apply k)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
    have heq : (fun k ω ↦ mk_rng_diff n ω 8 hBp (Q - 1) j k) =
        fun k ω ↦ (ω.2.1 j).2 (k.cast rfl) := by
      ext k ω
      simp [mk_rng_diff, Q]
    rw [heq]
    exact hind.precomp (g := fun k : Fin (Q - 1 + 1) ↦ (k.cast rfl : Fin 2))
      (Fin.cast_injective (rfl : Q - 1 + 1 = 2))
  · intro n B hBm hBp
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_diff : MeasurePreserving (fun ω : Ω n ↦ ω.2.1) (P n) (μDiff n) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hind := iIndepFun_of_measurePreserving hm_diff (fun j ↦ measurable_pi_apply j)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
    have heq : (fun j ω ↦ (l_rng_diff n ω 8 (Q - 1) j, mk_rng_diff n ω 8 hBp (Q - 1) j)) =
        fun j ω ↦ (ω.2.1 j : Bool × (Fin 2 → Fin 8)) := by
      funext j ω
      refine Prod.ext ?_ ?_
      · simp [l_rng_diff]
      · funext k
        simp [mk_rng_diff, Q]
    rw [heq]
    exact hind
  · intro n B hBm j
    have hm_full : MeasurePreserving (fun ω : Ω n ↦ ω.2.2) (P n) (μFull n) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.2 j) (P n) μFullSingle :=
      (measurePreserving_eval (fun _ ↦ μFullSingle) j).comp hm_full
    have hfst : MeasurePreserving (fun ω : Ω n ↦ (ω.2.2 j).1) (P n) μBool :=
      measurePreserving_fst.comp hj_mp
    exact ⟨hfst.measurable.aemeasurable, hfst.map_eq⟩
  · intro n B hBm hBp j k
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_full : MeasurePreserving (fun ω : Ω n ↦ ω.2.2) (P n) (μFull n) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.2 j) (P n) μFullSingle :=
      (measurePreserving_eval (fun _ ↦ μFullSingle) j).comp hm_full
    have hsnd : MeasurePreserving (fun ω : Ω n ↦ (ω.2.2 j).2) (P n) (Measure.pi fun _ ↦ μFin8) :=
      measurePreserving_snd.comp hj_mp
    have hk_mp : MeasurePreserving (fun ω : Ω n ↦ (ω.2.2 j).2 (k.cast rfl)) (P n) μFin8 :=
      (measurePreserving_eval (fun _ : Fin 3 ↦ μFin8) (k.cast rfl)).comp hsnd
    have heq : (fun ω ↦ mk_rng_full n ω 8 hBp Q j k) =
        fun ω ↦ (ω.2.2 j).2 (k.cast rfl) := by
      ext ω
      simp [mk_rng_full, Q]
    rw [heq]
    exact ⟨hk_mp.measurable.aemeasurable, hk_mp.map_eq⟩
  · intro n B hBm hBp j
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_full : MeasurePreserving (fun ω : Ω n ↦ ω.2.2) (P n) (μFull n) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.2 j) (P n) μFullSingle :=
      (measurePreserving_eval (fun _ ↦ μFullSingle) j).comp hm_full
    have hind_single : (Prod.fst : Bool × (Fin 3 → Fin 8) → Bool) ⟂ᵢ[μFullSingle]
        (Prod.snd : Bool × (Fin 3 → Fin 8) → Fin 3 → Fin 8) :=
      indepFun_prod measurable_id measurable_id
    have heq : (fun ω ↦ mk_rng_full n ω 8 hBp Q j) = fun ω ↦ (ω.2.2 j).2 := by
      ext ω k
      simp [mk_rng_full, Q]
    rw [heq]
    exact indepFun_of_measurePreserving hj_mp measurable_fst measurable_snd hind_single
  · intro n B hBm hBp j
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_full : MeasurePreserving (fun ω : Ω n ↦ ω.2.2) (P n) (μFull n) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hj_mp : MeasurePreserving (fun ω : Ω n ↦ ω.2.2 j) (P n) μFullSingle :=
      (measurePreserving_eval (fun _ ↦ μFullSingle) j).comp hm_full
    have hsnd : MeasurePreserving (fun ω : Ω n ↦ (ω.2.2 j).2) (P n) (Measure.pi fun _ ↦ μFin8) :=
      measurePreserving_snd.comp hj_mp
    have hind := iIndepFun_of_measurePreserving hsnd (fun k ↦ measurable_pi_apply k)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
    have heq : (fun k ω ↦ mk_rng_full n ω 8 hBp Q j k) =
        fun k ω ↦ (ω.2.2 j).2 (k.cast rfl) := by
      ext k ω
      simp [mk_rng_full, Q]
    rw [heq]
    exact hind.precomp (g := fun k : Fin (Q + 1) ↦ (k.cast rfl : Fin 3))
      (Fin.cast_injective (rfl : Q + 1 = 3))
  · intro n B hBm hBp
    obtain rfl : B = 8 := Finset.mem_singleton.mp hBm
    have hm_full : MeasurePreserving (fun ω : Ω n ↦ ω.2.2) (P n) (μFull n) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hind := iIndepFun_of_measurePreserving hm_full (fun j ↦ measurable_pi_apply j)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
    have heq : (fun j ω ↦ (l_rng_full n ω 8 Q j, mk_rng_full n ω 8 hBp Q j)) =
        fun j ω ↦ (ω.2.2 j : Bool × (Fin 3 → Fin 8)) := by
      funext j ω
      refine Prod.ext ?_ ?_
      · simp [l_rng_full]
      · funext k
        simp [mk_rng_full, Q]
    rw [heq]
    exact hind
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    rw [witnessPartition_K hn]
  · exact Filter.Eventually.of_forall witnessTheta_zero_mean
  · filter_upwards [Filter.eventually_ge_atTop 1000, witness_log_cube_le] with n hn hlog
    have hK := witnessPartition_K hn
    obtain ⟨hsup, hgap0, hgap1, _⟩ := witnessPartition_stats hn
    refine ⟨zero_lt_one, zero_lt_one, fun k ↦ by norm_num [μ], by dsimp [D]; omega,
      ⟨5 * (n / 1000), by dsimp [D]; ring⟩, fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
    · have hexp : (1 : ℝ) + δ + deltaTilde = ((3 : ℕ) : ℝ) := by norm_num [δ, deltaTilde]
      have hlen_nat : (A n).stop k - (A n).start k = 2 * (n / 1000) := by
        dsimp [A]; rw [witnessPartition_stop, witnessPartition_start]; omega
      have hlen_r : ((A n).stop k : ℝ) - ((A n).start k : ℝ) =
          ((2 * (n / 1000) : ℕ) : ℝ) := by
        rw [← Nat.cast_sub ((A n).lt_of k).le, hlen_nat]
      have hn_le_2b : (n : ℝ) / 1000 ≤ ((2 * (n / 1000) : ℕ) : ℝ) := by
        have h1 : n ≤ 2000 * (n / 1000) := by omega
        have h1R : (n : ℝ) ≤ 1000 * ((2 * (n / 1000) : ℕ) : ℝ) := by
          have hcast : (n : ℝ) ≤ ((2000 * (n / 1000) : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at hcast ⊢
          linarith
        linarith
      have hsig_mu : (model n).σ₀ ^ 2 / μ n k ^ 2 = (1 / 4 : ℝ) := by
        norm_num [model, μ]
      rw [hsig_mu, hexp, Real.rpow_natCast, hlen_r]
      linarith
    · rw [hsup]
      rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; omega
      · have hk1 : k = 1 := by change k ≤ (A n).K at hk; rw [hK] at hk; omega
        rw [hk1, hgap1]; omega
    · rw [hsup]; dsimp [D]; omega
    · rw [hsup]; dsimp [D]
      rcases Nat.eq_zero_or_pos k with rfl | _
      · rw [hgap0]; omega
      · have hk1 : k = 1 := by change k ≤ (A n).K at hk; rw [hK] at hk; omega
        rw [hk1, hgap1]; omega
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    have htot := (witnessPartition_stats hn).2.2.2
    refine ⟨by norm_num [γ], by norm_num [γ], ?_⟩
    rw [htot, show (max (4 * (Q + 1)) 8 : ℝ) = 12 by norm_num [Q]]
    have htotR : ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) / 500 := by
      have h1R : 500 * ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [γ]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn
    have hK := witnessPartition_K hn
    have htot := (witnessPartition_stats hn).2.2.2
    refine ⟨by simp [Q, Q_grid], 8, by simp [B_grid], by decide, ?_, ?_⟩
    · have htotR : ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) / 500 := by
        have h1R : 500 * ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv : ((A n).totalLength : ℝ) / (γ * (n : ℝ)) ≤ 1 / 250 := by
        rw [htot, div_le_iff₀ (by positivity)]
        dsimp only [γ]; linarith
      norm_num [Q] at hdiv ⊢
      linarith
    · have htotR : ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) / 500 := by
        have h1R : 500 * ((2 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv : ((A n).totalLength : ℝ) / (γ * (n : ℝ)) ≤ 1 / 250 := by
        rw [htot, div_le_iff₀ (by positivity)]
        dsimp only [γ]; linarith
      have hden_ge : (1 / 7 : ℝ) ≤
          1 / ((2 * (Q + 1) : ℕ) : ℝ) - ((A n).totalLength : ℝ) / (γ * (n : ℝ)) := by
        norm_num [Q] at hdiv ⊢; linarith
      rw [div_le_iff₀ (by linarith)]
      rw [hK]
      norm_num [Q]
      nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n hn hseg_n
    have hK := witnessPartition_K hn
    have htot := (witnessPartition_stats hn).2.2.2
    let A_D := diffAnomalyPartition (D n) (A n) hseg_n.stop_sub_start_le_lag hseg_n.lag_le_gap
    have hKD : A_D.K = 2 := by rw [diffAnomalyPartition_K, hK]
    have htotD : A_D.totalLength = 4 * (n / 1000) := by
      rw [diffAnomalyPartition_totalLength, htot]; ring
    have hm_ge : (99 / 100 : ℝ) * (n : ℝ) ≤ ((n - D n : ℕ) : ℝ) := by
      have hDn_le : D n ≤ n / 100 := by dsimp [D]; omega
      have h1 : 99 * n ≤ 100 * (n - D n) := by omega
      have h1R : 99 * (n : ℝ) ≤ 100 * ((n - D n : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have htotDR : (A_D.totalLength : ℝ) ≤ (n : ℝ) / 250 := by
      rw [htotD]
      have h1R : 250 * ((4 * (n / 1000) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      linarith
    have hdiv_le : (A_D.totalLength : ℝ) / (γ * ((n - D n : ℕ) : ℝ)) ≤ 1 / 100 := by
      rw [div_le_iff₀ (by dsimp [γ]; nlinarith)]
      dsimp only [γ]; nlinarith
    refine ⟨Finset.mem_image_of_mem _ (by simp [Q, Q_grid]), 8, by simp [B_grid], by decide, ?_,
      ?_⟩
    · norm_num [Q]; linarith
    · have hden_ge : (1 / 5 : ℝ) ≤
          1 / ((2 * ((Q - 1) + 1) : ℕ) : ℝ) -
            (A_D.totalLength : ℝ) / (γ * ((n - D n : ℕ) : ℝ)) := by
        norm_num [Q] at hdiv_le ⊢; linarith
      rw [div_le_iff₀ (by linarith), hKD]
      norm_num [Q]
      nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    refine ⟨by norm_num [C₂], fun i ↦ ?_, fun i ↦ ?_⟩
    · let x : ℝ := ((i.1 + 1 + 1 : ℕ) : ℝ) / (n : ℝ)
      let y₀ : ℝ := ((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i.1 + 2 ≤ n))⟩
      have hy_mem : y₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i.1 + 1 ≤ n))⟩
      have hT1 : (trendDesignMatrix n Q *ᵥ β n) ⟨i.1 + 1, by omega⟩ = 1 + 2 * x + x ^ 2 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp only [trendDesignMatrix_apply, Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one,
          pow_one, Fin.val_two, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp only [x]; push_cast; ring
      have hT0 : (trendDesignMatrix n Q *ᵥ β n) ⟨i.1, by omega⟩ = 1 + 2 * y₀ + y₀ ^ 2 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        simp only [trendDesignMatrix_apply, Fin.isValue, Fin.val_zero, pow_zero, Fin.val_one,
          pow_one, Fin.val_two, β, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp only [y₀]; push_cast; ring
      have hdiff : x - y₀ = (n : ℝ)⁻¹ := by
        dsimp only [x, y₀]; push_cast; field_simp [hn_pos.ne']; ring
      have hfact : (1 + 2 * x + x ^ 2) - (1 + 2 * y₀ + y₀ ^ 2) =
          (2 + x + y₀) * ((n : ℝ)⁻¹) := by
        calc
          (1 + 2 * x + x ^ 2) - (1 + 2 * y₀ + y₀ ^ 2) = (2 + x + y₀) * (x - y₀) := by ring
          _ = (2 + x + y₀) * (n : ℝ)⁻¹ := by rw [hdiff]
      rw [hT1, hT0, hfact, abs_mul, abs_of_nonneg (by linarith [hx_mem.1, hy_mem.1]),
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))
      have h4 : 2 + x + y₀ ≤ 4 := by linarith [hx_mem.2, hy_mem.2]
      have hmul : (2 + x + y₀) * (n : ℝ)⁻¹ ≤ 4 * 1 :=
        mul_le_mul h4 hinv_le (inv_nonneg.mpr hn_pos.le) (by norm_num)
      simpa [C₂, model] using hmul
    · rw [seasonVector_apply, seasonVector_apply]
      have h1 := witnessTheta_abs_le_one (by omega : 0 < n) (seasonIndex P_per (i.1 + 1 + 1))
      have h0 := witnessTheta_abs_le_one (by omega : 0 < n) (seasonIndex P_per (i.1 + 1))
      have htri := abs_sub (θ n (seasonIndex P_per (i.1 + 1 + 1)))
        (θ n (seasonIndex P_per (i.1 + 1)))
      dsimp only [C₂, model]
      linarith
  · filter_upwards [Filter.eventually_ge_atTop 1000] with n _
    rw [show max 2 (Q + 1) = 3 by norm_num [Q]]
    dsimp only [D]
    omega
  · filter_upwards [Filter.eventually_ge_atTop 100000] with n hn
    intro j
    have h100 : 100 ≤ n / 1000 := by omega
    have hsup : Q_grid.sup id = 2 := by simp [Q_grid]
    rw [hsup, witnessPartition_stop, witnessPartition_start]
    omega

end IntendedDomainWitness

/-- Applying `theorem_main` to `exists_theorem_main_intended_witness` yields an inhabited,
non-degenerate STAD model satisfying the asymptotic consistency conclusions of Theorem 1 under
standard Lean axioms. -/
theorem theorem_main_intended_nonvacuous :
    ∃ (Ω : ℕ → Type) (_mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
      (model : ∀ n, STADNoiseModel (P n) n)
      (B_grid Q_grid : Finset ℕ) (hB : B_grid.Nonempty) (hQ : Q_grid.Nonempty)
      (J : ℕ → ℕ) (_hJ_nz : ∀ n, NeZero (J n))
      (l_rng_diff : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
      (mk_rng_diff : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
      (l_rng_full : ∀ n, Ω n → (B : ℕ) → (d : ℕ) → Fin (J n) → Bool)
      (mk_rng_full : ∀ n, Ω n → (B : ℕ) → 0 < B → (d : ℕ) → Fin (J n) → (Fin (d + 1) → Fin B))
      (K_bound P_per Q : ℕ) (_hP_nz : NeZero P_per) (D : ℕ → ℕ)
      (A : ∀ n, AnomalyPartition n) (μ : ∀ n, Fin (A n).K → ℝ)
      (θ : ℕ → Fin P_per → ℝ) (β : ℕ → Fin (Q + 1) → ℝ)
      (y : ∀ n, Ω n → Fin n → ℝ)
      (C₁ lamColl δ : ℝ),
      0 < K_bound ∧ 0 < Q ∧ 0 < lamColl ∧ 0 < δ ∧
      (∀ᶠ n : ℕ in Filter.atTop, (A n).K = 1 ∧ 0 < (A n).totalLength ∧
        trendDesignMatrix n Q *ᵥ β n ≠ 0 ∧ seasonVector n P_per (θ n) ≠ 0 ∧
        ∃ j : Fin (A n).K, μ n j ≠ 0) ∧
      Filter.Tendsto (fun n ↦ (P n).real {ω |
        let U_diff : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion (n - D n) B d (l_rng_diff n ω B d j) (mk_rng_diff n ω B hBp d j)
          else ∅
        let U_full : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion n B d (l_rng_full n ω B d j) (mk_rng_full n ω B hBp d j)
          else ∅
        let est := stadTheoreticalEstimate P_per (D n) B_grid Q_grid hB hQ U_diff U_full
          (y n ω) lamColl δ
        est.2.2.1.1 ∈ goodAnomalySet (A n)
          (fun j ↦ kappaBound C₁ (model n).σ₀ (μ n j) δ n (Q_grid.sup id))})
        Filter.atTop (𝓝 1) ∧
      ∃ C₃ : ℝ, 0 < C₃ ∧ Filter.Tendsto (fun n ↦ (P n).real {ω |
        let U_diff : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin (n - D n)) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion (n - D n) B d (l_rng_diff n ω B d j) (mk_rng_diff n ω B hBp d j)
          else ∅
        let U_full : (B : ℕ) → (d : ℕ) → Fin (J n) → Finset (Fin n) :=
          fun B d j ↦ if hBp : 0 < B then
            samplingUnion n B d (l_rng_full n ω B d j) (mk_rng_full n ω B hBp d j)
          else ∅
        let est := stadTheoreticalEstimate P_per (D n) B_grid Q_grid hB hQ U_diff U_full
          (y n ω) lamColl δ
        let T := trendDesignMatrix n Q *ᵥ β n
        let S := seasonVector n P_per (θ n)
        max (∑ i : Fin n, (est.2.2.2 i - (A n).signal (μ n) i) ^ 2)
          (max (∑ i : Fin n, (est.1 i - T i) ^ 2) (∑ i : Fin n, (est.2.1 i - S i) ^ 2)) ≤
            C₃ * (model n).σ₀ ^ 2 * Real.log n})
        Filter.atTop (𝓝 1) := by
  obtain ⟨Ω, mΩ, P, hP, model, B_grid, Q_grid, hB, hQ, J, hJ_nz, l_rng_diff, mk_rng_diff,
    l_rng_full, mk_rng_full, K_bound, P_per, Q, hP_nz, D, A, μ, θ, β, y, C₁, C₂, lamColl, δ,
    deltaTilde, γ, σ_min, c_D, hKb, hQ_pos, hnondeg, hJ_lim, hy, hlam, hσ_min, hσ_lo_seq, hcD,
    hcD_n, hC₁, hl_diff, hmk_diff, hl_indep_diff, hmk_indep_diff, hj_indep_diff, hl_full,
    hmk_full, hl_indep_full, hmk_indep_full, hj_indep_full, hK, hS_zero, hseg, hcomb, hgrid,
    hGridDiff, hTS, hDn, hmin_len⟩ := exists_theorem_main_intended_witness
  obtain ⟨_, hseg0⟩ := hseg.exists
  have hmain := theorem_main P model B_grid Q_grid hB hQ J hJ_lim l_rng_diff mk_rng_diff l_rng_full
    mk_rng_full K_bound P_per Q D A μ θ β y hy hlam hσ_min hσ_lo_seq hcD hcD_n hC₁ hl_diff hmk_diff
    hl_indep_diff hmk_indep_diff hj_indep_diff hl_full hmk_full hl_indep_full hmk_indep_full
    hj_indep_full hK hS_zero hseg hcomb hgrid hGridDiff hTS hDn hmin_len
  exact ⟨Ω, mΩ, P, hP, model, B_grid, Q_grid, hB, hQ, J, hJ_nz, l_rng_diff, mk_rng_diff,
    l_rng_full, mk_rng_full, K_bound, P_per, Q, hP_nz, D, A, μ, θ, β, y, C₁, lamColl, δ, hKb,
    hQ_pos, hlam, hseg0.hδ, hnondeg, hmain.1, hmain.2⟩

end Papers.arxiv_2508_21128
