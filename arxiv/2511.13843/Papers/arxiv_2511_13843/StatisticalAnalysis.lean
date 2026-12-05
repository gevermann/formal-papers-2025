module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian G. Soltes, "QUASAR: An Evolutionary
   Algorithm to Accelerate High-Dimensional Numerical Optimization", arXiv:2511.13843,
   https://arxiv.org/abs/2511.13843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# QUASAR Statistical Analysis and Comparison Metrics

Formalization of the experimental design trial counts, scenario median aggregation, tie-averaged
Friedman rank-sum test, geometric mean error reduction factor, optimization runtime ratios, and
paired Wilcoxon signed-rank test from Julian G. Soltes, "QUASAR: An Evolutionary Algorithm to
Accelerate High-Dimensional Numerical Optimization" (`arXiv:2511.13843`), Sections 3.3–3.4 and
Tables 1–2, under standard Lean axioms.

## Main declarations

- Experimental design counts (`Section 3.3`, Table 1): `numAlgorithms`, `numBenchFunctions`,
  `dimVariantCount`, `sampleVariantCount`, `defaultTrialsPerCombo`, `largePopTrials`,
  `dimVariantRunsPerAlg`, `dimVariantTotalRuns`, `sampleVariantRunsPerAlg`,
  `sampleVariantTotalRuns`, together with exact evaluations and `dimVariantTotalRuns_ne`.
- Scenario median and Friedman test (`Section 3.4.1`, Table 2): `scenarioMedianError`,
  `avgRank`, `friedmanRankSum`, `sum_avgRank`, `sum_friedmanRankSum`,
  `sampleVariantScenarios_rankSum_eq`, `dimVariantScenarios_rankSum_ne`, and
  `exists_competitionRank_sum_lt`.
- Geometric mean error reduction factor (`Section 3.4.2`): `geomMean`, `geomMeanErrorFactor`,
  `overallGeomMeanErrorFactor`, positive-domain algebraic identities, `log_geomMean`,
  `geomMean_le_sampleMean`, `overallGeomMeanErrorFactor_balanced_eq`, and
  `exists_nested_geomMean_ne_pooled`.
- Runtime ratios (`Section 3.4.3`): `runtimeRatio`, `overallRuntimeRatio`, algebraic properties,
  and `exists_sampleMean_ratio_ne_geomMean_ratio`.
- Paired Wilcoxon signed-rank test (`Section 3.4.4`): `wilcoxonSupport`, `wilcoxonAbsRank`,
  `wilcoxonWPlus`, `wilcoxonWMinus`, `wilcoxonStat`, rank-sum conservation
  (`wilcoxonWPlus_add_wilcoxonWMinus`), symmetry, positive scale invariance, and exact small-sample
  witnesses.

## Source correspondence

From `QUASAR.tex`:

- Section 3.3 (`Experimental Trials`, lines 285–313, Table 1 `tab:test_parameters`):
  `numAlgorithms` through `sampleVariantTotalRuns`.
- Section 3.4.1 (`Overall Rank`, lines 316–322) and Table 2 (`tab:rank_sums`, lines 357–370):
  `scenarioMedianError`, `avgRank`, `friedmanRankSum`, `sum_avgRank`, `sum_friedmanRankSum`,
  `sampleVariantScenarios_rankSum_eq`, `dimVariantScenarios_rankSum_ne`.
- Section 3.4.2 (`Solution Quality Improvements`, lines 323–333): `geomMean`,
  `geomMeanErrorFactor`, `overallGeomMeanErrorFactor`, and associated identities.
- Section 3.4.3 (`Computational Efficiency`, lines 334–344): `runtimeRatio`,
  `overallRuntimeRatio`, and associated identities.
- Section 3.4.4 (`Statistical Significance`, lines 345–349): `wilcoxonSupport`,
  `wilcoxonAbsRank`, `wilcoxonWPlus`, `wilcoxonWMinus`, `wilcoxonStat`, and associated theorems.

## Formalization Notes

- Section 3.3.1 (`Dimension-Variant Trials`, `QUASAR.tex:293`) states that 3 algorithms evaluated
  over 29 benchmark functions, 4 dimensions, and 30 trials per combination yield 3,480 runs per
  algorithm and 10,400 total runs; however, `3 * 3480 = 10440 ≠ 10400` (`dimVariantTotalRuns_eq`,
  `dimVariantTotalRuns_ne`).
- Table 2 (`tab:rank_sums`, `QUASAR.tex:357–370`) reports dimension-variant rank sums
  `150 + 229 + 305 = 684` across `29 * 4 = 116` scenarios (`m = 3` algorithms), whereas
  tie-averaged Friedman ranking sums to `116 * 6 = 696 ≠ 684` (`dimVariantScenarios_rankSum_ne`).
  Non-averaged minimum-rank competition ranking can fall below `6` per scenario on ties
  (`exists_competitionRank_sum_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2511_13843

section ExperimentalDesign

/-- Number of compared optimization algorithms (QUASAR, L-SHADE, DE). -/
def numAlgorithms : ℕ := 3

/-- Number of CEC2017 benchmark objective functions. -/
def numBenchFunctions : ℕ := 29

/-- Number of tested dimensionalities (`[10, 30, 50, 100]`). -/
def dimVariantCount : ℕ := 4

/-- Number of tested population sizes (`[100, 250, 500, 1000, 5000]`). -/
def sampleVariantCount : ℕ := 5

/-- Default number of independent trials per function/parameter combination. -/
def defaultTrialsPerCombo : ℕ := 30

/-- Reduced number of independent trials for the largest population size (`N = 5000`). -/
def largePopTrials : ℕ := 10

/-- Number of scenarios (function/dimension pairs) in the dimension-variant experiment. -/
def dimVariantScenarios : ℕ := numBenchFunctions * dimVariantCount

/-- Number of scenarios (function/sample-size pairs) in the sample-variant experiment. -/
def sampleVariantScenarios : ℕ := numBenchFunctions * sampleVariantCount

/-- Number of optimization runs per algorithm in the dimension-variant experiment. -/
def dimVariantRunsPerAlg : ℕ := numBenchFunctions * dimVariantCount * defaultTrialsPerCombo

/-- Total number of optimization runs across all algorithms in the dimension-variant experiment. -/
def dimVariantTotalRuns : ℕ := numAlgorithms * dimVariantRunsPerAlg

/-- Number of optimization runs per algorithm in the sample-variant experiment. -/
def sampleVariantRunsPerAlg : ℕ := numBenchFunctions * (4 * defaultTrialsPerCombo + largePopTrials)

/-- Total number of optimization runs across all algorithms in the sample-variant experiment. -/
def sampleVariantTotalRuns : ℕ := numAlgorithms * sampleVariantRunsPerAlg

/-- Unfolding lemma for `dimVariantScenarios`. -/
lemma dimVariantScenarios_def : dimVariantScenarios = numBenchFunctions * dimVariantCount := rfl

/-- Unfolding lemma for `sampleVariantScenarios`. -/
lemma sampleVariantScenarios_def :
    sampleVariantScenarios = numBenchFunctions * sampleVariantCount := rfl

/-- Unfolding lemma for `dimVariantRunsPerAlg`. -/
lemma dimVariantRunsPerAlg_def :
    dimVariantRunsPerAlg = numBenchFunctions * dimVariantCount * defaultTrialsPerCombo := rfl

/-- Unfolding lemma for `dimVariantTotalRuns`. -/
lemma dimVariantTotalRuns_def : dimVariantTotalRuns = numAlgorithms * dimVariantRunsPerAlg := rfl

/-- Unfolding lemma for `sampleVariantRunsPerAlg`. -/
lemma sampleVariantRunsPerAlg_def :
    sampleVariantRunsPerAlg = numBenchFunctions * (4 * defaultTrialsPerCombo + largePopTrials) :=
  rfl

/-- Unfolding lemma for `sampleVariantTotalRuns`. -/
lemma sampleVariantTotalRuns_def :
    sampleVariantTotalRuns = numAlgorithms * sampleVariantRunsPerAlg := rfl

/-- The dimension-variant suite comprises `116` function/dimension scenarios. -/
theorem dimVariantScenarios_eq : dimVariantScenarios = 116 := rfl

/-- The sample-variant suite comprises `145` function/sample-size scenarios. -/
theorem sampleVariantScenarios_eq : sampleVariantScenarios = 145 := rfl

/-- Each optimizer executes `3480` full runs in the dimension-variant trials. -/
theorem dimVariantRunsPerAlg_eq : dimVariantRunsPerAlg = 3480 := rfl

/-- Across all three optimizers, the dimension-variant trials total `10440` runs. -/
theorem dimVariantTotalRuns_eq : dimVariantTotalRuns = 10440 := rfl

/-- The exact dimension-variant run count `10440` differs from `10400`. -/
theorem dimVariantTotalRuns_ne : dimVariantTotalRuns ≠ 10400 := by decide

/-- Each optimizer executes `3770` full runs in the sample-variant trials. -/
theorem sampleVariantRunsPerAlg_eq : sampleVariantRunsPerAlg = 3770 := rfl

/-- Across all three optimizers, the sample-variant trials total `11310` runs. -/
theorem sampleVariantTotalRuns_eq : sampleVariantTotalRuns = 11310 := rfl

end ExperimentalDesign

section ScenarioMedianAndFriedman

/-- Scenario median final error across `T` independent trials (`T ≥ 1`), defined via
`ProbabilityTheory.centralSampleMedian`. -/
noncomputable def scenarioMedianError {T : ℕ} [NeZero T] (errs : Fin T → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian errs

/-- Unfolding lemma for `scenarioMedianError`. -/
lemma scenarioMedianError_def {T : ℕ} [NeZero T] (errs : Fin T → ℝ) :
    scenarioMedianError errs = ProbabilityTheory.centralSampleMedian errs := rfl

/-- On any constant trial error vector, `scenarioMedianError` returns the constant value. -/
@[simp]
lemma scenarioMedianError_const {T : ℕ} [NeZero T] (c : ℝ) :
    scenarioMedianError (fun _ : Fin T ↦ c) = c :=
  ProbabilityTheory.centralSampleMedian_const c

/-- Reindexing the trials by any permutation preserves `scenarioMedianError`. -/
@[simp, grind =]
lemma scenarioMedianError_comp_perm {T : ℕ} [NeZero T] (errs : Fin T → ℝ)
    (σ : Equiv.Perm (Fin T)) :
    scenarioMedianError (errs ∘ σ) = scenarioMedianError errs :=
  ProbabilityTheory.centralSampleMedian_comp_perm errs σ

/-- Coordinatewise monotonicity of `scenarioMedianError`. -/
theorem scenarioMedianError_mono {T : ℕ} [NeZero T] {x y : Fin T → ℝ}
    (h : ∀ i, x i ≤ y i) : scenarioMedianError x ≤ scenarioMedianError y :=
  ProbabilityTheory.centralSampleMedian_mono h

/-- Positive homogeneity of `scenarioMedianError` under nonnegative scaling. -/
theorem scenarioMedianError_smul {T : ℕ} [NeZero T] {a : ℝ} (ha : 0 ≤ a)
    (errs : Fin T → ℝ) :
    scenarioMedianError (fun i ↦ a * errs i) = a * scenarioMedianError errs :=
  ProbabilityTheory.centralSampleMedian_smul ha errs

/-- Uniform lower bound for `scenarioMedianError`. -/
theorem le_scenarioMedianError_of_forall_le {T : ℕ} [NeZero T] {c : ℝ} {errs : Fin T → ℝ}
    (h : ∀ i, c ≤ errs i) : c ≤ scenarioMedianError errs :=
  ProbabilityTheory.le_centralSampleMedian_of_forall_le h

/-- Uniform upper bound for `scenarioMedianError`. -/
theorem scenarioMedianError_le_of_forall_le {T : ℕ} [NeZero T] {c : ℝ} {errs : Fin T → ℝ}
    (h : ∀ i, errs i ≤ c) : scenarioMedianError errs ≤ c :=
  ProbabilityTheory.centralSampleMedian_le_of_forall_le h

/-- Strict positivity preservation for `scenarioMedianError`. -/
theorem scenarioMedianError_pos_of_forall_pos {T : ℕ} [NeZero T] {errs : Fin T → ℝ}
    (h : ∀ i, 0 < errs i) : 0 < scenarioMedianError errs :=
  ProbabilityTheory.centralSampleMedian_pos_of_forall_pos h

/-- Nonnegativity preservation for `scenarioMedianError`. -/
theorem scenarioMedianError_nonneg_of_forall_nonneg {T : ℕ} [NeZero T] {errs : Fin T → ℝ}
    (h : ∀ i, 0 ≤ errs i) : 0 ≤ scenarioMedianError errs :=
  ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg h

private lemma sum_finset_avgRank {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s,
      (1 + ((s.filter fun j ↦ f j < f i).card : ℝ) +
        (((s.filter fun j ↦ f j = f i).card : ℝ) - 1) / 2) =
      (s.card : ℝ) * ((s.card : ℝ) + 1) / 2 := by
  let c : ι → ι → ℝ := fun i j ↦
    (if f j < f i then 1 else 0) + (if f j = f i then 1 / 2 else 0)
  have hc_symm : ∀ i j, c i j + c j i = 1 := by
    intro i j
    dsimp [c]
    rcases lt_trichotomy (f j) (f i) with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.ne.symm, hlt.not_gt]
    · simp [heq]
      norm_num
    · simp [hgt, hgt.ne, hgt.ne.symm, hgt.not_gt]
  let S : ℝ := ∑ i ∈ s, ∑ j ∈ s, c i j
  have h2S : 2 * S = (s.card : ℝ) * (s.card : ℝ) := by
    have hswap : S = ∑ i ∈ s, ∑ j ∈ s, c j i := by
      simpa [S] using (Finset.sum_comm (s := s) (t := s) (f := fun i j ↦ c i j))
    calc
      2 * S = S + S := two_mul S
      _ = (∑ i ∈ s, ∑ j ∈ s, c i j) + (∑ i ∈ s, ∑ j ∈ s, c j i) := by
        nth_rw 2 [hswap]
      _ = ∑ i ∈ s, ∑ j ∈ s, (c i j + c j i) := by
        simp only [← Finset.sum_add_distrib]
      _ = ∑ _i ∈ s, ∑ _j ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hc_symm i j
      _ = (s.card : ℝ) * (s.card : ℝ) := by simp
  have hS : S = (s.card : ℝ) * (s.card : ℝ) / 2 := by linarith
  have hterm : ∀ i ∈ s,
      (1 + ((s.filter fun j ↦ f j < f i).card : ℝ) +
        (((s.filter fun j ↦ f j = f i).card : ℝ) - 1) / 2) =
      (1 / 2 : ℝ) + ∑ j ∈ s, c i j := by
    intro i _
    have hlt : ((s.filter fun j ↦ f j < f i).card : ℝ) =
        ∑ j ∈ s, if f j < f i then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> norm_num
    have heq : ((s.filter fun j ↦ f j = f i).card : ℝ) / 2 =
        ∑ j ∈ s, if f j = f i then (1 / 2 : ℝ) else 0 := by
      have hcard : ((s.filter fun j ↦ f j = f i).card : ℝ) =
          ∑ j ∈ s, if f j = f i then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> norm_num
      rw [hcard, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> norm_num
    have hsplit : ∑ j ∈ s, c i j =
        (∑ j ∈ s, if f j < f i then (1 : ℝ) else 0) +
          (∑ j ∈ s, if f j = f i then (1 / 2 : ℝ) else 0) := by
      simp only [c, Finset.sum_add_distrib]
    rw [hsplit, ← hlt, ← heq]
    ring
  calc
    ∑ i ∈ s,
        (1 + ((s.filter fun j ↦ f j < f i).card : ℝ) +
          (((s.filter fun j ↦ f j = f i).card : ℝ) - 1) / 2)
      = ∑ i ∈ s, ((1 / 2 : ℝ) + ∑ j ∈ s, c i j) := Finset.sum_congr rfl hterm
    _ = (∑ _i ∈ s, (1 / 2 : ℝ)) + S := by rw [Finset.sum_add_distrib]
    _ = (s.card : ℝ) / 2 + (s.card : ℝ) * (s.card : ℝ) / 2 := by
      simp [hS, div_eq_mul_inv]
    _ = (s.card : ℝ) * ((s.card : ℝ) + 1) / 2 := by ring

/-- Tie-averaged rank of index `i` within `v : Fin m → ℝ` (lowest score receives rank `1`, with
tied entries sharing the midpoint of their occupied rank positions). -/
noncomputable def avgRank {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  1 + ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) +
    (((Finset.univ.filter fun j ↦ v j = v i).card : ℝ) - 1) / 2

/-- Unfolding lemma for `avgRank`. -/
lemma avgRank_def {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    avgRank v i =
      1 + ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) +
        (((Finset.univ.filter fun j ↦ v j = v i).card : ℝ) - 1) / 2 :=
  rfl

/-- Every tie-averaged rank is at least `1`. -/
theorem one_le_avgRank {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : 1 ≤ avgRank v i := by
  have hi : i ∈ Finset.univ.filter fun j ↦ v j = v i := by simp
  have hpos : (1 : ℝ) ≤ ((Finset.univ.filter fun j ↦ v j = v i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hlt : (0 : ℝ) ≤ ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) :=
    Nat.cast_nonneg _
  rw [avgRank_def]
  linarith

/-- Every tie-averaged rank is at most the number of items `m`. -/
theorem avgRank_le_card {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : avgRank v i ≤ m := by
  let sLt := Finset.univ.filter fun j ↦ v j < v i
  let sEq := Finset.univ.filter fun j ↦ v j = v i
  have hdisj : Disjoint sLt sEq := by
    rw [Finset.disjoint_left]
    intro j hjLt hjEq
    simp only [sLt, sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hjLt hjEq
    exact hjLt.ne hjEq
  have hcard : sLt.card + sEq.card ≤ m := by
    have hsub : sLt ∪ sEq ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have hi : (1 : ℝ) ≤ (sEq.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [sEq]⟩
  have hcardR : (sLt.card : ℝ) + (sEq.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  rw [avgRank_def]
  change 1 + (sLt.card : ℝ) + ((sEq.card : ℝ) - 1) / 2 ≤ (m : ℝ)
  linarith

private lemma avgRank_lt_of_lt {m : ℕ} {v : Fin m → ℝ} {i j : Fin m} (h : v i < v j) :
    avgRank v i < avgRank v j := by
  let sLtI := Finset.univ.filter fun k ↦ v k < v i
  let sEqI := Finset.univ.filter fun k ↦ v k = v i
  let sLtJ := Finset.univ.filter fun k ↦ v k < v j
  have hdisj : Disjoint sLtI sEqI := by
    rw [Finset.disjoint_left]
    intro k hkLt hkEq
    simp only [sLtI, sEqI, Finset.mem_filter, Finset.mem_univ, true_and] at hkLt hkEq
    exact hkLt.ne hkEq
  have hsub : sLtI ∪ sEqI ⊆ sLtJ := by
    intro k hk
    simp only [sLtI, sEqI, sLtJ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk ⊢
    rcases hk with hki | hki
    · exact hki.trans h
    · exact hki ▸ h
  have hcard : (sLtI.card : ℝ) + (sEqI.card : ℝ) ≤ (sLtJ.card : ℝ) := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    exact_mod_cast hle
  have hi : (1 : ℝ) ≤ (sEqI.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [sEqI]⟩
  have hj : (1 : ℝ) ≤ ((Finset.univ.filter fun k ↦ v k = v j).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨j, by simp⟩
  have hub : avgRank v i ≤ (sLtJ.card : ℝ) := by
    rw [avgRank_def]
    change 1 + (sLtI.card : ℝ) + ((sEqI.card : ℝ) - 1) / 2 ≤ (sLtJ.card : ℝ)
    linarith
  have hlb : (sLtJ.card : ℝ) + 1 ≤ avgRank v j := by
    rw [avgRank_def]
    change (sLtJ.card : ℝ) + 1 ≤
      1 + (sLtJ.card : ℝ) + (((Finset.univ.filter fun k ↦ v k = v j).card : ℝ) - 1) / 2
    linarith
  linarith

/-- Strict order reflection and preservation for tie-averaged ranks. -/
theorem avgRank_lt_iff {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    v i < v j ↔ avgRank v i < avgRank v j := by
  constructor
  · exact avgRank_lt_of_lt
  · intro hr
    rcases lt_trichotomy (v i) (v j) with hlt | heq | hgt
    · exact hlt
    · have hEqRank : avgRank v i = avgRank v j := by simp only [avgRank_def, heq]
      linarith
    · exact absurd (avgRank_lt_of_lt hgt) (not_lt_of_gt hr)

/-- Order preservation and reflection for tie-averaged ranks. -/
theorem avgRank_le_iff {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    v i ≤ v j ↔ avgRank v i ≤ avgRank v j := by
  rw [← not_lt, ← not_lt, avgRank_lt_iff]

/-- Two indices have equal tie-averaged rank if and only if their scores are equal. -/
theorem avgRank_eq_iff {m : ℕ} (v : Fin m → ℝ) (i j : Fin m) :
    v i = v j ↔ avgRank v i = avgRank v j := by
  rw [le_antisymm_iff, avgRank_le_iff v i j, avgRank_le_iff v j i, ← le_antisymm_iff]

/-- Reindexing along a bijection commutes with `avgRank`. -/
theorem avgRank_comp_equiv {m m' : ℕ} (e : Fin m' ≃ Fin m) (v : Fin m → ℝ) (i : Fin m') :
    avgRank (v ∘ e) i = avgRank v (e i) := by
  have hlt :
      (Finset.univ.filter fun j ↦ v (e j) < v (e i)).card =
        (Finset.univ.filter fun j ↦ v j < v (e i)).card := by
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact e.injective hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩
  have heq :
      (Finset.univ.filter fun j ↦ v (e j) = v (e i)).card =
        (Finset.univ.filter fun j ↦ v j = v (e i)).card := by
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact e.injective hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩
  simp only [avgRank_def, Function.comp_apply, hlt, heq]

/-- Any strictly monotone transformation of scores preserves all tie-averaged ranks. -/
theorem avgRank_comp_strictMono {m : ℕ} {f : ℝ → ℝ} (hf : StrictMono f) (v : Fin m → ℝ)
    (i : Fin m) : avgRank (f ∘ v) i = avgRank v i := by
  simp only [avgRank_def, Function.comp_apply, hf.lt_iff_lt, hf.injective.eq_iff]

/-- On a constant score vector, every item receives the midpoint rank `(m + 1) / 2`. -/
@[simp]
theorem avgRank_const {m : ℕ} (c : ℝ) (i : Fin m) :
    avgRank (fun _ : Fin m ↦ c) i = ((m : ℝ) + 1) / 2 := by
  simp only [avgRank_def, lt_self_iff_false, Finset.filter_false, Finset.filter_true,
    Finset.card_empty, Nat.cast_zero, add_zero, Finset.card_univ, Fintype.card_fin]
  ring

/-- Exact rank-sum conservation for `avgRank`, holding unconditionally even under arbitrary ties. -/
theorem sum_avgRank {m : ℕ} (v : Fin m → ℝ) :
    ∑ i : Fin m, avgRank v i = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  simpa [avgRank_def, Fintype.card_fin] using sum_finset_avgRank Finset.univ v

/-- Friedman aggregated rank sum for algorithm `a` across `K` evaluation scenarios. -/
noncomputable def friedmanRankSum {K m : ℕ} (scores : Fin K → Fin m → ℝ) (a : Fin m) : ℝ :=
  ∑ s, avgRank (scores s) a

/-- Unfolding lemma for `friedmanRankSum`. -/
lemma friedmanRankSum_def {K m : ℕ} (scores : Fin K → Fin m → ℝ) (a : Fin m) :
    friedmanRankSum scores a = ∑ s, avgRank (scores s) a := rfl

/-- Total Friedman rank sum across all `m` algorithms and `K` scenarios equals
`K * m * (m + 1) / 2`, regardless of ties. -/
theorem sum_friedmanRankSum {K m : ℕ} (scores : Fin K → Fin m → ℝ) :
    ∑ a, friedmanRankSum scores a = (K : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
  simp only [friedmanRankSum_def]
  rw [Finset.sum_comm]
  simp only [sum_avgRank, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For the sample-variant suite (`145` scenarios, `3` algorithms), the total Friedman rank sum
equals `870`, matching the reported sum `217 + 223 + 430`. -/
theorem sampleVariantScenarios_rankSum_eq
    (scores : Fin sampleVariantScenarios → Fin numAlgorithms → ℝ) :
    ∑ a, friedmanRankSum scores a = 870 ∧
      ∑ a, friedmanRankSum scores a = (217 + 223 + 430 : ℝ) := by
  have hsum : ∑ a, friedmanRankSum scores a = 870 := by
    rw [sum_friedmanRankSum]
    simp [sampleVariantScenarios_eq, numAlgorithms]
    norm_num
  refine ⟨hsum, ?_⟩
  rw [hsum]
  norm_num

/-- For the dimension-variant suite (`116` scenarios, `3` algorithms), the tie-averaged Friedman
rank sum equals `696`, which differs from the sum `150 + 229 + 305 = 684`. -/
theorem dimVariantScenarios_rankSum_ne
    (scores : Fin dimVariantScenarios → Fin numAlgorithms → ℝ) :
    ∑ a, friedmanRankSum scores a = 696 ∧
      ∑ a, friedmanRankSum scores a ≠ (150 + 229 + 305 : ℝ) := by
  have hsum : ∑ a, friedmanRankSum scores a = 696 := by
    rw [sum_friedmanRankSum]
    simp [dimVariantScenarios_eq, numAlgorithms]
    norm_num
  refine ⟨hsum, ?_⟩
  rw [hsum]
  norm_num

/-- Standard competition ("minimum") ranking assigning `1 + #{j | v j < v i}` to index `i`. -/
noncomputable def competitionRank {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℝ :=
  1 + ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ)

/-- Unfolding lemma for `competitionRank`. -/
lemma competitionRank_def {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    competitionRank v i = 1 + ((Finset.univ.filter fun j ↦ v j < v i).card : ℝ) := rfl

/-- Under ties (`![0, 0, 1]`), non-averaged competition minimum ranking produces ranks `1, 1, 3`
summing to `5 < 6`, strictly below the tie-averaged Friedman rank sum `6`. -/
theorem exists_competitionRank_sum_lt :
    ∃ v : Fin 3 → ℝ,
      competitionRank v 0 = 1 ∧ competitionRank v 1 = 1 ∧ competitionRank v 2 = 3 ∧
      ∑ i, competitionRank v i = 5 ∧ ∑ i, competitionRank v i < ∑ i, avgRank v i := by
  let v : Fin 3 → ℝ := ![0, 0, 1]
  have hf0 : (Finset.univ.filter fun j : Fin 3 ↦ v j < v 0) = ∅ := by
    ext j
    fin_cases j <;>
      (simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, v];
       norm_num)
  have hf1 : (Finset.univ.filter fun j : Fin 3 ↦ v j < v 1) = ∅ := by
    ext j
    fin_cases j <;>
      (simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, v];
       norm_num)
  have hf2 : (Finset.univ.filter fun j : Fin 3 ↦ v j < v 2) = {0, 1} := by
    ext j
    fin_cases j <;>
      (simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, v];
       norm_num)
  have hr0 : competitionRank v 0 = 1 := by simp [competitionRank_def, hf0]
  have hr1 : competitionRank v 1 = 1 := by simp [competitionRank_def, hf1]
  have hr2 : competitionRank v 2 = 3 := by
    rw [competitionRank_def, hf2, Finset.card_pair (by decide)]
    norm_num
  have hsum : ∑ i : Fin 3, competitionRank v i = 5 := by
    rw [Fin.sum_univ_three, hr0, hr1, hr2]
    norm_num
  have havg : ∑ i : Fin 3, avgRank v i = 6 := by
    rw [sum_avgRank]
    norm_num
  refine ⟨v, hr0, hr1, hr2, hsum, ?_⟩
  linarith

end ScenarioMedianAndFriedman

section GeomMeanErrorFactor

/-- Unweighted geometric mean `(∏ i, x i) ^ (1 / T)` of a finite real tuple `x : Fin T → ℝ`. -/
noncomputable def geomMean {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  (∏ i, x i) ^ ((1 : ℝ) / (T : ℝ))

/-- Unfolding lemma for `geomMean`. -/
lemma geomMean_def {T : ℕ} (x : Fin T → ℝ) :
    geomMean x = (∏ i, x i) ^ ((1 : ℝ) / (T : ℝ)) := rfl

/-- Geometric mean error reduction factor `R_error` comparing competitor errors `fComp` against
reference errors `fQuasar` across `T` independent trials. -/
noncomputable def geomMeanErrorFactor {T : ℕ} (fComp fQuasar : Fin T → ℝ) : ℝ :=
  geomMean (fun i ↦ fComp i / fQuasar i)

/-- Unfolding lemma for `geomMeanErrorFactor`. -/
lemma geomMeanErrorFactor_def {T : ℕ} (fComp fQuasar : Fin T → ℝ) :
    geomMeanErrorFactor fComp fQuasar = geomMean (fun i ↦ fComp i / fQuasar i) := rfl

/-- Overall geometric mean error reduction factor across `K` scenarios. -/
noncomputable def overallGeomMeanErrorFactor {K : ℕ} (R : Fin K → ℝ) : ℝ :=
  geomMean R

/-- Unfolding lemma for `overallGeomMeanErrorFactor`. -/
lemma overallGeomMeanErrorFactor_def {K : ℕ} (R : Fin K → ℝ) :
    overallGeomMeanErrorFactor R = geomMean R := rfl

/-- Nonnegativity preservation for `geomMean`. -/
theorem geomMean_nonneg {T : ℕ} {x : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ geomMean x := by
  rw [geomMean_def]
  exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hx i) _

/-- On a nonempty index set (`0 < T`), `geomMean` preserves nonnegative constants. -/
theorem geomMean_const {T : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    geomMean (fun _ : Fin T ↦ c) = c := by
  rw [geomMean_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
  exact Real.pow_rpow_inv_natCast hc hT.ne'

/-- Multiplicativity of `geomMean` on nonnegative tuples. -/
theorem geomMean_mul {T : ℕ} {x y : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    geomMean (fun i ↦ x i * y i) = geomMean x * geomMean y := by
  rw [geomMean_def, geomMean_def, geomMean_def, Finset.prod_mul_distrib]
  exact Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ hx i) (Finset.prod_nonneg fun i _ ↦ hy i)

/-- Divisibility of `geomMean` on nonnegative numerators and positive denominators. -/
theorem geomMean_div {T : ℕ} {x y : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i) :
    geomMean (fun i ↦ x i / y i) = geomMean x / geomMean y := by
  rw [geomMean_def, geomMean_def, geomMean_def, Finset.prod_div_distrib]
  exact Real.div_rpow (Finset.prod_nonneg fun i _ ↦ hx i)
    (Finset.prod_nonneg fun i _ ↦ (hy i).le) _

/-- Reciprocal equivariance of `geomMean` on positive tuples. -/
theorem geomMean_inv {T : ℕ} {x : Fin T → ℝ} (hx : ∀ i, 0 < x i) :
    geomMean (fun i ↦ (x i)⁻¹) = (geomMean x)⁻¹ := by
  rw [geomMean_def, geomMean_def, Finset.prod_inv_distrib]
  exact Real.inv_rpow (Finset.prod_nonneg fun i _ ↦ (hx i).le) _

/-- Reindexing along a bijection preserves `geomMean`. -/
theorem geomMean_comp_equiv {T T' : ℕ} (e : Fin T' ≃ Fin T) (x : Fin T → ℝ) :
    geomMean (x ∘ e) = geomMean x := by
  have hcard : T' = T := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  simp only [geomMean_def, Function.comp_apply]
  rw [e.prod_comp x, hcard]

/-- Coordinatewise monotonicity of `geomMean` on nonnegative tuples. -/
theorem geomMean_mono {T : ℕ} {x y : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) : geomMean x ≤ geomMean y := by
  rw [geomMean_def, geomMean_def]
  exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hx i)
    (Finset.prod_le_prod₀ (fun i _ ↦ hx i) fun i _ ↦ hxy i) (by positivity)

/-- Raising `geomMean x` to the sample size `T` recovers the product `∏ i, x i`. -/
theorem geomMean_rpow_card {T : ℕ} (hT : 0 < T) {x : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i) :
    geomMean x ^ T = ∏ i, x i := by
  rw [geomMean_def, one_div]
  exact Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ ↦ hx i) hT.ne'

/-- Strict positivity preservation for `geomMean` when `0 < T`. -/
theorem geomMean_pos {T : ℕ} (hT : 0 < T) {x : Fin T → ℝ} (hx : ∀ i, 0 < x i) :
    0 < geomMean x := by
  have hpow : 0 < geomMean x ^ T := by
    rw [geomMean_rpow_card hT fun i ↦ (hx i).le]
    exact Finset.prod_pos fun i _ ↦ hx i
  rcases lt_or_eq_of_le (geomMean_nonneg fun i ↦ (hx i).le) with hlt | heq
  · exact hlt
  · rw [← heq, zero_pow hT.ne'] at hpow
    exact absurd hpow (lt_irrefl 0)

/-- On positive errors, `geomMeanErrorFactor` factors as the ratio of the geometric mean errors. -/
theorem geomMeanErrorFactor_eq_div {T : ℕ} {fComp fQuasar : Fin T → ℝ}
    (hc : ∀ i, 0 < fComp i) (hq : ∀ i, 0 < fQuasar i) :
    geomMeanErrorFactor fComp fQuasar = geomMean fComp / geomMean fQuasar :=
  geomMean_div (fun i ↦ (hc i).le) hq

/-- Swapping competitor and reference optimizers inverts `geomMeanErrorFactor`. -/
theorem geomMeanErrorFactor_swap {T : ℕ} {fComp fQuasar : Fin T → ℝ}
    (hc : ∀ i, 0 < fComp i) (hq : ∀ i, 0 < fQuasar i) :
    geomMeanErrorFactor fQuasar fComp = (geomMeanErrorFactor fComp fQuasar)⁻¹ := by
  rw [geomMeanErrorFactor_def, geomMeanErrorFactor_def]
  have hinv : (fun i ↦ fQuasar i / fComp i) = fun i ↦ (fComp i / fQuasar i)⁻¹ := by
    ext i
    rw [inv_div]
  rw [hinv, geomMean_inv fun i ↦ div_pos (hc i) (hq i)]

/-- Transitivity of `geomMeanErrorFactor` across a strictly positive intermediate optimizer `fB`
for `0 < T`. -/
theorem geomMeanErrorFactor_trans {T : ℕ} (hT : 0 < T) {fC fB fA : Fin T → ℝ}
    (hc : ∀ i, 0 < fC i) (hb : ∀ i, 0 < fB i) (ha : ∀ i, 0 < fA i) :
    geomMeanErrorFactor fC fA =
      geomMeanErrorFactor fC fB * geomMeanErrorFactor fB fA := by
  rw [geomMeanErrorFactor_eq_div hc ha, geomMeanErrorFactor_eq_div hc hb,
    geomMeanErrorFactor_eq_div hb ha, div_mul_div_cancel₀ (geomMean_pos hT hb).ne']

/-- Scaling `fComp` and `fQuasar` by positive constants `c` and `d` scales `geomMeanErrorFactor`
by `c / d` whenever `0 < T`. -/
theorem geomMeanErrorFactor_scale {T : ℕ} (hT : 0 < T) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {fComp fQuasar : Fin T → ℝ} (hfC : ∀ i, 0 < fComp i) (hfQ : ∀ i, 0 < fQuasar i) :
    geomMeanErrorFactor (fun i ↦ c * fComp i) (fun i ↦ d * fQuasar i) =
      (c / d) * geomMeanErrorFactor fComp fQuasar := by
  rw [geomMeanErrorFactor_def, geomMeanErrorFactor_def]
  have hmul : (fun i ↦ (c * fComp i) / (d * fQuasar i)) =
      fun i ↦ (c / d) * (fComp i / fQuasar i) := by
    ext i
    ring
  rw [hmul, geomMean_mul (fun _ ↦ (div_pos hc hd).le) fun i ↦ (div_pos (hfC i) (hfQ i)).le,
    geomMean_const hT (div_pos hc hd).le]

/-- Common nonzero rescaling of both error tuples leaves `geomMeanErrorFactor` invariant. -/
theorem geomMeanErrorFactor_scale_invariant {T : ℕ} {c : ℝ} (hc : c ≠ 0)
    (fComp fQuasar : Fin T → ℝ) :
    geomMeanErrorFactor (fun i ↦ c * fComp i) (fun i ↦ c * fQuasar i) =
      geomMeanErrorFactor fComp fQuasar := by
  simp only [geomMeanErrorFactor_def, mul_div_mul_left _ _ hc]

/-- Logarithmic identity: for `0 < T` and positive entries, `log (geomMean x)` equals the
arithmetic sample mean of the coordinatewise logarithms. -/
theorem log_geomMean {T : ℕ} (hT : 0 < T) {x : Fin T → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (geomMean x) = ProbabilityTheory.sampleMean (fun i ↦ Real.log (x i)) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hprod : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx i
  rw [geomMean_def, Real.log_rpow hprod,
    Real.log_prod fun i _ ↦ (hx i).ne', ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
  field_simp

/-- AM-GM inequality: for `0 < T` and nonnegative entries, `geomMean x ≤ sampleMean x`. -/
theorem geomMean_le_sampleMean {T : ℕ} (hT : 0 < T) {x : Fin T → ℝ} (hx : ∀ i, 0 ≤ x i) :
    geomMean x ≤ ProbabilityTheory.sampleMean x := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hw : ∀ _i ∈ (Finset.univ : Finset (Fin T)), (0 : ℝ) ≤ (1 : ℝ) / (T : ℝ) := by
    intro _ _
    positivity
  have hw_sum : ∑ _i : Fin T, (1 : ℝ) / (T : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hTne
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin T ↦ (1 : ℝ) / (T : ℝ)) x hw hw_sum fun i _ ↦ hx i
  have hlhs : ∏ i : Fin T, x i ^ ((1 : ℝ) / (T : ℝ)) = geomMean x := by
    rw [Real.finsetProd_rpow Finset.univ x (fun i _ ↦ hx i), geomMean_def]
  have hrhs : ∑ i : Fin T, ((1 : ℝ) / (T : ℝ)) * x i = ProbabilityTheory.sampleMean x := by
    rw [← Finset.mul_sum, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    ring
  rw [hlhs, hrhs] at hamgm
  exact hamgm

/-- For a balanced `K × T` grid of positive values (`0 < K`, `0 < T`), the unweighted geometric mean
of the `K` row geometric means coincides with the pooled geometric mean over `Fin K × Fin T`. -/
theorem overallGeomMeanErrorFactor_balanced_eq {K T : ℕ} (hK : 0 < K) (hT : 0 < T)
    {R : Fin K → Fin T → ℝ} (hR : ∀ j i, 0 < R j i) :
    overallGeomMeanErrorFactor (fun j ↦ geomMean (R j)) =
      geomMean (Function.uncurry R ∘ finProdFinEquiv.symm) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hrow_nonneg : ∀ j : Fin K, 0 ≤ ∏ i : Fin T, R j i :=
    fun j ↦ Finset.prod_nonneg fun i _ ↦ (hR j i).le
  have hgrid_nonneg : 0 ≤ ∏ j : Fin K, ∏ i : Fin T, R j i :=
    Finset.prod_nonneg fun j _ ↦ hrow_nonneg j
  have hprod_eq :
      (∏ j : Fin K, ∏ i : Fin T, R j i) =
        ∏ p : Fin (K * T), (Function.uncurry R ∘ finProdFinEquiv.symm) p := by
    rw [← Fintype.prod_prod_type' R]
    symm
    exact finProdFinEquiv.symm.prod_comp (Function.uncurry R)
  rw [overallGeomMeanErrorFactor_def, geomMean_def, geomMean_def]
  simp only [geomMean_def]
  rw [Real.finsetProd_rpow Finset.univ (fun j ↦ ∏ i : Fin T, R j i) (fun j _ ↦ hrow_nonneg j),
    ← Real.rpow_mul hgrid_nonneg, hprod_eq]
  congr 1
  rw [Nat.cast_mul]
  field_simp

/-- Nested unweighted geometric means over unequal group sizes need not equal the pooled geometric
mean: `![1, 1, 1]` and `![16]` have nested geometric mean `4` versus pooled geometric mean `2`. -/
theorem exists_nested_geomMean_ne_pooled :
    ∃ (x₁ : Fin 3 → ℝ) (x₂ : Fin 1 → ℝ),
      (∀ i, 0 < x₁ i) ∧ (∀ j, 0 < x₂ j) ∧
        overallGeomMeanErrorFactor ![geomMean x₁, geomMean x₂] ≠
          geomMean ![x₁ 0, x₁ 1, x₁ 2, x₂ 0] := by
  let x₁ : Fin 3 → ℝ := ![1, 1, 1]
  let x₂ : Fin 1 → ℝ := ![16]
  have hx₁_pos : ∀ i, 0 < x₁ i := by
    intro i
    fin_cases i <;> norm_num [x₁]
  have hx₂_pos : ∀ j, 0 < x₂ j := by
    intro j
    fin_cases j
    norm_num [x₂]
  have hx₁ : geomMean x₁ = 1 := by
    rw [geomMean_def, Fin.prod_univ_three]
    norm_num [x₁]
  have hx₂ : geomMean x₂ = 16 := by
    rw [geomMean_def, Fin.prod_univ_one]
    simp [x₂]
  have hnested : overallGeomMeanErrorFactor ![geomMean x₁, geomMean x₂] = 4 := by
    rw [overallGeomMeanErrorFactor_def, geomMean_def, Fin.prod_univ_two, hx₁, hx₂]
    norm_num
  have hpooled : geomMean ![x₁ 0, x₁ 1, x₁ 2, x₂ 0] = 2 := by
    rw [geomMean_def, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, x₁, x₂]
    norm_num
  refine ⟨x₁, x₂, hx₁_pos, hx₂_pos, ?_⟩
  rw [hnested, hpooled]
  norm_num

end GeomMeanErrorFactor

section RuntimeRatios

/-- Optimization runtime ratio `R_time` defined as the quotient of arithmetic sample means of
run times across `T` trials. -/
noncomputable def runtimeRatio {T : ℕ} (tComp tQuasar : Fin T → ℝ) : ℝ :=
  ProbabilityTheory.sampleMean tComp / ProbabilityTheory.sampleMean tQuasar

/-- Unfolding lemma for `runtimeRatio`. -/
lemma runtimeRatio_def {T : ℕ} (tComp tQuasar : Fin T → ℝ) :
    runtimeRatio tComp tQuasar =
      ProbabilityTheory.sampleMean tComp / ProbabilityTheory.sampleMean tQuasar := rfl

/-- Overall computational efficiency ratio across `K` scenarios, aggregated via the geometric
mean of scenario runtime ratios. -/
noncomputable def overallRuntimeRatio {K : ℕ} (R : Fin K → ℝ) : ℝ :=
  geomMean R

/-- Unfolding lemma for `overallRuntimeRatio`. -/
lemma overallRuntimeRatio_def {K : ℕ} (R : Fin K → ℝ) :
    overallRuntimeRatio R = geomMean R := rfl

/-- For `0 < T`, the ratio of arithmetic mean run times equals the ratio of total run times. -/
theorem runtimeRatio_eq_sum_div_sum {T : ℕ} (hT : 0 < T) (tComp tQuasar : Fin T → ℝ) :
    runtimeRatio tComp tQuasar = (∑ i, tComp i) / (∑ i, tQuasar i) := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [runtimeRatio_def, ProbabilityTheory.sampleMean_apply, ProbabilityTheory.sampleMean_apply,
    Fintype.card_fin]
  exact div_div_div_cancel_right₀ hTne _ _

/-- Strict positivity preservation for `runtimeRatio`. -/
theorem runtimeRatio_pos {T : ℕ} (hT : 0 < T) {tComp tQuasar : Fin T → ℝ}
    (hc : ∀ i, 0 < tComp i) (hq : ∀ i, 0 < tQuasar i) :
    0 < runtimeRatio tComp tQuasar := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  rw [runtimeRatio_def]
  exact div_pos (ProbabilityTheory.sampleMean_pos_of_forall_pos hc)
    (ProbabilityTheory.sampleMean_pos_of_forall_pos hq)

/-- Swapping competitor and reference run times inverts `runtimeRatio` on positive run times with
`0 < T`. -/
theorem runtimeRatio_swap {T : ℕ} (hT : 0 < T) {tComp tQuasar : Fin T → ℝ}
    (hc : ∀ i, 0 < tComp i) (hq : ∀ i, 0 < tQuasar i) :
    runtimeRatio tQuasar tComp = (runtimeRatio tComp tQuasar)⁻¹ := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hcPos : 0 < ProbabilityTheory.sampleMean tComp :=
    ProbabilityTheory.sampleMean_pos_of_forall_pos hc
  have hqPos : 0 < ProbabilityTheory.sampleMean tQuasar :=
    ProbabilityTheory.sampleMean_pos_of_forall_pos hq
  rw [runtimeRatio_def, runtimeRatio_def]
  field_simp [hcPos.ne', hqPos.ne']

/-- Transitivity of `runtimeRatio` across a strictly positive intermediate runtime tuple `tB`. -/
theorem runtimeRatio_trans {T : ℕ} (hT : 0 < T) {tC tB tA : Fin T → ℝ}
    (hb : ∀ i, 0 < tB i) :
    runtimeRatio tC tA = runtimeRatio tC tB * runtimeRatio tB tA := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hpos : 0 < ProbabilityTheory.sampleMean tB :=
    ProbabilityTheory.sampleMean_pos_of_forall_pos hb
  rw [runtimeRatio_def, runtimeRatio_def, runtimeRatio_def, div_mul_div_cancel₀ hpos.ne']

/-- Arithmetic and geometric aggregation of scenario runtime ratios differ in general: on
`![1, 4]`, the arithmetic mean is `5 / 2` whereas `overallRuntimeRatio` is `2`. -/
theorem exists_sampleMean_ratio_ne_geomMean_ratio :
    ∃ R : Fin 2 → ℝ, (∀ k, 0 < R k) ∧
      ProbabilityTheory.sampleMean R ≠ overallRuntimeRatio R := by
  let R : Fin 2 → ℝ := ![1, 4]
  have hpos : ∀ k, 0 < R k := by
    intro k
    fin_cases k <;> norm_num [R]
  have hmean : ProbabilityTheory.sampleMean R = 5 / 2 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [R]
  have hgeom : overallRuntimeRatio R = 2 := by
    rw [overallRuntimeRatio_def, geomMean_def, Fin.prod_univ_two]
    norm_num [R]
  refine ⟨R, hpos, ?_⟩
  rw [hmean, hgeom]
  norm_num

end RuntimeRatios

section WilcoxonSignedRank

/-- Indices with nonzero paired differences `d i ≠ 0` retained in the Wilcoxon signed-rank test. -/
noncomputable def wilcoxonSupport {T : ℕ} (d : Fin T → ℝ) : Finset (Fin T) :=
  Finset.univ.filter fun i ↦ d i ≠ 0

/-- Unfolding lemma for `wilcoxonSupport`. -/
lemma wilcoxonSupport_def {T : ℕ} (d : Fin T → ℝ) :
    wilcoxonSupport d = Finset.univ.filter fun i ↦ d i ≠ 0 := rfl

/-- Membership characterization for `wilcoxonSupport`. -/
@[simp, grind =]
lemma mem_wilcoxonSupport {T : ℕ} (d : Fin T → ℝ) (i : Fin T) :
    i ∈ wilcoxonSupport d ↔ d i ≠ 0 := by
  simp [wilcoxonSupport_def]

/-- Tie-averaged rank of `|d i|` among nonzero differences `wilcoxonSupport d`. -/
noncomputable def wilcoxonAbsRank {T : ℕ} (d : Fin T → ℝ) (i : Fin T) : ℝ :=
  1 + (((wilcoxonSupport d).filter fun j ↦ |d j| < |d i|).card : ℝ) +
    ((((wilcoxonSupport d).filter fun j ↦ |d j| = |d i|).card : ℝ) - 1) / 2

/-- Unfolding lemma for `wilcoxonAbsRank`. -/
lemma wilcoxonAbsRank_def {T : ℕ} (d : Fin T → ℝ) (i : Fin T) :
    wilcoxonAbsRank d i =
      1 + (((wilcoxonSupport d).filter fun j ↦ |d j| < |d i|).card : ℝ) +
        ((((wilcoxonSupport d).filter fun j ↦ |d j| = |d i|).card : ℝ) - 1) / 2 :=
  rfl

/-- Positive signed-rank sum `W⁺` over indices where `x k - y k > 0`. -/
noncomputable def wilcoxonWPlus {T : ℕ} (x y : Fin T → ℝ) : ℝ :=
  ∑ i ∈ (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ 0 < x k - y k),
    wilcoxonAbsRank (fun k ↦ x k - y k) i

/-- Unfolding lemma for `wilcoxonWPlus`. -/
lemma wilcoxonWPlus_def {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonWPlus x y =
      ∑ i ∈ (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ 0 < x k - y k),
        wilcoxonAbsRank (fun k ↦ x k - y k) i :=
  rfl

/-- Negative signed-rank sum `W⁻` over indices where `x k - y k < 0`. -/
noncomputable def wilcoxonWMinus {T : ℕ} (x y : Fin T → ℝ) : ℝ :=
  ∑ i ∈ (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ x k - y k < 0),
    wilcoxonAbsRank (fun k ↦ x k - y k) i

/-- Unfolding lemma for `wilcoxonWMinus`. -/
lemma wilcoxonWMinus_def {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonWMinus x y =
      ∑ i ∈ (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ x k - y k < 0),
        wilcoxonAbsRank (fun k ↦ x k - y k) i :=
  rfl

/-- Two-sided paired Wilcoxon signed-rank test statistic `W = min W⁺ W⁻`. -/
noncomputable def wilcoxonStat {T : ℕ} (x y : Fin T → ℝ) : ℝ :=
  min (wilcoxonWPlus x y) (wilcoxonWMinus x y)

/-- Unfolding lemma for `wilcoxonStat`. -/
lemma wilcoxonStat_def {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonStat x y = min (wilcoxonWPlus x y) (wilcoxonWMinus x y) := rfl

/-- Nonnegativity of `wilcoxonAbsRank` for every index. -/
lemma wilcoxonAbsRank_nonneg {T : ℕ} (d : Fin T → ℝ) (i : Fin T) :
    0 ≤ wilcoxonAbsRank d i := by
  rw [wilcoxonAbsRank_def]
  have h₁ : (0 : ℝ) ≤ (((wilcoxonSupport d).filter fun j ↦ |d j| < |d i|).card : ℝ) :=
    Nat.cast_nonneg _
  have h₂ : (0 : ℝ) ≤ (((wilcoxonSupport d).filter fun j ↦ |d j| = |d i|).card : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- On `wilcoxonSupport d`, every absolute rank is at least `1`. -/
lemma one_le_wilcoxonAbsRank_of_mem {T : ℕ} {d : Fin T → ℝ} {i : Fin T}
    (hi : i ∈ wilcoxonSupport d) : 1 ≤ wilcoxonAbsRank d i := by
  have hcard : 1 ≤ ((wilcoxonSupport d).filter fun j ↦ |d j| = |d i|).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hpos : (1 : ℝ) ≤ (((wilcoxonSupport d).filter fun j ↦ |d j| = |d i|).card : ℝ) := by
    exact_mod_cast hcard
  have hlt : (0 : ℝ) ≤ (((wilcoxonSupport d).filter fun j ↦ |d j| < |d i|).card : ℝ) :=
    Nat.cast_nonneg _
  rw [wilcoxonAbsRank_def]
  linarith

/-- Nonnegativity of `wilcoxonWPlus`. -/
theorem wilcoxonWPlus_nonneg {T : ℕ} (x y : Fin T → ℝ) : 0 ≤ wilcoxonWPlus x y :=
  Finset.sum_nonneg fun i _ ↦ wilcoxonAbsRank_nonneg _ i

/-- Nonnegativity of `wilcoxonWMinus`. -/
theorem wilcoxonWMinus_nonneg {T : ℕ} (x y : Fin T → ℝ) : 0 ≤ wilcoxonWMinus x y :=
  Finset.sum_nonneg fun i _ ↦ wilcoxonAbsRank_nonneg _ i

/-- Nonnegativity of `wilcoxonStat`. -/
theorem wilcoxonStat_nonneg {T : ℕ} (x y : Fin T → ℝ) : 0 ≤ wilcoxonStat x y :=
  le_min (wilcoxonWPlus_nonneg x y) (wilcoxonWMinus_nonneg x y)

/-- Conservation of total Wilcoxon signed ranks: `W⁺ + W⁻ = m * (m + 1) / 2`, where `m` is the
number of nonzero paired differences. -/
theorem wilcoxonWPlus_add_wilcoxonWMinus {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonWPlus x y + wilcoxonWMinus x y =
      ((wilcoxonSupport (fun k ↦ x k - y k)).card : ℝ) *
        (((wilcoxonSupport (fun k ↦ x k - y k)).card : ℝ) + 1) / 2 := by
  let d : Fin T → ℝ := fun k ↦ x k - y k
  let s := wilcoxonSupport d
  let sPos := s.filter fun k ↦ 0 < d k
  let sNeg := s.filter fun k ↦ d k < 0
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro k hkPos hkNeg
    simp only [sPos, sNeg, Finset.mem_filter] at hkPos hkNeg
    linarith [hkPos.2, hkNeg.2]
  have hunion : sPos ∪ sNeg = s := by
    ext k
    simp only [sPos, sNeg, s, Finset.mem_union, Finset.mem_filter, mem_wilcoxonSupport]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact Or.inr ⟨hk, hlt⟩
      · exact Or.inl ⟨hk, hgt⟩
  have hsum : wilcoxonWPlus x y + wilcoxonWMinus x y = ∑ i ∈ s, wilcoxonAbsRank d i := by
    rw [wilcoxonWPlus_def, wilcoxonWMinus_def]
    change (∑ i ∈ sPos, wilcoxonAbsRank d i) + (∑ i ∈ sNeg, wilcoxonAbsRank d i) =
      ∑ i ∈ s, wilcoxonAbsRank d i
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsum]
  simpa [wilcoxonAbsRank_def, s] using sum_finset_avgRank s (fun k ↦ |d k|)

/-- Upper bound `W ≤ m * (m + 1) / 4` on the two-sided Wilcoxon statistic. -/
theorem wilcoxonStat_le {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonStat x y ≤
      ((wilcoxonSupport (fun k ↦ x k - y k)).card : ℝ) *
        (((wilcoxonSupport (fun k ↦ x k - y k)).card : ℝ) + 1) / 4 := by
  have hadd := wilcoxonWPlus_add_wilcoxonWMinus x y
  have h1 : wilcoxonStat x y ≤ wilcoxonWPlus x y := min_le_left _ _
  have h2 : wilcoxonStat x y ≤ wilcoxonWMinus x y := min_le_right _ _
  linarith

private lemma wilcoxonSupport_swap {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonSupport (fun k ↦ y k - x k) = wilcoxonSupport (fun k ↦ x k - y k) := by
  ext k
  simp [mem_wilcoxonSupport, sub_ne_zero, ne_comm]

private lemma wilcoxonAbsRank_swap {T : ℕ} (x y : Fin T → ℝ) (i : Fin T) :
    wilcoxonAbsRank (fun k ↦ y k - x k) i = wilcoxonAbsRank (fun k ↦ x k - y k) i := by
  simp only [wilcoxonAbsRank_def, wilcoxonSupport_swap, abs_sub_comm]

/-- Swapping `x` and `y` exchanges `wilcoxonWPlus` and `wilcoxonWMinus`. -/
@[simp, grind =]
theorem wilcoxonWPlus_swap {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonWPlus y x = wilcoxonWMinus x y := by
  rw [wilcoxonWPlus_def, wilcoxonWMinus_def]
  have hfilt :
      (wilcoxonSupport (fun k ↦ y k - x k)).filter (fun k ↦ 0 < y k - x k) =
        (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ x k - y k < 0) := by
    ext k
    simp only [Finset.mem_filter, wilcoxonSupport_swap, sub_pos, sub_neg]
  rw [hfilt]
  exact Finset.sum_congr rfl fun i _ ↦ wilcoxonAbsRank_swap x y i

/-- Swapping `x` and `y` exchanges `wilcoxonWMinus` and `wilcoxonWPlus`. -/
theorem wilcoxonWMinus_swap {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonWMinus y x = wilcoxonWPlus x y :=
  (wilcoxonWPlus_swap y x).symm

/-- Symmetry of the two-sided Wilcoxon statistic `wilcoxonStat y x = wilcoxonStat x y`. -/
theorem wilcoxonStat_symm {T : ℕ} (x y : Fin T → ℝ) :
    wilcoxonStat y x = wilcoxonStat x y := by
  rw [wilcoxonStat_def, wilcoxonWPlus_swap x y, wilcoxonWMinus_swap x y, min_comm,
    ← wilcoxonStat_def]

/-- Positive scaling invariance of `wilcoxonWPlus`. -/
theorem wilcoxonWPlus_scale_pos {T : ℕ} {c : ℝ} (hc : 0 < c) (x y : Fin T → ℝ) :
    wilcoxonWPlus (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonWPlus x y := by
  have hsup : wilcoxonSupport (fun k ↦ c * x k - c * y k) =
      wilcoxonSupport (fun k ↦ x k - y k) := by
    ext k
    simp [mem_wilcoxonSupport, ← mul_sub, hc.ne']
  have hrank : ∀ i, wilcoxonAbsRank (fun k ↦ c * x k - c * y k) i =
      wilcoxonAbsRank (fun k ↦ x k - y k) i := by
    intro i
    rw [wilcoxonAbsRank_def, wilcoxonAbsRank_def, hsup]
    simp only [← mul_sub, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc,
      mul_right_inj' hc.ne']
  have hfilt :
      (wilcoxonSupport (fun k ↦ c * x k - c * y k)).filter (fun k ↦ 0 < c * x k - c * y k) =
        (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ 0 < x k - y k) := by
    rw [hsup]
    ext k
    simp only [Finset.mem_filter, ← mul_sub, mul_pos_iff_of_pos_left hc]
  rw [wilcoxonWPlus_def, hfilt, wilcoxonWPlus_def]
  exact Finset.sum_congr rfl fun i _ ↦ hrank i

/-- Positive scaling invariance of `wilcoxonWMinus`. -/
theorem wilcoxonWMinus_scale_pos {T : ℕ} {c : ℝ} (hc : 0 < c) (x y : Fin T → ℝ) :
    wilcoxonWMinus (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonWMinus x y := by
  rw [← wilcoxonWPlus_swap, wilcoxonWPlus_scale_pos hc, wilcoxonWPlus_swap]

/-- Positive scaling invariance of `wilcoxonStat`. -/
theorem wilcoxonStat_scale_pos {T : ℕ} {c : ℝ} (hc : 0 < c) (x y : Fin T → ℝ) :
    wilcoxonStat (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonStat x y := by
  rw [wilcoxonStat_def, wilcoxonWPlus_scale_pos hc, wilcoxonWMinus_scale_pos hc, ← wilcoxonStat_def]

/-- Positive scaling invariance of `wilcoxonWPlus`, `wilcoxonWMinus`, and `wilcoxonStat`. -/
theorem wilcoxon_scale_pos {T : ℕ} {c : ℝ} (hc : 0 < c) (x y : Fin T → ℝ) :
    wilcoxonWPlus (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonWPlus x y ∧
      wilcoxonWMinus (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonWMinus x y ∧
      wilcoxonStat (fun i ↦ c * x i) (fun i ↦ c * y i) = wilcoxonStat x y :=
  ⟨wilcoxonWPlus_scale_pos hc x y, wilcoxonWMinus_scale_pos hc x y,
    wilcoxonStat_scale_pos hc x y⟩

/-- When `y i < x i` holds for every trial `i`, `W⁺ = T * (T + 1) / 2`, `W⁻ = 0`, and `W = 0`. -/
theorem wilcoxon_of_forall_lt {T : ℕ} {x y : Fin T → ℝ} (h : ∀ i, y i < x i) :
    wilcoxonWPlus x y = (T : ℝ) * ((T : ℝ) + 1) / 2 ∧
      wilcoxonWMinus x y = 0 ∧ wilcoxonStat x y = 0 := by
  have hsup : wilcoxonSupport (fun k ↦ x k - y k) = Finset.univ := by
    ext k
    simp [mem_wilcoxonSupport, (sub_pos.mpr (h k)).ne']
  have hneg_empty :
      (wilcoxonSupport (fun k ↦ x k - y k)).filter (fun k ↦ x k - y k < 0) = ∅ := by
    ext k
    simp only [Finset.mem_filter, mem_wilcoxonSupport, Finset.notMem_empty, iff_false, not_and,
      not_lt]
    intro _
    exact (sub_pos.mpr (h k)).le
  have hminus : wilcoxonWMinus x y = 0 := by
    rw [wilcoxonWMinus_def, hneg_empty, Finset.sum_empty]
  have hplus : wilcoxonWPlus x y = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
    have hadd := wilcoxonWPlus_add_wilcoxonWMinus x y
    rw [hminus, add_zero, hsup, Finset.card_univ, Fintype.card_fin] at hadd
    exact hadd
  have hstat : wilcoxonStat x y = 0 := by
    rw [wilcoxonStat_def, hminus, min_eq_right (wilcoxonWPlus_nonneg x y)]
  exact ⟨hplus, hminus, hstat⟩

/-- Finite `Fin 4` witness with a zero difference and a magnitude tie (`x - y = ![2, -2, 5, 0]`),
yielding `W⁺ = 9 / 2`, `W⁻ = 3 / 2`, `W = 3 / 2`, and `W⁺ + W⁻ = 6`. -/
theorem exists_wilcoxon_tie_zero_witness :
    ∃ x y : Fin 4 → ℝ,
      (fun k ↦ x k - y k) = ![2, -2, 5, 0] ∧
      wilcoxonWPlus x y = 9 / 2 ∧ wilcoxonWMinus x y = 3 / 2 ∧
      wilcoxonStat x y = 3 / 2 ∧ wilcoxonWPlus x y + wilcoxonWMinus x y = 6 := by
  let x : Fin 4 → ℝ := ![3, 1, 5, 4]
  let y : Fin 4 → ℝ := ![1, 3, 0, 4]
  let d : Fin 4 → ℝ := fun k ↦ x k - y k
  have hd : d = ![2, -2, 5, 0] := by
    ext k
    fin_cases k <;> norm_num [d, x, y]
  have hsup : wilcoxonSupport d = {0, 1, 2} := by
    ext k
    fin_cases k <;> simp [mem_wilcoxonSupport, hd]
  have hr0 : wilcoxonAbsRank d 0 = 3 / 2 := by
    have hlt : (wilcoxonSupport d).filter (fun j ↦ |d j| < |d 0|) = ∅ := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd]
      norm_num
    have heq : (wilcoxonSupport d).filter (fun j ↦ |d j| = |d 0|) = {0, 1} := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd]
    rw [wilcoxonAbsRank_def, hlt, heq, Finset.card_empty, Finset.card_pair (by decide)]
    norm_num
  have hr1 : wilcoxonAbsRank d 1 = 3 / 2 := by
    have hlt : (wilcoxonSupport d).filter (fun j ↦ |d j| < |d 1|) = ∅ := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd]
      norm_num
    have heq : (wilcoxonSupport d).filter (fun j ↦ |d j| = |d 1|) = {0, 1} := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd]
    rw [wilcoxonAbsRank_def, hlt, heq, Finset.card_empty, Finset.card_pair (by decide)]
    norm_num
  have hr2 : wilcoxonAbsRank d 2 = 3 := by
    have hlt : (wilcoxonSupport d).filter (fun j ↦ |d j| < |d 2|) = {0, 1} := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd] <;> norm_num
    have heq : (wilcoxonSupport d).filter (fun j ↦ |d j| = |d 2|) = {2} := by
      ext j
      rw [hsup]
      fin_cases j <;> simp [hd]
    rw [wilcoxonAbsRank_def, hlt, heq, Finset.card_pair (by decide), Finset.card_singleton]
    norm_num
  have hpos_filt : (wilcoxonSupport d).filter (fun k ↦ 0 < d k) = {0, 2} := by
    ext k
    rw [hsup]
    fin_cases k <;> simp [hd]
  have hneg_filt : (wilcoxonSupport d).filter (fun k ↦ d k < 0) = {1} := by
    ext k
    rw [hsup]
    fin_cases k <;> simp [hd]
  have hwplus : wilcoxonWPlus x y = 9 / 2 := by
    rw [wilcoxonWPlus_def]
    change ∑ i ∈ (wilcoxonSupport d).filter (fun k ↦ 0 < d k), wilcoxonAbsRank d i = 9 / 2
    rw [hpos_filt, Finset.sum_pair (by decide), hr0, hr2]
    norm_num
  have hwminus : wilcoxonWMinus x y = 3 / 2 := by
    rw [wilcoxonWMinus_def]
    change ∑ i ∈ (wilcoxonSupport d).filter (fun k ↦ d k < 0), wilcoxonAbsRank d i = 3 / 2
    rw [hneg_filt, Finset.sum_singleton, hr1]
  have hwstat : wilcoxonStat x y = 3 / 2 := by
    rw [wilcoxonStat_def, hwplus, hwminus]
    norm_num
  refine ⟨x, y, hd, hwplus, hwminus, hwstat, ?_⟩
  rw [hwplus, hwminus]
  norm_num

end WilcoxonSignedRank

end Papers.arxiv_2511_13843
