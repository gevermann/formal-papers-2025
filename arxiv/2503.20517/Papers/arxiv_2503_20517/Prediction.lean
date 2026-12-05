module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshi Cui, Kunting Qi, Byran Smucker, and
   Durai Sundarmoorthi, "A Multi-Objective Capacity-Constrained Optimization of Corn Planting
   Scheduling", arXiv:2503.20517 (v1), https://arxiv.org/abs/2503.20517v1. Original paper copyright
   (c) 2025 Mingshi Cui, Kunting Qi, Byran Smucker, and Durai Sundarmoorthi, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Statistics.Nonparametric.HigherMoments

import PaperLib.Statistics.Nonparametric.SampleMedian

/-!
# Daily Growing Degree Unit Prediction Models, Error Variance Law, and Holdout Dominance

This module formalizes the daily Growing Degree Unit (GDU) prediction methodology, error
evaluation metrics, variance decomposition, and holdout model comparison for corn planting
scheduling (`arXiv:2503.20517v1`, Section 3.1):

- **Historical day-of-year simple averaging and two-year non-leap periodic extension**:
  `Papers.arxiv_2503_20517.simpleAvgPredict` averages historical GDUs across years for each of the
  365 non-leap calendar days, preserving constants, nonnegativity, and two-sided interval bounds,
  while `Papers.arxiv_2503_20517.twoYearPeriodicGDU` extends a 365-day forecast periodically across
  a 730-day two-year horizon so corresponding calendar days in both forecast years receive the same
  predicted daily GDU.
- **Mean squared error and unique in-sample optimality of simple averaging**:
  `Papers.arxiv_2503_20517.meanSqError` is the squared root mean square error on a finite index
  type. For any nonempty finite historical year index `Y` and calendar day `d : Fin 365`, the
  in-sample MSE of a constant day-`d` forecast `c` decomposes into historical variance plus squared
  bias (`meanSqError_const_eq_sampleVariance_add_sq`), making `simpleAvgPredict g d` the unique
  global minimizer of historical squared error (`isMinOn_meanSqError_const_iff`).
- **Lagged-year sequence extraction and imputed two-stage rollout**:
  `Papers.arxiv_2503_20517.laggedInputSeq` and `Papers.arxiv_2503_20517.laggedSample` extract
  same-calendar-day `l`-year historical input tuples paired with target year `y`, yielding
  `365 × 3 = 1,095` training samples across three target years (`card_threeYearTrainingGrid`) and
  reproducing the exact lag-8 (`y ∈ {2017, 2018, 2019}`) and imputed lag-9 (`2020` imputed via
  `Papers.arxiv_2503_20517.imputedYearSeries` for `2021` forecasting) index windows.
- **Exact MAE/MSE variance law and sharp `Fin K` realizability**:
  `meanSqError uHat u - meanAbsError uHat u ^ 2` equals the population-normalized sample variance
  of the pointwise absolute errors `|uHat i - u i|` (`meanSqError_sub_meanAbsError_sq`), and on
  `Fin K → ℝ` (`2 ≤ K`, `0 ≤ mae`), a pair `(mae, mse)` is simultaneously realized by some forecast
  profile `uHat` against `u` if and only if `mae ^ 2 ≤ mse ∧ mse ≤ K * mae ^ 2`
  (`exists_profile_meanAbsError_and_meanSqError_iff`).
- **Holdout evaluation realizability and Pareto dominance**:
  `Papers.arxiv_2503_20517.PredModel`, `Papers.arxiv_2503_20517.table2Site0Metrics`, and
  `Papers.arxiv_2503_20517.table2Site1Metrics` encode the 2019 holdout `(MAE, MSE)` evaluation
  pairs at Site 0 and Site 1. Every reported pair is realizable on `Fin 365 → ℝ` with strictly
  positive absolute-error variance, and the two-layer 80-epoch LSTM (`PredModel.lstm2_80`) strongly
  dominates both `PredModel.lstm3_80` and `PredModel.simpleAvg` (hence is the unique Pareto-optimal
  and weakly Pareto-optimal model) at both Site 0 and Site 1.

## Main declarations

- `Papers.arxiv_2503_20517.simpleAvgPredict`, `Papers.arxiv_2503_20517.simpleAvgPredict_bounds`,
  `Papers.arxiv_2503_20517.twoYearPeriodicGDU`,
  `Papers.arxiv_2503_20517.twoYearPeriodicGDU_first_year`,
  `Papers.arxiv_2503_20517.twoYearPeriodicGDU_shift_year`.
- `Papers.arxiv_2503_20517.meanSqError`,
  `Papers.arxiv_2503_20517.meanSqError_const_eq_sampleVariance_add_sq`,
  `Papers.arxiv_2503_20517.isMinOn_meanSqError_simpleAvgPredict`,
  `Papers.arxiv_2503_20517.isMinOn_meanSqError_const_iff`.
- `Papers.arxiv_2503_20517.laggedInputSeq`, `Papers.arxiv_2503_20517.laggedSample`,
  `Papers.arxiv_2503_20517.card_threeYearTrainingGrid`,
  `Papers.arxiv_2503_20517.imputedYearSeries`,
  `Papers.arxiv_2503_20517.laggedInputSeq_imputed_2021_last`,
  `Papers.arxiv_2503_20517.laggedInputSeq_imputed_2021_historical`.
- `Papers.arxiv_2503_20517.meanSqError_sub_meanAbsError_sq`,
  `Papers.arxiv_2503_20517.meanAbsError_sq_le_meanSqError`,
  `Papers.arxiv_2503_20517.meanAbsError_sq_lt_meanSqError_iff`,
  `Papers.arxiv_2503_20517.exists_profile_meanAbsError_and_meanSqError_iff`.
- `Papers.arxiv_2503_20517.PredModel`, `Papers.arxiv_2503_20517.table2Site0Metrics`,
  `Papers.arxiv_2503_20517.table2Site1Metrics`,
  `Papers.arxiv_2503_20517.exists_profile_table2Site0Metrics`,
  `Papers.arxiv_2503_20517.exists_profile_table2Site1Metrics`,
  `Papers.arxiv_2503_20517.stronglyDominates_table2Site0_lstm3_80`,
  `Papers.arxiv_2503_20517.stronglyDominates_table2Site0_simpleAvg`,
  `Papers.arxiv_2503_20517.stronglyDominates_table2Site1_lstm3_80`,
  `Papers.arxiv_2503_20517.stronglyDominates_table2Site1_simpleAvg`,
  `Papers.arxiv_2503_20517.isWeaklyEfficient_table2Site0_iff`,
  `Papers.arxiv_2503_20517.isWeaklyEfficient_table2Site1_iff`.

## Source correspondence

Anchored to `article.tex` (`arXiv:2503.20517v1`):

- Section 3.1 (`\label{sec:predict}`), Section 3.1.1 (`Simple Averaging Model`, lines 257–260):
  `simpleAvgPredict`, `simpleAvgPredict_def`, `simpleAvgPredict_apply`, `simpleAvgPredict_const`,
  `simpleAvgPredict_nonneg`, `simpleAvgPredict_bounds`, `twoYearPeriodicGDU`,
  `twoYearPeriodicGDU_def`, `twoYearPeriodicGDU_apply`, `twoYearPeriodicGDU_first_year`,
  `twoYearPeriodicGDU_shift_year`, `meanSqError`, `meanSqError_def`, `meanSqError_eq_sum_div`,
  `meanSqError_nonneg`, `meanSqError_self`, `meanSqError_comm`, `meanSqError_eq_zero_iff`,
  `meanSqError_const_eq_sampleVariance_add_sq`, `meanSqError_simpleAvgPredict`,
  `isMinOn_meanSqError_simpleAvgPredict`, `meanSqError_simpleAvgPredict_lt_of_ne`,
  `isMinOn_meanSqError_const_iff`.
- Section 3.1.2 (`Long Short-Term Memory Model`, lines 261–267) and Section 3.1.3 (`Predictive
  Model Results`, line 270): `laggedInputSeq`, `laggedInputSeq_def`, `laggedInputSeq_apply`,
  `laggedInputSeq_zero`, `laggedInputSeq_last`, `laggedSample`, `laggedSample_def`,
  `laggedSample_apply`, `card_threeYearTrainingGrid`, `laggedInputSeq_2019_first`,
  `laggedInputSeq_2019_last`, `laggedSample_2019_endpoints`, `laggedInputSeq_2017_first`,
  `imputedYearSeries`, `imputedYearSeries_def`, `imputedYearSeries_same`,
  `imputedYearSeries_of_ne`, `laggedInputSeq_imputed_2021_last`,
  `laggedInputSeq_imputed_2021_historical`, `laggedInputSeq_imputed_2018_first`,
  `laggedSample_imputed_2020`.
- Section 3.1.3 (`Predictive Model Results`, line 270) and Table 2
  (`\label{table::lstmParam_site0}`, lines 273–281): `meanSqError_sub_meanAbsError_sq`,
  `meanAbsError_sq_le_meanSqError`, `meanAbsError_sq_eq_meanSqError_iff`,
  `meanAbsError_sq_lt_meanSqError_iff`, `exists_profile_meanAbsError_and_meanSqError_iff`,
  `PredModel`, `instFintypePredModel`, `card_predModel`, `table2Site0Metrics`,
  `table2Site1Metrics`, `table2Site0Metrics_sq_lt`, `table2Site1Metrics_sq_lt`,
  `exists_profile_table2Site0Metrics`, `exists_profile_table2Site1Metrics`,
  `stronglyDominates_table2Site0_lstm3_80`, `stronglyDominates_table2Site0_simpleAvg`,
  `stronglyDominates_table2Site1_lstm3_80`, `stronglyDominates_table2Site1_simpleAvg`,
  `isEfficient_table2Site0_lstm2_80`, `isEfficient_table2Site1_lstm2_80`,
  `isWeaklyEfficient_table2Site0_iff`, `isWeaklyEfficient_table2Site1_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2503_20517

/-! ### Simple Averaging Predictor and Two-Year Non-Leap Periodic Extension -/

section SimpleAveraging

/-- Historical day-of-year simple averaging predictor: given historical daily GDU observations
`g y d` indexed by years `y : Y` and non-leap calendar day `d : Fin 365`, predicts the empirical
mean across `Y` on day `d`. Over an empty year set (`IsEmpty Y`), real division totalizes the
sample mean to `0`. -/
noncomputable def simpleAvgPredict {Y : Type*} [Fintype Y] (g : Y → Fin 365 → ℝ)
    (d : Fin 365) : ℝ :=
  ProbabilityTheory.sampleMean (fun y ↦ g y d)

/-- Definitional expansion of `simpleAvgPredict` in terms of `ProbabilityTheory.sampleMean`. -/
theorem simpleAvgPredict_def {Y : Type*} [Fintype Y] (g : Y → Fin 365 → ℝ) (d : Fin 365) :
    simpleAvgPredict g d = ProbabilityTheory.sampleMean (fun y ↦ g y d) :=
  rfl

@[simp, grind =]
theorem simpleAvgPredict_apply {Y : Type*} [Fintype Y] (g : Y → Fin 365 → ℝ) (d : Fin 365) :
    simpleAvgPredict g d = (∑ y : Y, g y d) / (Fintype.card Y : ℝ) := by
  rw [simpleAvgPredict_def, ProbabilityTheory.sampleMean_apply]

/-- Over a nonempty historical year set `Y`, `simpleAvgPredict` reproduces constant daily GDU
profiles. -/
theorem simpleAvgPredict_const {Y : Type*} [Fintype Y] [Nonempty Y] (c : ℝ) (d : Fin 365) :
    simpleAvgPredict (fun (_ : Y) (_ : Fin 365) ↦ c) d = c := by
  rw [simpleAvgPredict_def]
  exact ProbabilityTheory.sampleMean_const c

/-- Nonnegativity preservation of `simpleAvgPredict` when historical GDUs on day `d` are
nonnegative. -/
theorem simpleAvgPredict_nonneg {Y : Type*} [Fintype Y] {g : Y → Fin 365 → ℝ} {d : Fin 365}
    (hg : ∀ y, 0 ≤ g y d) : 0 ≤ simpleAvgPredict g d := by
  rw [simpleAvgPredict_def]
  exact ProbabilityTheory.sampleMean_nonneg_of_forall_nonneg hg

/-- Two-sided interval bracketing for `simpleAvgPredict` over a nonempty historical year set `Y`:
if every year's GDU on day `d` lies in `[lo, hi]`, then `simpleAvgPredict g d` lies in `[lo, hi]`.
-/
theorem simpleAvgPredict_bounds {Y : Type*} [Fintype Y] [Nonempty Y] {g : Y → Fin 365 → ℝ}
    {d : Fin 365} {lo hi : ℝ} (h : ∀ y, lo ≤ g y d ∧ g y d ≤ hi) :
    lo ≤ simpleAvgPredict g d ∧ simpleAvgPredict g d ≤ hi := by
  rw [simpleAvgPredict_def]
  exact ⟨ProbabilityTheory.le_sampleMean_of_forall_le fun y ↦ (h y).1,
    ProbabilityTheory.sampleMean_le_of_forall_le fun y ↦ (h y).2⟩

/-- Two-year non-leap periodic extension of a 365-day daily GDU forecast `pred` across a 730-day
horizon, assigning day `t : Fin 730` the single-year forecast at calendar day `t mod 365`. -/
def twoYearPeriodicGDU (pred : Fin 365 → ℝ) (t : Fin 730) : ℝ :=
  pred ⟨t.1 % 365, Nat.mod_lt _ (by decide)⟩

/-- Definitional expansion of `twoYearPeriodicGDU`. -/
theorem twoYearPeriodicGDU_def (pred : Fin 365 → ℝ) (t : Fin 730) :
    twoYearPeriodicGDU pred t = pred ⟨t.1 % 365, Nat.mod_lt _ (by decide)⟩ :=
  rfl

@[simp, grind =]
theorem twoYearPeriodicGDU_apply (pred : Fin 365 → ℝ) (t : Fin 730) :
    twoYearPeriodicGDU pred t = pred ⟨t.1 % 365, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- On the first 365 days (`t.1 < 365`), `twoYearPeriodicGDU pred t` agrees directly with
`pred ⟨t.1, ht⟩`. -/
theorem twoYearPeriodicGDU_first_year (pred : Fin 365 → ℝ) {t : Fin 730} (ht : t.1 < 365) :
    twoYearPeriodicGDU pred t = pred ⟨t.1, ht⟩ := by
  rw [twoYearPeriodicGDU_apply]
  congr 1
  ext
  exact Nat.mod_eq_of_lt ht

/-- Shifting by one 365-day non-leap year preserves `twoYearPeriodicGDU`: every calendar day `t`
shares the exact same predicted daily GDU in year 1 (`t.1`) and year 2 (`t.1 + 365`). -/
theorem twoYearPeriodicGDU_shift_year (pred : Fin 365 → ℝ) (t : Fin 365) :
    twoYearPeriodicGDU pred ⟨t.1 + 365, by omega⟩ =
      twoYearPeriodicGDU pred ⟨t.1, by omega⟩ := by
  simp only [twoYearPeriodicGDU_apply, Nat.add_mod_right]

end SimpleAveraging

/-! ### Mean Squared Error and Unique In-Sample MSE Optimality of Simple Averaging -/

section MeanSqError

/-- Mean squared error `(∑ i, (uHat i - u i) ^ 2) / |ι|` between two real-valued profiles on a
finite grid, defined as the square of `NumericalAnalysis.rootMeanSquareError`. On an empty grid
(`IsEmpty ι`), real division totalizes this quantity to `0`. -/
noncomputable def meanSqError {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError uHat u ^ 2

/-- Definitional expansion of `meanSqError` as squared RMSE. -/
theorem meanSqError_def {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    meanSqError uHat u = NumericalAnalysis.rootMeanSquareError uHat u ^ 2 :=
  rfl

/-- Explicit finite-sum formula `(∑ i, (uHat i - u i) ^ 2) / |ι|` for `meanSqError`. -/
theorem meanSqError_eq_sum_div {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    meanSqError uHat u = (∑ i : ι, (uHat i - u i) ^ 2) / (Fintype.card ι : ℝ) :=
  NumericalAnalysis.rootMeanSquareError_sq uHat u

/-- `meanSqError` is always nonnegative. -/
theorem meanSqError_nonneg {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    0 ≤ meanSqError uHat u :=
  sq_nonneg _

/-- Reflexivity: `meanSqError` of a profile with itself vanishes. -/
@[simp, grind =]
theorem meanSqError_self {ι : Type*} [Fintype ι] (u : ι → ℝ) : meanSqError u u = 0 := by
  rw [meanSqError_def, NumericalAnalysis.rootMeanSquareError_self, zero_pow two_ne_zero]

/-- Symmetry of `meanSqError`. -/
theorem meanSqError_comm {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    meanSqError uHat u = meanSqError u uHat := by
  rw [meanSqError_def, meanSqError_def, NumericalAnalysis.rootMeanSquareError_comm]

/-- Definiteness of `meanSqError`: it vanishes if and only if the two profiles coincide. -/
theorem meanSqError_eq_zero_iff {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    meanSqError uHat u = 0 ↔ uHat = u := by
  rw [meanSqError_def, sq_eq_zero_iff, NumericalAnalysis.rootMeanSquareError_eq_zero_iff]

/-- Bias–variance decomposition of `meanSqError` against any constant profile `c` on a nonempty
finite sample `x : ι → ℝ`. -/
private lemma meanSqError_const_left {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) (x : ι → ℝ) :
    meanSqError (fun _ : ι ↦ c) x =
      ProbabilityTheory.sampleVariance x + (ProbabilityTheory.sampleMean x - c) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpt : ∀ i : ι, (c - x i) ^ 2 =
      ProbabilityTheory.centerVec x i ^ 2 +
        2 * (ProbabilityTheory.sampleMean x - c) * ProbabilityTheory.centerVec x i +
        (ProbabilityTheory.sampleMean x - c) ^ 2 := by
    intro i
    rw [ProbabilityTheory.centerVec_apply]
    ring
  rw [meanSqError_eq_sum_div, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ProbabilityTheory.sum_centerVec,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hcard]

/-- Exact bias–variance decomposition of historical day-`d` squared error for any constant forecast
`c` over a nonempty historical year set `Y`: the in-sample MSE equals the historical variance on
day `d` plus `(simpleAvgPredict g d - c) ^ 2`. -/
theorem meanSqError_const_eq_sampleVariance_add_sq {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Fin 365 → ℝ) (d : Fin 365) (c : ℝ) :
    meanSqError (fun _ : Y ↦ c) (fun y ↦ g y d) =
      ProbabilityTheory.sampleVariance (fun y ↦ g y d) + (simpleAvgPredict g d - c) ^ 2 := by
  rw [simpleAvgPredict_def]
  exact meanSqError_const_left c (fun y ↦ g y d)

/-- The in-sample historical MSE achieved by `simpleAvgPredict g d` equals the historical variance
of day-`d` GDUs. -/
theorem meanSqError_simpleAvgPredict {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Fin 365 → ℝ) (d : Fin 365) :
    meanSqError (fun _ : Y ↦ simpleAvgPredict g d) (fun y ↦ g y d) =
      ProbabilityTheory.sampleVariance (fun y ↦ g y d) := by
  rw [meanSqError_const_eq_sampleVariance_add_sq, sub_self, zero_pow two_ne_zero, add_zero]

/-- `simpleAvgPredict g d` globally minimizes the historical day-`d` mean squared error over all
constant forecasts `c : ℝ`. -/
theorem isMinOn_meanSqError_simpleAvgPredict {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Fin 365 → ℝ) (d : Fin 365) :
    IsMinOn (fun c : ℝ ↦ meanSqError (fun _ : Y ↦ c) (fun y ↦ g y d)) Set.univ
      (simpleAvgPredict g d) := by
  rw [isMinOn_iff]
  intro c _
  rw [meanSqError_simpleAvgPredict, meanSqError_const_eq_sampleVariance_add_sq]
  linarith [sq_nonneg (simpleAvgPredict g d - c)]

/-- Strict global optimality of `simpleAvgPredict g d`: every constant `c ≠ simpleAvgPredict g d`
incurs strictly larger historical day-`d` mean squared error. -/
theorem meanSqError_simpleAvgPredict_lt_of_ne {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Fin 365 → ℝ) (d : Fin 365) {c : ℝ} (hc : c ≠ simpleAvgPredict g d) :
    meanSqError (fun _ : Y ↦ simpleAvgPredict g d) (fun y ↦ g y d) <
      meanSqError (fun _ : Y ↦ c) (fun y ↦ g y d) := by
  rw [meanSqError_simpleAvgPredict, meanSqError_const_eq_sampleVariance_add_sq]
  have hpos : 0 < (simpleAvgPredict g d - c) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm)
  linarith

/-- Unique global MSE optimality of simple averaging: a constant `c : ℝ` minimizes historical
day-`d` squared error across `Y` if and only if `c = simpleAvgPredict g d`. -/
theorem isMinOn_meanSqError_const_iff {Y : Type*} [Fintype Y] [Nonempty Y]
    (g : Y → Fin 365 → ℝ) (d : Fin 365) {c : ℝ} :
    IsMinOn (fun x : ℝ ↦ meanSqError (fun _ : Y ↦ x) (fun y ↦ g y d)) Set.univ c ↔
      c = simpleAvgPredict g d := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_meanSqError_simpleAvgPredict g d⟩
  by_contra hne
  exact not_lt_of_ge (hmin (Set.mem_univ (simpleAvgPredict g d)))
    (meanSqError_simpleAvgPredict_lt_of_ne g d hne)

end MeanSqError

/-! ### Lagged-Year Sequence Extraction and Imputed Two-Stage Rollout -/

section LaggedSequences

/-- Chronological `l`-year lagged GDU input sequence `(g (y - l) d, ..., g (y - 1) d)` for calendar
day `d : Fin 365` prior to target year `y : ℕ`. When `l ≤ y`, index `k : Fin l` accesses historical
year `y - l + k.1`; for `y < l`, natural-number subtraction clamps `y - l` to `0`. -/
def laggedInputSeq (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) : Fin l → ℝ :=
  fun k ↦ g (y - l + k.1) d

/-- Definitional expansion of `laggedInputSeq`. -/
theorem laggedInputSeq_def (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) :
    laggedInputSeq g l y d = fun k ↦ g (y - l + k.1) d :=
  rfl

@[simp, grind =]
theorem laggedInputSeq_apply (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) (k : Fin l) :
    laggedInputSeq g l y d k = g (y - l + k.1) d :=
  rfl

/-- First coordinate (`k = 0`) of `laggedInputSeq` for positive lag `0 < l`, accessing year `y - l`.
-/
theorem laggedInputSeq_zero (g : ℕ → Fin 365 → ℝ) {l : ℕ} (hl : 0 < l) (y : ℕ) (d : Fin 365) :
    laggedInputSeq g l y d ⟨0, hl⟩ = g (y - l) d := by
  simp

/-- Final coordinate (`k = l - 1`) of `laggedInputSeq` when `1 ≤ l ≤ y`, accessing the immediately
preceding year `y - 1`. -/
theorem laggedInputSeq_last (g : ℕ → Fin 365 → ℝ) {l y : ℕ} (hl : 1 ≤ l) (hly : l ≤ y)
    (d : Fin 365) : laggedInputSeq g l y d ⟨l - 1, by omega⟩ = g (y - 1) d := by
  simp only [laggedInputSeq_apply]
  congr 1
  omega

/-- Supervised lagged training/evaluation pair `(laggedInputSeq g l y d, g y d)` pairing the
`l`-year historical sequence on calendar day `d` with the target-year GDU `g y d`. -/
def laggedSample (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) : (Fin l → ℝ) × ℝ :=
  (laggedInputSeq g l y d, g y d)

/-- Definitional expansion of `laggedSample`. -/
theorem laggedSample_def (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) :
    laggedSample g l y d = (laggedInputSeq g l y d, g y d) :=
  rfl

@[simp, grind =]
theorem laggedSample_apply (g : ℕ → Fin 365 → ℝ) (l y : ℕ) (d : Fin 365) :
    laggedSample g l y d = (laggedInputSeq g l y d, g y d) :=
  rfl

/-- Three target years over all 365 non-leap calendar days form exactly `3 × 365 = 1,095` training
sequences. -/
theorem card_threeYearTrainingGrid : Fintype.card (Fin 3 × Fin 365) = 1095 := by
  simp

/-- For target year `y = 2019` with lag `l = 8`, the initial lagged input (`k = 0`) accesses year
`2011`. -/
theorem laggedInputSeq_2019_first (g : ℕ → Fin 365 → ℝ) (d : Fin 365) :
    laggedInputSeq g 8 2019 d ⟨0, by decide⟩ = g 2011 d :=
  rfl

/-- For target year `y = 2019` with lag `l = 8`, the final lagged input (`k = 7`) accesses year
`2018`. -/
theorem laggedInputSeq_2019_last (g : ℕ → Fin 365 → ℝ) (d : Fin 365) :
    laggedInputSeq g 8 2019 d ⟨7, by decide⟩ = g 2018 d :=
  rfl

/-- Endpoint and target verification for the `y = 2019`, `l = 8` sample `(g_{2011,d}, ...,
g_{2018,d}; g_{2019,d})`. -/
theorem laggedSample_2019_endpoints (g : ℕ → Fin 365 → ℝ) (d : Fin 365) :
    (laggedSample g 8 2019 d).1 ⟨0, by decide⟩ = g 2011 d ∧
      (laggedSample g 8 2019 d).1 ⟨7, by decide⟩ = g 2018 d ∧
      (laggedSample g 8 2019 d).2 = g 2019 d :=
  ⟨rfl, rfl, rfl⟩

/-- For the earliest target year `y = 2017` in `{2017, 2018, 2019}` with lag `l = 8`, the initial
lagged input (`k = 0`) accesses year `2017 - 8 = 2009`, matching the start of the 2009–2019
historical record. -/
theorem laggedInputSeq_2017_first (g : ℕ → Fin 365 → ℝ) (d : Fin 365) :
    laggedInputSeq g 8 2017 d ⟨0, by decide⟩ = g 2009 d :=
  rfl

/-- Year-imputed daily GDU series obtained by substituting a predicted 365-day profile `gHat` at
year `yImp` while retaining `g y` at all other years `y ≠ yImp`. -/
def imputedYearSeries (g : ℕ → Fin 365 → ℝ) (yImp : ℕ) (gHat : Fin 365 → ℝ) :
    ℕ → Fin 365 → ℝ :=
  Function.update g yImp gHat

/-- Definitional expansion of `imputedYearSeries`. -/
theorem imputedYearSeries_def (g : ℕ → Fin 365 → ℝ) (yImp : ℕ) (gHat : Fin 365 → ℝ) :
    imputedYearSeries g yImp gHat = Function.update g yImp gHat :=
  rfl

@[simp, grind =]
theorem imputedYearSeries_same (g : ℕ → Fin 365 → ℝ) (yImp : ℕ) (gHat : Fin 365 → ℝ)
    (d : Fin 365) : imputedYearSeries g yImp gHat yImp d = gHat d := by
  rw [imputedYearSeries_def, Function.update_self]

@[simp, grind =]
theorem imputedYearSeries_of_ne (g : ℕ → Fin 365 → ℝ) {yImp y : ℕ} (gHat : Fin 365 → ℝ)
    (hy : y ≠ yImp) (d : Fin 365) : imputedYearSeries g yImp gHat y d = g y d := by
  rw [imputedYearSeries_def, Function.update_of_ne hy]

/-- When `2020` is imputed by `gHat` and lag `l = 9` is used to forecast `2021`, the final lagged
entry (`k = 8`) equals the imputed 2020 forecast `gHat d`. -/
theorem laggedInputSeq_imputed_2021_last (g : ℕ → Fin 365 → ℝ) (gHat : Fin 365 → ℝ)
    (d : Fin 365) :
    laggedInputSeq (imputedYearSeries g 2020 gHat) 9 2021 d ⟨8, by decide⟩ = gHat d := by
  simp

/-- When `2020` is imputed by `gHat` and lag `l = 9` is used to forecast `2021`, every earlier lag
index `k < 8` accesses the historical record `g (2012 + k.1) d` (`2012` through `2019`). -/
theorem laggedInputSeq_imputed_2021_historical (g : ℕ → Fin 365 → ℝ) (gHat : Fin 365 → ℝ)
    (d : Fin 365) {k : Fin 9} (hk : k.1 < 8) :
    laggedInputSeq (imputedYearSeries g 2020 gHat) 9 2021 d k = g (2012 + k.1) d := by
  rw [laggedInputSeq_apply, show 2021 - 9 + k.1 = 2012 + k.1 by omega,
    imputedYearSeries_of_ne _ _ (by omega)]

/-- In the second-stage re-training set `y ∈ {2018, 2019, 2020}` with lag `l = 9`, the earliest
training year `2018` starts at historical year `2018 - 9 = 2009` without referencing imputed `2020`
values. -/
theorem laggedInputSeq_imputed_2018_first (g : ℕ → Fin 365 → ℝ) (gHat : Fin 365 → ℝ)
    (d : Fin 365) :
    laggedInputSeq (imputedYearSeries g 2020 gHat) 9 2018 d ⟨0, by decide⟩ = g 2009 d := by
  simp

/-- In the second-stage re-training set with `2020` imputed by `gHat` and lag `l = 9`, the `y =
2020` training sample pairs the pure historical sequence `(g_{2011,d}, ..., g_{2019,d})` with the
imputed target `gHat d`. -/
theorem laggedSample_imputed_2020 (g : ℕ → Fin 365 → ℝ) (gHat : Fin 365 → ℝ) (d : Fin 365) :
    laggedSample (imputedYearSeries g 2020 gHat) 9 2020 d =
      (laggedInputSeq g 9 2020 d, gHat d) := by
  rw [laggedSample_apply]
  refine Prod.ext ?_ (imputedYearSeries_same g 2020 gHat d)
  ext k
  dsimp only
  rw [laggedInputSeq_apply, laggedInputSeq_apply, imputedYearSeries_of_ne _ _ (by omega)]

end LaggedSequences

/-! ### Exact MAE/MSE Variance Identity and Sharp `Fin K` Realizability Theorem -/

section VarianceLawAndRealizability

/-- Exact MAE/MSE variance law: on any finite index type `ι`, `meanSqError uHat u - meanAbsError
uHat u ^ 2` equals the population-normalized sample variance of the pointwise absolute errors
`|uHat i - u i|`. -/
theorem meanSqError_sub_meanAbsError_sq {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    meanSqError uHat u - NeuralNetwork.meanAbsError uHat u ^ 2 =
      ProbabilityTheory.sampleVariance (fun i ↦ |uHat i - u i|) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [meanSqError_eq_sum_div, NeuralNetwork.meanAbsError_def]
  · have hmse : meanSqError uHat u =
        meanSqError (fun _ : ι ↦ (0 : ℝ)) (fun i ↦ |uHat i - u i|) := by
      simp only [meanSqError_eq_sum_div, zero_sub, neg_sq, sq_abs]
    have hmae : NeuralNetwork.meanAbsError uHat u =
        ProbabilityTheory.sampleMean (fun i ↦ |uHat i - u i|) := by
      rw [NeuralNetwork.meanAbsError_def, ProbabilityTheory.sampleMean_apply]
    rw [hmse, hmae, meanSqError_const_left]
    ring

/-- Squared MAE never exceeds MSE on any finite grid. -/
theorem meanAbsError_sq_le_meanSqError {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    NeuralNetwork.meanAbsError uHat u ^ 2 ≤ meanSqError uHat u := by
  have h := ProbabilityTheory.sampleVariance_nonneg (fun i ↦ |uHat i - u i|)
  rw [← meanSqError_sub_meanAbsError_sq] at h
  linarith

/-- Equality `meanAbsError uHat u ^ 2 = meanSqError uHat u` holds if and only if all pointwise
absolute errors `|uHat i - u i|` are constant across `ι`. -/
theorem meanAbsError_sq_eq_meanSqError_iff {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    NeuralNetwork.meanAbsError uHat u ^ 2 = meanSqError uHat u ↔
      ∀ i j, |uHat i - u i| = |uHat j - u j| := by
  rw [eq_comm, ← sub_eq_zero, meanSqError_sub_meanAbsError_sq,
    ProbabilityTheory.sampleVariance_eq_zero_iff]

/-- Strict inequality `meanAbsError uHat u ^ 2 < meanSqError uHat u` holds if and only if at least
two grid points incur distinct absolute errors. -/
theorem meanAbsError_sq_lt_meanSqError_iff {ι : Type*} [Fintype ι] (uHat u : ι → ℝ) :
    NeuralNetwork.meanAbsError uHat u ^ 2 < meanSqError uHat u ↔
      ∃ i j, |uHat i - u i| ≠ |uHat j - u j| := by
  rw [← sub_pos, meanSqError_sub_meanAbsError_sq, ProbabilityTheory.sampleVariance_pos_iff]

private lemma sum_sq_le_sq_sum {ι : Type*} [Fintype ι] {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) :
    ∑ i : ι, e i ^ 2 ≤ (∑ i : ι, e i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ he j) (Finset.mem_univ i)) (he i)

private lemma sum_ite_fin_eq {K : ℕ} (i₀ : Fin K) (x y : ℝ) :
    (∑ i : Fin K, if i = i₀ then x else y) = x + ((K : ℝ) - 1) * y := by
  have hsplit : ∀ i : Fin K, (if i = i₀ then x else y) = y + if i = i₀ then x - y else 0 := by
    intro i; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i₀, Finset.mem_univ, ite_true]
  ring

/-- Sharp necessary and sufficient `(MAE, MSE)` realizability theorem on `Fin K → ℝ` (`2 ≤ K`,
`0 ≤ mae`): for any ground-truth profile `u : Fin K → ℝ`, there exists a predicted profile
`uHat : Fin K → ℝ` achieving `meanAbsError uHat u = mae` and `meanSqError uHat u = mse` if and only
if `mae ^ 2 ≤ mse ∧ mse ≤ K * mae ^ 2`. -/
theorem exists_profile_meanAbsError_and_meanSqError_iff {K : ℕ} (hK : 2 ≤ K) {mae mse : ℝ}
    (hmae : 0 ≤ mae) (u : Fin K → ℝ) :
    (∃ uHat : Fin K → ℝ, NeuralNetwork.meanAbsError uHat u = mae ∧ meanSqError uHat u = mse) ↔
      mae ^ 2 ≤ mse ∧ mse ≤ (K : ℝ) * mae ^ 2 := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  constructor
  · rintro ⟨uHat, rfl, rfl⟩
    refine ⟨meanAbsError_sq_le_meanSqError uHat u, ?_⟩
    rw [meanSqError_eq_sum_div, NeuralNetwork.meanAbsError_def, Fintype.card_fin]
    have hsum : ∑ i : Fin K, (uHat i - u i) ^ 2 ≤ (∑ i : Fin K, |uHat i - u i|) ^ 2 := by
      simpa only [sq_abs] using sum_sq_le_sq_sum (fun i : Fin K ↦ abs_nonneg (uHat i - u i))
    calc (∑ i : Fin K, (uHat i - u i) ^ 2) / (K : ℝ)
        ≤ (∑ i : Fin K, |uHat i - u i|) ^ 2 / (K : ℝ) :=
          div_le_div_of_nonneg_right hsum hK_pos.le
      _ = (K : ℝ) * ((∑ i : Fin K, |uHat i - u i|) / (K : ℝ)) ^ 2 := by
          field_simp [hK_ne]
  · rintro ⟨hlo, hhi⟩
    let m : ℝ := (K : ℝ) - 1
    have hm_pos : 0 < m := by dsimp [m]; linarith
    let v : ℝ := mse - mae ^ 2
    have hv : 0 ≤ v := sub_nonneg.mpr hlo
    let s : ℝ := √(v / m)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = v / m := Real.sq_sqrt (div_nonneg hv hm_pos.le)
    have hms_sq : m * s ^ 2 = v := by rw [hs_sq, mul_div_cancel₀ _ hm_pos.ne']
    have hs_le_mae : s ≤ mae := by
      have hvm : v / m ≤ mae ^ 2 := by
        rw [div_le_iff₀ hm_pos]
        dsimp [v, m]
        linarith
      calc s = √(v / m) := rfl
        _ ≤ √(mae ^ 2) := Real.sqrt_le_sqrt hvm
        _ = mae := Real.sqrt_sq hmae
    let i₀ : Fin K := ⟨0, by omega⟩
    let δ : Fin K → ℝ := fun i ↦ if i = i₀ then mae + m * s else mae - s
    have hδ_nonneg : ∀ i : Fin K, 0 ≤ δ i := by
      intro i
      dsimp [δ]
      split_ifs
      · exact add_nonneg hmae (mul_nonneg hm_pos.le hs_nonneg)
      · linarith
    refine ⟨fun i ↦ u i + δ i, ?_, ?_⟩
    · rw [NeuralNetwork.meanAbsError_def, Fintype.card_fin]
      have habs : ∀ i : Fin K, |u i + δ i - u i| = δ i := fun i ↦ by
        rw [add_sub_cancel_left, abs_of_nonneg (hδ_nonneg i)]
      simp_rw [habs]
      rw [sum_ite_fin_eq i₀ (mae + m * s) (mae - s)]
      have hsum : mae + m * s + ((K : ℝ) - 1) * (mae - s) = (K : ℝ) * mae := by
        dsimp [m]; ring
      rw [hsum, mul_div_cancel_left₀ _ hK_ne]
    · rw [meanSqError_eq_sum_div, Fintype.card_fin]
      have hsq : ∀ i : Fin K, (u i + δ i - u i) ^ 2 =
          if i = i₀ then (mae + m * s) ^ 2 else (mae - s) ^ 2 := fun i ↦ by
        rw [add_sub_cancel_left]
        dsimp [δ]
        split_ifs <;> rfl
      simp_rw [hsq]
      rw [sum_ite_fin_eq i₀ ((mae + m * s) ^ 2) ((mae - s) ^ 2)]
      have hsum2 : (mae + m * s) ^ 2 + ((K : ℝ) - 1) * (mae - s) ^ 2 = (K : ℝ) * mse := by
        calc (mae + m * s) ^ 2 + ((K : ℝ) - 1) * (mae - s) ^ 2
            = (1 + m) * mae ^ 2 + (1 + m) * (m * s ^ 2) := by dsimp [m]; ring
          _ = (1 + m) * (mae ^ 2 + v) := by rw [hms_sq]; ring
          _ = (K : ℝ) * mse := by dsimp [m, v]; ring
      rw [hsum2, mul_div_cancel_left₀ _ hK_ne]

end VarianceLawAndRealizability

/-! ### Holdout Prediction Metrics (Table 2), `Fin 365` Realizability, and Dominance -/

section Table2Verification

/-- Candidate daily-GDU predictive models evaluated on the 2019 holdout year: two-layer 80-epoch
LSTM (`lstm2_80`), three-layer 80-epoch LSTM (`lstm3_80`), and historical day-of-year simple
averaging (`simpleAvg`). -/
inductive PredModel
  /-- Two-hidden-layer LSTM trained for 80 epochs (`LSTM(2, 80)`). -/
  | lstm2_80
  /-- Three-hidden-layer LSTM trained for 80 epochs (`LSTM(3, 80)`). -/
  | lstm3_80
  /-- Historical calendar-day simple averaging model (`Simple Avg`). -/
  | simpleAvg
  deriving DecidableEq, Repr

/-- Finite enumeration of the three candidate predictive models. -/
instance instFintypePredModel : Fintype PredModel where
  elems := {.lstm2_80, .lstm3_80, .simpleAvg}
  complete := fun m ↦ by cases m <;> simp

@[simp, grind =]
theorem card_predModel : Fintype.card PredModel = 3 :=
  rfl

/-- Reported 2019 holdout `(MAE, MSE)` evaluation pairs at Site 0 (`Fin 2 → ℝ`, with coordinate `0`
recording MAE and coordinate `1` recording MSE). -/
def table2Site0Metrics : PredModel → Fin 2 → ℝ
  | .lstm2_80 => ![0.548, 0.682]
  | .lstm3_80 => ![0.759, 0.911]
  | .simpleAvg => ![0.624, 0.757]

@[simp, grind =]
theorem table2Site0Metrics_lstm2_80 : table2Site0Metrics .lstm2_80 = ![0.548, 0.682] := rfl

@[simp, grind =]
theorem table2Site0Metrics_lstm3_80 : table2Site0Metrics .lstm3_80 = ![0.759, 0.911] := rfl

@[simp, grind =]
theorem table2Site0Metrics_simpleAvg : table2Site0Metrics .simpleAvg = ![0.624, 0.757] := rfl

/-- Reported 2019 holdout `(MAE, MSE)` evaluation pairs at Site 1 (`Fin 2 → ℝ`, with coordinate `0`
recording MAE and coordinate `1` recording MSE). -/
def table2Site1Metrics : PredModel → Fin 2 → ℝ
  | .lstm2_80 => ![0.725, 0.952]
  | .lstm3_80 => ![0.754, 0.992]
  | .simpleAvg => ![0.825, 1.062]

@[simp, grind =]
theorem table2Site1Metrics_lstm2_80 : table2Site1Metrics .lstm2_80 = ![0.725, 0.952] := rfl

@[simp, grind =]
theorem table2Site1Metrics_lstm3_80 : table2Site1Metrics .lstm3_80 = ![0.754, 0.992] := rfl

@[simp, grind =]
theorem table2Site1Metrics_simpleAvg : table2Site1Metrics .simpleAvg = ![0.825, 1.062] := rfl

/-- Every Site 0 holdout metric pair satisfies the strict Cauchy–Schwarz gap `MAE ^ 2 < MSE`. -/
theorem table2Site0Metrics_sq_lt (m : PredModel) :
    table2Site0Metrics m 0 ^ 2 < table2Site0Metrics m 1 := by
  cases m <;> norm_num

/-- Every Site 1 holdout metric pair satisfies the strict Cauchy–Schwarz gap `MAE ^ 2 < MSE`. -/
theorem table2Site1Metrics_sq_lt (m : PredModel) :
    table2Site1Metrics m 0 ^ 2 < table2Site1Metrics m 1 := by
  cases m <;> norm_num

private lemma exists_fin365_profile_of_bounds {mae mse : ℝ} (hmae : 0 ≤ mae)
    (hlt : mae ^ 2 < mse) (hhi : mse ≤ 365 * mae ^ 2) (u : Fin 365 → ℝ) :
    ∃ uHat : Fin 365 → ℝ, NeuralNetwork.meanAbsError uHat u = mae ∧
      meanSqError uHat u = mse ∧
      0 < ProbabilityTheory.sampleVariance (fun d ↦ |uHat d - u d|) := by
  obtain ⟨uHat, h1, h2⟩ := (exists_profile_meanAbsError_and_meanSqError_iff
    (by decide : 2 ≤ 365) hmae u).mpr ⟨hlt.le, by simpa using hhi⟩
  refine ⟨uHat, h1, h2, ?_⟩
  rw [← meanSqError_sub_meanAbsError_sq, h1, h2]
  linarith

/-- Realizability of all three Site 0 holdout `(MAE, MSE)` pairs on a 365-day year `Fin 365 → ℝ`
with strictly positive absolute-error variance. -/
theorem exists_profile_table2Site0Metrics (m : PredModel) (u : Fin 365 → ℝ) :
    ∃ uHat : Fin 365 → ℝ, NeuralNetwork.meanAbsError uHat u = table2Site0Metrics m 0 ∧
      meanSqError uHat u = table2Site0Metrics m 1 ∧
      0 < ProbabilityTheory.sampleVariance (fun d ↦ |uHat d - u d|) := by
  cases m <;>
    exact exists_fin365_profile_of_bounds (by norm_num) (by norm_num) (by norm_num) u

/-- Realizability of all three Site 1 holdout `(MAE, MSE)` pairs on a 365-day year `Fin 365 → ℝ`
with strictly positive absolute-error variance. -/
theorem exists_profile_table2Site1Metrics (m : PredModel) (u : Fin 365 → ℝ) :
    ∃ uHat : Fin 365 → ℝ, NeuralNetwork.meanAbsError uHat u = table2Site1Metrics m 0 ∧
      meanSqError uHat u = table2Site1Metrics m 1 ∧
      0 < ProbabilityTheory.sampleVariance (fun d ↦ |uHat d - u d|) := by
  cases m <;>
    exact exists_fin365_profile_of_bounds (by norm_num) (by norm_num) (by norm_num) u

/-- At Site 0, `PredModel.lstm2_80` strongly dominates `PredModel.lstm3_80` in both MAE and MSE. -/
theorem stronglyDominates_table2Site0_lstm3_80 :
    Multiobjective.StronglyDominates (table2Site0Metrics .lstm2_80)
      (table2Site0Metrics .lstm3_80) :=
  Multiobjective.stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- At Site 0, `PredModel.lstm2_80` strongly dominates `PredModel.simpleAvg` in both MAE and MSE. -/
theorem stronglyDominates_table2Site0_simpleAvg :
    Multiobjective.StronglyDominates (table2Site0Metrics .lstm2_80)
      (table2Site0Metrics .simpleAvg) :=
  Multiobjective.stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- At Site 1, `PredModel.lstm2_80` strongly dominates `PredModel.lstm3_80` in both MAE and MSE. -/
theorem stronglyDominates_table2Site1_lstm3_80 :
    Multiobjective.StronglyDominates (table2Site1Metrics .lstm2_80)
      (table2Site1Metrics .lstm3_80) :=
  Multiobjective.stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- At Site 1, `PredModel.lstm2_80` strongly dominates `PredModel.simpleAvg` in both MAE and MSE. -/
theorem stronglyDominates_table2Site1_simpleAvg :
    Multiobjective.StronglyDominates (table2Site1Metrics .lstm2_80)
      (table2Site1Metrics .simpleAvg) :=
  Multiobjective.stronglyDominates_fin_two.mpr ⟨by norm_num, by norm_num⟩

/-- `PredModel.lstm2_80` is Pareto efficient among all evaluated models at Site 0. -/
theorem isEfficient_table2Site0_lstm2_80 :
    Multiobjective.IsEfficient Set.univ table2Site0Metrics .lstm2_80 := by
  refine Multiobjective.isEfficient_of_forall_isMinOn (Set.mem_univ _) fun i m _ ↦ ?_
  fin_cases i <;> cases m <;> norm_num

/-- `PredModel.lstm2_80` is Pareto efficient among all evaluated models at Site 1. -/
theorem isEfficient_table2Site1_lstm2_80 :
    Multiobjective.IsEfficient Set.univ table2Site1Metrics .lstm2_80 := by
  refine Multiobjective.isEfficient_of_forall_isMinOn (Set.mem_univ _) fun i m _ ↦ ?_
  fin_cases i <;> cases m <;> norm_num

/-- Unique weak (and strong) Pareto optimality at Site 0: a candidate model `m : PredModel` is
weakly Pareto efficient on `Set.univ` if and only if `m = PredModel.lstm2_80`. -/
theorem isWeaklyEfficient_table2Site0_iff (m : PredModel) :
    Multiobjective.IsWeaklyEfficient Set.univ table2Site0Metrics m ↔ m = .lstm2_80 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isEfficient_table2Site0_lstm2_80.isWeaklyEfficient⟩
  cases m with
  | lstm2_80 => rfl
  | lstm3_80 =>
    exact absurd stronglyDominates_table2Site0_lstm3_80
      (h.not_stronglyDominates (Set.mem_univ PredModel.lstm2_80))
  | simpleAvg =>
    exact absurd stronglyDominates_table2Site0_simpleAvg
      (h.not_stronglyDominates (Set.mem_univ PredModel.lstm2_80))

/-- Unique weak (and strong) Pareto optimality at Site 1: a candidate model `m : PredModel` is
weakly Pareto efficient on `Set.univ` if and only if `m = PredModel.lstm2_80`. -/
theorem isWeaklyEfficient_table2Site1_iff (m : PredModel) :
    Multiobjective.IsWeaklyEfficient Set.univ table2Site1Metrics m ↔ m = .lstm2_80 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isEfficient_table2Site1_lstm2_80.isWeaklyEfficient⟩
  cases m with
  | lstm2_80 => rfl
  | lstm3_80 =>
    exact absurd stronglyDominates_table2Site1_lstm3_80
      (h.not_stronglyDominates (Set.mem_univ PredModel.lstm2_80))
  | simpleAvg =>
    exact absurd stronglyDominates_table2Site1_simpleAvg
      (h.not_stronglyDominates (Set.mem_univ PredModel.lstm2_80))

end Table2Verification

end Papers.arxiv_2503_20517
