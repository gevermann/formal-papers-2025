module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "The Asymptotic
   Equivalence of Level-Based and Share-Based Loss Functions", arXiv:2511.14812,
   https://arxiv.org/abs/2511.14812. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_14812/README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2511_14812.Defs
public import TauCeti.Probability.Exchangeability
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Small-Sample Non-Equivalence and Exchangeable Stochastic Benchmarks

This module formalizes under standard Lean axioms the small-sample non-equivalence examples and
canonical i.i.d. and non-independent exchangeable stochastic benchmark processes for Charles D.
Coleman, *The Asymptotic Equivalence of Level-Based and Share-Based Loss Functions*
(`arXiv:2511.14812v1`).

## Main declarations

* Small-sample non-equivalence despite asymptotic equivalence:
  `smallSampleTarget`, `smallSampleSet1`, `smallSampleSet2`, `smallSample_pos`,
  `small_sample_not_equivalent`,
  `smallSample_ape_asymptoticallyEquivalent_yet_small_sample_strict`.
* Canonical i.i.d. noisy exchangeable benchmark and regularity witness:
  `BenchmarkSpace`, `benchmarkCoordPMF`, `benchmarkMeasure`, `benchmarkX`, `benchmarkY`,
  `benchmarkXY_bounds`, `iIndepFun_benchmarkXY`, `identDistrib_benchmarkXY`,
  `exchangeable_benchmarkXY`, `not_ae_eq_benchmarkXY`, `integral_benchmarkX_zero`,
  `integral_benchmarkY_zero`, `integral_abs_benchmarkX_sub_benchmarkY_zero`,
  `ae_tendsto_partialSum_benchmarkX`, `ae_tendsto_partialSum_benchmarkY`, `benchmarkOutlierY`,
  `cesaroRegularityAssumptions_benchmarkOutlier`, `exists_cesaroRegularityAssumptions_det`.
* Non-independent exchangeable mixture benchmark:
  `MixtureBenchmarkSpace`, `mixtureRegimePMF`, `mixtureBenchmarkMeasure`, `mixtureBenchmarkX`,
  `mixtureBenchmarkY`, `mixtureBenchmarkXY_bounds`, `exchangeable_mixtureBenchmarkXY`,
  `not_indepFun_mixtureBenchmarkX_zero_one`, `not_iIndepFun_mixtureBenchmarkXY`,
  `ae_tendsto_partialSum_mixtureBenchmarkX`, `ae_tendsto_partialSum_mixtureBenchmarkY`,
  `ae_tendsto_meanLevelLoss_absDiff_mixtureBenchmark`.

## Source correspondence

* Section `small_sample` (`tab:small_sample` and `tab:summary_statistics`, `arXiv:2511.14812v1`,
  Section 5): `smallSampleTarget`, `smallSampleSet1`, `smallSampleSet2`,
  `small_sample_not_equivalent`,
  `smallSample_ape_asymptoticallyEquivalent_yet_small_sample_strict`.
* Section `wedlf` (`ass:cesaro_conditions` and Remark 2 on exchangeability without independence,
  `arXiv:2511.14812v1`, Section 3): `BenchmarkSpace`, `benchmarkMeasure`,
  `exchangeable_benchmarkXY`, `cesaroRegularityAssumptions_benchmarkOutlier`,
  `MixtureBenchmarkSpace`, `mixtureBenchmarkMeasure`, `exchangeable_mixtureBenchmarkXY`,
  `not_indepFun_mixtureBenchmarkX_zero_one`, `not_iIndepFun_mixtureBenchmarkXY`,
  `ae_tendsto_meanLevelLoss_absDiff_mixtureBenchmark`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_14812

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

/-! ### Small-Sample Non-Equivalence -/

section SmallSample
variable {Ω : Type*}

/-- Small-sample target levels (`10` on unit `0`, `990` on unit `1`, and `500` for `i ≥ 2`). -/
def smallSampleTarget : ℕ → Ω → ℝ | 0, _ => 10 | 1, _ => 990 | _ + 2, _ => 500
/-- First small-sample realization (`11` on unit `0`, `999` on unit `1`, and `500` for `i ≥ 2`). -/
def smallSampleSet1 : ℕ → Ω → ℝ | 0, _ => 11 | 1, _ => 999 | _ + 2, _ => 500
/-- Second small-sample realization (`15` on unit `0`, `995` on unit `1`, and `500` for `i ≥ 2`). -/
def smallSampleSet2 : ℕ → Ω → ℝ | 0, _ => 15 | 1, _ => 995 | _ + 2, _ => 500

@[simp, grind =] theorem smallSampleTarget_zero (ω : Ω) : smallSampleTarget 0 ω = 10 := rfl
@[simp, grind =] theorem smallSampleTarget_one (ω : Ω) : smallSampleTarget 1 ω = 990 := rfl
@[simp, grind =] theorem smallSampleTarget_add_two (k : ℕ) (ω : Ω) :
    smallSampleTarget (k + 2) ω = 500 := rfl
@[simp, grind =] theorem smallSampleSet1_zero (ω : Ω) : smallSampleSet1 0 ω = 11 := rfl
@[simp, grind =] theorem smallSampleSet1_one (ω : Ω) : smallSampleSet1 1 ω = 999 := rfl
@[simp, grind =] theorem smallSampleSet1_add_two (k : ℕ) (ω : Ω) :
    smallSampleSet1 (k + 2) ω = 500 := rfl
@[simp, grind =] theorem smallSampleSet2_zero (ω : Ω) : smallSampleSet2 0 ω = 15 := rfl
@[simp, grind =] theorem smallSampleSet2_one (ω : Ω) : smallSampleSet2 1 ω = 995 := rfl
@[simp, grind =] theorem smallSampleSet2_add_two (k : ℕ) (ω : Ω) :
    smallSampleSet2 (k + 2) ω = 500 := rfl

/-- All units of `smallSampleTarget`, `smallSampleSet1`, and `smallSampleSet2` are strictly
positive. -/
theorem smallSample_pos (i : ℕ) (ω : Ω) :
    0 < smallSampleTarget i ω ∧ 0 < smallSampleSet1 i ω ∧ 0 < smallSampleSet2 i ω := by
  match i with | 0 | 1 | _ + 2 => simp

/-- At sample size `n = 2`, `smallSampleSet1` and `smallSampleSet2` have identical total sum
(`1010`), identical total absolute difference (`10`), and identical mean absolute difference (`5`)
against `smallSampleTarget`, yet `smallSampleSet1` has strictly smaller `indexOfDissimilarity`
(`9 / 10100 < 49 / 10100`) and `meanIndexOfDissimilarity` (`9 / 20200 < 49 / 20200`). -/
theorem small_sample_not_equivalent (ω : Ω) :
    partialSum smallSampleTarget 2 ω = 1000 ∧
    partialSum smallSampleSet1 2 ω = 1010 ∧
    partialSum smallSampleSet2 2 ω = 1010 ∧
    totalLevelLoss absDiffLoss smallSampleSet1 smallSampleTarget 2 ω = 10 ∧
    totalLevelLoss absDiffLoss smallSampleSet2 smallSampleTarget 2 ω = 10 ∧
    meanLevelLoss absDiffLoss smallSampleSet1 smallSampleTarget 2 ω = 5 ∧
    meanLevelLoss absDiffLoss smallSampleSet2 smallSampleTarget 2 ω = 5 ∧
    indexOfDissimilarity smallSampleSet1 smallSampleTarget 2 ω = 9 / 10100 ∧
    indexOfDissimilarity smallSampleSet2 smallSampleTarget 2 ω = 49 / 10100 ∧
    indexOfDissimilarity smallSampleSet1 smallSampleTarget 2 ω <
      indexOfDissimilarity smallSampleSet2 smallSampleTarget 2 ω ∧
    meanIndexOfDissimilarity smallSampleSet1 smallSampleTarget 2 ω = 9 / 20200 ∧
    meanIndexOfDissimilarity smallSampleSet2 smallSampleTarget 2 ω = 49 / 20200 ∧
    meanIndexOfDissimilarity smallSampleSet1 smallSampleTarget 2 ω <
      meanIndexOfDissimilarity smallSampleSet2 smallSampleTarget 2 ω := by
  simp only [indexOfDissimilarity_def, meanIndexOfDissimilarity_def, totalShareAbsError_def,
    meanShareLoss_def, totalShareLoss_def, meanLevelLoss_def, totalLevelLoss_def, share_def,
    partialSum_def, absDiffLoss_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    smallSampleTarget_zero, smallSampleTarget_one, smallSampleSet1_zero, smallSampleSet1_one,
    smallSampleSet2_zero, smallSampleSet2_one]
  norm_num

private lemma isLossAsymptoticallyEquivalent_smallSample_aux [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ℕ → Ω → ℝ}
    (hpos : ∀ i ω, 0 < X i ω) (h01 : ∀ ω, X 0 ω + X 1 ω = 1010)
    (hX_ub : ∀ i ω, X i ω ≤ 1000) (htail : ∀ k ω, X (k + 2) ω = 500) :
    IsLossAsymptoticallyEquivalentWith μ apeLoss X smallSampleTarget 1 ∧
      IsLossAsymptoticallyEquivalentWith μ absDiffLoss X smallSampleTarget 500 := by
  have hSX : ∀ (m : ℕ) (ω : Ω), partialSum X (m + 2) ω = 1010 + 500 * (m : ℝ) := fun m ω ↦ by
    induction m with
    | zero => simp [partialSum_succ, h01 ω]
    | succ k ih => rw [partialSum_succ, ih, htail k ω, Nat.cast_add, Nat.cast_one]; ring
  have hSY : ∀ (m : ℕ) (ω : Ω),
      partialSum smallSampleTarget (m + 2) ω = 1000 + 500 * (m : ℝ) := fun m ω ↦ by
    induction m with
    | zero => simp [partialSum_succ]; norm_num
    | succ k ih =>
      rw [partialSum_succ, ih, smallSampleTarget_add_two, Nat.cast_add, Nat.cast_one]; ring
  constructor
  · refine ⟨zero_lt_one, Eventually.of_forall fun ω ↦ ?_⟩
    have hL0 : Tendsto (fun n ↦ meanLevelLoss apeLoss X smallSampleTarget n ω) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 2]
      let c0 := totalLevelLoss apeLoss X smallSampleTarget 2 ω
      have htot : ∀ m, totalLevelLoss apeLoss X smallSampleTarget (m + 2) ω = c0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ k ih => rw [totalLevelLoss_succ, ih, htail k ω, smallSampleTarget_add_two,
            apeLoss_self, add_zero]
      refine (tendsto_const_div_nat_add c0 2).congr fun m ↦ ?_
      rw [meanLevelLoss_eq_div, htot m, Nat.cast_add, Nat.cast_ofNat]
    have hS0 : Tendsto (fun n ↦ meanShareLoss apeLoss X smallSampleTarget n ω) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 2]
      refine squeeze_zero
        (fun _ ↦ meanShareLoss_nonneg fun i _ ↦ by
          rw [apeLoss_def]
          exact div_nonneg (abs_nonneg _)
            (share_nonneg (smallSample_pos i ω).1.le
              (partialSum_nonneg fun j _ ↦ (smallSample_pos j ω).1.le)))
        (fun m ↦ ?_) (tendsto_const_div_nat_add 203 2)
      have hSX_pos : 0 < partialSum X (m + 2) ω := by rw [hSX]; positivity
      have hSY_pos : 0 < partialSum smallSampleTarget (m + 2) ω := by rw [hSY]; positivity
      have hd_le1 : partialSum smallSampleTarget (m + 2) ω / partialSum X (m + 2) ω ≤ 1 := by
        rw [div_le_one hSX_pos, hSX, hSY]; linarith
      have hd_nonneg : 0 ≤ partialSum smallSampleTarget (m + 2) ω / partialSum X (m + 2) ω :=
        div_nonneg hSY_pos.le hSX_pos.le
      have hterm01 : ∀ i < 2,
          apeLoss (share X (m + 2) i ω) (share smallSampleTarget (m + 2) i ω) ≤ 101 := by
        intro i hi
        rw [apeLoss_share_eq (smallSample_pos i ω).1 hSX_pos hSY_pos]
        have hY_ge10 : 10 ≤ smallSampleTarget i ω := by
          interval_cases i <;> norm_num [smallSampleTarget_zero, smallSampleTarget_one]
        have hratio_le : X i ω / smallSampleTarget i ω ≤ 100 := by
          rw [div_le_iff₀ (smallSample_pos i ω).1]; linarith [hX_ub i ω]
        have hprod_le : (partialSum smallSampleTarget (m + 2) ω / partialSum X (m + 2) ω) *
            (X i ω / smallSampleTarget i ω) ≤ 100 :=
          (mul_le_mul hd_le1 hratio_le
            (div_nonneg (hpos i ω).le (smallSample_pos i ω).1.le) zero_le_one).trans_eq
              (one_mul 100)
        have hprod_nonneg : 0 ≤ (partialSum smallSampleTarget (m + 2) ω / partialSum X (m + 2) ω) *
            (X i ω / smallSampleTarget i ω) :=
          mul_nonneg hd_nonneg (div_nonneg (hpos i ω).le (smallSample_pos i ω).1.le)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsplit : ∀ k : ℕ, ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (k + 2), f i =
          f 0 + f 1 + ∑ j ∈ Finset.range k, f (j + 2) := fun k f ↦ by
        induction k with
        | zero => simp [Finset.sum_range_succ]
        | succ r ihr => rw [Finset.sum_range_succ, ihr, Finset.sum_range_succ]; ring
      have hsum_le : totalShareLoss apeLoss X smallSampleTarget (m + 2) ω ≤ 203 := by
        rw [totalShareLoss_def, hsplit m]
        have htail_sum : ∑ k ∈ Finset.range m, apeLoss (share X (m + 2) (k + 2) ω)
            (share smallSampleTarget (m + 2) (k + 2) ω) ≤ 1 := by
          have heq : ∀ k ∈ Finset.range m,
              apeLoss (share X (m + 2) (k + 2) ω) (share smallSampleTarget (m + 2) (k + 2) ω) =
                10 / (1010 + 500 * (m : ℝ)) := fun k _ ↦ by
            rw [apeLoss_share_eq (smallSample_pos (k + 2) ω).1 hSX_pos hSY_pos, htail k ω,
              smallSampleTarget_add_two, hSX, hSY]
            have hden : (1010 + 500 * (m : ℝ)) ≠ 0 := by positivity
            rw [show ((1000 + 500 * (m : ℝ)) / (1010 + 500 * (m : ℝ))) * (500 / 500) - 1 =
              -(10 / (1010 + 500 * (m : ℝ))) by field_simp [hden]; ring,
              abs_neg, abs_of_pos (by positivity)]
          rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← mul_div_assoc, div_le_one (by positivity)]
          linarith
        linarith [hterm01 0 (by omega), hterm01 1 (by omega)]
      rw [meanShareLoss_eq_div, Nat.cast_add, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right hsum_le (by positivity)
    simpa using hL0.sub (hS0.const_mul 1)
  · refine ⟨by norm_num, Eventually.of_forall fun ω ↦ ?_⟩
    have hL0 : Tendsto (fun n ↦ meanLevelLoss absDiffLoss X smallSampleTarget n ω) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 2]
      let c0 := totalLevelLoss absDiffLoss X smallSampleTarget 2 ω
      have htot : ∀ m, totalLevelLoss absDiffLoss X smallSampleTarget (m + 2) ω = c0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ k ih => rw [totalLevelLoss_succ, ih, htail k ω, smallSampleTarget_add_two,
            absDiffLoss_self, add_zero]
      refine (tendsto_const_div_nat_add c0 2).congr fun m ↦ ?_
      rw [meanLevelLoss_eq_div, htot m, Nat.cast_add, Nat.cast_ofNat]
    have hS0 : Tendsto (fun n ↦ meanShareLoss absDiffLoss X smallSampleTarget n ω) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 2]
      refine squeeze_zero (fun _ ↦ meanShareLoss_nonneg fun _ _ ↦ absDiffLoss_nonneg _ _)
        (fun m ↦ ?_) (tendsto_const_div_nat_add 2 2)
      rw [meanShareLoss_eq_div, Nat.cast_add, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right
        (sum_abs_share_sub_share_le_two
          (fun j _ ↦ (hpos j ω).le) (fun j _ ↦ (smallSample_pos j ω).1.le)
          (by rw [hSX]; positivity) (by rw [hSY]; positivity)) (by positivity)
    simpa using hL0.sub (hS0.const_mul 500)

/-- Both `smallSampleSet1` and `smallSampleSet2` are genuinely asymptotically equivalent to their
share losses under `apeLoss` (with $K = 1$) and `absDiffLoss` (with $K = 500$) as $n \to \infty$,
yet at $n = 2$ they have identical total level absolute difference (`10 = 10`) while strictly
differing in `indexOfDissimilarity` and `meanShareLoss absDiffLoss`. -/
theorem smallSample_ape_asymptoticallyEquivalent_yet_small_sample_strict
    [MeasurableSpace Ω] (μ : Measure Ω) (ω : Ω) :
    IsLossAsymptoticallyEquivalentWith μ apeLoss smallSampleSet1 smallSampleTarget 1 ∧
    IsLossAsymptoticallyEquivalentWith μ apeLoss smallSampleSet2 smallSampleTarget 1 ∧
    IsLossAsymptoticallyEquivalentWith μ absDiffLoss smallSampleSet1 smallSampleTarget 500 ∧
    IsLossAsymptoticallyEquivalentWith μ absDiffLoss smallSampleSet2 smallSampleTarget 500 ∧
    totalLevelLoss absDiffLoss smallSampleSet1 smallSampleTarget 2 ω =
      totalLevelLoss absDiffLoss smallSampleSet2 smallSampleTarget 2 ω ∧
    indexOfDissimilarity smallSampleSet1 smallSampleTarget 2 ω <
      indexOfDissimilarity smallSampleSet2 smallSampleTarget 2 ω ∧
    meanShareLoss absDiffLoss smallSampleSet1 smallSampleTarget 2 ω <
      meanShareLoss absDiffLoss smallSampleSet2 smallSampleTarget 2 ω := by
  have h1 := isLossAsymptoticallyEquivalent_smallSample_aux μ
    (fun i ω' ↦ (smallSample_pos i ω').2.1) (fun _ ↦ by simp; norm_num)
    (fun i _ ↦ by match i with | 0 | 1 | _ + 2 => simp; norm_num) (fun _ _ ↦ rfl)
  have h2 := isLossAsymptoticallyEquivalent_smallSample_aux μ
    (fun i ω' ↦ (smallSample_pos i ω').2.2) (fun _ ↦ by simp; norm_num)
    (fun i _ ↦ by match i with | 0 | 1 | _ + 2 => simp; norm_num) (fun _ _ ↦ rfl)
  have hss := small_sample_not_equivalent ω
  refine ⟨h1.1, h2.1, h1.2, h2.2, by linarith, hss.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hid := hss.2.2.2.2.2.2.2.2.2.2.2.2
  rw [meanIndexOfDissimilarity_def, meanIndexOfDissimilarity_def] at hid
  linarith

end SmallSample

/-! ### Canonical Noisy Exchangeable Benchmark Process -/

section BenchmarkProcess

/-- Canonical infinite product sample space $\mathbb{N} \to \mathrm{Bool} \times \mathrm{Bool}$
for i.i.d. four-state noisy binary realizations. -/
abbrev BenchmarkSpace : Type := ℕ → Bool × Bool

/-- Uniform probability mass function on $\mathrm{Bool} \times \mathrm{Bool}$ assigning mass $1/4$
to each of the four pairs. -/
def benchmarkCoordPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun _ : Bool × Bool ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Bool × Bool) = 4 from rfl,
      nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

@[simp, grind =]
theorem benchmarkCoordPMF_apply (p : Bool × Bool) : benchmarkCoordPMF p = (4 : ℝ≥0∞)⁻¹ := rfl

/-- Infinite product probability measure on `BenchmarkSpace` with uniform independent coordinates
in $\mathrm{Bool} \times \mathrm{Bool}$. -/
def benchmarkMeasure : Measure BenchmarkSpace :=
  Measure.infinitePi fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure

theorem benchmarkMeasure_def :
    benchmarkMeasure = Measure.infinitePi fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure := rfl

/-- `benchmarkMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBenchmarkMeasure : IsProbabilityMeasure benchmarkMeasure := by
  rw [benchmarkMeasure]; infer_instance

/-- Realized level sequence taking values in $\{1, 3\}$ with mean `2` on `BenchmarkSpace`. -/
def benchmarkX (i : ℕ) (ω : BenchmarkSpace) : ℝ := if (ω i).1 then 3 else 1

/-- Target level sequence taking values in $\{1, 3\}$ with mean `2` on `BenchmarkSpace`,
independent of `benchmarkX` at each unit. -/
def benchmarkY (i : ℕ) (ω : BenchmarkSpace) : ℝ := if (ω i).2 then 3 else 1

theorem benchmarkX_def (i : ℕ) (ω : BenchmarkSpace) :
    benchmarkX i ω = if (ω i).1 then 3 else 1 := rfl

theorem benchmarkY_def (i : ℕ) (ω : BenchmarkSpace) :
    benchmarkY i ω = if (ω i).2 then 3 else 1 := rfl

/-- Lower and upper bounds $1 \le X_i(\omega) \le 3$ and $1 \le Y_i(\omega) \le 3$. -/
theorem benchmarkXY_bounds (i : ℕ) (ω : BenchmarkSpace) :
    1 ≤ benchmarkX i ω ∧ benchmarkX i ω ≤ 3 ∧ 1 ≤ benchmarkY i ω ∧ benchmarkY i ω ≤ 3 := by
  by_cases h1 : (ω i).1 <;> by_cases h2 : (ω i).2 <;> simp [benchmarkX, benchmarkY, h1, h2]

/-- Measurability of `benchmarkX i`. -/
theorem measurable_benchmarkX (i : ℕ) : Measurable (benchmarkX i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ (if b then 3 else 1 : ℝ))).comp
    (measurable_fst.comp (measurable_pi_apply i))

/-- Measurability of `benchmarkY i`. -/
theorem measurable_benchmarkY (i : ℕ) : Measurable (benchmarkY i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ (if b then 3 else 1 : ℝ))).comp
    (measurable_snd.comp (measurable_pi_apply i))

private def benchmarkPairMap (p : Bool × Bool) : ℝ × ℝ :=
  (if p.1 then 3 else 1, if p.2 then 3 else 1)

private lemma measurable_benchmarkPairMap : Measurable benchmarkPairMap := Measurable.of_discrete

/-- Mutual independence of `(benchmarkX i, benchmarkY i)` across `i : ℕ`. -/
theorem iIndepFun_benchmarkXY :
    iIndepFun (fun i (ω : BenchmarkSpace) ↦ (benchmarkX i ω, benchmarkY i ω)) benchmarkMeasure :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure)).comp
    (fun _ ↦ benchmarkPairMap) (fun _ ↦ measurable_benchmarkPairMap)

/-- Identical distribution of `(benchmarkX i, benchmarkY i)` across all units `i : ℕ`. -/
theorem identDistrib_benchmarkXY (i : ℕ) :
    IdentDistrib (fun ω ↦ (benchmarkX i ω, benchmarkY i ω))
      (fun ω ↦ (benchmarkX 0 ω, benchmarkY 0 ω)) benchmarkMeasure benchmarkMeasure :=
  (Measure.identDistrib_eval_infinitePi benchmarkCoordPMF.toMeasure i 0).comp
    measurable_benchmarkPairMap

/-- Exchangeability of the bivariate process `(benchmarkX, benchmarkY)` under `benchmarkMeasure`. -/
theorem exchangeable_benchmarkXY :
    TauCeti.Probability.Exchangeable benchmarkMeasure
      (fun i ω ↦ (benchmarkX i ω, benchmarkY i ω)) :=
  TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib
    iIndepFun_benchmarkXY identDistrib_benchmarkXY

/-- `benchmarkX 0` and `benchmarkY 0` are genuinely noisy non-identical observations: they do not
agree almost everywhere under `benchmarkMeasure`. -/
theorem not_ae_eq_benchmarkXY : ¬ (benchmarkX 0 =ᵐ[benchmarkMeasure] benchmarkY 0) := by
  intro hae
  have hmp : MeasurePreserving (fun ω : BenchmarkSpace ↦ ω 0)
      benchmarkMeasure benchmarkCoordPMF.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure) 0
  let S : Set (Bool × Bool) := {(true, false)}
  have hsub : (fun ω : BenchmarkSpace ↦ ω 0) ⁻¹' S ⊆
      {ω : BenchmarkSpace | benchmarkX 0 ω ≠ benchmarkY 0 ω} := fun ω hω ↦ by
    simp only [S, Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [benchmarkX, benchmarkY, hω]
  have hzero : benchmarkMeasure ((fun ω : BenchmarkSpace ↦ ω 0) ⁻¹' S) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [hmp.measure_preimage (MeasurableSet.singleton (true, false)).nullMeasurableSet,
    benchmarkCoordPMF.toMeasure_apply_singleton (true, false) (MeasurableSet.singleton _),
    benchmarkCoordPMF_apply] at hzero
  exact ENNReal.inv_ne_zero.mpr (by norm_num) hzero

private lemma integral_benchmarkCoordPMF (g : Bool × Bool → ℝ) :
    ∫ p, g p ∂benchmarkCoordPMF.toMeasure =
      (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  rw [PMF.integral_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, benchmarkCoordPMF_apply, smul_eq_mul]
  rw [show ((4 : ℝ≥0∞)⁻¹).toReal = (1 / 4 : ℝ) by norm_num]; ring

private lemma integral_eval_zero_benchmark (g : Bool × Bool → ℝ) :
    ∫ ω, g (ω 0) ∂benchmarkMeasure =
      (g (false, false) + g (false, true) + g (true, false) + g (true, true)) / 4 := by
  have hmp : MeasurePreserving (fun ω : BenchmarkSpace ↦ ω 0)
      benchmarkMeasure benchmarkCoordPMF.toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure) 0
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (by rw [hmp.map_eq]; exact (Measurable.of_discrete : Measurable g).aestronglyMeasurable),
    hmp.map_eq, integral_benchmarkCoordPMF]

/-- Expectation $\mathbb{E}[X_0] = 2$ under `benchmarkMeasure`. -/
theorem integral_benchmarkX_zero : ∫ ω, benchmarkX 0 ω ∂benchmarkMeasure = 2 := by
  have h := integral_eval_zero_benchmark (fun p ↦ if p.1 then (3 : ℝ) else 1)
  norm_num at h; exact h

/-- Expectation $\mathbb{E}[Y_0] = 2$ under `benchmarkMeasure`. -/
theorem integral_benchmarkY_zero : ∫ ω, benchmarkY 0 ω ∂benchmarkMeasure = 2 := by
  have h := integral_eval_zero_benchmark (fun p ↦ if p.2 then (3 : ℝ) else 1)
  norm_num at h; exact h

/-- Expectation $\mathbb{E}[|X_0 - Y_0|] = 1 > 0$ under `benchmarkMeasure`, witnessing strictly
positive expected absolute loss. -/
theorem integral_abs_benchmarkX_sub_benchmarkY_zero :
    ∫ ω, |benchmarkX 0 ω - benchmarkY 0 ω| ∂benchmarkMeasure = 1 := by
  have h := integral_eval_zero_benchmark
    (fun p ↦ |(if p.1 then (3 : ℝ) else 1) - (if p.2 then 3 else 1)|)
  norm_num at h; exact h

private lemma ae_tendsto_benchmark_avg (f : Bool × Bool → ℝ) {μ₀ : ℝ}
    (hμ₀ : (f (false, false) + f (false, true) + f (true, false) + f (true, true)) / 4 = μ₀) :
    ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, f (ω i)) / (n : ℝ)) atTop (𝓝 μ₀) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi benchmarkCoordPMF.toMeasure
    (Integrable.of_finite : Integrable f benchmarkCoordPMF.toMeasure)
  rw [integral_benchmarkCoordPMF, hμ₀] at hsl
  filter_upwards [hsl] with ω hω
  exact hω.congr fun n ↦ by simp [smul_eq_mul, div_eq_inv_mul]

/-- Almost sure strong-law convergence $S_{xn} / n \to 2$ for `benchmarkX`. -/
theorem ae_tendsto_partialSum_benchmarkX : ∀ᵐ ω ∂benchmarkMeasure,
    Tendsto (fun n : ℕ ↦ partialSum benchmarkX n ω / (n : ℝ)) atTop (𝓝 2) :=
  ae_tendsto_benchmark_avg (fun p ↦ if p.1 then (3 : ℝ) else 1) (by norm_num)

/-- Almost sure strong-law convergence $S_{yn} / n \to 2$ for `benchmarkY`. -/
theorem ae_tendsto_partialSum_benchmarkY : ∀ᵐ ω ∂benchmarkMeasure,
    Tendsto (fun n : ℕ ↦ partialSum benchmarkY n ω / (n : ℝ)) atTop (𝓝 2) :=
  ae_tendsto_benchmark_avg (fun p ↦ if p.2 then (3 : ℝ) else 1) (by norm_num)

/-- Non-degenerate stochastic benchmark pair with a perturbed initial unit (`benchmarkOutlierY 0 =
benchmarkX 0 + 1` and `benchmarkOutlierY (i + 1) = benchmarkX (i + 1)`), witnessing joint
satisfiability of `CesaroRegularityAssumptions` on `benchmarkMeasure`. -/
def benchmarkOutlierY (i : ℕ) (ω : BenchmarkSpace) : ℝ :=
  if i = 0 then benchmarkX 0 ω + 1 else benchmarkX i ω

theorem benchmarkOutlierY_def (i : ℕ) (ω : BenchmarkSpace) :
    benchmarkOutlierY i ω = if i = 0 then benchmarkX 0 ω + 1 else benchmarkX i ω := rfl

@[simp, grind =]
theorem benchmarkOutlierY_zero (ω : BenchmarkSpace) :
    benchmarkOutlierY 0 ω = benchmarkX 0 ω + 1 := rfl

@[simp, grind =]
theorem benchmarkOutlierY_of_ne {i : ℕ} (hi : i ≠ 0) (ω : BenchmarkSpace) :
    benchmarkOutlierY i ω = benchmarkX i ω := by
  simp [benchmarkOutlierY, hi]

/-- Joint consistency and non-vacuity of `CesaroRegularityAssumptions` on the stochastic carrier
`(benchmarkMeasure, benchmarkX, benchmarkOutlierY)`. -/
theorem cesaroRegularityAssumptions_benchmarkOutlier :
    CesaroRegularityAssumptions benchmarkMeasure benchmarkX benchmarkOutlierY 1 (fun _ ↦ 1)
      2 2 1 1 (fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
  have hbX : ∀ i ω, 1 ≤ benchmarkX i ω ∧ benchmarkX i ω ≤ 3 :=
    fun i ω ↦ ⟨(benchmarkXY_bounds i ω).1, (benchmarkXY_bounds i ω).2.1⟩
  have hbY : ∀ i ω, 1 ≤ benchmarkOutlierY i ω ∧ benchmarkOutlierY i ω ≤ 4 := fun i ω ↦ by
    by_cases hi : i = 0
    · simp only [benchmarkOutlierY, hi, ↓reduceIte]
      exact ⟨by linarith [(hbX 0 ω).1], by linarith [(hbX 0 ω).2]⟩
    · simp only [benchmarkOutlierY, hi, ↓reduceIte]
      exact ⟨(hbX i ω).1, by linarith [(hbX i ω).2]⟩
  have hSY_eq : ∀ m ω, partialSum benchmarkOutlierY (m + 1) ω =
      partialSum benchmarkX (m + 1) ω + 1 := fun m ω ↦ by
    induction m with
    | zero => simp [partialSum_succ, benchmarkOutlierY]
    | succ k ih =>
      rw [partialSum_succ _ (k + 1), partialSum_succ _ (k + 1), ih]
      simp [benchmarkOutlierY]; ring
  have hSY_lim : ∀ᵐ ω ∂benchmarkMeasure,
      Tendsto (fun n : ℕ ↦ partialSum benchmarkOutlierY n ω / (n : ℝ)) atTop (𝓝 2) := by
    filter_upwards [ae_tendsto_partialSum_benchmarkX] with ω hω
    rw [← tendsto_add_atTop_iff_nat 1]
    have hsum_lim : Tendsto (fun m : ℕ ↦
        partialSum benchmarkX (m + 1) ω / ((m + 1 : ℕ) : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 2) := by
      simpa using (hω.comp (tendsto_add_atTop_nat 1)).add (tendsto_const_div_nat_add 1 1)
    refine hsum_lim.congr fun m ↦ ?_
    rw [hSY_eq m ω, add_div, Nat.cast_add, Nat.cast_one]
  have hsum_le7 : ∀ (A : Finset ℕ) (ω : BenchmarkSpace),
      ∑ i ∈ A, (1 : ℝ) * (|benchmarkX i ω| ^ (1 : ℝ) + |benchmarkOutlierY i ω| ^ (1 : ℝ)) ≤
        7 * (A.card : ℝ) := fun A ω ↦ by
    calc
      ∑ i ∈ A, (1 : ℝ) * (|benchmarkX i ω| ^ (1 : ℝ) + |benchmarkOutlierY i ω| ^ (1 : ℝ))
        ≤ ∑ _ ∈ A, (7 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [one_mul, Real.rpow_one, Real.rpow_one,
            abs_of_nonneg (by linarith [(hbX i ω).1]), abs_of_nonneg (by linarith [(hbY i ω).1])]
          linarith [(hbX i ω).2, (hbY i ω).2]
      _ = 7 * (A.card : ℝ) := by simp [mul_comm]
  refine
    { nonneg := fun i ↦ Eventually.of_forall fun ω ↦
        ⟨by linarith [(hbX i ω).1], by linarith [(hbY i ω).1]⟩
      pos_p := zero_lt_one
      finite_moments := fun i ↦ by
        simp only [Real.rpow_one]
        have hmY : Measurable (benchmarkOutlierY i) := by
          by_cases hi : i = 0
          · have heq : benchmarkOutlierY i = fun ω ↦ benchmarkX 0 ω + 1 := by
              ext ω; simp [benchmarkOutlierY, hi]
            rw [heq]; exact (measurable_benchmarkX 0).add_const 1
          · have heq : benchmarkOutlierY i = benchmarkX i := by
              ext ω; simp [benchmarkOutlierY, hi]
            rw [heq]; exact measurable_benchmarkX i
        refine ⟨(integrable_const 3).mono'
            (continuous_abs.measurable.comp (measurable_benchmarkX i)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_abs,
                abs_of_nonneg (by linarith [(hbX i ω).1])]; exact (hbX i ω).2),
          (integrable_const 4).mono'
            (continuous_abs.measurable.comp hmY).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_abs,
                abs_of_nonneg (by linarith [(hbY i ω).1])]; exact (hbY i ω).2)⟩
      weight_pos_Ioc := fun _ _ ↦ zero_lt_one
      cesaro_bdd := ⟨7, by norm_num, Eventually.of_forall fun ω ↦ ⟨?_, ?_, ?_⟩⟩
      pos_means := ⟨by norm_num, by norm_num⟩
      stable_means := ae_tendsto_partialSum_benchmarkX.and hSY_lim
      weight_measurable := measurable_const
      weight_bdd_Ioc := ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
      pos_weight_limits := ⟨zero_lt_one, zero_lt_one⟩
      weight_cesaro := Eventually.of_forall fun _ ↦ ⟨?_, ?_⟩
      eps_antitone := fun m n hmn ↦ by
        dsimp only
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [Real.rpow_neg hm.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm _)
          (Real.rpow_le_rpow hm.le (by exact_mod_cast Nat.add_le_add_right hmn 1) (by positivity))
      eps_pos := fun _ ↦ Real.rpow_pos_of_pos (by positivity) _
      eps_tendsto_zero := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      sparse_deviations := Eventually.of_forall fun ω ↦ ?_ }
  · filter_upwards [eventually_gt_atTop 0] with n hn; simp [Nat.cast_ne_zero.mpr hn.ne']
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          1 * (|benchmarkX i ω| ^ (1 : ℝ) + |benchmarkOutlierY i ω| ^ (1 : ℝ))
        ≤ (n : ℝ)⁻¹ * (7 * ((Finset.range n).card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_le7 _ ω) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 7 := by rw [Finset.card_range]; field_simp [hn0]
  · intro δ hδ
    refine ⟨7, by norm_num, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn A _ hA_card
    have hA_pos : 0 < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hn)) hA_card
    calc
      (A.card : ℝ)⁻¹ * ∑ i ∈ A,
          1 * (|benchmarkX i ω| ^ (1 : ℝ) + |benchmarkOutlierY i ω| ^ (1 : ℝ))
        ≤ (A.card : ℝ)⁻¹ * (7 * (A.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsum_le7 A ω) (inv_nonneg.mpr hA_pos.le)
      _ = 7 := by field_simp [hA_pos.ne']
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn; simp [Nat.cast_ne_zero.mpr hn.ne'])
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn; simp [Nat.cast_ne_zero.mpr hn.ne'])
  · rw [← tendsto_add_atTop_iff_nat 10]
    refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (by positivity))
      (fun m ↦ ?_) (tendsto_const_div_nat_add 1 10)
    have hsub : sparseDevSet benchmarkX benchmarkOutlierY
        (fun k ↦ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) (m + 10) ω ⊆ {0} := by
      intro i hi
      rw [mem_sparseDevSet] at hi
      rw [Finset.mem_singleton]
      by_contra hi0
      have hSX_ge : (m : ℝ) + 10 ≤ partialSum benchmarkX (m + 10) ω := by
        calc
          (m : ℝ) + 10 = ∑ _ ∈ Finset.range (m + 10), (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Finset.range (m + 10), benchmarkX j ω :=
            Finset.sum_le_sum fun j _ ↦ (hbX j ω).1
      have hSY_eq10 : partialSum benchmarkOutlierY (m + 10) ω =
          partialSum benchmarkX (m + 10) ω + 1 := by simpa using hSY_eq (m + 9) ω
      have hd : |benchmarkOutlierY i ω -
          sumRatio benchmarkX benchmarkOutlierY (m + 10) ω * benchmarkX i ω| ≤
            3 / ((m : ℝ) + 11) := by
        have hyi : benchmarkOutlierY i ω = benchmarkX i ω := by simp [benchmarkOutlierY, hi0]
        have hden : partialSum benchmarkX (m + 10) ω + 1 ≠ 0 := by linarith
        have hxpos : 0 < benchmarkX i ω := by linarith [(hbX i ω).1]
        rw [hyi, sumRatio_def, hSY_eq10, show benchmarkX i ω -
            (partialSum benchmarkX (m + 10) ω / (partialSum benchmarkX (m + 10) ω + 1)) *
              benchmarkX i ω =
            benchmarkX i ω / (partialSum benchmarkX (m + 10) ω + 1) by field_simp [hden]; ring,
          abs_of_pos (div_pos hxpos (by linarith))]
        exact (div_le_div_of_nonneg_right (hbX i ω).2 (by linarith)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
      have heps_gt : 3 / ((m : ℝ) + 11) < (((m + 10 : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        have hu_pos : (0 : ℝ) < (m : ℝ) + 11 := by positivity
        rw [show ((m + 10 : ℕ) : ℝ) + 1 = (m : ℝ) + 11 by push_cast; ring,
          Real.rpow_neg hu_pos.le, div_lt_iff₀ hu_pos]
        have hsq : (3 : ℝ) ^ (2 : ℝ) < (((m : ℝ) + 11) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul hu_pos.le]; norm_num; linarith
        have h3_lt : 3 < ((m : ℝ) + 11) ^ (1 / 2 : ℝ) := by
          by_contra hle; push Not at hle
          have := Real.rpow_le_rpow (Real.rpow_nonneg hu_pos.le _) hle (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have hprod : (((m : ℝ) + 11) ^ (1 / 2 : ℝ))⁻¹ * ((m : ℝ) + 11) =
            ((m : ℝ) + 11) ^ (1 / 2 : ℝ) := by
          have hrpos : 0 < ((m : ℝ) + 11) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
          apply mul_left_cancel₀ hrpos.ne'
          rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul, ← Real.rpow_add hu_pos]; norm_num
        linarith
      linarith [hi.2]
    have hcard : ((sparseDevSet benchmarkX benchmarkOutlierY
        (fun k ↦ ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) (m + 10) ω).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    rw [Nat.cast_add, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right hcard (by positivity)

private def regWitnessX : ℕ → ℝ | 0 => 2 | _ + 1 => 1

/-- Non-degenerate deterministic witness of `CesaroRegularityAssumptions` on any finite measure
space, with $X_0(\omega) = 2 \ne 1 = Y_0(\omega)$, $X_{i+1} = Y_{i+1} = 1$, $p = 1$, $w \equiv 1$,
and $\mu_x = \mu_y = 1$. -/
theorem exists_cesaroRegularityAssumptions_det
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ X Y : ℕ → Ω → ℝ, (∀ i ω, 1 ≤ X i ω ∧ 1 ≤ Y i ω) ∧ (∀ ω, X 0 ω ≠ Y 0 ω) ∧
      CesaroRegularityAssumptions μ X Y 1 (fun _ ↦ 1) 1 1 1 1
        (fun n ↦ 2 / ((n : ℝ) + 1)) := by
  let X : ℕ → Ω → ℝ := fun i _ ↦ regWitnessX i
  let Y : ℕ → Ω → ℝ := fun _ _ ↦ 1
  have hb : ∀ i ω, 1 ≤ X i ω ∧ X i ω ≤ 2 ∧ Y i ω = 1 := fun i _ ↦ by
    cases i <;> simp [X, Y, regWitnessX]
  have hsum : ∀ m ω, partialSum X (m + 1) ω = (m : ℝ) + 2 ∧
      partialSum Y (m + 1) ω = (m : ℝ) + 1 := fun m _ ↦ by
    induction m with
    | zero => simp [partialSum_succ, X, Y, regWitnessX]
    | succ k ih =>
      rw [partialSum_succ X, partialSum_succ Y, ih.1, ih.2]; simp [X, Y, regWitnessX]; ring
  have hsum3 : ∀ (A : Finset ℕ) (ω : Ω),
      ∑ i ∈ A, (1 : ℝ) * (|X i ω| ^ (1 : ℝ) + |Y i ω| ^ (1 : ℝ)) ≤ 3 * (A.card : ℝ) := fun A ω ↦
    (Finset.sum_le_sum fun i _ ↦ by
      obtain ⟨hx1, hx2, hy1⟩ := hb i ω
      rw [one_mul, Real.rpow_one, Real.rpow_one, abs_of_nonneg (by linarith), hy1, abs_one]
      linarith).trans_eq (by simp [mul_comm] : ∑ _ ∈ A, (3 : ℝ) = 3 * (A.card : ℝ))
  have hw1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      simp [Nat.cast_ne_zero.mpr hn.ne'])
  exact ⟨X, Y, fun i ω ↦ ⟨(hb i ω).1, by simp [(hb i ω).2.2]⟩,
    fun ω h ↦ by dsimp [X, Y, regWitnessX] at h; norm_num at h,
    { nonneg := fun i ↦ Eventually.of_forall fun ω ↦ ⟨by linarith [(hb i ω).1], by
        simp [(hb i ω).2.2]⟩
      pos_p := zero_lt_one
      finite_moments := fun i ↦ ⟨integrable_const (|regWitnessX i| ^ (1 : ℝ)),
        integrable_const (|(1 : ℝ)| ^ (1 : ℝ))⟩
      weight_pos_Ioc := fun _ _ ↦ zero_lt_one
      cesaro_bdd := ⟨3, by norm_num, Eventually.of_forall fun ω ↦ ⟨
        (eventually_gt_atTop 0).mono fun n hn ↦ by simp [Nat.cast_ne_zero.mpr hn.ne'],
        (eventually_gt_atTop 0).mono fun n hn ↦ (mul_le_mul_of_nonneg_left (hsum3 _ ω)
          (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
          (by rw [Finset.card_range]; field_simp [Nat.cast_ne_zero.mpr hn.ne']),
        fun δ hδ ↦ ⟨3, by norm_num, (eventually_gt_atTop 0).mono fun n hn A _ hA ↦ by
          have hA0 : 0 < (A.card : ℝ) := lt_of_lt_of_le (mul_pos hδ (Nat.cast_pos.mpr hn)) hA
          exact (mul_le_mul_of_nonneg_left (hsum3 A ω) (inv_nonneg.mpr hA0.le)).trans_eq
            (by field_simp [hA0.ne'])⟩⟩⟩
      pos_means := ⟨zero_lt_one, zero_lt_one⟩
      stable_means := Eventually.of_forall fun ω ↦ ⟨by
        rw [← tendsto_add_atTop_iff_nat 1]
        exact (by simpa using (tendsto_const_div_nat_add 1 1).const_add 1 :
          Tendsto (fun m : ℕ ↦ 1 + 1 / ((m : ℝ) + 1)) atTop (𝓝 1)).congr fun m ↦ by
            rw [(hsum m ω).1, Nat.cast_add, Nat.cast_one]
            field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring,
        tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          dsimp only; rw [(hsum m ω).2, Nat.cast_add, Nat.cast_one,
            div_self (by positivity : (m : ℝ) + 1 ≠ 0)])⟩
      weight_measurable := measurable_const
      weight_bdd_Ioc := ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩
      pos_weight_limits := ⟨zero_lt_one, zero_lt_one⟩
      weight_cesaro := Eventually.of_forall fun _ ↦ ⟨hw1, hw1⟩
      eps_antitone := fun _ _ hmn ↦ div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)
      eps_pos := fun _ ↦ by positivity
      eps_tendsto_zero := tendsto_const_div_nat_add 2 1
      sparse_deviations := Eventually.of_forall fun ω ↦
        squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n ↦ by
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · simp
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn_pos
            have hsub : sparseDevSet X Y (fun k ↦ 2 / ((k : ℝ) + 1)) (m + 1) ω ⊆ {0} := by
              intro i hi; rw [mem_sparseDevSet] at hi; rw [Finset.mem_singleton]; by_contra hi0
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hi0)
              have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
              have hdev : |Y (k + 1) ω - sumRatio X Y (m + 1) ω * X (k + 1) ω| =
                  1 / ((m : ℝ) + 1) := by
                rw [sumRatio_def, (hsum m ω).1, (hsum m ω).2]; simp only [X, Y, regWitnessX]
                rw [show (1 : ℝ) - ((m : ℝ) + 2) / ((m : ℝ) + 1) * 1 = -(1 / ((m : ℝ) + 1)) by
                  field_simp [hm1.ne']; ring, abs_neg, abs_of_pos (by positivity)]
              have hle : 1 / ((m : ℝ) + 1) ≤ 2 / (((m + 1 : ℕ) : ℝ) + 1) := by
                rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hm1 (by positivity)]; linarith
              linarith [hi.2]
            have hcard :
                ((sparseDevSet X Y (fun k ↦ 2 / ((k : ℝ) + 1)) (m + 1) ω).card : ℝ) ≤ 1 := by
              exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
            rw [div_eq_mul_inv]
            simpa using mul_le_mul_of_nonneg_right hcard
              (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))))
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) }⟩

end BenchmarkProcess

/-! ### Non-Independent Exchangeable Mixture Benchmark Process -/

section MixtureBenchmarkProcess

/-- Product sample space $\mathrm{Bool} \times \mathrm{BenchmarkSpace}$ pairing a shared binary
regime indicator with the i.i.d. coordinate space `BenchmarkSpace`. -/
abbrev MixtureBenchmarkSpace : Type := Bool × BenchmarkSpace

/-- Uniform probability mass function on `Bool` assigning mass `1 / 2` to each regime. -/
def mixtureRegimePMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

@[simp, grind =]
theorem mixtureRegimePMF_apply (b : Bool) : mixtureRegimePMF b = (2 : ℝ≥0∞)⁻¹ := rfl

/-- Product probability measure on `MixtureBenchmarkSpace` mixing two i.i.d. regimes with equal
probability `1 / 2`. -/
def mixtureBenchmarkMeasure : Measure MixtureBenchmarkSpace :=
  mixtureRegimePMF.toMeasure.prod benchmarkMeasure

theorem mixtureBenchmarkMeasure_def :
    mixtureBenchmarkMeasure = mixtureRegimePMF.toMeasure.prod benchmarkMeasure := rfl

/-- `mixtureBenchmarkMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMixtureBenchmarkMeasure :
    IsProbabilityMeasure mixtureBenchmarkMeasure := by
  rw [mixtureBenchmarkMeasure]; infer_instance

/-- Realized level sequence on `MixtureBenchmarkSpace`, taking values in $\{1, 3\}$ on regime
`ω.1 = true` and $\{3/2, 5/2\}$ on regime `ω.1 = false`. -/
def mixtureBenchmarkX (i : ℕ) (ω : MixtureBenchmarkSpace) : ℝ :=
  if ω.1 then (if (ω.2 i).1 then 3 else 1) else (if (ω.2 i).1 then (5 / 2 : ℝ) else (3 / 2 : ℝ))

/-- Target level sequence on `MixtureBenchmarkSpace`, taking values in $\{1, 3\}$ on regime
`ω.1 = true` and $\{3/2, 5/2\}$ on regime `ω.1 = false`. -/
def mixtureBenchmarkY (i : ℕ) (ω : MixtureBenchmarkSpace) : ℝ :=
  if ω.1 then (if (ω.2 i).2 then 3 else 1) else (if (ω.2 i).2 then (5 / 2 : ℝ) else (3 / 2 : ℝ))

theorem mixtureBenchmarkX_def (i : ℕ) (ω : MixtureBenchmarkSpace) :
    mixtureBenchmarkX i ω =
      if ω.1 then (if (ω.2 i).1 then 3 else 1)
      else (if (ω.2 i).1 then (5 / 2 : ℝ) else (3 / 2 : ℝ)) := rfl

theorem mixtureBenchmarkY_def (i : ℕ) (ω : MixtureBenchmarkSpace) :
    mixtureBenchmarkY i ω =
      if ω.1 then (if (ω.2 i).2 then 3 else 1)
      else (if (ω.2 i).2 then (5 / 2 : ℝ) else (3 / 2 : ℝ)) := rfl

/-- Uniform lower and upper bounds $1 \le X_i(\omega) \le 3$ and $1 \le Y_i(\omega) \le 3$ for
`mixtureBenchmarkX` and `mixtureBenchmarkY`. -/
theorem mixtureBenchmarkXY_bounds (i : ℕ) (ω : MixtureBenchmarkSpace) :
    1 ≤ mixtureBenchmarkX i ω ∧ mixtureBenchmarkX i ω ≤ 3 ∧
      1 ≤ mixtureBenchmarkY i ω ∧ mixtureBenchmarkY i ω ≤ 3 := by
  by_cases h0 : ω.1 <;> by_cases h1 : (ω.2 i).1 <;> by_cases h2 : (ω.2 i).2 <;>
    simp [mixtureBenchmarkX, mixtureBenchmarkY, h0, h1, h2] <;> norm_num

/-- Measurability of `mixtureBenchmarkX i`. -/
theorem measurable_mixtureBenchmarkX (i : ℕ) : Measurable (mixtureBenchmarkX i) :=
  (Measurable.of_discrete (f := fun q : Bool × Bool ↦
    if q.1 then (if q.2 then (3 : ℝ) else 1) else (if q.2 then 5 / 2 else 3 / 2))).comp
    (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))

/-- Measurability of `mixtureBenchmarkY i`. -/
theorem measurable_mixtureBenchmarkY (i : ℕ) : Measurable (mixtureBenchmarkY i) :=
  (Measurable.of_discrete (f := fun q : Bool × Bool ↦
    if q.1 then (if q.2 then (3 : ℝ) else 1) else (if q.2 then 5 / 2 else 3 / 2))).comp
    (measurable_fst.prodMk (measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)))

private def mixtureCoordPair (b : Bool) (p : Bool × Bool) : ℝ × ℝ :=
  (if b then (if p.1 then 3 else 1) else (if p.1 then (5 / 2 : ℝ) else (3 / 2 : ℝ)),
   if b then (if p.2 then 3 else 1) else (if p.2 then (5 / 2 : ℝ) else (3 / 2 : ℝ)))

/-- Exchangeability of the bivariate mixture process `(mixtureBenchmarkX, mixtureBenchmarkY)` under
`mixtureBenchmarkMeasure`. -/
theorem exchangeable_mixtureBenchmarkXY :
    TauCeti.Probability.Exchangeable mixtureBenchmarkMeasure
      (fun i ω ↦ (mixtureBenchmarkX i ω, mixtureBenchmarkY i ω)) := by
  have hex0 : TauCeti.Probability.Exchangeable benchmarkMeasure
      (fun i (x : BenchmarkSpace) ↦ x i) :=
    TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure))
      (fun i ↦ Measure.identDistrib_eval_infinitePi benchmarkCoordPMF.toMeasure i 0)
  intro n σ
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def]
  let Φ : Bool × (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) :=
    fun q i ↦ mixtureCoordPair q.1 (q.2 i)
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun i ↦
      (Measurable.of_discrete (f := fun r : Bool × (Bool × Bool) ↦ mixtureCoordPair r.1 r.2)).comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hsel : ∀ k : Fin n → ℕ, Measurable (fun x : BenchmarkSpace ↦ fun i : Fin n ↦ x (k i)) :=
    fun k ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hfactor : ∀ k : Fin n → ℕ,
      mixtureBenchmarkMeasure.map
        (fun ω (i : Fin n) ↦ (mixtureBenchmarkX (k i) ω, mixtureBenchmarkY (k i) ω)) =
      ((mixtureRegimePMF.toMeasure.map id).prod
        (benchmarkMeasure.map (fun x (i : Fin n) ↦ x (k i)))).map Φ := fun k ↦ by
    have hcomp : (fun ω : MixtureBenchmarkSpace ↦ fun i : Fin n ↦
        (mixtureBenchmarkX (k i) ω, mixtureBenchmarkY (k i) ω)) =
        Φ ∘ Prod.map id (fun x : BenchmarkSpace ↦ fun i : Fin n ↦ x (k i)) := rfl
    have hpm : Measurable (Prod.map (id : Bool → Bool)
        (fun x : BenchmarkSpace ↦ fun i : Fin n ↦ x (k i))) :=
      (measurable_id.comp measurable_fst).prodMk ((hsel k).comp measurable_snd)
    rw [hcomp, ← Measure.map_map hΦ hpm, mixtureBenchmarkMeasure,
      ← Measure.map_prod_map mixtureRegimePMF.toMeasure benchmarkMeasure measurable_id (hsel k)]
  have hperm := hex0 n σ
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def] at hperm
  rw [hfactor (fun i ↦ (σ i).val), hfactor (fun i ↦ i.val), hperm]

/-- Coordinates `0` and `1` of `mixtureBenchmarkX` are **not** independent under
`mixtureBenchmarkMeasure`: $\mathbb{P}(X_0 = 3 \wedge X_1 = 3) = 1 / 8 \ne (1 / 4)^2$. -/
theorem not_indepFun_mixtureBenchmarkX_zero_one :
    ¬ IndepFun (mixtureBenchmarkX 0) (mixtureBenchmarkX 1) mixtureBenchmarkMeasure := by
  intro hind
  have heq := hind.measure_inter_preimage_eq_mul
    ({(3 : ℝ)} : Set ℝ) ({(3 : ℝ)} : Set ℝ) (MeasurableSet.singleton 3) (MeasurableSet.singleton 3)
  let A : ℕ → Set BenchmarkSpace := fun i ↦ (fun x : BenchmarkSpace ↦ (x i).1) ⁻¹' {true}
  have hpre : ∀ i : ℕ, mixtureBenchmarkX i ⁻¹' {(3 : ℝ)} = ({true} : Set Bool) ×ˢ A i := by
    intro i; ext ⟨b, x⟩
    cases b <;> by_cases hx : (x i).1 <;> simp [mixtureBenchmarkX, A, hx] <;> norm_num
  have hA_val : ∀ i : ℕ, benchmarkMeasure (A i) = (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := fun i ↦ by
    have hmp : MeasurePreserving (fun x : BenchmarkSpace ↦ x i)
        benchmarkMeasure benchmarkCoordPMF.toMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure) i
    have hset : A i = (fun x : BenchmarkSpace ↦ x i) ⁻¹'
        ({(true, false)} ∪ {(true, true)} : Set (Bool × Bool)) := by
      ext x; cases h1 : (x i).1 <;> cases h2 : (x i).2 <;> simp [A, Prod.ext_iff, h1, h2]
    rw [hset, hmp.measure_preimage
      ((MeasurableSet.singleton _).union (MeasurableSet.singleton _)).nullMeasurableSet,
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton _),
      benchmarkCoordPMF.toMeasure_apply_singleton _ (MeasurableSet.singleton _),
      benchmarkCoordPMF.toMeasure_apply_singleton _ (MeasurableSet.singleton _),
      benchmarkCoordPMF_apply, benchmarkCoordPMF_apply]
  have hindA : IndepFun (fun x : BenchmarkSpace ↦ (x 0).1)
      (fun x : BenchmarkSpace ↦ (x 1).1) benchmarkMeasure :=
    ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ benchmarkCoordPMF.toMeasure)).indepFun (by decide : (0 : ℕ) ≠ 1)).comp
      measurable_fst measurable_fst
  have hA01 : benchmarkMeasure (A 0 ∩ A 1) = benchmarkMeasure (A 0) * benchmarkMeasure (A 1) :=
    hindA.measure_inter_preimage_eq_mul {true} {true}
      (MeasurableSet.singleton true) (MeasurableSet.singleton true)
  have hreg : mixtureRegimePMF.toMeasure ({true} : Set Bool) = (2 : ℝ≥0∞)⁻¹ := by
    rw [mixtureRegimePMF.toMeasure_apply_singleton true (MeasurableSet.singleton true),
      mixtureRegimePMF_apply]
  rw [hpre 0, hpre 1, Set.prod_inter_prod, Set.inter_self, mixtureBenchmarkMeasure,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, hreg, hA01, hA_val 0, hA_val 1] at heq
  have hreal := congrArg ENNReal.toReal heq
  have h4ne : (4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add h4ne h4ne] at hreal
  rw [show ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) by norm_num,
    show ((4 : ℝ≥0∞)⁻¹).toReal = (1 / 4 : ℝ) by norm_num] at hreal
  norm_num at hreal

/-- The exchangeable bivariate process `(mixtureBenchmarkX, mixtureBenchmarkY)` is **not** mutually
independent across units under `mixtureBenchmarkMeasure`. -/
theorem not_iIndepFun_mixtureBenchmarkXY :
    ¬ iIndepFun (fun i ω ↦ (mixtureBenchmarkX i ω, mixtureBenchmarkY i ω))
      mixtureBenchmarkMeasure := fun hi ↦
  not_indepFun_mixtureBenchmarkX_zero_one
    ((hi.indepFun (by decide : (0 : ℕ) ≠ 1)).comp measurable_fst measurable_fst)

private lemma ae_mixtureBenchmarkMeasure_of_slices {P : MixtureBenchmarkSpace → Prop}
    (ht : ∀ᵐ x ∂benchmarkMeasure, P (true, x))
    (hf : ∀ᵐ x ∂benchmarkMeasure, P (false, x)) :
    ∀ᵐ ω ∂mixtureBenchmarkMeasure, P ω := by
  let U : Set BenchmarkSpace := {x | ¬ P (true, x)} ∪ {x | ¬ P (false, x)}
  have hU0 : benchmarkMeasure U = 0 := measure_union_null (ae_iff.mp ht) (ae_iff.mp hf)
  let E : Set BenchmarkSpace := toMeasurable benchmarkMeasure U
  have hsub : {ω : MixtureBenchmarkSpace | ¬ P ω} ⊆ Set.univ ×ˢ E := by
    rintro ⟨b, x⟩ hbx
    refine ⟨trivial, subset_toMeasurable benchmarkMeasure U ?_⟩
    cases b
    · exact Or.inr hbx
    · exact Or.inl hbx
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  rw [mixtureBenchmarkMeasure, Measure.prod_prod, measure_toMeasurable, hU0, mul_zero]

/-- Almost sure convergence $S_{xn} / n \to 2$ for the non-independent exchangeable process
`mixtureBenchmarkX` under `mixtureBenchmarkMeasure`. -/
theorem ae_tendsto_partialSum_mixtureBenchmarkX : ∀ᵐ ω ∂mixtureBenchmarkMeasure,
    Tendsto (fun n : ℕ ↦ partialSum mixtureBenchmarkX n ω / (n : ℝ)) atTop (𝓝 2) :=
  ae_mixtureBenchmarkMeasure_of_slices
    ae_tendsto_partialSum_benchmarkX
    (ae_tendsto_benchmark_avg (fun p ↦ if p.1 then (5 / 2 : ℝ) else (3 / 2 : ℝ)) (by norm_num))

/-- Almost sure convergence $S_{yn} / n \to 2$ for the non-independent exchangeable process
`mixtureBenchmarkY` under `mixtureBenchmarkMeasure`. -/
theorem ae_tendsto_partialSum_mixtureBenchmarkY : ∀ᵐ ω ∂mixtureBenchmarkMeasure,
    Tendsto (fun n : ℕ ↦ partialSum mixtureBenchmarkY n ω / (n : ℝ)) atTop (𝓝 2) :=
  ae_mixtureBenchmarkMeasure_of_slices
    ae_tendsto_partialSum_benchmarkY
    (ae_tendsto_benchmark_avg (fun p ↦ if p.2 then (5 / 2 : ℝ) else (3 / 2 : ℝ)) (by norm_num))

/-- Under `mixtureBenchmarkMeasure`, `meanLevelLoss absDiffLoss mixtureBenchmarkX mixtureBenchmarkY`
converges almost surely to a random strictly positive ergodic limit ($1$ on regime `true` and
$1 / 2$ on regime `false`). -/
theorem ae_tendsto_meanLevelLoss_absDiff_mixtureBenchmark :
    ∀ᵐ ω ∂mixtureBenchmarkMeasure, ∃ L₀ > 0,
      Tendsto (fun n ↦ meanLevelLoss absDiffLoss mixtureBenchmarkX mixtureBenchmarkY n ω)
        atTop (𝓝 L₀) := by
  refine ae_mixtureBenchmarkMeasure_of_slices ?_ ?_
  · filter_upwards [ae_tendsto_benchmark_avg
      (fun p ↦ |(if p.1 then (3 : ℝ) else 1) - (if p.2 then 3 else 1)|)
      (by norm_num : _ = (1 : ℝ))] with x hx
    refine ⟨1, zero_lt_one, hx.congr fun n ↦ ?_⟩
    simp only [meanLevelLoss_eq_div, totalLevelLoss_def, absDiffLoss_def,
      mixtureBenchmarkX, mixtureBenchmarkY, ↓reduceIte]
  · filter_upwards [ae_tendsto_benchmark_avg
      (fun p ↦ |(if p.1 then (5 / 2 : ℝ) else (3 / 2 : ℝ)) -
        (if p.2 then (5 / 2 : ℝ) else (3 / 2 : ℝ))|)
      (by norm_num : _ = (1 / 2 : ℝ))] with x hx
    refine ⟨1 / 2, by norm_num, hx.congr fun n ↦ ?_⟩
    simp only [meanLevelLoss_eq_div, totalLevelLoss_def, absDiffLoss_def,
      mixtureBenchmarkX, mixtureBenchmarkY, Bool.false_eq_true, ↓reduceIte]

end MixtureBenchmarkProcess

end Papers.arxiv_2511_14812
