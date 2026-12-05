module

/- Source paper attribution (adapted work):
   Adapted from: Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   "Genuine and spurious bistability in a simple epidemic model with waning immunity",
   arXiv:2511.09196 (v1), https://arxiv.org/abs/2511.09196.
   Copyright (c) 2025 Francesca Scarabel, Harry Coldwell, and Tyler Cassidy,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convolution.Density
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma, Erlang, and Hypoexponential Duration Approximations

This module formalizes the probability distributions and ordinary differential equation kernel
approximations from Sections 3, 3.1, and 3.2 of Francesca Scarabel, Harry Coldwell, and Tyler
Cassidy, *Genuine and spurious bistability in a simple epidemic model with waning immunity*
(`arXiv:2511.09196v1`):

1. **Gamma duration parametrization and integrated survival**: the shape-and-rate parametrization
   `j = τ ^ 2 / σSq`, `b = τ / σSq` of `ProbabilityTheory.gammaMeasure` matching mean `τ` and
   variance `σSq`, together with the survival-integral identity
   `∫ a in Set.Ioi 0, (1 - ∫ s in 0..a, gammaPDFReal j b s) = j / b`.
2. **Erlang approximation and linear-chain derivative recurrence**: half-up integer rounding
   `roundHalfUp j = ⌊j + 1 / 2⌋₊`, exact mean preservation and variance `(j / [j]) * σSq` of
   `erlangApproxMeasure`, boundary values at zero, and the pointwise derivative recurrence for
   integer-shape gamma densities `gammaPDFReal`.
3. **Two-rate hypoexponential moment matching**: the rate family `twoRateFamily j τ` of length
   `twoRateCount j = max ⌈j⌉₊ 2`, strict positivity of all rates for `1 < j` and `0 < τ`, exact
   first- and second-moment matching in both measure and independent-sum random-variable forms, and
   exact reduction to the Erlang distribution at integer shapes `k ≥ 2`.
4. **Hypoexponential stage densities and derivative recurrence**: prefix rate families
   `prefixRates`, stage densities `hypoStagePDF`, convolution integral representation, right-hand
   limits at `0`, the stage-by-stage derivative recurrence on `(0, ∞)`, and the survival-integral
   mean identity for `hypoexponentialPDFReal`.

## Main declarations

* `Papers.arxiv_2511_09196.gammaShapeOfMoments`, `Papers.arxiv_2511_09196.gammaRateOfMoments`,
  `Papers.arxiv_2511_09196.integral_id_gammaMeasure_of_moments`,
  `Papers.arxiv_2511_09196.variance_id_gammaMeasure_of_moments`,
  `Papers.arxiv_2511_09196.integral_survival_gammaPDFReal`
* `Papers.arxiv_2511_09196.roundHalfUp`, `Papers.arxiv_2511_09196.erlangApproxRate`,
  `Papers.arxiv_2511_09196.erlangApproxMeasure`,
  `Papers.arxiv_2511_09196.integral_id_erlangApproxMeasure`,
  `Papers.arxiv_2511_09196.variance_id_erlangApproxMeasure`,
  `Papers.arxiv_2511_09196.variance_id_erlangApproxMeasure_eq_mul`,
  `Papers.arxiv_2511_09196.hasDerivAt_gammaPDFReal_one`,
  `Papers.arxiv_2511_09196.hasDerivAt_gammaPDFReal_nat`
* `Papers.arxiv_2511_09196.twoRateCount`, `Papers.arxiv_2511_09196.twoRateCommon`,
  `Papers.arxiv_2511_09196.twoRateOffset`, `Papers.arxiv_2511_09196.twoRateNu`,
  `Papers.arxiv_2511_09196.twoRateMu`, `Papers.arxiv_2511_09196.twoRateFamily`,
  `Papers.arxiv_2511_09196.twoRateHypoMeasure`, `Papers.arxiv_2511_09196.twoRateOffset_lt_one`,
  `Papers.arxiv_2511_09196.integral_id_twoRateHypoMeasure`,
  `Papers.arxiv_2511_09196.variance_id_twoRateHypoMeasure`,
  `Papers.arxiv_2511_09196.twoRateApprox_first_two_moments`,
  `Papers.arxiv_2511_09196.twoRateHypoMeasure_natCast`
* `Papers.arxiv_2511_09196.prefixRates`, `Papers.arxiv_2511_09196.hypoStagePDF`,
  `Papers.arxiv_2511_09196.hypoStagePDF_succ_of_pos`,
  `Papers.arxiv_2511_09196.tendsto_hypoStagePDF_zero`,
  `Papers.arxiv_2511_09196.hasDerivAt_hypoStagePDF_one`,
  `Papers.arxiv_2511_09196.hasDerivAt_hypoStagePDF_succ`,
  `Papers.arxiv_2511_09196.integral_survival_hypoexponentialPDFReal`

## Source correspondence

* `main.tex`, Section 3 (`\label{Sec:ODEApproximations}`,
  lines 326–335): gamma duration distribution, moment parametrization, and survival integral.
* `main.tex`, Section 3.1 (lines 338–353,
  `\label{Eq:ErlangDerivative}`): Erlang rounding `[j]` with `[0.5] = 1`, mean preservation,
  rounded variance, and Erlang density derivative recurrence.
* `main.tex`, Section 3.2 (lines 379–402,
  `\label{Thm:TwoRateApprox}`): Theorem 3.1 two-rate hypoexponential moment-matching construction
  and stage density recurrence underlying `\label{Eq:InfectedHypoODE}` and
  `\label{Eq:LambdaHypoODE}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal Topology

namespace Papers.arxiv_2511_09196

/-! ### Survival integral helper for laws with densities on `(0, ∞)` -/

private lemma integral_survival_of_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hint : Integrable (fun x : ℝ ↦ x) μ) :
    ∫ a in Ioi 0, (1 - ∫ s in (0 : ℝ)..a, f s) = ∫ x, x ∂μ := by
  have hcdf0 : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def,
      measure_mono_null (fun y hy ↦ not_lt.2 hy) (ae_iff.1 hpos), ENNReal.toReal_zero]
  have hsurv (a : ℝ) : 1 - ∫ s in (0 : ℝ)..a, f s = μ.real {x : ℝ | a < x} := by
    rw [← TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hμ hfm hnn 0 a,
      hcdf0, sub_zero, ← Measure.measureReal_Ioi_eq_one_sub_cdf μ a]
    rfl
  simp_rw [hsurv]
  exact (hint.integral_eq_integral_meas_lt (hpos.mono fun _ hx ↦ hx.le)).symm

/-! ### 1. Gamma distribution moment parametrization and survival integral -/

/-- The shape parameter `τ ^ 2 / σSq` of a gamma distribution with mean `τ` and variance `σSq`. -/
def gammaShapeOfMoments (τ σSq : ℝ) : ℝ := τ ^ 2 / σSq

theorem gammaShapeOfMoments_def (τ σSq : ℝ) : gammaShapeOfMoments τ σSq = τ ^ 2 / σSq := by rfl

/-- The shape parameter `gammaShapeOfMoments τ σSq` is positive for positive mean and variance. -/
theorem gammaShapeOfMoments_pos {τ σSq : ℝ} (hτ : 0 < τ) (hσ : 0 < σSq) :
    0 < gammaShapeOfMoments τ σSq :=
  div_pos (pow_pos hτ 2) hσ

/-- The rate parameter `τ / σSq` of a gamma distribution with mean `τ` and variance `σSq`. -/
def gammaRateOfMoments (τ σSq : ℝ) : ℝ := τ / σSq

theorem gammaRateOfMoments_def (τ σSq : ℝ) : gammaRateOfMoments τ σSq = τ / σSq := by rfl

/-- The rate parameter `gammaRateOfMoments τ σSq` is positive for positive mean and variance. -/
theorem gammaRateOfMoments_pos {τ σSq : ℝ} (hτ : 0 < τ) (hσ : 0 < σSq) :
    0 < gammaRateOfMoments τ σSq :=
  div_pos hτ hσ

/-- A gamma law parametrized by `gammaShapeOfMoments τ σSq` and `gammaRateOfMoments τ σSq` has
mean `τ`. -/
theorem integral_id_gammaMeasure_of_moments {τ σSq : ℝ} (hτ : 0 < τ) (hσ : 0 < σSq) :
    ∫ x, x ∂gammaMeasure (gammaShapeOfMoments τ σSq) (gammaRateOfMoments τ σSq) = τ := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (gammaShapeOfMoments_pos hτ hσ)
    (gammaRateOfMoments_pos hτ hσ), gammaShapeOfMoments_def, gammaRateOfMoments_def]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hσ0 : σSq ≠ 0 := hσ.ne'
  field_simp

/-- A gamma law parametrized by `gammaShapeOfMoments τ σSq` and `gammaRateOfMoments τ σSq` has
variance `σSq`. -/
theorem variance_id_gammaMeasure_of_moments {τ σSq : ℝ} (hτ : 0 < τ) (hσ : 0 < σSq) :
    variance id (gammaMeasure (gammaShapeOfMoments τ σSq) (gammaRateOfMoments τ σSq)) = σSq := by
  rw [TauCeti.Probability.variance_id_gammaMeasure (gammaShapeOfMoments_pos hτ hσ)
    (gammaRateOfMoments_pos hτ hσ), gammaShapeOfMoments_def, gammaRateOfMoments_def]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hσ0 : σSq ≠ 0 := hσ.ne'
  field_simp

/-- A gamma law parametrized by `gammaShapeOfMoments τ σSq` and `gammaRateOfMoments τ σSq` has
second moment `σSq + τ ^ 2`. -/
theorem integral_sq_gammaMeasure_of_moments {τ σSq : ℝ} (hτ : 0 < τ) (hσ : 0 < σSq) :
    ∫ x, x ^ 2 ∂gammaMeasure (gammaShapeOfMoments τ σSq) (gammaRateOfMoments τ σSq) =
      σSq + τ ^ 2 := by
  rw [TauCeti.Probability.integral_sq_gammaMeasure (gammaShapeOfMoments_pos hτ hσ)
    (gammaRateOfMoments_pos hτ hσ), gammaShapeOfMoments_def, gammaRateOfMoments_def]
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hσ0 : σSq ≠ 0 := hσ.ne'
  field_simp
  ring

/-- The integral over `(0, ∞)` of the gamma survival function `1 - ∫ s in 0..a, gammaPDFReal j b s`
equals the mean `j / b`. -/
theorem integral_survival_gammaPDFReal {j b : ℝ} (hj : 0 < j) (hb : 0 < b) :
    ∫ a in Ioi 0, (1 - ∫ s in (0 : ℝ)..a, gammaPDFReal j b s) = j / b := by
  have _ : IsProbabilityMeasure (gammaMeasure j b) := isProbabilityMeasure_gammaMeasure hj hb
  have hint : Integrable (fun x : ℝ ↦ x) (gammaMeasure j b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hj hb 1
  rw [integral_survival_of_eq_withDensity
    (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal j b)
    (measurable_gammaPDFReal j b).aemeasurable
    (Filter.Eventually.of_forall (gammaPDFReal_nonneg hj hb))
    (TauCeti.Probability.ae_pos_gammaMeasure j b) hint,
    TauCeti.Probability.integral_id_gammaMeasure hj hb]

/-- Dividing the gamma kernel `b ^ j * s ^ (j - 1) * exp (-(b * s))` by `Gamma (j - 1)` instead of
`Gamma j` fails to normalize the density on `(0, ∞)` at `j = 3`, `b = 1`. -/
theorem integral_unrepaired_gammaFormula_ne_one :
    (∫ s in Ioi (0 : ℝ),
      (1 : ℝ) ^ (3 : ℝ) * s ^ ((3 : ℝ) - 1) * Real.exp (-((1 : ℝ) * s)) /
        Real.Gamma ((3 : ℝ) - 1)) ≠ 1 := by
  have hval : (∫ s in Ioi (0 : ℝ),
      (1 : ℝ) ^ (3 : ℝ) * s ^ ((3 : ℝ) - 1) * Real.exp (-((1 : ℝ) * s)) /
        Real.Gamma ((3 : ℝ) - 1)) = 2 := by
    have hG2 : Real.Gamma ((3 : ℝ) - 1) = 1 := by norm_num
    have hG3 : Real.Gamma (3 : ℝ) = 2 := by
      have h3 : (3 : ℝ) = (2 : ℕ) + 1 := by norm_num
      rw [h3, Real.Gamma_nat_eq_factorial]
      norm_num
    have hcongr : ∀ s : ℝ,
        (1 : ℝ) ^ (3 : ℝ) * s ^ ((3 : ℝ) - 1) * Real.exp (-((1 : ℝ) * s)) /
          Real.Gamma ((3 : ℝ) - 1) =
        s ^ ((3 : ℝ) - 1) * Real.exp (-((1 : ℝ) * s)) := fun s ↦ by
      rw [one_rpow, one_mul, hG2, div_one]
    simp_rw [hcongr]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3) zero_lt_one, hG3]
    norm_num
  rw [hval]
  norm_num

/-! ### 2. Erlang rounding, moments, and density derivative recurrence -/

/-- Half-up integer rounding `⌊j + 1 / 2⌋₊` on the nonnegative half-line, mapping `1 / 2` to `1`. -/
def roundHalfUp (j : ℝ) : ℕ := ⌊j + 1 / 2⌋₊

theorem roundHalfUp_def (j : ℝ) : roundHalfUp j = ⌊j + 1 / 2⌋₊ := by rfl

/-- Half-up rounding of `1 / 2` equals `1`. -/
theorem roundHalfUp_one_half : roundHalfUp (1 / 2 : ℝ) = 1 := by
  rw [roundHalfUp_def]
  norm_num

@[simp, grind =]
theorem roundHalfUp_natCast (k : ℕ) : roundHalfUp (k : ℝ) = k := by
  rw [roundHalfUp_def, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- Half-up rounding yields at least `1` whenever `1 / 2 ≤ j`. -/
theorem one_le_roundHalfUp {j : ℝ} (hj : 1 / 2 ≤ j) : 1 ≤ roundHalfUp j := by
  rw [roundHalfUp_def, Nat.one_le_floor_iff]
  linarith

private lemma roundHalfUp_cast_pos {j : ℝ} (hj : 1 / 2 ≤ j) : 0 < (roundHalfUp j : ℝ) :=
  Nat.cast_pos.mpr (one_le_roundHalfUp hj)

/-- Rate `(roundHalfUp j : ℝ) / τ` of the mean-matched Erlang approximation. -/
def erlangApproxRate (j τ : ℝ) : ℝ := (roundHalfUp j : ℝ) / τ

theorem erlangApproxRate_def (j τ : ℝ) : erlangApproxRate j τ = (roundHalfUp j : ℝ) / τ := by rfl

@[simp, grind =]
theorem erlangApproxRate_natCast (k : ℕ) (τ : ℝ) :
    erlangApproxRate (k : ℝ) τ = (k : ℝ) / τ := by
  rw [erlangApproxRate_def, roundHalfUp_natCast]

/-- The Erlang approximation rate is positive for `1 / 2 ≤ j` and `0 < τ`. -/
theorem erlangApproxRate_pos {j τ : ℝ} (hj : 1 / 2 ≤ j) (hτ : 0 < τ) :
    0 < erlangApproxRate j τ :=
  div_pos (roundHalfUp_cast_pos hj) hτ

/-- The mean-matched Erlang approximation law with integer shape `roundHalfUp j` and rate
`erlangApproxRate j τ`. -/
def erlangApproxMeasure (j τ : ℝ) : Measure ℝ :=
  gammaMeasure (roundHalfUp j) (erlangApproxRate j τ)

theorem erlangApproxMeasure_def (j τ : ℝ) :
    erlangApproxMeasure j τ = gammaMeasure (roundHalfUp j) (erlangApproxRate j τ) := by rfl

/-- At natural-number shape parameters `j = k`, the Erlang approximation coincides with
`gammaMeasure k (k / τ)`. -/
@[simp, grind =]
theorem erlangApproxMeasure_natCast (k : ℕ) (τ : ℝ) :
    erlangApproxMeasure (k : ℝ) τ = gammaMeasure (k : ℝ) ((k : ℝ) / τ) := by
  rw [erlangApproxMeasure_def, roundHalfUp_natCast, erlangApproxRate_natCast]

/-- For `1 / 2 ≤ j` and `0 < τ`, `erlangApproxMeasure j τ` is a probability measure. -/
theorem isProbabilityMeasure_erlangApproxMeasure {j τ : ℝ} (hj : 1 / 2 ≤ j) (hτ : 0 < τ) :
    IsProbabilityMeasure (erlangApproxMeasure j τ) :=
  isProbabilityMeasure_gammaMeasure (roundHalfUp_cast_pos hj) (erlangApproxRate_pos hj hτ)

/-- The Erlang approximation preserves the mean `τ` whenever `1 / 2 ≤ j` and `0 < τ`. -/
theorem integral_id_erlangApproxMeasure {j τ : ℝ} (hj : 1 / 2 ≤ j) (hτ : 0 < τ) :
    ∫ x, x ∂erlangApproxMeasure j τ = τ := by
  have hr : 0 < (roundHalfUp j : ℝ) := roundHalfUp_cast_pos hj
  rw [erlangApproxMeasure_def,
    TauCeti.Probability.integral_id_gammaMeasure hr (erlangApproxRate_pos hj hτ),
    erlangApproxRate_def]
  have hr0 : (roundHalfUp j : ℝ) ≠ 0 := hr.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  field_simp

/-- The variance of `erlangApproxMeasure j τ` is `τ ^ 2 / roundHalfUp j` for `1 / 2 ≤ j` and
`0 < τ`. -/
theorem variance_id_erlangApproxMeasure {j τ : ℝ} (hj : 1 / 2 ≤ j) (hτ : 0 < τ) :
    variance id (erlangApproxMeasure j τ) = τ ^ 2 / (roundHalfUp j : ℝ) := by
  have hr : 0 < (roundHalfUp j : ℝ) := roundHalfUp_cast_pos hj
  rw [erlangApproxMeasure_def,
    TauCeti.Probability.variance_id_gammaMeasure hr (erlangApproxRate_pos hj hτ),
    erlangApproxRate_def]
  have hr0 : (roundHalfUp j : ℝ) ≠ 0 := hr.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  field_simp

/-- When `j = τ ^ 2 / σSq` with `1 / 2 ≤ j`, `0 < τ`, and `0 < σSq`, the variance of the
mean-matched Erlang approximation is `(j / roundHalfUp j) * σSq`. -/
theorem variance_id_erlangApproxMeasure_eq_mul {j τ σSq : ℝ} (hj : 1 / 2 ≤ j) (hτ : 0 < τ)
    (hσ : 0 < σSq) (hj_eq : j = τ ^ 2 / σSq) :
    variance id (erlangApproxMeasure j τ) = (j / (roundHalfUp j : ℝ)) * σSq := by
  rw [variance_id_erlangApproxMeasure hj hτ]
  have hτSq : τ ^ 2 = j * σSq := ((eq_div_iff hσ.ne').mp hj_eq).symm
  rw [hτSq, div_mul_eq_mul_div]

/-- At `τ = 3` and `σSq = 6` (`j = 3 / 2`, `roundHalfUp j = 2`), the variance of
`erlangApproxMeasure j τ` is `9 / 2` and differs from
`(j ^ 2 / roundHalfUp j ^ 2) * σSq = 27 / 8`. -/
theorem variance_id_erlangApproxMeasure_ne_sq_ratio :
    variance id (erlangApproxMeasure ((3 : ℝ) ^ 2 / 6) 3) ≠
      (((3 : ℝ) ^ 2 / 6) ^ 2 / (roundHalfUp ((3 : ℝ) ^ 2 / 6) : ℝ) ^ 2) * 6 := by
  have hround : roundHalfUp ((3 : ℝ) ^ 2 / 6) = 2 := by
    rw [roundHalfUp_def]
    norm_num
  rw [variance_id_erlangApproxMeasure (by norm_num) (by norm_num), hround]
  norm_num

/-- At `s = 0`, the shape-one gamma (exponential) density evaluates to the rate `b`. -/
theorem gammaPDFReal_one_zero (b : ℝ) : gammaPDFReal 1 b 0 = b := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    TauCeti.Probability.gammaPDFReal_nat_eq le_rfl (le_rfl : (0 : ℝ) ≤ 0)]
  simp

/-- At `s = 0`, the Erlang density of integer shape `i ≥ 2` vanishes. -/
theorem gammaPDFReal_nat_zero {i : ℕ} (hi : 2 ≤ i) (b : ℝ) :
    gammaPDFReal (i : ℝ) b 0 = 0 := by
  rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega : 1 ≤ i) (le_rfl : (0 : ℝ) ≤ 0)]
  have hne : i - 1 ≠ 0 := by omega
  simp [zero_pow hne]

private lemma hasDerivAt_exp_neg_mul (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x))) (Real.exp (-(c * s)) * (-c)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(c * x)) (-c) s := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul c).fun_neg
  exact h1.exp

/-- On `(0, ∞)`, the shape-one gamma density `gammaPDFReal 1 b` satisfies
`d/ds (gammaPDFReal 1 b s) = -b * gammaPDFReal 1 b s`. -/
theorem hasDerivAt_gammaPDFReal_one (b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (gammaPDFReal 1 b) (-b * gammaPDFReal 1 b s) s := by
  have heq : gammaPDFReal 1 b =ᶠ[𝓝 s] fun x ↦ b * Real.exp (-(b * x)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      TauCeti.Probability.gammaPDFReal_nat_eq le_rfl (le_of_lt hx)]
    simp
  have hderiv : HasDerivAt (fun x ↦ b * Real.exp (-(b * x)))
      (-b * (b * Real.exp (-(b * s)))) s := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_exp_neg_mul b s).const_mul b
  rw [heq.self_of_nhds]
  exact hderiv.congr_of_eventuallyEq heq

/-- On `(0, ∞)`, the integer-shape Erlang density `gammaPDFReal i b` (`i ≥ 2`) satisfies the
linear-chain recurrence
`d/ds (gammaPDFReal i b s) = b * (gammaPDFReal (i - 1) b s - gammaPDFReal i b s)`. -/
theorem hasDerivAt_gammaPDFReal_nat {i : ℕ} (hi : 2 ≤ i) (b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (gammaPDFReal (i : ℝ) b)
      (b * (gammaPDFReal ((i - 1 : ℕ) : ℝ) b s - gammaPDFReal (i : ℝ) b s)) s := by
  set k : ℕ := i - 1
  have hk : 1 ≤ k := by omega
  have hik : i = k + 1 := by omega
  have heq : gammaPDFReal (i : ℝ) b =ᶠ[𝓝 s]
      fun x ↦ (b ^ (k + 1) / (k.factorial : ℝ)) * (x ^ k * Real.exp (-(b * x))) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [hik, TauCeti.Probability.gammaPDFReal_nat_eq (by omega : 1 ≤ k + 1) (le_of_lt hx),
      Nat.add_sub_cancel, mul_assoc]
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * s ^ (k - 1)) s := by
    simpa using hasDerivAt_pow k s
  have hprod := (hpow.fun_mul (hasDerivAt_exp_neg_mul b s)).const_mul
    (b ^ (k + 1) / (k.factorial : ℝ))
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hprev := TauCeti.Probability.gammaPDFReal_nat_eq hk (r := b) (le_of_lt hs)
  have hcurr := TauCeti.Probability.gammaPDFReal_nat_eq (k := k + 1) (by omega) (r := b)
    (le_of_lt hs)
  rw [Nat.add_sub_cancel] at hcurr
  change (b ^ (k + 1) / (k.factorial : ℝ)) *
      ((k : ℝ) * s ^ (k - 1) * Real.exp (-(b * s)) + s ^ k * (Real.exp (-(b * s)) * (-b))) =
    b * (gammaPDFReal (k : ℝ) b s - gammaPDFReal (i : ℝ) b s)
  rw [hik, hprev, hcurr]
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk
  rw [hm_eq, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac0 : ((m.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp
  ring

/-! ### 3. Two-rate hypoexponential moment matching -/

/-- Number of exponential stages `max ⌈j⌉₊ 2` in the two-rate hypoexponential approximation. -/
def twoRateCount (j : ℝ) : ℕ := max ⌈j⌉₊ 2

theorem twoRateCount_def (j : ℝ) : twoRateCount j = max ⌈j⌉₊ 2 := by rfl

/-- The stage count `twoRateCount j` is always at least `2`. -/
theorem two_le_twoRateCount (j : ℝ) : 2 ≤ twoRateCount j := le_max_right _ _

/-- The cast stage count `(twoRateCount j : ℝ)` dominates `j`. -/
theorem le_twoRateCount (j : ℝ) : j ≤ (twoRateCount j : ℝ) :=
  (Nat.le_ceil j).trans (Nat.cast_le.mpr (le_max_left _ _))

@[simp, grind =]
theorem twoRateCount_natCast {k : ℕ} (hk : 2 ≤ k) : twoRateCount (k : ℝ) = k := by
  rw [twoRateCount_def, Nat.ceil_natCast, max_eq_left hk]

instance instNonemptyFinTwoRateCount (j : ℝ) : Nonempty (Fin (twoRateCount j)) :=
  Fin.pos_iff_nonempty.mp (lt_of_lt_of_le zero_lt_two (two_le_twoRateCount j))

/-- The common rate `(twoRateCount j : ℝ) / τ` shared by the first `twoRateCount j - 2` stages. -/
def twoRateCommon (j τ : ℝ) : ℝ := (twoRateCount j : ℝ) / τ

theorem twoRateCommon_def (j τ : ℝ) : twoRateCommon j τ = (twoRateCount j : ℝ) / τ := by rfl

/-- Relative mean-offset `√(((n / (2 * j)) * (n - j)))` with `n = twoRateCount j` governing the
final two stage rates. -/
def twoRateOffset (j : ℝ) : ℝ :=
  Real.sqrt (((twoRateCount j : ℝ) / (2 * j)) * ((twoRateCount j : ℝ) - j))

theorem twoRateOffset_def (j : ℝ) :
    twoRateOffset j =
      Real.sqrt (((twoRateCount j : ℝ) / (2 * j)) * ((twoRateCount j : ℝ) - j)) := by
  rfl

/-- Penultimate exponential rate `((τ / n) * (1 + twoRateOffset j))⁻¹` with `n = twoRateCount j`. -/
def twoRateNu (j τ : ℝ) : ℝ := ((τ / (twoRateCount j : ℝ)) * (1 + twoRateOffset j))⁻¹

theorem twoRateNu_def (j τ : ℝ) :
    twoRateNu j τ = ((τ / (twoRateCount j : ℝ)) * (1 + twoRateOffset j))⁻¹ := by rfl

/-- Final exponential rate `((τ / n) * (1 - twoRateOffset j))⁻¹` with `n = twoRateCount j`. -/
def twoRateMu (j τ : ℝ) : ℝ := ((τ / (twoRateCount j : ℝ)) * (1 - twoRateOffset j))⁻¹

theorem twoRateMu_def (j τ : ℝ) :
    twoRateMu j τ = ((τ / (twoRateCount j : ℝ)) * (1 - twoRateOffset j))⁻¹ := by rfl

/-- Rate vector of the two-rate hypoexponential approximation: `twoRateCommon j τ` on the first
`n - 2` coordinates, `twoRateNu j τ` at `n - 2`, and `twoRateMu j τ` at `n - 1`. -/
def twoRateFamily (j τ : ℝ) (i : Fin (twoRateCount j)) : ℝ :=
  if (i : ℕ) < twoRateCount j - 2 then twoRateCommon j τ
  else if (i : ℕ) = twoRateCount j - 2 then twoRateNu j τ
  else twoRateMu j τ

theorem twoRateFamily_def (j τ : ℝ) (i : Fin (twoRateCount j)) :
    twoRateFamily j τ i =
      if (i : ℕ) < twoRateCount j - 2 then twoRateCommon j τ
      else if (i : ℕ) = twoRateCount j - 2 then twoRateNu j τ
      else twoRateMu j τ := by rfl

@[simp, grind =]
theorem twoRateFamily_of_lt {j τ : ℝ} {i : Fin (twoRateCount j)}
    (hi : (i : ℕ) < twoRateCount j - 2) :
    twoRateFamily j τ i = twoRateCommon j τ := by
  rw [twoRateFamily_def, ite_eq_left hi]

@[simp, grind =]
theorem twoRateFamily_of_eq_sub_two {j τ : ℝ} {i : Fin (twoRateCount j)}
    (hi : (i : ℕ) = twoRateCount j - 2) :
    twoRateFamily j τ i = twoRateNu j τ := by
  rw [twoRateFamily_def, ite_eq_right (by omega), ite_eq_left hi]

@[simp, grind =]
theorem twoRateFamily_of_eq_sub_one {j τ : ℝ} {i : Fin (twoRateCount j)}
    (hi : (i : ℕ) = twoRateCount j - 1) :
    twoRateFamily j τ i = twoRateMu j τ := by
  have h2 := two_le_twoRateCount j
  rw [twoRateFamily_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The two-rate hypoexponential probability measure on `ℝ` with rate vector `twoRateFamily j τ`. -/
def twoRateHypoMeasure (j τ : ℝ) : Measure ℝ :=
  TauCeti.Probability.hypoexponentialMeasure (twoRateFamily j τ)

theorem twoRateHypoMeasure_def (j τ : ℝ) :
    twoRateHypoMeasure j τ = TauCeti.Probability.hypoexponentialMeasure (twoRateFamily j τ) := by
  rfl

private lemma twoRateOffset_radicand_nonneg {j : ℝ} (hj : 0 < j) :
    0 ≤ ((twoRateCount j : ℝ) / (2 * j)) * ((twoRateCount j : ℝ) - j) :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (sub_nonneg.mpr (le_twoRateCount j))

private lemma twoRateOffset_sq {j : ℝ} (hj : 0 < j) :
    twoRateOffset j ^ 2 = ((twoRateCount j : ℝ) / (2 * j)) * ((twoRateCount j : ℝ) - j) :=
  Real.sq_sqrt (twoRateOffset_radicand_nonneg hj)

/-- For every shape parameter `1 < j`, the relative offset `twoRateOffset j` is strictly less than
`1`. -/
theorem twoRateOffset_lt_one {j : ℝ} (hj : 1 < j) : twoRateOffset j < 1 := by
  rw [twoRateOffset_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have hj0 : 0 < 2 * j := by linarith
  rw [div_mul_eq_mul_div, div_lt_one hj0]
  by_cases hceil : ⌈j⌉₊ ≤ 2
  · have hcount : twoRateCount j = 2 := by
      rw [twoRateCount_def, max_eq_right hceil]
    rw [hcount]
    push_cast
    linarith
  · push Not at hceil
    have hcount : twoRateCount j = ⌈j⌉₊ := by
      rw [twoRateCount_def, max_eq_left (by omega)]
    rw [hcount]
    set m : ℕ := ⌈j⌉₊
    have hm3 : 3 ≤ m := hceil
    have hjm : ((m - 1 : ℕ) : ℝ) < j := by
      by_contra hle
      push Not at hle
      have hc : ⌈j⌉₊ ≤ m - 1 := Nat.ceil_le.mpr hle
      omega
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hjm
    have hmj : (m : ℝ) - j < 1 := by linarith
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith

/-- The common stage rate `twoRateCommon j τ` is positive whenever `0 < τ`. -/
theorem twoRateCommon_pos (j : ℝ) {τ : ℝ} (hτ : 0 < τ) : 0 < twoRateCommon j τ := by
  rw [twoRateCommon_def]
  have hn : 0 < (twoRateCount j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two (two_le_twoRateCount j))
  exact div_pos hn hτ

/-- The penultimate stage rate `twoRateNu j τ` is positive whenever `0 < τ`. -/
theorem twoRateNu_pos (j : ℝ) {τ : ℝ} (hτ : 0 < τ) : 0 < twoRateNu j τ := by
  rw [twoRateNu_def]
  have hn : 0 < (twoRateCount j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two (two_le_twoRateCount j))
  have hoff : 0 ≤ twoRateOffset j := Real.sqrt_nonneg _
  exact inv_pos.mpr (mul_pos (div_pos hτ hn) (by linarith))

/-- The final stage rate `twoRateMu j τ` is positive whenever `1 < j` and `0 < τ`. -/
theorem twoRateMu_pos {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) : 0 < twoRateMu j τ := by
  rw [twoRateMu_def]
  have hn : 0 < (twoRateCount j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two (two_le_twoRateCount j))
  have hoff : twoRateOffset j < 1 := twoRateOffset_lt_one hj
  exact inv_pos.mpr (mul_pos (div_pos hτ hn) (sub_pos.mpr hoff))

/-- Every rate in `twoRateFamily j τ` is strictly positive when `1 < j` and `0 < τ`. -/
theorem twoRateFamily_pos {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) (i : Fin (twoRateCount j)) :
    0 < twoRateFamily j τ i := by
  rw [twoRateFamily_def]
  split_ifs
  · exact twoRateCommon_pos j hτ
  · exact twoRateNu_pos j hτ
  · exact twoRateMu_pos hj hτ

/-- For `1 < j` and `0 < τ`, `twoRateHypoMeasure j τ` is a probability measure. -/
theorem isProbabilityMeasure_twoRateHypoMeasure {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) :
    IsProbabilityMeasure (twoRateHypoMeasure j τ) :=
  TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure (twoRateFamily_pos hj hτ)

private lemma sum_twoRateFamily_inv_apply (j τ : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin (twoRateCount j), g ((twoRateFamily j τ i)⁻¹) =
      ((twoRateCount j - 2 : ℕ) : ℝ) * g (τ / (twoRateCount j : ℝ)) +
        g ((τ / (twoRateCount j : ℝ)) * (1 + twoRateOffset j)) +
        g ((τ / (twoRateCount j : ℝ)) * (1 - twoRateOffset j)) := by
  set n := twoRateCount j
  have hn : 2 ≤ n := two_le_twoRateCount j
  let iNu : Fin n := ⟨n - 2, by omega⟩
  let iMu : Fin n := ⟨n - 1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n - 2
  have hpart : (Finset.univ : Finset (Fin n)) = insert iMu (insert iNu S) := by
    ext ⟨k, hk⟩
    simp only [S, iMu, iNu, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff, Fin.mk.injEq]
    omega
  have hiMu_not : iMu ∉ insert iNu S := by
    simp only [S, iMu, iNu, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.mk.injEq]
    omega
  have hiNu_not : iNu ∉ S := by
    dsimp only [S, iNu]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcardS : S.card = n - 2 := by
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hiMu_not,
      Finset.card_insert_of_notMem hiNu_not] at hcard
    omega
  rw [hpart, Finset.sum_insert hiMu_not, Finset.sum_insert hiNu_not]
  have hsumS : ∑ i ∈ S, g ((twoRateFamily j τ i)⁻¹) =
      ((n - 2 : ℕ) : ℝ) * g (τ / (n : ℝ)) := by
    have hconst : ∀ i ∈ S, g ((twoRateFamily j τ i)⁻¹) = g (τ / (n : ℝ)) := by
      intro i hi
      have hilt : (i : ℕ) < n - 2 := (Finset.mem_filter.mp hi).2
      rw [twoRateFamily_of_lt hilt, twoRateCommon_def, inv_div]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcardS, nsmul_eq_mul]
  have hNu : g ((twoRateFamily j τ iNu)⁻¹) = g ((τ / (n : ℝ)) * (1 + twoRateOffset j)) := by
    rw [twoRateFamily_of_eq_sub_two rfl, twoRateNu_def, inv_inv]
  have hMu : g ((twoRateFamily j τ iMu)⁻¹) = g ((τ / (n : ℝ)) * (1 - twoRateOffset j)) := by
    rw [twoRateFamily_of_eq_sub_one rfl, twoRateMu_def, inv_inv]
  rw [hsumS, hNu, hMu]
  ring

/-- The two-rate hypoexponential measure `twoRateHypoMeasure j τ` has mean `τ` for `1 < j` and
`0 < τ`. -/
theorem integral_id_twoRateHypoMeasure {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) :
    ∫ x, x ∂twoRateHypoMeasure j τ = τ := by
  rw [twoRateHypoMeasure_def,
    TauCeti.Probability.integral_id_hypoexponentialMeasure (twoRateFamily_pos hj hτ)]
  have hsum := sum_twoRateFamily_inv_apply j τ id
  simp only [id_eq] at hsum
  rw [hsum]
  have hn : 2 ≤ twoRateCount j := two_le_twoRateCount j
  rw [Nat.cast_sub hn]
  have hn0 : (twoRateCount j : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : twoRateCount j ≠ 0)
  push_cast
  field_simp
  ring

/-- The two-rate hypoexponential measure `twoRateHypoMeasure j τ` has variance `τ ^ 2 / j` for
`1 < j` and `0 < τ`. -/
theorem variance_id_twoRateHypoMeasure {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) :
    variance id (twoRateHypoMeasure j τ) = τ ^ 2 / j := by
  rw [twoRateHypoMeasure_def,
    TauCeti.Probability.variance_id_hypoexponentialMeasure (twoRateFamily_pos hj hτ)]
  simp_rw [← inv_pow]
  rw [sum_twoRateFamily_inv_apply j τ (fun u ↦ u ^ 2)]
  have hn : 2 ≤ twoRateCount j := two_le_twoRateCount j
  have hj0 : 0 < j := by linarith
  have hn0 : (twoRateCount j : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : twoRateCount j ≠ 0)
  have halg : ((twoRateCount j - 2 : ℕ) : ℝ) * (τ / (twoRateCount j : ℝ)) ^ 2 +
      ((τ / (twoRateCount j : ℝ)) * (1 + twoRateOffset j)) ^ 2 +
      ((τ / (twoRateCount j : ℝ)) * (1 - twoRateOffset j)) ^ 2 =
      (τ / (twoRateCount j : ℝ)) ^ 2 *
        (((twoRateCount j - 2 : ℕ) : ℝ) + 2 + 2 * twoRateOffset j ^ 2) := by
    ring
  rw [halg, Nat.cast_sub hn, twoRateOffset_sq hj0]
  push_cast
  have hj_ne : j ≠ 0 := hj0.ne'
  field_simp
  ring

/-- The two-rate hypoexponential measure `twoRateHypoMeasure j τ` has second raw moment
`τ ^ 2 / j + τ ^ 2` for `1 < j` and `0 < τ`. -/
theorem integral_sq_twoRateHypoMeasure {j τ : ℝ} (hj : 1 < j) (hτ : 0 < τ) :
    ∫ x, x ^ 2 ∂twoRateHypoMeasure j τ = τ ^ 2 / j + τ ^ 2 := by
  have _ : IsProbabilityMeasure (twoRateHypoMeasure j τ) :=
    isProbabilityMeasure_twoRateHypoMeasure hj hτ
  have hmem : MemLp id 2 (twoRateHypoMeasure j τ) :=
    (memLp_two_iff_integrable_sq measurable_id'.aestronglyMeasurable).mpr <| by
      rw [twoRateHypoMeasure_def]
      exact TauCeti.Probability.integrable_pow_hypoexponentialMeasure (twoRateFamily j τ) 2
  have hvar := variance_eq_sub hmem
  simp only [Pi.pow_apply, id_eq] at hvar
  rw [variance_id_twoRateHypoMeasure hj hτ, integral_id_twoRateHypoMeasure hj hτ] at hvar
  linarith

/-- Concatenating `n = twoRateCount j` independent exponential random variables with rate vector
`twoRateFamily j τ`, where `τ = ∫ ω, X ω ∂P`, `σSq = variance X P`, and `j = τ ^ 2 / σSq > 1`,
produces a hypoexponential random variable with the same mean, variance, and second raw moment as
`X`. -/
theorem twoRateApprox_first_two_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hτ : 0 < ∫ ω, X ω ∂P) (hσ : 0 < variance X P)
    (hj : 1 < (∫ ω, X ω ∂P) ^ 2 / variance X P)
    {E : Fin (twoRateCount ((∫ ω, X ω ∂P) ^ 2 / variance X P)) → Ω → ℝ}
    (hindep : iIndepFun E P)
    (hE : ∀ i, HasLaw (E i)
      (expMeasure (twoRateFamily ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P) i)) P) :
    HasLaw (fun ω ↦ ∑ i, E i ω)
        (twoRateHypoMeasure ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P)) P ∧
      (∫ ω, (∑ i, E i ω) ∂P) = ∫ ω, X ω ∂P ∧
      variance (fun ω ↦ ∑ i, E i ω) P = variance X P ∧
      (∫ ω, (∑ i, E i ω) ^ 2 ∂P) = ∫ ω, X ω ^ 2 ∂P := by
  have hLaw : HasLaw (fun ω ↦ ∑ i, E i ω)
      (twoRateHypoMeasure ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P)) P := by
    rw [twoRateHypoMeasure_def]
    exact hindep.hasLaw_sum_hypoexponentialMeasure hE
  have hdiv : (∫ ω, X ω ∂P) ^ 2 / ((∫ ω, X ω ∂P) ^ 2 / variance X P) = variance X P := by
    have hσ0 : variance X P ≠ 0 := hσ.ne'
    have hτ0 : (∫ ω, X ω ∂P) ≠ 0 := hτ.ne'
    field_simp
  have hmean : (∫ ω, (∑ i, E i ω) ∂P) = ∫ ω, X ω ∂P := by
    calc (∫ ω, (∑ i, E i ω) ∂P)
        = ∫ y, y ∂(P.map fun ω ↦ ∑ i, E i ω) :=
          (integral_map hLaw.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂twoRateHypoMeasure ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P) := by
          rw [hLaw.map_eq]
      _ = ∫ ω, X ω ∂P := integral_id_twoRateHypoMeasure hj hτ
  have hvarY : variance (fun ω ↦ ∑ i, E i ω) P = variance X P := by
    calc variance (fun ω ↦ ∑ i, E i ω) P
        = variance id (P.map fun ω ↦ ∑ i, E i ω) :=
          (variance_map aemeasurable_id hLaw.aemeasurable).symm
      _ = variance id
            (twoRateHypoMeasure ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P)) := by
          rw [hLaw.map_eq]
      _ = (∫ ω, X ω ∂P) ^ 2 / ((∫ ω, X ω ∂P) ^ 2 / variance X P) :=
          variance_id_twoRateHypoMeasure hj hτ
      _ = variance X P := hdiv
  have hsqY : (∫ ω, (∑ i, E i ω) ^ 2 ∂P) = ∫ ω, X ω ^ 2 ∂P := by
    have hsq_map : (∫ ω, (∑ i, E i ω) ^ 2 ∂P) =
        ∫ y, y ^ 2 ∂twoRateHypoMeasure ((∫ ω, X ω ∂P) ^ 2 / variance X P) (∫ ω, X ω ∂P) := by
      have hm : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2)
          (P.map fun ω ↦ ∑ i, E i ω) := by fun_prop
      rw [← hLaw.map_eq]
      exact (integral_map hLaw.aemeasurable hm).symm
    have hvarX := variance_eq_sub hX
    simp only [Pi.pow_apply] at hvarX
    rw [hsq_map, integral_sq_twoRateHypoMeasure hj hτ, hdiv]
    linarith
  exact ⟨hLaw, hmean, hvarY, hsqY⟩

@[simp, grind =]
theorem twoRateOffset_natCast {k : ℕ} (hk : 2 ≤ k) : twoRateOffset (k : ℝ) = 0 := by
  rw [twoRateOffset_def, twoRateCount_natCast hk, sub_self, mul_zero, Real.sqrt_zero]

private lemma twoRateFamily_natCast {k : ℕ} (hk : 2 ≤ k) (τ : ℝ) :
    twoRateFamily (k : ℝ) τ = fun _ ↦ (k : ℝ) / τ := by
  ext i
  rw [twoRateFamily_def]
  split_ifs
  · rw [twoRateCommon_def, twoRateCount_natCast hk]
  · rw [twoRateNu_def, twoRateCount_natCast hk, twoRateOffset_natCast hk, add_zero, mul_one,
      inv_div]
  · rw [twoRateMu_def, twoRateCount_natCast hk, twoRateOffset_natCast hk, sub_zero, mul_one,
      inv_div]

/-- At integer shape `k ≥ 2` and `0 < τ`, the two-rate hypoexponential measure reduces to the
Erlang measure `gammaMeasure k (k / τ)`. -/
theorem twoRateHypoMeasure_natCast {k : ℕ} (hk : 2 ≤ k) {τ : ℝ} (hτ : 0 < τ) :
    twoRateHypoMeasure (k : ℝ) τ = gammaMeasure (k : ℝ) ((k : ℝ) / τ) := by
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [twoRateHypoMeasure_def, twoRateFamily_natCast hk τ,
    TauCeti.Probability.hypoexponentialMeasure_const (div_pos hk_pos hτ),
    Fintype.card_fin, twoRateCount_natCast hk]

/-- When `0 < j ≤ 1` and `0 < τ`, the final rate formula `twoRateMu j τ` is nonpositive and hence
cannot define a positive-rate exponential summand. -/
theorem twoRateMu_nonpos_of_le_one {j τ : ℝ} (hj0 : 0 < j) (hj1 : j ≤ 1) (hτ : 0 < τ) :
    twoRateMu j τ ≤ 0 := by
  have hceil : ⌈j⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hj1)
  have hcount : twoRateCount j = 2 := by
    rw [twoRateCount_def, max_eq_right (by omega)]
  have hoff : 1 ≤ twoRateOffset j := by
    rw [twoRateOffset_def, hcount]
    push_cast
    rw [Real.le_sqrt zero_le_one (mul_nonneg (by positivity) (by linarith)), one_pow,
      div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith
  rw [twoRateMu_def, hcount]
  exact inv_nonpos.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

/-- Every hypoexponential distribution with `n ≥ 2` positive rates satisfies `Var(Y) < (𝔼[Y]) ^ 2`,
so no sum of `n ≥ 2` independent positive-rate exponential variables can match a distribution with
shape ratio `j = (𝔼[X]) ^ 2 / Var(X) ≤ 1`. -/
theorem variance_lt_sq_mean_hypoexponentialMeasure {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) :
    variance id (TauCeti.Probability.hypoexponentialMeasure r) <
      (∫ x, x ∂TauCeti.Probability.hypoexponentialMeasure r) ^ 2 := by
  rw [TauCeti.Probability.variance_id_hypoexponentialMeasure hr,
    TauCeti.Probability.integral_id_hypoexponentialMeasure hr]
  simp_rw [← inv_pow]
  set a : Fin n → ℝ := fun i ↦ (r i)⁻¹
  have ha : ∀ i, 0 < a i := fun i ↦ inv_pos.mpr (hr i)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1]
  have hsq : (∑ i : Fin n, a i) ^ 2 =
      (∑ i : Fin n, a i ^ 2) + ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i * a k := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sq]
  rw [hsq]
  have hcross_pos : 0 < ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, a i * a k := by
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha i).le (ha k).le)
      ⟨i0, Finset.mem_univ i0, ?_⟩
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (ha i0).le (ha k).le)
      ⟨i1, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩, mul_pos (ha i0) (ha i1)⟩
  linarith

/-! ### 4. Hypoexponential stage densities, convolution formula, and derivative recurrence -/

/-- Prefix rate vector `i ↦ r i` of the first `m` stages of an `n`-stage rate family (`m ≤ n`). -/
def prefixRates {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : Fin m → ℝ :=
  fun i ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩

theorem prefixRates_def {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    prefixRates r m hm = fun i ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by rfl

@[simp, grind =]
theorem prefixRates_apply {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    prefixRates r m hm i = r ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by rfl

/-- Real probability density of the sum of the first `m` exponential stages (`m ≤ n`). -/
def hypoStagePDF {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : ℝ → ℝ :=
  TauCeti.Probability.hypoexponentialPDFReal (prefixRates r m hm)

theorem hypoStagePDF_def {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    hypoStagePDF r m hm = TauCeti.Probability.hypoexponentialPDFReal (prefixRates r m hm) := by
  rfl

@[simp, grind =]
theorem hypoStagePDF_self {n : ℕ} (r : Fin n → ℝ) :
    hypoStagePDF r n le_rfl = TauCeti.Probability.hypoexponentialPDFReal r := by
  have hp : prefixRates r n le_rfl = r := by
    ext i
    rfl
  rw [hypoStagePDF_def, hp]

@[simp, grind =]
theorem hypoStagePDF_of_nonpos {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) {x : ℝ}
    (hx : x ≤ 0) : hypoStagePDF r m hm x = 0 :=
  TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ hx

/-- Every stage density `hypoStagePDF r m hm` is nonnegative everywhere. -/
theorem hypoStagePDF_nonneg {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) (x : ℝ) :
    0 ≤ hypoStagePDF r m hm x :=
  TauCeti.Probability.hypoexponentialPDFReal_nonneg _ x

/-- Every stage density `hypoStagePDF r m hm` is continuous on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_hypoStagePDF {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    ContinuousOn (hypoStagePDF r m hm) (Ioi 0) :=
  TauCeti.Probability.continuousOn_hypoexponentialPDFReal _

/-- Every stage density `hypoStagePDF r m hm` is measurable. -/
@[fun_prop]
theorem measurable_hypoStagePDF {n : ℕ} (r : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    Measurable (hypoStagePDF r m hm) :=
  TauCeti.Probability.measurable_hypoexponentialPDFReal _

private lemma hypoStageMeasure_eq_withDensity_ofReal {n m : ℕ} {r : Fin n → ℝ}
    (_hr : ∀ i, 0 < r i) (hm0 : 1 ≤ m) (hm : m ≤ n) :
    TauCeti.Probability.hypoexponentialMeasure (prefixRates r m hm) =
      volume.withDensity fun x ↦ ENNReal.ofReal (hypoStagePDF r m hm x) := by
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity (prefixRates r m hm)]
  congr 1
  ext x
  rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal, ← hypoStagePDF_def]

/-- For `1 ≤ m ≤ n` and positive rates `r`, `hypoStagePDF r m hm` is Lebesgue integrable on `ℝ`. -/
theorem integrable_hypoStagePDF {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) {m : ℕ}
    (hm0 : 1 ≤ m) (hm : m ≤ n) : Integrable (hypoStagePDF r m hm) := by
  have hpr : ∀ i : Fin m, 0 < prefixRates r m hm i := fun _ ↦ hr _
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure (prefixRates r m hm)) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hpr
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (hypoStageMeasure_eq_withDensity_ofReal hr hm0 hm)
    (measurable_hypoStagePDF r m hm).aemeasurable
    (Filter.Eventually.of_forall (hypoStagePDF_nonneg r m hm))

/-- On `(0, ∞)`, the first hypoexponential stage density is the exponential density
`r ⟨0, hm⟩ * exp (-(r ⟨0, hm⟩ * s))`. -/
theorem hypoStagePDF_one_of_pos {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hm : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) :
    hypoStagePDF r 1 hm s = r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * s)) := by
  have hconst : prefixRates r 1 hm = fun _ : Fin 1 ↦ r ⟨0, hm⟩ := by
    ext i
    fin_cases i
    rfl
  rw [hypoStagePDF_def, hconst,
    TauCeti.Probability.hypoexponentialPDFReal_const (hr ⟨0, hm⟩) hs.ne', Fintype.card_fin,
    TauCeti.Probability.gammaPDFReal_nat_eq (k := 1) le_rfl hs.le]
  simp

/-- As `s → 0⁺`, the first hypoexponential stage density tends to the initial rate `r ⟨0, hm⟩`. -/
theorem tendsto_hypoStagePDF_one_zero {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hm : 1 ≤ n) :
    Filter.Tendsto (hypoStagePDF r 1 hm) (𝓝[>] 0) (𝓝 (r ⟨0, hm⟩)) := by
  have heq : (fun s : ℝ ↦ r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * s))) =ᶠ[𝓝[>] 0]
      hypoStagePDF r 1 hm := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hypoStagePDF_one_of_pos hr hm hs).symm
  have hcont : ContinuousAt (fun s : ℝ ↦ r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * s))) 0 := by
    fun_prop
  have htend : Filter.Tendsto (fun s : ℝ ↦ r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * s))) (𝓝[>] 0)
      (𝓝 (r ⟨0, hm⟩)) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq

/-- On `(0, ∞)`, the first hypoexponential stage density satisfies
`d/ds (hypoStagePDF r 1 hm s) = -r ⟨0, hm⟩ * hypoStagePDF r 1 hm s`. -/
theorem hasDerivAt_hypoStagePDF_one {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hm : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (hypoStagePDF r 1 hm) (-r ⟨0, hm⟩ * hypoStagePDF r 1 hm s) s := by
  have heq : hypoStagePDF r 1 hm =ᶠ[𝓝 s]
      fun x ↦ r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * x)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hypoStagePDF_one_of_pos hr hm hx
  have hderiv : HasDerivAt (fun x ↦ r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * x)))
      (-r ⟨0, hm⟩ * (r ⟨0, hm⟩ * Real.exp (-(r ⟨0, hm⟩ * s)))) s := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_exp_neg_mul (r ⟨0, hm⟩) s).const_mul (r ⟨0, hm⟩)
  rw [hypoStagePDF_one_of_pos hr hm hs]
  exact hderiv.congr_of_eventuallyEq heq

private lemma norm_gammaPDFReal_one_le {μ : ℝ} (hμ : 0 < μ) (y : ℝ) :
    ‖gammaPDFReal 1 μ y‖ ≤ μ := by
  rw [Real.norm_of_nonneg (gammaPDFReal_nonneg zero_lt_one hμ y)]
  rcases lt_or_ge y 0 with hy | hy
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hy)]
    exact hμ.le
  · rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      TauCeti.Probability.gammaPDFReal_nat_eq le_rfl hy]
    simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one]
    calc μ * Real.exp (-(μ * y))
        ≤ μ * Real.exp 0 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) hμ.le
      _ = μ := by simp

private lemma convolution_hypoStagePDF_exp_of_pos {n m : ℕ} {r : Fin n → ℝ}
    (hi : 2 ≤ m) (hm : m ≤ n) {s : ℝ} (hs : 0 < s) :
    (hypoStagePDF r (m - 1) (by omega) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        gammaPDFReal 1
          (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩)) s =
      r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ *
        Real.exp (-(r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ * s)) *
        ∫ u in (0 : ℝ)..s,
          hypoStagePDF r (m - 1) (by omega) u *
            Real.exp
              (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ * u) := by
  set μ := r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩
  set f := hypoStagePDF r (m - 1) (by omega)
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hcompl : ∀ u ∉ Icc (0 : ℝ) s, f u * gammaPDFReal 1 μ (s - u) = 0 := by
    intro u hu
    by_cases hu0 : u ≤ 0
    · rw [show f u = 0 from hypoStagePDF_of_nonpos _ _ _ hu0, zero_mul]
    · have hus : s < u := not_le.mp fun hle ↦ hu ⟨(not_le.mp hu0).le, hle⟩
      have hneg : ¬ 0 ≤ s - u := by linarith
      rw [gammaPDFReal, ite_eq_right hneg, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc]
  have hcongr : ∀ u ∈ Ioc (0 : ℝ) s, f u * gammaPDFReal 1 μ (s - u) =
      (μ * Real.exp (-(μ * s))) * (f u * Real.exp (μ * u)) := by
    intro u hu
    have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
    have hexp : -(μ * (s - u)) = -(μ * s) + μ * u := by ring
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      TauCeti.Probability.gammaPDFReal_nat_eq le_rfl hsu]
    simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
      mul_one]
    rw [hexp, Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_const_mul]

/-- Recursive convolution formula for the `m`th hypoexponential stage density (`2 ≤ m ≤ n`) on
`(0, ∞)` in terms of the `(m - 1)`st stage density. -/
theorem hypoStagePDF_succ_of_pos {n m : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hi : 2 ≤ m) (hm : m ≤ n) {s : ℝ} (hs : 0 < s) :
    hypoStagePDF r m hm s =
      r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ *
        Real.exp (-(r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ * s)) *
        ∫ u in (0 : ℝ)..s,
          hypoStagePDF r (m - 1) (by omega) u *
            Real.exp
              (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ * u) := by
  set μ := r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩
  have hμ : 0 < μ := hr _
  set f := hypoStagePDF r (m - 1) (by omega)
  have hf_int : Integrable f := integrable_hypoStagePDF hr (by omega) (by omega)
  have hconv : MeasureTheory.ConvolutionExists f (gammaPDFReal 1 μ)
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ)
      hf_int (measurable_gammaPDFReal 1 μ).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_gammaPDFReal_one_le hμ))
  let eEquiv : Fin (m - 1) ⊕ Fin 1 ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : (m - 1) + 1 = m))
  have hreind : prefixRates r m hm ∘ eEquiv =
      Sum.elim (prefixRates r (m - 1) (by omega)) (fun _ : Fin 1 ↦ μ) := by
    ext x
    cases x with
    | inl j =>
      simp [eEquiv, prefixRates_def]
    | inr j =>
      fin_cases j
      simp [eEquiv, prefixRates_def, μ]
  have hmeas_eq :
      volume.withDensity (fun x ↦ ENNReal.ofReal (hypoStagePDF r m hm x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal
          ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gammaPDFReal 1 μ) x)) := by
    calc volume.withDensity (fun x ↦ ENNReal.ofReal (hypoStagePDF r m hm x))
        = TauCeti.Probability.hypoexponentialMeasure (prefixRates r m hm) :=
          (hypoStageMeasure_eq_withDensity_ofReal hr (by omega) hm).symm
      _ = TauCeti.Probability.hypoexponentialMeasure (prefixRates r m hm ∘ eEquiv) :=
          (TauCeti.Probability.hypoexponentialMeasure_reindex _ eEquiv).symm
      _ = TauCeti.Probability.hypoexponentialMeasure
            (Sum.elim (prefixRates r (m - 1) (by omega)) (fun _ : Fin 1 ↦ μ)) := by
          rw [hreind]
      _ = TauCeti.Probability.hypoexponentialMeasure (prefixRates r (m - 1) (by omega)) ∗
            TauCeti.Probability.hypoexponentialMeasure (fun _ : Fin 1 ↦ μ) :=
          TauCeti.Probability.hypoexponentialMeasure_conv_hypoexponentialMeasure.symm
      _ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∗
            volume.withDensity (fun x ↦ ENNReal.ofReal (gammaPDFReal 1 μ x)) := by
          rw [hypoStageMeasure_eq_withDensity_ofReal hr (by omega) (by omega),
            TauCeti.Probability.hypoexponentialMeasure_of_unique, expMeasure,
            TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
      _ = volume.withDensity (fun x ↦ ENNReal.ofReal
            ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gammaPDFReal 1 μ) x)) :=
          MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
            (measurable_hypoStagePDF _ _ _) (measurable_gammaPDFReal 1 μ)
            (hypoStagePDF_nonneg _ _ _) (gammaPDFReal_nonneg zero_lt_one hμ)
            (Filter.Eventually.of_forall hconv)
  set g : ℝ → ℝ := fun x ↦
    μ * Real.exp (-(μ * x)) * ∫ u in (0 : ℝ)..x, f u * Real.exp (μ * u)
  have hg_cont : Continuous g :=
    Continuous.mul (by fun_prop) (intervalIntegral.continuous_primitive
      (fun a b ↦ hf_int.intervalIntegrable.mul_continuousOn
        (by fun_prop : ContinuousOn (fun u : ℝ ↦ Real.exp (μ * u)) (uIcc a b))) 0)
  have hrestrict_eq :
      (volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (hypoStagePDF r m hm x)) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [← restrict_withDensity measurableSet_Ioi, hmeas_eq, restrict_withDensity measurableSet_Ioi]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [convolution_hypoStagePDF_exp_of_pos hi hm hx]
  have haeENN :
      (fun x ↦ ENNReal.ofReal (hypoStagePDF r m hm x)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x ↦ ENNReal.ofReal (g x) :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_hypoStagePDF _ _ _).ennreal_ofReal.aemeasurable
      hg_cont.measurable.ennreal_ofReal.aemeasurable).1 hrestrict_eq
  have hae_Ioi : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → hypoStagePDF r m hm x = g x := by
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [haeENN, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    have hg0 : 0 ≤ g x :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (mem_Ioi.mp hxpos).le fun u _ ↦
          mul_nonneg (hypoStagePDF_nonneg _ _ _ u) (Real.exp_nonneg _))
    exact (ENNReal.ofReal_eq_ofReal_iff (hypoStagePDF_nonneg _ _ _ x) hg0).mp hx
  have hopen : IsOpen {x : ℝ | 0 < x ∧ hypoStagePDF r m hm x ≠ g x} := by
    have hdiff : ContinuousOn (fun x ↦ hypoStagePDF r m hm x - g x) (Ioi 0) :=
      (continuousOn_hypoStagePDF r m hm).sub hg_cont.continuousOn
    have heq_set : {x : ℝ | 0 < x ∧ hypoStagePDF r m hm x ≠ g x} =
        Ioi 0 ∩ (fun x ↦ hypoStagePDF r m hm x - g x) ⁻¹' ({0}ᶜ) := by
      ext x
      simp [sub_eq_zero]
    rw [heq_set]
    exact hdiff.isOpen_inter_preimage isOpen_Ioi isOpen_compl_singleton
  have hnull : volume {x : ℝ | 0 < x ∧ hypoStagePDF r m hm x ≠ g x} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_Ioi] with x hx hmem
    exact hmem.2 (hx hmem.1)
  have hempty : {x : ℝ | 0 < x ∧ hypoStagePDF r m hm x ≠ g x} = ∅ :=
    (hopen.measure_eq_zero_iff volume).mp hnull
  by_contra hne
  have hmem : s ∈ {x : ℝ | 0 < x ∧ hypoStagePDF r m hm x ≠ g x} := ⟨hs, hne⟩
  rw [hempty] at hmem
  exact hmem

/-- For `2 ≤ m ≤ n` and positive rates `r`, the `m`th hypoexponential stage density tends to `0`
as `s → 0⁺`. -/
theorem tendsto_hypoStagePDF_zero {n m : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hi : 2 ≤ m) (hm : m ≤ n) :
    Filter.Tendsto (hypoStagePDF r m hm) (𝓝[>] 0) (𝓝 0) := by
  set μ := r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩
  set f := hypoStagePDF r (m - 1) (by omega)
  have hf_int : Integrable f := integrable_hypoStagePDF hr (by omega) (by omega)
  set g : ℝ → ℝ := fun x ↦
    μ * Real.exp (-(μ * x)) * ∫ u in (0 : ℝ)..x, f u * Real.exp (μ * u)
  have hg_cont : Continuous g :=
    Continuous.mul (by fun_prop) (intervalIntegral.continuous_primitive
      (fun a b ↦ hf_int.intervalIntegrable.mul_continuousOn
        (by fun_prop : ContinuousOn (fun u : ℝ ↦ Real.exp (μ * u)) (uIcc a b))) 0)
  have hg0 : g 0 = 0 := by simp [g]
  have heq : g =ᶠ[𝓝[>] 0] hypoStagePDF r m hm := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hypoStagePDF_succ_of_pos hr hi hm hs).symm
  have htend : Filter.Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hg0] at htend
  exact htend.congr' heq

/-- On `(0, ∞)`, for `2 ≤ m ≤ n` and positive rates `r`, the `m`th hypoexponential stage density
satisfies the linear-chain derivative recurrence
`d/ds (hypoStagePDF r m hm s) = r_{m-1} * (hypoStagePDF r (m - 1) _ s - hypoStagePDF r m hm s)`. -/
theorem hasDerivAt_hypoStagePDF_succ {n m : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hi : 2 ≤ m) (hm : m ≤ n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (hypoStagePDF r m hm)
      (r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩ *
        (hypoStagePDF r (m - 1) (by omega) s - hypoStagePDF r m hm s)) s := by
  set μ := r ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm⟩
  set f := hypoStagePDF r (m - 1) (by omega)
  have hf_int : Integrable f := integrable_hypoStagePDF hr (by omega) (by omega)
  set A : ℝ → ℝ := fun x ↦ μ * Real.exp (-(μ * x))
  set B : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u * Real.exp (μ * u)
  have heq : hypoStagePDF r m hm =ᶠ[𝓝 s] fun x ↦ A x * B x := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hypoStagePDF_succ_of_pos hr hi hm hx
  have hA : HasDerivAt A (-μ * A s) s := by
    simpa only [A, mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_exp_neg_mul μ s).const_mul μ
  have hint_s : IntervalIntegrable (fun u ↦ f u * Real.exp (μ * u)) volume 0 s :=
    hf_int.intervalIntegrable.mul_continuousOn
      (by fun_prop : ContinuousOn (fun u : ℝ ↦ Real.exp (μ * u)) (uIcc 0 s))
  have hmeas_s : StronglyMeasurableAtFilter (fun u ↦ f u * Real.exp (μ * u)) (𝓝 s) volume := by
    refine StronglyMeasurable.stronglyMeasurableAtFilter ?_
    exact ((measurable_hypoStagePDF _ _ _).mul (by fun_prop)).stronglyMeasurable
  have hcont_s : ContinuousAt (fun u ↦ f u * Real.exp (μ * u)) s :=
    ((continuousOn_hypoStagePDF _ _ _).continuousAt (Ioi_mem_nhds hs)).mul (by fun_prop)
  have hB : HasDerivAt B (f s * Real.exp (μ * s)) s :=
    intervalIntegral.integral_hasDerivAt_right hint_s hmeas_s hcont_s
  have hprod : HasDerivAt (fun x ↦ A x * B x)
      ((-μ * A s) * B s + A s * (f s * Real.exp (μ * s))) s := hA.fun_mul hB
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hexp_cancel : Real.exp (-(μ * s)) * Real.exp (μ * s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hval : hypoStagePDF r m hm s = A s * B s := hypoStagePDF_succ_of_pos hr hi hm hs
  rw [hval]
  calc (-μ * A s) * B s + A s * (f s * Real.exp (μ * s))
      = -μ * (A s * B s) + μ * (Real.exp (-(μ * s)) * Real.exp (μ * s)) * f s := by
        dsimp [A]
        ring
    _ = μ * (f s - A s * B s) := by
        rw [hexp_cancel]
        ring

/-- For any nonempty finite family of positive rates `r`, the integral over `(0, ∞)` of the
hypoexponential survival function `1 - ∫ s in 0..a, hypoexponentialPDFReal r s` equals the mean
`∑ i, (r i)⁻¹`. -/
theorem integral_survival_hypoexponentialPDFReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∫ a in Ioi 0, (1 - ∫ s in (0 : ℝ)..a, TauCeti.Probability.hypoexponentialPDFReal r s) =
      ∑ i, (r i)⁻¹ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.hypoexponentialMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hr
  have hμ : TauCeti.Probability.hypoexponentialMeasure r =
      volume.withDensity fun t ↦
        ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal r t) := by
    rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity r]
    congr 1
    ext t
    exact TauCeti.Probability.hypoexponentialPDF_eq_ofReal r t
  have hint : Integrable (fun x : ℝ ↦ x) (TauCeti.Probability.hypoexponentialMeasure r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_hypoexponentialMeasure r 1
  rw [integral_survival_of_eq_withDensity hμ
    (TauCeti.Probability.measurable_hypoexponentialPDFReal r).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.hypoexponentialPDFReal_nonneg r))
    (TauCeti.Probability.ae_pos_hypoexponentialMeasure r) hint,
    TauCeti.Probability.integral_id_hypoexponentialMeasure hr]

end Papers.arxiv_2511_09196
