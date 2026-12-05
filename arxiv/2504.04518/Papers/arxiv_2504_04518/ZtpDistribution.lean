module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Helton Saulo, "On the bias of
   the Gini coefficient estimator for zero-truncated Poisson distributions", arXiv:2504.04518
   (v1), https://arxiv.org/abs/2504.04518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic

/-!
# Zero-Truncated Poisson and Size-Biased Distributions

Formalizes Section 2.1 and the size-biased distribution of Section 2.2 of
Roberto Vila and Helton Saulo, *"On the bias of the Gini coefficient estimator for zero-truncated
Poisson distributions"* (`arXiv:2504.04518v1`):

1. **Zero-truncated Poisson (ZTP) distribution**: probability measure `ztpMeasure`, probability
   mass function `ztpPmf`, cumulative distribution function `ztpCdf` in terms
   of the lower incomplete gamma function `TauCeti.lowerIncompleteGamma` and `Real.Gamma`, and
   expected value `ztpExpectedValue` (`\label{cdf-expect}`, bridged to
   `ProbabilityTheory.ztpMean`).
2. **Size-biased ZTP distribution**: probability mass function `ztpSizeBiasedPmf` and probability
   measure `ztpSizeBiasedMeasure`, identified with the `1`-shifted
   Poisson distribution of rate `λ`.

## Main declarations

* `Papers.arxiv_2504_04518.ztpMeasure`, `Papers.arxiv_2504_04518.ztpPmf`,
  `Papers.arxiv_2504_04518.ztpCdf`, `Papers.arxiv_2504_04518.ztpExpectedValue`:
  canonical ZTP measure, PMF, CDF, and expectation.
* `Papers.arxiv_2504_04518.ztpMeasure_real_singleton`,
  `Papers.arxiv_2504_04518.ztpCdf_eq_ite`,
  `Papers.arxiv_2504_04518.ztpExpectedValue_eq`,
  `Papers.arxiv_2504_04518.ztpExpectedValue_eq_ztpMean`:
  PMF, incomplete-gamma CDF, and mean formulas.
* `Papers.arxiv_2504_04518.ztpSizeBiasedPmf`, `Papers.arxiv_2504_04518.ztpSizeBiasedMeasure`,
  `Papers.arxiv_2504_04518.ztpSizeBiasedPmf_eq_mul_div_expectedValue`:
  size-biased ZTP PMF and measure.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - `\label{pmf-def}` (lines 222–232): `ztpPmf`, `ztpMeasure_real_singleton`.
  - `\label{cdf-expect}` (lines 233–253): `ztpCdf_of_lt_one`, `ztpCdf_of_one_le`, `ztpCdf_eq_ite`,
    `ztpExpectedValue_eq`, `ztpExpectedValue_eq_ztpMean`.
  - `\label{de-cdf-X*}` (lines 317–327): `ztpSizeBiasedPmf`, `ztpSizeBiasedMeasure`,
    `ztpSizeBiasedPmf_eq_mul_div_expectedValue`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Section 2.1: Zero-truncated Poisson distribution, CDF, and mean -/

/-- The zero-truncated Poisson (ZTP) probability measure on `ℕ` with real parameter `r > 0`,
defined via `ProbabilityTheory.ztPoissonMeasure r.toNNReal` (which equals
`(poissonMeasure r.toNNReal)[|{0}ᶜ]` for `r > 0`). -/
def ztpMeasure (r : ℝ) : Measure ℕ :=
  ProbabilityTheory.ztPoissonMeasure r.toNNReal

/-- Unfolding lemma for `ztpMeasure`. -/
theorem ztpMeasure_def (r : ℝ) :
    ztpMeasure r = ProbabilityTheory.ztPoissonMeasure r.toNNReal := by rfl

/-- `ztpMeasure r` is a probability measure on `ℕ` for every `r : ℝ`. -/
instance isProbabilityMeasure_ztpMeasure (r : ℝ) :
    IsProbabilityMeasure (ztpMeasure r) := by
  rw [ztpMeasure_def]
  infer_instance

/-- For `0 < r`, `ztpMeasure r` is the Poisson measure of rate `r.toNNReal` conditioned on
`{0}ᶜ`. -/
theorem ztpMeasure_of_pos {r : ℝ} (hr : 0 < r) :
    ztpMeasure r = (ProbabilityTheory.poissonMeasure r.toNNReal)[|{0}ᶜ] := by
  rw [ztpMeasure_def,
    ProbabilityTheory.ztPoissonMeasure_of_ne_zero (Real.toNNReal_pos.mpr hr).ne']

/-- The zero-truncated Poisson probability mass function `P_λ(k)`:
for `k ≥ 1`, `P_λ(k) = (1 / (1 - exp (-λ))) * (exp (-λ) * λ ^ k / k!)`, and `P_λ(0) = 0`. -/
def ztpPmf (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 / (1 - Real.exp (-r)) * (Real.exp (-r) * r ^ k / (k.factorial : ℝ))

/-- Unfolding lemma for `ztpPmf`. -/
theorem ztpPmf_def (r : ℝ) (k : ℕ) :
    ztpPmf r k =
      if k = 0 then 0
      else 1 / (1 - Real.exp (-r)) * (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) := by rfl

@[simp, grind =]
theorem ztpPmf_zero (r : ℝ) : ztpPmf r 0 = 0 := by
  simp [ztpPmf_def]

/-- Explicit PMF formula for `k ≠ 0`. -/
theorem ztpPmf_of_ne_zero (r : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ztpPmf r k = 1 / (1 - Real.exp (-r)) * (Real.exp (-r) * r ^ k / (k.factorial : ℝ)) := by
  simp [ztpPmf_def, hk]

/-- Equivalent algebraic form `ztpPmf r k = r ^ k / (k! * (exp r - 1))` for `0 < r` and `k ≠ 0`. -/
theorem ztpPmf_eq_div_exp_sub_one {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k ≠ 0) :
    ztpPmf r k = r ^ k / ((k.factorial : ℝ) * (Real.exp r - 1)) := by
  rw [ztpPmf_of_ne_zero r hk, Real.exp_neg]
  have hexp : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
  have hsub1 : Real.exp r - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hr.ne']
  have hsub2 : 1 - (Real.exp r)⁻¹ ≠ 0 := by
    rw [← Real.exp_neg, sub_ne_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  field_simp

/-- For `0 < r` and every `k : ℕ`, `ztpPmf r k` is nonnegative. -/
theorem ztpPmf_nonneg {r : ℝ} (hr : 0 < r) (k : ℕ) : 0 ≤ ztpPmf r k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [ztpPmf_of_ne_zero r hk]
    have h1 : 0 < 1 - Real.exp (-r) := by
      rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
      exact hr
    positivity

/-- For `0 < r` and `1 ≤ k`, `ztpPmf r k` is strictly positive. -/
theorem ztpPmf_pos {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) : 0 < ztpPmf r k := by
  have hkne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [ztpPmf_of_ne_zero r hkne]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  positivity

/-- The singleton real mass of `ztpMeasure r` coincides with `ztpPmf r k`. -/
@[simp, grind =]
theorem ztpMeasure_real_singleton {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (ztpMeasure r).real {k} = ztpPmf r k := by
  by_cases hk : k = 0
  · subst hk
    simp [ztpMeasure_def]
  · have hr_nn : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
    have h1 : 1 - Real.exp (-r) ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [ztpMeasure_def, ProbabilityTheory.ztPoissonMeasure_real_singleton_exp_neg hr_nn hk,
      Real.coe_toNNReal r hr.le, ztpPmf_of_ne_zero r hk]
    field_simp [h1, hfac]

/-- The ZTP probability mass function sums to `1` over `ℕ` for `0 < r`. -/
theorem hasSum_ztpPmf {r : ℝ} (hr : 0 < r) : HasSum (ztpPmf r) 1 := by
  have hpo := (hasSum_nat_add_iff' 1).mpr
    (ProbabilityTheory.hasSum_one_poissonMeasure r.toNNReal)
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, Real.coe_toNNReal r hr.le] at hpo
  have h1 : 1 - Real.exp (-r) ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hmul := hpo.mul_left (1 / (1 - Real.exp (-r)))
  rw [one_div_mul_cancel h1] at hmul
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ztpPmf_zero, sub_zero]
  exact hmul.congr_fun fun m ↦ (ztpPmf_of_ne_zero r (Nat.succ_ne_zero m)).symm

/-- Shifted series form `∑' k : ℕ, ztpPmf r (k + 1) = 1` for `0 < r`. -/
theorem tsum_ztpPmf_add_one {r : ℝ} (hr : 0 < r) :
    (∑' k : ℕ, ztpPmf r (k + 1)) = 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_ztpPmf hr)
  simp only [Finset.sum_range_one, ztpPmf_zero, sub_zero] at h
  exact h.tsum_eq

/-- The cumulative distribution function `F_λ(x)` of `X ~ ZTP(λ)`. -/
def ztpCdf (r x : ℝ) : ℝ :=
  ProbabilityTheory.cdf ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) x

/-- Unfolding lemma for `ztpCdf`. -/
theorem ztpCdf_def (r x : ℝ) :
    ztpCdf r x = ProbabilityTheory.cdf ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) x := by rfl

/-- For `0 < r` and `x < 1`, `F_λ(x) = 0`. -/
theorem ztpCdf_of_lt_one {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : x < 1) :
    ztpCdf r x = 0 := by
  have hr_nn : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  rw [ztpCdf_def, ztpMeasure_of_pos hr]
  exact TauCeti.Probability.cdf_map_cast_poissonMeasure_cond_compl_zero_of_lt_one hr_nn hx

/-- For `0 < r` and `1 ≤ x`, `F_λ(x) = 1 - (1 / (1 - exp (-λ))) * (γ(⌊x⌋₊ + 1, λ) / Γ(⌊x⌋₊ +
1))`. -/
theorem ztpCdf_of_one_le {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 1 ≤ x) :
    ztpCdf r x =
      1 - 1 / (1 - Real.exp (-r)) *
        (TauCeti.lowerIncompleteGamma ((⌊x⌋₊ : ℝ) + 1) r / Real.Gamma ((⌊x⌋₊ : ℝ) + 1)) := by
  have hr_nn : r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have h1 : 1 - Real.exp (-r) ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  rw [ztpCdf_def, ztpMeasure_of_pos hr,
    TauCeti.Probability.cdf_map_cast_poissonMeasure_cond_compl_zero hr_nn hx0,
    Real.coe_toNNReal r hr.le, TauCeti.regularizedGamma_eq_div]
  field_simp [h1]
  ring

/-- Piecewise incomplete-gamma representation of the ZTP cumulative distribution function `F_λ(x)`
matching `\label{cdf-expect}` verbatim with integer floor `⌊x⌋`. -/
theorem ztpCdf_eq_ite {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ztpCdf r x =
      if 1 ≤ x then
        1 - 1 / (1 - Real.exp (-r)) *
          (TauCeti.lowerIncompleteGamma ((⌊x⌋ : ℝ) + 1) r / Real.Gamma ((⌊x⌋ : ℝ) + 1))
      else 0 := by
  split_ifs with hx
  · rw [ztpCdf_of_one_le hr hx]
    have hfl : (⌊x⌋ : ℝ) = (⌊x⌋₊ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor (zero_le_one.trans hx), Int.cast_natCast]
    rw [hfl]
  · exact ztpCdf_of_lt_one hr (not_le.mp hx)

/-- Even at `k = 0`, the incomplete-gamma expression
`1 - (1 / (1 - exp (-λ))) * (γ(k + 1, λ) / Γ(k + 1))` agrees with `ztpCdf λ k` for every
`k : ℕ` (used in `\label{pro-1}`). -/
theorem ztpCdf_natCast_eq_lowerIncompleteGamma {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ztpCdf r (k : ℝ) =
      1 - 1 / (1 - Real.exp (-r)) *
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, ztpCdf_of_lt_one hr zero_lt_one, zero_add,
      TauCeti.lowerIncompleteGamma_one hr.le, Real.Gamma_one, div_one]
    have h1 : 1 - Real.exp (-r) ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    field_simp [h1]
    ring
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [ztpCdf_of_one_le hr hk1, Nat.floor_natCast]

/-- For every `m : ℕ` and `0 < r`, `ztpCdf r m` equals the finite sum of `ztpPmf r j` over
`j ∈ Finset.range (m + 1)`. -/
theorem ztpCdf_natCast_eq_sum_range {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ztpCdf r (m : ℝ) = ∑ j ∈ Finset.range (m + 1), ztpPmf r j := by
  rw [ztpCdf_natCast_eq_lowerIncompleteGamma hr m]
  have h1 : 1 - Real.exp (-r) ≠ 0 := by
    rw [sub_ne_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hreg : TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) r / Real.Gamma ((m : ℝ) + 1) =
      TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) r := by
    rw [Nat.cast_succ, ← TauCeti.regularizedGamma_eq_div]
  rw [hreg, TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero m) hr.le]
  conv_rhs => rw [Finset.sum_range_succ', ztpPmf_zero, add_zero]
  have hsum :
      (∑ k ∈ Finset.range (m + 1), r ^ k / (k.factorial : ℝ)) =
        1 + ∑ j ∈ Finset.range m, r ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
  rw [hsum]
  have hsum2 :
      (∑ j ∈ Finset.range m, ztpPmf r (j + 1)) =
        1 / (1 - Real.exp (-r)) * Real.exp (-r) *
          ∑ j ∈ Finset.range m, r ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ztpPmf_of_ne_zero r (Nat.add_one_ne_zero j)]
    ring
  rw [hsum2]
  field_simp [h1]
  ring

/-- The expected value `μ = E[X]` of `X ~ ZTP(λ)`. -/
def ztpExpectedValue (r : ℝ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂ztpMeasure r

/-- Unfolding lemma for `ztpExpectedValue`. -/
theorem ztpExpectedValue_def (r : ℝ) :
    ztpExpectedValue r = ∫ k : ℕ, (k : ℝ) ∂ztpMeasure r := by rfl

/-- Bridge connecting `ztpExpectedValue r` to canonical `ProbabilityTheory.ztpMean r` for
`0 ≤ r`. -/
theorem ztpExpectedValue_eq_ztpMean {r : ℝ} (hr : 0 ≤ r) :
    ztpExpectedValue r = ProbabilityTheory.ztpMean r := by
  rw [ztpExpectedValue_def, ztpMeasure_def,
    ProbabilityTheory.integral_natCast_ztPoissonMeasure, Real.coe_toNNReal r hr]

/-- `Nat.cast : ℕ → ℝ` is integrable against `ztpMeasure r` for every `r : ℝ`. -/
theorem integrable_natCast_ztpMeasure (r : ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (ztpMeasure r) := by
  rw [ztpMeasure_def]
  exact ProbabilityTheory.integrable_natCast_ztPoissonMeasure r.toNNReal

/-- Closed-form expected value `μ = λ / (1 - exp (-λ))` of `X ~ ZTP(λ)`. -/
@[simp, grind =]
theorem ztpExpectedValue_eq {r : ℝ} (hr : 0 < r) :
    ztpExpectedValue r = r / (1 - Real.exp (-r)) := by
  rw [ztpExpectedValue_eq_ztpMean hr.le, ProbabilityTheory.ztpMean_of_pos hr]

/-- For `0 < r`, `0 < ztpExpectedValue r`. -/
theorem ztpExpectedValue_pos {r : ℝ} (hr : 0 < r) : 0 < ztpExpectedValue r := by
  rw [ztpExpectedValue_eq hr]
  have h1 : 0 < 1 - Real.exp (-r) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  positivity

/-! ### Size-biased ZTP distribution -/

/-- The size-biased probability mass function `P_λ^*(k) = exp (-λ) * λ ^ (k - 1) / (k - 1)!`
for `k = 1, 2, ...` and `0` at `k = 0`. -/
def ztpSizeBiasedPmf (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.exp (-r) * r ^ (k - 1) / ((k - 1).factorial : ℝ)

/-- Unfolding lemma for `ztpSizeBiasedPmf`. -/
theorem ztpSizeBiasedPmf_def (r : ℝ) (k : ℕ) :
    ztpSizeBiasedPmf r k =
      if k = 0 then 0 else Real.exp (-r) * r ^ (k - 1) / ((k - 1).factorial : ℝ) := by rfl

@[simp, grind =]
theorem ztpSizeBiasedPmf_zero (r : ℝ) : ztpSizeBiasedPmf r 0 = 0 := by
  simp [ztpSizeBiasedPmf_def]

@[simp, grind =]
theorem ztpSizeBiasedPmf_succ (r : ℝ) (m : ℕ) :
    ztpSizeBiasedPmf r (m + 1) = Real.exp (-r) * r ^ m / (m.factorial : ℝ) := by
  simp [ztpSizeBiasedPmf_def]

/-- For `0 ≤ r` and all `k : ℕ`, `ztpSizeBiasedPmf r k` is nonnegative. -/
theorem ztpSizeBiasedPmf_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ ztpSizeBiasedPmf r k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [ztpSizeBiasedPmf_succ]
    positivity

/-- Size-biased PMF identity `k * P_λ(k) / μ = P_λ^*(k) = exp (-λ) * λ ^ (k - 1) / (k - 1)!`. -/
theorem ztpSizeBiasedPmf_eq_mul_div_expectedValue {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (k : ℝ) * ztpPmf r k / ztpExpectedValue r = ztpSizeBiasedPmf r k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [ztpSizeBiasedPmf_succ, ztpExpectedValue_eq hr,
      ztpPmf_of_ne_zero r (Nat.succ_ne_zero m), Nat.factorial_succ, pow_succ]
    have h1 : 1 - Real.exp (-r) ≠ 0 := by
      rw [sub_ne_zero]
      exact ne_of_gt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, hr.ne', hm, hfac]

/-- Equivalently, `(k : ℝ) * ztpPmf r k = ztpExpectedValue r * ztpSizeBiasedPmf r k`
for `0 < r` and all `k : ℕ`. -/
theorem mul_ztpPmf_eq_expectedValue_mul_sizeBiasedPmf {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (k : ℝ) * ztpPmf r k = ztpExpectedValue r * ztpSizeBiasedPmf r k := by
  have hμ : ztpExpectedValue r ≠ 0 := (ztpExpectedValue_pos hr).ne'
  rw [← ztpSizeBiasedPmf_eq_mul_div_expectedValue hr k, mul_div_cancel₀ _ hμ]

/-- For `0 ≤ r`, `ztpSizeBiasedPmf r` sums to `1` over `ℕ`. -/
theorem hasSum_ztpSizeBiasedPmf {r : ℝ} (hr : 0 ≤ r) :
    HasSum (ztpSizeBiasedPmf r) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, ztpSizeBiasedPmf_zero, sub_zero, ztpSizeBiasedPmf_succ]
  simpa [Real.coe_toNNReal r hr] using
    ProbabilityTheory.hasSum_one_poissonMeasure r.toNNReal

/-- Shifted series form `HasSum (fun m : ℕ ↦ ztpSizeBiasedPmf r (m + 1)) 1` for `0 ≤ r`. -/
theorem hasSum_ztpSizeBiasedPmf_succ {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun m : ℕ ↦ ztpSizeBiasedPmf r (m + 1)) 1 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_ztpSizeBiasedPmf hr)
  simpa only [Finset.sum_range_one, ztpSizeBiasedPmf_zero, sub_zero] using h

/-- The canonical size-biased ZTP probability measure on `ℕ`, defined as the pushforward of
`poissonMeasure r.toNNReal` under `m ↦ m + 1`. -/
def ztpSizeBiasedMeasure (r : ℝ) : Measure ℕ :=
  (ProbabilityTheory.poissonMeasure r.toNNReal).map (· + 1)

/-- Unfolding lemma for `ztpSizeBiasedMeasure`. -/
theorem ztpSizeBiasedMeasure_def (r : ℝ) :
    ztpSizeBiasedMeasure r = (ProbabilityTheory.poissonMeasure r.toNNReal).map (· + 1) := by rfl

/-- `ztpSizeBiasedMeasure r` is a probability measure on `ℕ` for every `r : ℝ`. -/
instance isProbabilityMeasure_ztpSizeBiasedMeasure (r : ℝ) :
    IsProbabilityMeasure (ztpSizeBiasedMeasure r) := by
  rw [ztpSizeBiasedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- Singleton real mass of `ztpSizeBiasedMeasure r` equals `ztpSizeBiasedPmf r k` for `0 ≤ r`. -/
@[simp, grind =]
theorem ztpSizeBiasedMeasure_real_singleton {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (ztpSizeBiasedMeasure r).real {k} = ztpSizeBiasedPmf r k := by
  rw [ztpSizeBiasedMeasure_def, map_measureReal_apply Measurable.of_discrete (.singleton k)]
  cases k with
  | zero =>
    have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {0} = ∅ := by ext m; simp
    simp [hpre]
  | succ m =>
    have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {m + 1} = {m} := by ext j; simp
    rw [hpre, ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal r hr,
      ztpSizeBiasedPmf_succ]

/-- Bochner integral against `ztpSizeBiasedMeasure r` unfolds to the shifted Poisson series
`∑' m : ℕ, ztpSizeBiasedPmf r (m + 1) * f (m + 1)`. -/
theorem integral_ztpSizeBiasedMeasure {r : ℝ} (hr : 0 ≤ r) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂ztpSizeBiasedMeasure r =
      ∑' m : ℕ, ztpSizeBiasedPmf r (m + 1) * f (m + 1) := by
  rw [ztpSizeBiasedMeasure_def,
    integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete,
    ProbabilityTheory.integral_poissonMeasure, Real.coe_toNNReal r hr]
  simp only [smul_eq_mul, ztpSizeBiasedPmf_succ]

end Papers.arxiv_2504_04518

end
