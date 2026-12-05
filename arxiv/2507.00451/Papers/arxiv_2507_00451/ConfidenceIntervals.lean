module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.ClopperPearson.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Confidence Intervals for `[0, 1]`-Bounded Bandit Rewards

Formalizes Sections 3.3.1–3.3.5 (`Wilson Score`, `Jeffreys Interval`, `Clopper–Pearson interval`,
`Agresti–Coull interval`, and `Kullback–Leibler Upper Confidence Bound`) plus the `(0, 1)`
zero-pull convention and `α`-monotonicity of Section 4 (`sec:RCP`) from `arXiv:2507.00451v1`
(*Best Agent Identification for General Game Playing*).

## Main declarations

* `Papers.«arxiv-2507.00451».normalCrit`: Standard normal critical value `z_{α/2}` via
  `(gaussianReal 0 1).quantile (1 - α / 2)`.
* `Papers.«arxiv-2507.00451».wilsonBounds`, `Papers.«arxiv-2507.00451».wilsonInterval`: Wilson
  score bounds via `wilsonLower` / `wilsonUpper`, closed-form Equation (1),
  containment of `pHat`, `[0, 1]` bounds, symmetry, and `α`-monotonicity.
* `Papers.«arxiv-2507.00451».jeffreysInterval`: Jeffreys Bayesian credible interval via
  `betaMeasure` quantiles, ordering, `[0, 1]` bounds, and `α`-monotonicity.
* `Papers.«arxiv-2507.00451».clopperPearsonInterval`: Clopper-Pearson exact confidence interval
  with boundary guards, interior closed form, bridge to `Statistics.clopperPearsonLower` /
  `Statistics.clopperPearsonUpper`, `[0, 1]` bounds, ordering, and `α`-monotonicity.
* `Papers.«arxiv-2507.00451».agrestiCoullSampleSize`, `Papers.«arxiv-2507.00451».agrestiCoullProp`,
  `Papers.«arxiv-2507.00451».agrestiCoullFormula`, `Papers.«arxiv-2507.00451».agrestiCoullInterval`:
  Agresti-Coull adjusted sample size, pseudo-count proportion, raw formula, and interval.
* `Papers.«arxiv-2507.00451».klUCBBudget`, `Papers.«arxiv-2507.00451».klUCBLowerSet`,
  `Papers.«arxiv-2507.00451».klUCBUpperSet`, `Papers.«arxiv-2507.00451».klUCBInterval`: Bernoulli
  KL-divergence confidence interval via `InformationTheory.binaryKL` and Binary Pinsker tightness.

## Source correspondence

* Section 3.3.1 (`\label{Wilson Score}`, `\label{Equation:1}`): `normalCrit`, `wilsonBounds`,
  `wilsonInterval`, `wilsonInterval_of_ne_zero`, `wilsonInterval_lower_le_pHat`,
  `pHat_le_wilsonInterval_upper`, `wilsonInterval_mem_Icc`, `wilsonInterval_symm`,
  `wilsonInterval_widen_of_alpha_le`.
* Section 3.3.2 (`\label{Jeffreys Interval}`, `\label{Equation:2}`): `jeffreysInterval`,
  `jeffreysInterval_of_ne_zero`, `jeffreysInterval_lower_le_upper`, `jeffreysInterval_mem_Icc`,
  `jeffreysInterval_widen_of_alpha_le`.
* Section 3.3.3 (`\label{Clopper–Pearson interval}`, `\label{Equation:3}`):
  `clopperPearsonInterval`, `clopperPearsonInterval_of_interior`,
  `clopperPearsonInterval_natCast_eq`, `clopperPearsonInterval_mem_Icc`,
  `clopperPearsonInterval_lower_le_upper`, `clopperPearsonInterval_widen_of_alpha_le`.
* Section 3.3.4 (`\label{Agresti–Coull interval}`, `\label{Equation:4}`): `agrestiCoullSampleSize`,
  `agrestiCoullProp`, `agrestiCoullProp_eq_of_sum`, `agrestiCoullFormula`, `agrestiCoullInterval`,
  `agrestiCoullProp_mem_Icc`, `agrestiCoullInterval_lower_le_upper`, `agrestiCoullInterval_symm`.
* Section 3.3.5 (`\label{Kullback–Leibler Upper Confidence Bound}`): `klUCBBudget`,
  `klUCBLowerSet`, `klUCBUpperSet`, `klUCBInterval`, `klUCBInterval_upper_le_hoeffding`,
  `hoeffding_le_klUCBInterval_lower`.
* Section 4 (`\label{sec:RCP}`) and Section 4.1.2 (`alpha value`): `(0, 1)` zero-pull convention
  and `α`-monotonicity (`normalCrit_antitoneOn`, `wilsonInterval_widen_of_alpha_le`,
  `jeffreysInterval_widen_of_alpha_le`, `clopperPearsonInterval_widen_of_alpha_le`).

## Formalization notes

In `\label{Equation:3}` (`ClopperPearson`), the Beta shape parameters `xHat` and `n - xHat` vanish
at `xHat = 0` and `xHat = n`; `clopperPearsonInterval` incorporates the standard boundary values
`0` (when `xHat ≤ 0`) and `1` (when `n - xHat ≤ 0`) alongside `(0, 1)` at `n = 0`, while
`clopperPearsonInterval_of_interior` recovers the literal two-quantile formula on `0 < xHat < n`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_00451

/-! ### Standard normal critical value -/

/-- Two-sided standard normal critical value `z_{α/2}`, defined as the `(1 - α / 2)`-quantile of
the standard Gaussian probability measure `gaussianReal 0 1`. -/
noncomputable def normalCrit (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α / 2)

theorem normalCrit_def (α : ℝ) : normalCrit α = (gaussianReal 0 1).quantile (1 - α / 2) := by rfl

/-- At significance level `α = 1`, the two-sided standard normal critical value vanishes. -/
@[simp]
theorem normalCrit_one : normalCrit 1 = 0 := by
  rw [normalCrit_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero) ⟨by norm_num, by norm_num⟩

/-- Decreasing the significance level `α` within `(0, 2)` increases `normalCrit α`. -/
theorem normalCrit_antitoneOn : AntitoneOn normalCrit (Ioo 0 2) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rw [normalCrit_def, normalCrit_def]
  exact (gaussianReal 0 1).monotoneOn_quantile ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
    ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩ (by linarith)

/-- Pointwise comparison of `normalCrit` for `0 < α₁ ≤ α₂ < 2`. -/
theorem normalCrit_le_normalCrit {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (hα₂ : α₂ < 2) :
    normalCrit α₂ ≤ normalCrit α₁ :=
  normalCrit_antitoneOn ⟨hα₁, hle.trans_lt hα₂⟩ ⟨hα₁.trans_le hle, hα₂⟩ hle

/-- For `α ∈ (0, 1)`, the standard normal critical value `normalCrit α` is strictly positive. -/
theorem normalCrit_pos {α : ℝ} (hα : α ∈ Ioo 0 1) : 0 < normalCrit α := by
  rw [normalCrit_def, Measure.lt_quantile_iff (gaussianReal 0 1)
    (by linarith [hα.2]) (by linarith [hα.1]),
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  linarith [hα.2]

/-- For `α ∈ (0, 1)`, the standard normal critical value `normalCrit α` is non-negative. -/
theorem normalCrit_nonneg {α : ℝ} (hα : α ∈ Ioo 0 1) : 0 ≤ normalCrit α :=
  (normalCrit_pos hα).le

/-- For `α ∈ (0, 1]`, the standard normal critical value `normalCrit α` is non-negative. -/
theorem normalCrit_nonneg_of_mem_Ioc {α : ℝ} (hα : α ∈ Ioc 0 1) : 0 ≤ normalCrit α := by
  rcases hα.2.eq_or_lt with rfl | hlt
  · simp
  · exact normalCrit_nonneg ⟨hα.1, hlt⟩

/-! ### Wilson score confidence interval -/

/-- Discriminant `z ^ 2 + 4 * ν * pHat * (1 - pHat)` for the Wilson score interval. -/
def wilsonDisc (ν z pHat : ℝ) : ℝ := z ^ 2 + 4 * ν * pHat * (1 - pHat)

theorem wilsonDisc_def (ν z pHat : ℝ) :
    wilsonDisc ν z pHat = z ^ 2 + 4 * ν * pHat * (1 - pHat) := by rfl

/-- Lower Wilson score bound for sample size `ν`, critical value `z`, and proportion `pHat`. -/
noncomputable def wilsonLower (ν z pHat : ℝ) : ℝ :=
  (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))

theorem wilsonLower_def (ν z pHat : ℝ) :
    wilsonLower ν z pHat =
      (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) := by
  rfl

/-- Upper Wilson score bound for sample size `ν`, critical value `z`, and proportion `pHat`. -/
noncomputable def wilsonUpper (ν z pHat : ℝ) : ℝ :=
  (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) + z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))

theorem wilsonUpper_def (ν z pHat : ℝ) :
    wilsonUpper ν z pHat =
      (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) + z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) := by
  rfl

theorem wilsonDisc_pos_of_mem_Icc {ν z pHat : ℝ} (hν : 0 ≤ ν) (hz : 0 < z)
    (hp : pHat ∈ Icc 0 1) : 0 < wilsonDisc ν z pHat := by
  rw [wilsonDisc_def]
  have h1 : 0 < z ^ 2 := sq_pos_of_pos hz
  have h2 : 0 ≤ 4 * ν * pHat * (1 - pHat) := by
    have := hp.1
    have := sub_nonneg.mpr hp.2
    positivity
  linarith

private lemma wilsonDisc_nonneg_of_mem_Icc {ν : ℝ} (hν : 0 ≤ ν) (z : ℝ) {pHat : ℝ}
    (hp : pHat ∈ Icc 0 1) : 0 ≤ wilsonDisc ν z pHat := by
  rw [wilsonDisc_def]
  have := hp.1
  have := sub_nonneg.mpr hp.2
  positivity

private lemma wilsonDisc_one_sub (ν z pHat : ℝ) :
    wilsonDisc ν z (1 - pHat) = wilsonDisc ν z pHat := by
  rw [wilsonDisc_def, wilsonDisc_def]; ring

private lemma wilsonLower_one_sub {ν : ℝ} (hν : 0 < ν) (z pHat : ℝ) :
    wilsonLower ν z (1 - pHat) = 1 - wilsonUpper ν z pHat := by
  rw [wilsonLower_def, wilsonUpper_def, wilsonDisc_one_sub]
  have hd : ν + z ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma wilsonUpper_one_sub {ν : ℝ} (hν : 0 < ν) (z pHat : ℝ) :
    wilsonUpper ν z (1 - pHat) = 1 - wilsonLower ν z pHat := by
  rw [wilsonUpper_def, wilsonLower_def, wilsonDisc_one_sub]
  have hd : ν + z ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma wilsonLower_le_self {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc 0 1) : wilsonLower ν z pHat ≤ pHat := by
  rw [wilsonLower_def]
  have hd : 0 < ν + z ^ 2 := by positivity
  have h2d : 0 < 2 * (ν + z ^ 2) := by positivity
  have hne : ν + z ^ 2 ≠ 0 := hd.ne'
  rw [show (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) =
      (2 * ν * pHat + z ^ 2 - z * √(wilsonDisc ν z pHat)) / (2 * (ν + z ^ 2)) by field_simp,
    div_le_iff₀ h2d]
  suffices z ^ 2 * (1 - 2 * pHat) ≤ z * √(wilsonDisc ν z pHat) by linarith
  rcases le_or_gt (1 - 2 * pHat) 0 with hle | hlt
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hle).trans
      (mul_nonneg hz (Real.sqrt_nonneg _))
  · have hdisc := wilsonDisc_nonneg_of_mem_Icc hν.le z hp
    have hsq : (z ^ 2 * (1 - 2 * pHat)) ^ 2 ≤ (z * √(wilsonDisc ν z pHat)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hdisc, wilsonDisc_def]
      have h1 : 0 ≤ 4 * z ^ 4 * pHat * (1 - pHat) := by
        have := hp.1; have := sub_nonneg.mpr hp.2; positivity
      have h2 : 0 ≤ 4 * ν * z ^ 2 * pHat * (1 - pHat) := by
        have := hp.1; have := sub_nonneg.mpr hp.2; positivity
      have hdiff : z ^ 2 * (z ^ 2 + 4 * ν * pHat * (1 - pHat)) -
          (z ^ 2) ^ 2 * (1 - 2 * pHat) ^ 2 =
          4 * z ^ 4 * pHat * (1 - pHat) + 4 * ν * z ^ 2 * pHat * (1 - pHat) := by ring
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hz (Real.sqrt_nonneg _)) hsq

private lemma self_le_wilsonUpper {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc 0 1) : pHat ≤ wilsonUpper ν z pHat := by
  have hp' : 1 - pHat ∈ Icc 0 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  have h := wilsonLower_le_self hν hz hp'
  rw [wilsonLower_one_sub hν] at h
  linarith

private lemma wilsonLower_nonneg {ν z pHat : ℝ} (hν : 0 < ν) (_hz : 0 ≤ z)
    (hp : pHat ∈ Icc 0 1) : 0 ≤ wilsonLower ν z pHat := by
  rw [wilsonLower_def]
  have hd : 0 < ν + z ^ 2 := by positivity
  have h2d : 0 < 2 * (ν + z ^ 2) := by positivity
  have hne : ν + z ^ 2 ≠ 0 := hd.ne'
  rw [show (ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) - z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) =
      (2 * ν * pHat + z ^ 2 - z * √(wilsonDisc ν z pHat)) / (2 * (ν + z ^ 2)) by field_simp]
  refine div_nonneg (sub_nonneg.mpr ?_) h2d.le
  have hdisc := wilsonDisc_nonneg_of_mem_Icc hν.le z hp
  have hsq : (z * √(wilsonDisc ν z pHat)) ^ 2 ≤ (2 * ν * pHat + z ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdisc, wilsonDisc_def]
    have hdiff : (2 * ν * pHat + z ^ 2) ^ 2 - z ^ 2 * (z ^ 2 + 4 * ν * pHat * (1 - pHat)) =
        4 * ν * pHat ^ 2 * (ν + z ^ 2) := by ring
    have hpos : 0 ≤ 4 * ν * pHat ^ 2 * (ν + z ^ 2) := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by have := hp.1; positivity) hsq

private lemma wilsonUpper_le_one {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z)
    (hp : pHat ∈ Icc 0 1) : wilsonUpper ν z pHat ≤ 1 := by
  have hp' : 1 - pHat ∈ Icc 0 1 := ⟨sub_nonneg.mpr hp.2, by linarith [hp.1]⟩
  have h := wilsonLower_nonneg hν hz hp'
  rw [wilsonLower_one_sub hν] at h
  linarith

private lemma wilsonLower_le_wilsonUpper {ν z pHat : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) :
    wilsonLower ν z pHat ≤ wilsonUpper ν z pHat := by
  rw [wilsonLower_def, wilsonUpper_def]
  have h : 0 ≤ z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2)) :=
    div_nonneg (mul_nonneg hz (Real.sqrt_nonneg _)) (by positivity)
  linarith

private lemma wilson_quadratic_lower_eq_zero {ν z pHat : ℝ} (hν : 0 < ν)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    (ν + z ^ 2) * (wilsonLower ν z pHat) ^ 2 - (2 * ν * pHat + z ^ 2) * wilsonLower ν z pHat +
      ν * pHat ^ 2 = 0 := by
  have hne : ν + z ^ 2 ≠ 0 := by positivity
  set s := √(wilsonDisc ν z pHat)
  have hs : s ^ 2 = z ^ 2 + 4 * ν * pHat * (1 - pHat) := by
    rw [Real.sq_sqrt hd, wilsonDisc_def]
  have h1 : wilsonLower ν z pHat = (2 * ν * pHat + z ^ 2 - z * s) / (2 * (ν + z ^ 2)) := by
    rw [wilsonLower_def]; field_simp; ring
  rw [h1]
  have h0 : (2 * ν * pHat + z ^ 2 - z * s) ^ 2 -
      2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 - z * s) +
      4 * (ν + z ^ 2) * ν * pHat ^ 2 = 0 := by
    rw [show (2 * ν * pHat + z ^ 2 - z * s) ^ 2 -
        2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 - z * s) +
        4 * (ν + z ^ 2) * ν * pHat ^ 2 =
        z ^ 2 * (s ^ 2 - (z ^ 2 + 4 * ν * pHat * (1 - pHat))) by ring, hs, sub_self, mul_zero]
  have h2 : (ν + z ^ 2) * ((2 * ν * pHat + z ^ 2 - z * s) / (2 * (ν + z ^ 2))) ^ 2 -
      (2 * ν * pHat + z ^ 2) * ((2 * ν * pHat + z ^ 2 - z * s) / (2 * (ν + z ^ 2))) +
      ν * pHat ^ 2 =
      ((2 * ν * pHat + z ^ 2 - z * s) ^ 2 -
        2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 - z * s) +
        4 * (ν + z ^ 2) * ν * pHat ^ 2) / (4 * (ν + z ^ 2)) := by
    field_simp; ring
  rw [h2, h0, zero_div]

private lemma wilson_quadratic_upper_eq_zero {ν z pHat : ℝ} (hν : 0 < ν)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    (ν + z ^ 2) * (wilsonUpper ν z pHat) ^ 2 - (2 * ν * pHat + z ^ 2) * wilsonUpper ν z pHat +
      ν * pHat ^ 2 = 0 := by
  have hne : ν + z ^ 2 ≠ 0 := by positivity
  set s := √(wilsonDisc ν z pHat)
  have hs : s ^ 2 = z ^ 2 + 4 * ν * pHat * (1 - pHat) := by
    rw [Real.sq_sqrt hd, wilsonDisc_def]
  have h1 : wilsonUpper ν z pHat = (2 * ν * pHat + z ^ 2 + z * s) / (2 * (ν + z ^ 2)) := by
    rw [wilsonUpper_def]; field_simp; ring
  rw [h1]
  have h0 : (2 * ν * pHat + z ^ 2 + z * s) ^ 2 -
      2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 + z * s) +
      4 * (ν + z ^ 2) * ν * pHat ^ 2 = 0 := by
    rw [show (2 * ν * pHat + z ^ 2 + z * s) ^ 2 -
        2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 + z * s) +
        4 * (ν + z ^ 2) * ν * pHat ^ 2 =
        z ^ 2 * (s ^ 2 - (z ^ 2 + 4 * ν * pHat * (1 - pHat))) by ring, hs, sub_self, mul_zero]
  have h2 : (ν + z ^ 2) * ((2 * ν * pHat + z ^ 2 + z * s) / (2 * (ν + z ^ 2))) ^ 2 -
      (2 * ν * pHat + z ^ 2) * ((2 * ν * pHat + z ^ 2 + z * s) / (2 * (ν + z ^ 2))) +
      ν * pHat ^ 2 =
      ((2 * ν * pHat + z ^ 2 + z * s) ^ 2 -
        2 * (2 * ν * pHat + z ^ 2) * (2 * ν * pHat + z ^ 2 + z * s) +
        4 * (ν + z ^ 2) * ν * pHat ^ 2) / (4 * (ν + z ^ 2)) := by
    field_simp; ring
  rw [h2, h0, zero_div]

private lemma wilson_quadratic_factor {ν z pHat p : ℝ} (hν : 0 < ν)
    (hd : 0 ≤ wilsonDisc ν z pHat) :
    (ν + z ^ 2) * (p - wilsonLower ν z pHat) * (p - wilsonUpper ν z pHat) =
      (ν + z ^ 2) * p ^ 2 - (2 * ν * pHat + z ^ 2) * p + ν * pHat ^ 2 := by
  set L := wilsonLower ν z pHat
  set U := wilsonUpper ν z pHat
  have hne : ν + z ^ 2 ≠ 0 := by positivity
  have hs : (√(wilsonDisc ν z pHat)) ^ 2 = z ^ 2 + 4 * ν * pHat * (1 - pHat) := by
    rw [Real.sq_sqrt hd, wilsonDisc_def]
  have hsum : L + U = (2 * ν * pHat + z ^ 2) / (ν + z ^ 2) := by
    dsimp [L, U]; rw [wilsonLower_def, wilsonUpper_def]; field_simp; ring
  have hprod : L * U = ν * pHat ^ 2 / (ν + z ^ 2) := by
    dsimp [L, U]; rw [wilsonLower_def, wilsonUpper_def]
    have hmul : ((ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) -
          z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))) *
        ((ν * pHat + z ^ 2 / 2) / (ν + z ^ 2) +
          z * √(wilsonDisc ν z pHat) / (2 * (ν + z ^ 2))) =
        ((2 * ν * pHat + z ^ 2) ^ 2 - z ^ 2 * (√(wilsonDisc ν z pHat)) ^ 2) /
          (4 * (ν + z ^ 2) ^ 2) := by
      field_simp; ring
    rw [hmul, hs]
    field_simp; ring
  calc (ν + z ^ 2) * (p - L) * (p - U)
      = (ν + z ^ 2) * (p ^ 2 - (L + U) * p + L * U) := by ring
    _ = (ν + z ^ 2) * p ^ 2 - (ν + z ^ 2) * (L + U) * p + (ν + z ^ 2) * (L * U) := by ring
    _ = (ν + z ^ 2) * p ^ 2 - (2 * ν * pHat + z ^ 2) * p + ν * pHat ^ 2 := by
        rw [hsum, hprod, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

private lemma wilson_mem_Icc_of_quadratic_eq_zero {ν z₁ z₂ pHat p : ℝ} (hν : 0 < ν)
    (hpHat : pHat ∈ Icc 0 1) (hz₂ : 0 ≤ z₂) (hle : z₂ ≤ z₁) (hp : p ∈ Icc 0 1)
    (hq : (ν + z₂ ^ 2) * p ^ 2 - (2 * ν * pHat + z₂ ^ 2) * p + ν * pHat ^ 2 = 0) :
    wilsonLower ν z₁ pHat ≤ p ∧ p ≤ wilsonUpper ν z₁ pHat := by
  have hz₁ : 0 ≤ z₁ := hz₂.trans hle
  have hd₁ := wilsonDisc_nonneg_of_mem_Icc hν.le z₁ hpHat
  have hfac := wilson_quadratic_factor (p := p) hν hd₁
  have hle0 : (ν + z₁ ^ 2) * p ^ 2 - (2 * ν * pHat + z₁ ^ 2) * p + ν * pHat ^ 2 ≤ 0 := by
    have heq : (ν + z₁ ^ 2) * p ^ 2 - (2 * ν * pHat + z₁ ^ 2) * p + ν * pHat ^ 2 =
        ((ν + z₂ ^ 2) * p ^ 2 - (2 * ν * pHat + z₂ ^ 2) * p + ν * pHat ^ 2) -
          (z₁ ^ 2 - z₂ ^ 2) * (p * (1 - p)) := by ring
    rw [heq, hq, zero_sub]
    have hzsq : 0 ≤ z₁ ^ 2 - z₂ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hle)
    have hp1 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    linarith [mul_nonneg hzsq hp1]
  rw [← hfac] at hle0
  have hprod : (p - wilsonLower ν z₁ pHat) * (p - wilsonUpper ν z₁ pHat) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rwa [mul_assoc] at hle0) (by positivity)
  have hLU := wilsonLower_le_wilsonUpper (pHat := pHat) hν hz₁
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : p - wilsonLower ν z₁ pHat < 0 := sub_neg.mpr hlt
    have h2 : p - wilsonUpper ν z₁ pHat < 0 := sub_neg.mpr (hlt.trans_le hLU)
    linarith [mul_pos_of_neg_of_neg h1 h2]
  · by_contra hlt; push Not at hlt
    have h1 : 0 < p - wilsonLower ν z₁ pHat := sub_pos.mpr (hLU.trans_lt hlt)
    have h2 : 0 < p - wilsonUpper ν z₁ pHat := sub_pos.mpr hlt
    linarith [mul_pos h1 h2]

private lemma antitoneOn_wilsonLower_z {ν pHat z₂ z₁ : ℝ} (hν : 0 < ν)
    (hp : pHat ∈ Icc 0 1) (hz₂ : 0 ≤ z₂) (_hz₁ : 0 ≤ z₁) (hle : z₂ ≤ z₁) :
    wilsonLower ν z₁ pHat ≤ wilsonLower ν z₂ pHat := by
  have hd₂ := wilsonDisc_nonneg_of_mem_Icc hν.le z₂ hp
  have hp2 : wilsonLower ν z₂ pHat ∈ Icc 0 1 :=
    ⟨wilsonLower_nonneg hν hz₂ hp,
      (wilsonLower_le_wilsonUpper hν hz₂).trans (wilsonUpper_le_one hν hz₂ hp)⟩
  exact (wilson_mem_Icc_of_quadratic_eq_zero hν hp hz₂ hle hp2
    (wilson_quadratic_lower_eq_zero hν hd₂)).1

private lemma monotoneOn_wilsonUpper_z {ν pHat z₂ z₁ : ℝ} (hν : 0 < ν)
    (hp : pHat ∈ Icc 0 1) (hz₂ : 0 ≤ z₂) (_hz₁ : 0 ≤ z₁) (hle : z₂ ≤ z₁) :
    wilsonUpper ν z₂ pHat ≤ wilsonUpper ν z₁ pHat := by
  have hd₂ := wilsonDisc_nonneg_of_mem_Icc hν.le z₂ hp
  have hp2 : wilsonUpper ν z₂ pHat ∈ Icc 0 1 :=
    ⟨(wilsonLower_nonneg hν hz₂ hp).trans (wilsonLower_le_wilsonUpper hν hz₂),
      wilsonUpper_le_one hν hz₂ hp⟩
  exact (wilson_mem_Icc_of_quadratic_eq_zero hν hp hz₂ hle hp2
    (wilson_quadratic_upper_eq_zero hν hd₂)).2

/-- Algebraic Wilson score bounds `(b⁻, b⁺)` parameterized directly by critical value `z : ℝ`,
expressed via `wilsonLower` and `wilsonUpper` when `n ≠ 0` and returning `(0, 1)` when `n = 0`. -/
noncomputable def wilsonBounds (pHat : ℝ) (n : ℕ) (z : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 1)
  else (wilsonLower (n : ℝ) z pHat, wilsonUpper (n : ℝ) z pHat)

theorem wilsonBounds_def (pHat : ℝ) (n : ℕ) (z : ℝ) :
    wilsonBounds pHat n z =
      if n = 0 then (0, 1)
      else (wilsonLower (n : ℝ) z pHat, wilsonUpper (n : ℝ) z pHat) := by
  rfl

@[simp]
theorem wilsonBounds_zero (pHat z : ℝ) : wilsonBounds pHat 0 z = (0, 1) := by simp [wilsonBounds]

/-- Closed-form Wilson score bounds (Equation (1)) for positive sample size `n ≠ 0`. -/
theorem wilsonBounds_of_ne_zero (pHat : ℝ) {n : ℕ} (hn : n ≠ 0) (z : ℝ) :
    wilsonBounds pHat n z =
      ((pHat + z ^ 2 / (2 * (n : ℝ)) -
          z * √(pHat * (1 - pHat) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2))) / (1 + z ^ 2 / (n : ℝ)),
       (pHat + z ^ 2 / (2 * (n : ℝ)) +
          z * √(pHat * (1 - pHat) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2))) /
        (1 + z ^ 2 / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt : √(wilsonDisc (n : ℝ) z pHat) =
      (2 * (n : ℝ)) * √(pHat * (1 - pHat) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) := by
    rw [wilsonDisc_def, show z ^ 2 + 4 * (n : ℝ) * pHat * (1 - pHat) =
        (2 * (n : ℝ)) ^ 2 * (pHat * (1 - pHat) / (n : ℝ) + z ^ 2 / (4 * (n : ℝ) ^ 2)) by
      field_simp; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [wilsonBounds_def, ite_eq_right hn, wilsonLower_def, wilsonUpper_def, hsqrt]
  have hd : (n : ℝ) + z ^ 2 ≠ 0 := by nlinarith [sq_nonneg z]
  have h1d : 1 + z ^ 2 / (n : ℝ) ≠ 0 := by positivity
  ext <;> dsimp <;> field_simp

/-- Reflection symmetry of `wilsonBounds` under `pHat ↦ 1 - pHat`. -/
theorem wilsonBounds_symm (pHat : ℝ) (n : ℕ) (z : ℝ) :
    wilsonBounds (1 - pHat) n z =
      (1 - (wilsonBounds pHat n z).2, 1 - (wilsonBounds pHat n z).1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [wilsonBounds_def, hn, ↓reduceIte, wilsonLower_one_sub hn_pos,
      wilsonUpper_one_sub hn_pos]

private lemma wilsonBounds_neg_z (pHat : ℝ) {n : ℕ} (hn : n ≠ 0) (z : ℝ) :
    wilsonBounds pHat n (-z) = ((wilsonBounds pHat n z).2, (wilsonBounds pHat n z).1) := by
  rw [wilsonBounds_of_ne_zero _ hn, wilsonBounds_of_ne_zero _ hn]
  ext <;> dsimp <;> ring

/-- Both endpoints of `wilsonBounds` always lie in `[0, 1]` whenever `pHat ∈ [0, 1]`. -/
theorem wilsonBounds_mem_Icc {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) (z : ℝ) :
    (wilsonBounds pHat n z).1 ∈ Icc 0 1 ∧ (wilsonBounds pHat n z).2 ∈ Icc 0 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnonneg : ∀ w : ℝ, 0 ≤ w →
        (wilsonBounds pHat n w).1 ∈ Icc 0 1 ∧ (wilsonBounds pHat n w).2 ∈ Icc 0 1 := by
      intro w hw
      simp only [wilsonBounds_def, hn, ↓reduceIte]
      exact ⟨⟨wilsonLower_nonneg hn_pos hw hp,
          (wilsonLower_le_wilsonUpper hn_pos hw).trans (wilsonUpper_le_one hn_pos hw hp)⟩,
        ⟨(wilsonLower_nonneg hn_pos hw hp).trans (wilsonLower_le_wilsonUpper hn_pos hw),
          wilsonUpper_le_one hn_pos hw hp⟩⟩
    rcases le_or_gt 0 z with hz | hz
    · exact hnonneg z hz
    · have hswap := hnonneg (-z) (neg_nonneg.mpr hz.le)
      rw [wilsonBounds_neg_z _ hn] at hswap
      exact ⟨hswap.2, hswap.1⟩

/-- For `pHat ∈ [0, 1]` and `0 ≤ z`, the lower Wilson bound does not exceed `pHat`. -/
theorem wilsonBounds_lower_le_pHat {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) : (wilsonBounds pHat n z).1 ≤ pHat := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact hp.1
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simpa [wilsonBounds_def, hn] using wilsonLower_le_self hn_pos hz hp

/-- For `pHat ∈ [0, 1]` and `0 ≤ z`, `pHat` does not exceed the upper Wilson bound. -/
theorem pHat_le_wilsonBounds_upper {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) : pHat ≤ (wilsonBounds pHat n z).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact hp.2
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simpa [wilsonBounds_def, hn] using self_le_wilsonUpper hn_pos hz hp

/-- Wilson score confidence interval `(b⁻, b⁺)` for empirical success proportion `pHat`, sample
size `n`, and significance level `α`, returning `(0, 1)` when `n = 0`. -/
noncomputable def wilsonInterval (pHat : ℝ) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  wilsonBounds pHat n (normalCrit α)

theorem wilsonInterval_def (pHat : ℝ) (n : ℕ) (α : ℝ) :
    wilsonInterval pHat n α = wilsonBounds pHat n (normalCrit α) := by rfl

@[simp]
theorem wilsonInterval_zero (pHat α : ℝ) : wilsonInterval pHat 0 α = (0, 1) := by
  simp [wilsonInterval]

/-- Closed-form Wilson score interval for positive sample size `n ≠ 0`. -/
theorem wilsonInterval_of_ne_zero (pHat : ℝ) {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    wilsonInterval pHat n α =
      ((pHat + (normalCrit α) ^ 2 / (2 * (n : ℝ)) -
          normalCrit α *
            √(pHat * (1 - pHat) / (n : ℝ) + (normalCrit α) ^ 2 / (4 * (n : ℝ) ^ 2))) /
        (1 + (normalCrit α) ^ 2 / (n : ℝ)),
       (pHat + (normalCrit α) ^ 2 / (2 * (n : ℝ)) +
          normalCrit α *
            √(pHat * (1 - pHat) / (n : ℝ) + (normalCrit α) ^ 2 / (4 * (n : ℝ) ^ 2))) /
        (1 + (normalCrit α) ^ 2 / (n : ℝ))) :=
  wilsonBounds_of_ne_zero pHat hn (normalCrit α)

/-- For `pHat ∈ [0, 1]` and `0 ≤ normalCrit α`, the lower Wilson bound is at most `pHat`. -/
theorem wilsonInterval_lower_le_pHat {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {α : ℝ}
    (hα : 0 ≤ normalCrit α) : (wilsonInterval pHat n α).1 ≤ pHat :=
  wilsonBounds_lower_le_pHat hp n hα

/-- For `pHat ∈ [0, 1]` and `0 ≤ normalCrit α`, `pHat` is at most the upper Wilson bound. -/
theorem pHat_le_wilsonInterval_upper {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {α : ℝ}
    (hα : 0 ≤ normalCrit α) : pHat ≤ (wilsonInterval pHat n α).2 :=
  pHat_le_wilsonBounds_upper hp n hα

/-- Ordering `b⁻ ≤ b⁺` of the Wilson score interval for `pHat ∈ [0, 1]` and `0 ≤ normalCrit α`. -/
theorem wilsonInterval_lower_le_upper {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {α : ℝ}
    (hα : 0 ≤ normalCrit α) : (wilsonInterval pHat n α).1 ≤ (wilsonInterval pHat n α).2 :=
  (wilsonInterval_lower_le_pHat hp n hα).trans (pHat_le_wilsonInterval_upper hp n hα)

/-- Both endpoints of `wilsonInterval` lie in `[0, 1]` whenever `pHat ∈ [0, 1]`. -/
theorem wilsonInterval_mem_Icc {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) (α : ℝ) :
    (wilsonInterval pHat n α).1 ∈ Icc 0 1 ∧ (wilsonInterval pHat n α).2 ∈ Icc 0 1 :=
  wilsonBounds_mem_Icc hp n (normalCrit α)

/-- Reflection symmetry of `wilsonInterval` under `pHat ↦ 1 - pHat`. -/
theorem wilsonInterval_symm (pHat : ℝ) (n : ℕ) (α : ℝ) :
    wilsonInterval (1 - pHat) n α =
      (1 - (wilsonInterval pHat n α).2, 1 - (wilsonInterval pHat n α).1) :=
  wilsonBounds_symm pHat n (normalCrit α)

/-- Decreasing the significance level `0 < α₁ ≤ α₂ ≤ 1` widens `wilsonInterval` for
`pHat ∈ [0, 1]`. -/
theorem wilsonInterval_widen_of_alpha_le {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) (hα₂ : α₂ ≤ 1) :
    (wilsonInterval pHat n α₁).1 ≤ (wilsonInterval pHat n α₂).1 ∧
      (wilsonInterval pHat n α₂).2 ≤ (wilsonInterval pHat n α₁).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hz₂ : 0 ≤ normalCrit α₂ := normalCrit_nonneg_of_mem_Ioc ⟨hα₁.trans_le hle, hα₂⟩
    have hzle : normalCrit α₂ ≤ normalCrit α₁ :=
      normalCrit_le_normalCrit hα₁ hle (hα₂.trans_lt one_lt_two)
    have hz₁ : 0 ≤ normalCrit α₁ := hz₂.trans hzle
    simp only [wilsonInterval_def, wilsonBounds_def, hn, ↓reduceIte]
    exact ⟨antitoneOn_wilsonLower_z hn_pos hp hz₂ hz₁ hzle,
      monotoneOn_wilsonUpper_z hn_pos hp hz₂ hz₁ hzle⟩

/-! ### Beta-quantile helpers, Jeffreys interval, and Clopper–Pearson interval -/

private lemma betaMeasure_quantile_mem_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ∈ Ioo 0 1) : (betaMeasure a b).quantile u ∈ Icc 0 1 := by
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact Set.ordConnected_Icc.quantile_mem (TauCeti.Probability.ae_mem_Icc_betaMeasure a b) hu.1 hu.2

private lemma cdf_betaMeasure_add_one_left_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    cdf (betaMeasure (a + 1) b) x ≤ cdf (betaMeasure a (b + 1)) x := by
  have ha1 : 0 < a + 1 := by linarith
  have hb1 : 0 < b + 1 := by linarith
  rw [TauCeti.Probability.cdf_betaMeasure_eq ha1 hb x,
    TauCeti.Probability.cdf_betaMeasure_eq ha hb1 x]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ hx0,
      TauCeti.regularizedIncompleteBeta_eq_zero_of_neg _ _ hx0]
  · rcases lt_or_ge 1 x with hx1 | hx1
    · rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha1.le hb hx1.le,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb1 hx1.le]
    · have hdiff :=
        TauCeti.regularizedIncompleteBeta_add_one_right_sub_add_one_left ha.le hb hx0 hx1
      have hG1 : 0 < Real.Gamma (a + b + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma (a + b + 1) / (Real.Gamma (a + 1) * Real.Gamma (b + 1)) :=
        div_pos hG1 (mul_pos (Real.Gamma_pos_of_pos ha1) (Real.Gamma_pos_of_pos hb1))
      have hr : 0 ≤ x ^ a * (1 - x) ^ b :=
        mul_nonneg (Real.rpow_nonneg hx0 a) (Real.rpow_nonneg (sub_nonneg.mpr hx1) b)
      linarith [mul_nonneg hG2.le hr]

/-- Jeffreys Bayesian credible interval `(b⁻, b⁺)` for cumulative reward `xHat` over `n` trials at
significance level `α`, returning `(0, 1)` when `n = 0` and the `α / 2` and `1 - α / 2` quantiles
of `betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)` when `n ≥ 1`. -/
noncomputable def jeffreysInterval (xHat : ℝ) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 1)
  else
    ((betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (α / 2),
     (betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (1 - α / 2))

theorem jeffreysInterval_def (xHat : ℝ) (n : ℕ) (α : ℝ) :
    jeffreysInterval xHat n α =
      if n = 0 then (0, 1)
      else
        ((betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (α / 2),
         (betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (1 - α / 2)) := by rfl

@[simp]
theorem jeffreysInterval_zero (xHat α : ℝ) : jeffreysInterval xHat 0 α = (0, 1) := by
  simp [jeffreysInterval]

/-- Closed-form Jeffreys credible interval for positive sample size `n ≠ 0`. -/
theorem jeffreysInterval_of_ne_zero (xHat : ℝ) {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    jeffreysInterval xHat n α =
      ((betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (α / 2),
       (betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).quantile (1 - α / 2)) := by
  simp [jeffreysInterval, hn]

/-- Ordering `b⁻ ≤ b⁺` of the Jeffreys interval for `α ∈ (0, 1)`. -/
theorem jeffreysInterval_lower_le_upper (xHat : ℝ) (n : ℕ) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    (jeffreysInterval xHat n α).1 ≤ (jeffreysInterval xHat n α).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · rw [jeffreysInterval_of_ne_zero _ hn]
    exact (betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)).monotoneOn_quantile
      ⟨by linarith [hα.1], by linarith [hα.2]⟩
      ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])

/-- For `0 ≤ xHat ≤ n` and `α ∈ (0, 1)`, both endpoints of `jeffreysInterval` lie in `[0, 1]`. -/
theorem jeffreysInterval_mem_Icc {xHat : ℝ} {n : ℕ} {α : ℝ} (hx0 : 0 ≤ xHat)
    (hxn : xHat ≤ (n : ℝ)) (hα : α ∈ Ioo 0 1) :
    (jeffreysInterval xHat n α).1 ∈ Icc 0 1 ∧ (jeffreysInterval xHat n α).2 ∈ Icc 0 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [jeffreysInterval_of_ne_zero _ hn]
    exact ⟨betaMeasure_quantile_mem_Icc (by linarith) (by linarith)
        ⟨by linarith [hα.1], by linarith [hα.2]⟩,
      betaMeasure_quantile_mem_Icc (by linarith) (by linarith)
        ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩

/-- Decreasing the significance level `0 < α₁ ≤ α₂ < 1` widens `jeffreysInterval`. -/
theorem jeffreysInterval_widen_of_alpha_le (xHat : ℝ) (n : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hle : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    (jeffreysInterval xHat n α₁).1 ≤ (jeffreysInterval xHat n α₂).1 ∧
      (jeffreysInterval xHat n α₂).2 ≤ (jeffreysInterval xHat n α₁).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [jeffreysInterval_of_ne_zero _ hn, jeffreysInterval_of_ne_zero _ hn]
    set μ := betaMeasure (xHat + 1 / 2) ((n : ℝ) - xHat + 1 / 2)
    refine ⟨μ.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_,
      μ.monotoneOn_quantile ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_⟩ <;> linarith

/-- Clopper-Pearson exact confidence interval `(b⁻, b⁺)` for cumulative reward `xHat` over `n`
trials at significance level `α`, returning `(0, 1)` when `n = 0` and guarding the degenerate
boundary shapes `xHat ≤ 0` (lower bound `0`) and `(n : ℝ) - xHat ≤ 0` (upper bound `1`). -/
noncomputable def clopperPearsonInterval (xHat : ℝ) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 1)
  else
    (if xHat ≤ 0 then 0 else (betaMeasure xHat ((n : ℝ) - xHat + 1)).quantile (α / 2),
     if (n : ℝ) - xHat ≤ 0 then 1
     else (betaMeasure (xHat + 1) ((n : ℝ) - xHat)).quantile (1 - α / 2))

theorem clopperPearsonInterval_def (xHat : ℝ) (n : ℕ) (α : ℝ) :
    clopperPearsonInterval xHat n α =
      if n = 0 then (0, 1)
      else
        (if xHat ≤ 0 then 0 else (betaMeasure xHat ((n : ℝ) - xHat + 1)).quantile (α / 2),
         if (n : ℝ) - xHat ≤ 0 then 1
         else (betaMeasure (xHat + 1) ((n : ℝ) - xHat)).quantile (1 - α / 2)) := by rfl

@[simp]
theorem clopperPearsonInterval_zero (xHat α : ℝ) : clopperPearsonInterval xHat 0 α = (0, 1) := by
  simp [clopperPearsonInterval]

/-- Unfolding of `clopperPearsonInterval` for `n ≠ 0`. -/
theorem clopperPearsonInterval_of_ne_zero (xHat : ℝ) {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    clopperPearsonInterval xHat n α =
      (if xHat ≤ 0 then 0 else (betaMeasure xHat ((n : ℝ) - xHat + 1)).quantile (α / 2),
       if (n : ℝ) - xHat ≤ 0 then 1
       else (betaMeasure (xHat + 1) ((n : ℝ) - xHat)).quantile (1 - α / 2)) := by
  simp [clopperPearsonInterval, hn]

/-- Interior closed form of `clopperPearsonInterval` when `n ≠ 0` and `0 < xHat < n`. -/
theorem clopperPearsonInterval_of_interior {xHat : ℝ} {n : ℕ} (hn : n ≠ 0) (hx0 : 0 < xHat)
    (hxn : xHat < (n : ℝ)) (α : ℝ) :
    clopperPearsonInterval xHat n α =
      ((betaMeasure xHat ((n : ℝ) - xHat + 1)).quantile (α / 2),
       (betaMeasure (xHat + 1) ((n : ℝ) - xHat)).quantile (1 - α / 2)) := by
  rw [clopperPearsonInterval_of_ne_zero _ hn,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx0),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_pos.mpr hxn))]

private lemma betaMeasure_quantile_eq_inverseRegularizedIncompleteBeta {a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Ioo 0 1) :
    (betaMeasure a b).quantile u = TauCeti.inverseRegularizedIncompleteBeta a b u := by
  have hmono : StrictMonoOn (cdf (betaMeasure a b)) (cdf (betaMeasure a b) ⁻¹' Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [Set.mem_preimage, TauCeti.Probability.cdf_betaMeasure_eq ha hb] at hx hy ⊢
    exact TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
      ⟨((TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mp hx.1).le,
       ((TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mp hx.2).le⟩
      ⟨((TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mp hy.1).le,
       ((TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mp hy.2).le⟩ hxy
  have hcdf : cdf (betaMeasure a b) (TauCeti.inverseRegularizedIncompleteBeta a b u) = u := by
    rw [TauCeti.Probability.cdf_betaMeasure_eq ha hb,
      TauCeti.regularizedIncompleteBeta_inverse ha hb hu.1 hu.2]
  exact Measure.quantile_eq_of_cdf_eq (betaMeasure a b) hmono hcdf hu

/-- For integer success count `k ≤ n` (`n ≠ 0`) and `α ∈ (0, 1)`, `clopperPearsonInterval`
coincides with `(Statistics.clopperPearsonLower k n (α / 2),
Statistics.clopperPearsonUpper k n (α / 2))`. -/
theorem clopperPearsonInterval_natCast_eq {k n : ℕ} (hk : k ≤ n) (hn : n ≠ 0) {α : ℝ}
    (hα : α ∈ Ioo 0 1) :
    clopperPearsonInterval (k : ℝ) n α =
      (Statistics.clopperPearsonLower k n (α / 2), Statistics.clopperPearsonUpper k n (α / 2)) := by
  have hαL : α / 2 ∈ Ioo 0 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hαU : 1 - α / 2 ∈ Ioo 0 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [clopperPearsonInterval_of_ne_zero _ hn, Prod.mk.injEq]
  constructor
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have hk0' : ¬(k : ℝ) ≤ 0 := not_le.mpr (Nat.cast_pos.mpr hk0)
      have hb_pos : 0 < (n : ℝ) - k + 1 := by
        have : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
        linarith
      rw [ite_eq_right hk0', Statistics.clopperPearsonLower_of_pos_of_le hk0 hk,
        betaMeasure_quantile_eq_inverseRegularizedIncompleteBeta (Nat.cast_pos.mpr hk0) hb_pos hαL]
  · rcases hk.eq_or_lt with rfl | hk_lt
    · simp
    · have hnk_pos : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hk_lt)
      rw [ite_eq_right (not_le.mpr hnk_pos), Statistics.clopperPearsonUpper_of_lt hk_lt,
        betaMeasure_quantile_eq_inverseRegularizedIncompleteBeta (by positivity) hnk_pos hαU]

/-- For `0 ≤ xHat ≤ n` and `α ∈ (0, 1)`, both endpoints of `clopperPearsonInterval` lie in
`[0, 1]`. -/
theorem clopperPearsonInterval_mem_Icc {xHat : ℝ} {n : ℕ} {α : ℝ} (hx0 : 0 ≤ xHat)
    (hxn : xHat ≤ (n : ℝ)) (hα : α ∈ Ioo 0 1) :
    (clopperPearsonInterval xHat n α).1 ∈ Icc 0 1 ∧
      (clopperPearsonInterval xHat n α).2 ∈ Icc 0 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [clopperPearsonInterval_of_ne_zero _ hn]
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs with hle
    · simp
    · exact betaMeasure_quantile_mem_Icc (lt_of_not_ge hle) (by linarith)
        ⟨by linarith [hα.1], by linarith [hα.2]⟩
    · simp
    · exact betaMeasure_quantile_mem_Icc (by linarith) (lt_of_not_ge hle)
        ⟨by linarith [hα.2], by linarith [hα.1]⟩

/-- Ordering `b⁻ ≤ b⁺` of `clopperPearsonInterval` for `0 ≤ xHat ≤ n` and `α ∈ (0, 1)`. -/
theorem clopperPearsonInterval_lower_le_upper {xHat : ℝ} {n : ℕ} {α : ℝ} (hx0 : 0 ≤ xHat)
    (hxn : xHat ≤ (n : ℝ)) (hα : α ∈ Ioo 0 1) :
    (clopperPearsonInterval xHat n α).1 ≤ (clopperPearsonInterval xHat n α).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · have hmem := clopperPearsonInterval_mem_Icc hx0 hxn hα
    by_cases hx_pos : xHat ≤ 0
    · simpa [clopperPearsonInterval_of_ne_zero _ hn, hx_pos] using hmem.2.1
    · by_cases hxn_lt : (n : ℝ) - xHat ≤ 0
      · simpa [clopperPearsonInterval_of_ne_zero _ hn, hxn_lt] using hmem.1.2
      · have ha : 0 < xHat := lt_of_not_ge hx_pos
        have hb : 0 < (n : ℝ) - xHat := lt_of_not_ge hxn_lt
        rw [clopperPearsonInterval_of_interior hn ha (sub_pos.mp hb)]
        exact ((betaMeasure xHat ((n : ℝ) - xHat + 1)).monotoneOn_quantile
          ⟨by linarith [hα.1], by linarith [hα.2]⟩
          ⟨by linarith [hα.2], by linarith [hα.1]⟩ (by linarith [hα.2])).trans
          ((Measure.cdf_le_iff_quantile_le _ _).mp (cdf_betaMeasure_add_one_left_le ha hb)
            (1 - α / 2) (by linarith [hα.2]) (by linarith [hα.1]))

/-- Decreasing the significance level `0 < α₁ ≤ α₂ < 1` widens `clopperPearsonInterval`. -/
theorem clopperPearsonInterval_widen_of_alpha_le (xHat : ℝ) (n : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hle : α₁ ≤ α₂) (hα₂ : α₂ < 1) :
    (clopperPearsonInterval xHat n α₁).1 ≤ (clopperPearsonInterval xHat n α₂).1 ∧
      (clopperPearsonInterval xHat n α₂).2 ≤ (clopperPearsonInterval xHat n α₁).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [clopperPearsonInterval_of_ne_zero _ hn, clopperPearsonInterval_of_ne_zero _ hn]
    refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs
    · exact le_rfl
    · exact (betaMeasure xHat ((n : ℝ) - xHat + 1)).monotoneOn_quantile
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · exact le_rfl
    · exact (betaMeasure (xHat + 1) ((n : ℝ) - xHat)).monotoneOn_quantile
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-! ### Agresti–Coull confidence interval -/

/-- Agresti-Coull adjusted sample size `ñ = n + z_{α/2}^2`. -/
noncomputable def agrestiCoullSampleSize (n : ℕ) (α : ℝ) : ℝ := (n : ℝ) + (normalCrit α) ^ 2

theorem agrestiCoullSampleSize_def (n : ℕ) (α : ℝ) :
    agrestiCoullSampleSize n α = (n : ℝ) + (normalCrit α) ^ 2 := by rfl

/-- The adjusted sample size `agrestiCoullSampleSize n α` is always non-negative. -/
theorem agrestiCoullSampleSize_nonneg (n : ℕ) (α : ℝ) : 0 ≤ agrestiCoullSampleSize n α := by
  rw [agrestiCoullSampleSize_def]; positivity

/-- For `n ≠ 0`, `agrestiCoullSampleSize n α` is strictly positive. -/
theorem agrestiCoullSampleSize_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    0 < agrestiCoullSampleSize n α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [agrestiCoullSampleSize_def]; positivity

/-- Agresti-Coull pseudo-count adjusted proportion `p̃ = (n * pHat + z_{α/2}^2 / 2) / ñ`. -/
noncomputable def agrestiCoullProp (pHat : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  ((n : ℝ) * pHat + (normalCrit α) ^ 2 / 2) / agrestiCoullSampleSize n α

theorem agrestiCoullProp_def (pHat : ℝ) (n : ℕ) (α : ℝ) :
    agrestiCoullProp pHat n α =
      ((n : ℝ) * pHat + (normalCrit α) ^ 2 / 2) / agrestiCoullSampleSize n α := by rfl

/-- Equivalence of `agrestiCoullProp` with `(xHat + z_{α/2}^2 / 2) / ñ` when `xHat = n * pHat`. -/
theorem agrestiCoullProp_eq_of_sum {pHat xHat : ℝ} {n : ℕ} (hx : xHat = (n : ℝ) * pHat) (α : ℝ) :
    agrestiCoullProp pHat n α =
      (xHat + (normalCrit α) ^ 2 / 2) / agrestiCoullSampleSize n α := by
  rw [agrestiCoullProp_def, hx]

/-- Whenever `pHat ∈ [0, 1]`, `agrestiCoullProp pHat n α` lies in `[0, 1]`. -/
theorem agrestiCoullProp_mem_Icc {pHat : ℝ} (hp : pHat ∈ Icc 0 1) (n : ℕ) (α : ℝ) :
    agrestiCoullProp pHat n α ∈ Icc 0 1 := by
  rw [agrestiCoullProp_def]
  rcases (agrestiCoullSampleSize_nonneg n α).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine ⟨div_nonneg (by have := hp.1; positivity) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
    rw [agrestiCoullSampleSize_def]
    linarith [mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n), sq_nonneg (normalCrit α)]

/-- Reflection identity `p̃(1 - pHat) = 1 - p̃(pHat)` when `0 < agrestiCoullSampleSize n α`. -/
theorem agrestiCoullProp_one_sub (pHat : ℝ) {n : ℕ} {α : ℝ}
    (hpos : 0 < agrestiCoullSampleSize n α) :
    agrestiCoullProp (1 - pHat) n α = 1 - agrestiCoullProp pHat n α := by
  have hne : agrestiCoullSampleSize n α ≠ 0 := hpos.ne'
  rw [agrestiCoullProp_def, agrestiCoullProp_def]; field_simp; rw [agrestiCoullSampleSize_def]; ring

/-- Raw Agresti-Coull Wald-on-pseudo-counts pair `(p̃ - z √(...), p̃ + z √(...))`. -/
noncomputable def agrestiCoullFormula (pHat : ℝ) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  let nTilde := agrestiCoullSampleSize n α
  let pTilde := agrestiCoullProp pHat n α
  (pTilde - normalCrit α * √(pTilde * (1 - pTilde) / nTilde),
   pTilde + normalCrit α * √(pTilde * (1 - pTilde) / nTilde))

theorem agrestiCoullFormula_def (pHat : ℝ) (n : ℕ) (α : ℝ) :
    agrestiCoullFormula pHat n α =
      (agrestiCoullProp pHat n α - normalCrit α *
          √(agrestiCoullProp pHat n α * (1 - agrestiCoullProp pHat n α) /
            agrestiCoullSampleSize n α),
       agrestiCoullProp pHat n α + normalCrit α *
          √(agrestiCoullProp pHat n α * (1 - agrestiCoullProp pHat n α) /
            agrestiCoullSampleSize n α)) := by rfl

/-- Agresti-Coull confidence interval returning `(0, 1)` when `n = 0` and `agrestiCoullFormula`
when `n ≥ 1`. -/
noncomputable def agrestiCoullInterval (pHat : ℝ) (n : ℕ) (α : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 1) else agrestiCoullFormula pHat n α

theorem agrestiCoullInterval_def (pHat : ℝ) (n : ℕ) (α : ℝ) :
    agrestiCoullInterval pHat n α =
      if n = 0 then (0, 1) else agrestiCoullFormula pHat n α := by rfl

@[simp]
theorem agrestiCoullInterval_zero (pHat α : ℝ) : agrestiCoullInterval pHat 0 α = (0, 1) := by
  simp [agrestiCoullInterval]

/-- For `n ≠ 0`, `agrestiCoullInterval` equals `agrestiCoullFormula`. -/
theorem agrestiCoullInterval_of_ne_zero (pHat : ℝ) {n : ℕ} (hn : n ≠ 0) (α : ℝ) :
    agrestiCoullInterval pHat n α = agrestiCoullFormula pHat n α := by
  simp [agrestiCoullInterval, hn]

/-- Ordering `b⁻ ≤ b⁺` of `agrestiCoullInterval` whenever `0 ≤ normalCrit α`. -/
theorem agrestiCoullInterval_lower_le_upper (pHat : ℝ) (n : ℕ) {α : ℝ} (hα : 0 ≤ normalCrit α) :
    (agrestiCoullInterval pHat n α).1 ≤ (agrestiCoullInterval pHat n α).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  · rw [agrestiCoullInterval_of_ne_zero _ hn, agrestiCoullFormula_def]; dsimp only
    linarith [mul_nonneg hα (Real.sqrt_nonneg (agrestiCoullProp pHat n α *
      (1 - agrestiCoullProp pHat n α) / agrestiCoullSampleSize n α))]

/-- Reflection symmetry of `agrestiCoullInterval` under `pHat ↦ 1 - pHat`. -/
theorem agrestiCoullInterval_symm (pHat : ℝ) (n : ℕ) (α : ℝ) :
    agrestiCoullInterval (1 - pHat) n α =
      (1 - (agrestiCoullInterval pHat n α).2, 1 - (agrestiCoullInterval pHat n α).1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [agrestiCoullInterval_of_ne_zero _ hn, agrestiCoullInterval_of_ne_zero _ hn,
      agrestiCoullFormula_def, agrestiCoullFormula_def,
      agrestiCoullProp_one_sub pHat (agrestiCoullSampleSize_pos_of_ne_zero hn α)]
    set pTilde := agrestiCoullProp pHat n α
    rw [show (1 - pTilde) * (1 - (1 - pTilde)) = pTilde * (1 - pTilde) by ring]
    ext <;> dsimp <;> ring

/-! ### Kullback–Leibler Upper Confidence Bound (KL-UCB) interval -/

/-- Logarithmic KL-UCB exploration budget `log(t) + c * log(log(t))`. -/
noncomputable def klUCBBudget (t : ℕ) (c : ℝ) : ℝ :=
  Real.log (t : ℝ) + c * Real.log (Real.log (t : ℝ))

theorem klUCBBudget_def (t : ℕ) (c : ℝ) :
    klUCBBudget t c = Real.log (t : ℝ) + c * Real.log (Real.log (t : ℝ)) := by rfl

/-- For round count `t ≥ 3` and exploration constant `c ≥ 0`, `klUCBBudget t c` is non-negative. -/
theorem klUCBBudget_nonneg_of_three_le {t : ℕ} {c : ℝ} (ht : 3 ≤ t) (hc : 0 ≤ c) :
    0 ≤ klUCBBudget t c := by
  have hexp3 : Real.exp 1 < 3 := by
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
    have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h56 6
    have hexp_pow : (Real.exp (-1 / 6)) ^ 6 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul]; norm_num [Real.exp_neg]
    have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ :=
      (by norm_num : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6).trans_le (hpow.trans_eq hexp_pow)
    rwa [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)] at hinv
  have ht_gt : Real.exp 1 < (t : ℝ) := hexp3.trans_le (by exact_mod_cast ht)
  have hlog1 : 1 < Real.log (t : ℝ) :=
    (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) ht_gt)).mpr ht_gt
  rw [klUCBBudget_def]; linarith [mul_nonneg hc (Real.log_pos hlog1).le]

/-- Lower feasible Bernoulli KL-divergence confidence set
`{q ∈ [0, 1] | q ≤ pHat ∧ n * D_KL(pHat ‖ q) ≤ B}` formulated in `ℝ≥0∞`. -/
def klUCBLowerSet (pHat : unitInterval) (n : ℕ) (B : ℝ) : Set ℝ :=
  {q : ℝ | ∃ hq : q ∈ Icc 0 1,
    q ≤ (pHat : ℝ) ∧ (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B}

theorem klUCBLowerSet_def (pHat : unitInterval) (n : ℕ) (B : ℝ) :
    klUCBLowerSet pHat n B = {q : ℝ | ∃ hq : q ∈ Icc 0 1,
      q ≤ (pHat : ℝ) ∧
        (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B} := by rfl

@[simp, grind =]
theorem mem_klUCBLowerSet_iff {pHat : unitInterval} {n : ℕ} {B q : ℝ} :
    q ∈ klUCBLowerSet pHat n B ↔ ∃ hq : q ∈ Icc 0 1,
      q ≤ (pHat : ℝ) ∧
        (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B := by rfl

/-- Upper feasible Bernoulli KL-divergence confidence set
`{q ∈ [0, 1] | pHat ≤ q ∧ n * D_KL(pHat ‖ q) ≤ B}` formulated in `ℝ≥0∞`. -/
def klUCBUpperSet (pHat : unitInterval) (n : ℕ) (B : ℝ) : Set ℝ :=
  {q : ℝ | ∃ hq : q ∈ Icc 0 1,
    (pHat : ℝ) ≤ q ∧ (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B}

theorem klUCBUpperSet_def (pHat : unitInterval) (n : ℕ) (B : ℝ) :
    klUCBUpperSet pHat n B = {q : ℝ | ∃ hq : q ∈ Icc 0 1,
      (pHat : ℝ) ≤ q ∧
        (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B} := by rfl

@[simp, grind =]
theorem mem_klUCBUpperSet_iff {pHat : unitInterval} {n : ℕ} {B q : ℝ} :
    q ∈ klUCBUpperSet pHat n B ↔ ∃ hq : q ∈ Icc 0 1,
      (pHat : ℝ) ≤ q ∧
        (n : ℝ≥0∞) * InformationTheory.binaryKL pHat ⟨q, hq⟩ ≤ ENNReal.ofReal B := by rfl

/-- Nonemptiness of the lower KL-UCB feasible set (witnessed by `q = pHat`). -/
theorem klUCBLowerSet_nonempty (pHat : unitInterval) (n : ℕ) (B : ℝ) :
    (klUCBLowerSet pHat n B).Nonempty := ⟨pHat, pHat.2, le_rfl, by simp⟩

/-- Nonemptiness of the upper KL-UCB feasible set (witnessed by `q = pHat`). -/
theorem klUCBUpperSet_nonempty (pHat : unitInterval) (n : ℕ) (B : ℝ) :
    (klUCBUpperSet pHat n B).Nonempty := ⟨pHat, pHat.2, le_rfl, by simp⟩

/-- KL-UCB confidence interval `(b⁻, b⁺)` for empirical proportion `pHat : unitInterval`, arm
sample count `n`, total round count `t`, and exploration constant `c`, returning `(0, 1)` when
`n = 0` and `(sInf (klUCBLowerSet ...), sSup (klUCBUpperSet ...))` when `n ≥ 1`. -/
noncomputable def klUCBInterval (pHat : unitInterval) (n t : ℕ) (c : ℝ) : ℝ × ℝ :=
  if n = 0 then (0, 1)
  else (sInf (klUCBLowerSet pHat n (klUCBBudget t c)),
    sSup (klUCBUpperSet pHat n (klUCBBudget t c)))

theorem klUCBInterval_def (pHat : unitInterval) (n t : ℕ) (c : ℝ) :
    klUCBInterval pHat n t c = if n = 0 then (0, 1)
      else (sInf (klUCBLowerSet pHat n (klUCBBudget t c)),
        sSup (klUCBUpperSet pHat n (klUCBBudget t c))) := by rfl

@[simp]
theorem klUCBInterval_zero (pHat : unitInterval) (t : ℕ) (c : ℝ) :
    klUCBInterval pHat 0 t c = (0, 1) := by simp [klUCBInterval]

/-- Variational formula for `klUCBInterval` when `n ≠ 0`. -/
theorem klUCBInterval_of_ne_zero (pHat : unitInterval) {n : ℕ} (hn : n ≠ 0) (t : ℕ) (c : ℝ) :
    klUCBInterval pHat n t c =
      (sInf (klUCBLowerSet pHat n (klUCBBudget t c)),
       sSup (klUCBUpperSet pHat n (klUCBBudget t c))) := by simp [klUCBInterval, hn]

/-- The lower KL-UCB bound never exceeds `pHat`. -/
theorem klUCBInterval_lower_le_pHat (pHat : unitInterval) (n t : ℕ) (c : ℝ) :
    (klUCBInterval pHat n t c).1 ≤ (pHat : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pHat.2.1
  · rw [klUCBInterval_of_ne_zero _ hn]
    exact csInf_le ⟨0, fun _ hq ↦ hq.1.1⟩ ⟨pHat.2, le_rfl, by simp⟩

/-- The empirical proportion `pHat` never exceeds the upper KL-UCB bound. -/
theorem pHat_le_klUCBInterval_upper (pHat : unitInterval) (n t : ℕ) (c : ℝ) :
    (pHat : ℝ) ≤ (klUCBInterval pHat n t c).2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pHat.2.2
  · rw [klUCBInterval_of_ne_zero _ hn]
    exact le_csSup ⟨1, fun _ hq ↦ hq.1.2⟩ ⟨pHat.2, le_rfl, by simp⟩

/-- Ordering `b⁻ ≤ b⁺` of `klUCBInterval`. -/
theorem klUCBInterval_lower_le_upper (pHat : unitInterval) (n t : ℕ) (c : ℝ) :
    (klUCBInterval pHat n t c).1 ≤ (klUCBInterval pHat n t c).2 :=
  (klUCBInterval_lower_le_pHat pHat n t c).trans (pHat_le_klUCBInterval_upper pHat n t c)

/-- Both endpoints of `klUCBInterval` always lie in `[0, 1]`. -/
theorem klUCBInterval_mem_Icc (pHat : unitInterval) (n t : ℕ) (c : ℝ) :
    (klUCBInterval pHat n t c).1 ∈ Icc 0 1 ∧ (klUCBInterval pHat n t c).2 ∈ Icc 0 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlow := klUCBInterval_lower_le_pHat pHat n t c
    have hup := pHat_le_klUCBInterval_upper pHat n t c
    rw [klUCBInterval_of_ne_zero _ hn] at hlow hup ⊢
    exact ⟨⟨le_csInf (klUCBLowerSet_nonempty pHat n _) fun _ hq ↦ hq.1.1, hlow.trans pHat.2.2⟩,
      ⟨pHat.2.1.trans hup, csSup_le (klUCBUpperSet_nonempty pHat n _) fun _ hq ↦ hq.1.2⟩⟩

private lemma klUCB_sq_sub_le_div {pHat q : unitInterval} {n : ℕ} {B : ℝ} (hn : n ≠ 0)
    (hB : 0 ≤ B) (hkl : (n : ℝ≥0∞) * InformationTheory.binaryKL pHat q ≤ ENNReal.ofReal B) :
    ((pHat : ℝ) - (q : ℝ)) ^ 2 ≤ B / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpinsker := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL pHat q
  have hmul : ENNReal.ofReal ((n : ℝ) * (2 * ((pHat : ℝ) - (q : ℝ)) ^ 2)) ≤ ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul hn_pos.le, ENNReal.ofReal_natCast]
    exact (mul_le_mul_right hpinsker (n : ℝ≥0∞)).trans hkl
  have hreal := (ENNReal.ofReal_le_ofReal_iff hB).mp hmul
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Tightness of the KL-UCB upper bound relative to Hoeffding**: via Binary Pinsker's inequality,
whenever `n ≠ 0` and `0 ≤ klUCBBudget t c`, the KL-UCB upper bound is at most the clipped Hoeffding
bound `min 1 (pHat + √(klUCBBudget t c / (2 * n)))`. -/
theorem klUCBInterval_upper_le_hoeffding (pHat : unitInterval) {n t : ℕ} {c : ℝ} (hn : n ≠ 0)
    (hB : 0 ≤ klUCBBudget t c) :
    (klUCBInterval pHat n t c).2 ≤
      min 1 ((pHat : ℝ) + √(klUCBBudget t c / (2 * (n : ℝ)))) := by
  refine le_min (klUCBInterval_mem_Icc pHat n t c).2.2 ?_
  rw [klUCBInterval_of_ne_zero _ hn]
  refine csSup_le (klUCBUpperSet_nonempty pHat n _) fun q ⟨hq, hpq, hkl⟩ ↦ ?_
  have hsq : (q - (pHat : ℝ)) ^ 2 ≤ klUCBBudget t c / (2 * (n : ℝ)) := by
    rw [show (q - (pHat : ℝ)) ^ 2 = ((pHat : ℝ) - q) ^ 2 by ring]
    exact klUCB_sq_sub_le_div (q := ⟨q, hq⟩) hn hB hkl
  have hdiff : q - (pHat : ℝ) ≤ √(klUCBBudget t c / (2 * (n : ℝ))) := by
    simpa [Real.sqrt_sq (sub_nonneg.mpr hpq)] using Real.sqrt_le_sqrt hsq
  linarith

/-- **Tightness of the KL-UCB lower bound relative to Hoeffding**: via Binary Pinsker's inequality,
whenever `n ≠ 0` and `0 ≤ klUCBBudget t c`, the KL-UCB lower bound is at least the clipped
Hoeffding bound `max 0 (pHat - √(klUCBBudget t c / (2 * n)))`. -/
theorem hoeffding_le_klUCBInterval_lower (pHat : unitInterval) {n t : ℕ} {c : ℝ} (hn : n ≠ 0)
    (hB : 0 ≤ klUCBBudget t c) :
    max 0 ((pHat : ℝ) - √(klUCBBudget t c / (2 * (n : ℝ)))) ≤
      (klUCBInterval pHat n t c).1 := by
  refine max_le (klUCBInterval_mem_Icc pHat n t c).1.1 ?_
  rw [klUCBInterval_of_ne_zero _ hn]
  refine le_csInf (klUCBLowerSet_nonempty pHat n _) fun q ⟨hq, hqp, hkl⟩ ↦ ?_
  have hsq := klUCB_sq_sub_le_div (q := ⟨q, hq⟩) hn hB hkl
  have hdiff : (pHat : ℝ) - q ≤ √(klUCBBudget t c / (2 * (n : ℝ))) := by
    simpa [Real.sqrt_sq (sub_nonneg.mpr hqp)] using Real.sqrt_le_sqrt hsq
  linarith

end Papers.arxiv_2507_00451
