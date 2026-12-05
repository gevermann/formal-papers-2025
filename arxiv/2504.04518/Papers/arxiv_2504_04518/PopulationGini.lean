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

public import PaperLib.Probability.Distributions.GiniMeanDifference.Basic
public import PaperLib.Statistics.Survival.GiniMeanDiff
public import Papers.arxiv_2504_04518.ZtpDistribution
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Population Gini Coefficient for Zero-Truncated Poisson Distributions

Formalizes Section 2.2 of Roberto Vila and Helton Saulo, *"On the bias of the
Gini coefficient estimator for zero-truncated Poisson distributions"* (`arXiv:2504.04518v1`) on
canonical `PaperLib` Gini carriers (`ProbabilityTheory.lawGiniIndex`,
`ProbabilityTheory.giniIndex`, `ProbabilityTheory.pairGiniMeanDiff`):

1. **Mean-difference Gini coefficient**: connects the random-variable
   form `(1 / 2) * pairGiniMeanDiff X₁ X₂ P / ∫ ω, X ω ∂P` to `ProbabilityTheory.lawGiniIndex ν`
   and `ProbabilityTheory.giniIndex ν`, and defines `ztpGini r` via `lawGiniIndex`.
2. **Size-biased characterization**:
   `G = 2 P(X < X*) - 1 + P(X = X*)` for independent `X ~ ZTP(λ)` and `X* ~ P_λ^*`.
3. **Modified-Bessel evaluations and Proposition 2.1**: evaluates `P(X < X*)` and `P(X = X*)` in
   terms of `Real.besselI 0` and `Real.besselI 1`, proving the closed-form formula for `ztpGini`
   together with strict positivity `0 < ztpGini r` for `0 < r`.

## Main declarations

* `Papers.arxiv_2504_04518.ztpGini`: population Gini coefficient of `ZTP(λ)` defined via
  `ProbabilityTheory.lawGiniIndex`.
* `Papers.arxiv_2504_04518.half_pairGiniMeanDiff_div_eq_lawGiniIndex`,
  `Papers.arxiv_2504_04518.lawGiniIndex_eq_giniIndex`: Definition 2.1
  expressed via canonical `PaperLib` Gini mean difference and Gini index carriers.
* `Papers.arxiv_2504_04518.ztpGini_eq_sizeBiased_prob`,
  `Papers.arxiv_2504_04518.ztpProb_lt_sizeBiased_eq_besselI_integral`,
  `Papers.arxiv_2504_04518.ztpProb_eq_sizeBiased_eq_besselI_one`,
  `Papers.arxiv_2504_04518.ztpGini_eq_besselI`,
  `Papers.arxiv_2504_04518.half_pairGiniMeanDiff_div_ztp_eq_besselI`,
  `Papers.arxiv_2504_04518.ztpGini_pos`:
  size-biased characterization, `P(X < X*)`,
  `P(X = X*)`, Proposition 2.1,
  and strict positivity of `ztpGini`.

## Source correspondence

* `Bias-Gini-ZTP.tex` (`arXiv:2504.04518v1`):
  - `\label{Gini-coefficient}` (Definition 2.1, lines 257–263):
    `half_pairGiniMeanDiff_div_eq_lawGiniIndex`, `lawGiniIndex_eq_giniIndex`, `ztpGini`,
    `ztpGini_eq_giniIndex`.
  - `\label{prop-gini-coeff}` & `\label{gini:pop}` (Proposition 2.1, lines 288–302):
    `ztpGini_eq_besselI`, `half_pairGiniMeanDiff_div_ztp_eq_besselI`, `ztpGini_pos`.
  - `\label{charact-gini}` (lines 305–313): `ztpGini_eq_sizeBiased_prob`,
    `ztpGini_eq_sizeBiased_prob_rv`.
  - `\label{pro-1}` (lines 330–362): `ztpProb_lt_sizeBiased_eq_tsum_cdf`,
    `ztpProb_lt_sizeBiased_eq_tsum_lowerIncompleteGamma`,
    `ztpProb_lt_sizeBiased_eq_besselI_integral`.
  - `\label{pro-2}` (lines 365–378): `ztpProb_eq_sizeBiased_eq_tsum`,
    `ztpProb_eq_sizeBiased_eq_besselI_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Interval

namespace Papers.arxiv_2504_04518

/-! ### Section 2.2: Population Gini coefficient via canonical `PaperLib` carriers -/

/-- For any probability measure `ν` on `ℝ`, `ProbabilityTheory.lawGiniIndex ν` agrees with
`ProbabilityTheory.giniIndex ν`. -/
theorem lawGiniIndex_eq_giniIndex (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    PaperLib.ProbabilityTheory.lawGiniIndex ν = ProbabilityTheory.giniIndex ν := by
  rw [PaperLib.ProbabilityTheory.lawGiniIndex_def, ProbabilityTheory.giniIndex_def,
    PaperLib.ProbabilityTheory.lawGiniMeanDiff_def, ProbabilityTheory.integral_abs_sub_prod_self]

/-- **Definition 2.1**:
for any finite-measure probability space `(Ω, P)` and independent copies `X₁, X₂` of a real random
variable `X` with common law `ν`, the mean-difference Gini coefficient
`(1 / 2) * E[|X₁ - X₂|] / E[X]` equals `ProbabilityTheory.lawGiniIndex ν`. -/
theorem half_pairGiniMeanDiff_div_eq_lawGiniIndex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ν : Measure ℝ} {X₁ X₂ X : Ω → ℝ}
    (h_indep : IndepFun X₁ X₂ P) (hX₁ : HasLaw X₁ ν P) (hX₂ : HasLaw X₂ ν P)
    (hX : HasLaw X ν P) :
    (1 / 2) * PaperLib.ProbabilityTheory.pairGiniMeanDiff X₁ X₂ P / (∫ ω, X ω ∂P) =
      PaperLib.ProbabilityTheory.lawGiniIndex ν := by
  have : IsFiniteMeasure ν := by
    rw [← hX₁.map_eq]
    infer_instance
  rw [PaperLib.ProbabilityTheory.IndepFun.pairGiniMeanDiff_eq_lawGiniMeanDiff h_indep hX₁ hX₂,
    hX.integral_eq, PaperLib.ProbabilityTheory.lawGiniIndex_def]
  ring

/-- The population Gini coefficient `G` of the zero-truncated Poisson distribution `ZTP(λ)`,
defined via canonical
`ProbabilityTheory.lawGiniIndex`. -/
def ztpGini (r : ℝ) : ℝ :=
  PaperLib.ProbabilityTheory.lawGiniIndex ((ztpMeasure r).map (Nat.cast : ℕ → ℝ))

/-- Unfolding lemma for `ztpGini`. -/
theorem ztpGini_def (r : ℝ) :
    ztpGini r =
      PaperLib.ProbabilityTheory.lawGiniIndex ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) := by rfl

/-- Equivalent expression for `ztpGini r` via `ProbabilityTheory.giniIndex`. -/
theorem ztpGini_eq_giniIndex (r : ℝ) :
    ztpGini r = ProbabilityTheory.giniIndex ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  rw [ztpGini_def]
  have : IsProbabilityMeasure ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  exact lawGiniIndex_eq_giniIndex _

/-- Direct expression for `ztpGini r` as an integral over `ztpMeasure r × ztpMeasure r` divided
by `2 * ztpExpectedValue r`. -/
theorem ztpGini_eq_integral_prod (r : ℝ) :
    ztpGini r =
      (1 / 2) *
        (∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((ztpMeasure r).prod (ztpMeasure r))) /
        ztpExpectedValue r := by
  rw [ztpGini_def, PaperLib.ProbabilityTheory.lawGiniIndex_def,
    PaperLib.ProbabilityTheory.lawGiniMeanDiff_def, ztpExpectedValue_def]
  have hmean :
      ∫ x : ℝ, x ∂(ztpMeasure r).map (Nat.cast : ℕ → ℝ) =
        ∫ k : ℕ, (k : ℝ) ∂ztpMeasure r :=
    integral_map Measurable.of_discrete.aemeasurable aestronglyMeasurable_id
  have hmap_prod :
      ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)).prod ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) =
        ((ztpMeasure r).prod (ztpMeasure r)).map (Prod.map (Nat.cast : ℕ → ℝ) (Nat.cast : ℕ → ℝ)) :=
    Measure.map_prod_map (ztpMeasure r) (ztpMeasure r)
      Measurable.of_discrete Measurable.of_discrete
  have hdiff :
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((ztpMeasure r).map (Nat.cast : ℕ → ℝ)).prod
          ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) =
        ∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((ztpMeasure r).prod (ztpMeasure r)) := by
    rw [hmap_prod, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
    rfl
  rw [hmean, hdiff]
  ring

/-- For every `r > 0`, `ztpGini r > 0` (non-degeneracy of the ZTP Gini coefficient, ensuring the
denominator `G` in relative bias metrics is strictly positive). -/
theorem ztpGini_pos {r : ℝ} (hr : 0 < r) : 0 < ztpGini r := by
  rw [ztpGini_eq_integral_prod]
  have hμ : 0 < ztpExpectedValue r := ztpExpectedValue_pos hr
  have hint_pos :
      0 < ∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((ztpMeasure r).prod (ztpMeasure r)) := by
    let μ := (ztpMeasure r).prod (ztpMeasure r)
    have hint1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) μ :=
      (integrable_natCast_ztpMeasure r).comp_fst (ztpMeasure r)
    have hint2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) μ :=
      (integrable_natCast_ztpMeasure r).comp_snd (ztpMeasure r)
    have hint_diff : Integrable (fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - (p.2 : ℝ)|) μ :=
      (hint1.sub hint2).abs
    have hind_int : Integrable (({(1, 2)} : Set (ℕ × ℕ)).indicator (1 : ℕ × ℕ → ℝ)) μ :=
      (integrable_indicator_iff MeasurableSet.of_discrete).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
    have hle_pt :
        ({(1, 2)} : Set (ℕ × ℕ)).indicator (1 : ℕ × ℕ → ℝ) ≤
          fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - (p.2 : ℝ)| := by
      intro p
      by_cases hp : p = (1, 2)
      · subst hp
        norm_num [Set.indicator]
      · simp [Set.indicator, hp]
    have hmono := integral_mono hind_int hint_diff hle_pt
    rw [integral_indicator_one MeasurableSet.of_discrete] at hmono
    have hpair_pos : 0 < μ.real {(1, 2)} := by
      have hset : ({(1, 2)} : Set (ℕ × ℕ)) = ({1} : Set ℕ) ×ˢ ({2} : Set ℕ) := by
        ext p
        simp [Prod.ext_iff]
      dsimp [μ]
      rw [hset, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, ztpMeasure_real_singleton hr 1, ztpMeasure_real_singleton hr 2]
      exact mul_pos (ztpPmf_pos hr le_rfl) (ztpPmf_pos hr (by norm_num))
    exact hpair_pos.trans_le hmono
  positivity

/-! ### Proof of Proposition 2.1 -/

private lemma integral_ztpMeasure_eq_tsum {r : ℝ} (hr : 0 < r) {f : ℕ → ℝ}
    (hf : Integrable f (ztpMeasure r)) :
    ∫ k : ℕ, f k ∂ztpMeasure r = ∑' k : ℕ, ztpPmf r k * f k := by
  rw [integral_countable hf]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, ztpMeasure_real_singleton hr k]

private lemma summable_ztpSizeBiasedPmf_succ {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun m : ℕ ↦ ztpSizeBiasedPmf r (m + 1)) :=
  (hasSum_ztpSizeBiasedPmf_succ hr).summable

/-- Joint probability `P(X < X*)` under independent `X ~ ZTP(λ)` and size-biased `X* ~ P_λ^*`,
expressed as the series `∑_{k=1}^∞ F_λ(k - 1) P_λ^*(k)` (first equality in `\label{pro-1}`). -/
theorem ztpProb_lt_sizeBiased_eq_tsum_cdf {r : ℝ} (hr : 0 < r) :
    ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} =
      ∑' k : ℕ, ztpCdf r (k : ℝ) * ztpSizeBiasedPmf r (k + 1) := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 < p.2}
  have hind :
      ((μ.prod ν).real S) =
        ∫ k : ℕ, (∫ j : ℕ, S.indicator (1 : ℕ × ℕ → ℝ) (j, k) ∂μ) ∂ν := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      integral_prod_symm (S.indicator (1 : ℕ × ℕ → ℝ))
        (integrable_indicator_iff MeasurableSet.of_discrete |>.mpr
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _)))]
  rw [hind, integral_ztpSizeBiasedMeasure hr.le]
  refine tsum_congr fun m ↦ ?_
  have hinner :
      (∫ j : ℕ, S.indicator (1 : ℕ × ℕ → ℝ) (j, m + 1) ∂μ) = ztpCdf r (m : ℝ) := by
    have hset : (fun j : ℕ ↦ S.indicator (1 : ℕ × ℕ → ℝ) (j, m + 1)) =
        (Finset.range (m + 1) : Set ℕ).indicator (fun _ : ℕ ↦ (1 : ℝ)) := by
      ext j
      by_cases hj : j < m + 1 <;> simp [S, Set.indicator, hj]
    rw [hset, integral_indicator MeasurableSet.of_discrete,
      setIntegral_finset (Finset.range (m + 1))
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _)),
      ztpCdf_natCast_eq_sum_range hr m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, mul_one, ztpMeasure_real_singleton hr j]
  rw [hinner, mul_comm]

/-- Joint probability `P(X = X*)` under independent `X ~ ZTP(λ)` and size-biased `X* ~ P_λ^*`,
expressed as the series `∑_{k=1}^∞ P_λ(k) P_λ^*(k)` (first equality in `\label{pro-2}`). -/
theorem ztpProb_eq_sizeBiased_eq_tsum {r : ℝ} (hr : 0 < r) :
    ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 = p.2} =
      ∑' k : ℕ, ztpPmf r (k + 1) * ztpSizeBiasedPmf r (k + 1) := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let D : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = p.2}
  have hind :
      ((μ.prod ν).real D) =
        ∫ k : ℕ, (∫ j : ℕ, D.indicator (1 : ℕ × ℕ → ℝ) (j, k) ∂μ) ∂ν := by
    rw [← integral_indicator_one MeasurableSet.of_discrete,
      integral_prod_symm (D.indicator (1 : ℕ × ℕ → ℝ))
        (integrable_indicator_iff MeasurableSet.of_discrete |>.mpr
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _)))]
  rw [hind, integral_ztpSizeBiasedMeasure hr.le]
  refine tsum_congr fun m ↦ ?_
  have hinner :
      (∫ j : ℕ, D.indicator (1 : ℕ × ℕ → ℝ) (j, m + 1) ∂μ) = ztpPmf r (m + 1) := by
    have hset : (fun j : ℕ ↦ D.indicator (1 : ℕ × ℕ → ℝ) (j, m + 1)) =
        ({m + 1} : Set ℕ).indicator (1 : ℕ → ℝ) := by
      ext j
      by_cases hj : j = m + 1 <;> simp [D, Set.indicator, hj]
    rw [hset, integral_indicator_one MeasurableSet.of_discrete,
      ztpMeasure_real_singleton hr (m + 1)]
  rw [hinner, mul_comm]

/-- Asymmetric kernel `h(j, k) = k * (2 * 1_{j < k} - 1 + 1_{j = k})` whose symmetrization
`h(j, k) + h(k, j)` equals `|j - k|` for all `j, k : ℕ`. -/
private def sizeBiasedGiniKernel (p : ℕ × ℕ) : ℝ :=
  (p.2 : ℝ) *
    (2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0))

private lemma abs_sub_eq_sizeBiasedGiniKernel_add_swap (p : ℕ × ℕ) :
    |(p.1 : ℝ) - (p.2 : ℝ)| = sizeBiasedGiniKernel p + sizeBiasedGiniKernel p.swap := by
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hnot_gt : ¬ p.2 < p.1 := not_lt_of_gt hlt
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have hle : (p.1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hlt.le
    simp only [sizeBiasedGiniKernel, Prod.fst_swap, Prod.snd_swap, hlt, hnot_gt, hne, hne.symm,
      ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · simp [sizeBiasedGiniKernel, heq]
  · have hnot_lt : ¬ p.1 < p.2 := not_lt_of_gt hgt
    have hne : p.1 ≠ p.2 := ne_of_gt hgt
    have hle : (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hgt.le
    simp only [sizeBiasedGiniKernel, Prod.fst_swap, Prod.snd_swap, hgt, hnot_lt, hne, hne.symm,
      ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

private lemma norm_sizeBiasedGiniKernel_le (p : ℕ × ℕ) :
    ‖sizeBiasedGiniKernel p‖ ≤ (p.2 : ℝ) := by
  rw [Real.norm_eq_abs]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · have hne : p.1 ≠ p.2 := ne_of_lt hlt
    simp only [sizeBiasedGiniKernel, hlt, hne, ↓reduceIte]
    have h1 : (p.2 : ℝ) * (2 * 1 - 1 + 0) = (p.2 : ℝ) := by ring
    rw [h1, abs_of_nonneg (Nat.cast_nonneg p.2)]
  · simp [sizeBiasedGiniKernel, heq]
  · have hnot_lt : ¬ p.1 < p.2 := not_lt_of_gt hgt
    have hne : p.1 ≠ p.2 := ne_of_gt hgt
    simp only [sizeBiasedGiniKernel, hnot_lt, hne, ↓reduceIte]
    have h1 : (p.2 : ℝ) * (2 * 0 - 1 + 0) = -(p.2 : ℝ) := by ring
    rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg p.2)]

private lemma integrable_sizeBiasedGiniKernel (r : ℝ) :
    Integrable sizeBiasedGiniKernel ((ztpMeasure r).prod (ztpMeasure r)) := by
  have h2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ))
      ((ztpMeasure r).prod (ztpMeasure r)) :=
    (integrable_natCast_ztpMeasure r).comp_snd (ztpMeasure r)
  exact h2.mono' AEStronglyMeasurable.of_discrete (ae_of_all _ norm_sizeBiasedGiniKernel_le)

private lemma integrable_sizeBiasedGiniKernel_swap (r : ℝ) :
    Integrable (fun p : ℕ × ℕ ↦ sizeBiasedGiniKernel p.swap)
      ((ztpMeasure r).prod (ztpMeasure r)) := by
  have h1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ))
      ((ztpMeasure r).prod (ztpMeasure r)) :=
    (integrable_natCast_ztpMeasure r).comp_fst (ztpMeasure r)
  refine h1.mono' AEStronglyMeasurable.of_discrete (ae_of_all _ fun p ↦ ?_)
  simpa using norm_sizeBiasedGiniKernel_le p.swap

private lemma integral_sizeBiasedGiniKernel_eq {r : ℝ} (hr : 0 < r) :
    (∫ p : ℕ × ℕ, sizeBiasedGiniKernel p ∂((ztpMeasure r).prod (ztpMeasure r))) =
      ztpExpectedValue r *
        (2 * ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} - 1 +
          ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 = p.2}) := by
  let μ := ztpMeasure r
  let ν := ztpSizeBiasedMeasure r
  let g : ℕ × ℕ → ℝ := fun p ↦
    2 * (if p.1 < p.2 then (1 : ℝ) else 0) - 1 + (if p.1 = p.2 then (1 : ℝ) else 0)
  have hg_bdd (p : ℕ × ℕ) : ‖g p‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hne : p.1 ≠ p.2 := ne_of_lt hlt
      simp only [g, hlt, hne, ↓reduceIte]; norm_num
    · simp only [g, heq, lt_irrefl, ↓reduceIte]; norm_num
    · have hnot_lt : ¬ p.1 < p.2 := not_lt_of_gt hgt
      have hne : p.1 ≠ p.2 := ne_of_gt hgt
      simp only [g, hnot_lt, hne, ↓reduceIte]; norm_num
  have hg_int_prod : Integrable g (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono' AEStronglyMeasurable.of_discrete (ae_of_all _ hg_bdd)
  rw [integral_prod_symm _ (integrable_sizeBiasedGiniKernel r)]
  have hint_outer :
      Integrable (fun k : ℕ ↦ ∫ j : ℕ, sizeBiasedGiniKernel (j, k) ∂μ) μ :=
    (integrable_sizeBiasedGiniKernel r).integral_prod_right
  rw [integral_ztpMeasure_eq_tsum hr hint_outer]
  have hinner (k : ℕ) :
      ztpPmf r k * (∫ j : ℕ, sizeBiasedGiniKernel (j, k) ∂μ) =
        ztpExpectedValue r * (ztpSizeBiasedPmf r k * ∫ j : ℕ, g (j, k) ∂μ) := by
    have hk_out :
        (∫ j : ℕ, sizeBiasedGiniKernel (j, k) ∂μ) = (k : ℝ) * ∫ j : ℕ, g (j, k) ∂μ := by
      simpa [sizeBiasedGiniKernel, g] using integral_const_mul (k : ℝ) (fun j : ℕ ↦ g (j, k))
    rw [hk_out, ← mul_assoc, mul_comm (ztpPmf r k) (k : ℝ),
      mul_ztpPmf_eq_expectedValue_mul_sizeBiasedPmf hr k, mul_assoc]
  simp_rw [hinner, tsum_mul_left]
  congr 1
  have hν_outer : Integrable (fun k : ℕ ↦ ∫ j : ℕ, g (j, k) ∂μ) ν :=
    hg_int_prod.integral_prod_right
  have hν_tsum :
      (∑' k : ℕ, ztpSizeBiasedPmf r k * ∫ j : ℕ, g (j, k) ∂μ) =
        ∫ k : ℕ, (∫ j : ℕ, g (j, k) ∂μ) ∂ν := by
    rw [integral_countable hν_outer]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, ztpSizeBiasedMeasure_real_singleton hr.le k]
  rw [hν_tsum, ← integral_prod_symm _ hg_int_prod]
  let S : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 < p.2}
  let D : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 = p.2}
  have hS_int : Integrable (S.indicator (1 : ℕ × ℕ → ℝ)) (μ.prod ν) :=
    (integrable_indicator_iff MeasurableSet.of_discrete).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
  have hD_int : Integrable (D.indicator (1 : ℕ × ℕ → ℝ)) (μ.prod ν) :=
    (integrable_indicator_iff MeasurableSet.of_discrete).mpr
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top _ _))
  have hg_eq (p : ℕ × ℕ) :
      g p = 2 * S.indicator (1 : ℕ × ℕ → ℝ) p - 1 + D.indicator (1 : ℕ × ℕ → ℝ) p := by
    simp [g, S, D, Set.indicator]
  have hSD1 : Integrable (fun p : ℕ × ℕ ↦ 2 * S.indicator (1 : ℕ × ℕ → ℝ) p - 1) (μ.prod ν) :=
    (hS_int.const_mul 2).sub (integrable_const 1)
  simp_rw [hg_eq]
  rw [integral_add hSD1 hD_int,
    integral_sub (hS_int.const_mul 2) (integrable_const 1), integral_const_mul,
    integral_indicator_one MeasurableSet.of_discrete,
    integral_indicator_one MeasurableSet.of_discrete, integral_const]
  simp [probReal_univ, μ, ν, S, D]

/-- Size-biased characterization of the ZTP Gini coefficient:
`G = 2 P(X < X*) - 1 + P(X = X*)`, where `(X, X*) ~ ztpMeasure λ × ztpSizeBiasedMeasure λ`. -/
theorem ztpGini_eq_sizeBiased_prob {r : ℝ} (hr : 0 < r) :
    ztpGini r =
      2 * ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} - 1 +
        ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 = p.2} := by
  have hμ : ztpExpectedValue r ≠ 0 := (ztpExpectedValue_pos hr).ne'
  rw [ztpGini_eq_integral_prod]
  have hdecomp :
      (∫ p : ℕ × ℕ, |(p.1 : ℝ) - (p.2 : ℝ)| ∂((ztpMeasure r).prod (ztpMeasure r))) =
        2 * ∫ p : ℕ × ℕ, sizeBiasedGiniKernel p ∂((ztpMeasure r).prod (ztpMeasure r)) := by
    have hfun :
        (fun p : ℕ × ℕ ↦ |(p.1 : ℝ) - (p.2 : ℝ)|) =
          fun p : ℕ × ℕ ↦ sizeBiasedGiniKernel p + sizeBiasedGiniKernel p.swap :=
      funext abs_sub_eq_sizeBiasedGiniKernel_add_swap
    rw [hfun,
      integral_add (integrable_sizeBiasedGiniKernel r) (integrable_sizeBiasedGiniKernel_swap r)]
    have hswap :
        (∫ p : ℕ × ℕ, sizeBiasedGiniKernel p.swap ∂((ztpMeasure r).prod (ztpMeasure r))) =
          ∫ p : ℕ × ℕ, sizeBiasedGiniKernel p ∂((ztpMeasure r).prod (ztpMeasure r)) := by
      have hm := Measure.prod_swap (μ := ztpMeasure r) (ν := ztpMeasure r)
      conv_rhs => rw [← hm]
      rw [integral_map Measurable.of_discrete.aemeasurable AEStronglyMeasurable.of_discrete]
    rw [hswap, two_mul]
  rw [hdecomp, integral_sizeBiasedGiniKernel_eq hr]
  field_simp [hμ]

/-- Random-variable form of the size-biased Gini characterization:
for independent `X ~ ztpMeasure λ` and `X* ~ ztpSizeBiasedMeasure λ` on `(Ω, P)`,
`ztpGini λ = 2 * P.real {ω | X ω < X* ω} - 1 + P.real {ω | X ω = X* ω}`. -/
theorem ztpGini_eq_sizeBiased_prob_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 < r) {X Xstar : Ω → ℕ}
    (h_indep : IndepFun X Xstar P) (hX : HasLaw X (ztpMeasure r) P)
    (hXstar : HasLaw Xstar (ztpSizeBiasedMeasure r) P) :
    ztpGini r =
      2 * P.real {ω | X ω < Xstar ω} - 1 + P.real {ω | X ω = Xstar ω} := by
  have hprod : HasLaw (fun ω ↦ (X ω, Xstar ω)) ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)) P :=
    h_indep.hasLaw_prod hX hXstar
  have hlt :
      ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} =
        P.real {ω | X ω < Xstar ω} := by
    rw [← hprod.map_eq,
      map_measureReal_apply_of_aemeasurable hprod.aemeasurable MeasurableSet.of_discrete]
    rfl
  have heq :
      ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 = p.2} =
        P.real {ω | X ω = Xstar ω} := by
    rw [← hprod.map_eq,
      map_measureReal_apply_of_aemeasurable hprod.aemeasurable MeasurableSet.of_discrete]
    rfl
  rw [ztpGini_eq_sizeBiased_prob hr, hlt, heq]

/-! ### Equations (6) and (7) and Proposition 2.1 -/

/-- Second equality in `\label{pro-1}`:
`P(X < X*) = 1 - (exp (-λ) / (1 - exp (-λ))) * ∑_{k=0}^∞ (γ(k + 1, λ) / Γ(k + 1)) * (λ^k / k!)`. -/
theorem ztpProb_lt_sizeBiased_eq_tsum_lowerIncompleteGamma {r : ℝ} (hr : 0 < r) :
    ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} =
      1 - Real.exp (-r) / (1 - Real.exp (-r)) *
        ∑' k : ℕ,
          (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) *
            (r ^ k / (k.factorial : ℝ)) := by
  rw [ztpProb_lt_sizeBiased_eq_tsum_cdf hr]
  have hexp_sum : Summable (fun k : ℕ ↦ r ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp r).summable
  have hgam_sum :
      Summable (fun k : ℕ ↦
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) *
          (r ^ k / (k.factorial : ℝ))) := by
    refine Summable.of_norm_bounded hexp_sum fun k ↦ ?_
    have hdiv_nn :
        0 ≤ TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1) := by
      rw [← TauCeti.regularizedGamma_eq_div]
      exact TauCeti.regularizedGamma_nonneg ((k : ℝ) + 1) r
    have hdiv_le :
        TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1) ≤ 1 := by
      rw [← TauCeti.regularizedGamma_eq_div]
      exact TauCeti.regularizedGamma_le_one ((k : ℝ) + 1) r
    have hrk_nn : 0 ≤ r ^ k / (k.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiv_nn hrk_nn)]
    exact mul_le_of_le_one_left hrk_nn hdiv_le
  have hterm :
      (fun k : ℕ ↦ ztpCdf r (k : ℝ) * ztpSizeBiasedPmf r (k + 1)) =
        fun k ↦
          ztpSizeBiasedPmf r (k + 1) -
            Real.exp (-r) / (1 - Real.exp (-r)) *
              ((TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) *
                (r ^ k / (k.factorial : ℝ))) := by
    ext k
    rw [ztpCdf_natCast_eq_lowerIncompleteGamma hr k, ztpSizeBiasedPmf_succ]
    ring
  rw [hterm,
    Summable.tsum_sub (summable_ztpSizeBiasedPmf_succ hr.le)
      (hgam_sum.mul_left (Real.exp (-r) / (1 - Real.exp (-r)))),
    (hasSum_ztpSizeBiasedPmf_succ hr.le).tsum_eq, tsum_mul_left]

/-- Pointwise series expansion of `I_0(2 * √(r * t)) * exp (-t)` for `0 ≤ r` and `0 ≤ t`. -/
private lemma hasSum_besselI_zero_sqrt_mul_exp {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    HasSum
      (fun k : ℕ ↦ r ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)) * (t ^ k * Real.exp (-t)))
      (Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) := by
  have hb := (Real.hasSum_besselI_natCast 0 (2 * √(r * t))).mul_right (Real.exp (-t))
  rw [Nat.cast_zero] at hb
  refine hb.congr_fun fun k ↦ ?_
  have harg : (2 * √(r * t) / 2) ^ (2 * k + 0) = r ^ k * t ^ k := by
    rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero, pow_mul, Real.sq_sqrt (mul_nonneg hr ht),
      mul_pow]
  rw [harg, add_zero]
  ring

/-- Third equality in `\label{pro-1}`:
`∑_{k=0}^∞ (γ(k + 1, λ) / Γ(k + 1)) * (λ ^ k / k!) = ∫_0^λ I_0(2 * √(λ * t)) * exp (-t) dt`. -/
theorem tsum_lowerIncompleteGamma_eq_besselI_integral {r : ℝ} (hr : 0 < r) :
    (∑' k : ℕ,
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) *
          (r ^ k / (k.factorial : ℝ))) =
      ∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  let f : ℕ → ℝ → ℝ := fun k t ↦
    r ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)) * (t ^ k * Real.exp (-t))
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) μ := by
    dsimp [f]
    fun_prop
  have hf_nn (k : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 r) : 0 ≤ f k t := by
    dsimp [f]
    have ht0 : 0 ≤ t := ht.1.le
    positivity
  have hf_int_eq (k : ℕ) :
      ∫ t, f k t ∂μ =
        (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1)) *
          (r ^ k / (k.factorial : ℝ)) := by
    dsimp [f, μ]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
      TauCeti.lowerIncompleteGamma_eq_integral hr.le, add_sub_cancel_right,
      Real.Gamma_nat_eq_factorial]
    have hpow :
        (∫ t in (0 : ℝ)..r, t ^ k * Real.exp (-t)) =
          ∫ t in (0 : ℝ)..r, t ^ (k : ℝ) * Real.exp (-t) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.rpow_natCast]
    rw [hpow]
    ring
  have hf_int (k : ℕ) : Integrable (f k) μ := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Ioc 0 r) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mp
        (((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 r)
    exact Integrable.const_mul h1 (r ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)))
  have hlintegral_ne_top : (∑' k : ℕ, ∫⁻ t, ‖f k t‖ₑ ∂μ) ≠ ⊤ := by
    have hterm (k : ℕ) :
        (∫⁻ t, ‖f k t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, f k t ∂μ) := by
      have h1 : (∫⁻ t, ‖f k t‖ₑ ∂μ) = ∫⁻ t, ENNReal.ofReal (f k t) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.eNorm_eq_ofReal (hf_nn k ht)
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hf_int k)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf_nn k ht
    simp_rw [hterm]
    have hsum_real : Summable (fun k : ℕ ↦ ∫ t, f k t ∂μ) := by
      simp_rw [hf_int_eq]
      refine Summable.of_norm_bounded (NormedSpace.expSeries_div_hasSum_exp r).summable fun k ↦ ?_
      have hdiv_nn :
          0 ≤ TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1) := by
        rw [← TauCeti.regularizedGamma_eq_div]
        exact TauCeti.regularizedGamma_nonneg ((k : ℝ) + 1) r
      have hdiv_le :
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) r / Real.Gamma ((k : ℝ) + 1) ≤ 1 := by
        rw [← TauCeti.regularizedGamma_eq_div]
        exact TauCeti.regularizedGamma_le_one ((k : ℝ) + 1) r
      have hrk_nn : 0 ≤ r ^ k / (k.factorial : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiv_nn hrk_nn)]
      exact mul_le_of_le_one_left hrk_nn hdiv_le
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hf_nn k ht) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [← tsum_congr hf_int_eq, ← MeasureTheory.integral_tsum hf_meas hlintegral_ne_top,
    intervalIntegral.integral_of_le hr.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  exact (hasSum_besselI_zero_sqrt_mul_exp hr.le ht.1.le).tsum_eq

/-- Full evaluation of `P(X < X*)` in terms of `I_0`:
`P(X < X*) = 1 - (exp (-λ) / (1 - exp (-λ))) * ∫_0^λ I_0(2 * √(λ * t)) * exp (-t) dt`. -/
theorem ztpProb_lt_sizeBiased_eq_besselI_integral {r : ℝ} (hr : 0 < r) :
    ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 < p.2} =
      1 - Real.exp (-r) / (1 - Real.exp (-r)) *
        ∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t) := by
  rw [ztpProb_lt_sizeBiased_eq_tsum_lowerIncompleteGamma hr,
    tsum_lowerIncompleteGamma_eq_besselI_integral hr]

/-- Closed-form modified-Bessel evaluation of `P(X = X*)`:
`P(X = X*) = (exp (-2 * λ) / (1 - exp (-λ))) * I_1(2 * λ)`. -/
theorem ztpProb_eq_sizeBiased_eq_besselI_one {r : ℝ} (hr : 0 < r) :
    ((ztpMeasure r).prod (ztpSizeBiasedMeasure r)).real {p : ℕ × ℕ | p.1 = p.2} =
      Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) := by
  rw [ztpProb_eq_sizeBiased_eq_tsum hr]
  have hb := (Real.hasSum_besselI_natCast 1 (2 * r)).mul_left
    (Real.exp (-2 * r) / (1 - Real.exp (-r)))
  rw [Nat.cast_one] at hb
  have hcongr :
      HasSum (fun m : ℕ ↦ ztpPmf r (m + 1) * ztpSizeBiasedPmf r (m + 1))
        (Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r)) := by
    refine hb.congr_fun fun m ↦ ?_
    rw [ztpPmf_of_ne_zero r (by omega : m + 1 ≠ 0), ztpSizeBiasedPmf_succ]
    have hexp : Real.exp (-r) * Real.exp (-r) = Real.exp (-2 * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpow : (2 * r / 2) ^ (2 * m + 1) = r ^ (m + 1) * r ^ m := by
      rw [mul_div_cancel_left₀ r two_ne_zero, show 2 * m + 1 = (m + 1) + m by omega, pow_add]
    rw [hpow, ← hexp]
    ring
  exact hcongr.tsum_eq

/-- **Proposition 2.1**:
The Gini coefficient `G` for `X ~ ZTP(λ)` (`λ > 0`) is given by
`1 - (2 * exp (-λ) / (1 - exp (-λ))) * ∫_0^λ I_0(2 * √(λ * t)) * exp (-t) dt +
  (exp (-2 * λ) / (1 - exp (-λ))) * I_1(2 * λ)`. -/
theorem ztpGini_eq_besselI {r : ℝ} (hr : 0 < r) :
    ztpGini r =
      1 - 2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) +
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) := by
  rw [ztpGini_eq_sizeBiased_prob hr, ztpProb_lt_sizeBiased_eq_besselI_integral hr,
    ztpProb_eq_sizeBiased_eq_besselI_one hr]
  ring

/-- Random-variable statement of **Proposition 2.1**:
for any finite-measure probability space `(Ω, P)` and random variables `X₁, X₂, X : Ω → ℝ` where
`X₁, X₂` are independent copies of `X ~ ZTP(λ)` (`λ > 0`), the population Gini coefficient
`(1 / 2) * ProbabilityTheory.pairGiniMeanDiff X₁ X₂ P / (∫ ω, X ω ∂P)` equals the closed-form
Bessel integral. -/
theorem half_pairGiniMeanDiff_div_ztp_eq_besselI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 < r) {X₁ X₂ X : Ω → ℝ}
    (h_indep : IndepFun X₁ X₂ P)
    (hX₁ : HasLaw X₁ ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P)
    (hX₂ : HasLaw X₂ ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P)
    (hX : HasLaw X ((ztpMeasure r).map (Nat.cast : ℕ → ℝ)) P) :
    (1 / 2) * PaperLib.ProbabilityTheory.pairGiniMeanDiff X₁ X₂ P / (∫ ω, X ω ∂P) =
      1 - 2 * Real.exp (-r) / (1 - Real.exp (-r)) *
          (∫ t in (0 : ℝ)..r, Real.besselI 0 (2 * √(r * t)) * Real.exp (-t)) +
        Real.exp (-2 * r) / (1 - Real.exp (-r)) * Real.besselI 1 (2 * r) := by
  rw [half_pairGiniMeanDiff_div_eq_lawGiniIndex h_indep hX₁ hX₂ hX, ← ztpGini_def,
    ztpGini_eq_besselI hr]

end Papers.arxiv_2504_04518

end
