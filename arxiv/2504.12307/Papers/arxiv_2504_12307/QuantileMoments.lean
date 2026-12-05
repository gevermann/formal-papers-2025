module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2504_12307.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Order-Statistic Density, Quantiles, Raw Moments, and Source Counterexamples

Formalization of the order-statistic density completion, quantile function and probability
integral transform, exact raw moments via generalized binomial and exponential expansions,
integrability characterization, and counterexamples to source discrepancies in
`PGDUS-IW(λ, θ, γ)`.

## Main declarations

* `pgdusIWOrderStatPDFReal_nonneg`, `measurable_pgdusIWOrderStatPDFReal`,
  `integrable_pgdusIWOrderStatPDFReal`, `integral_pgdusIWOrderStatPDFReal`,
  `pgdusIWOrderStatMeasure_eq_withDensity`: nonnegativity, measurability, integrability, unit
  integral, and Lebesgue density identification of the `r`-th order statistic.
* `pgdusIWQuantile`, `pgdusIWCDF_pgdusIWQuantile`, `quantile_pgdusIWMeasure_eq`,
  `map_pgdusIWCDF_pgdusIWMeasure`, `map_pgdusIWQuantile_uniformMeasure`: closed-form quantile,
  measure-theoretic quantile identification, probability integral transform, and inverse transform
  sampling.
* `integrable_rpow_pgdusIWMeasure_iff`, `integrable_pow_pgdusIWMeasure_iff`, `pgdusIWMomentTerm`,
  `pgdusIWMomentSeries`, `integral_rpow_pgdusIWMeasure`, `integral_rpow_pgdusIWMeasure_nat`,
  `integral_pow_pgdusIWMeasure`: moment existence criterion (`s < λ`), double-series expansions,
  and integer-shape finite-sum reduction.
* `threeParamFrechetCDFPaper`, `threeParamFrechetCDFPaper_gt_one`,
  `pgdusIWSurvivalPaper_zero_ne_survivalFun`, `pgdusIWQuantilePaperReal`,
  `pgdusIWQuantilePaperComplex`, `pgdusIWQuantilePaperReal_two_eq_zero`,
  `pgdusIWQuantilePaperComplex_two_neg`, `pgdusIWQuantilePaperComplex_three_im_ne_zero`,
  `pgdusIWMomentPaper`, `pgdusIWMomentPaper_zero_eq_neg_one`: counterexamples to literal source
  discrepancies.

## Source correspondence

`main.tex` (`arXiv:2504.12307v1`):
* Equation `(1.5)` (`main.tex:128–136`): `threeParamFrechetCDFPaper`,
  `threeParamFrechetCDFPaper_gt_one`.
* Equations `(2.5)` and `(1.3)` (`main.tex:107–115, 199–207`):
  `pgdusIWSurvivalPaper_zero_ne_survivalFun`.
* Section 2, Quantile function (`main.tex:237–240`): `pgdusIWQuantile`,
  `quantile_pgdusIWMeasure_eq`, `pgdusIWQuantilePaperReal`, `pgdusIWQuantilePaperComplex`,
  `pgdusIWQuantilePaperReal_two_eq_zero`, `pgdusIWQuantilePaperComplex_two_neg`,
  `pgdusIWQuantilePaperComplex_three_im_ne_zero`.
* Section 2, Raw moments (`main.tex:257–260`): `integrable_rpow_pgdusIWMeasure_iff`,
  `pgdusIWMomentSeries`, `integral_rpow_pgdusIWMeasure`, `integral_rpow_pgdusIWMeasure_nat`,
  `pgdusIWMomentPaper`, `pgdusIWMomentPaper_zero_eq_neg_one`.
* Section 2.1, Equation `(2.8)` (`main.tex:285–293`): `pgdusIWOrderStatMeasure_eq_withDensity`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2504_12307

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

private lemma pgdusIWOrderStatPDFReal_eq_zero {n : ℕ} {r : Fin n} {lam θ γ t : ℝ}
    (ht : ¬ 0 < t) : pgdusIWOrderStatPDFReal n r lam θ γ t = 0 := by
  rw [pgdusIWOrderStatPDFReal_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 ht

private lemma neg_log_log_pgdus_pos {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < -Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹)) := by
  have hu := pgdusInvDistortion_mem_Ioo hγ hp0 hp1
  rw [pgdusInvDistortion_of_pos hγ] at hu
  exact neg_pos.mpr (Real.log_neg hu.1 hu.2)

/-! ### Order-statistic density completion -/

/-- Nonnegativity of `pgdusIWOrderStatPDFReal` everywhere. -/
theorem pgdusIWOrderStatPDFReal_nonneg (n : ℕ) (r : Fin n) (lam θ γ t : ℝ) :
    0 ≤ pgdusIWOrderStatPDFReal n r lam θ γ t := by
  rw [pgdusIWOrderStatPDFReal_apply]
  split_ifs with h
  · rcases h with ⟨ht, _, hθ, hγ⟩
    have hexp_pos := exp_one_sub_one_pos
    have hA0 : 0 ≤ Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
    have hA1 : Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 ≤ Real.exp 1 - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg ht.le hθ.le) _)))) 1
    have hdiff : 0 ≤ (Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ γ :=
      sub_nonneg.mpr (Real.rpow_le_rpow hA0 hA1 hγ.le)
    positivity
  · exact le_rfl

/-- Borel measurability of `pgdusIWOrderStatPDFReal n r lam θ γ`. -/
@[fun_prop]
theorem measurable_pgdusIWOrderStatPDFReal (n : ℕ) (r : Fin n) (lam θ γ : ℝ) :
    Measurable (pgdusIWOrderStatPDFReal n r lam θ γ) := by
  rw [pgdusIWOrderStatPDFReal_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  by_cases hp : 0 < lam ∧ 0 < θ ∧ 0 < γ
  · rw [show {t : ℝ | 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ} = Ioi 0 by ext; simp [hp]]
    exact measurableSet_Ioi
  · rw [show {t : ℝ | 0 < t ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ} = ∅ by ext; simp [hp]]
    exact MeasurableSet.empty

private lemma continuous_cdf_pgdusIWOrderStatMeasure (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Continuous (cdf (pgdusIWOrderStatMeasure n r lam θ γ)) := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  let _ := nullSingletonClass_pgdusIWMeasure hlam hθ hγ
  have hcdf_eq : cdf (pgdusIWOrderStatMeasure n r lam θ γ) = fun z ↦
      ∑ k ∈ Finset.Icc ((r : ℕ) + 1) n, (n.choose k : ℝ) *
        cdf (pgdusIWMeasure lam θ γ) z ^ k * (1 - cdf (pgdusIWMeasure lam θ γ) z) ^ (n - k) := by
    ext z; rw [pgdusIWOrderStatMeasure_apply, TauCeti.Probability.cdf_map_orderStatistic_pi]
  have hcont_cdf : Continuous (cdf (pgdusIWMeasure lam θ γ)) := Measure.continuous_cdf_of_noAtoms _
  rw [hcdf_eq]; fun_prop

private lemma cdf_pgdusIWOrderStatMeasure_of_nonpos (n : ℕ) (r : Fin n) {lam θ γ t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : t ≤ 0) :
    cdf (pgdusIWOrderStatMeasure n r lam θ γ) t = 0 := by
  rw [cdf_pgdusIWOrderStatMeasure_eq n r hlam hθ hγ t, pgdusIWOrderStatCDF_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr ht)

private lemma isProbabilityMeasure_pgdusIWOrderStatMeasure (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    IsProbabilityMeasure (pgdusIWOrderStatMeasure n r lam θ γ) := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [pgdusIWOrderStatMeasure_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    (TauCeti.measurable_orderStatistic r).aemeasurable).mpr inferInstance

/-- For positive parameters, `pgdusIWOrderStatPDFReal n r lam θ γ` is Lebesgue integrable. -/
theorem integrable_pgdusIWOrderStatPDFReal (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Integrable (pgdusIWOrderStatPDFReal n r lam θ γ) volume := by
  let _ := isProbabilityMeasure_pgdusIWOrderStatMeasure n r hlam hθ hγ
  have hIoi := integrableOn_Ioi_deriv_of_nonneg
    (continuous_cdf_pgdusIWOrderStatMeasure n r hlam hθ hγ).continuousAt.continuousWithinAt
    (fun t ht ↦ hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos n r hlam hθ hγ ht)
    (fun t _ ↦ pgdusIWOrderStatPDFReal_nonneg n r lam θ γ t)
    (tendsto_cdf_atTop (pgdusIWOrderStatMeasure n r lam θ γ))
  refine (integrableOn_iff_integrable_of_support_subset fun t ht ↦ ?_).mp hIoi
  by_contra ht0; exact ht (pgdusIWOrderStatPDFReal_eq_zero ht0)

/-- The order-statistic probability density integrates to `1` over `ℝ`. -/
theorem integral_pgdusIWOrderStatPDFReal (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    ∫ t, pgdusIWOrderStatPDFReal n r lam θ γ t = 1 := by
  let _ := isProbabilityMeasure_pgdusIWOrderStatMeasure n r hlam hθ hγ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t (ht : t ∉ Ioi (0 : ℝ)) ↦ pgdusIWOrderStatPDFReal_eq_zero ht),
    integral_Ioi_of_hasDerivAt_of_nonneg
      (continuous_cdf_pgdusIWOrderStatMeasure n r hlam hθ hγ).continuousAt.continuousWithinAt
      (fun t ht ↦ hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos n r hlam hθ hγ ht)
      (fun t _ ↦ pgdusIWOrderStatPDFReal_nonneg n r lam θ γ t)
      (tendsto_cdf_atTop (pgdusIWOrderStatMeasure n r lam θ γ)),
    cdf_pgdusIWOrderStatMeasure_of_nonpos n r hlam hθ hγ le_rfl, sub_zero]

/-- For positive parameters, `pgdusIWOrderStatMeasure n r lam θ γ` has Lebesgue density
`pgdusIWOrderStatPDFReal n r lam θ γ`. -/
theorem pgdusIWOrderStatMeasure_eq_withDensity (n : ℕ) (r : Fin n) {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    pgdusIWOrderStatMeasure n r lam θ γ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (pgdusIWOrderStatPDFReal n r lam θ γ t)) := by
  let μ := pgdusIWOrderStatMeasure n r lam θ γ
  let f := pgdusIWOrderStatPDFReal n r lam θ γ
  let ν : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (f t))
  let _ := isProbabilityMeasure_pgdusIWOrderStatMeasure n r hlam hθ hγ
  have hint_f := integrable_pgdusIWOrderStatPDFReal n r hlam hθ hγ
  have hnn_f := pgdusIWOrderStatPDFReal_nonneg n r lam θ γ
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_f (ae_of_all _ hnn_f),
      integral_pgdusIWOrderStatPDFReal n r hlam hθ hγ, ENNReal.ofReal_one]⟩
  have hIic0 (y : ℝ) (hy : y ≤ 0) : ∫ t in Iic y, f t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Iic (a := y))] with t ht
    exact pgdusIWOrderStatPDFReal_eq_zero (not_lt.mpr (ht.trans hy))
  refine (Measure.cdf_eq_iff μ ν).mp ?_; ext x
  rw [show cdf ν x = ∫ t in Iic x, f t by
    rw [cdf_eq_real]; exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hnn_f) (measurableSet_Iic (a := x))
      (measurable_pgdusIWOrderStatPDFReal n r lam θ γ).aemeasurable]
  rcases le_or_gt x 0 with hx | hx
  · rw [cdf_pgdusIWOrderStatMeasure_of_nonpos n r hlam hθ hγ hx, hIic0 x hx]
  · rw [← Iic_union_Ioc_eq_Iic hx.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc hint_f.integrableOn hint_f.integrableOn, hIic0 0 le_rfl, zero_add,
      ← intervalIntegral.integral_of_le hx.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
        (continuous_cdf_pgdusIWOrderStatMeasure n r hlam hθ hγ).continuousOn
        (fun t ht ↦ hasDerivAt_cdf_pgdusIWOrderStatMeasure_of_pos n r hlam hθ hγ ht.1)
        hint_f.intervalIntegrable,
      cdf_pgdusIWOrderStatMeasure_of_nonpos n r hlam hθ hγ le_rfl, sub_zero]

/-! ### Probability integral transform and quantile function -/

/-- Closed-form quantile function of the `PGDUS-IW(λ, θ, γ)` distribution on `(0, 1)`. -/
def pgdusIWQuantile (lam θ γ p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-lam⁻¹) else 0

/-- Function-level unfolding of `pgdusIWQuantile`. -/
theorem pgdusIWQuantile_def (lam θ γ : ℝ) :
    pgdusIWQuantile lam θ γ = fun p ↦ if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
      θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-lam⁻¹) else 0 := by
  unfold pgdusIWQuantile; rfl

/-- Pointwise evaluation of `pgdusIWQuantile`. -/
@[simp] theorem pgdusIWQuantile_apply (lam θ γ p : ℝ) :
    pgdusIWQuantile lam θ γ p = if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
      θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-lam⁻¹) else 0 := by
  unfold pgdusIWQuantile; rfl

private lemma pgdusIWQuantile_pos {lam θ γ p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    0 < pgdusIWQuantile lam θ γ p := by
  rw [pgdusIWQuantile_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp0, hp1, hlam, hθ, hγ⟩ h)]
  exact mul_pos hθ (Real.rpow_pos_of_pos (neg_log_log_pgdus_pos hγ hp0 hp1) _)

/-- Right-inverse identity: `pgdusIWCDF lam θ γ` evaluated at `pgdusIWQuantile lam θ γ p`
equals `p` for `0 < p < 1` and `0 < lam, θ, γ`. -/
theorem pgdusIWCDF_pgdusIWQuantile {lam θ γ p : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    pgdusIWCDF lam θ γ (pgdusIWQuantile lam θ γ p) = p := by
  set u := pgdusInvDistortion γ p
  have hu := pgdusInvDistortion_mem_Ioo hγ hp0 hp1
  have hu_eq : u = Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹) := pgdusInvDistortion_of_pos hγ p
  have hneglog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hq_pos := pgdusIWQuantile_pos hp0 hp1 hlam hθ hγ
  have hpow : (pgdusIWQuantile lam θ γ p / θ) ^ (-lam) = -Real.log u := by
    rw [pgdusIWQuantile_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp0, hp1, hlam, hθ, hγ⟩ h),
      ← hu_eq, mul_div_cancel_left₀ _ hθ.ne', ← Real.rpow_mul hneglog.le,
      neg_mul_neg, inv_mul_cancel₀ hlam.ne', Real.rpow_one]
  rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hq_pos, hlam, hθ, hγ⟩ h),
    hpow, neg_neg, Real.exp_log hu.1]
  have he := pgdusDistortion_pgdusInvDistortion hγ hp0.le
  rwa [pgdusDistortion_of_pos hγ, dusDistortion_apply] at he

private lemma strictMonoOn_pgdusIWCDF_Ioi {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    StrictMonoOn (pgdusIWCDF lam θ γ) (Ioi 0) := by
  intro x hx y hy hxy
  rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hlam, hθ, hγ⟩ h),
    pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy, hlam, hθ, hγ⟩ h)]
  have hpow : (y / θ) ^ (-lam) < (x / θ) ^ (-lam) := by
    rw [Real.rpow_neg (div_nonneg hy.le hθ.le), Real.rpow_neg (div_nonneg hx.le hθ.le)]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (div_pos hx hθ) _)
      (Real.rpow_lt_rpow (div_nonneg hx.le hθ.le) (div_lt_div_of_pos_right hxy hθ) hlam)
  have he1 := exp_one_sub_one_pos
  refine Real.rpow_lt_rpow (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le))
    he1.le) (div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg hpow))) 1) he1) hγ

/-- For positive parameters and `p ∈ (0, 1)`, the measure-theoretic quantile of
`pgdusIWMeasure lam θ γ` at `p` equals `pgdusIWQuantile lam θ γ p`. -/
theorem quantile_pgdusIWMeasure_eq {lam θ γ p : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    (pgdusIWMeasure lam θ γ).quantile p = pgdusIWQuantile lam θ γ p := by
  have hmono : StrictMonoOn (cdf (pgdusIWMeasure lam θ γ))
      (cdf (pgdusIWMeasure lam θ γ) ⁻¹' Ioo 0 1) := fun x hx y hy hxy ↦ by
    have hx0 : 0 < x := by
      by_contra hle
      have h0 : cdf (pgdusIWMeasure lam θ γ) x = 0 := by
        rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ x, pgdusIWCDF_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hle
      exact (h0 ▸ hx.1).false
    rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ x,
      cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ y]
    exact strictMonoOn_pgdusIWCDF_Ioi hlam hθ hγ hx0 (hx0.trans hxy) hxy
  refine Measure.quantile_eq_of_cdf_eq (pgdusIWMeasure lam θ γ) hmono ?_ ⟨hp0, hp1⟩
  rw [cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ]
  exact pgdusIWCDF_pgdusIWQuantile hlam hθ hγ hp0 hp1

/-- Probability integral transform: pushing `pgdusIWMeasure lam θ γ` forward under
`pgdusIWCDF lam θ γ` yields the standard uniform distribution on `(0, 1]`. -/
theorem map_pgdusIWCDF_pgdusIWMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Measure.map (pgdusIWCDF lam θ γ) (pgdusIWMeasure lam θ γ) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  let _ := nullSingletonClass_pgdusIWMeasure hlam hθ hγ
  have hcdf_eq : pgdusIWCDF lam θ γ = cdf (pgdusIWMeasure lam θ γ) :=
    funext fun t ↦ (cdf_pgdusIWMeasure_eq_pgdusIWCDF hlam hθ hγ t).symm
  rw [hcdf_eq, Measure.cdf_map_eq_volume_restrict (pgdusIWMeasure lam θ γ),
    TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    MeasureTheory.restrict_Ioc_eq_restrict_Icc]

/-- Inverse transform sampling: pushing `TauCeti.Probability.uniformMeasure 0 1` forward under
`pgdusIWQuantile lam θ γ` yields `pgdusIWMeasure lam θ γ`. -/
theorem map_pgdusIWQuantile_uniformMeasure {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    (TauCeti.Probability.uniformMeasure 0 1).map (pgdusIWQuantile lam θ γ) =
      pgdusIWMeasure lam θ γ := by
  let _ := isProbabilityMeasure_pgdusIWMeasure hlam hθ hγ
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul, ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  have hae : pgdusIWQuantile lam θ γ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (pgdusIWMeasure lam θ γ).quantile :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun p hp ↦
      (quantile_pgdusIWMeasure_eq hlam hθ hγ hp.1 hp.2).symm)
  rw [Measure.map_congr hae, Measure.map_quantile_volume_Ioo]

/-! ### Raw moments `E[T^s]` and integrability characterization -/

private noncomputable def momentCoreIntegrand (lam γ s u : ℝ) : ℝ :=
  u ^ (-s / lam) * Real.exp (-u) * Real.exp (Real.exp (-u)) *
    (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1)

private lemma momentCoreIntegrand_nonneg {lam γ s u : ℝ} (hu : 0 < u) :
    0 ≤ momentCoreIntegrand lam γ s u := by
  have hsub_nonneg : 0 ≤ Real.exp (Real.exp (-u)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (Real.exp_pos _).le)
  dsimp only [momentCoreIntegrand]; positivity

private lemma measurable_momentCoreIntegrand (lam γ s : ℝ) :
    Measurable (momentCoreIntegrand lam γ s) := by
  change Measurable fun u : ℝ ↦ u ^ (-s / lam) * Real.exp (-u) *
    Real.exp (Real.exp (-u)) * (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1)
  fun_prop

private lemma invWeibullSubst_props {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    let φ : ℝ → ℝ := fun t ↦ (t / θ) ^ (-lam)
    let φ' : ℝ → ℝ := fun t ↦ -(lam / θ) * (t / θ) ^ (-(lam + 1))
    (∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t) ∧ InjOn φ (Ioi 0) ∧
      φ '' Ioi 0 = Ioi 0 ∧ ∀ t : ℝ, 0 < t → |φ' t| = lam * θ ^ lam * t ^ (-(lam + 1)) := by
  refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · refine (((hasDerivAt_id t).div_const θ).rpow_const (p := -lam)
      (Or.inl (div_pos ht hθ).ne')).hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq, show -lam - 1 = -(lam + 1) by ring]; ring
  · have hinv := congrArg (fun x ↦ x ^ (-lam⁻¹)) h12
    rw [← Real.rpow_mul (div_nonneg ht₁.le hθ.le), ← Real.rpow_mul (div_nonneg ht₂.le hθ.le),
      neg_mul_neg, mul_inv_cancel₀ hlam.ne', Real.rpow_one, Real.rpow_one] at hinv
    exact (div_left_inj₀ hθ.ne').mp hinv
  · ext u; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (div_pos ht hθ) _, fun hu ↦
      ⟨θ * u ^ (-lam⁻¹), mul_pos hθ (Real.rpow_pos_of_pos hu _), ?_⟩⟩
    rw [mul_div_cancel_left₀ _ hθ.ne', ← Real.rpow_mul hu.le,
      neg_mul_neg, inv_mul_cancel₀ hlam.ne', Real.rpow_one]
  · dsimp only
    have hpos : 0 < (lam / θ) * (t / θ) ^ (-(lam + 1)) :=
      mul_pos (div_pos hlam hθ) (Real.rpow_pos_of_pos (div_pos ht hθ) _)
    rw [abs_of_neg (by linarith), neg_mul, neg_neg, Real.div_rpow ht.le hθ.le,
      Real.rpow_neg hθ.le, Real.rpow_add hθ, Real.rpow_one]; field_simp [hθ.ne']

private lemma pgdusIW_subst_integrand_eq {lam θ γ s t : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (ht : 0 < t) :
    pgdusIWPDFReal lam θ γ t • t ^ s = (lam * θ ^ lam * t ^ (-(lam + 1))) •
      ((γ * θ ^ s / (Real.exp 1 - 1) ^ γ) * momentCoreIntegrand lam γ s ((t / θ) ^ (-lam))) := by
  have hpow : ((t / θ) ^ (-lam)) ^ (-s / lam) = t ^ s * θ ^ (-s) := by
    rw [← Real.rpow_mul (div_nonneg ht.le hθ.le), show (-lam) * (-s / lam) = s by
      field_simp [hlam.ne'], Real.div_rpow ht.le hθ.le, Real.rpow_neg hθ.le, div_eq_mul_inv]
  have hθs : θ ^ s * θ ^ (-s) = 1 := by rw [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]
  rw [smul_eq_mul, smul_eq_mul, pgdusIWPDFReal_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht, hlam, hθ, hγ⟩ h)]
  dsimp only [momentCoreIntegrand]; rw [hpow]
  have hE : (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) * (t ^ s * θ ^ (-s)) =
      γ / (Real.exp 1 - 1) ^ γ * t ^ s := by
    calc (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) * (t ^ s * θ ^ (-s))
        = (γ * (θ ^ s * θ ^ (-s)) / (Real.exp 1 - 1) ^ γ) * t ^ s := by ring
      _ = γ / (Real.exp 1 - 1) ^ γ * t ^ s := by rw [hθs, mul_one]
  linear_combination -(lam * θ ^ lam * t ^ (-(lam + 1)) * Real.exp (-(t / θ) ^ (-lam)) *
    Real.exp (Real.exp (-(t / θ) ^ (-lam))) *
    (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) ^ (γ - 1)) * hE

private lemma change_var_pgdusIW_integrable {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ t ^ s) (pgdusIWMeasure lam θ γ) ↔
      IntegrableOn (momentCoreIntegrand lam γ s) (Ioi 0) := by
  rw [pgdusIWMeasure_eq_withDensity hlam hθ hγ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ))]
  have hsupp : Integrable (fun t : ℝ ↦ pgdusIWPDFReal lam θ γ t • t ^ s) volume ↔
      IntegrableOn (fun t : ℝ ↦ pgdusIWPDFReal lam θ γ t • t ^ s) (Ioi 0) := by
    refine (integrableOn_iff_integrable_of_support_subset fun t ht ↦ ?_).symm
    by_contra ht0; apply ht
    rw [smul_eq_mul, pgdusIWPDFReal_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ht0),
      zero_mul]
  obtain ⟨hderiv, hinj, himg, habs⟩ := invWeibullSubst_props hlam hθ
  let C : ℝ := γ * θ ^ s / (Real.exp 1 - 1) ^ γ
  have hC_pos : 0 < C := by have hexp1_pos := exp_one_sub_one_pos; positivity
  have hcv := integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun u ↦ C * momentCoreIntegrand lam γ s u)
  rw [himg] at hcv
  have hcongr : IntegrableOn (fun t : ℝ ↦ pgdusIWPDFReal lam θ γ t • t ^ s) (Ioi 0) ↔
      IntegrableOn (fun t ↦ |-(lam / θ) * (t / θ) ^ (-(lam + 1))| •
        (C * momentCoreIntegrand lam γ s ((t / θ) ^ (-lam)))) (Ioi 0) :=
    integrableOn_congr_fun (fun t ht ↦ by
      rw [habs t ht]; exact pgdusIW_subst_integrand_eq hlam hθ hγ ht) measurableSet_Ioi
  rw [hsupp, hcongr, ← hcv]
  exact ⟨fun h ↦ (h.const_mul C⁻¹).congr (ae_of_all _ fun u ↦ inv_mul_cancel_left₀ hC_pos.ne' _),
    fun h ↦ h.const_mul C⟩

private lemma change_var_pgdusIW_integral {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    ∫ t, t ^ s ∂(pgdusIWMeasure lam θ γ) =
      (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) * ∫ u in Ioi 0, momentCoreIntegrand lam γ s u := by
  rw [pgdusIWMeasure_eq_withDensity hlam hθ hγ,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_pgdusIWPDFReal lam θ γ).aemeasurable
      (ae_of_all _ (pgdusIWPDFReal_nonneg lam θ γ)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t (ht : t ∉ Ioi (0 : ℝ)) ↦ by
      rw [smul_eq_mul, pgdusIWPDFReal_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 ht),
        zero_mul]]
  obtain ⟨hderiv, hinj, himg, habs⟩ := invWeibullSubst_props hlam hθ
  let C : ℝ := γ * θ ^ s / (Real.exp 1 - 1) ^ γ
  have hcv := integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun u ↦ C * momentCoreIntegrand lam γ s u)
  rw [himg] at hcv; rw [← integral_const_mul C, hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [habs t ht]; exact pgdusIW_subst_integrand_eq hlam hθ hγ ht

private lemma momentCoreIntegrand_Ioc_bounds {lam γ s : ℝ} :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      c₁ * u ^ (-s / lam) ≤ momentCoreIntegrand lam γ s u ∧
        momentCoreIntegrand lam γ s u ≤ c₂ * u ^ (-s / lam) := by
  set a := Real.exp (Real.exp (-1)) - 1; set b := Real.exp 1 - 1
  have ha0 : 0 < a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos (-1)))
  have hb0 : 0 < b := exp_one_sub_one_pos
  let c₁ : ℝ := Real.exp (-1) * Real.exp (Real.exp (-1)) * min (a ^ (γ - 1)) (b ^ (γ - 1))
  let c₂ : ℝ := Real.exp 1 * max (a ^ (γ - 1)) (b ^ (γ - 1))
  refine ⟨c₁, c₂, by positivity, by positivity, fun u hu ↦ ?_⟩
  have hexp_lo : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hu.2.le)
  have hexp_hi : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)
  have hA_lo : a ≤ Real.exp (Real.exp (-u)) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hexp_lo) 1
  have hA_hi : Real.exp (Real.exp (-u)) - 1 ≤ b :=
    sub_le_sub_right (Real.exp_le_exp.mpr hexp_hi) 1
  have hpow : min (a ^ (γ - 1)) (b ^ (γ - 1)) ≤ (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1) ∧
      (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1) ≤ max (a ^ (γ - 1)) (b ^ (γ - 1)) := by
    rcases le_or_gt 0 (γ - 1) with hge | hlt
    · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha0.le hA_lo hge),
        (Real.rpow_le_rpow (ha0.le.trans hA_lo) hA_hi hge).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha0.trans_le hA_lo)
          hA_hi hlt.le), (Real.rpow_le_rpow_of_nonpos ha0 hA_lo hlt.le).trans (le_max_left _ _)⟩
  have hmin_nn : 0 ≤ min (a ^ (γ - 1)) (b ^ (γ - 1)) :=
    le_min (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg hb0.le _)
  have h12 : Real.exp (-u) * Real.exp (Real.exp (-u)) ≤ Real.exp 1 := by
    simpa only [one_mul] using mul_le_mul hexp_hi (Real.exp_le_exp.mpr hexp_hi)
      (Real.exp_pos _).le zero_le_one
  have hW_lo : c₁ ≤ Real.exp (-u) * Real.exp (Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1) := mul_le_mul (mul_le_mul hexp_lo
    (Real.exp_le_exp.mpr hexp_lo) (Real.exp_pos _).le (Real.exp_pos _).le) hpow.1 hmin_nn
    (by positivity)
  have hW_hi : Real.exp (-u) * Real.exp (Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1) ≤ c₂ := mul_le_mul h12 hpow.2
    (Real.rpow_nonneg (ha0.le.trans hA_lo) _) (Real.exp_pos _).le
  have hu_nn := Real.rpow_nonneg hu.1.le (-s / lam)
  have hcore : momentCoreIntegrand lam γ s u = (Real.exp (-u) * Real.exp (Real.exp (-u)) *
      (Real.exp (Real.exp (-u)) - 1) ^ (γ - 1)) * u ^ (-s / lam) := by
    dsimp only [momentCoreIntegrand]; ring
  rw [hcore]
  exact ⟨mul_le_mul_of_nonneg_right hW_lo hu_nn, mul_le_mul_of_nonneg_right hW_hi hu_nn⟩

private lemma integrableOn_Ioi_one_momentCoreIntegrand {lam γ s : ℝ} (hγ : 0 < γ) :
    IntegrableOn (momentCoreIntegrand lam γ s) (Ioi 1) := by
  let C : ℝ := Real.exp 1 * max (Real.exp (γ - 1)) 1
  have hbound : ∀ u ∈ Ioi (1 : ℝ),
      ‖momentCoreIntegrand lam γ s u‖ ≤ C * (u ^ (-s / lam) * Real.exp (-γ * u)) := fun u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (momentCoreIntegrand_nonneg hu0)]
    set z := Real.exp (-u)
    have hz0 : 0 < z := Real.exp_pos (-u)
    have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le)
    have hb1 : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
    have h1z : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have h2 : (1 - z) * Real.exp z ≤ 1 := by
      simpa [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos z).ne'] using
        mul_le_mul_of_nonneg_right h1z (Real.exp_pos z).le
    have hb2 : Real.exp z - 1 ≤ Real.exp 1 * z :=
      (show Real.exp z - 1 ≤ z * Real.exp z by linarith).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz1) hz0.le).trans_eq (mul_comm _ _))
    have hpow_z : (Real.exp z - 1) ^ (γ - 1) ≤ max (Real.exp (γ - 1)) 1 * z ^ (γ - 1) := by
      rcases le_or_gt 0 (γ - 1) with hge | hlt
      · calc (Real.exp z - 1) ^ (γ - 1) ≤ (Real.exp 1 * z) ^ (γ - 1) :=
            Real.rpow_le_rpow (sub_nonneg.mpr (Real.one_le_exp hz0.le)) hb2 hge
          _ = Real.exp (γ - 1) * z ^ (γ - 1) := by
            rw [Real.mul_rpow (Real.exp_pos 1).le hz0.le, ← Real.exp_mul, one_mul]
          _ ≤ max (Real.exp (γ - 1)) 1 * z ^ (γ - 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz0.le _)
      · exact (Real.rpow_le_rpow_of_nonpos hz0 hb1 hlt.le).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hz0.le _) (le_max_right _ _))
    have hz_pow : z * z ^ (γ - 1) = Real.exp (-γ * u) := by
      rw [← Real.rpow_one_add' hz0.le (by linarith : (1 : ℝ) + (γ - 1) ≠ 0),
        show (1 : ℝ) + (γ - 1) = γ by ring, ← Real.exp_mul]; congr 1; ring
    have hexp_z : Real.exp z ≤ Real.exp 1 := Real.exp_le_exp.mpr hz1
    have hA_nn : 0 ≤ (Real.exp z - 1) ^ (γ - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr (Real.one_le_exp hz0.le)) _
    calc momentCoreIntegrand lam γ s u
        = u ^ (-s / lam) * z * Real.exp z * (Real.exp z - 1) ^ (γ - 1) := rfl
      _ ≤ u ^ (-s / lam) * z * Real.exp 1 * (max (Real.exp (γ - 1)) 1 * z ^ (γ - 1)) := by gcongr
      _ = C * (u ^ (-s / lam) * Real.exp (-γ * u)) := by rw [← hz_pow]; dsimp only [C]; ring
  have hcont_maj : ContinuousOn (fun u : ℝ ↦ C * (u ^ (-s / lam) * Real.exp (-γ * u))) (Ici 1) :=
    ContinuousOn.mul continuousOn_const (ContinuousOn.mul
      (continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le zero_lt_one hu).ne')
      (by fun_prop))
  have hlo : (fun u : ℝ ↦ C * (u ^ (-s / lam) * Real.exp (-γ * u))) =o[atTop]
      fun u : ℝ ↦ Real.exp (-(γ / 2) * u) := by
    refine Asymptotics.isLittleO_of_tendsto (fun u hu ↦ absurd hu (Real.exp_pos _).ne') ?_
    rw [show (fun u : ℝ ↦ (C * (u ^ (-s / lam) * Real.exp (-γ * u))) / Real.exp (-(γ / 2) * u)) =
        fun u : ℝ ↦ C * (Real.exp ((γ / 2) * u) / u ^ (-s / lam))⁻¹ by
      ext u
      have he : Real.exp (-γ * u) / Real.exp (-(γ / 2) * u) = (Real.exp ((γ / 2) * u))⁻¹ := by
        rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; ring
      rw [mul_div_assoc, mul_div_assoc, he, inv_div]; ring]
    have htend := ((tendsto_exp_mul_div_rpow_atTop (-s / lam) (γ / 2)
      (half_pos hγ)).inv_tendsto_atTop).const_mul C
    rwa [mul_zero] at htend
  exact (integrable_of_isBigO_exp_neg (half_pos hγ) hcont_maj hlo.isBigO).mono'
    (measurable_momentCoreIntegrand lam γ s).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono hbound)

/-- Integrability of `t ↦ t ^ s` under `pgdusIWMeasure lam θ γ`: `E[T^s]` exists iff `s < lam`. -/
theorem integrable_rpow_pgdusIWMeasure_iff {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ t ^ s) (pgdusIWMeasure lam θ γ) ↔ s < lam := by
  rw [change_var_pgdusIW_integrable hlam hθ hγ]
  obtain ⟨c₁, c₂, hc₁, _, hbounds⟩ :=
    momentCoreIntegrand_Ioc_bounds (lam := lam) (γ := γ) (s := s)
  have hsplit : IntegrableOn (momentCoreIntegrand lam γ s) (Ioi 0) ↔
      IntegrableOn (momentCoreIntegrand lam γ s) (Ioo 0 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, integrableOn_Ioi_one_momentCoreIntegrand hγ⟩⟩
  have hrpow : IntegrableOn (momentCoreIntegrand lam γ s) (Ioo 0 1) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ (-s / lam)) (Ioo 0 1) := by
    refine ⟨fun h ↦ (h.const_mul c₁⁻¹).mono' (measurable_id.pow_const _).aestronglyMeasurable ?_,
      fun h ↦ (h.const_mul c₂).mono'
        (measurable_momentCoreIntegrand lam γ s).aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
      exact le_trans (by field_simp [hc₁.ne']; rfl)
        (mul_le_mul_of_nonneg_left (hbounds u hu).1 (inv_nonneg.mpr hc₁.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (momentCoreIntegrand_nonneg hu.1)]; exact (hbounds u hu).2
  rw [hsplit, hrpow, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, neg_div,
    neg_lt_neg_iff, div_lt_one hlam]

/-- Integrability of `t ↦ t ^ n` (`n : ℕ`) under `pgdusIWMeasure lam θ γ` holds iff
`(n : ℝ) < lam`. -/
theorem integrable_pow_pgdusIWMeasure_iff {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n) (pgdusIWMeasure lam θ γ) ↔ (n : ℝ) < lam := by
  rw [show (fun t : ℝ ↦ t ^ n) = fun t : ℝ ↦ t ^ (n : ℝ) from funext fun t ↦
    (Real.rpow_natCast t n).symm]
  exact integrable_rpow_pgdusIWMeasure_iff hlam hθ hγ

/-- Individual term `(k, m)` in the double-series expansion of the `s`-th raw moment
`E[T^s]` of `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWMomentTerm (lam _θ γ s : ℝ) (k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (γ - 1) k * ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
    (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam))

/-- Function-level unfolding of `pgdusIWMomentTerm`. -/
theorem pgdusIWMomentTerm_def (lam _θ γ s : ℝ) (k : ℕ) :
    pgdusIWMomentTerm lam _θ γ s k = fun m : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose (γ - 1) k *
      ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam)) := by
  unfold pgdusIWMomentTerm; rfl

/-- Pointwise evaluation of `pgdusIWMomentTerm`. -/
@[simp] theorem pgdusIWMomentTerm_apply (lam _θ γ s : ℝ) (k m : ℕ) :
    pgdusIWMomentTerm lam _θ γ s k m = (-1 : ℝ) ^ k * Ring.choose (γ - 1) k *
      ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam)) := by
  unfold pgdusIWMomentTerm; rfl

/-- Closed-form double-series representation of the `s`-th raw moment `E[T^s]` of
`PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWMomentSeries (lam θ γ s : ℝ) : ℝ :=
  (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) * ∑' k : ℕ, ∑' m : ℕ, pgdusIWMomentTerm lam θ γ s k m

/-- Unfolding of `pgdusIWMomentSeries`. -/
theorem pgdusIWMomentSeries_def (lam θ γ s : ℝ) : pgdusIWMomentSeries lam θ γ s =
    (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) *
      ∑' k : ℕ, ∑' m : ℕ, pgdusIWMomentTerm lam θ γ s k m := by
  unfold pgdusIWMomentSeries; rfl

/-- Pointwise evaluation of `pgdusIWMomentSeries`. -/
@[simp] theorem pgdusIWMomentSeries_apply (lam θ γ s : ℝ) : pgdusIWMomentSeries lam θ γ s =
    (γ * θ ^ s / (Real.exp 1 - 1) ^ γ) *
      ∑' k : ℕ, ∑' m : ℕ, pgdusIWMomentTerm lam θ γ s k m := by
  unfold pgdusIWMomentSeries; rfl

private lemma neg_one_pow_mul_choose_eq (r : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * Ring.choose r k =
      (∏ j ∈ Finset.range k, ((j : ℝ) - r)) / (k.factorial : ℝ) := by
  have hdesc : ∀ n : ℕ, (-1 : ℝ) ^ n * (descPochhammer ℤ n).smeval r =
      ∏ j ∈ Finset.range n, ((j : ℝ) - r) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one,
        pow_succ, Finset.prod_range_succ, ← ih]; ring
  rw [Ring.choose_eq_smul, smul_eq_mul, mul_left_comm, hdesc k, div_eq_inv_mul]

private lemma choose_tail_const_sign (γ : ℝ) :
    ∃ (N : ℕ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ j : ℕ, 0 ≤ σ * ((-1 : ℝ) ^ (j + N) * Ring.choose (γ - 1) (j + N)) := by
  let N := ⌈γ⌉₊; let C₀ : ℝ := ∏ i ∈ Finset.range N, ((i : ℝ) + 1 - γ)
  let σ : ℝ := if 0 ≤ C₀ then 1 else -1
  refine ⟨N, σ, by dsimp only [σ]; split_ifs <;> simp, fun j ↦ ?_⟩
  rw [add_comm j N, neg_one_pow_mul_choose_eq,
    show ∏ i ∈ Finset.range (N + j), ((i : ℝ) - (γ - 1)) =
      C₀ * ∏ i ∈ Finset.range j, (((N + i : ℕ) : ℝ) + 1 - γ) by
        rw [show (fun i : ℕ ↦ (i : ℝ) - (γ - 1)) = fun i : ℕ ↦ (i : ℝ) + 1 - γ by ext; ring,
          Finset.prod_range_add], mul_div_assoc, ← mul_assoc]
  exact mul_nonneg (by dsimp only [σ]; split_ifs with h <;> linarith) (div_nonneg
    (Finset.prod_nonneg fun i _ ↦ by
      have hceil := Nat.le_ceil γ; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
    (Nat.cast_nonneg _))

private noncomputable def momentPiece (lam γ s : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * Ring.choose (γ - 1) k * u ^ (-s / lam) *
    Real.exp (-u) * Real.exp ((γ - (k : ℝ)) * Real.exp (-u))

private lemma measurable_momentPiece (lam γ s : ℝ) (k : ℕ) :
    Measurable (momentPiece lam γ s k) := by
  change Measurable fun u : ℝ ↦ (-1 : ℝ) ^ k * Ring.choose (γ - 1) k * u ^ (-s / lam) *
    Real.exp (-u) * Real.exp ((γ - (k : ℝ)) * Real.exp (-u))
  fun_prop

private lemma integrableOn_exp_neg_rpow {lam s : ℝ} (hlam : 0 < lam) (hs : s < lam) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (-s / lam)) (Ioi 0) := by
  have ha : 0 < 1 - s / lam := by rw [sub_pos, div_lt_one hlam]; exact hs
  simpa only [show (1 - s / lam) - 1 = -s / lam by ring] using Real.GammaIntegral_convergent ha

private lemma hasSum_momentPiece (lam γ s u : ℝ) :
    HasSum (fun k : ℕ ↦ momentPiece lam γ s k u) (momentCoreIntegrand lam γ s u) := by
  set z := Real.exp (-u); have hz_pos : 0 < z := Real.exp_pos (-u)
  have hball : -Real.exp (-z) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_one,
      abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr hz_pos
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := γ - 1)).hasSum hball
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    neg_pow (Real.exp (-z)), ← sub_eq_add_neg] at hbin
  rw [show 1 + (0 - Real.exp (-z)) = 1 - Real.exp (-z) by ring] at hbin
  have h1z : 0 < 1 - Real.exp (-z) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_pos))
  have hez : Real.exp z - 1 = Real.exp z * (1 - Real.exp (-z)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hγz : Real.exp z * Real.exp z ^ (γ - 1) = Real.exp (γ * z) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos z), Real.log_exp, ← Real.exp_add]; congr 1; ring
  have hfac : u ^ (-s / lam) * Real.exp (-u) * Real.exp (γ * z) * (1 - Real.exp (-z)) ^ (γ - 1) =
      momentCoreIntegrand lam γ s u := by
    dsimp only [momentCoreIntegrand]; rw [hez, Real.mul_rpow (Real.exp_pos z).le h1z.le]
    linear_combination (u ^ (-s / lam) * z * (1 - Real.exp (-z)) ^ (γ - 1)) * hγz.symm
  rw [← hfac]
  refine (hbin.mul_left (u ^ (-s / lam) * Real.exp (-u) * Real.exp (γ * z))).congr_fun fun k ↦ ?_
  have hexp_k : Real.exp (γ * z) * Real.exp (-z) ^ k = Real.exp ((γ - (k : ℝ)) * z) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  dsimp only [momentPiece]; rw [← hexp_k]; ring

private lemma integrableOn_momentPiece {lam γ s : ℝ} (hlam : 0 < lam) (hs : s < lam) (k : ℕ) :
    IntegrableOn (momentPiece lam γ s k) (Ioi 0) := by
  let C : ℝ := |(-1 : ℝ) ^ k * Ring.choose (γ - 1) k| * Real.exp |γ - (k : ℝ)|
  refine ((integrableOn_exp_neg_rpow hlam hs).const_mul C).mono'
    (measurable_momentPiece lam γ s k).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hexp_le : Real.exp ((γ - (k : ℝ)) * Real.exp (-u)) ≤ Real.exp |γ - (k : ℝ)| :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0.le))))
  dsimp only [momentPiece]
  rw [Real.norm_eq_abs, abs_mul (_ * u ^ (-s / lam) * _), abs_mul (_ * u ^ (-s / lam)), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_pos (Real.exp_pos (-u)),
    abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by dsimp only [C]; ring)

private lemma integral_momentPiece_eq {lam θ γ s : ℝ} (hlam : 0 < lam) (hs : s < lam) (k : ℕ) :
    HasSum (pgdusIWMomentTerm lam θ γ s k) (∫ u in Ioi 0, momentPiece lam γ s k u) := by
  have ha : 0 < 1 - s / lam := by rw [sub_pos, div_lt_one hlam]; exact hs
  let c : ℝ := (-1 : ℝ) ^ k * Ring.choose (γ - 1) k
  let F : ℕ → ℝ → ℝ := fun m u ↦
    c * ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) * (u ^ (-s / lam) * Real.exp (-((m + 1 : ℕ) * u)))
  have hgam_eq (m : ℕ) : ∫ u in Ioi 0, u ^ (-s / lam) * Real.exp (-((m + 1 : ℕ) * u)) =
      Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simpa only [show 1 - s / lam - 1 = -s / lam by ring, _root_.one_div,
      Real.inv_rpow hm_pos.le, inv_mul_eq_div, Nat.cast_add, Nat.cast_one] using
      Real.integral_rpow_mul_exp_neg_mul_Ioi ha hm_pos
  have hF_int (m : ℕ) : IntegrableOn (F m) (Ioi 0) := by
    refine ((integrableOn_exp_neg_rpow hlam hs).const_mul
      |c * ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ))|).mono' (by dsimp only [F]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hexp : Real.exp (-(((m + 1 : ℕ) : ℝ) * u)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul (c * _), abs_mul (u ^ (-s / lam)),
      abs_of_nonneg (Real.rpow_nonneg hu.le _), abs_of_pos (Real.exp_pos _),
      mul_comm (Real.exp (-u))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _))
      (abs_nonneg _)
  have hF_norm_sum : Summable fun m : ℕ ↦ ∫ u in Ioi 0, ‖F m u‖ := by
    refine .of_nonneg_of_le (fun m ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((Real.summable_pow_div_factorial |γ - (k : ℝ)|).mul_left
        (|c| * Real.Gamma (1 - s / lam)))
    have hnorm_eq : ∀ u ∈ Ioi (0 : ℝ), ‖F m u‖ = (|c| * (|γ - (k : ℝ)| ^ m / (m.factorial : ℝ))) *
        (u ^ (-s / lam) * Real.exp (-((m + 1 : ℕ) * u))) := fun u hu ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul (c * _), abs_mul c, abs_div, abs_pow,
        abs_of_nonneg (a := (m.factorial : ℝ)) (Nat.cast_nonneg _), abs_mul (u ^ (-s / lam)),
        abs_of_nonneg (Real.rpow_nonneg hu.le _), abs_of_pos (Real.exp_pos _), mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi hnorm_eq, integral_const_mul, hgam_eq m]
    have hdiv_le : Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam) ≤
        Real.Gamma (1 - s / lam) := div_le_self (Real.Gamma_pos_of_pos ha).le
      (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) ha.le)
    exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans_eq (by ring)
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htsum_eq : ∫ u in Ioi 0, (∑' m : ℕ, F m u) = ∫ u in Ioi 0, momentPiece lam γ s k u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hexp : Real.exp ((γ - (k : ℝ)) * Real.exp (-u)) =
        ∑' m : ℕ, ((γ - (k : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(m : ℝ) * u) := by
      rw [congrFun Real.exp_eq_exp_ℝ ((γ - (k : ℝ)) * Real.exp (-u)), NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun m ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul, show (m : ℝ) * (-u) = -(m : ℝ) * u by ring,
        mul_div_right_comm]
    dsimp only [momentPiece]; rw [hexp, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_; dsimp only [F, c]
    rw [← show Real.exp (-u) * Real.exp (-(m : ℝ) * u) = Real.exp (-((m + 1 : ℕ) * u)) by
      rw [← Real.exp_add]; congr 1; push_cast; ring]; ring
  rw [htsum_eq] at hsum
  exact hsum.congr_fun fun m ↦ by
    dsimp only [F]; rw [integral_const_mul, hgam_eq m, pgdusIWMomentTerm_apply]

/-- For `0 < lam` and `s < lam`, the inner moment series `m ↦ pgdusIWMomentTerm lam θ γ s k m`
is summable for every `k : ℕ`. -/
theorem summable_pgdusIWMomentTerm {lam θ γ s : ℝ} (hlam : 0 < lam) (hs : s < lam) (k : ℕ) :
    Summable (pgdusIWMomentTerm lam θ γ s k) :=
  (integral_momentPiece_eq (θ := θ) hlam hs k).summable

private lemma tsum_integral_momentPiece {lam γ s : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hs : s < lam) :
    Summable (fun k : ℕ ↦ ∫ u in Ioi 0, momentPiece lam γ s k u) ∧
      ∑' k : ℕ, ∫ u in Ioi 0, momentPiece lam γ s k u =
        ∫ u in Ioi 0, momentCoreIntegrand lam γ s u := by
  have hint_core := (change_var_pgdusIW_integrable (θ := 1) hlam zero_lt_one hγ).mp
    ((integrable_rpow_pgdusIWMeasure_iff hlam zero_lt_one hγ).mpr hs)
  have hint_k := integrableOn_momentPiece (lam := lam) (γ := γ) (s := s) hlam hs
  obtain ⟨N, σ, hσ, hsign⟩ := choose_tail_const_sign γ
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let R : ℝ → ℝ := fun u ↦ σ * (momentCoreIntegrand lam γ s u -
    ∑ k ∈ Finset.range N, momentPiece lam γ s k u)
  let φ : ℕ → ℝ → ℝ := fun j u ↦ σ * momentPiece lam γ s (j + N) u
  have hR_int : IntegrableOn R (Ioi 0) :=
    (hint_core.sub (integrable_finsetSum _ fun k _ ↦ hint_k k)).const_mul σ
  have hφ_nn (j : ℕ) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ φ j u := by
    have hu0 : 0 < u := hu
    have hfac : φ j u = (σ * ((-1 : ℝ) ^ (j + N) * Ring.choose (γ - 1) (j + N))) *
        (u ^ (-s / lam) * Real.exp (-u) * Real.exp ((γ - ((j + N : ℕ) : ℝ)) * Real.exp (-u))) := by
      dsimp only [φ, momentPiece]; ring
    rw [hfac]; exact mul_nonneg (hsign j) (by positivity)
  have hφ_sum (u : ℝ) : HasSum (fun j : ℕ ↦ φ j u) (R u) := by
    simpa only [R, φ, mul_sub] using
      ((hasSum_nat_add_iff' N).mpr (hasSum_momentPiece lam γ s u)).mul_left σ
  have hR_nn {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ R u := by
    rw [← (hφ_sum u).tsum_eq]; exact tsum_nonneg fun j ↦ hφ_nn j hu
  have hlin_eq : ENNReal.ofReal (∫ u in Ioi 0, R u) =
      ∑' j : ℕ, ENNReal.ofReal (∫ u in Ioi 0, φ j u) := by
    have hae : (fun u ↦ ENNReal.ofReal (R u)) =ᵐ[volume.restrict (Ioi 0)]
        fun u ↦ ∑' j : ℕ, ENNReal.ofReal (φ j u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [← (hφ_sum u).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hφ_nn j hu) (hφ_sum u).summable]
    rw [ofReal_integral_eq_lintegral_ofReal hR_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hR_nn hu),
      lintegral_congr_ae hae, lintegral_tsum fun j ↦ by dsimp only [φ, momentPiece]; fun_prop]
    exact tsum_congr fun j ↦ (ofReal_integral_eq_lintegral_ofReal ((hint_k (j + N)).const_mul σ)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hφ_nn j hu)).symm
  have hφ_int_nn (j : ℕ) : 0 ≤ ∫ u in Ioi 0, φ j u :=
    setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ hφ_nn j hu
  have hsumm_φ : Summable fun j : ℕ ↦ ∫ u in Ioi 0, φ j u := by
    have hne : (∑' j : ℕ, ENNReal.ofReal (∫ u in Ioi 0, φ j u)) ≠ ⊤ :=
      hlin_eq ▸ ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (hφ_int_nn _)] using ENNReal.summable_toReal hne
  have htsum_φ : ∑' j : ℕ, ∫ u in Ioi 0, φ j u = ∫ u in Ioi 0, R u := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hφ_int_nn)
        (setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ hR_nn hu),
      ENNReal.ofReal_tsum_of_nonneg hφ_int_nn hsumm_φ, hlin_eq]
  have hφ_unmul (j : ℕ) :
      σ * ∫ u in Ioi 0, φ j u = ∫ u in Ioi 0, momentPiece lam γ s (j + N) u := by
    dsimp only [φ]; rw [integral_const_mul, ← mul_assoc, hσ_sq, one_mul]
  have hsumm_all : Summable fun k : ℕ ↦ ∫ u in Ioi 0, momentPiece lam γ s k u :=
    (summable_nat_add_iff N).mp ((hsumm_φ.mul_left σ).congr hφ_unmul)
  have htsum_shift : ∑' j : ℕ, ∫ u in Ioi 0, momentPiece lam γ s (j + N) u =
      (∫ u in Ioi 0, momentCoreIntegrand lam γ s u) -
        ∑ k ∈ Finset.range N, ∫ u in Ioi 0, momentPiece lam γ s k u := by
    have hmul := congrArg (σ * ·) htsum_φ
    rw [← tsum_mul_left, tsum_congr hφ_unmul] at hmul; dsimp only [R] at hmul
    rwa [integral_const_mul, integral_sub hint_core (integrable_finsetSum _ fun k _ ↦ hint_k k),
      integral_finsetSum _ fun k _ ↦ hint_k k, ← mul_assoc, hσ_sq, one_mul] at hmul
  exact ⟨hsumm_all, by rw [← hsumm_all.sum_add_tsum_nat_add N, htsum_shift, add_sub_cancel]⟩

/-- For `0 < lam, γ` and `s < lam`, the outer moment series
`k ↦ ∑' m : ℕ, pgdusIWMomentTerm lam θ γ s k m` is summable. -/
theorem summable_tsum_pgdusIWMomentTerm {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hs : s < lam) :
    Summable fun k : ℕ ↦ ∑' m : ℕ, pgdusIWMomentTerm lam θ γ s k m :=
  (tsum_integral_momentPiece hlam hγ hs).1.congr fun k ↦
    (integral_momentPiece_eq (θ := θ) (γ := γ) hlam hs k).tsum_eq.symm

/-- Exact double-series expansion of the `s`-th raw moment `E[T^s]` of `PGDUS-IW(λ, θ, γ)`
for `0 < lam, θ, γ` and `s < lam`. -/
theorem integral_rpow_pgdusIWMeasure {lam θ γ s : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hs : s < lam) :
    ∫ t, t ^ s ∂(pgdusIWMeasure lam θ γ) = pgdusIWMomentSeries lam θ γ s := by
  rw [change_var_pgdusIW_integral hlam hθ hγ, pgdusIWMomentSeries_apply,
    ← (tsum_integral_momentPiece hlam hγ hs).2]
  exact congrArg _ (tsum_congr fun k ↦ (integral_momentPiece_eq (θ := θ) hlam hs k).tsum_eq.symm)

/-- Finite-sum specialization of the `s`-th raw moment `E[T^s]` when the shape parameter is a
positive integer `γ = n ≥ 1`. -/
theorem integral_rpow_pgdusIWMeasure_nat {lam θ s : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    {n : ℕ} (hn : 1 ≤ n) (hs : s < lam) :
    ∫ t, t ^ s ∂(pgdusIWMeasure lam θ (n : ℝ)) =
      ((n : ℝ) * θ ^ s / (Real.exp 1 - 1) ^ n) *
        ∑ k ∈ Finset.range n, ∑' m : ℕ,
          (-1 : ℝ) ^ k * (((n - 1).choose k : ℕ) : ℝ) *
            (((n : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
            (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam)) := by
  rw [integral_rpow_pgdusIWMeasure hlam hθ (Nat.cast_pos.mpr hn) hs, pgdusIWMomentSeries_apply,
    Real.rpow_natCast]
  have hchoose (k : ℕ) : Ring.choose ((n : ℝ) - 1) k = (((n - 1).choose k : ℕ) : ℝ) := by
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
      Ring.choose_natCast]
  rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
    have hnot : ¬ k < n := Finset.mem_range.not.mp hk
    have hk' : n - 1 < k := by omega
    simp [pgdusIWMomentTerm_apply, hchoose k, Nat.choose_eq_zero_of_lt hk']]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ tsum_congr fun m ↦ by
    rw [pgdusIWMomentTerm_apply, hchoose k])

/-- Integer-order raw moment identity `E[T^n]` for `n : ℕ` with `(n : ℝ) < lam`. -/
theorem integral_pow_pgdusIWMeasure {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} (hn : (n : ℝ) < lam) :
    ∫ t, t ^ n ∂(pgdusIWMeasure lam θ γ) = pgdusIWMomentSeries lam θ γ n := by
  rw [show (fun t : ℝ ↦ t ^ n) = fun t : ℝ ↦ t ^ (n : ℝ) from funext fun t ↦
    (Real.rpow_natCast t n).symm]
  exact integral_rpow_pgdusIWMeasure hlam hθ hγ hn

/-! ### Source discrepancy counterexamples -/

/-- Literal three-parameter Fréchet CDF expression with support written as `t > 0` for `α : ℝ`. -/
def threeParamFrechetCDFPaper (α θ lam t : ℝ) : ℝ :=
  if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0

/-- Function-level unfolding of `threeParamFrechetCDFPaper`. -/
theorem threeParamFrechetCDFPaper_def (α θ lam : ℝ) : threeParamFrechetCDFPaper α θ lam =
    fun t ↦ if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0 := by
  unfold threeParamFrechetCDFPaper; rfl

/-- Pointwise evaluation of `threeParamFrechetCDFPaper`. -/
@[simp] theorem threeParamFrechetCDFPaper_apply (α θ lam t : ℝ) :
    threeParamFrechetCDFPaper α θ lam t =
      if 0 < t ∧ 0 < lam ∧ 0 < θ then Real.exp (-((t - α) / θ) ^ (-lam)) else 0 := by
  unfold threeParamFrechetCDFPaper; rfl

/-- Counterexample showing `threeParamFrechetCDFPaper` exceeds `1` on `t > 0` when `α > 0`. -/
theorem threeParamFrechetCDFPaper_gt_one :
    threeParamFrechetCDFPaper 1 1 1 (1 / 2) = Real.exp 2 ∧
      1 < threeParamFrechetCDFPaper 1 1 1 (1 / 2) := by
  have heq : threeParamFrechetCDFPaper 1 1 1 (1 / 2) = Real.exp 2 := by
    rw [threeParamFrechetCDFPaper_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by norm_num, zero_lt_one, zero_lt_one⟩ h)]
    norm_num [Real.rpow_neg_one]
  exact ⟨heq, by rw [heq, Real.one_lt_exp_iff]; norm_num⟩

/-- Counterexample showing `pgdusIWSurvivalPaper` vanishes at `t = 0`, whereas
`survivalFun (pgdusIWMeasure lam θ γ) 0 = 1`. -/
theorem pgdusIWSurvivalPaper_zero_ne_survivalFun {lam θ γ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) :
    pgdusIWSurvivalPaper lam θ γ 0 = 0 ∧
      survivalFun (pgdusIWMeasure lam θ γ) 0 = 1 ∧
      pgdusIWSurvivalPaper lam θ γ 0 ≠ survivalFun (pgdusIWMeasure lam θ γ) 0 := by
  have h1 : pgdusIWSurvivalPaper lam θ γ 0 = 0 := by
    rw [pgdusIWSurvivalPaper_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0)
  have h2 := survivalFun_pgdusIWMeasure_of_nonpos hlam hθ hγ le_rfl
  exact ⟨h1, h2, by rw [h1, h2]; exact zero_ne_one⟩

/-- Literal real-valued quantile expression from the source paper, raising
`log (log (1 + (exp 1 - 1) * p ^ γ⁻¹))` directly to `lam⁻¹` in the denominator without a
negation sign inside the outer logarithm. -/
def pgdusIWQuantilePaperReal (lam θ γ p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    ((-1 : ℝ) ^ (-lam⁻¹) * θ) /
      (Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ lam⁻¹
  else 0

/-- Function-level unfolding of `pgdusIWQuantilePaperReal`. -/
theorem pgdusIWQuantilePaperReal_def (lam θ γ : ℝ) :
    pgdusIWQuantilePaperReal lam θ γ = fun p ↦ if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
      ((-1 : ℝ) ^ (-lam⁻¹) * θ) /
        (Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ lam⁻¹
      else 0 := by
  unfold pgdusIWQuantilePaperReal; rfl

/-- Pointwise evaluation of `pgdusIWQuantilePaperReal`. -/
@[simp] theorem pgdusIWQuantilePaperReal_apply (lam θ γ p : ℝ) :
    pgdusIWQuantilePaperReal lam θ γ p = if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
      ((-1 : ℝ) ^ (-lam⁻¹) * θ) /
        (Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ lam⁻¹
      else 0 := by
  unfold pgdusIWQuantilePaperReal; rfl

/-- Literal complex principal-branch evaluation of the source quantile expression. -/
def pgdusIWQuantilePaperComplex (lam θ γ p : ℝ) : ℂ :=
  if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
    ((-1 : ℂ) ^ (-(lam : ℂ)⁻¹) * (θ : ℂ)) /
      ((Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹)) : ℝ) : ℂ) ^ ((lam : ℂ)⁻¹)
  else 0

/-- Function-level unfolding of `pgdusIWQuantilePaperComplex`. -/
theorem pgdusIWQuantilePaperComplex_def (lam θ γ : ℝ) :
    pgdusIWQuantilePaperComplex lam θ γ = fun p ↦
      if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
        ((-1 : ℂ) ^ (-(lam : ℂ)⁻¹) * (θ : ℂ)) /
          ((Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹)) : ℝ) : ℂ) ^ ((lam : ℂ)⁻¹)
      else 0 := by
  unfold pgdusIWQuantilePaperComplex; rfl

/-- Pointwise evaluation of `pgdusIWQuantilePaperComplex`. -/
@[simp] theorem pgdusIWQuantilePaperComplex_apply (lam θ γ p : ℝ) :
    pgdusIWQuantilePaperComplex lam θ γ p = if 0 < p ∧ p < 1 ∧ 0 < lam ∧ 0 < θ ∧ 0 < γ then
      ((-1 : ℂ) ^ (-(lam : ℂ)⁻¹) * (θ : ℂ)) /
        ((Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹)) : ℝ) : ℂ) ^ ((lam : ℂ)⁻¹)
      else 0 := by
  unfold pgdusIWQuantilePaperComplex; rfl

private lemma log_log_pgdus_neg {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹)) < 0 := by
  linarith [neg_log_log_pgdus_pos hγ hp0 hp1]

/-- Counterexample showing `pgdusIWQuantilePaperReal` evaluates to `0` at `lam = 2` (and hence
`pgdusIWCDF 2 θ γ (pgdusIWQuantilePaperReal 2 θ γ p) = 0 ≠ p`), because both `(-1 : ℝ) ^ (-1/2)`
and the negative-base fractional power in the denominator vanish. -/
theorem pgdusIWQuantilePaperReal_two_eq_zero {θ γ p : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    pgdusIWQuantilePaperReal 2 θ γ p = 0 ∧
      pgdusIWCDF 2 θ γ (pgdusIWQuantilePaperReal 2 θ γ p) = 0 ∧
      pgdusIWCDF 2 θ γ (pgdusIWQuantilePaperReal 2 θ γ p) ≠ p := by
  have hneg := log_log_pgdus_neg hγ hp0 hp1
  have hq : pgdusIWQuantilePaperReal 2 θ γ p = 0 := by
    rw [pgdusIWQuantilePaperReal_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hp0, hp1, by norm_num, hθ, hγ⟩ h),
      Real.rpow_def_of_neg hneg,
      show ((2 : ℝ)⁻¹ : ℝ) * π = π / 2 by ring, Real.cos_pi_div_two, mul_zero, div_zero]
  have hcdf : pgdusIWCDF 2 θ γ (pgdusIWQuantilePaperReal 2 θ γ p) = 0 := by
    rw [hq, pgdusIWCDF_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (lt_irrefl 0)
  exact ⟨hq, hcdf, by rw [hcdf]; exact hp0.ne⟩

private lemma pgdusIWQuantilePaperComplex_eq {lam θ γ p : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    pgdusIWQuantilePaperComplex lam θ γ p =
      ((θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-lam⁻¹) : ℝ) : ℂ) *
        Complex.exp (-((2 * π / lam : ℝ) : ℂ) * Complex.I) := by
  set L := Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))
  have hneg : L < 0 := log_log_pgdus_neg hγ hp0 hp1
  have hpos : 0 < -L := neg_pos.mpr hneg
  have hval : pgdusIWQuantilePaperComplex lam θ γ p =
      ((-1 : ℂ) ^ (-(lam : ℂ)⁻¹) * (θ : ℂ)) / (L : ℂ) ^ ((lam : ℂ)⁻¹) := by
    rw [pgdusIWQuantilePaperComplex_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp0, hp1, hlam, hθ, hγ⟩ h
  have hnum : (-1 : ℂ) ^ (-(lam : ℂ)⁻¹) =
      Complex.exp (-((π / lam : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
    congr 1; push_cast; ring
  have hden : (L : ℂ) ^ ((lam : ℂ)⁻¹) =
      (((-L) ^ lam⁻¹ : ℝ) : ℂ) * Complex.exp (((π / lam : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cpow_of_nonpos hneg.le, ← Complex.ofReal_neg,
      ← Complex.ofReal_inv, ← Complex.ofReal_cpow hpos.le]
    congr 2; push_cast; ring
  have hexp_ne : Complex.exp (((π / lam : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (((-L) ^ lam⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  rw [hval, hnum, hden]
  have hpow_neg : (-L) ^ (-lam⁻¹) = ((-L) ^ lam⁻¹)⁻¹ := Real.rpow_neg hpos.le _
  have hexp_mul : Complex.exp (-((π / lam : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π / lam : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((2 * π / lam : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp_mul]
  calc
    (Complex.exp (((π / lam : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((2 * π / lam : ℝ) : ℂ) * Complex.I) * (θ : ℂ)) /
      ((((-L) ^ lam⁻¹ : ℝ) : ℂ) * Complex.exp (((π / lam : ℝ) : ℂ) * Complex.I))
      = ((θ : ℂ) / (((-L) ^ lam⁻¹ : ℝ) : ℂ)) *
          Complex.exp (-((2 * π / lam : ℝ) : ℂ) * Complex.I) := by
        field_simp [hexp_ne, hr_ne]
    _ = ((θ * (-L) ^ (-lam⁻¹) : ℝ) : ℂ) *
          Complex.exp (-((2 * π / lam : ℝ) : ℂ) * Complex.I) := by
        rw [hpow_neg]; push_cast; ring

/-- Counterexample showing `pgdusIWQuantilePaperComplex` at `lam = 2` evaluates to the negative
of the true quantile (`re < 0`, `im = 0`), contradicting positivity of `pgdusIWQuantile 2 θ γ p`.
-/
theorem pgdusIWQuantilePaperComplex_two_neg {θ γ p : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    pgdusIWQuantilePaperComplex 2 θ γ p = ((-pgdusIWQuantile 2 θ γ p : ℝ) : ℂ) ∧
      (pgdusIWQuantilePaperComplex 2 θ γ p).re < 0 := by
  have hval := pgdusIWQuantilePaperComplex_eq (by norm_num : (0 : ℝ) < 2) hθ hγ hp0 hp1
  have hq : pgdusIWQuantile 2 θ γ p =
      θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-(2 : ℝ)⁻¹) := by
    rw [pgdusIWQuantile_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp0, hp1, by norm_num, hθ, hγ⟩ h
  have hexp : Complex.exp (-((2 * π / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show (2 * π / 2 : ℝ) = π by ring, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  have heq : pgdusIWQuantilePaperComplex 2 θ γ p = ((-pgdusIWQuantile 2 θ γ p : ℝ) : ℂ) := by
    rw [hval, hexp, ← hq]; push_cast; ring
  refine ⟨heq, ?_⟩
  rw [heq, Complex.ofReal_re, neg_lt_zero]
  exact pgdusIWQuantile_pos hp0 hp1 (by norm_num) hθ hγ

/-- Counterexample showing `pgdusIWQuantilePaperComplex` at `lam = 3` has strictly negative
imaginary part (hence non-real). -/
theorem pgdusIWQuantilePaperComplex_three_im_ne_zero {θ γ p : ℝ}
    (hθ : 0 < θ) (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p < 1) :
    (pgdusIWQuantilePaperComplex 3 θ γ p).im < 0 ∧
      (pgdusIWQuantilePaperComplex 3 θ γ p).im ≠ 0 := by
  have hval := pgdusIWQuantilePaperComplex_eq (by norm_num : (0 : ℝ) < 3) hθ hγ hp0 hp1
  have hexp : Complex.exp (-((2 * π / 3 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (2 * π / 3) : ℝ) : ℂ) - ((Real.sin (2 * π / 3) : ℝ) : ℂ) * Complex.I := by
    rw [show -((2 * π / 3 : ℝ) : ℂ) * Complex.I = ((-(2 * π / 3) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hsin : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hpos_q : 0 < θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^
      (-(3 : ℝ)⁻¹) :=
    mul_pos hθ (Real.rpow_pos_of_pos (neg_log_log_pgdus_pos hγ hp0 hp1) _)
  rw [hval, hexp, hsin]
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_sub, add_zero, zero_mul]
  have him : θ * (-Real.log (Real.log (1 + (Real.exp 1 - 1) * p ^ γ⁻¹))) ^ (-(3 : ℝ)⁻¹) *
      -(Real.sqrt 3 / 2) < 0 :=
    mul_neg_of_pos_of_neg hpos_q (neg_lt_zero.mpr (by positivity))
  exact ⟨him, him.ne⟩

/-- Raw moment series formula with alternating sign `(-1 : ℝ) ^ ((k : ℤ) - 1)` for `γ : ℕ`. -/
def pgdusIWMomentPaper (lam θ : ℝ) (γ : ℕ) (s : ℝ) : ℝ :=
  ((γ : ℝ) * θ ^ s / (Real.exp 1 - 1) ^ γ) * ∑ k ∈ Finset.range γ, ∑' m : ℕ,
    (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
      (((γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
      (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam))

/-- Unfolding of `pgdusIWMomentPaper`. -/
theorem pgdusIWMomentPaper_def (lam θ : ℝ) (γ : ℕ) (s : ℝ) : pgdusIWMomentPaper lam θ γ s =
    ((γ : ℝ) * θ ^ s / (Real.exp 1 - 1) ^ γ) * ∑ k ∈ Finset.range γ, ∑' m : ℕ,
      (-1 : ℝ) ^ ((k : ℤ) - 1) * (((γ - 1).choose k : ℕ) : ℝ) *
        (((γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
        (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam)) := by
  unfold pgdusIWMomentPaper; rfl

/-- Pointwise evaluation of `pgdusIWMomentPaper`. -/
@[simp] theorem pgdusIWMomentPaper_apply (lam θ : ℝ) (γ : ℕ) (s : ℝ) :
    pgdusIWMomentPaper lam θ γ s = ((γ : ℝ) * θ ^ s / (Real.exp 1 - 1) ^ γ) *
      ∑ k ∈ Finset.range γ, ∑' m : ℕ, (-1 : ℝ) ^ ((k : ℤ) - 1) *
        (((γ - 1).choose k : ℕ) : ℝ) * (((γ : ℝ) - (k : ℝ)) ^ m / (m.factorial : ℝ)) *
        (Real.Gamma (1 - s / lam) / ((m : ℝ) + 1) ^ (1 - s / lam)) := by
  unfold pgdusIWMomentPaper; rfl

/-- Counterexample showing `pgdusIWMomentPaper 1 1 1 0 = -1 ≠ 1`, contradicting `E[T^0] = 1`. -/
theorem pgdusIWMomentPaper_zero_eq_neg_one :
    pgdusIWMomentPaper 1 1 1 0 = -1 ∧
      ∫ t, t ^ (0 : ℝ) ∂(pgdusIWMeasure 1 1 1) = 1 ∧
      pgdusIWMomentPaper 1 1 1 0 ≠ ∫ t, t ^ (0 : ℝ) ∂(pgdusIWMeasure 1 1 1) := by
  have hexp_sum : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n.factorial : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simpa only [one_pow] using (Real.summable_pow_div_factorial (1 : ℝ)).hasSum
  have hshift := by simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp_sum
  have hm_sum : (∑' m : ℕ, -((m.factorial : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹)) = -(Real.exp 1 - 1) := by
    have heq : (fun m : ℕ ↦ -((m.factorial : ℝ)⁻¹ * ((m : ℝ) + 1)⁻¹)) =
        fun m : ℕ ↦ -((m + 1).factorial : ℝ)⁻¹ := by
      ext m; rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_comm, mul_inv]
    rw [heq, tsum_neg, hshift.tsum_eq]
  have h1 : pgdusIWMomentPaper 1 1 1 0 = -1 := by
    rw [pgdusIWMomentPaper_apply]; norm_num [Finset.sum_range_one]
    rw [hm_sum]; field_simp [exp_one_sub_one_pos.ne']
  have h2 : ∫ t, t ^ (0 : ℝ) ∂(pgdusIWMeasure 1 1 1) = 1 := by
    let _ := isProbabilityMeasure_pgdusIWMeasure zero_lt_one zero_lt_one zero_lt_one
    simp only [Real.rpow_zero, integral_const, smul_eq_mul, mul_one, Measure.real,
      measure_univ, ENNReal.toReal_one]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end Papers.arxiv_2504_12307
