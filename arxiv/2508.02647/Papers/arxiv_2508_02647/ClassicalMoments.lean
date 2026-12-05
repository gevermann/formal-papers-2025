module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.ClassicalStats
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.IrwinHall.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LeftRight
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Logistic.Moments
import TauCeti.Probability.Distributions.Logistic.Quantile
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Quantiles, Closed-Form Adjusted Cells, Variances, and Surrogate Moments

Reference quantile formulas, continuous null laws (`\label{table:combstat}`, `main.tex:148-167, 170`
including `χ²_{2n}`, `N(0, n)`, and `Irwin-Hall(n)` via `hasLaw_edgingtonStat`), explicit
minimum-distance cell formulas (`\label{table:zstat}`, `main.tex:255-270`), closed-form variances,
strict bounds, and surrogate moment-matching and `n`-fold sum laws (`\label{table:variances}`,
`main.tex:288-330`) in Contador and Wu (`arXiv:2508.02647v1`), proved
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2508_02647

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology ENNReal NNReal

local instance instProbChiSqTwo : IsProbabilityMeasure (chiSquaredMeasure 2) :=
  isProbabilityMeasure_chiSquaredMeasure (by norm_num)
local instance instProbLogisticStd : IsProbabilityMeasure (logisticMeasure 0 1) :=
  isProbabilityMeasure_logisticMeasure zero_lt_one 0

/-! ### Reference quantiles and continuous null laws -/

/-- Reference quantile formulas for `χ²_2`, `Logistic(0, 1)`, `N(0, 1)`, and `Uniform(0, 1)`. -/
theorem quantile_chiSquaredMeasure_two {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (chiSquaredMeasure 2).quantile u = -2 * Real.log (1 - u) := by
  rw [quantile_chiSquaredMeasure (by norm_num) hu, show (2 : ℝ) / 2 = 1 by norm_num,
    TauCeti.inverseRegularizedGamma_one hu]; ring
theorem quantile_chiSquaredMeasure_two_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (chiSquaredMeasure 2).quantile (1 - u) = -2 * Real.log u := by
  rw [quantile_chiSquaredMeasure_two ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩, sub_sub_cancel]
theorem quantile_logisticMeasure_zero_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (logisticMeasure 0 1).quantile u = Real.log (u / (1 - u)) := by
  rw [quantile_logisticMeasure zero_lt_one 0 hu]; ring
theorem quantile_gaussianReal_zero_one_eq_stdNormalQuantile (u : ℝ) :
    (gaussianReal 0 1).quantile u = stdNormalQuantile u := (stdNormalQuantile_eq_quantile u).symm
theorem quantile_uniformMeasure_zero_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (uniformMeasure 0 1).quantile u = u := by
  refine le_antisymm (by rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_uniformMeasure zero_lt_one]
                         split_ifs <;> linarith [hu.1, hu.2]) ?_
  have hle := Measure.le_cdf_quantile (uniformMeasure 0 1) hu.2
  rw [cdf_uniformMeasure zero_lt_one] at hle
  split_ifs at hle with h1 h2 <;> [linarith [hu.1]; exact hu.2.le.trans h2; linarith]

section CombStats
variable {n : ℕ} {p : Fin n → ℝ}
/-- Classical unadjusted combination statistics expressed via reference quantiles. -/
theorem combStatUpper_chiSquared_two_eq_fisherStat (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    combStatUpper (chiSquaredMeasure 2) p = fisherStat p := by
  rw [combStatUpper_def, fisherStat_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ quantile_chiSquaredMeasure_two_one_sub (hp j)
theorem combStatLower_chiSquared_two_eq_pearsonStat (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    combStatLower (chiSquaredMeasure 2) p = pearsonStat p := by
  rw [combStatLower_def, pearsonStat_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ quantile_chiSquaredMeasure_two (hp j)
theorem combStatLower_logistic_eq_georgeStat (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    combStatLower (logisticMeasure 0 1) p = georgeStat p := by
  rw [combStatLower_def, georgeStat_def]
  exact Finset.sum_congr rfl fun j _ ↦ quantile_logisticMeasure_zero_one (hp j)
theorem combStatLower_gaussian_eq_stoufferStat (p : Fin n → ℝ) :
    combStatLower (gaussianReal 0 1) p = stoufferStat p := by
  rw [combStatLower_def, stoufferStat_def]
  exact Finset.sum_congr rfl fun j _ ↦ quantile_gaussianReal_zero_one_eq_stdNormalQuantile (p j)
theorem combStatLower_uniform_eq_edgingtonStat (hp : ∀ j, p j ∈ Ioo (0 : ℝ) 1) :
    combStatLower (uniformMeasure 0 1) p = edgingtonStat p := by
  rw [combStatLower_def, edgingtonStat_def]
  exact Finset.sum_congr rfl fun j _ ↦ quantile_uniformMeasure_zero_one (hp j)
end CombStats

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul]; simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
private lemma map_one_sub_restrict_Ioo :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    uniformMeasure_zero_one_eq_restrict_Ioo ▸ inferInstance
  have hpm : IsProbabilityMeasure ((volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop)),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hx1 : x < 1
  · rw [show ((fun u : ℝ ↦ 1 - u) ⁻¹' Iic x) ∩ Ioo (0 : ℝ) 1 = Ico (1 - x) 1 from Set.ext fun u ↦
      ⟨fun ⟨h, _, h3⟩ ↦ ⟨by linarith [mem_Iic.mp h], h3⟩,
       fun ⟨h, h3⟩ ↦ ⟨mem_Iic.mpr (by linarith), by linarith, h3⟩⟩,
      show Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 x from Set.ext fun u ↦
      ⟨fun ⟨h, h2, _⟩ ↦ ⟨h2, h⟩, fun ⟨h2, h⟩ ↦ ⟨h, h2, h.trans_lt hx1⟩⟩,
      Real.volume_Ico, Real.volume_Ioc]; ring_nf
  · rw [inter_eq_self_of_subset_right fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦
      show 1 - u ≤ x by linarith [hu.1], inter_eq_self_of_subset_right
      fun u (hu : u ∈ Ioo (0 : ℝ) 1) ↦ mem_Iic.mpr (hu.2.le.trans (not_lt.mp hx1))]
private lemma convolutionPower_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal ((n : ℝ) * m) ((n : ℝ≥0) * v) := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]; push_cast; ring_nf
private lemma hasLaw_comp_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : Ω → ℝ}
    (hU : HasLaw U (uniformMeasure 0 1) μ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {g : ℝ → ℝ}
    (hfg : ∀ u ∈ Ioo (0 : ℝ) 1, ν.quantile u = g u) : HasLaw (fun ω ↦ g (U ω)) ν μ :=
  (ν.measurePreserving_quantile.fun_comp_hasLaw
    (uniformMeasure_zero_one_eq_restrict_Ioo ▸ hU)).congr (by
      filter_upwards [(hU.ae_iff measurableSet_Ioo.mem).mpr
        (uniformMeasure_zero_one_eq_restrict_Ioo ▸ ae_restrict_mem measurableSet_Ioo)] with ω hω
        using (hfg _ hω).symm)

section Laws
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {P : Fin n → Ω → ℝ}
/-- Under independent `Uniform(0, 1)` `p`-values, Fisher's statistic follows `χ²_{2n}`. -/
theorem hasLaw_fisherStat (hindep : iIndepFun P μ)
    (hlaw : ∀ j, HasLaw (P j) (uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ fisherStat (fun j ↦ P j ω)) (chiSquaredMeasure (2 * (n : ℝ))) μ := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) (uniformMeasure 0 1) (uniformMeasure 0 1) :=
    ⟨by fun_prop, by rw [uniformMeasure_zero_one_eq_restrict_Ioo, map_one_sub_restrict_Ioo]⟩
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
    (hindep.comp (fun _ x ↦ -2 * Real.log x) fun _ ↦ by fun_prop) fun j ↦ by
      simpa [Function.comp_def] using hasLaw_comp_uniform (hmp.fun_comp_hasLaw (hlaw j))
        (g := fun u ↦ -2 * Real.log (1 - u)) fun _ ↦ quantile_chiSquaredMeasure_two
  rw [show (∑ _ : Fin n, (2 : ℝ)) = 2 * (n : ℝ) by simp [mul_comm]] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun _ ↦ by simp [fisherStat_def, Finset.mul_sum])
/-- Under independent `Uniform(0, 1)` `p`-values, Pearson's statistic follows `χ²_{2n}`. -/
theorem hasLaw_pearsonStat (hindep : iIndepFun P μ)
    (hlaw : ∀ j, HasLaw (P j) (uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ pearsonStat (fun j ↦ P j ω)) (chiSquaredMeasure (2 * (n : ℝ))) μ := by
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared
    (hindep.comp (fun _ x ↦ -2 * Real.log (1 - x)) fun _ ↦ by fun_prop)
    (fun j ↦ hasLaw_comp_uniform (hlaw j) fun _ ↦ quantile_chiSquaredMeasure_two)
  rw [show (∑ _ : Fin n, (2 : ℝ)) = 2 * (n : ℝ) by simp [mul_comm]] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun _ ↦ by simp [pearsonStat_def, Finset.mul_sum])
/-- Under independent `Uniform(0, 1)` `p`-values, Stouffer's statistic follows `N(0, n)`. -/
theorem hasLaw_stoufferStat (hindep : iIndepFun P μ)
    (hlaw : ∀ j, HasLaw (P j) (uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ stoufferStat (fun j ↦ P j ω)) (gaussianReal 0 n) μ := by
  have hsum := (hindep.comp (fun _ ↦ (gaussianReal 0 1).quantile)
    fun _ ↦ (gaussianReal 0 1).measurable_quantile).hasLaw_sum_convolutionPower
    (fun j ↦ hasLaw_comp_uniform (hlaw j) fun _ _ ↦ rfl)
  simp only [Fintype.card_fin, convolutionPower_gaussianReal, mul_zero, mul_one] at hsum
  exact hsum.congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [stoufferStat_def, stdNormalQuantile_eq_quantile])
/-- Under independent `Uniform(0, 1)` `p`-values, Edgington's statistic follows
`Irwin-Hall(n)`. -/
theorem hasLaw_edgingtonStat (hindep : iIndepFun P μ)
    (hlaw : ∀ j, HasLaw (P j) (uniformMeasure 0 1) μ) :
    HasLaw (fun ω ↦ edgingtonStat (fun j ↦ P j ω)) (irwinHallMeasure n) μ :=
  (Fintype.card_fin n ▸ hindep.hasLaw_sum_irwinHallMeasure hlaw).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.sum_apply, edgingtonStat_def])
end Laws

/-! ### Closed-form minimum-distance cell evaluations -/

private lemma memLp_id_chiSquaredMeasure_two : MemLp id 2 (chiSquaredMeasure 2) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (((integrable_rpow_chiSquaredMeasure_iff (by norm_num : (0 : ℝ) < 2) 2).mpr
      (by norm_num)).congr (Filter.Eventually.of_forall fun _ ↦ by simp [Real.rpow_ofNat]))
private lemma memLp_id_logisticMeasure {m s : ℝ} : MemLp id 2 (logisticMeasure m s) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_pow_logisticMeasure m s 2)
private lemma memLp_id_uniformMeasure {a b : ℝ} : MemLp id 2 (uniformMeasure a b) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_uniformMeasure (continuous_id.pow 2).integrableOn_Ioc)
private lemma hasDerivAt_one_sub (w : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) w :=
  ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id w)).congr_deriv (by ring)
private lemma continuous_cdf_chiSquared_two : Continuous (cdf (chiSquaredMeasure 2)) :=
  chiSquaredMeasure_eq_gammaMeasure zero_lt_two ▸
    continuous_cdf_gammaMeasure (by norm_num) (by norm_num)
private lemma continuous_cdf_gaussian_std : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
private lemma continuous_cdf_uniform_std : Continuous (cdf (uniformMeasure 0 1)) :=
  @Measure.continuous_cdf_of_noAtoms _ _ ⟨fun x ↦ by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo]; simp⟩
private lemma gaussianQuantileDensity_eq_erfInv {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    gaussianQuantileDensity u =
      (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.erfInv (2 * u - 1)) ^ 2) := by
  rw [gaussianQuantileDensity_of_mem_Ioo hu, stdNormalQuantile_eq_erfInv hu]
  congr 2; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
private lemma gaussianQuantileDensity_one_sub (u : ℝ) :
    gaussianQuantileDensity (1 - u) = gaussianQuantileDensity u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [gaussianQuantileDensity_of_mem_Ioo ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
      gaussianQuantileDensity_of_mem_Ioo hu, stdNormalQuantile_one_sub hu.1 hu.2, neg_sq]
  · rcases not_and_or.mp hu with h | h
    · rw [gaussianQuantileDensity_of_one_le (by linarith),
        gaussianQuantileDensity_of_nonpos (not_lt.mp h)]
    · rw [gaussianQuantileDensity_of_nonpos (by linarith),
        gaussianQuantileDensity_of_one_le (not_lt.mp h)]

/-- `gaussianQuantileDensity` `K(u) = φ(Φ⁻¹(u))` is continuous on `ℝ` (and on `[0, 1]`). -/
theorem continuous_gaussianQuantileDensity : Continuous gaussianQuantileDensity := by
  have hlin : Continuous (fun v : ℝ ↦ 2 * v - 1) := by fun_prop
  have hleft : ∀ u < 1, ContinuousAt gaussianQuantileDensity u := fun u hu1 ↦ by
    rcases lt_trichotomy u 0 with hu0 | rfl | hu0
    · exact continuousAt_const.congr (by filter_upwards [Iio_mem_nhds hu0] with v hv
        using (gaussianQuantileDensity_of_nonpos hv.le).symm)
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
        rw [gaussianQuantileDensity_of_nonpos le_rfl, gaussianQuantileDensity_of_nonpos hv]), ?_⟩
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
        gaussianQuantileDensity_of_nonpos le_rfl]
      have herf : Tendsto (fun v : ℝ ↦ Real.erfInv (2 * v - 1)) (𝓝[>] 0) atBot :=
        Real.tendsto_erfInv_nhdsGT_neg_one.comp (tendsto_nhdsWithin_iff.mpr
          ⟨by simpa using (hlin.tendsto 0).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ (hv : 0 < _) ↦ mem_Ioi.mpr (by linarith)⟩)
      have hsq : Tendsto (fun v : ℝ ↦ -(Real.erfInv (2 * v - 1)) ^ 2) (𝓝[>] 0) atBot :=
        tendsto_neg_atTop_atBot.comp (((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_abs_atBot_atTop.comp herf)).congr fun _ ↦ sq_abs _)
      exact (show Tendsto (fun v : ℝ ↦ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(Real.erfInv (2 * v - 1)) ^ 2)) (𝓝[>] 0) (𝓝 0) by
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul _).congr'
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
          using (gaussianQuantileDensity_eq_erfInv hv).symm)
    · have h1 := (Real.continuousAt_erfInv ⟨by linarith, by linarith⟩).comp hlin.continuousAt
      exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (h1.pow 2).neg)).congr
        (by filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
          using (gaussianQuantileDensity_eq_erfInv hv).symm)
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  by_cases hu1 : u < 1; · exact hleft u hu1
  · exact ((hleft (1 - u) (by linarith)).comp
      (continuous_const.sub continuous_id).continuousAt).congr
      (Filter.Eventually.of_forall gaussianQuantileDensity_one_sub)
theorem continuousOn_gaussianQuantileDensity :
    ContinuousOn gaussianQuantileDensity (Icc (0 : ℝ) 1) :=
  continuous_gaussianQuantileDensity.continuousOn
private lemma hasDerivAt_neg_gaussianQuantileDensity {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v ↦ -gaussianQuantileDensity v) (stdNormalQuantile u) u := by
  let E : ℝ → ℝ := fun v ↦ Real.erfInv (2 * v - 1)
  have hlin : HasDerivAt (fun v : ℝ ↦ 2 * v - 1) 2 u :=
    (((hasDerivAt_id u).const_mul 2).sub (hasDerivAt_const u (1 : ℝ))).congr_deriv (by ring)
  have herf : HasDerivAt E (√Real.pi * Real.exp (E u ^ 2)) u :=
    ((Real.hasDerivAt_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩).comp u hlin).congr_deriv
      (by ring)
  have hmul := (((Real.hasDerivAt_exp _).comp u ((herf.pow 2).neg)).const_mul
    ((2 * Real.pi) ^ (-(1 / 2 : ℝ)))).neg
  refine (hmul.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      using congrArg Neg.neg (gaussianQuantileDensity_eq_erfInv hv))).congr_deriv ?_
  rw [stdNormalQuantile_eq_erfInv hu]
  have hexp_c : Real.exp (-E u ^ 2) * Real.exp (E u ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpi : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * √Real.pi) = √2 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two, mul_inv_rev]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr zero_lt_two]
    exact (Real.sq_sqrt zero_le_two).symm
  calc -((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (-E u ^ 2) * -(2 * E u ^ (2 - 1) * (√Real.pi * Real.exp (E u ^ 2)))))
      = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * √Real.pi)) *
          (Real.exp (-E u ^ 2) * Real.exp (E u ^ 2)) * E u := by ring
    _ = √2 * E u := by rw [hpi, hexp_c, mul_one]

private abbrev CellMoments (F : ℕ → ℝ) (Z : ℝ → ℝ) (z : ℕ → ℝ) (m v : ℝ) : Prop :=
  MemLp Z 2 (discretePValueMeasure F) ∧ (∫ x, Z x ∂discretePValueMeasure F) = m ∧
    HasSum (fun k : ℕ ↦ (F (k + 1) - F k) * (z k - m) ^ 2) (variance Z (discretePValueMeasure F)) ∧
    HasSum (fun k : ℕ ↦ (F (k + 1) - F k) * (z k) ^ 2) (∫ x, (Z x) ^ 2 ∂discretePValueMeasure F) ∧
    variance Z (discretePValueMeasure F) < v

section DiscreteSeq
variable {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
include hF

private lemma eq_succ_of_not_lt {k : ℕ} (hk : ¬ F k < F (k + 1)) : F k = F (k + 1) :=
  le_antisymm (hF.monotone (Nat.le_succ k)) (not_lt.mp hk)
private lemma optCell_eq_of_hasDerivAt {q G : ℝ → ℝ} (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hd : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt G (q w) w) (hint : IntegrableOn q (Ioo (0 : ℝ) 1))
    (k : ℕ) : (∫ w in F k..F (k + 1), q w) / (F (k + 1) - F k) =
      if F k < F (k + 1) then (G (F (k + 1)) - G (F k)) / (F (k + 1) - F k) else 0 := by
  by_cases hk : F k < F (k + 1)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hint_k : IntervalIntegrable q volume (F k) (F (k + 1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hk.le,
        integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hint.mono_set (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.le
      (hG.mono (Icc_subset_Icc (hF.nonneg k) (hF.le_one (k + 1))))
      (fun w hw ↦ hd w (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1)) hw)) hint_k]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, eq_succ_of_not_lt hF hk, sub_self, div_zero]
private lemma optLowerCell_eq_of_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hd : ∀ w ∈ Ioo (0 : ℝ) 1, HasDerivAt G (μ.quantile w) w) (k : ℕ) :
    optLowerCell μ F k =
      if F k < F (k + 1) then (G (F (k + 1)) - G (F k)) / (F (k + 1) - F k) else 0 := by
  rw [optLowerCell_def]
  exact optCell_eq_of_hasDerivAt hF hG hd
    (μ.integrableOn_quantile_iff.mpr (hμ2.integrable one_le_two)) k

/-- Fisher's minimum-distance cell `optUpperCell (χ²_2) F k` evaluates to `fisherCell F k`. -/
theorem optUpperCell_chiSquared_two_eq_fisherCell (k : ℕ) :
    optUpperCell (chiSquaredMeasure 2) F k = fisherCell F k := by
  have hint : IntegrableOn (fun w ↦ (chiSquaredMeasure 2).quantile (1 - w)) (Ioo (0 : ℝ) 1) :=
    (memLp_id_chiSquaredMeasure_two.comp_measurePreserving
      ((chiSquaredMeasure 2).measurePreserving_quantile.comp
        ⟨by fun_prop, map_one_sub_restrict_Ioo⟩)).integrable one_le_two
  have hcont : Continuous (fun w : ℝ ↦ 2 * w - 2 * (w * Real.log w)) :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
  rw [optUpperCell_def, fisherCell_def, optCell_eq_of_hasDerivAt hF hcont.continuousOn ?_ hint k]
  · split_ifs with hk <;> [skip; rfl]; field_simp [sub_ne_zero.mpr hk.ne']; ring
  · intro w hw; rw [quantile_chiSquaredMeasure_two_one_sub hw]
    exact (((hasDerivAt_id w).const_mul 2).sub
      ((Real.hasDerivAt_mul_log hw.1.ne').const_mul 2)).congr_deriv (by ring)
theorem optUpperMap_chiSquared_two_eq_fisherZMap :
    optUpperMap (chiSquaredMeasure 2) F = fisherZMap F := by
  rw [optUpperMap_def, fisherZMap_def, funext (optUpperCell_chiSquared_two_eq_fisherCell hF)]
/-- Pearson's minimum-distance cell `optLowerCell (χ²_2) F k` evaluates to `pearsonCell F k`. -/
theorem optLowerCell_chiSquared_two_eq_pearsonCell (k : ℕ) :
    optLowerCell (chiSquaredMeasure 2) F k = pearsonCell F k := by
  have hcont : Continuous (fun w : ℝ ↦ 2 * w + 2 * ((1 - w) * Real.log (1 - w))) :=
    (continuous_const.mul continuous_id).add
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)))
  rw [pearsonCell_def, optLowerCell_eq_of_hasDerivAt hF memLp_id_chiSquaredMeasure_two
    hcont.continuousOn ?_ k]
  · split_ifs with hk <;> [skip; rfl]; field_simp [sub_ne_zero.mpr hk.ne']; ring
  · intro w hw; rw [quantile_chiSquaredMeasure_two hw]
    exact (((hasDerivAt_id w).const_mul 2).add (((Real.hasDerivAt_mul_log
      (sub_pos.mpr hw.2).ne').comp w (hasDerivAt_one_sub w)).const_mul 2)).congr_deriv (by ring)
theorem optLowerMap_chiSquared_two_eq_pearsonZMap :
    optLowerMap (chiSquaredMeasure 2) F = pearsonZMap F := by
  rw [optLowerMap_def, pearsonZMap_def, funext (optLowerCell_chiSquared_two_eq_pearsonCell hF)]
/-- George's minimum-distance cell `optLowerCell (Logistic(0, 1)) F k` evaluates to `georgeCell`. -/
theorem optLowerCell_logistic_eq_georgeCell (k : ℕ) :
    optLowerCell (logisticMeasure 0 1) F k = georgeCell F k := by
  have hcont : Continuous (fun w : ℝ ↦ w * Real.log w + (1 - w) * Real.log (1 - w)) :=
    Real.continuous_mul_log.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  rw [georgeCell_def, pearsonCell_def, fisherCell_def,
    optLowerCell_eq_of_hasDerivAt hF memLp_id_logisticMeasure hcont.continuousOn ?_ k]
  · split_ifs with hk <;> [skip; ring]; field_simp [sub_ne_zero.mpr hk.ne']; ring
  · intro w hw
    rw [quantile_logisticMeasure_zero_one hw, Real.log_div hw.1.ne' (sub_pos.mpr hw.2).ne']
    exact ((Real.hasDerivAt_mul_log hw.1.ne').add ((Real.hasDerivAt_mul_log
      (sub_pos.mpr hw.2).ne').comp w (hasDerivAt_one_sub w))).congr_deriv (by ring)
theorem optLowerMap_logistic_eq_georgeZMap :
    optLowerMap (logisticMeasure 0 1) F = georgeZMap F := by
  rw [optLowerMap_def, georgeZMap_def, funext (optLowerCell_logistic_eq_georgeCell hF)]
/-- Stouffer's minimum-distance cell `optLowerCell (N(0, 1)) F k` evaluates to `stoufferCell`. -/
theorem optLowerCell_gaussian_eq_stoufferCell (k : ℕ) :
    optLowerCell (gaussianReal 0 1) F k = stoufferCell F k := by
  rw [stoufferCell_def, optLowerCell_eq_of_hasDerivAt hF (memLp_id_gaussianReal 2)
    continuousOn_gaussianQuantileDensity.neg ?_ k]
  · split_ifs with hk
    · change (-gaussianQuantileDensity (F (k + 1)) - -gaussianQuantileDensity (F k)) /
        (F (k + 1) - F k) = _; ring
    · simp [eq_succ_of_not_lt hF hk]
  · intro w hw; rw [quantile_gaussianReal_zero_one_eq_stdNormalQuantile]
    exact hasDerivAt_neg_gaussianQuantileDensity hw
theorem optLowerMap_gaussian_eq_stoufferZMap :
    optLowerMap (gaussianReal 0 1) F = stoufferZMap F := by
  rw [optLowerMap_def, stoufferZMap_def, funext (optLowerCell_gaussian_eq_stoufferCell hF)]
/-- Edgington's minimum-distance cell `optLowerCell (Uniform(0, 1)) F k` equals `edgingtonCell`. -/
theorem optLowerCell_uniform_eq_edgingtonCell (k : ℕ) :
    optLowerCell (uniformMeasure 0 1) F k = edgingtonCell F k := by
  have hcont : Continuous (fun v : ℝ ↦ v ^ 2 / 2) := by fun_prop
  rw [edgingtonCell_def, optLowerCell_eq_of_hasDerivAt hF memLp_id_uniformMeasure
    hcont.continuousOn ?_ k]
  · split_ifs with hk <;> [skip; rfl]; field_simp [sub_ne_zero.mpr hk.ne']; ring
  · intro w hw; rw [quantile_uniformMeasure_zero_one hw]
    exact (((hasDerivAt_id w).pow 2).div_const 2).congr_deriv (by simp)
theorem optLowerMap_uniform_eq_edgingtonZMap :
    optLowerMap (uniformMeasure 0 1) F = edgingtonZMap F := by
  rw [optLowerMap_def, edgingtonZMap_def, funext (optLowerCell_uniform_eq_edgingtonCell hF)]

/-! ### Unified cell-projection moments, closed-form variances, and strict bounds -/

private lemma iUnion_Ioo_ae_eq : (⋃ k : ℕ, Ioo (F k) (F (k + 1))) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
  refine Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_)
    ((Set.countable_range F).measure_zero volume)))
  have hsub : (⋃ k : ℕ, Ioo (F k) (F (k + 1))) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset fun k _ hw ↦ ⟨(hF.nonneg k).trans_lt hw.1, hw.2.trans_le (hF.le_one (k + 1))⟩
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hmem : x ∈ ⋃ k : ℕ, Ioo (F k) (F (k + 1))
  · exact absurd (iff_of_true hmem (hsub hmem)) hx
  · rcases hF.exists_mem_Ioc (by tauto : x ∈ Ioo (0 : ℝ) 1).1 (by tauto : x ∈ Ioo (0 : ℝ) 1).2 with
      ⟨k, hxk⟩
    exact ⟨k + 1, le_antisymm (not_lt.mp fun hlt ↦ hmem (mem_iUnion.mpr ⟨k, hxk.1, hlt⟩)) hxk.2⟩
private lemma mul_cell_eq_setIntegral {q : ℝ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ k, z k = (∫ w in F k..F (k + 1), q w) / (F (k + 1) - F k)) (k : ℕ) :
    ∫ w in Ioo (F k) (F (k + 1)), q w = (F (k + 1) - F k) * z k := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hF.monotone (Nat.le_succ k)), hz k]
  by_cases hk : F k < F (k + 1); · field_simp [sub_ne_zero.mpr hk.ne']
  · simp [eq_succ_of_not_lt hF hk]
private lemma cell_pythagoras {q : ℝ → ℝ} (hq2 : MemLp q 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {z : ℕ → ℝ} (hz : ∀ k, z k = (∫ w in F k..F (k + 1), q w) / (F (k + 1) - F k)) (k : ℕ) :
    (F (k + 1) - F k) * (z k) ^ 2 + ∫ w in Ioo (F k) (F (k + 1)), (q w - z k) ^ 2 =
      ∫ w in Ioo (F k) (F (k + 1)), (q w) ^ 2 := by
  have hsub := Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1))
  have hq2_int : Integrable (fun w ↦ (q w) ^ 2) (volume.restrict (Ioo (F k) (F (k + 1)))) :=
    hq2.integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hlin_int : Integrable (fun w ↦ 2 * z k * q w) (volume.restrict (Ioo (F k) (F (k + 1)))) :=
    ((hq2.integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul _
  have hsub_int : Integrable (fun w ↦ q w ^ 2 - 2 * z k * q w)
      (volume.restrict (Ioo (F k) (F (k + 1)))) := hq2_int.sub hlin_int
  rw [show (fun w ↦ (q w - z k) ^ 2) = fun w ↦ (q w ^ 2 - 2 * z k * q w) + (z k) ^ 2 from
      funext fun _ ↦ by ring, integral_add hsub_int (integrableOn_const (hs := by simp)),
    integral_sub hq2_int hlin_int, integral_const_mul, setIntegral_const, smul_eq_mul,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hF.diff_nonneg k),
    mul_cell_eq_setIntegral hF hz k]; ring
private lemma integral_atom_step (z : ℕ → ℝ) (g : ℝ → ℝ) (k : ℕ) :
    (∫ x, g (stepFromSeq F z x) ∂(ENNReal.ofReal (F (k + 1) - F k) • Measure.dirac (F (k + 1)))) =
      (F (k + 1) - F k) * g (z k) := by
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hF.diff_nonneg k), smul_eq_mul]
  by_cases hk : F k < 1; · rw [stepFromSeq_atom hF z hk]
  · rw [hF.eq_succ_of_eq_one (le_antisymm (hF.le_one k) (not_lt.mp hk)), sub_self, zero_mul,
      zero_mul]
private lemma hasSum_integral_stepFromSeq (z : ℕ → ℝ) {g : ℝ → ℝ}
    (hg : Integrable (fun x ↦ g (stepFromSeq F z x)) (discretePValueMeasure F)) :
    HasSum (fun k : ℕ ↦ (F (k + 1) - F k) * g (z k))
      (∫ x, g (stepFromSeq F z x) ∂discretePValueMeasure F) := by
  rw [discretePValueMeasure_def] at hg ⊢
  exact (hasSum_integral_measure hg).congr_fun fun k ↦ (integral_atom_step hF z g k).symm

private lemma moments_cell_projection {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hcont : Continuous (cdf μ)) {q : ℝ → ℝ}
    (hmp : MeasurePreserving q (volume.restrict (Ioo (0 : ℝ) 1)) μ)
    {z : ℕ → ℝ} (hz : ∀ k, z k = (∫ w in F k..F (k + 1), q w) / (F (k + 1) - F k))
    {Z : ℝ → ℝ} (hZ : Z = stepFromSeq F z) {m v : ℝ} (hm : (∫ x, x ∂μ) = m)
    (hv : variance id μ = v) : CellMoments F Z z m v := by
  subst hZ hm hv; have hprob := hF.isProbabilityMeasure
  have hq2 : MemLp q 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hμ2.comp_measurePreserving hmp
  have hdisj : Pairwise fun j k : ℕ ↦ Disjoint (Ioo (F j) (F (j + 1))) (Ioo (F k) (F (k + 1))) := by
    intro j k hjk; rw [Set.disjoint_left]; intro x hxj hxk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · linarith [hxj.2, hxk.1, hF.monotone (Nat.succ_le_of_lt hlt)]
    · exact hjk rfl
    · linarith [hxk.2, hxj.1, hF.monotone (Nat.succ_le_of_lt hgt)]
  have hsub_u : (⋃ k : ℕ, Ioo (F k) (F (k + 1))) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset fun k _ hw ↦ ⟨(hF.nonneg k).trans_lt hw.1, hw.2.trans_le (hF.le_one (k + 1))⟩
  have hsum_q2 : HasSum (fun k : ℕ ↦ ∫ w in Ioo (F k) (F (k + 1)), (q w) ^ 2) (∫ x, x ^ 2 ∂μ) := by
    rw [← hmp.hasLaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
      ← setIntegral_congr_set (iUnion_Ioo_ae_eq hF)]
    exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj
      (hq2.integrable_sq.mono_measure (Measure.restrict_mono hsub_u le_rfl))
  have hsum_q : HasSum (fun k : ℕ ↦ ∫ w in Ioo (F k) (F (k + 1)), q w) (∫ x, x ∂μ) := by
    rw [← hmp.hasLaw.integral_eq, ← setIntegral_congr_set (iUnion_Ioo_ae_eq hF)]
    exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj
      ((hq2.integrable one_le_two).mono_measure (Measure.restrict_mono hsub_u le_rfl))
  have hsummable_z2 := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (hF.diff_nonneg k) (sq_nonneg (z k)))
    (fun k ↦ by have hnn : 0 ≤ ∫ w in Ioo (F k) (F (k + 1)), (q w - z k) ^ 2 :=
                  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
                linarith [cell_pythagoras hF hq2 hz k]) hsum_q2.summable
  have hint_sq_disc : Integrable (fun x ↦ (stepFromSeq F z x) ^ 2) (discretePValueMeasure F) := by
    rw [discretePValueMeasure_def, integrable_sum_measure_iff]
    exact ⟨fun _ ↦ Integrable.smul_measure (integrable_dirac eNorm_lt_top) ENNReal.ofReal_ne_top,
      hsummable_z2.congr fun k ↦ by
        rw [integral_atom_step hF z (fun y ↦ ‖y ^ 2‖) k, Real.norm_of_nonneg (sq_nonneg (z k))]⟩
  have hmemLp : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F) :=
    (memLp_two_iff_integrable_sq (measurable_stepFromSeq F z).aestronglyMeasurable).mpr hint_sq_disc
  have hmean_eq : (∫ x, stepFromSeq F z x ∂discretePValueMeasure F) = ∫ x, x ∂μ :=
    ((hasSum_integral_stepFromSeq hF z (g := fun y ↦ y) (hmemLp.integrable one_le_two)).congr_fun
      fun k ↦ mul_cell_eq_setIntegral hF hz k).unique hsum_q
  have hsum_z2 := hasSum_integral_stepFromSeq hF z (g := fun y ↦ y ^ 2) hint_sq_disc
  have hsum_var := hasSum_integral_stepFromSeq hF z (g := fun y ↦ (y - ∫ x, x ∂μ) ^ 2)
    ((hmemLp.sub (memLp_const _)).integrable_sq)
  rw [← hmean_eq, ← variance_eq_integral (measurable_stepFromSeq F z).aemeasurable,
    hmean_eq] at hsum_var
  refine ⟨hmemLp, hmean_eq, hsum_var, hsum_z2, ?_⟩
  have hsum_err : HasSum (fun k : ℕ ↦ ∫ w in Ioo (F k) (F (k + 1)), (q w - z k) ^ 2)
      ((∫ x, x ^ 2 ∂μ) - ∫ x, (stepFromSeq F z x) ^ 2 ∂discretePValueMeasure F) :=
    (hsum_q2.sub hsum_z2).congr_fun fun k ↦ by linarith [cell_pythagoras hF hq2 hz k]
  have herr0_le := le_hasSum hsum_err 0 fun k _ ↦
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have herr0_pos : 0 < ∫ w in Ioo (F 0) (F 1), (q w - z 0) ^ 2 := by
    by_contra! hle; rw [hF.zero] at hle
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (((hq2.sub (memLp_const (z 0))).integrable_sq).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (hF.le_one 1)) le_rfl))).mp
        (le_antisymm hle (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)))
    have hnull2 : volume (q ⁻¹' {z 0} ∩ Ioo (0 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply ((measurableSet_singleton _).preimage hmp.measurable),
        ← Measure.map_apply hmp.measurable (measurableSet_singleton _), hmp.map_eq]
      exact (μ.continuousAt_cdf_iff (z 0)).mp hcont.continuousAt
    have hvol0 := measure_mono_null (fun w (hw : w ∈ Ioo (0 : ℝ) (F 1)) ↦
      if hq : q w = z 0 then Or.inl ⟨hq, hw.1, hw.2.trans_le (hF.le_one 1)⟩
      else Or.inr fun h ↦ hq (sub_eq_zero.mp (sq_eq_zero_iff.mp (h hw))))
      (measure_union_null hnull2 (ae_iff.mp hae))
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hvol0; linarith [hF.pos_one]
  have hvar_disc := variance_eq_sub hmemLp; have hvar_mu := variance_eq_sub hμ2
  simp only [Pi.pow_apply, id_eq] at hvar_disc hvar_mu
  rw [hvar_disc, hvar_mu, hmean_eq]; linarith

private lemma optLower_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hcont : Continuous (cdf μ)) {z : ℕ → ℝ} (hc : ∀ k, optLowerCell μ F k = z k)
    {Z : ℝ → ℝ} (hZ : Z = stepFromSeq F z) {m v : ℝ} (hm : (∫ x, x ∂μ) = m)
    (hv : variance id μ = v) : CellMoments F Z z m v :=
  moments_cell_projection hF hμ2 hcont μ.measurePreserving_quantile
    (fun k ↦ (hc k).symm.trans (optLowerCell_def μ F k)) hZ hm hv
private lemma tsum_cell_var {Z : ℝ → ℝ} {z : ℕ → ℝ} {m v c : ℝ} (h : CellMoments F Z z m v)
    {d : ℕ → ℝ} (h1 : ∀ k, F k < F (k + 1) →
      (F (k + 1) - F k) * (z k - m) ^ 2 = c * ((d k) ^ 2 / (F (k + 1) - F k))) :
    variance Z (discretePValueMeasure F) = c * ∑' k, (d k) ^ 2 / (F (k + 1) - F k) := by
  rw [← h.2.2.1.tsum_eq, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  by_cases hk : F k < F (k + 1); · exact h1 k hk
  · simp [eq_succ_of_not_lt hF hk]

/-! #### Closed-form expectations, variance series, and bounds -/

private lemma fMom : CellMoments F (fisherZMap F) (fisherCell F) 2 4 :=
  moments_cell_projection hF memLp_id_chiSquaredMeasure_two continuous_cdf_chiSquared_two
    ((chiSquaredMeasure 2).measurePreserving_quantile.comp ⟨by fun_prop, map_one_sub_restrict_Ioo⟩)
    (fun k ↦ (optUpperCell_chiSquared_two_eq_fisherCell hF k).symm.trans (optUpperCell_def _ F k))
    (fisherZMap_def F) (integral_id_chiSquaredMeasure (by norm_num))
    (by rw [variance_id_chiSquaredMeasure (by norm_num)]; norm_num)
theorem memLp_fisherZMap : MemLp (fisherZMap F) 2 (discretePValueMeasure F) := (fMom hF).1
theorem integral_fisherZMap : ∫ x, fisherZMap F x ∂discretePValueMeasure F = 2 := (fMom hF).2.1
/-- The variance of Fisher's adjusted statistic equals `fisherNu F`, with `0 ≤ fisherNu F < 4`. -/
theorem variance_fisherZMap : variance (fisherZMap F) (discretePValueMeasure F) = fisherNu F :=
  fisherNu_def F ▸ tsum_cell_var hF (fMom hF) fun _ hk ↦ by
    rw [fisherCell_of_lt hk]; field_simp [sub_ne_zero.mpr hk.ne']; ring
theorem fisherNu_nonneg : 0 ≤ fisherNu F := variance_fisherZMap hF ▸ variance_nonneg _ _
theorem fisherNu_lt_four : fisherNu F < 4 := variance_fisherZMap hF ▸ (fMom hF).2.2.2.2
private lemma pMom : CellMoments F (pearsonZMap F) (pearsonCell F) 2 4 :=
  optLower_moments hF memLp_id_chiSquaredMeasure_two continuous_cdf_chiSquared_two
    (optLowerCell_chiSquared_two_eq_pearsonCell hF) (pearsonZMap_def F)
    (integral_id_chiSquaredMeasure (by norm_num))
    (by rw [variance_id_chiSquaredMeasure (by norm_num)]; norm_num)
theorem memLp_pearsonZMap : MemLp (pearsonZMap F) 2 (discretePValueMeasure F) := (pMom hF).1
theorem integral_pearsonZMap : ∫ x, pearsonZMap F x ∂discretePValueMeasure F = 2 := (pMom hF).2.1
/-- Pearson's adjusted statistic has variance `pearsonNu F`, with `0 ≤ pearsonNu F < 4`. -/
theorem variance_pearsonZMap : variance (pearsonZMap F) (discretePValueMeasure F) = pearsonNu F :=
  pearsonNu_def F ▸ tsum_cell_var hF (pMom hF) fun _ hk ↦ by
    rw [pearsonCell_of_lt hk]; field_simp [sub_ne_zero.mpr hk.ne']; ring
theorem pearsonNu_nonneg : 0 ≤ pearsonNu F := variance_pearsonZMap hF ▸ variance_nonneg _ _
theorem pearsonNu_lt_four : pearsonNu F < 4 := variance_pearsonZMap hF ▸ (pMom hF).2.2.2.2
private lemma gMom : CellMoments F (georgeZMap F) (georgeCell F) 0 (Real.pi ^ 2 / 3) :=
  optLower_moments hF memLp_id_logisticMeasure (continuous_cdf_logisticMeasure zero_lt_one 0)
    (optLowerCell_logistic_eq_georgeCell hF) (georgeZMap_def F)
    (integral_id_logisticMeasure zero_lt_one 0)
    (by rw [variance_id_logisticMeasure zero_lt_one 0]; ring)
theorem memLp_georgeZMap : MemLp (georgeZMap F) 2 (discretePValueMeasure F) := (gMom hF).1
theorem integral_georgeZMap : ∫ x, georgeZMap F x ∂discretePValueMeasure F = 0 := (gMom hF).2.1
/-- The variance of George's adjusted statistic equals `georgeNu F < π² / 3`. -/
theorem variance_georgeZMap : variance (georgeZMap F) (discretePValueMeasure F) = georgeNu F := by
  rw [georgeNu_def, ← one_mul (∑' _, _)]
  exact tsum_cell_var hF (gMom hF) fun _ hk ↦ by
    rw [georgeCell_def, pearsonCell_of_lt hk, fisherCell_of_lt hk]
    field_simp [sub_ne_zero.mpr hk.ne']; ring
theorem georgeNu_nonneg : 0 ≤ georgeNu F := variance_georgeZMap hF ▸ variance_nonneg _ _
theorem georgeNu_lt_pi_sq_div_three : georgeNu F < Real.pi ^ 2 / 3 :=
  variance_georgeZMap hF ▸ (gMom hF).2.2.2.2
/-- Odds-ratio `O_i = F_i / (1 - F_i)` rewrite for George numerators when `F (k + 1) < 1`. -/
theorem george_odds_numerator_eq {k : ℕ} (hk : F (k + 1) < 1) :
    (F (k + 1) * Real.log (F (k + 1)) + (1 - F (k + 1)) * Real.log (1 - F (k + 1))) -
        (F k * Real.log (F k) + (1 - F k) * Real.log (1 - F k)) =
      F (k + 1) * Real.log (F (k + 1) / (1 - F (k + 1))) -
        F k * Real.log (F k / (1 - F k)) + Real.log ((1 - F k)⁻¹ * (1 - F (k + 1))) := by
  have hent : ∀ x : ℝ, 0 ≤ x → x < 1 → x * Real.log x + (1 - x) * Real.log (1 - x) =
      x * Real.log (x / (1 - x)) + Real.log (1 - x) := fun x hx0 hx1 ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hxp; · simp
    · rw [Real.log_div hxp.ne' (sub_pos.mpr hx1).ne']; ring
  have hk0 : F k < 1 := (hF.monotone (Nat.le_succ k)).trans_lt hk
  rw [hent (F (k + 1)) (hF.nonneg (k + 1)) hk, hent (F k) (hF.nonneg k) hk0,
    Real.log_mul (inv_ne_zero (sub_pos.mpr hk0).ne') (sub_pos.mpr hk).ne', Real.log_inv]; ring
private lemma sMom : CellMoments F (stoufferZMap F) (stoufferCell F) 0 1 :=
  optLower_moments hF (memLp_id_gaussianReal 2) continuous_cdf_gaussian_std
    (optLowerCell_gaussian_eq_stoufferCell hF) (stoufferZMap_def F) integral_id_gaussianReal
    (by rw [variance_id_gaussianReal, NNReal.coe_one])
theorem memLp_stoufferZMap : MemLp (stoufferZMap F) 2 (discretePValueMeasure F) := (sMom hF).1
theorem integral_stoufferZMap : ∫ x, stoufferZMap F x ∂discretePValueMeasure F = 0 := (sMom hF).2.1
/-- The variance of Stouffer's adjusted statistic equals `stoufferNu F < 1`. -/
theorem variance_stoufferZMap :
    variance (stoufferZMap F) (discretePValueMeasure F) = stoufferNu F := by
  rw [stoufferNu_def, ← one_mul (∑' _, _)]
  exact tsum_cell_var hF (sMom hF) fun _ hk ↦ by
    rw [stoufferCell_def]; field_simp [sub_ne_zero.mpr hk.ne']; ring
theorem stoufferNu_nonneg : 0 ≤ stoufferNu F := variance_stoufferZMap hF ▸ variance_nonneg _ _
theorem stoufferNu_lt_one : stoufferNu F < 1 := variance_stoufferZMap hF ▸ (sMom hF).2.2.2.2
private lemma eMom : CellMoments F (edgingtonZMap F) (edgingtonCell F) (1 / 2) (1 / 12) :=
  optLower_moments hF memLp_id_uniformMeasure continuous_cdf_uniform_std
    (optLowerCell_uniform_eq_edgingtonCell hF) (edgingtonZMap_def F)
    (by rw [integral_id_uniformMeasure zero_lt_one]; ring)
    (by rw [variance_id_uniformMeasure zero_lt_one]; ring)
theorem memLp_edgingtonZMap : MemLp (edgingtonZMap F) 2 (discretePValueMeasure F) := (eMom hF).1
theorem integral_edgingtonZMap : ∫ x, edgingtonZMap F x ∂discretePValueMeasure F = 1 / 2 :=
  (eMom hF).2.1
/-- The variance of Edgington's adjusted statistic equals `edgingtonNu F < 1 / 12`. -/
theorem variance_edgingtonZMap :
    variance (edgingtonZMap F) (discretePValueMeasure F) = edgingtonNu F := by
  have hprob := hF.isProbabilityMeasure; have hbun := eMom hF
  have hcube : HasSum (fun k : ℕ ↦ (F (k + 1) ^ 3 - F k ^ 3) / 4) (1 / 4) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ div_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ (hF.nonneg k) (hF.monotone (Nat.le_succ k)) 3))
      (by norm_num)]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (F (k + 1) ^ 3 - F k ^ 3) / 4 = F n ^ 3 / 4 :=
      fun n ↦ by rw [← Finset.sum_div, Finset.sum_range_sub (fun k ↦ F k ^ 3), hF.zero]; ring
    simpa [htel] using (hF.tendsto.pow 3).div_const 4
  have hdiff : HasSum (fun k : ℕ ↦ F (k + 1) * F k * (F (k + 1) - F k) / 4)
      ((∫ x, (edgingtonZMap F x) ^ 2 ∂discretePValueMeasure F) - 1 / 4) :=
    (hbun.2.2.2.1.sub hcube).congr_fun fun k ↦ by
      by_cases hk : F k < F (k + 1); · rw [edgingtonCell_of_lt hk]; ring
      · simp [eq_succ_of_not_lt hF hk]
  have hvar := variance_eq_sub hbun.1; simp only [Pi.pow_apply] at hvar
  rw [edgingtonNu_def, hdiff.tsum_eq, hvar, hbun.2.1]; ring
theorem edgingtonNu_nonneg : 0 ≤ edgingtonNu F := variance_edgingtonZMap hF ▸ variance_nonneg _ _
theorem edgingtonNu_lt_one_twelfth : edgingtonNu F < 1 / 12 :=
  variance_edgingtonZMap hF ▸ (eMom hF).2.2.2.2
end DiscreteSeq

/-! ### Surrogate moment matching and `n`-fold independent sum laws -/

private lemma isProb_ite {d μ : Measure ℝ} {m ν : ℝ} (hd : d = if 0 < ν then μ else .dirac m)
    (h : 0 < ν → IsProbabilityMeasure μ) : IsProbabilityMeasure d := by
  rw [hd]; split_ifs with hν; exacts [h hν, inferInstance]
private lemma memLp_ite {d μ : Measure ℝ} {m ν : ℝ} (hd : d = if 0 < ν then μ else .dirac m)
    (h : 0 < ν → MemLp id 2 μ) : MemLp id 2 d := by
  rw [hd]; split_ifs with hν
  exacts [h hν, (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_dirac (by simp))]
private lemma integral_ite {d μ : Measure ℝ} {m ν : ℝ} (hd : d = if 0 < ν then μ else .dirac m)
    (h : 0 < ν → ∫ x, x ∂μ = m) : ∫ x, x ∂d = m := by
  rw [hd]; split_ifs with hν <;> [exact h hν; simp]
private lemma variance_ite {d μ : Measure ℝ} {m ν : ℝ} (hd : d = if 0 < ν then μ else .dirac m)
    (hν : 0 ≤ ν) (h : 0 < ν → variance id μ = ν) : variance id d = ν := by
  rw [hd]; split_ifs with hp <;> [exact h hp; simp [le_antisymm (not_lt.mp hp) hν, variance_dirac]]
private lemma half_sub_lt_half_add {ν : ℝ} (hν : 0 < ν) : 1 / 2 - √(3 * ν) < 1 / 2 + √(3 * ν) := by
  linarith [Real.sqrt_pos.mpr (show 0 < 3 * ν by positivity)]

section Surrogates
variable (ν : ℝ)
/-- Moment matching (`IsProbabilityMeasure`, `MemLp id 2`, expectation, and variance `ν` for
`0 ≤ ν`) for the Gamma, Gaussian, Logistic, and Uniform surrogate laws. -/
theorem isProbabilityMeasure_chiSqGammaSurrogate : IsProbabilityMeasure (chiSqGammaSurrogate ν) :=
  isProb_ite (chiSqGammaSurrogate_def ν) fun _ ↦
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
theorem memLp_id_chiSqGammaSurrogate : MemLp id 2 (chiSqGammaSurrogate ν) :=
  memLp_ite (chiSqGammaSurrogate_def ν) fun _ ↦
    memLp_id_gammaMeasure (by positivity) (by positivity)
theorem integral_id_chiSqGammaSurrogate : ∫ x, x ∂chiSqGammaSurrogate ν = 2 :=
  integral_ite (chiSqGammaSurrogate_def ν) fun hν ↦ by
    rw [integral_id_gammaMeasure (by positivity) (by positivity)]; field_simp [hν.ne']; ring
theorem isProbabilityMeasure_centeredNormalSurrogate :
    IsProbabilityMeasure (centeredNormalSurrogate ν) :=
  centeredNormalSurrogate_def ν ▸ inferInstance
theorem memLp_id_centeredNormalSurrogate : MemLp id 2 (centeredNormalSurrogate ν) :=
  centeredNormalSurrogate_def ν ▸ memLp_id_gaussianReal 2
theorem integral_id_centeredNormalSurrogate : ∫ x, x ∂centeredNormalSurrogate ν = 0 := by
  rw [centeredNormalSurrogate_def, integral_id_gaussianReal]
theorem isProbabilityMeasure_edgingtonNormalSurrogate :
    IsProbabilityMeasure (edgingtonNormalSurrogate ν) :=
  edgingtonNormalSurrogate_def ν ▸ inferInstance
theorem memLp_id_edgingtonNormalSurrogate : MemLp id 2 (edgingtonNormalSurrogate ν) :=
  edgingtonNormalSurrogate_def ν ▸ memLp_id_gaussianReal 2
theorem integral_id_edgingtonNormalSurrogate : ∫ x, x ∂edgingtonNormalSurrogate ν = 1 / 2 := by
  rw [edgingtonNormalSurrogate_def, integral_id_gaussianReal]
theorem isProbabilityMeasure_georgeLogisticSurrogate :
    IsProbabilityMeasure (georgeLogisticSurrogate ν) :=
  isProb_ite (georgeLogisticSurrogate_def ν) fun _ ↦
    isProbabilityMeasure_logisticMeasure (by positivity) 0
theorem memLp_id_georgeLogisticSurrogate : MemLp id 2 (georgeLogisticSurrogate ν) :=
  memLp_ite (georgeLogisticSurrogate_def ν) fun _ ↦ memLp_id_logisticMeasure
theorem integral_id_georgeLogisticSurrogate : ∫ x, x ∂georgeLogisticSurrogate ν = 0 :=
  integral_ite (georgeLogisticSurrogate_def ν) fun _ ↦ integral_id_logisticMeasure (by positivity) 0
theorem isProbabilityMeasure_edgingtonUniformSurrogate :
    IsProbabilityMeasure (edgingtonUniformSurrogate ν) :=
  isProb_ite (edgingtonUniformSurrogate_def ν) fun hν ↦
    isProbabilityMeasure_uniformMeasure (half_sub_lt_half_add hν)
theorem memLp_id_edgingtonUniformSurrogate : MemLp id 2 (edgingtonUniformSurrogate ν) :=
  memLp_ite (edgingtonUniformSurrogate_def ν) fun _ ↦ memLp_id_uniformMeasure
theorem integral_id_edgingtonUniformSurrogate : ∫ x, x ∂edgingtonUniformSurrogate ν = 1 / 2 :=
  integral_ite (edgingtonUniformSurrogate_def ν) fun hν ↦ by
    rw [integral_id_uniformMeasure (half_sub_lt_half_add hν)]; ring
end Surrogates
section SurrogateVariances
variable {ν : ℝ}
theorem variance_id_chiSqGammaSurrogate (hν : 0 ≤ ν) : variance id (chiSqGammaSurrogate ν) = ν :=
  variance_ite (chiSqGammaSurrogate_def ν) hν fun hp ↦ by
    rw [variance_id_gammaMeasure (by positivity) (by positivity)]; field_simp [hp.ne']; ring
theorem variance_id_centeredNormalSurrogate (hν : 0 ≤ ν) :
    variance id (centeredNormalSurrogate ν) = ν := by
  rw [centeredNormalSurrogate_def, variance_id_gaussianReal, Real.coe_toNNReal ν hν]
theorem variance_id_edgingtonNormalSurrogate (hν : 0 ≤ ν) :
    variance id (edgingtonNormalSurrogate ν) = ν := by
  rw [edgingtonNormalSurrogate_def, variance_id_gaussianReal, Real.coe_toNNReal ν hν]
theorem variance_id_georgeLogisticSurrogate (hν : 0 ≤ ν) :
    variance id (georgeLogisticSurrogate ν) = ν :=
  variance_ite (georgeLogisticSurrogate_def ν) hν fun _ ↦ by
    rw [variance_id_logisticMeasure (by positivity) 0, div_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
theorem variance_id_edgingtonUniformSurrogate (hν : 0 ≤ ν) :
    variance id (edgingtonUniformSurrogate ν) = ν :=
  variance_ite (edgingtonUniformSurrogate_def ν) hν fun hp ↦ by
    rw [variance_id_uniformMeasure (half_sub_lt_half_add hp),
      show (1 / 2 + √(3 * ν)) - (1 / 2 - √(3 * ν)) = 2 * √(3 * ν) by ring,
      mul_pow, Real.sq_sqrt (by positivity)]; ring
end SurrogateVariances

section SumLaws
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {ν : ℝ} {Y : Fin n → Ω → ℝ}
private lemma hasLaw_sum_gaussian {m : ℝ} (hindep : iIndepFun Y μ)
    (hlaw : ∀ j, HasLaw (Y j) (gaussianReal m (Real.toNNReal ν)) μ) :
    HasLaw (fun ω ↦ ∑ j, Y j ω) (gaussianReal ((n : ℝ) * m) (Real.toNNReal ((n : ℝ) * ν))) μ := by
  have hsum := hindep.hasLaw_sum_convolutionPower hlaw
  rw [Fintype.card_fin, convolutionPower_gaussianReal, ← Real.toNNReal_natCast,
    ← Real.toNNReal_mul (Nat.cast_nonneg n)] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
/-- Independent `n`-fold sum laws for Gamma and Gaussian surrogates. -/
theorem hasLaw_sum_chiSqGammaSurrogate [IsProbabilityMeasure μ] (hindep : iIndepFun Y μ)
    (hlaw : ∀ j, HasLaw (Y j) (chiSqGammaSurrogate ν) μ) :
    HasLaw (fun ω ↦ ∑ j, Y j ω) (chiSqGammaSumSurrogate n ν) μ := by
  by_cases h : 0 < ν ∧ 0 < n
  · rcases h with ⟨hν, hn⟩; rw [chiSqGammaSumSurrogate_of_pos hν hn]
    have hsum := hindep.hasLaw_sum_gammaMeasure (r := 2 / ν) (a := fun _ ↦ 4 / ν)
      (by positivity) (@Finset.univ_nonempty _ _ (Fin.pos_iff_nonempty.mp hn))
      (fun _ _ ↦ by positivity) fun j _ ↦ by simpa [chiSqGammaSurrogate_of_pos hν] using hlaw j
    rwa [show (∑ _ ∈ (Finset.univ : Finset (Fin n)), (4 / ν)) = 4 * (n : ℝ) / ν by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm]] at hsum
  · rw [chiSqGammaSumSurrogate_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, mul_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    · have hν : ¬ 0 < ν := fun hν ↦ h ⟨hν, hn⟩
      have hsum := hindep.hasLaw_sum_convolutionPower
        fun j ↦ by simpa [chiSqGammaSurrogate_def, hν] using hlaw j
      simp only [Fintype.card_fin, Measure.convolutionPower_dirac, nsmul_eq_mul,
        mul_comm (n : ℝ) 2] at hsum
      exact hsum.congr (Filter.Eventually.of_forall fun _ ↦ by simp)
theorem hasLaw_sum_centeredNormalSurrogate (hindep : iIndepFun Y μ)
    (hlaw : ∀ j, HasLaw (Y j) (centeredNormalSurrogate ν) μ) :
    HasLaw (fun ω ↦ ∑ j, Y j ω) (centeredNormalSumSurrogate n ν) μ := by
  rw [centeredNormalSumSurrogate_def, ← mul_zero (n : ℝ)]
  exact hasLaw_sum_gaussian hindep fun j ↦ by simpa [centeredNormalSurrogate_def] using hlaw j
theorem hasLaw_sum_edgingtonNormalSurrogate (hindep : iIndepFun Y μ)
    (hlaw : ∀ j, HasLaw (Y j) (edgingtonNormalSurrogate ν) μ) :
    HasLaw (fun ω ↦ ∑ j, Y j ω) (edgingtonNormalSumSurrogate n ν) μ := by
  rw [edgingtonNormalSumSurrogate_def, show (n : ℝ) / 2 = (n : ℝ) * (1 / 2) by ring]
  exact hasLaw_sum_gaussian hindep fun j ↦ by simpa [edgingtonNormalSurrogate_def] using hlaw j
end SumLaws
end Papers.arxiv_2508_02647
