module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2510_22701.Defs
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.CDF
import Papers.arxiv_2510_22701.StableMatching
import Papers.arxiv_2510_22701.WeibullGreedyLaw

/-!
# Quantile Coupling: Edge-Cost Measure, Laws, Order Preservation, and Near-Zero Bounds

Properties of the general edge-cost measure $\mu_\rho$, distributional and order-preservation
identities for the quantile coupling, and near-zero asymptotic quantile comparison
bounds (`\label{sqt}`–`\label{coup}`), proved under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `isProbabilityMeasure_costMeasure`, `nullSingletonClass_costMeasure`, `ae_nonneg_costMeasure`,
  `cdf_costMeasure_of_nonpos`, `cdf_costMeasure_eq_integral`, `cdfRatioErr`,
  `cdf_costMeasure_pos_of_tendsto_cdfRatioErr`, `cdf_costMeasure_pos_of_hasPseudoDim`,
  `cdf_costMeasure_isEquivalent_of_hasPseudoDim`: probability, atomlessness, CDF integral
  representation, and near-zero asymptotic behavior of `costMeasure ρ`.
* `hasLaw_weibullCoupledWeights`, `hasLaw_densityCoupledWeights`,
  `map_weibullCoupledSortedCost_vec_eq`, `identDistrib_weibullCoupledSortedCost`,
  `identDistrib_weibullCoupledSortedCost_expResample`, `identDistrib_densityCoupledSortedCost`,
  `identDistrib_weibullCoupledTotalCost`, `identDistrib_weibullCoupledTotalCost_expResample`,
  `identDistrib_densityCoupledTotalCost`, `identDistrib_weibullCoupled_matchingCost`,
  `identDistrib_densityCoupled_matchingCost`, `ae_mem_Ioo_quantileCouplingMeasure`,
  `greedyEdgeList_densityCoupled_eq_weibullCoupled`, `coupledSortedCost_eq_quantile`,
  `quantile_eq_cdf_of_mem_Ioo`, `ae_quantile_equation_sortedCost`: marginal laws, `IdentDistrib`
  bridges, order preservation, and a.e.\ quantile equation.
* `tendsto_cdfRatioErr_of_hasPseudoDim`, `cdfRatioErr_le_of_hasCdfRate`,
  `tendsto_cdfRatioErr_of_hasCdfRate`, `mvt_rpow_bounds`,
  `quantile_costMeasure_eventually_bounds_of_tendsto_cdfRatioErr`,
  `quantile_costMeasure_eventually_bounds`, `quantile_costMeasure_rpow_diff_bound`: near-zero
  quantile comparisons (`\label{sqt}`–`\label{coup}`).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 6, lines 1064–1079: equations `\label{qt}`, and
`\label{coup}`. Concentration event $\mathcal{A}_n$, max-edge moments, and
Lemma 6.1 live in `Papers.arxiv_2510_22701.CouplingConcentration` and
`Papers.arxiv_2510_22701.CouplingMomentBounds`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Properties of `costMeasure ρ` -/

/-- Under `IsNonnegProbDensity ρ`, `costMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_costMeasure {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) :
    IsProbabilityMeasure (costMeasure ρ) := by
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, hnn, _, hint, h1⟩
  refine ⟨?_⟩
  rw [costMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn), h1,
    ENNReal.ofReal_one]

/-- For every density function $\rho : \mathbb{R} \to \mathbb{R}$, `costMeasure ρ` has no atoms. -/
theorem nullSingletonClass_costMeasure (ρ : ℝ → ℝ) : NullSingletonClass (costMeasure ρ) :=
  ⟨fun x ↦ by
    rw [costMeasure_def, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_singleton', lintegral_zero_measure]⟩

/-- Under `IsNonnegProbDensity ρ`, `costMeasure ρ` is supported on $[0, \infty)$. -/
theorem ae_nonneg_costMeasure {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) :
    ∀ᵐ x ∂costMeasure ρ, 0 ≤ x := by
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, _, hneg, _, _⟩
  rw [ae_iff, costMeasure_def, show {x : ℝ | ¬ 0 ≤ x} = Iio (0 : ℝ) by ext x; simp,
    withDensity_apply _ measurableSet_Iio]
  refine (setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_).trans lintegral_zero
  rw [hneg x hx, ENNReal.ofReal_zero]

private lemma setLIntegral_ofReal_Iic_zero {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {v : ℝ}
    (hv : v ≤ 0) : ∫⁻ x in Iic v, ENNReal.ofReal (ρ x) = 0 := by
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, _, hneg, _, _⟩
  have hne : ∀ᵐ x ∂(volume.restrict (Iic v)), x ≠ 0 := by
    rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = {0} by ext x; simp]
    exact le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp))
  have hae : ∀ᵐ x ∂(volume.restrict (Iic v)), ENNReal.ofReal (ρ x) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic, hne] with x hx hne0
    rw [hneg x (lt_of_le_of_ne (le_trans hx hv) hne0), ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Under `IsNonnegProbDensity ρ`, the CDF of `costMeasure ρ` vanishes on $(-\infty, 0]$. -/
theorem cdf_costMeasure_of_nonpos {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {v : ℝ} (hv : v ≤ 0) :
    cdf (costMeasure ρ) v = 0 := by
  have := isProbabilityMeasure_costMeasure hρ
  rw [cdf_eq_real, Measure.real, costMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_ofReal_Iic_zero hρ hv, ENNReal.toReal_zero]

/-- Under `IsNonnegProbDensity ρ`, the CDF of `costMeasure ρ` at $v \ge 0$ equals
$\int_0^v \rho(x)\,\mathrm{d}x$. -/
theorem cdf_costMeasure_eq_integral {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {v : ℝ} (hv : 0 ≤ v) :
    cdf (costMeasure ρ) v = ∫ x in (0 : ℝ)..v, ρ x := by
  have := isProbabilityMeasure_costMeasure hρ
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, hnn, _, hint, _⟩
  rw [cdf_eq_real, Measure.real, costMeasure_def, withDensity_apply _ measurableSet_Iic,
    intervalIntegral.integral_of_le hv, ← Iic_union_Ioc_eq_Iic hv,
    lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl),
    setLIntegral_ofReal_Iic_zero hρ le_rfl, zero_add,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hnn x)]

/-- Under `IsNonnegProbDensity ρ` and `HasPseudoDim ρ d`, the near-zero CDF is asymptotic to $z^d$:
$(\int_0^z \rho(x)\,\mathrm{d}x) / z^d \to 1$ as $z \to 0^+$. -/
theorem cdf_costMeasure_isEquivalent_of_hasPseudoDim {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d : ℝ} (hpd : HasPseudoDim ρ d) :
    Tendsto (fun z ↦ (∫ x in (0 : ℝ)..z, ρ x) / z ^ d) (𝓝[>] 0) (𝓝 1) := by
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, _, _, hint, _⟩
  rcases hasPseudoDim_iff.mp hpd with ⟨hd, htend⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev := (Metric.tendsto_nhds.mp htend) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun z hz_dist hz_pos ↦ ?_⟩
  have hz_lt : z < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hz_pos] at hz_dist
  have hpow_int : IntervalIntegrable (fun x : ℝ ↦ d * x ^ (d - 1)) volume 0 z :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < d - 1)).const_mul d
  have hpow_val : ∫ x in (0 : ℝ)..z, d * x ^ (d - 1) = z ^ d := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < d - 1)),
      sub_add_cancel, Real.zero_rpow hd.ne', sub_zero, mul_div_cancel₀ _ hd.ne']
  have hbounds : ∀ x ∈ Ioc (0 : ℝ) z,
      (1 - ε / 2) * (d * x ^ (d - 1)) ≤ ρ x ∧ ρ x ≤ (1 + ε / 2) * (d * x ^ (d - 1)) := by
    intro x hx
    have hx_d : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_le_of_lt hx.2 hz_lt
    have hlt := hball hx_d hx.1
    rw [Real.dist_eq, abs_lt] at hlt
    have hpos : 0 < d * x ^ (d - 1) := mul_pos hd (Real.rpow_pos_of_pos hx.1 _)
    exact ⟨(le_div_iff₀ hpos).mp (by linarith [hlt.1]),
      (div_le_iff₀ hpos).mp (by linarith [hlt.2])⟩
  have hlo : (1 - ε / 2) * z ^ d ≤ ∫ x in (0 : ℝ)..z, ρ x := by
    rw [← hpow_val, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hz_pos.le, intervalIntegral.integral_of_le hz_pos.le]
    exact setIntegral_mono_on (hpow_int.const_mul _).1 hint.intervalIntegrable.1 measurableSet_Ioc
      fun x hx ↦ (hbounds x hx).1
  have hhi : ∫ x in (0 : ℝ)..z, ρ x ≤ (1 + ε / 2) * z ^ d := by
    rw [← hpow_val, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hz_pos.le, intervalIntegral.integral_of_le hz_pos.le]
    exact setIntegral_mono_on hint.intervalIntegrable.1 (hpow_int.const_mul _).1 measurableSet_Ioc
      fun x hx ↦ (hbounds x hx).2
  have hzd : 0 < z ^ d := Real.rpow_pos_of_pos hz_pos d
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(le_div_iff₀ hzd).mpr hlo], by linarith [(div_le_iff₀ hzd).mpr hhi]⟩

/-- Relative CDF discrepancy $h_\rho(v) = |\int_0^v \rho(x)\,\mathrm{d}x - v^d| / v^d$ for
$v > 0$ (and $0$ for $v \le 0$). -/
noncomputable def cdfRatioErr (ρ : ℝ → ℝ) (d v : ℝ) : ℝ :=
  if v ≤ 0 then 0 else |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| / v ^ d

theorem cdfRatioErr_def (ρ : ℝ → ℝ) (d v : ℝ) :
    cdfRatioErr ρ d v = if v ≤ 0 then 0 else |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| / v ^ d := by rfl

/-- Non-negativity of `cdfRatioErr ρ d v`. -/
theorem cdfRatioErr_nonneg (ρ : ℝ → ℝ) (d v : ℝ) : 0 ≤ cdfRatioErr ρ d v := by
  rw [cdfRatioErr_def]; split_ifs with hv
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_not_ge hv) d)

/-- Under `IsNonnegProbDensity ρ` and `HasPseudoDim ρ d`, `cdfRatioErr ρ d v → 0` as $v \to 0^+$. -/
theorem tendsto_cdfRatioErr_of_hasPseudoDim {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hpd : HasPseudoDim ρ d) : Tendsto (cdfRatioErr ρ d) (𝓝[>] 0) (𝓝 0) := by
  have hsub : Tendsto (fun z ↦ |(∫ x in (0 : ℝ)..z, ρ x) / z ^ d - 1|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((cdf_costMeasure_isEquivalent_of_hasPseudoDim hρ hpd).sub_const 1).abs
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  have hvd : 0 < v ^ d := Real.rpow_pos_of_pos hv d
  rw [cdfRatioErr_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hv h),
    show (∫ x in (0 : ℝ)..v, ρ x) / v ^ d - 1 = ((∫ x in (0 : ℝ)..v, ρ x) - v ^ d) / v ^ d by
      rw [sub_div, div_self hvd.ne'], abs_div, abs_of_pos hvd]

/-- Under `IsNonnegProbDensity ρ` and `cdfRatioErr ρ d v → 0` as $v \to 0^+$,
`cdf (costMeasure ρ) z > 0` for every $z > 0$. -/
theorem cdf_costMeasure_pos_of_tendsto_cdfRatioErr {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d : ℝ} (htend : Tendsto (cdfRatioErr ρ d) (𝓝[>] 0) (𝓝 0)) {z : ℝ}
    (hz : 0 < z) : 0 < cdf (costMeasure ρ) z := by
  have := isProbabilityMeasure_costMeasure hρ
  have hev := (Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let w : ℝ := min z (δ / 2)
  have hw_pos : 0 < w := lt_min hz (half_pos hδ)
  have hlt := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hw_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)) hw_pos
  have hwd : 0 < w ^ d := Real.rpow_pos_of_pos hw_pos d
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdfRatioErr_nonneg ρ d w), cdfRatioErr_def,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hw_pos h), div_lt_iff₀ hwd] at hlt
  have hw_cdf_pos : 0 < cdf (costMeasure ρ) w := by
    rw [cdf_costMeasure_eq_integral hρ hw_pos.le]
    linarith [(abs_lt.mp hlt).1]
  exact lt_of_lt_of_le hw_cdf_pos (monotone_cdf (costMeasure ρ) (min_le_left _ _))

/-- Under `IsNonnegProbDensity ρ` and `HasPseudoDim ρ d`, `cdf (costMeasure ρ) z > 0` for every
$z > 0$. -/
theorem cdf_costMeasure_pos_of_hasPseudoDim {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hpd : HasPseudoDim ρ d) {z : ℝ} (hz : 0 < z) : 0 < cdf (costMeasure ρ) z :=
  cdf_costMeasure_pos_of_tendsto_cdfRatioErr hρ
    (tendsto_cdfRatioErr_of_hasPseudoDim hρ hpd) hz

/-! ### Section 2: Laws, `IdentDistrib` Bridges, and Order Preservation -/

/-- Measurability of the quantile-coupled Weibull$(d)$ edge weights. -/
theorem measurable_weibullCoupledWeights (d : ℝ) (n : ℕ) :
    Measurable (weibullCoupledWeights d (n := n)) :=
  Measurable.of_eval fun e ↦ by
    simp only [weibullCoupledWeights_apply]
    exact (Measure.measurable_quantile _).comp (measurable_pi_apply e)

/-- Measurability of the quantile-coupled $\rho$-distributed edge weights. -/
theorem measurable_densityCoupledWeights (ρ : ℝ → ℝ) (n : ℕ) :
    Measurable (densityCoupledWeights ρ (n := n)) :=
  Measurable.of_eval fun e ↦ by
    simp only [densityCoupledWeights_apply]
    exact (Measure.measurable_quantile _).comp (measurable_pi_apply e)

/-- Measurability of the quantile-coupled Weibull$(d)$ $k$-th matched edge cost. -/
theorem measurable_weibullCoupledSortedCost (d : ℝ) {n : ℕ} (k : ℕ) :
    Measurable (weibullCoupledSortedCost d (n := n) k) := by
  simpa only [Function.comp_def, ← weibullCoupledSortedCost_def] using
    (measurable_sortedMatchedCost k).comp (measurable_weibullCoupledWeights d n)

/-- Measurability of the quantile-coupled $\rho$-distributed $k$-th matched edge cost. -/
theorem measurable_densityCoupledSortedCost (ρ : ℝ → ℝ) {n : ℕ} (k : ℕ) :
    Measurable (densityCoupledSortedCost ρ (n := n) k) := by
  simpa only [Function.comp_def, ← densityCoupledSortedCost_def] using
    (measurable_sortedMatchedCost k).comp (measurable_densityCoupledWeights ρ n)

/-- Measurability of the quantile-coupled Weibull$(d)$ total matching cost. -/
theorem measurable_weibullCoupledTotalCost (d : ℝ) (n : ℕ) :
    Measurable (weibullCoupledTotalCost d (n := n)) := by
  simpa only [Function.comp_def, ← weibullCoupledTotalCost_def] using
    measurable_totalMatchingCost.comp (measurable_weibullCoupledWeights d n)

/-- Measurability of the quantile-coupled $\rho$-distributed total matching cost. -/
theorem measurable_densityCoupledTotalCost (ρ : ℝ → ℝ) (n : ℕ) :
    Measurable (densityCoupledTotalCost ρ (n := n)) := by
  simpa only [Function.comp_def, ← densityCoupledTotalCost_def] using
    measurable_totalMatchingCost.comp (measurable_densityCoupledWeights ρ n)

private lemma hasLaw_coupledWeights_aux {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    {f : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ} (hf : ∀ u e, f u e = μ.quantile (u e)) :
    HasLaw f (bipartiteCostMeasure μ n) (quantileCouplingMeasure n) := by
  refine MeasurePreserving.hasLaw ?_
  rw [show f = fun u e ↦ μ.quantile (u e) from funext fun u ↦ funext fun e ↦ hf u e,
    quantileCouplingMeasure_def, bipartiteCostMeasure_def]
  exact measurePreserving_pi _ _ fun _ ↦ by
    rw [uniformIooMeasure_def]; exact Measure.measurePreserving_quantile μ

/-- Law of the quantile-coupled Weibull$(d)$ edge weights:
`weibullCoupledWeights d` has law `bipartiteCostMeasure (weibullMeasure d 1) n`. -/
theorem hasLaw_weibullCoupledWeights {d : ℝ} (hd : 0 < d) (n : ℕ) :
    HasLaw (weibullCoupledWeights d (n := n))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      (quantileCouplingMeasure n) :=
  have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  hasLaw_coupledWeights_aux (weibullCoupledWeights_apply d)

/-- Law of the quantile-coupled $\rho$-distributed edge weights:
`densityCoupledWeights ρ` has law `bipartiteCostMeasure (costMeasure ρ) n`. -/
theorem hasLaw_densityCoupledWeights {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) (n : ℕ) :
    HasLaw (densityCoupledWeights ρ (n := n))
      (bipartiteCostMeasure (costMeasure ρ) n) (quantileCouplingMeasure n) :=
  have := isProbabilityMeasure_costMeasure hρ
  hasLaw_coupledWeights_aux (densityCoupledWeights_apply ρ)

private lemma identDistrib_of_comp_hasLaw {n : ℕ} {W : (Fin n × Fin n → ℝ) → Fin n × Fin n → ℝ}
    {μ : Measure (Fin n × Fin n → ℝ)} (hmW : Measurable W)
    (hW : HasLaw W μ (quantileCouplingMeasure n)) {g : (Fin n × Fin n → ℝ) → ℝ}
    (hg : Measurable g) : IdentDistrib (g ∘ W) g (quantileCouplingMeasure n) μ :=
  ⟨(hg.comp hmW).aemeasurable, hg.aemeasurable, by rw [← Measure.map_map hg hmW, hW.map_eq]⟩

/-- Exact joint law of `(weibullCoupledSortedCost d 1, ..., n)` under `quantileCouplingMeasure n`
equals the law of `(weibullMatchedCost d 1, ..., n)` under `expResampleMeasure n`. -/
theorem map_weibullCoupledSortedCost_vec_eq {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (quantileCouplingMeasure n).map (fun u (k : Fin n) ↦ weibullCoupledSortedCost d (k.1 + 1) u) =
      (expResampleMeasure n).map (fun ω' (k : Fin n) ↦ weibullMatchedCost d (k.1 + 1) ω') := by
  have hm_vec : Measurable (fun (ω : Fin n × Fin n → ℝ) (k : Fin n) ↦
      sortedMatchedCost ω (k.1 + 1)) :=
    Measurable.of_eval fun k ↦ measurable_sortedMatchedCost (k.1 + 1)
  have hcomp : (fun (u : Fin n × Fin n → ℝ) (k : Fin n) ↦ weibullCoupledSortedCost d (k.1 + 1) u) =
      (fun ω (k : Fin n) ↦ sortedMatchedCost ω (k.1 + 1)) ∘ weibullCoupledWeights d (n := n) :=
    funext fun u ↦ funext fun k ↦ weibullCoupledSortedCost_def d (k.1 + 1) u
  rw [hcomp, ← Measure.map_map hm_vec (measurable_weibullCoupledWeights d n),
    (hasLaw_weibullCoupledWeights hd n).map_eq, map_sortedMatchedCost_weibullMeasure_eq hd n]

/-- Equality in distribution between `weibullCoupledSortedCost d k` and `sortedMatchedCost · k`
under `bipartiteCostMeasure (weibullMeasure d 1) n`. -/
theorem identDistrib_weibullCoupledSortedCost {d : ℝ} (hd : 0 < d) {n : ℕ} (k : ℕ) :
    IdentDistrib (weibullCoupledSortedCost d (n := n) k) (fun ω ↦ sortedMatchedCost ω k)
      (quantileCouplingMeasure n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := by
  simpa only [Function.comp_def, ← weibullCoupledSortedCost_def] using
    identDistrib_of_comp_hasLaw (measurable_weibullCoupledWeights d n)
      (hasLaw_weibullCoupledWeights hd n) (measurable_sortedMatchedCost k)

/-- Equality in distribution between `weibullCoupledSortedCost d k` under
`quantileCouplingMeasure n` and `weibullMatchedCost d k` under `expResampleMeasure n` for
$1 \le k \le n$. -/
theorem identDistrib_weibullCoupledSortedCost_expResample {d : ℝ} (hd : 0 < d) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IdentDistrib (weibullCoupledSortedCost d (n := n) k) (weibullMatchedCost d (n := n) k)
      (quantileCouplingMeasure n) (expResampleMeasure n) := by
  let i : Fin n := ⟨k - 1, by omega⟩
  have hi : i.1 + 1 = k := by simp [i]; omega
  refine ⟨(measurable_weibullCoupledSortedCost d k).aemeasurable,
    (measurable_weibullMatchedCost d k).aemeasurable, ?_⟩
  have hm_w := Measurable.of_eval fun j : Fin n ↦
    measurable_weibullCoupledSortedCost (n := n) d (j.1 + 1)
  have hm_e := Measurable.of_eval fun j : Fin n ↦ measurable_weibullMatchedCost (n := n) d (j.1 + 1)
  have h1 : weibullCoupledSortedCost d (n := n) k =
      (Function.eval i) ∘ fun u (j : Fin n) ↦ weibullCoupledSortedCost d (j.1 + 1) u := by
    funext u; simp [hi]
  have h2 : weibullMatchedCost d (n := n) k =
      (Function.eval i) ∘ fun ω' (j : Fin n) ↦ weibullMatchedCost d (j.1 + 1) ω' := by
    funext ω'; simp [hi]
  rw [h1, h2, ← Measure.map_map (measurable_pi_apply i) hm_w,
    ← Measure.map_map (measurable_pi_apply i) hm_e, map_weibullCoupledSortedCost_vec_eq hd n]

/-- Equality in distribution between `densityCoupledSortedCost ρ k` and `sortedMatchedCost · k`
under `bipartiteCostMeasure (costMeasure ρ) n`. -/
theorem identDistrib_densityCoupledSortedCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {n : ℕ}
    (k : ℕ) :
    IdentDistrib (densityCoupledSortedCost ρ (n := n) k) (fun ω ↦ sortedMatchedCost ω k)
      (quantileCouplingMeasure n) (bipartiteCostMeasure (costMeasure ρ) n) := by
  simpa only [Function.comp_def, ← densityCoupledSortedCost_def] using
    identDistrib_of_comp_hasLaw (measurable_densityCoupledWeights ρ n)
      (hasLaw_densityCoupledWeights hρ n) (measurable_sortedMatchedCost k)

/-- Equality in distribution between `weibullCoupledTotalCost d` and `totalMatchingCost` under
`bipartiteCostMeasure (weibullMeasure d 1) n`. -/
theorem identDistrib_weibullCoupledTotalCost {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IdentDistrib (weibullCoupledTotalCost d (n := n)) (totalMatchingCost (n := n))
      (quantileCouplingMeasure n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := by
  simpa only [Function.comp_def, ← weibullCoupledTotalCost_def] using
    identDistrib_of_comp_hasLaw (measurable_weibullCoupledWeights d n)
      (hasLaw_weibullCoupledWeights hd n) measurable_totalMatchingCost

/-- Equality in distribution between `weibullCoupledTotalCost d` under `quantileCouplingMeasure n`
and $\sum_{k=1}^n \widetilde{Y}_k$ under `expResampleMeasure n`. -/
theorem identDistrib_weibullCoupledTotalCost_expResample {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IdentDistrib (weibullCoupledTotalCost d (n := n))
      (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω')
      (quantileCouplingMeasure n) (expResampleMeasure n) :=
  (identDistrib_weibullCoupledTotalCost hd n).trans
    (identDistrib_totalMatchingCost_weibullMeasure hd n)

/-- Equality in distribution between `densityCoupledTotalCost ρ` and `totalMatchingCost` under
`bipartiteCostMeasure (costMeasure ρ) n`. -/
theorem identDistrib_densityCoupledTotalCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) (n : ℕ) :
    IdentDistrib (densityCoupledTotalCost ρ (n := n)) (totalMatchingCost (n := n))
      (quantileCouplingMeasure n) (bipartiteCostMeasure (costMeasure ρ) n) := by
  simpa only [Function.comp_def, ← densityCoupledTotalCost_def] using
    identDistrib_of_comp_hasLaw (measurable_densityCoupledWeights ρ n)
      (hasLaw_densityCoupledWeights hρ n) measurable_totalMatchingCost

/-- Equality in distribution for the coupled Weibull$(d)$ vertex matching cost. -/
theorem identDistrib_weibullCoupled_matchingCost {d : ℝ} (hd : 0 < d) {n : ℕ} (v : Fin n) :
    IdentDistrib (fun u ↦ matchingCost (weibullCoupledWeights d u) v)
      (fun ω ↦ matchingCost ω v) (quantileCouplingMeasure n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) :=
  identDistrib_of_comp_hasLaw (measurable_weibullCoupledWeights d n)
    (hasLaw_weibullCoupledWeights hd n) (measurable_matchingCost v)

/-- Equality in distribution for the coupled $\rho$-distributed vertex matching cost. -/
theorem identDistrib_densityCoupled_matchingCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {n : ℕ} (v : Fin n) :
    IdentDistrib (fun u ↦ matchingCost (densityCoupledWeights ρ u) v)
      (fun ω ↦ matchingCost ω v)
      (quantileCouplingMeasure n) (bipartiteCostMeasure (costMeasure ρ) n) :=
  identDistrib_of_comp_hasLaw (measurable_densityCoupledWeights ρ n)
    (hasLaw_densityCoupledWeights hρ n) (measurable_matchingCost v)

/-- Almost surely under `quantileCouplingMeasure n`, every uniform edge variable $U(e)$ lies in
$(0, 1)$. -/
theorem ae_mem_Ioo_quantileCouplingMeasure (n : ℕ) :
    ∀ᵐ u ∂quantileCouplingMeasure n, ∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1 := by
  rw [quantileCouplingMeasure_def, ae_all_iff]
  intro e
  exact (measurePreserving_eval (fun _ ↦ uniformIooMeasure) e).quasiMeasurePreserving.ae
    (by rw [uniformIooMeasure_def]; exact ae_restrict_mem measurableSet_Ioo)

private lemma hasProbAndNoAtoms_coupling {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hd : 0 < d) :
    (IsProbabilityMeasure (costMeasure ρ) ∧ NullSingletonClass (costMeasure ρ)) ∧
      (IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) ∧
        NullSingletonClass (TauCeti.Probability.weibullMeasure d 1)) :=
  ⟨⟨isProbabilityMeasure_costMeasure hρ, nullSingletonClass_costMeasure ρ⟩,
   ⟨TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos,
    nullSingletonClass_weibullMeasure d 1⟩⟩

/-- Order preservation of the quantile coupling: whenever all uniform edge variables lie in
$(0, 1)$, the greedy matchings for `densityCoupledWeights ρ u` and `weibullCoupledWeights d u`
select the exact same ordered list of edges. -/
theorem greedyEdgeList_densityCoupled_eq_weibullCoupled {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d : ℝ} (hd : 0 < d) {n : ℕ} {u : Fin n × Fin n → ℝ}
    (hu : ∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1) :
    greedyEdgeList (densityCoupledWeights ρ u) = greedyEdgeList (weibullCoupledWeights d u) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hasProbAndNoAtoms_coupling hρ hd
  rw [show densityCoupledWeights ρ u = (costMeasure ρ).quantile ∘ u from
      funext fun e ↦ densityCoupledWeights_apply ρ u e,
    greedyEdgeList_comp_of_strictMonoOn (Measure.strictMonoOn_quantile_of_noAtoms (costMeasure ρ))
      hu,
    show weibullCoupledWeights d u = (TauCeti.Probability.weibullMeasure d 1).quantile ∘ u from
      funext fun e ↦ weibullCoupledWeights_apply d u e,
    greedyEdgeList_comp_of_strictMonoOn
      (Measure.strictMonoOn_quantile_of_noAtoms (TauCeti.Probability.weibullMeasure d 1)) hu]

/-- Pointwise quantile representation for matched edges when all $U(e) \in (0, 1)$: for
$1 \le k \le n$, `weibullCoupledSortedCost d k u` and `densityCoupledSortedCost ρ k u` are the
Weibull and $\rho$ quantiles evaluated at the same uniform value `sortedMatchedCost u k ∈ (0, 1)`.
-/
theorem coupledSortedCost_eq_quantile {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hd : 0 < d) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {u : Fin n × Fin n → ℝ}
    (hu : ∀ e : Fin n × Fin n, u e ∈ Ioo (0 : ℝ) 1) :
    sortedMatchedCost u k ∈ Ioo (0 : ℝ) 1 ∧
      weibullCoupledSortedCost d k u =
        (TauCeti.Probability.weibullMeasure d 1).quantile (sortedMatchedCost u k) ∧
      densityCoupledSortedCost ρ k u =
        (costMeasure ρ).quantile (sortedMatchedCost u k) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hasProbAndNoAtoms_coupling hρ hd
  refine ⟨?_, ?_, ?_⟩
  · rw [sortedMatchedCost_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hk1, hkn⟩),
      List.getElem?_eq_getElem (by rw [length_greedyEdgeList]; omega)]
    exact hu _
  · rw [weibullCoupledSortedCost_def, show weibullCoupledWeights d u =
      (TauCeti.Probability.weibullMeasure d 1).quantile ∘ u from
      funext fun e ↦ weibullCoupledWeights_apply d u e]
    exact sortedMatchedCost_comp_of_strictMonoOn
      (Measure.strictMonoOn_quantile_of_noAtoms (TauCeti.Probability.weibullMeasure d 1))
      hu hk1 hkn
  · rw [densityCoupledSortedCost_def, show densityCoupledWeights ρ u =
      (costMeasure ρ).quantile ∘ u from funext fun e ↦ densityCoupledWeights_apply ρ u e]
    exact sortedMatchedCost_comp_of_strictMonoOn
      (Measure.strictMonoOn_quantile_of_noAtoms (costMeasure ρ)) hu hk1 hkn

/-- Pointwise quantile equation: for $t \in (0, 1)$, letting
$u = Q_{\mathrm{Wei}(d)}(t)$ and $v = Q_\rho(t)$, we have $u > 0$, $v > 0$, and
$\int_0^v \rho(x)\,\mathrm{d}x = 1 - e^{-u^d} = t$. -/
theorem quantile_eq_cdf_of_mem_Ioo {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ} (hd : 0 < d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (TauCeti.Probability.weibullMeasure d 1).quantile t ∧
      0 < (costMeasure ρ).quantile t ∧
      ∫ x in (0 : ℝ)..((costMeasure ρ).quantile t), ρ x =
        1 - Real.exp (-(((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ d)) ∧
      1 - Real.exp (-(((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ d)) = t := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hasProbAndNoAtoms_coupling hρ hd
  set u := (TauCeti.Probability.weibullMeasure d 1).quantile t
  set v := (costMeasure ρ).quantile t
  have hcdf_v : cdf (costMeasure ρ) v = t := Measure.cdf_quantile_of_noAtoms _ ht.1 ht.2
  have hu_pos : 0 < u := by
    by_contra! hle
    have h0 := TauCeti.Probability.cdf_weibullMeasure_eq hd one_pos u
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle)] at h0
    linarith [Measure.cdf_quantile_of_noAtoms (TauCeti.Probability.weibullMeasure d 1) ht.1 ht.2,
      ht.1]
  have hv_pos : 0 < v := by
    by_contra! hle; linarith [cdf_costMeasure_of_nonpos hρ hle, hcdf_v, ht.1]
  have hu_eq : 1 - Real.exp (-(u ^ d)) = t := by
    have h1 := TauCeti.Probability.cdf_weibullMeasure_eq hd one_pos u
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hu_pos h), div_one] at h1
    linarith [Measure.cdf_quantile_of_noAtoms (TauCeti.Probability.weibullMeasure d 1) ht.1 ht.2]
  have hv_eq : ∫ x in (0 : ℝ)..v, ρ x = t := by
    rw [← cdf_costMeasure_eq_integral hρ hv_pos.le, hcdf_v]
  exact ⟨hu_pos, hv_pos, hv_eq.trans hu_eq.symm, hu_eq⟩

/-- Almost-sure quantile equation for matched edges: for every $1 \le k \le n$,
a.e.\ under `quantileCouplingMeasure n`, $\widetilde{Y}_k > 0$, $\widehat{Y}_k \ge 0$, and
$\int_0^{\widehat{Y}_k} \rho(x)\,\mathrm{d}x = 1 - e^{-\widetilde{Y}_k^d}$. -/
theorem ae_quantile_equation_sortedCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hd : 0 < d) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ u ∂quantileCouplingMeasure n,
      0 < weibullCoupledSortedCost d k u ∧
        0 ≤ densityCoupledSortedCost ρ k u ∧
        ∫ x in (0 : ℝ)..(densityCoupledSortedCost ρ k u), ρ x =
          1 - Real.exp (-((weibullCoupledSortedCost d k u) ^ d)) := by
  filter_upwards [ae_mem_Ioo_quantileCouplingMeasure n] with u hu
  obtain ⟨ht, hwu, hdu⟩ := coupledSortedCost_eq_quantile hρ hd hk1 hkn hu
  obtain ⟨hu_pos, hv_pos, heq, _⟩ := quantile_eq_cdf_of_mem_Ioo hρ hd ht
  rw [hwu, hdu]; exact ⟨hu_pos, hv_pos.le, heq⟩

/-- Almost-sure non-negativity of `weibullCoupledSortedCost d k` for all $n, k \in \mathbb{N}$. -/
theorem ae_nonneg_weibullCoupledSortedCost {d : ℝ} (hd : 0 < d) {n : ℕ} (k : ℕ) :
    ∀ᵐ u ∂quantileCouplingMeasure n, 0 ≤ weibullCoupledSortedCost d k u := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · filter_upwards [ae_mem_Ioo_quantileCouplingMeasure n] with u hu
    have hρw := isNonnegProbDensity_weibullPDFReal hd one_pos
    obtain ⟨ht, hwu, _⟩ := coupledSortedCost_eq_quantile hρw hd hk.1 hk.2 hu
    obtain ⟨hu_pos, _, _, _⟩ := quantile_eq_cdf_of_mem_Ioo hρw hd ht
    rw [hwu]; exact hu_pos.le
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [weibullCoupledSortedCost_def, sortedMatchedCost_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]

/-- Almost-sure non-negativity of `densityCoupledSortedCost ρ k` for all $n, k \in \mathbb{N}$. -/
theorem ae_nonneg_densityCoupledSortedCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {n : ℕ}
    (k : ℕ) : ∀ᵐ u ∂quantileCouplingMeasure n, 0 ≤ densityCoupledSortedCost ρ k u := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · filter_upwards [ae_quantile_equation_sortedCost hρ one_pos hk.1 hk.2] with u hu
    exact hu.2.1
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [densityCoupledSortedCost_def, sortedMatchedCost_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]

/-! ### Section 3: Near-Zero Quantile Comparison Bounds (`\label{sqt}`–`\label{coup}`) -/

/-- Under `HasCdfRate ρ d ζ`, `cdfRatioErr ρ d v ≤ C * v ^ ζ` near $0^+$. -/
theorem cdfRatioErr_le_of_hasCdfRate {ρ : ℝ → ℝ} {d ζ : ℝ} (hcdf : HasCdfRate ρ d ζ) :
    ∃ C > 0, ∀ᶠ v in 𝓝[>] (0 : ℝ), cdfRatioErr ρ d v ≤ C * v ^ ζ := by
  obtain ⟨C, hC⟩ := (hasCdfRate_iff.mp hcdf).bound
  refine ⟨max C 1, by positivity, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with v hv (hv_pos : 0 < v)
  rw [cdfRatioErr_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hv_pos h)]
  have hvd : 0 < v ^ d := Real.rpow_pos_of_pos hv_pos d
  have hvζ : 0 < v ^ ζ := Real.rpow_pos_of_pos hv_pos ζ
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hv_pos (d + ζ)), Real.rpow_add hv_pos] at hv
  rw [div_le_iff₀ hvd]
  calc |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| ≤ C * (v ^ d * v ^ ζ) := hv
    _ ≤ max C 1 * (v ^ d * v ^ ζ) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (mul_pos hvd hvζ).le
    _ = max C 1 * v ^ ζ * v ^ d := by ring

/-- Under `0 < ζ` and `HasCdfRate ρ d ζ`, `cdfRatioErr ρ d v → 0` as $v \to 0^+$. -/
theorem tendsto_cdfRatioErr_of_hasCdfRate {ρ : ℝ → ℝ} {d ζ : ℝ} (hζ : 0 < ζ)
    (hcdf : HasCdfRate ρ d ζ) : Tendsto (cdfRatioErr ρ d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := cdfRatioErr_le_of_hasCdfRate hcdf
  have hpow : Tendsto (fun v : ℝ ↦ C * v ^ ζ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun v : ℝ ↦ C * v ^ ζ) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ ζ)) :=
      ((Real.continuousAt_rpow_const (0 : ℝ) ζ (Or.inr hζ.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C
    simpa [Real.zero_rpow hζ.ne'] using hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Filter.Eventually.of_forall (cdfRatioErr_nonneg ρ d)) hC

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  refine ⟨?_, by linarith [Real.add_one_le_exp (-x)]⟩
  let h : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt h (t + Real.exp (-t) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by push_cast; ring)
    exact (h1.sub (by simpa using (hasDerivAt_id t).neg.exp)).congr_deriv (by ring)
  have hmono : MonotoneOn h (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono le_rfl hx hx
  simp only [h, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero,
    Real.exp_zero, sub_self] at h0
  linarith

private lemma rpow_between_mul {u c α : ℝ} (hu : 0 < u) (hlo : (1 / 2 : ℝ) * u ≤ c)
    (hhi : c ≤ 2 * u) :
    min ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) * u ^ α ≤ c ^ α ∧
      c ^ α ≤ max ((1 / 2 : ℝ) ^ α) ((2 : ℝ) ^ α) * u ^ α := by
  have hc_pos : 0 < c := by linarith
  by_cases hα : 0 ≤ α
  · refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hu.le α)) ?_,
        le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le α))⟩
    · rw [← Real.mul_rpow (by norm_num) hu.le]; exact Real.rpow_le_rpow (by positivity) hlo hα
    · rw [← Real.mul_rpow (by norm_num) hu.le]; exact Real.rpow_le_rpow hc_pos.le hhi hα
  · have hα_le : α ≤ 0 := le_of_not_ge hα
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hu.le α)) ?_,
        le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le α))⟩
    · rw [← Real.mul_rpow (by norm_num) hu.le]; exact Real.rpow_le_rpow_of_nonpos hc_pos hhi hα_le
    · rw [← Real.mul_rpow (by norm_num) hu.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα_le

/-- Mean-value theorem power difference sandwich for positive reals within a factor of $2$. -/
theorem mvt_rpow_bounds {u v α : ℝ} (hα : 0 < α) (hu : 0 < u)
    (hlo : (1 / 2 : ℝ) * u ≤ v) (hhi : v ≤ 2 * u) :
    α * min ((1 / 2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1)) * u ^ (α - 1) * |u - v| ≤
        |u ^ α - v ^ α| ∧
      |u ^ α - v ^ α| ≤
        α * max ((1 / 2 : ℝ) ^ (α - 1)) ((2 : ℝ) ^ (α - 1)) * u ^ (α - 1) * |u - v| := by
  have hv : 0 < v := by linarith
  rcases eq_or_ne u v with rfl | hne
  · simp
  · set a := min u v; set b := max u v
    have hab : a < b := min_lt_max.mpr hne
    have ha_pos : 0 < a := by linarith [le_min (by linarith : (1 / 2 : ℝ) * u ≤ u) hlo]
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ α) (Icc a b) := fun x hx ↦
      (Real.continuousAt_rpow_const x α (Or.inl (by linarith [hx.1]))).continuousWithinAt
    have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := fun x hx ↦
      by simpa using (hasDerivAt_id x).rpow_const (Or.inl (by linarith [hx.1] : 0 < x).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α) _ hab hcont hderiv
    have hdiff : b ^ α - a ^ α = α * c ^ (α - 1) * (b - a) := by
      have := (div_eq_iff (sub_pos.mpr hab).ne').mp hslope.symm; linarith
    have habs_uv : |u - v| = b - a := by
      rcases le_total u v with h | h <;> simp [a, b, h, abs_of_nonpos, abs_of_nonneg, sub_nonneg]
    have habs_pow : |u ^ α - v ^ α| = b ^ α - a ^ α := by
      rcases le_total u v with h | h
      · simp [a, b, min_eq_left h, max_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hu.le h hα.le))]
      · simp [a, b, min_eq_right h, max_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv.le h hα.le))]
    have hcb := rpow_between_mul (α := α - 1) hu
      (le_trans (le_min (by linarith) hlo) hc.1.le) (le_trans hc.2.le (max_le (by linarith) hhi))
    rw [habs_pow, hdiff, habs_uv]
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab.le
    exact ⟨by rw [mul_assoc α _ (u ^ (α - 1))]; gcongr; exact hcb.1,
      by rw [mul_assoc α _ (u ^ (α - 1))]; gcongr; exact hcb.2⟩

/-- Near-zero quantile comparison bounds:
under `IsNonnegProbDensity ρ`, `0 < d`, and `cdfRatioErr ρ d v → 0` as $v \to 0^+$, there exist
$u_0 > 0$ and $C > 0$ such that for every $t \in (0, 1)$ with $u = Q_{\mathrm{Wei}(d)}(t) \le u_0$
and $v = Q_\rho(t)$, $\frac{1}{2} u \le v \le 2 u$ and $|u - v| \le C u (u^d + h_\rho(v))$. -/
theorem quantile_costMeasure_eventually_bounds_of_tendsto_cdfRatioErr
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ} (hd : 0 < d)
    (htend : Tendsto (cdfRatioErr ρ d) (𝓝[>] 0) (𝓝 0)) :
    ∃ u₀ > 0, ∃ C > 0, ∀ t ∈ Ioo (0 : ℝ) 1,
      (TauCeti.Probability.weibullMeasure d 1).quantile t ≤ u₀ →
        0 < (TauCeti.Probability.weibullMeasure d 1).quantile t ∧
        0 < (costMeasure ρ).quantile t ∧
        (1 / 2 : ℝ) * (TauCeti.Probability.weibullMeasure d 1).quantile t ≤
          (costMeasure ρ).quantile t ∧
        (costMeasure ρ).quantile t ≤
          2 * (TauCeti.Probability.weibullMeasure d 1).quantile t ∧
        |(TauCeti.Probability.weibullMeasure d 1).quantile t - (costMeasure ρ).quantile t| ≤
          C * (TauCeti.Probability.weibullMeasure d 1).quantile t *
            (((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ d +
              cdfRatioErr ρ d ((costMeasure ρ).quantile t)) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (1 - ε) / (1 + ε)) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun ε : ℝ ↦ (1 - ε) / (1 + ε)) 0 from
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (by norm_num)).tendsto
  have h2 : Tendsto (fun ε : ℝ ↦ (1 - ε)⁻¹) (𝓝 0) (𝓝 1) := by
    simpa using (show ContinuousAt (fun ε : ℝ ↦ (1 - ε)⁻¹) 0 from
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).tendsto
  have hev_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε < 1 / 2 ∧ (1 / 2 : ℝ) ^ d < (1 - ε) / (1 + ε) ∧ (1 - ε)⁻¹ < (2 : ℝ) ^ d :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num))).and
      (((h1.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds (Real.rpow_lt_one (by norm_num) (by norm_num) hd))).and
       ((h2.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (Real.one_lt_rpow (by norm_num) hd))))
  obtain ⟨ε₀, ⟨hε₀_half, hε₀_lo, hε₀_hi⟩, hε₀_pos⟩ := (hev_ε.and self_mem_nhdsWithin).exists
  have herr := (Metric.tendsto_nhds.mp htend) ε₀ hε₀_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at herr
  obtain ⟨δ, hδ_pos, hδ⟩ := herr
  let c₀ : ℝ := min ε₀ (cdf (costMeasure ρ) (δ / 2))
  have hc₀_pos : 0 < c₀ :=
    lt_min hε₀_pos (cdf_costMeasure_pos_of_tendsto_cdfRatioErr hρ htend (half_pos hδ_pos))
  let m_d : ℝ := d * min ((1 / 2 : ℝ) ^ (d - 1)) ((2 : ℝ) ^ (d - 1))
  have hm_d_pos : 0 < m_d := mul_pos hd (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _))
  let C : ℝ := (1 / 2 + (2 : ℝ) ^ d) / m_d
  refine ⟨c₀ ^ (1 / d), Real.rpow_pos_of_pos hc₀_pos _, C, by positivity, fun t ht hu_le ↦ ?_⟩
  set u := (TauCeti.Probability.weibullMeasure d 1).quantile t
  set v := (costMeasure ρ).quantile t
  obtain ⟨hu_pos, hv_pos, hint_eq, ht_eq⟩ := quantile_eq_cdf_of_mem_Ioo hρ hd ht
  have hud_le : u ^ d ≤ c₀ := by
    calc u ^ d ≤ (c₀ ^ (1 / d)) ^ d := Real.rpow_le_rpow hu_pos.le hu_le hd.le
      _ = c₀ := by rw [← Real.rpow_mul hc₀_pos.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  have hv_le_δ : v ≤ δ / 2 := (Measure.quantile_le_iff (costMeasure ρ) ht.1 ht.2).mpr
    (ht_eq.symm.trans_le ((one_sub_exp_neg_bounds (Real.rpow_nonneg hu_pos.le d)).2.trans
      (le_trans hud_le (min_le_right _ _))))
  have hv_err : cdfRatioErr ρ d v ≤ ε₀ := by
    have hlt := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos]; linarith) hv_pos
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (cdfRatioErr_nonneg ρ d v)] at hlt |> le_of_lt
  have hvd_pos : 0 < v ^ d := Real.rpow_pos_of_pos hv_pos d
  have hud_pos : 0 < u ^ d := Real.rpow_pos_of_pos hu_pos d
  have hv_abs : |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| = v ^ d * cdfRatioErr ρ d v := by
    rw [cdfRatioErr_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hv_pos h),
      mul_div_cancel₀ _ hvd_pos.ne']
  have hv_sandwich : (1 - ε₀) * v ^ d ≤ ∫ x in (0 : ℝ)..v, ρ x ∧
      ∫ x in (0 : ℝ)..v, ρ x ≤ (1 + ε₀) * v ^ d :=
    let ⟨hL, hR⟩ := abs_le.mp (show |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| ≤ ε₀ * v ^ d by
      rw [hv_abs]; nlinarith)
    ⟨by linarith, by linarith⟩
  have hu_sandwich : (1 - ε₀) * u ^ d ≤ 1 - Real.exp (-(u ^ d)) ∧
      1 - Real.exp (-(u ^ d)) ≤ u ^ d :=
    have hud_ε : u ^ d ≤ ε₀ := le_trans hud_le (min_le_left _ _)
    ⟨by nlinarith [(one_sub_exp_neg_bounds hud_pos.le).1], (one_sub_exp_neg_bounds hud_pos.le).2⟩
  have hlo_d : (1 / 2 : ℝ) ^ d * u ^ d ≤ v ^ d := by
    have hdiv : (1 - ε₀) / (1 + ε₀) * u ^ d ≤ v ^ d := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + ε₀)]; linarith
    nlinarith
  have hhi_d : v ^ d ≤ (2 : ℝ) ^ d * u ^ d := by
    have hdiv : v ^ d ≤ (1 - ε₀)⁻¹ * u ^ d := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < 1 - ε₀)]; linarith
    nlinarith
  have inv_d : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ d ≤ y ^ d → x ≤ y := fun hx hy hxy ↦ by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx d) hxy (one_div_pos.mpr hd).le
    rwa [← Real.rpow_mul hx, mul_one_div_cancel hd.ne', Real.rpow_one,
      ← Real.rpow_mul hy, mul_one_div_cancel hd.ne', Real.rpow_one] at hpow
  have hlo : (1 / 2 : ℝ) * u ≤ v := inv_d (by positivity) hv_pos.le
    (by rw [Real.mul_rpow (by norm_num) hu_pos.le]; exact hlo_d)
  have hhi : v ≤ 2 * u := inv_d hv_pos.le (by positivity)
    (by rw [Real.mul_rpow (by norm_num) hu_pos.le]; exact hhi_d)
  refine ⟨hu_pos, hv_pos, hlo, hhi, ?_⟩
  have hpow_diff : |u ^ d - v ^ d| ≤
      (1 / 2 + (2 : ℝ) ^ d) * u ^ d * (u ^ d + cdfRatioErr ρ d v) := by
    have htri := abs_add_le (u ^ d - (1 - Real.exp (-(u ^ d)))) ((∫ x in (0 : ℝ)..v, ρ x) - v ^ d)
    rw [show u ^ d - (1 - Real.exp (-(u ^ d))) + ((∫ x in (0 : ℝ)..v, ρ x) - v ^ d) =
      u ^ d - v ^ d by linarith] at htri
    have hexp_err : |u ^ d - (1 - Real.exp (-(u ^ d)))| ≤ (1 / 2 : ℝ) * u ^ d * u ^ d := by
      rw [abs_of_nonneg (by linarith [hu_sandwich.2])]
      nlinarith [(one_sub_exp_neg_bounds hud_pos.le).1]
    have hcdf_err : |(∫ x in (0 : ℝ)..v, ρ x) - v ^ d| ≤
        (2 : ℝ) ^ d * u ^ d * cdfRatioErr ρ d v := by
      rw [hv_abs]; exact mul_le_mul_of_nonneg_right hhi_d (cdfRatioErr_nonneg ρ d v)
    have herr_nn := cdfRatioErr_nonneg ρ d v; have h2d_nn : 0 ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  refine le_of_mul_le_mul_right ?_ (mul_pos hm_d_pos (Real.rpow_pos_of_pos hu_pos (d - 1)))
  calc |u - v| * (m_d * u ^ (d - 1))
      = m_d * u ^ (d - 1) * |u - v| := by ring
    _ ≤ (1 / 2 + (2 : ℝ) ^ d) * u ^ d * (u ^ d + cdfRatioErr ρ d v) :=
        (mvt_rpow_bounds hd hu_pos hlo hhi).1.trans hpow_diff
    _ = C * u * (u ^ d + cdfRatioErr ρ d v) * (m_d * u ^ (d - 1)) := by
        have hud_eq : u ^ d = u ^ (d - 1) * u := by
          conv_lhs => rw [show d = (d - 1) + 1 by ring, Real.rpow_add_one hu_pos.ne']
        dsimp [C]; rw [hud_eq]; field_simp [hm_d_pos.ne']

/-- Near-zero quantile comparison bounds:
under `IsNonnegProbDensity ρ` and `HasPseudoDim ρ d`, there exist $u_0 > 0$ and $C > 0$ such that
for every $t \in (0, 1)$ with $u = Q_{\mathrm{Wei}(d)}(t) \le u_0$ and $v = Q_\rho(t)$,
$\frac{1}{2} u \le v \le 2 u$ and $|u - v| \le C u (u^d + h_\rho(v))$. -/
theorem quantile_costMeasure_eventually_bounds {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ}
    (hpd : HasPseudoDim ρ d) :
    ∃ u₀ > 0, ∃ C > 0, ∀ t ∈ Ioo (0 : ℝ) 1,
      (TauCeti.Probability.weibullMeasure d 1).quantile t ≤ u₀ →
        0 < (TauCeti.Probability.weibullMeasure d 1).quantile t ∧
        0 < (costMeasure ρ).quantile t ∧
        (1 / 2 : ℝ) * (TauCeti.Probability.weibullMeasure d 1).quantile t ≤
          (costMeasure ρ).quantile t ∧
        (costMeasure ρ).quantile t ≤
          2 * (TauCeti.Probability.weibullMeasure d 1).quantile t ∧
        |(TauCeti.Probability.weibullMeasure d 1).quantile t - (costMeasure ρ).quantile t| ≤
          C * (TauCeti.Probability.weibullMeasure d 1).quantile t *
            (((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ d +
              cdfRatioErr ρ d ((costMeasure ρ).quantile t)) :=
  quantile_costMeasure_eventually_bounds_of_tendsto_cdfRatioErr hρ (hasPseudoDim_iff.mp hpd).1
    (tendsto_cdfRatioErr_of_hasPseudoDim hρ hpd)

/-- Near-zero $p$-th power quantile difference bound (lines 1581–1583): for every $p > 0$,
$|u^p - v^p| \le C_p u^p (u^d + h_\rho(v))$ whenever $u = Q_{\mathrm{Wei}(d)}(t) \le u_0$. -/
theorem quantile_costMeasure_rpow_diff_bound {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d p : ℝ}
    (hpd : HasPseudoDim ρ d) (hp : 0 < p) :
    ∃ u₀ > 0, ∃ C > 0, ∀ t ∈ Ioo (0 : ℝ) 1,
      (TauCeti.Probability.weibullMeasure d 1).quantile t ≤ u₀ →
        |((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ p -
          ((costMeasure ρ).quantile t) ^ p| ≤
          C * ((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ p *
            (((TauCeti.Probability.weibullMeasure d 1).quantile t) ^ d +
              cdfRatioErr ρ d ((costMeasure ρ).quantile t)) := by
  obtain ⟨u₀, hu₀, C₀, hC₀, hbounds⟩ := quantile_costMeasure_eventually_bounds hρ hpd
  let M_p : ℝ := p * max ((1 / 2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p - 1))
  have hM_p_pos : 0 < M_p :=
    mul_pos hp (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _))
  refine ⟨u₀, hu₀, M_p * C₀, mul_pos hM_p_pos hC₀, fun t ht hu_le ↦ ?_⟩
  obtain ⟨hu_pos, _, hlo, hhi, hdiff⟩ := hbounds t ht hu_le
  set u := (TauCeti.Probability.weibullMeasure d 1).quantile t
  set v := (costMeasure ρ).quantile t
  calc |u ^ p - v ^ p|
      ≤ M_p * u ^ (p - 1) * |u - v| := (mvt_rpow_bounds hp hu_pos hlo hhi).2
    _ ≤ M_p * u ^ (p - 1) * (C₀ * u * (u ^ d + cdfRatioErr ρ d v)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = (M_p * C₀) * (u ^ (p - 1) * u) * (u ^ d + cdfRatioErr ρ d v) := by ring
    _ = (M_p * C₀) * u ^ p * (u ^ d + cdfRatioErr ρ d v) := by
        rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]

end Papers.arxiv_2510_22701
