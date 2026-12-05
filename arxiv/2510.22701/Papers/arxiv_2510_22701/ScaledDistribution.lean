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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.GeneralTypicalCost
public import Papers.arxiv_2510_22701.InfExpSpace
public import Papers.arxiv_2510_22701.QuantileCoupling
public import Papers.arxiv_2510_22701.WeibullNonGaussian
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Basic
import Papers.arxiv_2510_22701.BenchmarkDensities
import Papers.arxiv_2510_22701.GeneralDistribution
import Papers.arxiv_2510_22701.StableMatching
import Papers.arxiv_2510_22701.WeibullCritVariance
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullLimitTheorems

/-!
# Changing the Scale Parameter for General Edge-Cost Distributions

Exact scale-reduction transfer of Theorems 1.1, 1.2, and 1.3 from unit scale ($a = 1$) to
arbitrary positive scale parameter $a > 0$ under
condition `\label{pd1}` ($\lim_{x \to 0^+} \rho(x) / (d x^{d-1}) = a > 0$) and the scaled CDF rate
condition (`HasScaledCdfRate`), together with the scaled Weibull$(d, a^{-1/d})$ extensions of
Theorems 1.4 (`\label{Tng}`, $1 < d < 2$) and 1.5 (`\label{Tclt3}`, $d = 2$), proved under
standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `rescaledDensity`, `isNonnegProbDensity_rescaledDensity`, `costMeasure_rescaledDensity_eq_map`,
  `bipartiteCostMeasure_rescaledDensity_eq_map`, `hasPseudoDim_rescaledDensity`,
  `hasCdfRate_rescaledDensity`, `integrable_rpow_costMeasure_rescaledDensity`: exact pushforward
  rescaling $\tilde{\rho}(y) = a^{-1/d} \rho(a^{-1/d} y)$ reducing $a > 0$ to $a = 1$.
* `matchingCost_smul`, `sortedMatchedCost_smul`, `totalMatchingCost_smul`, `quantile_map_mul`,
  `ae_coupledTypicalDensity_rescaledDensity`: positive-scaling invariance of greedy matchings and
  quantile coupling.
* `tendstoInDistribution_density_matchingCost_of_hasScaledPseudoDim`,
  `tendstoInDistribution_density_matchingCost_typicalLimitMeasure_of_hasScaledPseudoDim`,
  `tendsto_Lp_density_coupled_of_hasScaledPseudoDim`,
  `tendsto_rpow_density_matchingCost_of_hasScaledPseudoDim`: scaled Theorem 1.1.
* `tendsto_integral_totalMatchingCost_density_of_hasScaledPseudoDim`,
  `tendstoInProb_totalMatchingCost_density_of_hasScaledPseudoDim`: scaled Theorem 1.2.
* `tendsto_variance_totalMatchingCost_density_div_of_hasScaledCdfRate`,
  `tendstoInDistribution_totalMatchingCost_density_of_hasScaledCdfRate`,
  `tendstoInDistribution_totalMatchingCost_density_gaussianReal_of_hasScaledCdfRate`:
  scaled Theorem 1.3.
* `memLp_two_scaledXiLimit`, `not_isGaussian_scaledXiLimit`,
  `not_hasStableDistribution_scaledXiLimit`,
  `tendsto_variance_totalMatchingCost_scaledWeibull_lt_two`,
  `tendsto_variance_totalMatchingCost_scaledWeibullPDF_lt_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibull_lt_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_lt_two`,
  `totalMatchingCost_nonGaussian_fluctuations_scaledWeibull`,
  `totalMatchingCost_nonGaussian_fluctuations_scaledWeibullPDF`: scaled Theorem 1.4
  (`Weibull(d, a^{-1/d})`, $1 < d < 2$).
* `tendsto_variance_totalMatchingCost_scaledWeibull_div_two`,
  `tendsto_variance_totalMatchingCost_scaledWeibullPDF_div_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibull_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibull_gaussianReal_two`,
  `tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_gaussianReal_two`,
  `totalMatchingCost_critical_gaussian_fluctuations_scaledWeibull`,
  `totalMatchingCost_critical_gaussian_fluctuations_scaledWeibullPDF`: scaled Theorem 1.5
  (`Weibull(2, a^{-1/2})`, $d = 2$).

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Subsection 1.2 ("Changing the scale parameter", lines 425–468).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Exact Scale Reduction `rescaledDensity` -/

/-- Rescaled probability density $\tilde{\rho}(y) = a^{-1/d} \rho(a^{-1/d} y)$ representing the law
of $a^{1/d} X$ when $X$ has density $\rho$, reducing scale parameter $a > 0$ to $a = 1$. -/
noncomputable def rescaledDensity (ρ : ℝ → ℝ) (d a : ℝ) (y : ℝ) : ℝ :=
  a ^ (-(1 / d)) * ρ (a ^ (-(1 / d)) * y)

theorem rescaledDensity_def (ρ : ℝ → ℝ) (d a : ℝ) :
    rescaledDensity ρ d a = fun y ↦ a ^ (-(1 / d)) * ρ (a ^ (-(1 / d)) * y) := by rfl

@[simp]
theorem rescaledDensity_apply (ρ : ℝ → ℝ) (d a y : ℝ) :
    rescaledDensity ρ d a y = a ^ (-(1 / d)) * ρ (a ^ (-(1 / d)) * y) := by rfl

private lemma tendsto_mul_left_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ ↦ k * x) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : Continuous (fun x : ℝ ↦ k * x) := continuous_const.mul continuous_id
      simpa [mul_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hx ↦ mul_pos hk hx)

/-- If $\rho$ is a non-negative probability density on $[0, \infty)$ and $a > 0$, then
`rescaledDensity ρ d a` is also a non-negative probability density on $[0, \infty)$. -/
theorem isNonnegProbDensity_rescaledDensity {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d a : ℝ}
    (ha : 0 < a) : IsNonnegProbDensity (rescaledDensity ρ d a) := by
  rcases isNonnegProbDensity_iff.mp hρ with ⟨hmeas, hnn, hneg, hint, hint1⟩
  let k : ℝ := a ^ (-(1 / d))
  have hk : 0 < k := Real.rpow_pos_of_pos ha _
  rw [isNonnegProbDensity_iff]
  refine ⟨measurable_const.mul (hmeas.comp (measurable_const.mul measurable_id)),
    fun y ↦ mul_nonneg hk.le (hnn _),
    fun y hy ↦ by rw [rescaledDensity_apply, hneg _ (mul_neg_of_pos_of_neg hk hy), mul_zero],
    (hint.comp_mul_left' hk.ne').const_mul k, ?_⟩
  rw [show (fun y ↦ rescaledDensity ρ d a y) = fun y ↦ k * ρ (k * y) from rfl,
    integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hk), hint1, mul_one, mul_inv_cancel₀ hk.ne']

/-- The edge-cost measure of `rescaledDensity ρ d a` is the pushforward of `costMeasure ρ` by
multiplication by $a^{1/d}$. -/
theorem costMeasure_rescaledDensity_eq_map {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d a : ℝ}
    (ha : 0 < a) :
    costMeasure (rescaledDensity ρ d a) = (costMeasure ρ).map (fun x : ℝ ↦ a ^ (1 / d) * x) := by
  have hρ' := isNonnegProbDensity_rescaledDensity (d := d) hρ ha
  rcases isNonnegProbDensity_iff.mp hρ with ⟨_, hnn, _, hint, _⟩
  rcases isNonnegProbDensity_iff.mp hρ' with ⟨_, hnn', _, hint', _⟩
  let c : ℝ := a ^ (1 / d)
  let k : ℝ := a ^ (-(1 / d))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hk : 0 < k := Real.rpow_pos_of_pos ha _
  have hck : c * k = 1 := by
    dsimp [c, k]; rw [Real.rpow_neg ha.le, mul_inv_cancel₀ hc.ne']
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  ext s hs
  have hs_pre : MeasurableSet ((fun x : ℝ ↦ c * x) ⁻¹' s) := hs.preimage hm
  rw [Measure.map_apply hm hs, costMeasure_def, costMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs_pre,
    ← ofReal_integral_eq_lintegral_ofReal hint'.integrableOn (Filter.Eventually.of_forall hnn'),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (Filter.Eventually.of_forall hnn)]
  congr 1
  rw [← integral_indicator hs, ← integral_indicator hs_pre]
  have hind : s.indicator (rescaledDensity ρ d a) =
      fun y ↦ k * ((fun x : ℝ ↦ c * x) ⁻¹' s).indicator ρ (k * y) := by
    ext y
    by_cases hy : y ∈ s
    · have hmem : k * y ∈ (fun x : ℝ ↦ c * x) ⁻¹' s := by
        change c * (k * y) ∈ s; rwa [← mul_assoc, hck, one_mul]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem, rescaledDensity_apply]
    · have hmem : k * y ∉ (fun x : ℝ ↦ c * x) ⁻¹' s := by
        change c * (k * y) ∉ s; rwa [← mul_assoc, hck, one_mul]
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem, mul_zero]
  rw [hind, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hk), ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

/-- The i.i.d.\ bipartite edge-cost measure for `rescaledDensity ρ d a` is the pushforward of
`bipartiteCostMeasure (costMeasure ρ) n` by pointwise scaling by $a^{1/d}$. -/
theorem bipartiteCostMeasure_rescaledDensity_eq_map {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d a : ℝ} (ha : 0 < a) (n : ℕ) :
    bipartiteCostMeasure (costMeasure (rescaledDensity ρ d a)) n =
      (bipartiteCostMeasure (costMeasure ρ) n).map (fun ω e ↦ a ^ (1 / d) * ω e) := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  rw [bipartiteCostMeasure_def, bipartiteCostMeasure_def, costMeasure_rescaledDensity_eq_map hρ ha]
  exact (Measure.pi_map_pi (fun _ : Fin n × Fin n ↦
    (measurable_const.mul measurable_id).aemeasurable)).symm

/-- Scale reduction for condition `\label{pd1}`: `HasScaledPseudoDim ρ d a` implies
`HasPseudoDim (rescaledDensity ρ d a) d`. -/
theorem hasPseudoDim_rescaledDensity {ρ : ℝ → ℝ} {d a : ℝ} (hspd : HasScaledPseudoDim ρ d a) :
    HasPseudoDim (rescaledDensity ρ d a) d := by
  rcases hasScaledPseudoDim_iff.mp hspd with ⟨hd, ha, htend⟩
  rw [hasPseudoDim_iff]; refine ⟨hd, ?_⟩
  let k : ℝ := a ^ (-(1 / d))
  have hk : 0 < k := Real.rpow_pos_of_pos ha _
  have hkd : k ^ d = a⁻¹ := by
    dsimp [k]; rw [← Real.rpow_mul ha.le, show -(1 / d) * d = -1 by field_simp [hd.ne'],
      Real.rpow_neg_one]
  have hlim : Tendsto (fun y : ℝ ↦ a⁻¹ * (ρ (k * y) / (d * (k * y) ^ (d - 1)))) (𝓝[>] 0) (𝓝 1) := by
    simpa [inv_mul_cancel₀ ha.ne'] using
      (htend.comp (tendsto_mul_left_nhdsGT_zero hk)).const_mul a⁻¹
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hkd1 : k * k ^ (d - 1) = a⁻¹ := by
    rw [← Real.rpow_one_add' hk.le (by linarith : (1 : ℝ) + (d - 1) ≠ 0),
      show (1 : ℝ) + (d - 1) = d by ring, hkd]
  rw [show rescaledDensity ρ d a y = k * ρ (k * y) from rfl, Real.mul_rpow hk.le hy.le, ← hkd1]
  have hden : d * y ^ (d - 1) ≠ 0 := (mul_pos hd (Real.rpow_pos_of_pos hy _)).ne'
  have hk1 : k ^ (d - 1) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  field_simp [hden, hk1]

/-- Scale reduction for the near-zero CDF rate condition (`HasScaledCdfRate`):
if $\int_0^z \rho(x)\,\mathrm{d}x = a z^d + O(z^{d+\zeta})$, then
$\int_0^z \tilde{\rho}(y)\,\mathrm{d}y = z^d + O(z^{d+\zeta})$. -/
theorem hasCdfRate_rescaledDensity {ρ : ℝ → ℝ} {d a ζ : ℝ} (hd : 0 < d) (ha : 0 < a)
    (hcdf : HasScaledCdfRate ρ d a ζ) : HasCdfRate (rescaledDensity ρ d a) d ζ := by
  rw [hasScaledCdfRate_iff] at hcdf
  rw [hasCdfRate_iff]
  let k : ℝ := a ^ (-(1 / d))
  have hk : 0 < k := Real.rpow_pos_of_pos ha _
  have hkd : k ^ d = a⁻¹ := by
    dsimp [k]; rw [← Real.rpow_mul ha.le, show -(1 / d) * d = -1 by field_simp [hd.ne'],
      Real.rpow_neg_one]
  have h1 : (fun z : ℝ ↦ (∫ x in (0 : ℝ)..(k * z), ρ x) - a * (k * z) ^ d) =O[𝓝[>] 0]
      (fun z : ℝ ↦ (k * z) ^ (d + ζ)) := hcdf.comp_tendsto (tendsto_mul_left_nhdsGT_zero hk)
  have h2 : (fun z : ℝ ↦ (k * z) ^ (d + ζ)) =O[𝓝[>] 0] (fun z : ℝ ↦ z ^ (d + ζ)) := by
    refine IsBigO.of_bound (k ^ (d + ζ)) ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [Real.mul_rpow hk.le hz.le, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hk.le _)
      (Real.rpow_nonneg hz.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
  refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hint_eq : ∫ y in (0 : ℝ)..z, rescaledDensity ρ d a y = ∫ x in (0 : ℝ)..(k * z), ρ x := by
    rw [show (fun y ↦ rescaledDensity ρ d a y) = fun y ↦ k * ρ (k * y) from rfl,
      intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_zero]
  rw [hint_eq, Real.mul_rpow hk.le hz.le, ← mul_assoc, hkd, mul_inv_cancel₀ ha.ne', one_mul]

/-- Finite $r$-th moment transfers from `costMeasure ρ` to `costMeasure (rescaledDensity ρ d a)`. -/
theorem integrable_rpow_costMeasure_rescaledDensity {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d a r : ℝ} (ha : 0 < a) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Integrable (fun y : ℝ ↦ |y| ^ r) (costMeasure (rescaledDensity ρ d a)) := by
  let c : ℝ := a ^ (1 / d)
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hmf : Measurable (fun y : ℝ ↦ |y| ^ r) := continuous_abs.measurable.pow_const r
  rw [costMeasure_rescaledDensity_eq_map hρ ha,
    integrable_map_measure hmf.aestronglyMeasurable hm.aemeasurable]
  have hcomp : ((fun y : ℝ ↦ |y| ^ r) ∘ fun x : ℝ ↦ c * x) = fun x : ℝ ↦ c ^ r * |x| ^ r := by
    ext x
    simp only [Function.comp_apply, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [hcomp]
  exact hmom.const_mul (c ^ r)

/-! ### Section 2: Positive Scaling Invariance of Greedy Matchings and Quantiles -/

/-- Positive linear scaling of all edge weights scales every vertex matching cost by the same
positive factor. -/
theorem matchingCost_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (ω : Fin n × Fin n → ℝ) (v : Fin n) :
    matchingCost (fun e ↦ c * ω e) v = c * matchingCost ω v :=
  matchingCost_comp_of_strictMonoOn (g := fun x : ℝ ↦ c * x) (S := Set.univ)
    ((strictMono_mul_left_of_pos hc).strictMonoOn Set.univ) (fun _ ↦ Set.mem_univ _) v

/-- Positive linear scaling of all edge weights scales every sorted matched edge cost by the same
positive factor. -/
theorem sortedMatchedCost_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (ω : Fin n × Fin n → ℝ) (k : ℕ) :
    sortedMatchedCost (fun e ↦ c * ω e) k = c * sortedMatchedCost ω k := by
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · exact sortedMatchedCost_comp_of_strictMonoOn (g := fun x : ℝ ↦ c * x) (S := Set.univ)
      ((strictMono_mul_left_of_pos hc).strictMonoOn Set.univ) (fun _ ↦ Set.mem_univ _) hk.1 hk.2
  · rw [sortedMatchedCost_def, sortedMatchedCost_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hk h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hk h), mul_zero]

/-- Positive linear scaling of all edge weights scales the total matching cost by the same positive
factor. -/
theorem totalMatchingCost_smul {n : ℕ} {c : ℝ} (hc : 0 < c) (ω : Fin n × Fin n → ℝ) :
    totalMatchingCost (fun e ↦ c * ω e) = c * totalMatchingCost ω := by
  rw [totalMatchingCost_def, totalMatchingCost_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ sortedMatchedCost_smul hc ω k

/-- Scaling identity for the quantile function: for any probability measure $\mu$ on $\mathbb{R}$,
$c > 0$, and $t \in (0, 1)$, $Q_{\mu \circ (c \cdot)^{-1}}(t) = c \, Q_\mu(t)$. -/
theorem quantile_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (μ.map (fun x : ℝ ↦ c * x)).quantile t = c * μ.quantile t := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ c * x)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmul_iff : ∀ a b : ℝ, c * a ≤ b ↔ a ≤ c⁻¹ * b := fun a b ↦
    ⟨fun h ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le,
     fun h ↦ by simpa [mul_inv_cancel_left₀ hc.ne'] using
        mul_le_mul_of_nonneg_left h hc.le⟩
  have hcdf : ∀ y : ℝ, cdf (μ.map (fun x : ℝ ↦ c * x)) y = cdf μ (c⁻¹ * y) := fun y ↦ by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    congr 1; ext x; simp only [mem_preimage, mem_Iic, hmul_iff]
  have hle : ∀ y : ℝ, (μ.map (fun x : ℝ ↦ c * x)).quantile t ≤ y ↔ c * μ.quantile t ≤ y :=
    fun y ↦ by
      rw [Measure.quantile_le_iff _ ht.1 ht.2, hcdf y, ← Measure.quantile_le_iff μ ht.1 ht.2,
        hmul_iff]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Almost surely on the coupled typical-cost probability space, rescaling the density by $a^{1/d}$
scales `coupledTypicalDensity` pointwise by $a^{1/d}$. -/
theorem ae_coupledTypicalDensity_rescaledDensity {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∀ᵐ z ∂(uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))),
      coupledTypicalDensity (rescaledDensity ρ d a) n z =
        a ^ (1 / d) * coupledTypicalDensity ρ n z := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  have : IsFiniteMeasure (quantileCouplingMeasure (n + 1)) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  have : SigmaFinite (quantileCouplingMeasure (n + 1)) := inferInstance
  have : SFinite (quantileCouplingMeasure (n + 1)) := inferInstance
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  have hu : ∀ᵐ z ∂(uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))),
      ∀ e : Fin (n + 1) × Fin (n + 1), z.2 e ∈ Ioo (0 : ℝ) 1 :=
    (measurePreserving_snd (μ := uniformIooMeasure)
      (ν := quantileCouplingMeasure (n + 1))).quasiMeasurePreserving.ae
      (ae_mem_Ioo_quantileCouplingMeasure (n + 1))
  filter_upwards [hu] with z hz
  rw [coupledTypicalDensity_apply, coupledTypicalDensity_apply,
    densityCoupledSortedCost_def, densityCoupledSortedCost_def]
  have hw : densityCoupledWeights (rescaledDensity ρ d a) z.2 =
      fun e ↦ a ^ (1 / d) * densityCoupledWeights ρ z.2 e := by
    ext e
    rw [densityCoupledWeights_apply, densityCoupledWeights_apply,
      costMeasure_rescaledDensity_eq_map hρ ha]
    exact quantile_map_mul (costMeasure ρ) hc (hz e)
  rw [hw, sortedMatchedCost_smul hc]

private lemma matchingCost_nonneg {n : ℕ} {ω : Fin n × Fin n → ℝ} (hω : ∀ e, 0 ≤ ω e)
    (v : Fin n) : 0 ≤ matchingCost ω v := by
  rw [matchingCost_def]
  cases (greedyEdgeList ω).find? (fun e ↦ e.1 == v) with
  | none => exact le_rfl
  | some e => exact hω e

private lemma ae_nonneg_bipartiteCostMeasure {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) (n : ℕ) :
    ∀ᵐ ω ∂bipartiteCostMeasure (costMeasure ρ) n, ∀ e : Fin n × Fin n, 0 ≤ ω e := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  rw [bipartiteCostMeasure_def, ae_all_iff]
  exact fun e ↦ (measurePreserving_eval (fun _ : Fin n × Fin n ↦ costMeasure ρ) e
    |>.quasiMeasurePreserving.ae (ae_nonneg_costMeasure hρ))

private lemma measurable_scaleWeights (c : ℝ) (n : ℕ) :
    Measurable (fun (ω : Fin n × Fin n → ℝ) e ↦ c * ω e) :=
  Measurable.of_eval fun e ↦ measurable_const.mul (measurable_pi_apply e)

private lemma rpow_neg_mul_rpow_self {a x : ℝ} (ha : 0 < a) : a ^ (-x) * a ^ x = 1 := by
  rw [Real.rpow_neg ha.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos ha x).ne']

private lemma rpow_mul_rpow_neg_self {a x : ℝ} (ha : 0 < a) : a ^ x * a ^ (-x) = 1 := by
  rw [mul_comm, rpow_neg_mul_rpow_self ha]

private lemma rescaledDensity_scaledPseudoDim_props {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d a r : ℝ} (hspd : HasScaledPseudoDim ρ d a)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    0 < a ∧ IsNonnegProbDensity (rescaledDensity ρ d a) ∧
      HasPseudoDim (rescaledDensity ρ d a) d ∧
      Integrable (fun y : ℝ ↦ |y| ^ r) (costMeasure (rescaledDensity ρ d a)) := by
  have ha : 0 < a := (hasScaledPseudoDim_iff.mp hspd).2.1
  exact ⟨ha, isNonnegProbDensity_rescaledDensity (d := d) hρ ha,
    hasPseudoDim_rescaledDensity hspd,
    integrable_rpow_costMeasure_rescaledDensity (d := d) hρ ha hmom⟩

private lemma identDistrib_totalMatchingCost_rescaledDensity {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a : ℝ} (ha : 0 < a) (n : ℕ) :
    IdentDistrib (totalMatchingCost (n := n))
      (fun ω ↦ a ^ (1 / d) * totalMatchingCost ω)
      (bipartiteCostMeasure (costMeasure (rescaledDensity ρ d a)) n)
      (bipartiteCostMeasure (costMeasure ρ) n) := by
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  refine ⟨measurable_totalMatchingCost.aemeasurable,
    (measurable_const.mul measurable_totalMatchingCost).aemeasurable, ?_⟩
  rw [bipartiteCostMeasure_rescaledDensity_eq_map hρ ha n,
    Measure.map_map measurable_totalMatchingCost (measurable_scaleWeights _ n)]
  congr 1; ext ω; exact totalMatchingCost_smul hc ω

/-! ### Section 3: Scaled Theorem 1.1 (Typical Matching Cost, `\label{pd1}` + `\label{Ttypg}`) -/

/-- **Scaled Theorem 1.1 (distributional part, `\label{pd1}` + `\label{Ttypg}`)**: under
`IsNonnegProbDensity ρ` and `HasScaledPseudoDim ρ d a` ($d > 0$, $a > 0$), for any vertex sequence
$v_n \in V_{n+1}$ and $W$ satisfying `HasTypicalLimitLaw W P'`,
$(n + 1)^{1/d} c(v_n) \xrightarrow{d} a^{-1/d} W^{1/d}$. -/
theorem tendstoInDistribution_density_matchingCost_of_hasScaledPseudoDim
    {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hW : HasTypicalLimitLaw W P') {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d a : ℝ}
    (hspd : HasScaledPseudoDim ρ d a) (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) (n + 1)) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun ω' ↦ a ^ (-(1 / d)) * (W ω') ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (costMeasure ρ) (n + 1)) P' := by
  intro _
  have ha : 0 < a := (hasScaledPseudoDim_iff.mp hspd).2.1
  have hρ' := isNonnegProbDensity_rescaledDensity (d := d) hρ ha
  have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (costMeasure (rescaledDensity ρ d a)) (n + 1)) := fun _ ↦
    have := isProbabilityMeasure_costMeasure hρ'; inferInstance
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  have hbase := (tendstoInDistribution_density_matchingCost hW hρ'
    (hasPseudoDim_rescaledDensity hspd) v).continuous_comp
    (g := fun x : ℝ ↦ a ^ (-(1 / d)) * x) (continuous_const.mul continuous_id)
  refine ⟨fun n ↦ (measurable_const.mul (measurable_matchingCost (v n))).aemeasurable,
    hbase.aemeasurable_limit, hbase.tendsto.congr fun n ↦ Subtype.ext ?_⟩
  have hm_f : Measurable (fun ω : Fin (n + 1) × Fin (n + 1) → ℝ ↦
      a ^ (-(1 / d)) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))) :=
    measurable_const.mul (measurable_const.mul (measurable_matchingCost (v n)))
  dsimp only [ProbabilityMeasure.coe_mk, Function.comp_def]
  rw [bipartiteCostMeasure_rescaledDensity_eq_map hρ ha (n + 1),
    Measure.map_map hm_f (measurable_scaleWeights _ (n + 1))]
  congr 1; ext ω
  simp only [Function.comp_apply, matchingCost_smul hc]
  calc a ^ (-(1 / d)) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * (a ^ (1 / d) * matchingCost ω (v n)))
      = (a ^ (-(1 / d)) * a ^ (1 / d)) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) := by
        ring
    _ = ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n) := by
        rw [rpow_neg_mul_rpow_self ha, one_mul]

/-- Canonical `typicalLimitMeasure` specialization of
`tendstoInDistribution_density_matchingCost_of_hasScaledPseudoDim`. -/
theorem tendstoInDistribution_density_matchingCost_typicalLimitMeasure_of_hasScaledPseudoDim
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d a : ℝ} (hspd : HasScaledPseudoDim ρ d a)
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) (n + 1)) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun x : ℝ ↦ a ^ (-(1 / d)) * x ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (costMeasure ρ) (n + 1)) typicalLimitMeasure :=
  tendstoInDistribution_density_matchingCost_of_hasScaledPseudoDim hasTypicalLimitLaw_id hρ hspd v

/-- **Scaled Theorem 1.1 (coupled $L^p$ convergence, `\label{pd1}` + `\label{Ttypg}`)**: under
`IsNonnegProbDensity ρ`, `HasScaledPseudoDim ρ d a`, $0 < p < d$, and finite $r$-th moment for
$r > 2dp / (d - p)$, the coupled typical cost converges in $L^p$ to $a^{-1/d} W^{1/d}$. -/
theorem tendsto_Lp_density_coupled_of_hasScaledPseudoDim {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d a r p : ℝ} (hspd : HasScaledPseudoDim ρ d a) (hp : 0 < p) (hpd_lt : p < d)
    (hr : 2 * d * p / (d - p) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦ ∫ z, |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z -
        a ^ (-(1 / d)) * limitTypicalVar d z.1| ^ p
          ∂(uniformIooMeasure.prod (quantileCouplingMeasure (n + 1)))) atTop (𝓝 0) := by
  obtain ⟨ha, hρ', hpd', hmom'⟩ := rescaledDensity_scaledPseudoDim_props hρ hspd hmom
  have hk : 0 < a ^ (-(1 / d)) := Real.rpow_pos_of_pos ha _
  have hbase := (tendsto_Lp_density_coupled hρ' hpd' hp hpd_lt hr hmom').const_mul
    ((a ^ (-(1 / d))) ^ p)
  rw [mul_zero] at hbase
  refine hbase.congr fun n ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_coupledTypicalDensity_rescaledDensity (d := d) hρ ha n] with z hz
  rw [hz, ← Real.mul_rpow hk.le (abs_nonneg _)]
  conv_lhs => rw [← abs_of_pos hk]
  rw [← abs_mul]
  congr 2
  calc a ^ (-(1 / d)) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * (a ^ (1 / d) * coupledTypicalDensity ρ n z) -
          limitTypicalVar d z.1)
      = (a ^ (-(1 / d)) * a ^ (1 / d)) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z)
          - a ^ (-(1 / d)) * limitTypicalVar d z.1 := by ring
    _ = ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z -
          a ^ (-(1 / d)) * limitTypicalVar d z.1 := by rw [rpow_neg_mul_rpow_self ha, one_mul]

/-- **Scaled Theorem 1.1 ($p$-th moment convergence, `\label{pd1}` + `\label{momf}`)**: under
`IsNonnegProbDensity ρ`, `HasScaledPseudoDim ρ d a`, $0 < p < d$, and finite $r$-th moment for
$r > 2dp / (d - p)$,
$\mathbb{E}[((n + 1)^{1/d} c(v_n))^p] \to a^{-p/d} \frac{p \pi}{d \sin(p \pi / d)}$. -/
theorem tendsto_rpow_density_matchingCost_of_hasScaledPseudoDim {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a r p : ℝ} (hspd : HasScaledPseudoDim ρ d a) (hp : 0 < p)
    (hpd_lt : p < d) (hr : 2 * d * p / (d - p) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (v : ∀ n : ℕ, Fin (n + 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
          ∂bipartiteCostMeasure (costMeasure ρ) (n + 1))
      atTop (𝓝 (a ^ (-(p / d)) * (p * Real.pi / (d * Real.sin (p * Real.pi / d))))) := by
  obtain ⟨ha, hρ', hpd', hmom'⟩ := rescaledDensity_scaledPseudoDim_props hρ hspd hmom
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  have hcp : (a ^ (1 / d)) ^ p = a ^ (p / d) := by
    rw [← Real.rpow_mul ha.le, one_div_mul_eq_div]
  have hbase := (tendsto_rpow_density_matchingCost hρ' hpd' hp hpd_lt hr hmom' v).const_mul
    (a ^ (-(p / d)))
  refine hbase.congr fun n ↦ ?_
  have hm_f : Measurable (fun ω : Fin (n + 1) × Fin (n + 1) → ℝ ↦
      (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p) :=
    (measurable_const.mul (measurable_matchingCost (v n))).pow_const p
  rw [bipartiteCostMeasure_rescaledDensity_eq_map hρ ha (n + 1),
    integral_map (measurable_scaleWeights _ (n + 1)).aemeasurable hm_f.aestronglyMeasurable]
  have hae : (fun ω ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) *
        matchingCost (fun e ↦ a ^ (1 / d) * ω e) (v n)) ^ p)
      =ᵐ[bipartiteCostMeasure (costMeasure ρ) (n + 1)]
      fun ω ↦ a ^ (p / d) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p := by
    filter_upwards [ae_nonneg_bipartiteCostMeasure hρ (n + 1)] with ω hω
    rw [matchingCost_smul hc,
      show ((n + 1 : ℕ) : ℝ) ^ (1 / d) * (a ^ (1 / d) * matchingCost ω (v n)) =
        a ^ (1 / d) * (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) by ring,
      Real.mul_rpow hc.le (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (matchingCost_nonneg hω (v n))), hcp]
  rw [integral_congr_ae hae, integral_const_mul, ← mul_assoc, rpow_neg_mul_rpow_self ha, one_mul]

/-! ### Section 4: Scaled Theorem 1.2 (Mean and LLN, `\label{pd1}` + `\label{TCg}`) -/

/-- **Scaled Theorem 1.2 (mean, `\label{pd1}` + `\label{ecg}`)**: under `IsNonnegProbDensity ρ`,
`HasScaledPseudoDim ρ d a` with $d > 1$, and finite $r$-th moment for $r > 2d / (d - 1)$,
$n^{-(1 - 1/d)} \mathbb{E}[C_{n,n}^\rho] \to a^{-1/d} \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendsto_integral_totalMatchingCost_density_of_hasScaledPseudoDim {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a r : ℝ} (hspd : HasScaledPseudoDim ρ d a) (hd : 1 < d)
    (hr : 2 * d / (d - 1) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, totalMatchingCost ω ∂bipartiteCostMeasure (costMeasure ρ) n) /
          (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (a ^ (-(1 / d)) * (Real.pi / (d * Real.sin (Real.pi / d))))) := by
  obtain ⟨ha, hρ', hpd', hmom'⟩ := rescaledDensity_scaledPseudoDim_props hρ hspd hmom
  have hbase := (tendsto_integral_totalMatchingCost_density hρ' hpd' hd hr hmom').const_mul
    (a ^ (-(1 / d)))
  refine hbase.congr fun n ↦ ?_
  rw [(identDistrib_totalMatchingCost_rescaledDensity (d := d) hρ ha n).integral_eq,
    integral_const_mul, ← mul_div_assoc, ← mul_assoc, rpow_neg_mul_rpow_self ha, one_mul]

/-- **Scaled Theorem 1.2 (LLN, `\label{pd1}` + `\label{cp}`)**: under `IsNonnegProbDensity ρ`,
`HasScaledPseudoDim ρ d a` with $d > 1$, and finite $r$-th moment for $r > 2d / (d - 1)$,
$C_{n,n}^\rho / n^{1 - 1/d} \stackrel{\mathbb{P}}{\to} a^{-1/d} \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendstoInProb_totalMatchingCost_density_of_hasScaledPseudoDim {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a r : ℝ} (hspd : HasScaledPseudoDim ρ d a) (hd : 1 < d)
    (hr : 2 * d / (d - 1) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (bipartiteCostMeasure (costMeasure ρ) n).real {ω | ε ≤
        |totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) -
          a ^ (-(1 / d)) * (Real.pi / (d * Real.sin (Real.pi / d)))|}) atTop (𝓝 0) := by
  obtain ⟨ha, hρ', hpd', hmom'⟩ := rescaledDensity_scaledPseudoDim_props hρ hspd hmom
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  intro ε hε
  have hbase := tendstoInProb_totalMatchingCost_density hρ' hpd' hd hr hmom' (a ^ (1 / d) * ε)
    (mul_pos hc hε)
  refine hbase.congr fun n ↦ ?_
  let L : ℝ := Real.pi / (d * Real.sin (Real.pi / d))
  have hmeas_set : MeasurableSet
      {ω : Fin n × Fin n → ℝ |
        a ^ (1 / d) * ε ≤ |totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) - L|} :=
    measurableSet_le measurable_const
      (((measurable_totalMatchingCost.div_const _).sub measurable_const).norm)
  rw [bipartiteCostMeasure_rescaledDensity_eq_map hρ ha n,
    map_measureReal_apply (measurable_scaleWeights _ n) hmeas_set]
  congr 1; ext ω
  simp only [mem_preimage, mem_ofPred_eq, totalMatchingCost_smul hc]
  have hrew : a ^ (1 / d) * totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) - L =
      a ^ (1 / d) * (totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) - a ^ (-(1 / d)) * L) := by
    rw [mul_sub, mul_div_assoc, ← mul_assoc, rpow_mul_rpow_neg_self ha, one_mul]
  rw [hrew, abs_mul, abs_of_pos hc, mul_le_mul_iff_right₀ hc]

/-! ### Section 5: Scaled Theorem 1.3 (Variance and CLT, `HasScaledCdfRate` + `\label{Tclt2}`) -/

/-- **Scaled Theorem 1.3 (variance, `HasScaledCdfRate` + `\label{vg}`)**: under
`IsNonnegProbDensity ρ`, $d > 2$, $a > 0$, $\zeta > d / 2$, `HasScaledCdfRate ρ d a ζ`, and finite
$r$-th moment for $r > 4d / (d - 2)$,
$n^{-(1 - 2/d)} \mathrm{Var}(C_{n,n}^\rho) \to a^{-2/d} \gamma(d)$. -/
theorem tendsto_variance_totalMatchingCost_density_div_of_hasScaledCdfRate {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a ζ r : ℝ} (hd : 2 < d) (ha : 0 < a) (hζ : d / 2 < ζ)
    (hcdf : HasScaledCdfRate ρ d a ζ) (hr : 4 * d / (d - 2) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n] /
          (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (a ^ (-(2 / d)) * gammaConst d)) := by
  have hd0 : 0 < d := by linarith
  have hbase := (tendsto_variance_totalMatchingCost_density_div
    (isNonnegProbDensity_rescaledDensity (d := d) hρ ha) hd hζ
    (hasCdfRate_rescaledDensity hd0 ha hcdf) hr
    (integrable_rpow_costMeasure_rescaledDensity (d := d) hρ ha hmom)).const_mul (a ^ (-(2 / d)))
  refine hbase.congr fun n ↦ ?_
  have hc2 : (a ^ (1 / d)) ^ 2 = a ^ (2 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
  rw [(identDistrib_totalMatchingCost_rescaledDensity (d := d) hρ ha n).variance_eq,
    variance_const_mul, hc2, ← mul_div_assoc, ← mul_assoc, rpow_neg_mul_rpow_self ha, one_mul]

/-- **Scaled Theorem 1.3 (CLT, `HasScaledCdfRate` + `\label{Tclt2}`)**: under
`IsNonnegProbDensity ρ`, $d > 2$, $a > 0$, $\zeta > d / 2$, `HasScaledCdfRate ρ d a ζ`, and finite
$r$-th moment for $r > 4d / (d - 2)$, for any standard normal random variable `Z`,
$(C_{n,n}^\rho - \mathbb{E}[C_{n,n}^\rho]) / \sqrt{\mathrm{Var}(C_{n,n}^\rho)}
\stackrel{d}{\to} Z$. -/
theorem tendstoInDistribution_totalMatchingCost_density_of_hasScaledCdfRate {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d a ζ r : ℝ} (hd : 2 < d) (ha : 0 < a) (hζ : d / 2 < ζ)
    (hcdf : HasScaledCdfRate ρ d a ζ) (hr : 4 * d / (d - 2) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) n) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω' ∂bipartiteCostMeasure (costMeasure ρ) n) /
          Real.sqrt (Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n]))
      atTop Z (fun n ↦ bipartiteCostMeasure (costMeasure ρ) n) P' := by
  intro _
  have hd0 : 0 < d := by linarith
  have hρ' := isNonnegProbDensity_rescaledDensity (d := d) hρ ha
  have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (costMeasure (rescaledDensity ρ d a)) n) := fun _ ↦
    have := isProbabilityMeasure_costMeasure hρ'; inferInstance
  have hc : 0 < a ^ (1 / d) := Real.rpow_pos_of_pos ha _
  have hbase := tendstoInDistribution_totalMatchingCost_density hρ' hd hζ
    (hasCdfRate_rescaledDensity hd0 ha hcdf) hr
    (integrable_rpow_costMeasure_rescaledDensity (d := d) hρ ha hmom) hZ
  refine ⟨fun n ↦ (((measurable_totalMatchingCost.sub measurable_const).div_const _)).aemeasurable,
    hbase.aemeasurable_limit, hbase.tendsto.congr fun n ↦ Subtype.ext ?_⟩
  have hid := identDistrib_totalMatchingCost_rescaledDensity (d := d) hρ ha n
  have hm_std : Measurable (fun ω : Fin n × Fin n → ℝ ↦
      (totalMatchingCost ω -
          a ^ (1 / d) * ∫ ω', totalMatchingCost ω' ∂bipartiteCostMeasure (costMeasure ρ) n) /
        (a ^ (1 / d) *
          Real.sqrt (Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n]))) :=
    (measurable_totalMatchingCost.sub measurable_const).div_const _
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [hid.integral_eq, integral_const_mul, hid.variance_eq, variance_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le,
    bipartiteCostMeasure_rescaledDensity_eq_map hρ ha n,
    Measure.map_map hm_std (measurable_scaleWeights _ n)]
  congr 1; ext ω
  simp only [Function.comp_apply, totalMatchingCost_smul hc]
  rw [← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- Canonical `gaussianReal 0 1` specialization of
`tendstoInDistribution_totalMatchingCost_density_of_hasScaledCdfRate`. -/
theorem tendstoInDistribution_totalMatchingCost_density_gaussianReal_of_hasScaledCdfRate
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d a ζ r : ℝ} (hd : 2 < d) (ha : 0 < a)
    (hζ : d / 2 < ζ) (hcdf : HasScaledCdfRate ρ d a ζ) (hr : 4 * d / (d - 2) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) n) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω' ∂bipartiteCostMeasure (costMeasure ρ) n) /
          Real.sqrt (Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n]))
      atTop (id : ℝ → ℝ) (fun n ↦ bipartiteCostMeasure (costMeasure ρ) n) (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_density_of_hasScaledCdfRate hρ hd ha hζ hcdf hr hmom
    (HasLaw.id (μ := gaussianReal 0 1))

/-! ### Section 6: Scaled Theorem 1.4 (Sub-Critical Weibull$(d, a^{-1/d})$, $1 < d < 2$) -/

private lemma bipartiteCostMeasure_scaledWeibull_eq_map {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (n : ℕ) :
    bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n =
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n).map
        (fun ω e ↦ a ^ (-(1 / d)) * ω e) := by
  have : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  rw [bipartiteCostMeasure_def, bipartiteCostMeasure_def, ← map_mul_weibullMeasure_one hd ha]
  exact (Measure.pi_map_pi fun _ : Fin n × Fin n ↦
    (measurable_const.mul measurable_id).aemeasurable).symm

private lemma identDistrib_totalMatchingCost_scaledWeibull {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (n : ℕ) :
    IdentDistrib (totalMatchingCost (n := n)) (fun ω ↦ a ^ (-(1 / d)) * totalMatchingCost ω)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := by
  have hk : 0 < a ^ (-(1 / d)) := Real.rpow_pos_of_pos ha _
  refine ⟨measurable_totalMatchingCost.aemeasurable,
    (measurable_const.mul measurable_totalMatchingCost).aemeasurable, ?_⟩
  rw [bipartiteCostMeasure_scaledWeibull_eq_map hd ha n,
    Measure.map_map measurable_totalMatchingCost (measurable_scaleWeights _ n)]
  congr 1; ext ω; exact totalMatchingCost_smul hk ω

/-- Square-integrability of $a^{-1/d} \xi_d$ when $1 < d < 2$. -/
theorem memLp_two_scaledXiLimit {d : ℝ} (hd1 : 1 < d) (hd2 : d < 2) (a : ℝ) :
    MemLp (fun ω ↦ a ^ (-(1 / d)) * xiLimit d ω) 2 expInfMeasure :=
  (memLp_two_xiLimit hd1 hd2).const_mul (a ^ (-(1 / d)))

/-- Non-Gaussianity of $a^{-1/d} \xi_d$ for $1 < d < 2$ and $a > 0$. -/
theorem not_isGaussian_scaledXiLimit {d a : ℝ} (hd1 : 1 < d) (hd2 : d < 2) (ha : 0 < a) :
    ¬ IsGaussian (expInfMeasure.map (fun ω ↦ a ^ (-(1 / d)) * xiLimit d ω)) := by
  intro hG
  let k : ℝ := a ^ (-(1 / d))
  have hk : 0 < k := Real.rpow_pos_of_pos ha _
  let μ : Measure ℝ := expInfMeasure.map (fun ω ↦ k * xiLimit d ω)
  let m : ℝ := μ[id]
  let v : ℝ≥0 := Var[id; μ].toNNReal
  have hμ_eq : μ = gaussianReal m v := IsGaussian.eq_gaussianReal μ hG
  have hm1 : Measurable (fun x : ℝ ↦ k⁻¹ * x) := measurable_const.mul measurable_id
  have hm2 : Measurable (fun ω ↦ k * xiLimit d ω) := measurable_const.mul (measurable_xiLimit d)
  have hmap : μ.map (fun x : ℝ ↦ k⁻¹ * x) = expInfMeasure.map (xiLimit d) := by
    rw [show μ = expInfMeasure.map (fun ω ↦ k * xiLimit d ω) from rfl, Measure.map_map hm1 hm2]
    congr 1; ext ω; simp [inv_mul_cancel_left₀ hk.ne']
  have hgauss : IsGaussian (μ.map (fun x : ℝ ↦ k⁻¹ * x)) := by
    rw [hμ_eq, gaussianReal_map_const_mul]
    infer_instance
  exact not_isGaussian_xiLimit hd1 hd2 (hmap ▸ hgauss)

/-- Non-stability of $a^{-1/d} \xi_d$ for $1 < d < 2$ and $a > 0$. -/
theorem not_hasStableDistribution_scaledXiLimit {d a : ℝ} (hd1 : 1 < d) (hd2 : d < 2)
    (ha : 0 < a) :
    ¬ HasStableDistribution (fun ω ↦ a ^ (-(1 / d)) * xiLimit d ω) expInfMeasure := fun hstab ↦
  not_isGaussian_scaledXiLimit hd1 hd2 ha
    (isGaussian_of_memLp_of_hasStableDistribution (memLp_two_scaledXiLimit hd1 hd2 a) hstab)

/-- Scaled Proposition 4.1(i) (`\label{LvarC}`(i)): for Weibull$(d, a^{-1/d})$ edge costs with
$1 < d < 2$ and $a > 0$, $\mathrm{Var}(C_{n,n}) \to a^{-2/d} \mathrm{Var}(\xi_d)$. -/
theorem tendsto_variance_totalMatchingCost_scaledWeibull_lt_two {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n])
      atTop (𝓝 (a ^ (-(2 / d)) * Var[xiLimit d; expInfMeasure])) := by
  have hd0 : 0 < d := by linarith
  have hbase := (tendsto_variance_totalMatchingCost_weibull_lt_two hd1 hd2).const_mul
    (a ^ (-(2 / d)))
  refine hbase.congr fun n ↦ ?_
  have hk2 : (a ^ (-(1 / d))) ^ 2 = a ^ (-(2 / d)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
  rw [(identDistrib_totalMatchingCost_scaledWeibull hd0 ha n).variance_eq, variance_const_mul, hk2]

/-- Density `costMeasure (weibullPDFReal ...)` form of
`tendsto_variance_totalMatchingCost_scaledWeibull_lt_two`. -/
theorem tendsto_variance_totalMatchingCost_scaledWeibullPDF_lt_two {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure
            (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n])
      atTop (𝓝 (a ^ (-(2 / d)) * Var[xiLimit d; expInfMeasure])) := by
  simpa only [costMeasure_weibullPDFReal_eq] using
    tendsto_variance_totalMatchingCost_scaledWeibull_lt_two hd1 hd2 ha

/-- Distributional convergence of centered total matching cost
$C_{n,n} - \mathbb{E}[C_{n,n}]$ to $a^{-1/d} \xi_d$ under
`bipartiteCostMeasure (weibullMeasure d (a ^ (-(1 / d)))) n` for $1 < d < 2$ and $a > 0$. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibull_lt_two {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d)
          (Real.rpow_pos_of_pos ha (-(1 / d)))
        rw [bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        totalMatchingCost ω -
          ∫ ω', totalMatchingCost ω'
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
      atTop (fun ω' ↦ a ^ (-(1 / d)) * xiLimit d ω')
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
      expInfMeasure := by
  intro _
  have hd0 : 0 < d := by linarith
  have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := fun _ ↦ by
    have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd0 one_pos
    rw [bipartiteCostMeasure_def]; infer_instance
  have hbase := (tendstoInDistribution_totalMatchingCost_sub_mean_weibull hd1 hd2).continuous_comp
    (g := fun x : ℝ ↦ a ^ (-(1 / d)) * x) (continuous_const.mul continuous_id)
  have hid (n : ℕ) : IdentDistrib
      (fun ω ↦
        totalMatchingCost ω -
          ∫ ω', totalMatchingCost ω'
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
      (fun ω' ↦
        a ^ (-(1 / d)) * (totalMatchingCost ω' -
          ∫ ω'', totalMatchingCost ω''
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) := by
    have hid0 := identDistrib_totalMatchingCost_scaledWeibull hd0 ha n
    rw [hid0.integral_eq, integral_const_mul]
    have hm : Measurable (fun x : ℝ ↦
        x - a ^ (-(1 / d)) * ∫ ω'', totalMatchingCost ω''
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) :=
      measurable_id.sub measurable_const
    rw [show (fun ω' ↦
          a ^ (-(1 / d)) * (totalMatchingCost ω' - ∫ ω'', totalMatchingCost ω''
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)) =
        (fun x : ℝ ↦
          x - a ^ (-(1 / d)) * ∫ ω'', totalMatchingCost ω''
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) ∘
          (fun ω' ↦ a ^ (-(1 / d)) * totalMatchingCost ω') from
        funext fun ω' ↦ by simp only [Function.comp_apply]; ring]
    exact hid0.comp hm
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, hbase.aemeasurable_limit, ?_⟩
  exact hbase.tendsto.congr fun n ↦ Subtype.ext ((hid n).map_eq.symm)

/-- Density `costMeasure (weibullPDFReal ...)` form of
`tendstoInDistribution_totalMatchingCost_scaledWeibull_lt_two`. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_lt_two {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d)
          (Real.rpow_pos_of_pos ha (-(1 / d)))
        rw [costMeasure_weibullPDFReal_eq, bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        totalMatchingCost ω -
          ∫ ω', totalMatchingCost ω'
            ∂bipartiteCostMeasure
              (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n)
      atTop (fun ω' ↦ a ^ (-(1 / d)) * xiLimit d ω')
      (fun n ↦ bipartiteCostMeasure
        (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n)
      expInfMeasure := by
  intro _
  simpa only [costMeasure_weibullPDFReal_eq] using
    tendstoInDistribution_totalMatchingCost_scaledWeibull_lt_two hd1 hd2 ha

/-- **Scaled Theorem 1.4** (`\label{Tng}`, Subsection 1.2): for Weibull$(d, a^{-1/d})$ edge costs
with $1 < d < 2$ and $a > 0$, there exists a square-integrable, non-Gaussian, non-stable random
variable $\xi$ such that $C_{n,n} - \mathbb{E}[C_{n,n}] \stackrel{d}{\to} \xi$ and
$\mathrm{Var}(C_{n,n}) \to \mathrm{Var}(\xi)$. -/
theorem totalMatchingCost_nonGaussian_fluctuations_scaledWeibull {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d)
          (Real.rpow_pos_of_pos ha (-(1 / d)))
        rw [bipartiteCostMeasure_def]; infer_instance
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ξ : Ω' → ℝ), MemLp ξ 2 P' ∧ ¬ IsGaussian (P'.map ξ) ∧ ¬ HasStableDistribution ξ P' ∧
      TendstoInDistribution
        (fun n ω ↦
          totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
        atTop ξ
        (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n)
        P' ∧
      Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d (a ^ (-(1 / d)))) n])
        atTop (𝓝 Var[ξ; P']) := by
  intro _
  have hvar : Var[fun ω ↦ a ^ (-(1 / d)) * xiLimit d ω; expInfMeasure] =
      a ^ (-(2 / d)) * Var[xiLimit d; expInfMeasure] := by
    rw [variance_const_mul, ← Real.rpow_natCast (a ^ (-(1 / d))) 2, ← Real.rpow_mul ha.le]
    congr 2; ring
  refine ⟨ExpInfSample, inferInstance, expInfMeasure, inferInstance,
    fun ω ↦ a ^ (-(1 / d)) * xiLimit d ω,
    memLp_two_scaledXiLimit hd1 hd2 a, not_isGaussian_scaledXiLimit hd1 hd2 ha,
    not_hasStableDistribution_scaledXiLimit hd1 hd2 ha,
    tendstoInDistribution_totalMatchingCost_scaledWeibull_lt_two hd1 hd2 ha, ?_⟩
  rw [hvar]
  exact tendsto_variance_totalMatchingCost_scaledWeibull_lt_two hd1 hd2 ha

/-- Density `costMeasure (weibullPDFReal ...)` form of
`totalMatchingCost_nonGaussian_fluctuations_scaledWeibull`. -/
theorem totalMatchingCost_nonGaussian_fluctuations_scaledWeibullPDF {d a : ℝ} (hd1 : 1 < d)
    (hd2 : d < 2) (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure (by linarith : 0 < d)
          (Real.rpow_pos_of_pos ha (-(1 / d)))
        rw [costMeasure_weibullPDFReal_eq, bipartiteCostMeasure_def]; infer_instance
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ξ : Ω' → ℝ), MemLp ξ 2 P' ∧ ¬ IsGaussian (P'.map ξ) ∧ ¬ HasStableDistribution ξ P' ∧
      TendstoInDistribution
        (fun n ω ↦
          totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n)
        atTop ξ
        (fun n ↦ bipartiteCostMeasure
          (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n)
        P' ∧
      Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure
            (costMeasure (TauCeti.Probability.weibullPDFReal d (a ^ (-(1 / d))))) n])
        atTop (𝓝 Var[ξ; P']) := by
  intro _
  simpa only [costMeasure_weibullPDFReal_eq] using
    totalMatchingCost_nonGaussian_fluctuations_scaledWeibull hd1 hd2 ha

/-! ### Section 7: Scaled Theorem 1.5 (Critical Weibull$(2, a^{-1/2})$, $a > 0$) -/

/-- Scaled Proposition 4.1(ii) (`\label{LvarC}`(ii)): for Weibull$(2, a^{-1/2})$ edge costs with
$a > 0$, $\mathrm{Var}(C_{n,n}) / \log n \to a^{-1} / 9$. -/
theorem tendsto_variance_totalMatchingCost_scaledWeibull_div_two {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure
            (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n] /
          Real.log (n : ℝ))
      atTop (𝓝 (a ^ (-1 : ℝ) * (1 / 9))) := by
  have hbase := tendsto_variance_totalMatchingCost_weibull_div_two.const_mul (a ^ (-1 : ℝ))
  refine hbase.congr fun n ↦ ?_
  have hk2 : (a ^ (-(1 / 2 : ℝ))) ^ 2 = a ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; norm_num
  rw [(identDistrib_totalMatchingCost_scaledWeibull zero_lt_two ha n).variance_eq,
    variance_const_mul, hk2, mul_div_assoc]

/-- Density `costMeasure (weibullPDFReal ...)` form of
`tendsto_variance_totalMatchingCost_scaledWeibull_div_two`. -/
theorem tendsto_variance_totalMatchingCost_scaledWeibullPDF_div_two {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost;
          bipartiteCostMeasure
            (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n] /
          Real.log (n : ℝ))
      atTop (𝓝 (a ^ (-1 : ℝ) * (1 / 9))) := by
  simpa only [costMeasure_weibullPDFReal_eq] using
    tendsto_variance_totalMatchingCost_scaledWeibull_div_two ha

/-- Scaled Theorem 5.2 (`\label{Tclt}`, critical regime $d = 2$, $a > 0$): for
Weibull$(2, a^{-1/2})$ edge costs and any standard normal random variable `Z`
(`HasLaw Z (gaussianReal 0 1) P'`),
$(C_{n,n} - \mathbb{E}[C_{n,n}]) / \sqrt{\mathrm{Var}(C_{n,n})} \stackrel{d}{\to} Z$. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibull_two {a : ℝ} (ha : 0 < a)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) := fun _ ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
        (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
      rw [bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure
              (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n]))
      atTop Z
      (fun n ↦ bipartiteCostMeasure
        (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) P' := by
  intro _
  have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) := fun _ ↦ by
    have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two one_pos
    rw [bipartiteCostMeasure_def]; infer_instance
  have hbase := tendstoInDistribution_totalMatchingCost_weibull_two hZ
  have hk : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hid (n : ℕ) : IdentDistrib
      (fun ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure
              (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n]))
      (fun ω' ↦
        (totalMatchingCost ω' -
            ∫ ω'', totalMatchingCost ω''
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) := by
    have hid0 := identDistrib_totalMatchingCost_scaledWeibull zero_lt_two ha n
    rw [hid0.integral_eq, integral_const_mul, hid0.variance_eq, variance_const_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
    have hm : Measurable (fun x : ℝ ↦
        (x - a ^ (-(1 / 2 : ℝ)) * ∫ ω'', totalMatchingCost ω''
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          (a ^ (-(1 / 2 : ℝ)) * Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))) :=
      (measurable_id.sub measurable_const).div_const _
    rw [show (fun ω' ↦
          (totalMatchingCost ω' - ∫ ω'', totalMatchingCost ω''
            ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n])) =
        (fun x : ℝ ↦
          (x - a ^ (-(1 / 2 : ℝ)) * ∫ ω'', totalMatchingCost ω''
              ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n) /
            (a ^ (-(1 / 2 : ℝ)) * Real.sqrt (Var[totalMatchingCost;
              bipartiteCostMeasure (TauCeti.Probability.weibullMeasure 2 1) n]))) ∘
          (fun ω' ↦ a ^ (-(1 / 2 : ℝ)) * totalMatchingCost ω') from
        funext fun ω' ↦ by
          simp only [Function.comp_apply]
          rw [← mul_sub, mul_div_mul_left _ _ hk.ne']]
    exact hid0.comp hm
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, hbase.aemeasurable_limit, ?_⟩
  exact hbase.tendsto.congr fun n ↦ Subtype.ext ((hid n).map_eq.symm)

/-- Density `costMeasure (weibullPDFReal ...)` form of
`tendstoInDistribution_totalMatchingCost_scaledWeibull_two`. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_two {a : ℝ} (ha : 0 < a)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
          (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
        rw [costMeasure_weibullPDFReal_eq, bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure
              (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n]))
      atTop Z
      (fun n ↦ bipartiteCostMeasure
        (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n) P' := by
  intro _
  simpa only [costMeasure_weibullPDFReal_eq] using
    tendstoInDistribution_totalMatchingCost_scaledWeibull_two ha hZ

/-- Canonical `gaussianReal 0 1` specialization of
`tendstoInDistribution_totalMatchingCost_scaledWeibull_two`. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibull_gaussianReal_two {a : ℝ}
    (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) := fun _ ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
        (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
      rw [bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure
              (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n]))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bipartiteCostMeasure
        (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n)
      (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_scaledWeibull_two ha (HasLaw.id (μ := gaussianReal 0 1))

/-- Density `costMeasure (weibullPDFReal ...)` form of
`tendstoInDistribution_totalMatchingCost_scaledWeibull_gaussianReal_two`. -/
theorem tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_gaussianReal_two {a : ℝ}
    (ha : 0 < a) :
    have : ∀ n, IsProbabilityMeasure
        (bipartiteCostMeasure
          (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n) :=
      fun _ ↦ by
        have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
          (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
        rw [costMeasure_weibullPDFReal_eq, bipartiteCostMeasure_def]; infer_instance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω'
              ∂bipartiteCostMeasure
                (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n) /
          Real.sqrt (Var[totalMatchingCost;
            bipartiteCostMeasure
              (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n]))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bipartiteCostMeasure
        (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n)
      (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_two ha
    (HasLaw.id (μ := gaussianReal 0 1))

/-- **Scaled Theorem 1.5** (`\label{Tclt3}`, Subsection 1.2, critical regime $d = 2$, $a > 0$):
for Weibull$(2, a^{-1/2})$ edge costs, $\mathrm{Var}(C_{n,n}) / \log n \to a^{-1} / 9$ and
$(C_{n,n} - \mathbb{E}[C_{n,n}]) / \sqrt{\mathrm{Var}(C_{n,n})} \stackrel{d}{\to}
\mathcal{N}(0, 1)$. -/
theorem totalMatchingCost_critical_gaussian_fluctuations_scaledWeibull {a : ℝ} (ha : 0 < a)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ := fun n ↦ bipartiteCostMeasure
      (TauCeti.Probability.weibullMeasure 2 (a ^ (-(1 / 2 : ℝ)))) n
    have : ∀ n, IsProbabilityMeasure (μ n) := fun _ ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
        (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
      dsimp only [μ]; rw [bipartiteCostMeasure_def]; infer_instance
    Tendsto (fun n : ℕ ↦ Var[totalMatchingCost; μ n] / Real.log (n : ℝ))
        atTop (𝓝 (a ^ (-1 : ℝ) * (1 / 9))) ∧
      TendstoInDistribution
        (fun n ω ↦
          (totalMatchingCost ω - ∫ ω', totalMatchingCost ω' ∂μ n) /
            Real.sqrt (Var[totalMatchingCost; μ n]))
        atTop Z μ P' :=
  ⟨tendsto_variance_totalMatchingCost_scaledWeibull_div_two ha,
    tendstoInDistribution_totalMatchingCost_scaledWeibull_two ha hZ⟩

/-- Density `costMeasure (weibullPDFReal ...)` form of
`totalMatchingCost_critical_gaussian_fluctuations_scaledWeibull`. -/
theorem totalMatchingCost_critical_gaussian_fluctuations_scaledWeibullPDF {a : ℝ} (ha : 0 < a)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let μ := fun n ↦ bipartiteCostMeasure
      (costMeasure (TauCeti.Probability.weibullPDFReal 2 (a ^ (-(1 / 2 : ℝ))))) n
    have : ∀ n, IsProbabilityMeasure (μ n) := fun _ ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_two
        (Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ)))
      dsimp only [μ]; rw [costMeasure_weibullPDFReal_eq, bipartiteCostMeasure_def]; infer_instance
    Tendsto (fun n : ℕ ↦ Var[totalMatchingCost; μ n] / Real.log (n : ℝ))
        atTop (𝓝 (a ^ (-1 : ℝ) * (1 / 9))) ∧
      TendstoInDistribution
        (fun n ω ↦
          (totalMatchingCost ω - ∫ ω', totalMatchingCost ω' ∂μ n) /
            Real.sqrt (Var[totalMatchingCost; μ n]))
        atTop Z μ P' :=
  ⟨tendsto_variance_totalMatchingCost_scaledWeibullPDF_div_two ha,
    tendstoInDistribution_totalMatchingCost_scaledWeibullPDF_two ha hZ⟩

end Papers.arxiv_2510_22701
