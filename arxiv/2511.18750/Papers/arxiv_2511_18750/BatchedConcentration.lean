module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BatchedBanditDefs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Epoch Concentration, Probability Integral Transform, and Instability Criterion (Appendix B)

This module proves the Epoch-1 and Epoch-2 concentration laws, the probability integral transform
for `N(0, 1)`, the uniform characteristic-function limit for normalized i.i.d. sums, and the
two-limit instability criterion used in Appendix B (`append-instab-non-norm`,
`main.tex:1718-1827`) of `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».hasLaw_cdf_gaussianReal_uniformMeasure`: probability integral
  transform `Φ(Z) ~ U(0, 1)` for `Z ~ N(0, 1)`.
* `Papers.«arxiv-2511.18750».ep1_pullCount_tendsto_half`,
  `Papers.«arxiv-2511.18750».ep1_pullCount_stable_quarter`: Epoch-1 pull-count concentration and
  stability around `T / 4`.
* `Papers.«arxiv-2511.18750».ep2_pullCount_sub_prob_tendsto`,
  `Papers.«arxiv-2511.18750».batchedAct_pull_div_sub_tendsto`: Epoch-2 and total-horizon pull
  concentration around `1 / 4 + p₂(T) / 2`.
* `Papers.«arxiv-2511.18750».instability_of_two_asymptotic_limits`: general instability criterion
  from two separated positive-probability limit points.
* `Papers.«arxiv-2511.18750».abs_exp_neg_sub_exp_neg_le`,
  `Papers.«arxiv-2511.18750».charFun_normSum_uniform_tendsto`: uniform characteristic-function
  convergence for scaled i.i.d. partial sums.

## Source correspondence

* Probability integral transform (`main.tex:1728-1742`):
  `hasLaw_cdf_gaussianReal_uniformMeasure`.
* Epoch-1 and Epoch-2 concentration (`main.tex:1750-1827`, `lemma-batched-unstable`):
  `ep1_pullCount_tendsto_half`, `ep1_pullCount_stable_quarter`,
  `ep2_pullCount_sub_prob_tendsto`, `batchedAct_pull_div_sub_tendsto`,
  `instability_of_two_asymptotic_limits`, `charFun_normSum_uniform_tendsto`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section EpochConcentration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Probability Integral Transform** for `gaussianReal 0 1`: applying the standard normal CDF
`Φ` to a `N(0, 1)` random variable produces `uniformMeasure 0 1`. -/
theorem hasLaw_cdf_gaussianReal_uniformMeasure :
    HasLaw (cdf (gaussianReal 0 1)) (uniformMeasure 0 1) (gaussianReal 0 1) := by
  have hmeas : Measurable (cdf (gaussianReal 0 1)) :=
    (monotone_cdf (gaussianReal 0 1)).measurable
  refine ⟨hmeas.aemeasurable, Measure.eq_of_cdf _ _ ?_⟩
  ext u
  rw [cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
    cdf_uniformMeasure zero_lt_one]
  have hcont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hmono : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  split_ifs with hu0 hu1
  · have hemp : cdf (gaussianReal 0 1) ⁻¹' Set.Iic u = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hu0.trans_lt (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)
    rw [hemp, measureReal_empty]
  · have huniv : cdf (gaussianReal 0 1) ⁻¹' Set.Iic u = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).le.trans hu1
    rw [huniv, probReal_univ]
  · push Not at hu0 hu1
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hu0)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds hu1)).exists
    have hab : a ≤ b := by by_contra! hba; linarith [hmono hba]
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
    have hpre : cdf (gaussianReal 0 1) ⁻¹' Set.Iic u = Set.Iic x₀ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, ← hx₀, hmono.le_iff_le]
    rw [hpre, ← cdf_eq_real, hx₀]; ring

private theorem ep1_pullCount_chebyshev {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} ≤
      1 / (4 * δ ^ 2 * (m : ℝ)) := by
  let X : ℕ → Ω → ℝ := fun s ω ↦ if ep1Act s ω = 0 then 1 else 0
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    Measurable.ite ((measurableSet_singleton (0 : Fin 2)).preimage (hep1_meas s))
      measurable_const measurable_const
  have hX_memLp : ∀ s, MemLp (X s) 2 P := fun s ↦
    (memLp_const (1 : ℝ)).mono' (hX_meas s).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simp only [X, Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hX_mean : ∀ s, ∫ ω, X s ω ∂P = 1 / 2 := fun s ↦ by
    have hs_meas : MeasurableSet {ω | ep1Act s ω = 0} :=
      (measurableSet_singleton (0 : Fin 2)).preimage (hep1_meas s)
    have heq : X s = {ω | ep1Act s ω = 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : ep1Act s ω = 0 <;> simp [X, h]
    rw [heq, integral_indicator_const _ hs_meas, smul_eq_mul, mul_one]
    exact hep1_law s
  have hX_var : ∀ s, Var[X s; P] = 1 / 4 := fun s ↦ by
    rw [variance_eq_sub (hX_memLp s), hX_mean s]
    have hsq : X s ^ 2 = X s := by ext ω; simp only [Pi.pow_apply, X]; split_ifs <;> norm_num
    rw [hsq, hX_mean s]; norm_num
  have hX_ind : iIndepFun X P :=
    hep1_indep.comp (fun _ a ↦ if a = 0 then (1 : ℝ) else 0) fun _ ↦ measurable_of_finite _
  have hsum_eq : (∑ s ∈ Finset.range m, X s) = fun ω ↦ (pullCount ep1Act 0 m ω : ℝ) := by
    ext ω; simp [Finset.sum_apply, pullCount_def, X]
  have hsum_pt : ∀ ω, (pullCount ep1Act 0 m ω : ℝ) = ∑ s ∈ Finset.range m, X s ω := fun ω ↦ by
    simp [pullCount_def, X]
  have hsum_mean : ∫ ω, (pullCount ep1Act 0 m ω : ℝ) ∂P = (m : ℝ) / 2 := by
    simp_rw [hsum_pt]
    rw [integral_finsetSum _ fun s _ ↦ (hX_memLp s).integrable one_le_two]
    simp [hX_mean, div_eq_mul_inv]
  have hsum_var : Var[fun ω ↦ (pullCount ep1Act 0 m ω : ℝ); P] = (m : ℝ) / 4 := by
    rw [← hsum_eq, IndepFun.variance_sum (fun s _ ↦ hX_memLp s)
      (fun s _ t _ hst ↦ hX_ind.indepFun hst)]
    simp [hX_var, div_eq_mul_inv]
  have hpc_memLp : MemLp (fun ω ↦ (pullCount ep1Act 0 m ω : ℝ)) 2 P :=
    (memLp_const (m : ℝ)).mono' (measurable_pullCount_cast hep1_meas 0 m).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (pullCount_le _ _ _ _))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcheb := meas_ge_le_variance_div_sq hpc_memLp (show 0 < δ * (m : ℝ) by positivity)
  have hset : {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} =
      {ω | δ * (m : ℝ) ≤ |(pullCount ep1Act 0 m ω : ℝ) -
        ∫ ω', (pullCount ep1Act 0 m ω' : ℝ) ∂P|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsum_mean]
    have hid : (pullCount ep1Act 0 m ω : ℝ) - (m : ℝ) / 2 =
        (m : ℝ) * ((pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2) := by
      field_simp [hm_pos.ne']
    rw [hid, abs_mul, abs_of_pos hm_pos, mul_comm (m : ℝ)]
    exact (mul_le_mul_iff_left₀ hm_pos).symm
  have hreal : P.real {ω | δ ≤ |(pullCount ep1Act 0 m ω : ℝ) / (m : ℝ) - 1 / 2|} ≤
      Var[fun ω ↦ (pullCount ep1Act 0 m ω : ℝ); P] / (δ * (m : ℝ)) ^ 2 := by
    rw [hset, Measure.real]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hto
  refine hreal.trans_eq ?_
  rw [hsum_var]; field_simp [hm_pos.ne', hδ.ne']

/-- In Epoch 1 (`p₁ = 1/2`), both arm pull counts concentrate around `(T / 2) / 2 = T / 4`. -/
theorem ep1_pullCount_tendsto_half {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P) (a : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2|})
      atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun T : ℕ ↦ 1 / (4 * ε ^ 2 * ((T / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop (by decide))
    rw [show (fun T : ℕ ↦ 1 / (4 * ε ^ 2 * ((T / 2 : ℕ) : ℝ))) =
        fun T ↦ (1 / (4 * ε ^ 2)) / ((T / 2 : ℕ) : ℝ) from by ext T; ring]
    exact tendsto_const_nhds.div_atTop hdiv
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim0
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hm : 0 < T / 2 := Nat.div_pos hT (by decide)
  have h0 := ep1_pullCount_chebyshev hep1_meas hep1_law hep1_indep hm hε
  fin_cases a
  · exact h0
  · refine (measureReal_mono fun ω hω ↦ ?_).trans h0
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum := sum_pullCount ep1Act (T / 2) ω
    rw [Fin.sum_univ_two] at hsum
    have hsumR : (pullCount ep1Act 0 (T / 2) ω : ℝ) +
        (pullCount ep1Act 1 (T / 2) ω : ℝ) = ((T / 2 : ℕ) : ℝ) := by exact_mod_cast hsum
    have hm_pos : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have hid : (pullCount ep1Act 0 (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2 =
        -((pullCount ep1Act 1 (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2) := by
      field_simp [hm_pos.ne']; linarith
    rwa [hid, abs_neg]

private theorem tendsto_half_div_self :
    Tendsto (fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hle1 : ((T / 2 : ℕ) : ℝ) * 2 ≤ (T : ℝ) := by exact_mod_cast Nat.div_mul_le_self T 2
  have hgt1 : (T : ℝ) < 2 * (((T / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ T (by decide)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [le_sub_iff_add_le]; field_simp [hT_pos.ne']; linarith
  · rw [sub_le_iff_le_add]; field_simp [hT_pos.ne']; linarith

private theorem tendsto_sub_half_div_self :
    Tendsto (fun T : ℕ ↦ ((T - T / 2 : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 (1 / 2)) := by
  have heq : (fun T : ℕ ↦ 1 - ((T / 2 : ℕ) : ℝ) / (T : ℝ)) =ᶠ[atTop]
      fun T : ℕ ↦ ((T - T / 2 : ℕ) : ℝ) / (T : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [Nat.cast_sub (Nat.div_le_self T 2), sub_div, div_self hT_pos.ne']
  convert (tendsto_const_nhds.sub tendsto_half_div_self).congr' heq
  norm_num

/-- Sub-horizon stability of Epoch 1 around deterministic scaling `n*_{a, T} = T / 4`. -/
theorem ep1_pullCount_stable_quarter {P : Measure Ω} [IsProbabilityMeasure P]
    {ep1Act : ℕ → Ω → Fin 2} (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P) (a : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1|})
      atTop (𝓝 0) := by
  have hhalf :=
    ep1_pullCount_tendsto_half hep1_meas hep1_law hep1_indep a (by positivity : 0 < ε / 8)
  have hratio : Tendsto (fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2)) atTop (𝓝 1) := by
    have heq : (fun T : ℕ ↦ 2 * (((T / 2 : ℕ) : ℝ) / (T : ℝ))) =
        fun T : ℕ ↦ ((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2) := by
      ext T; rw [div_div_eq_mul_div]; ring
    rw [← heq]
    simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using tendsto_half_div_self.const_mul 2
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [hhalf.eventually (gt_mem_nhds hη),
    hratio.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < min (1 / 2) (ε / 2))),
    eventually_ge_atTop 2] with T hT hr hT2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hT
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  have hlt : |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2| < ε / 8 :=
    not_le.mp hnot
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hT2)
  have hm_pos : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hT2 (by decide))
  rw [Real.dist_eq] at hr
  have hr1 : |((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2) - 1| < ε / 2 :=
    lt_of_lt_of_le hr (min_le_right _ _)
  have hr2 : ((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2) ≤ 3 / 2 := by
    linarith [(abs_lt.mp hr).2, min_le_left (1 / 2 : ℝ) (ε / 2)]
  have hid : (pullCount ep1Act a (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1 =
      (((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2)) *
        (2 * ((pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2)) +
      (((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2) - 1) := by
    field_simp [hT_pos.ne', hm_pos.ne']; ring
  have hbd : |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T : ℝ) / 4) - 1| < ε := by
    rw [hid]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos two_pos]
    have hmul : 2 * |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2| <
        2 * (ε / 8) := by linarith
    have h1 := calc (((T / 2 : ℕ) : ℝ) / ((T : ℝ) / 2)) *
          (2 * |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2|)
        ≤ (3 / 2) * (2 * |(pullCount ep1Act a (T / 2) ω : ℝ) / ((T / 2 : ℕ) : ℝ) - 1 / 2|) :=
          mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ < (3 / 2) * (2 * (ε / 8)) := mul_lt_mul_of_pos_left hmul (by norm_num)
    linarith
  exact not_le_of_gt hbd hω

private theorem integral_bernoulli_sub_uniform {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u, ((if u ≤ z then (1 : ℝ) else 0) - z) ∂uniformMeasure 0 1 = 0) ∧
    (∫ u, ((if u ≤ z then (1 : ℝ) else 0) - z) ^ 2 ∂uniformMeasure 0 1 ≤ 1 / 4) := by
  have hint : Integrable ((Set.Iic z).indicator (fun _ ↦ (1 : ℝ))) (uniformMeasure 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have hcdf : ∫ u, (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) u ∂uniformMeasure 0 1 = z := by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      ← cdf_eq_real, cdf_uniformMeasure zero_lt_one]
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · simp
    · rcases eq_or_lt_of_le hz.2 with rfl | hz1
      · simp
      · simp only [not_le.mpr hz0, ↓reduceIte, not_le.mpr hz1]; ring
  constructor
  · have h1 : (fun u ↦ (if u ≤ z then (1 : ℝ) else 0) - z) =
        (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) - fun _ ↦ z := by
      ext u; simp [Set.indicator_apply]
    rw [h1, Pi.sub_def, integral_sub hint (integrable_const _), hcdf, integral_const,
      probReal_univ, one_smul, sub_self]
  · have h2 : (fun u ↦ ((if u ≤ z then (1 : ℝ) else 0) - z) ^ 2) =
        fun u ↦ (1 - 2 * z) * (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) u + z ^ 2 := by
      ext u; simp only [Set.indicator_apply, Set.mem_Iic]; split_ifs <;> ring
    rw [h2, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, hcdf,
      integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg (z - 1 / 2)]

/-- Chebyshev bound for Epoch-2 arm-0 empirical pull frequency around the adapted probability
`p2 T`: `E[(S₂ - m₂ p₂)²] ≤ m₂ / 4`. -/
theorem ep2_pullCount_sub_prob_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    {mPast : MeasurableSpace Ω} (hmPast : mPast ≤ mΩ)
    (hp2_meas : ∀ T, Measurable[mPast] (p2 T))
    (hind_past_U : Indep mPast (⨆ j : ℕ, MeasurableSpace.comap (U j) inferInstance) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
          pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / ((T - T / 2 : ℕ) : ℝ) - p2 T ω|})
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := mΩ
  have hlim0 : Tendsto (fun T : ℕ ↦ 1 / (4 * ε ^ 2 * ((T - T / 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun T : ℕ ↦ ((T - T / 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun T hT ↦ by omega⟩)
    rw [show (fun T : ℕ ↦ 1 / (4 * ε ^ 2 * ((T - T / 2 : ℕ) : ℝ))) =
        fun T ↦ (1 / (4 * ε ^ 2)) / ((T - T / 2 : ℕ) : ℝ) from by ext T; ring]
    exact tendsto_const_nhds.div_atTop hsub
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim0
  filter_upwards [eventually_ge_atTop 2] with T hT
  let m₂ : ℕ := T - T / 2
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let Z : Ω → ℝ := p2 T
  have hZ_mPast : Measurable[mPast] Z := hp2_meas T
  have hZ_meas : Measurable[mΩ] Z := @Measurable.mono Ω ℝ mPast mΩ _ _ Z hZ_mPast hmPast le_rfl
  have hZ_Icc : ∀ᵐ z ∂(P.map Z), z ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, show {a : ℝ | a ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      Measure.map_apply hZ_meas measurableSet_Icc.compl]
    rw [show Z ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_not]; exact hp2_bounds T ω, measure_empty]
  let Y : ℕ → Ω → ℝ := fun j ω ↦ (if U j ω ≤ Z ω then (1 : ℝ) else 0) - Z ω
  have hY_meas : ∀ j, Measurable[mΩ] (Y j) := fun j ↦
    (Measurable.ite (measurableSet_le (hU_meas j) hZ_meas) measurable_const measurable_const).sub
      hZ_meas
  have hY_bdd : ∀ j ω, |Y j ω| ≤ 1 := fun j ω ↦ by
    rcases hp2_bounds T ω with ⟨h0, h1⟩
    dsimp [Y, Z]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hY_prod_int : ∀ j k, Integrable (fun ω ↦ Y j ω * Y k ω) P := fun j k ↦
    Integrable.of_bound
      ((hY_meas j).mul (hY_meas k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hj := hY_bdd j ω; have hk := hY_bdd k ω
      nlinarith [abs_nonneg (Y j ω), abs_nonneg (Y k ω)])
  have hY_diag : ∀ j, ∫ ω, Y j ω * Y j ω ∂P ≤ 1 / 4 := fun j ↦ by
    have hind : IndepFun Z (U j) P := indep_of_indep_of_le hind_past_U
      (measurable_iff_comap_le.mp hZ_mPast)
      (le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (U r) inferInstance) j)
    let f : ℝ × ℝ → ℝ := fun q ↦ ((if q.2 ≤ q.1 then (1 : ℝ) else 0) - q.1) ^ 2
    have hf_meas : Measurable f :=
      ((Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const).sub measurable_fst).pow_const 2
    have heq_f : (fun ω ↦ Y j ω * Y j ω) = fun ω ↦ f (Z ω, U j ω) := by
      ext ω; simp [Y, f, sq]
    have hprod_eq : P.map (fun ω ↦ (Z ω, U j ω)) = (P.map Z).prod (uniformMeasure 0 1) := by
      rw [hind.map_prod_eq_prod_map_map hZ_meas.aemeasurable (hU_law j).aemeasurable,
        (hU_law j).map_eq]
    have hf_int : Integrable f ((P.map Z).prod (uniformMeasure 0 1)) := by
      rw [← hprod_eq, integrable_map_measure hf_meas.aestronglyMeasurable
        (hZ_meas.prodMk (hU_meas j)).aemeasurable]
      simpa [heq_f, Function.comp_def] using hY_prod_int j j
    rw [heq_f, ← integral_map (hZ_meas.prodMk (hU_meas j)).aemeasurable
      hf_meas.aestronglyMeasurable, hprod_eq, integral_prod _ hf_int]
    have hle_ae : ∀ᵐ z ∂(P.map Z), ∫ u, f (z, u) ∂(uniformMeasure 0 1) ≤ 1 / 4 :=
      hZ_Icc.mono fun z hz ↦ (integral_bernoulli_sub_uniform hz).2
    calc ∫ z, (∫ u, f (z, u) ∂(uniformMeasure 0 1)) ∂(P.map Z)
        ≤ ∫ _z, (1 / 4 : ℝ) ∂(P.map Z) :=
          integral_mono_ae hf_int.integral_prod_left (integrable_const _) hle_ae
      _ = 1 / 4 := by
          rw [integral_const, Measure.real_def, Measure.map_apply hZ_meas MeasurableSet.univ,
            Set.preimage_univ, ← Measure.real_def, probReal_univ, one_smul]
  have hY_off : ∀ j k, j ≠ k → ∫ ω, Y j ω * Y k ω ∂P = 0 := fun j k hjk ↦ by
    have hUjk_comap :
        @Measurable Ω (ℝ × ℝ)
          (MeasurableSpace.comap (U j) inferInstance ⊔
            MeasurableSpace.comap (U k) inferInstance) _
          (fun ω ↦ (U j ω, U k ω)) :=
      ((comap_measurable (U j)).mono le_sup_left le_rfl).prodMk
        ((comap_measurable (U k)).mono le_sup_right le_rfl)
    have hind : IndepFun Z (fun ω ↦ (U j ω, U k ω)) P := indep_of_indep_of_le hind_past_U
      (measurable_iff_comap_le.mp hZ_mPast)
      (measurable_iff_comap_le.mp (hUjk_comap.mono
        (sup_le (le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (U r) inferInstance) j)
          (le_iSup (fun r : ℕ ↦ MeasurableSpace.comap (U r) inferInstance) k)) le_rfl))
    have hUjk_law : P.map (fun ω ↦ (U j ω, U k ω)) =
        (uniformMeasure 0 1).prod (uniformMeasure 0 1) := by
      rw [(hU_indep.indepFun hjk).map_prod_eq_prod_map_map
        (hU_law j).aemeasurable (hU_law k).aemeasurable, (hU_law j).map_eq, (hU_law k).map_eq]
    let g : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      ((if q.2.1 ≤ q.1 then (1 : ℝ) else 0) - q.1) *
        ((if q.2.2 ≤ q.1 then (1 : ℝ) else 0) - q.1)
    have hg_meas : Measurable g :=
      ((Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
        measurable_const measurable_const).sub measurable_fst).mul
        ((Measurable.ite (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
          measurable_const measurable_const).sub measurable_fst)
    have heq_g : (fun ω ↦ Y j ω * Y k ω) = fun ω ↦ g (Z ω, (U j ω, U k ω)) := by
      ext ω; simp [Y, g]
    have hprod_eq : P.map (fun ω ↦ (Z ω, (U j ω, U k ω))) =
        (P.map Z).prod ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) := by
      rw [hind.map_prod_eq_prod_map_map hZ_meas.aemeasurable
        ((hU_meas j).prodMk (hU_meas k)).aemeasurable, hUjk_law]
    have hg_int :
        Integrable g ((P.map Z).prod ((uniformMeasure 0 1).prod (uniformMeasure 0 1))) := by
      rw [← hprod_eq, integrable_map_measure hg_meas.aestronglyMeasurable
        (hZ_meas.prodMk ((hU_meas j).prodMk (hU_meas k))).aemeasurable]
      simpa [heq_g, Function.comp_def] using hY_prod_int j k
    rw [heq_g, ← integral_map (hZ_meas.prodMk ((hU_meas j).prodMk (hU_meas k))).aemeasurable
      hg_meas.aestronglyMeasurable, hprod_eq, integral_prod _ hg_int]
    refine integral_eq_zero_of_ae (hZ_Icc.mono fun z hz ↦ ?_)
    simp only [Pi.zero_apply]
    let φ : ℝ → ℝ := fun u ↦ (if u ≤ z then (1 : ℝ) else 0) - z
    rw [show (∫ u : ℝ × ℝ, g (z, u) ∂((uniformMeasure 0 1).prod (uniformMeasure 0 1))) =
        (∫ u₁, φ u₁ ∂(uniformMeasure 0 1)) * (∫ u₂, φ u₂ ∂(uniformMeasure 0 1)) from by
      simpa [g, φ] using
        integral_prod_mul (μ := uniformMeasure 0 1) (ν := uniformMeasure 0 1) φ φ,
      (integral_bernoulli_sub_uniform hz).1, zero_mul]
  have hsum_sq : ∫ ω, (∑ j ∈ Finset.range m₂, Y j ω) ^ 2 ∂P ≤ (m₂ : ℝ) / 4 := by
    have hsq_eq : (fun ω ↦ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2) =
        fun ω ↦ ∑ j ∈ Finset.range m₂, ∑ k ∈ Finset.range m₂, Y j ω * Y k ω := by
      ext ω; rw [sq, Finset.sum_mul_sum]
    rw [hsq_eq,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hY_prod_int j k]
    calc ∑ j ∈ Finset.range m₂, ∫ ω, ∑ k ∈ Finset.range m₂, Y j ω * Y k ω ∂P
        = ∑ j ∈ Finset.range m₂, ∑ k ∈ Finset.range m₂, ∫ ω, Y j ω * Y k ω ∂P :=
          Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hY_prod_int j k
      _ = ∑ j ∈ Finset.range m₂, ∫ ω, Y j ω * Y j ω ∂P := by
          refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_eq_single j
            (fun k _ hkj ↦ hY_off k j hkj |>.symm ▸ by simp [mul_comm])
            (fun hj' ↦ absurd hj hj')
      _ ≤ ∑ _j ∈ Finset.range m₂, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ ↦ hY_diag j
      _ = (m₂ : ℝ) / 4 := by simp [div_eq_mul_inv]
  have heq_diff : (fun ω ↦ ((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
      pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) - (m₂ : ℝ) * p2 T ω) =
      fun ω ↦ ∑ j ∈ Finset.range m₂, Y j ω := by
    ext ω
    have hsub_nat : pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω =
        ∑ j ∈ Finset.range m₂, if U j ω ≤ p2 T ω then 1 else 0 := by
      rw [pullCount_batchedAct_total, Nat.add_sub_cancel_left]
    rw [hsub_nat]; push_cast
    simp [Y, Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hS_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2) P :=
    Integrable.of_bound
      ((Finset.measurable_fun_sum _ fun j _ ↦ hY_meas j).pow_const 2).aestronglyMeasurable
      ((m₂ : ℝ) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |∑ j ∈ Finset.range m₂, Y j ω| ≤ (m₂ : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun j _ ↦ hY_bdd j ω).trans_eq (by simp))
        exact sq_le_sq' (by linarith [abs_nonneg (∑ j ∈ Finset.range m₂, Y j ω)]) h1)
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg _) hS_int
    ((ε * (m₂ : ℝ)) ^ 2)
  have hset : {ω | ε ≤ |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
      pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (m₂ : ℝ) - p2 T ω|} =
      {ω | (ε * (m₂ : ℝ)) ^ 2 ≤ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    have hid : ((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 (T / 2) ω : ℕ) : ℝ) / (m₂ : ℝ) - p2 T ω =
        (∑ j ∈ Finset.range m₂, Y j ω) / (m₂ : ℝ) := by
      have hcongr := congrFun heq_diff ω; field_simp [hm₂_pos.ne']; linarith
    rw [hid, abs_div, abs_of_pos hm₂_pos, le_div_iff₀ hm₂_pos, ← sq_le_sq₀ (by positivity)
      (abs_nonneg _), sq_abs]
  rw [hset]
  have hle : (ε * (m₂ : ℝ)) ^ 2 *
      P.real {ω | (ε * (m₂ : ℝ)) ^ 2 ≤ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2} ≤ (m₂ : ℝ) / 4 := by
    simpa [Measure.real_def] using hmark.trans hsum_sq
  rw [le_div_iff₀ (by positivity)]
  calc P.real {ω | (ε * (m₂ : ℝ)) ^ 2 ≤ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2} *
        (4 * ε ^ 2 * (m₂ : ℝ))
      = 4 * ((ε * (m₂ : ℝ)) ^ 2 *
          P.real {ω | (ε * (m₂ : ℝ)) ^ 2 ≤ (∑ j ∈ Finset.range m₂, Y j ω) ^ 2}) / (m₂ : ℝ) := by
        field_simp [hm₂_pos.ne']
    _ ≤ 4 * ((m₂ : ℝ) / 4) / (m₂ : ℝ) := by gcongr
    _ = 1 := by field_simp [hm₂_pos.ne']

/-- Total-horizon arm-0 empirical fraction minus `1 / 4 + p2 T / 2` converges in probability to
`0`. -/
theorem batchedAct_pull_div_sub_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {p2 : ℕ → Ω → ℝ} {ep1Act : ℕ → Ω → Fin 2} {U : ℕ → Ω → ℝ}
    (hp2_bounds : ∀ T ω, p2 T ω ∈ Set.Icc (0 : ℝ) 1)
    (hep1_meas : ∀ s, Measurable (ep1Act s))
    (hep1_law : ∀ s, P.real {ω | ep1Act s ω = 0} = 1 / 2)
    (hep1_indep : iIndepFun ep1Act P)
    (hU_meas : ∀ j, Measurable (U j))
    (hU_law : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P)
    (hU_indep : iIndepFun U P)
    {mPast : MeasurableSpace Ω} (hmPast : mPast ≤ mΩ)
    (hp2_meas : ∀ T, Measurable[mPast] (p2 T))
    (hind_past_U : Indep mPast (⨆ j : ℕ, MeasurableSpace.comap (U j) inferInstance) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
        |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
          (1 / 4 + p2 T ω / 2)|})
      atTop (𝓝 0) := by
  let _ : MeasurableSpace Ω := mΩ
  have hep1 :=
    ep1_pullCount_tendsto_half hep1_meas hep1_law hep1_indep 0 (by positivity : 0 < ε / 4)
  have hep2 := ep2_pullCount_sub_prob_tendsto (ep1Act := ep1Act) hp2_bounds hU_meas hU_law
    hU_indep hmPast hp2_meas hind_past_U (by positivity : 0 < ε / 4)
  rw [Metric.tendsto_nhds]; intro η hη
  filter_upwards [hep1.eventually (gt_mem_nhds (by positivity : 0 < η / 2)),
    hep2.eventually (gt_mem_nhds (by positivity : 0 < η / 2)),
    tendsto_half_div_self.eventually
      (Metric.ball_mem_nhds (1 / 2) (by positivity : 0 < min (1 / 2) (ε / 4))),
    tendsto_sub_half_div_self.eventually
      (Metric.ball_mem_nhds (1 / 2) (by positivity : 0 < min (1 / 2) (ε / 4))),
    eventually_ge_atTop 2] with T h1 h2 hq1 hq2 hT2
  let m₁ : ℕ := T / 2
  let m₂ : ℕ := T - T / 2
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hT2)
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hT2 (by decide))
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let E₁ : Set Ω := {ω | ε / 4 ≤ |(pullCount ep1Act 0 m₁ ω : ℝ) / (m₁ : ℝ) - 1 / 2|}
  let E₂ : Set Ω := {ω | ε / 4 ≤ |((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
    pullCount ep1Act 0 m₁ ω : ℕ) : ℝ) / (m₂ : ℝ) - p2 T ω|}
  have hsub : {ω | ε ≤ |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
      (1 / 4 + p2 T ω / 2)|} ⊆ E₁ ∪ E₂ := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, E₁, E₂] at hnot hω
    have hsplit : (pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) =
        (pullCount ep1Act 0 m₁ ω : ℝ) +
          ((pullCount (batchedAct p2 ep1Act U T) 0 T ω - pullCount ep1Act 0 m₁ ω : ℕ) : ℝ) := by
      have htot := pullCount_batchedAct_total p2 ep1Act U T ω
      exact_mod_cast (show pullCount (batchedAct p2 ep1Act U T) 0 T ω =
        pullCount ep1Act 0 m₁ ω +
          (pullCount (batchedAct p2 ep1Act U T) 0 T ω - pullCount ep1Act 0 m₁ ω) by
        dsimp [m₁]; omega)
    have hid : (pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
        (1 / 4 + p2 T ω / 2) =
        ((m₁ : ℝ) / (T : ℝ)) * ((pullCount ep1Act 0 m₁ ω : ℝ) / (m₁ : ℝ) - 1 / 2) +
        (((m₁ : ℝ) / (T : ℝ) - 1 / 2) * (1 / 2)) +
        (((m₂ : ℝ) / (T : ℝ)) * (((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
            pullCount ep1Act 0 m₁ ω : ℕ) : ℝ) / (m₂ : ℝ) - p2 T ω) +
        (((m₂ : ℝ) / (T : ℝ) - 1 / 2) * p2 T ω)) := by
      rw [hsplit]; field_simp [hT_pos.ne', hm₁_pos.ne', hm₂_pos.ne']; ring
    rw [Real.dist_eq] at hq1 hq2
    have hq1_le : (m₁ : ℝ) / (T : ℝ) ≤ 1 := by
      linarith [(abs_lt.mp hq1).2, min_le_left (1 / 2) (ε / 4)]
    have hq2_le : (m₂ : ℝ) / (T : ℝ) ≤ 1 := by
      linarith [(abs_lt.mp hq2).2, min_le_left (1 / 2) (ε / 4)]
    have hp2_abs : |p2 T ω| ≤ 1 := by
      rw [abs_of_nonneg (hp2_bounds T ω).1]; exact (hp2_bounds T ω).2
    have h1 : |((m₁ : ℝ) / (T : ℝ)) *
        ((pullCount ep1Act 0 m₁ ω : ℝ) / (m₁ : ℝ) - 1 / 2)| < ε / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hq1_le (abs_nonneg _)).trans_lt (by linarith [hnot.1])
    have h2' : |((m₁ : ℝ) / (T : ℝ) - 1 / 2) * (1 / 2)| < (ε / 4) * (1 / 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [lt_of_lt_of_le hq1 (min_le_right _ _)]
    have h3 : |((m₂ : ℝ) / (T : ℝ)) * (((pullCount (batchedAct p2 ep1Act U T) 0 T ω -
        pullCount ep1Act 0 m₁ ω : ℕ) : ℝ) / (m₂ : ℝ) - p2 T ω)| < ε / 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hq2_le (abs_nonneg _)).trans_lt (by linarith [hnot.2])
    have h4 : |((m₂ : ℝ) / (T : ℝ) - 1 / 2) * p2 T ω| < ε / 4 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hp2_abs (abs_nonneg _)).trans_lt
        (by linarith [lt_of_lt_of_le hq2 (min_le_right _ _)])
    have hbd : |(pullCount (batchedAct p2 ep1Act U T) 0 T ω : ℝ) / (T : ℝ) -
        (1 / 4 + p2 T ω / 2)| < ε := by
      rw [hid]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))).trans_lt
        (by linarith)
    exact not_le_of_gt hbd hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- General instability criterion: if a sequence of arm-0 pull counts `nPull T 0` visits two
separated proportion neighborhoods `[c₁ - δ, c₁ + δ]` and `[c₂ - δ, c₂ + δ]` (`0 ≤ c₁ < c₂`)
with strictly positive asymptotic lower probability, then the bandit policy is not stable. -/
theorem instability_of_two_asymptotic_limits {P : Measure Ω} [IsProbabilityMeasure P]
    {nPull : ℕ → Fin 2 → Ω → ℕ} {c₁ c₂ p₀ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ < c₂) (hp₀ : 0 < p₀)
    (h1 : ∀ δ > 0, ∀ᶠ T in atTop, p₀ ≤ P.real {ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c₁| ≤ δ})
    (h2 : ∀ δ > 0, ∀ᶠ T in atTop, p₀ ≤ P.real {ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c₂| ≤ δ}) :
    ¬ IsStableBandit P nPull := by
  intro hstab
  rcases (isStableBandit_iff P nPull).mp hstab with ⟨nStar, hnStar, hconv⟩
  let δ : ℝ := (c₂ - c₁) / 8
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let η : ℝ := min (1 / 4) ((c₂ - c₁) / (4 * (c₁ + c₂ + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hconv0 := (hconv 0 η hη).eventually (gt_mem_nhds (half_pos hp₀))
  obtain ⟨T, hT1, hT2, hTc, hnT, hT_pos⟩ := ((h1 δ hδ).and ((h2 δ hδ).and
    (hconv0.and (((hnStar 0).eventually (eventually_gt_atTop (0 : ℝ))).and
      (eventually_ge_atTop 1))))).exists
  have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hex_good : ∀ c : ℝ,
      p₀ ≤ P.real {ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c| ≤ δ} →
      ({ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c| ≤ δ} ∩
        {ω | |(nPull T 0 ω : ℝ) / nStar 0 T - 1| < η}).Nonempty := by
    intro c hc_prob
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : {ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c| ≤ δ} ⊆
        {ω | η ≤ |(nPull T 0 ω : ℝ) / nStar 0 T - 1|} := fun ω hω ↦ by
      by_contra hnot
      have hlt : |(nPull T 0 ω : ℝ) / nStar 0 T - 1| < η := not_le.mp hnot
      have hmem : ω ∈ {ω | |(nPull T 0 ω : ℝ) / (T : ℝ) - c| ≤ δ} ∩
          {ω | |(nPull T 0 ω : ℝ) / nStar 0 T - 1| < η} := ⟨hω, hlt⟩
      rw [hemp] at hmem; exact hmem
    linarith [hc_prob.trans ((measureReal_mono hdisj).trans hTc.le)]
  rcases hex_good c₁ hT1 with ⟨ω₁, hω₁c, hω₁s⟩
  rcases hex_good c₂ hT2 with ⟨ω₂, hω₂c, hω₂s⟩
  simp only [Set.mem_ofPred_eq] at hω₁c hω₁s hω₂c hω₂s
  have h1s : 1 - η < (nPull T 0 ω₁ : ℝ) / nStar 0 T := by linarith [(abs_lt.mp hω₁s).1]
  have h1c : (nPull T 0 ω₁ : ℝ) / (T : ℝ) ≤ c₁ + δ := by linarith [(abs_le.mp hω₁c).2]
  have hub : (1 - η) * nStar 0 T ≤ (c₁ + δ) * (T : ℝ) := by
    linarith [(lt_div_iff₀ hnT).mp h1s, (div_le_iff₀ hT_posR).mp h1c]
  have h2s : (nPull T 0 ω₂ : ℝ) / nStar 0 T < 1 + η := by linarith [(abs_lt.mp hω₂s).2]
  have h2c : c₂ - δ ≤ (nPull T 0 ω₂ : ℝ) / (T : ℝ) := by linarith [(abs_le.mp hω₂c).1]
  have hlb : (c₂ - δ) * (T : ℝ) ≤ (1 + η) * nStar 0 T := by
    linarith [(div_lt_iff₀ hnT).mp h2s, (le_div_iff₀ hT_posR).mp h2c]
  have hη_le2 : η * (c₁ + c₂ + 1) ≤ (c₂ - c₁) / 4 := by
    have hpos : (0 : ℝ) < c₁ + c₂ + 1 := by linarith
    calc η * (c₁ + c₂ + 1)
        ≤ ((c₂ - c₁) / (4 * (c₁ + c₂ + 1))) * (c₁ + c₂ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
      _ = (c₂ - c₁) / 4 := by field_simp [hpos.ne']
  have hgap : (1 + η) * (c₁ + δ) < (1 - η) * (c₂ - δ) := by
    have hdiff : (1 - η) * (c₂ - δ) - (1 + η) * (c₁ + δ) =
        (c₂ - c₁) - 2 * δ - η * (c₁ + c₂) := by ring
    have h1 : η * (c₁ + c₂) ≤ η * (c₁ + c₂ + 1) := by nlinarith [hη]
    nlinarith [hdiff, h1, hη_le2, show 2 * δ = (c₂ - c₁) / 4 by dsimp [δ]; ring]
  have h1_sub_η : 0 ≤ 1 - η := by
    have := min_le_left (1 / 4 : ℝ) ((c₂ - c₁) / (4 * (c₁ + c₂ + 1)))
    linarith
  have hmul_ub := mul_le_mul_of_nonneg_left hub (by linarith : 0 ≤ 1 + η)
  have hmul_lb := mul_le_mul_of_nonneg_left hlb h1_sub_η
  nlinarith [mul_lt_mul_of_pos_right hgap hT_posR]

/-- Lipschitz bound `|exp(-a) - exp(-b)| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h3 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab), h2]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.exp_le_one_iff.mpr (by linarith))).trans h3

/-- Uniform convergence of characteristic functions of normalized i.i.d. partial sums
`√(r / m₂) * S_r` over `0 ≤ r ≤ m₂`. -/
theorem charFun_normSum_uniform_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {ν₀ : Measure ℝ}
    (hX_law : ∀ j, HasLaw (X j) ν₀ P) (hX_indep : iIndepFun X P)
    (hX_memLp : MemLp (X 0) 2 P) (hX_mean : ∫ ω, X 0 ω ∂P = 0) (hX_var : Var[X 0; P] = 1)
    (t : ℝ) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m₂ ≥ M, ∀ r ≤ m₂,
      ‖(∫ ω, Complex.exp (Complex.I * ↑(√((r : ℝ) / (m₂ : ℝ)) * t) *
          ↑((√(r : ℝ))⁻¹ * ∑ i ∈ Finset.range r, X i ω)) ∂P) -
        Complex.exp (-(((r : ℝ) / (m₂ : ℝ) * t ^ 2 / 2 : ℝ) : ℂ))‖ < ε := by
  let S : ℕ → Ω → ℝ := fun m ω ↦ (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, X i ω
  let φ : ℕ → ℝ → ℂ := fun m s ↦ ∫ ω, Complex.exp (Complex.I * ↑s * ↑(S m ω)) ∂P
  have hX_memLp_i : ∀ i, MemLp (X i) 2 P := fun i ↦
    ((hX_law i).identDistrib (hX_law 0)).symm.memLp_snd hX_memLp
  have hS_sq : ∀ m, ∫ ω, (S m ω) ^ 2 ∂P ≤ 1 := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [S]
    · have hS_meas : MemLp (S m) 2 P := by
        simpa [S] using (MeasureTheory.memLp_finsetSum (Finset.range m)
          fun i _ ↦ hX_memLp_i i).const_mul (√(m : ℝ))⁻¹
      have hS_mean : ∫ ω, S m ω ∂P = 0 := by
        have hXi : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦
          ((hX_law i).identDistrib (hX_law 0)).integral_eq.trans hX_mean
        simp only [S]
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ ↦ (hX_memLp_i i).integrable one_le_two]
        simp [hXi]
      have hS_var : Var[S m; P] = 1 := by
        rw [show S m = fun ω ↦ (√(m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, X i ω from rfl,
          variance_const_mul,
          show (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) = ∑ i ∈ Finset.range m, X i by ext; simp,
          IndepFun.variance_sum (fun i _ ↦ hX_memLp_i i)
            (fun i _ j _ hij ↦ hX_indep.indepFun hij)]
        have hVi : ∀ i, Var[X i; P] = 1 := fun i ↦
          ((hX_law i).identDistrib (hX_law 0)).variance_eq.trans hX_var
        simp [hVi, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m),
          inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hm)]
      rw [← variance_of_integral_eq_zero hS_meas.aemeasurable hS_mean, hS_var]
  have hφ_lip : ∀ m s₁ s₂, ‖φ m s₁ - φ m s₂‖ ≤ |s₁ - s₂| := fun m s₁ s₂ ↦ by
    have h_ae : (fun ω ↦ Complex.exp (Complex.I * ↑s₁ * ↑(S m ω)) -
        Complex.exp (Complex.I * ↑s₂ * ↑(S m ω))) = fun ω ↦ Complex.exp
          (Complex.I * ↑s₂ * ↑(S m ω)) *
          (Complex.exp (Complex.I * ↑((s₁ - s₂) * S m ω)) - 1) := by
      ext ω; rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf
    have hSm : MemLp (S m) 2 P := (MeasureTheory.memLp_finsetSum (Finset.range m)
      fun i _ ↦ hX_memLp_i i).const_mul _
    have h_int : ∀ s : ℝ, Integrable (fun ω ↦ Complex.exp (Complex.I * ↑s * ↑(S m ω))) P :=
      fun s ↦ Integrable.of_bound (Complex.continuous_exp.measurable.comp_aemeasurable
        (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
          hSm.aemeasurable))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [show Complex.I * ↑s * ↑(S m ω) = ↑(s * S m ω) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
    have h_rhs_int : Integrable (fun ω ↦ (1 + (S m ω) ^ 2) / 2) P :=
      ((integrable_const (1 : ℝ)).add hSm.integrable_sq).div_const 2
    rw [show φ m s₁ - φ m s₂ = ∫ ω, (Complex.exp (Complex.I * ↑s₁ * ↑(S m ω)) -
          Complex.exp (Complex.I * ↑s₂ * ↑(S m ω))) ∂P from
        (integral_sub (h_int s₁) (h_int s₂)).symm]
    calc ‖∫ ω, (Complex.exp (Complex.I * ↑s₁ * ↑(S m ω)) -
          Complex.exp (Complex.I * ↑s₂ * ↑(S m ω))) ∂P‖
        ≤ ∫ ω, ‖Complex.exp (Complex.I * ↑s₁ * ↑(S m ω)) -
            Complex.exp (Complex.I * ↑s₂ * ↑(S m ω))‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |s₁ - s₂| * |S m ω| ∂P := integral_mono_of_nonneg (ae_of_all _ fun _ ↦
          norm_nonneg _) (((hSm.integrable one_le_two).abs).const_mul _) (ae_of_all _ fun ω ↦ by
            dsimp only
            rw [congrFun h_ae ω, norm_mul, show Complex.I * ↑s₂ * ↑(S m ω) =
                ↑(s₂ * S m ω) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
              (by rw [Real.norm_eq_abs, abs_mul]))
      _ = |s₁ - s₂| * ∫ ω, |S m ω| ∂P := integral_const_mul _ _
      _ ≤ |s₁ - s₂| * 1 := mul_le_mul_of_nonneg_left (by
          have hle := integral_mono (hSm.integrable one_le_two).abs h_rhs_int fun ω ↦ by
            linarith [sq_nonneg (|S m ω| - 1), sq_abs (S m ω)]
          rw [integral_div, integral_add (integrable_const _) hSm.integrable_sq,
            integral_const, probReal_univ, one_smul] at hle
          linarith [hS_sq m]) (abs_nonneg _)
      _ = |s₁ - s₂| := mul_one _
  have hφ_pt : ∀ s : ℝ,
      Tendsto (fun m ↦ φ m s) atTop (𝓝 (Complex.exp (-((s ^ 2 / 2 : ℝ) : ℂ)))) := fun s ↦ by
    have hclt : TendstoInDistribution S atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
      (tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := (id : ℝ → ℝ))
        (P' := gaussianReal 0 1) (by simp [hX_var]) hX_memLp hX_indep
        (fun j ↦ (hX_law j).identDistrib (hX_law 0))).congr
        (fun m ↦ Eventually.of_forall fun ω ↦ by simp [S, hX_mean])
        (Eventually.of_forall fun _ ↦ rfl)
    have hcf := hclt.tendsto_charFun s
    rw [Measure.map_id, charFun_gaussianReal] at hcf
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul] at hcf
    rw [show -(((s ^ 2 / 2 : ℝ) : ℂ)) = -(↑s ^ 2 / 2) by push_cast; rfl]
    refine hcf.congr' (Eventually.of_forall fun m ↦ ?_)
    have hSm : AEMeasurable (S m) P := (Finset.aemeasurable_fun_sum _ fun i _ ↦
      (hX_law i).aemeasurable).const_mul _
    rw [charFun_apply_real, integral_map hSm (by fun_prop)]
    congr 1; ext ω; ring_nf
  intro ε hε
  let δ : ℝ := min (1 / 2) (min (ε / (8 * (t ^ 2 + 1))) ((ε / (8 * (|t| + 1))) ^ 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (sq_pos_of_pos (by positivity)))
  have hδ_t2 : δ * t ^ 2 / 2 < ε / 4 := by
    have h2 : δ * (t ^ 2 + 1) ≤ ε / 8 := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (min_le_left _ _)) (by positivity)).trans_eq
      (by field_simp [show (0 : ℝ) < t ^ 2 + 1 by positivity])
    nlinarith [sq_nonneg t]
  have hsqrt_δ : √δ * |t| < ε / 4 := by
    have h2 : √δ * (|t| + 1) ≤ ε / 8 := (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans (min_le_right _ _)⟩)
      (by positivity)).trans_eq (by field_simp [show (0 : ℝ) < |t| + 1 by positivity])
    nlinarith [abs_nonneg t, Real.sqrt_nonneg δ]
  let L : ℕ := ⌈16 * (|t| + 1) ^ 2 / ε⌉₊ + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let sGrid : ℕ → ℝ := fun j ↦ -|t| + (j : ℝ) * (2 * |t| / (L : ℝ))
  have h_pt_bound (j : ℕ) : ∃ Mj : ℕ, ∀ m ≥ Mj,
      ‖φ m (sGrid j) - Complex.exp (-((sGrid j ^ 2 / 2 : ℝ) : ℂ))‖ < ε / 4 := by
    simpa only [Complex.dist_eq] using eventually_atTop.mp ((hφ_pt (sGrid j)).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  choose Mfun hMfun using h_pt_bound
  let M₀ : ℕ := (Finset.range (L + 1)).sup Mfun
  refine ⟨max 1 ⌈(M₀ : ℝ) / δ⌉₊, fun m₂ hm₂ r hr ↦ ?_⟩
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide)
    ((le_max_left 1 _).trans hm₂))
  let q : ℝ := (r : ℝ) / (m₂ : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hm₂_pos).mpr (Nat.cast_le.mpr hr)
  let s : ℝ := √q * t
  change ‖φ r s - Complex.exp (-((q * t ^ 2 / 2 : ℝ) : ℂ))‖ < ε
  rcases le_or_gt (r : ℝ) (δ * (m₂ : ℝ)) with hsmall | hlarge
  · have hq_le : q ≤ δ := (div_le_iff₀ hm₂_pos).mpr hsmall
    have hs_abs : |s| < ε / 4 := by
      rw [show |s| = √q * |t| by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]]
      exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq_le) (abs_nonneg _)).trans_lt hsqrt_δ
    have h1 : ‖φ r s - 1‖ < ε / 4 := by
      have hφ0 : φ r 0 = 1 := by simp [φ, probReal_univ]
      rw [← hφ0]; exact (hφ_lip r s 0).trans_lt (by simpa using hs_abs)
    have h2 : ‖(1 : ℂ) - Complex.exp (-((q * t ^ 2 / 2 : ℝ) : ℂ))‖ < ε / 4 := by
      rw [show (1 : ℂ) = ↑(Real.exp (-0)) by simp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_exp_neg_sub_exp_neg_le le_rfl (by positivity)).trans_lt (by
        rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg t, hq_le, hδ_t2])
    exact (norm_sub_le_norm_sub_add_norm_sub _ (1 : ℂ) _).trans_lt (by linarith)
  · have hr_ge : M₀ ≤ r := by
      have h1 : (M₀ : ℝ) / δ ≤ (m₂ : ℝ) := Nat.ceil_le.mp ((le_max_right 1 _).trans hm₂)
      have h2 : (M₀ : ℝ) ≤ (r : ℝ) :=
        (((div_le_iff₀ hδ).mp h1).trans_lt (mul_comm (m₂ : ℝ) δ ▸ hlarge)).le
      exact Nat.cast_le.mp h2
    have h_step : 2 * |t| / (L : ℝ) < ε / (8 * (|t| + 1)) := by
      have hL_ge : 16 * (|t| + 1) ^ 2 / ε < (L : ℝ) := by
        have := Nat.le_ceil (16 * (|t| + 1) ^ 2 / ε)
        exact_mod_cast (by linarith : (16 * (|t| + 1) ^ 2 / ε : ℝ) <
          (⌈16 * (|t| + 1) ^ 2 / ε⌉₊ : ℝ) + 1)
      rw [div_lt_iff₀ hL_pos]
      have hmul := mul_lt_mul_of_pos_left hL_ge (by positivity : 0 < ε / (8 * (|t| + 1)))
      have hcalc : ε / (8 * (|t| + 1)) * (16 * (|t| + 1) ^ 2 / ε) = 2 * (|t| + 1) := by
        field_simp [hε.ne', show (0 : ℝ) < |t| + 1 by positivity]; ring
      linarith
    have hs_mem : s ∈ Set.Icc (-|t|) |t| := abs_le.mp (by
      rw [show |s| = √q * |t| by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hq1))
    have hex_j : ∃ j ≤ L, |s - sGrid j| ≤ 2 * |t| / (L : ℝ) := by
      by_cases ht0 : t = 0
      · exact ⟨0, Nat.zero_le L, by simp [s, sGrid, ht0]⟩
      · have h_step_pos : 0 < 2 * |t| / (L : ℝ) := by positivity
        let j : ℕ := min L ⌊(s + |t|) / (2 * |t| / (L : ℝ))⌋₊
        refine ⟨j, min_le_left _ _, ?_⟩
        have hfl_nn : 0 ≤ (s + |t|) / (2 * |t| / (L : ℝ)) :=
          div_nonneg (by linarith [hs_mem.1]) h_step_pos.le
        have hfl_le : (⌊(s + |t|) / (2 * |t| / (L : ℝ))⌋₊ : ℝ) ≤ (L : ℝ) := by
          refine (Nat.floor_le hfl_nn).trans ?_; rw [div_le_iff₀ h_step_pos]
          have hL_id : (L : ℝ) * (2 * |t| / (L : ℝ)) = 2 * |t| := by field_simp [hL_pos.ne']
          linarith [hs_mem.2]
        rw [show j = ⌊(s + |t|) / (2 * |t| / (L : ℝ))⌋₊ from
          min_eq_right (by exact_mod_cast hfl_le)]
        dsimp [sGrid]
        have h1 := (le_div_iff₀ h_step_pos).mp (Nat.floor_le hfl_nn)
        have h2 := (div_lt_iff₀ h_step_pos).mp
          (Nat.lt_floor_add_one ((s + |t|) / (2 * |t| / (L : ℝ))))
        rw [abs_le]; constructor <;> nlinarith
    rcases hex_j with ⟨j, hjL, hjs⟩
    have hsj_abs : |sGrid j| ≤ |t| := by
      dsimp [sGrid]
      have h1 : (j : ℝ) * (2 * |t| / (L : ℝ)) ≤ (L : ℝ) * (2 * |t| / (L : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjL) (by positivity)
      have h2 : (L : ℝ) * (2 * |t| / (L : ℝ)) = 2 * |t| := by field_simp [hL_pos.ne']
      rw [abs_le]; constructor <;>
        nlinarith [div_nonneg (mul_nonneg two_pos.le (abs_nonneg t)) hL_pos.le]
    have hsq_diff : |s ^ 2 / 2 - sGrid j ^ 2 / 2| < ε / 4 := by
      rw [show s ^ 2 / 2 - sGrid j ^ 2 / 2 = ((s + sGrid j) / 2) * (s - sGrid j) by ring, abs_mul]
      have hsum_le : |(s + sGrid j) / 2| ≤ |t| := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos]
        exact (abs_add_le _ _).trans (by linarith [abs_le.mpr hs_mem, abs_le.mp hsj_abs])
      calc |(s + sGrid j) / 2| * |s - sGrid j|
          ≤ (|t| + 1) * (2 * |t| / (L : ℝ)) := mul_le_mul (hsum_le.trans (by linarith)) hjs
              (abs_nonneg _) (by positivity)
        _ < (|t| + 1) * (ε / (8 * (|t| + 1))) := mul_lt_mul_of_pos_left h_step (by positivity)
        _ = ε / 8 := by field_simp [show (0 : ℝ) < |t| + 1 by positivity]
        _ < ε / 4 := by linarith
    have h1 : ‖φ r s - φ r (sGrid j)‖ < ε / 4 :=
      (hφ_lip r s (sGrid j)).trans_lt (hjs.trans_lt (h_step.trans_le (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [abs_nonneg t])))
    have h2 : ‖φ r (sGrid j) - Complex.exp (-((sGrid j ^ 2 / 2 : ℝ) : ℂ))‖ < ε / 4 :=
      hMfun j r
        (le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hjL))) hr_ge)
    have h3 : ‖Complex.exp (-((sGrid j ^ 2 / 2 : ℝ) : ℂ)) -
        Complex.exp (-((q * t ^ 2 / 2 : ℝ) : ℂ))‖ < ε / 4 := by
      have hqt : q * t ^ 2 / 2 = s ^ 2 / 2 := by dsimp [s]; rw [mul_pow, Real.sq_sqrt hq0]
      rw [hqt, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      exact (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans_lt hsq_diff
    linarith [norm_sub_le_norm_sub_add_norm_sub (φ r s) (φ r (sGrid j))
        (Complex.exp (-((q * t ^ 2 / 2 : ℝ) : ℂ))),
      norm_sub_le_norm_sub_add_norm_sub (φ r (sGrid j))
        (Complex.exp (-((sGrid j ^ 2 / 2 : ℝ) : ℂ))) (Complex.exp (-((q * t ^ 2 / 2 : ℝ) : ℂ)))]

end EpochConcentration

end Papers.arxiv_2511_18750
