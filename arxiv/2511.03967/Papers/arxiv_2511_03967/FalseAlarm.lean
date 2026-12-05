module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuxia Chen, Sean Moushegian, Vahid Tarokh,
   Taposh Banerjee, "Score-Based Quickest Change Detection and Fault Identification for
   Multi-Stream Signals", arXiv:2511.03967 (v1), https://arxiv.org/abs/2511.03967. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.HyvarinenScore
public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2511_03967.Defs
public import Papers.arxiv_2511_03967.ProblemFormulation

import PaperLib.Statistics.Sequential.Ville
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence of the SCUSUM Multiplier and Pre-Change False-Alarm Analysis

This module formalizes Lemma 1 (existence and dichotomy of the positive SCUSUM multiplier
`λ_i`), the normalized exponential likelihood martingale `G_i(n)`, the channel-wise
Shiryaev–Roberts process `A_i(n)` and multi-channel Shiryaev–Roberts stopping time `T'(b)`, and
Theorem 1 (`E_∞[T(b)] ≥ e^b / |ℐ|`) with its logarithmic false-alarm calibration and
single-stream specialization from Sections IV and V-B of Chen, Moushegian, Tarokh, and Banerjee
(`arXiv:2511.03967v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_03967.integrable_exp_mul_scoreDiff_of_le_zero`,
  `Papers.arxiv_2511_03967.integral_exp_mul_scoreDiff_lt_one_of_prob_le_zero_eq_one`,
  `Papers.arxiv_2511_03967.exists_scusumMultiplier_of_mgf_ge_one`,
  `Papers.arxiv_2511_03967.exists_scusumMultiplier_of_prob_le_zero_lt_one`,
  `Papers.arxiv_2511_03967.integral_exp_channelIncrement_eq_one`.
- `Papers.arxiv_2511_03967.normalizedExpLikelihood`,
  `Papers.arxiv_2511_03967.martingale_normalizedExpLikelihood`,
  `Papers.arxiv_2511_03967.integral_normalizedExpLikelihood`.
- `Papers.arxiv_2511_03967.channelSRStat`,
  `Papers.arxiv_2511_03967.martingale_channelSRStat_sub_nat`,
  `Papers.arxiv_2511_03967.martingale_sum_channelSRStat_sub`,
  `Papers.arxiv_2511_03967.multiChannelSRStoppingTime`,
  `Papers.arxiv_2511_03967.multiChannelSRStoppingTime_le_minScusumStoppingTime`.
- `Papers.arxiv_2511_03967.ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime`,
  `Papers.arxiv_2511_03967.ofReal_exp_div_card_le_lintegral_minScusumStoppingTime`,
  `Papers.arxiv_2511_03967.exp_div_card_le_integral_untopA_minScusumStoppingTime`,
  `Papers.arxiv_2511_03967.minScusum_mem_falseAlarmClass`,
  `Papers.arxiv_2511_03967.ofReal_inv_le_lintegral_channelStoppingTime_unit`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_03967

private lemma natCast_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | n + 1 => by rw [Nat.cast_succ, natCast_eq_some n]; rfl

private lemma stronglyMeasurable_div_const {Ω : Type*} {m : MeasurableSpace Ω} {u : Ω → ℝ}
    (hu : StronglyMeasurable[m] u) (c : ℝ) : StronglyMeasurable[m] (fun ω ↦ u ω / c) := by
  simp_rw [div_eq_mul_inv]; exact hu.mul_const c⁻¹

/-! ### Lemma 1: Existence and dichotomy of the positive SCUSUM multiplier `λ_i` -/

section ExistLambda
variable {ι : Type*} [Fintype ι] {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
  {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

private lemma ae_nonpos_of_prob_le_zero_eq_one (hM : IsChangePointFamily f g X P_inf P_cp)
    {i : ι} {n : ℕ} (hle : P_inf {ω | scoreDiff f g i (X i n ω) ≤ 0} = 1) :
    ∀ᵐ ω ∂P_inf, scoreDiff f g i (X i n ω) ≤ 0 := by
  have := hM.prob_inf
  have hm : MeasurableSet {ω | scoreDiff f g i (X i n ω) ≤ 0} :=
    ((measurable_scoreDiff f g i).comp (hM.measurable_obs i n)) measurableSet_Iic
  rw [ae_iff]; exact (prob_compl_eq_zero_iff hm).mpr hle

/-- If `scoreDiff f g i (X i n ·) ≤ 0` almost surely under `P_inf`, then
`exp (lam * scoreDiff f g i (X i n ·))` is `P_inf`-integrable for every `0 < lam`. -/
theorem integrable_exp_mul_scoreDiff_of_le_zero (hM : IsChangePointFamily f g X P_inf P_cp)
    {i : ι} {n : ℕ} (hle : P_inf {ω | scoreDiff f g i (X i n ω) ≤ 0} = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun ω ↦ Real.exp (lam * scoreDiff f g i (X i n ω))) P_inf := by
  have := hM.prob_inf
  have hm : Measurable (fun ω ↦ Real.exp (lam * scoreDiff f g i (X i n ω))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_scoreDiff f g i).comp (hM.measurable_obs i n)))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonpos_of_prob_le_zero_eq_one hM hle] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hlam.le hω

/-- Lemma 1, Case (b): if `P_inf {U_i ≤ 0} = 1` and `0 < D_F(f_i ‖ g_i)`, then
`E_∞[exp (lam * U_i)] < 1` for every `0 < lam`. -/
theorem integral_exp_mul_scoreDiff_lt_one_of_prob_le_zero_eq_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι} {n : ℕ}
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i))
    (hle : P_inf {ω | scoreDiff f g i (X i n ω) ≤ 0} = 1) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (lam * scoreDiff f g i (X i n ω)) ∂P_inf < 1 := by
  have := hM.prob_inf
  have hae_le := ae_nonpos_of_prob_le_zero_eq_one hM hle
  have hpos_lt : 0 < P_inf {ω | scoreDiff f g i (X i n ω) < 0} := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    have hae_ge : ∀ᵐ ω ∂P_inf, 0 ≤ scoreDiff f g i (X i n ω) := by
      rw [ae_iff]; simpa [not_le] using h0
    have hint0 : ∫ ω, scoreDiff f g i (X i n ω) ∂P_inf = 0 :=
      integral_eq_zero_of_ae (hae_le.and hae_ge |>.mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2)
    rw [integral_scoreDiff_inf hM hff hfg n] at hint0; linarith
  let φ : Ω → ℝ := fun ω ↦ 1 - Real.exp (lam * scoreDiff f g i (X i n ω))
  have hint_exp := integrable_exp_mul_scoreDiff_of_le_zero hM hle hlam
  have hφ_int : Integrable φ P_inf := (integrable_const (1 : ℝ)).sub hint_exp
  have hφ_nn : 0 ≤ᵐ[P_inf] φ := hae_le.mono fun _ hω ↦
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le hω))
  have hsub : {ω | scoreDiff f g i (X i n ω) < 0} ⊆ Function.support φ := fun ω hω ↦ by
    simp only [Function.mem_support, φ, ne_eq, sub_eq_zero]
    exact (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hlam hω)).ne'
  have hpos_int : 0 < ∫ ω, φ ω ∂P_inf :=
    (integral_pos_iff_support_of_nonneg_ae hφ_nn hφ_int).mpr
      (lt_of_lt_of_le hpos_lt (measure_mono hsub))
  have hφ_eq : ∫ ω, φ ω ∂P_inf = 1 - ∫ ω, Real.exp (lam * scoreDiff f g i (X i n ω)) ∂P_inf := by
    dsimp only [φ]
    rw [integral_sub (integrable_const (1 : ℝ)) hint_exp, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  linarith

private lemma norm_exp_mul_le_one_add {t₀ t u : ℝ} (ht0 : 0 ≤ t) (htt₀ : t ≤ t₀) :
    ‖Real.exp (t * u)‖ ≤ 1 + Real.exp (t₀ * u) := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_or_gt u 0 with hu | hu
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hu)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htt₀ hu.le)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma integrable_exp_mul_of_mem_Icc {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → ℝ} (hU_meas : Measurable U) {t₀ t : ℝ} (ht0 : 0 ≤ t) (htt₀ : t ≤ t₀)
    (ht₀_int : Integrable (fun ω ↦ Real.exp (t₀ * U ω)) P) :
    Integrable (fun ω ↦ Real.exp (t * U ω)) P :=
  ((integrable_const (1 : ℝ)).add ht₀_int).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul hU_meas)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ norm_exp_mul_le_one_add ht0 htt₀)

private lemma continuousOn_integral_exp_mul {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → ℝ} (hU_meas : Measurable U) {t₀ : ℝ}
    (ht₀_int : Integrable (fun ω ↦ Real.exp (t₀ * U ω)) P) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, Real.exp (t * U ω) ∂P) (Set.Icc 0 t₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u t hu ↦ ?_
  have ht_val := continuous_subtype_val.continuousAt.tendsto.comp hu
  exact tendsto_integral_of_dominated_convergence (fun ω ↦ 1 + Real.exp (t₀ * U ω))
    (fun _ ↦ (Real.continuous_exp.measurable.comp
      (measurable_const.mul hU_meas)).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).add ht₀_int)
    (fun k ↦ Eventually.of_forall fun _ ↦
      norm_exp_mul_le_one_add (u k).2.1 (u k).2.2)
    (Eventually.of_forall fun ω ↦
      Real.continuous_exp.continuousAt.tendsto.comp (ht_val.mul_const (U ω)))

private lemma exists_pos_lt_integral_exp_mul_lt_one {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ} (hU_meas : Measurable U) (hU_int : Integrable U P)
    (hU_neg : ∫ ω, U ω ∂P < 0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀_int : Integrable (fun ω ↦ Real.exp (t₀ * U ω)) P) :
    ∃ t₁ ∈ Set.Ioo 0 t₀, ∫ ω, Real.exp (t₁ * U ω) ∂P < 1 := by
  let B : Ω → ℝ := fun ω ↦ |U ω| + |(Real.exp (t₀ * U ω) - 1) / t₀|
  have hB_int : Integrable B P :=
    hU_int.abs.add (((ht₀_int.sub (integrable_const (1 : ℝ))).div_const t₀).abs)
  have hF_meas : ∀ᶠ t in 𝓝[Set.Ioo 0 t₀] (0 : ℝ),
      AEStronglyMeasurable (fun ω ↦ (Real.exp (t * U ω) - 1) / t) P :=
    Eventually.of_forall fun t ↦ (((Real.continuous_exp.measurable.comp
      (measurable_const.mul hU_meas)).sub measurable_const).div_const t).aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝[Set.Ioo 0 t₀] (0 : ℝ),
      ∀ᵐ ω ∂P, ‖(Real.exp (t * U ω) - 1) / t‖ ≤ B ω := by
    refine eventually_nhdsWithin_of_forall fun t ht ↦ Eventually.of_forall fun ω ↦ ?_
    have hlow : U ω ≤ (Real.exp (t * U ω) - 1) / t := by
      rw [le_div_iff₀ ht.1]; linarith [Real.add_one_le_exp (t * U ω)]
    have hupp : (Real.exp (t * U ω) - 1) / t ≤ (Real.exp (t₀ * U ω) - 1) / t₀ := by
      let s : ℝ := t / t₀
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t₀ * U ω))
        (sub_nonneg.mpr ((div_le_one ht₀).mpr ht.2.le)) (div_nonneg ht.1.le ht₀.le)
        (sub_add_cancel 1 s)
      simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one] at hconv
      have harg : s * (t₀ * U ω) = t * U ω := by
        dsimp only [s]; rw [← mul_assoc, div_mul_cancel₀ _ ht₀.ne']
      rw [zero_add, harg] at hconv
      rw [div_le_iff₀ ht.1]
      have hmul : ((Real.exp (t₀ * U ω) - 1) / t₀) * t = s * Real.exp (t₀ * U ω) - s := by
        dsimp only [s]; ring
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have h1 := neg_abs_le (U ω)
    have h2 := le_abs_self ((Real.exp (t₀ * U ω) - 1) / t₀)
    have h3 := abs_nonneg (U ω)
    have h4 := abs_nonneg ((Real.exp (t₀ * U ω) - 1) / t₀)
    dsimp only [B]
    exact ⟨by linarith, by linarith⟩
  have h_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ (Real.exp (t * U ω) - 1) / t)
      (𝓝[Set.Ioo 0 t₀] 0) (𝓝 (U ω)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * U ω)) (U ω) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (0 * U ω)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const (U ω))
    have hsub : Set.Ioo (0 : ℝ) t₀ ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ht.1.ne'
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 hsub)).congr fun t ↦ ?_
    simp [slope_def_field]
  have hev := (tendsto_integral_filter_of_dominated_convergence B hF_meas h_bound hB_int
    h_lim).eventually (Iio_mem_nhds hU_neg)
  have hne : (𝓝[Set.Ioo 0 t₀] (0 : ℝ)).NeBot := by
    rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioo ht₀.ne]; exact ⟨le_rfl, ht₀.le⟩
  obtain ⟨t₁, ht₁_lt, ht₁_mem⟩ :=
    @Filter.Eventually.exists _ _ _ hne (hev.and eventually_mem_nhdsWithin)
  have hcalc : ∫ ω, (Real.exp (t₁ * U ω) - 1) / t₁ ∂P =
      ((∫ ω, Real.exp (t₁ * U ω) ∂P) - 1) / t₁ := by
    rw [integral_div, integral_sub (integrable_exp_mul_of_mem_Icc hU_meas ht₁_mem.1.le
        ht₁_mem.2.le ht₀_int) (integrable_const (1 : ℝ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hcalc, div_lt_iff₀ ht₁_mem.1, zero_mul] at ht₁_lt
  exact ⟨t₁, ht₁_mem, by linarith⟩

/-- Existence of a positive SCUSUM multiplier `λ_i > 0` with `E_∞[exp (λ_i * U_i)] = 1` whenever
the MGF is finite and at least `1` at some `t₀ > 0`. -/
theorem exists_scusumMultiplier_of_mgf_ge_one (hM : IsChangePointFamily f g X P_inf P_cp)
    {i : ι} {n : ℕ} (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀_int : Integrable (fun ω ↦ Real.exp (t₀ * scoreDiff f g i (X i n ω))) P_inf)
    (ht₀_ge : 1 ≤ ∫ ω, Real.exp (t₀ * scoreDiff f g i (X i n ω)) ∂P_inf) :
    ∃ lam : ℝ, 0 < lam ∧
      Integrable (fun ω ↦ Real.exp (lam * scoreDiff f g i (X i n ω))) P_inf ∧
      ∫ ω, Real.exp (lam * scoreDiff f g i (X i n ω)) ∂P_inf = 1 := by
  have := hM.prob_inf
  let U : Ω → ℝ := fun ω ↦ scoreDiff f g i (X i n ω)
  have hU_meas : Measurable U := (measurable_scoreDiff f g i).comp (hM.measurable_obs i n)
  have hU_neg : ∫ ω, U ω ∂P_inf < 0 := by rw [integral_scoreDiff_inf hM hff hfg n]; linarith
  obtain ⟨t₁, ht₁, ht₁_lt⟩ := exists_pos_lt_integral_exp_mul_lt_one hU_meas
    (integrable_scoreDiff_inf hM hff hfg n) hU_neg ht₀ ht₀_int
  have hcont := (continuousOn_integral_exp_mul hU_meas ht₀_int).mono
    (Set.Icc_subset_Icc ht₁.1.le le_rfl)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc ht₁.2.le hcont ⟨ht₁_lt.le, ht₀_ge⟩
  exact ⟨lam, lt_of_lt_of_le ht₁.1 hlam_mem.1,
    integrable_exp_mul_of_mem_Icc hU_meas (ht₁.1.le.trans hlam_mem.1) hlam_mem.2 ht₀_int, hlam_eq⟩

/-- Repaired Lemma 1, Case (a) (`lem:exist_lambda`, `main.tex:930-934`): if `P_inf {U_i ≤ 0} < 1`,
`0 < D_F(f_i ‖ g_i)`, and the positive MGF `E_∞[exp (lam * U_i)]` is finite for all `lam > 0`
(an unstated Case-1 hypothesis required since literal Lemma 1(a) fails without finite MGF; see
the sharp version `exists_scusumMultiplier_of_mgf_ge_one` and `README.md#formalization-notes`), then
there exists
`lam > 0` with `E_∞[exp (lam * U_i)] = 1`. -/
theorem exists_scusumMultiplier_of_prob_le_zero_lt_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι} {n : ℕ}
    (hff : InformationTheory.HasHyvarinenRegularity (f i) (f i))
    (hfg : InformationTheory.HasHyvarinenRegularity (f i) (g i))
    (hDF : 0 < InformationTheory.fisherDivergence (f i) (g i))
    (hlt : P_inf {ω | scoreDiff f g i (X i n ω) ≤ 0} < 1)
    (hmgf : ∀ lam : ℝ, 0 < lam →
      Integrable (fun ω ↦ Real.exp (lam * scoreDiff f g i (X i n ω))) P_inf) :
    ∃ lam : ℝ, 0 < lam ∧
      Integrable (fun ω ↦ Real.exp (lam * scoreDiff f g i (X i n ω))) P_inf ∧
      ∫ ω, Real.exp (lam * scoreDiff f g i (X i n ω)) ∂P_inf = 1 := by
  have := hM.prob_inf
  let U : Ω → ℝ := fun ω ↦ scoreDiff f g i (X i n ω)
  have hU_meas : Measurable U := (measurable_scoreDiff f g i).comp (hM.measurable_obs i n)
  have hpos_gt : 0 < P_inf {ω | 0 < U ω} := by
    have hcomp : {ω | 0 < U ω} = {ω | U ω ≤ 0}ᶜ := by ext ω; simp
    have hS_meas : MeasurableSet {ω | U ω ≤ 0} := hU_meas measurableSet_Iic
    rw [hcomp, prob_compl_eq_one_sub hS_meas]; exact tsub_pos_of_lt hlt
  have hUnion : {ω | 0 < U ω} = ⋃ k : ℕ, {ω | 1 / ((k : ℝ) + 1) ≤ U ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt h; ⟨k, hk.le⟩,
      fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (by positivity) hk⟩
  have hex_k : ∃ k : ℕ, 0 < P_inf {ω | 1 / ((k : ℝ) + 1) ≤ U ω} := by
    by_contra hnone; push Not at hnone
    exact hpos_gt.ne' (hUnion ▸ measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hnone k))
  obtain ⟨k, hk⟩ := hex_k
  let c : ℝ := 1 / ((k : ℝ) + 1); have hc : 0 < c := by positivity
  let S : Set Ω := {ω | c ≤ U ω}
  have hp_pos : 0 < P_inf.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hk.ne' (measure_ne_top P_inf S)
  let t₀ : ℝ := max 1 (Real.log (1 / P_inf.real S) / c)
  have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht₀_int := hmgf t₀ ht₀
  have hlow : 1 ≤ Real.exp (t₀ * c) * P_inf.real S := by
    have hexp : 1 / P_inf.real S ≤ Real.exp (t₀ * c) := by
      rw [← Real.exp_log (one_div_pos.mpr hp_pos)]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hc).mp (le_max_right _ _))
    calc (1 : ℝ) = (1 / P_inf.real S) * P_inf.real S := by field_simp [hp_pos.ne']
      _ ≤ Real.exp (t₀ * c) * P_inf.real S := mul_le_mul_of_nonneg_right hexp hp_pos.le
  have hset_le : Real.exp (t₀ * c) * P_inf.real S ≤ ∫ ω in S, Real.exp (t₀ * U ω) ∂P_inf := by
    rw [← show ∫ _ in S, Real.exp (t₀ * c) ∂P_inf = Real.exp (t₀ * c) * P_inf.real S by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top P_inf S))
      ht₀_int.integrableOn (hU_meas measurableSet_Ici) fun _ hω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht₀.le)
  exact exists_scusumMultiplier_of_mgf_ge_one hM hff hfg hDF ht₀ ht₀_int
    (hlow.trans (hset_le.trans (setIntegral_le_integral ht₀_int
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))))

/-- Time-invariance of `exp (channelIncrement f g lam X i t ·)` integrability under `P_inf`. -/
theorem integrable_exp_channelIncrement_inf (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι}
    (h0 : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) (t : ℕ) :
    Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i t ω)) P_inf := by
  have ht' : (fun ω ↦ Real.exp (channelIncrement f g lam X i t ω)) =
      (fun x ↦ Real.exp (scusumIncrement f g lam i x)) ∘ X i t := by
    ext ω; simp [channelIncrement_apply]
  have h0' : (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) =
      (fun x ↦ Real.exp (scusumIncrement f g lam i x)) ∘ X i 0 := by
    ext ω; simp [channelIncrement_apply]
  rw [ht']; rw [h0'] at h0
  exact ((hM.identDistrib_channel_inf i t).comp
    (Real.continuous_exp.measurable.comp
      (measurable_scusumIncrement f g lam i))).integrable_iff.mpr h0

/-- Time-invariance of `E_∞[exp (channelIncrement f g lam X i t ·)]`. -/
theorem integral_exp_channelIncrement_eq_zero (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) (i : ι) (t : ℕ) :
    ∫ ω, Real.exp (channelIncrement f g lam X i t ω) ∂P_inf =
      ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf := by
  have ht' : (fun ω ↦ Real.exp (channelIncrement f g lam X i t ω)) =
      (fun x ↦ Real.exp (scusumIncrement f g lam i x)) ∘ X i t := by
    ext ω; simp [channelIncrement_apply]
  have h0' : (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) =
      (fun x ↦ Real.exp (scusumIncrement f g lam i x)) ∘ X i 0 := by
    ext ω; simp [channelIncrement_apply]
  rw [ht', h0']
  exact ((hM.identDistrib_channel_inf i t).comp
    (Real.continuous_exp.measurable.comp (measurable_scusumIncrement f g lam i))).integral_eq

/-- Time-invariance helper: if `E_∞[exp (Y_i(X_{i,0}))] = 1`, then
`E_∞[exp (Y_i(X_{i,t}))] = 1` for every `t : ℕ`. -/
theorem integral_exp_channelIncrement_eq_one (hM : IsChangePointFamily f g X P_inf P_cp)
    (lam : ι → ℝ) {i : ι}
    (h0 : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (t : ℕ) :
    ∫ ω, Real.exp (channelIncrement f g lam X i t ω) ∂P_inf = 1 :=
  (integral_exp_channelIncrement_eq_zero hM lam i t).trans h0

end ExistLambda

/-! ### Normalized exponential likelihood martingale `G_i(n)` and channel SR process `A_i(n)` -/

section MartingalesAndSR
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
  {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ} {lam : ι → ℝ}
  {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)}

/-- Normalized exponential likelihood product
`G_i(n) = ∏_{k < n} (exp (Y_i(X_{i,k})) / E_∞[exp (Y_i(X_{i,k}))])`. -/
noncomputable def normalizedExpLikelihood (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n,
    (Real.exp (channelIncrement f g lam X i k ω) /
      ∫ ω', Real.exp (channelIncrement f g lam X i k ω') ∂P_inf)

/-- Definitional formula for `normalizedExpLikelihood`. -/
theorem normalizedExpLikelihood_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω) (i : ι) (n : ℕ) (ω : Ω) :
    normalizedExpLikelihood f g lam X P_inf i n ω = ∏ k ∈ Finset.range n,
      (Real.exp (channelIncrement f g lam X i k ω) /
        ∫ ω', Real.exp (channelIncrement f g lam X i k ω') ∂P_inf) := by rfl

/-- At horizon `0`, `normalizedExpLikelihood` equals `1`. -/
@[simp] theorem normalizedExpLikelihood_zero (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (i : ι) (ω : Ω) :
    normalizedExpLikelihood f g lam X P_inf i 0 ω = 1 := by
  simp [normalizedExpLikelihood]

/-- Step-one recursion for `normalizedExpLikelihood`. -/
@[simp] theorem normalizedExpLikelihood_succ (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω)
    (i : ι) (n : ℕ) (ω : Ω) :
    normalizedExpLikelihood f g lam X P_inf i (n + 1) ω =
      normalizedExpLikelihood f g lam X P_inf i n ω *
        (Real.exp (channelIncrement f g lam X i n ω) /
          ∫ ω', Real.exp (channelIncrement f g lam X i n ω') ∂P_inf) := by
  simp only [normalizedExpLikelihood, Finset.prod_range_succ]

/-- `normalizedExpLikelihood` is everywhere nonnegative. -/
theorem normalizedExpLikelihood_nonneg (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω) (i : ι) (n : ℕ) (ω : Ω) :
    0 ≤ normalizedExpLikelihood f g lam X P_inf i n ω := by
  rw [normalizedExpLikelihood_def]
  exact Finset.prod_nonneg fun k _ ↦
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

/-- `normalizedExpLikelihood` is strongly adapted to `obsFiltration X hX`. -/
theorem stronglyAdapted_normalizedExpLikelihood (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ)
    (lam : ι → ℝ) (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (P_inf : Measure Ω) (i : ι) :
    StronglyAdapted (obsFiltration X hX) (normalizedExpLikelihood f g lam X P_inf i) := by
  intro n
  induction n with
  | zero =>
    have h0 : normalizedExpLikelihood f g lam X P_inf i 0 = fun _ ↦ 1 :=
      funext (normalizedExpLikelihood_zero f g lam X P_inf i)
    exact h0 ▸ @stronglyMeasurable_const _ _ (obsFiltration X hX 0) _ 1
  | succ n ih =>
    have hstep := stronglyMeasurable_div_const (Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hX i n))
      (∫ ω', Real.exp (channelIncrement f g lam X i n ω') ∂P_inf)
    have hs : normalizedExpLikelihood f g lam X P_inf i (n + 1) =
        fun ω ↦ normalizedExpLikelihood f g lam X P_inf i n ω *
          (Real.exp (channelIncrement f g lam X i n ω) /
            ∫ ω', Real.exp (channelIncrement f g lam X i n ω') ∂P_inf) :=
      funext (normalizedExpLikelihood_succ f g lam X P_inf i n)
    exact hs ▸ (ih.mono ((obsFiltration X hX).mono (Nat.le_succ n))).mul hstep

private lemma stronglyMeasurable_comap_obsSlice_exp_channelIncrement
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (obsSlice X n) inferInstance]
      (fun ω ↦ Real.exp (channelIncrement f g lam X i n ω)) := by
  have heq : (fun ω ↦ Real.exp (channelIncrement f g lam X i n ω)) =
      (fun u : ι → EuclideanSpace ℝ (Fin m) ↦
        Real.exp (scusumIncrement f g lam i (u i))) ∘ obsSlice X n := by
    ext ω; simp [channelIncrement_apply, obsSlice_apply]
  rw [heq]
  exact (Real.continuous_exp.measurable.comp
    ((measurable_scusumIncrement f g lam i).comp (measurable_pi_apply i))).stronglyMeasurable
    |>.comp_measurable (comap_measurable (obsSlice X n))

section LikelihoodMartingale
variable [Fintype ι] {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

private lemma indep_obsFiltration_obsSlice (hM : IsChangePointFamily f g X P_inf P_cp) (n : ℕ) :
    Indep (obsFiltration X hM.measurable_obs n)
      (MeasurableSpace.comap (obsSlice X n) inferInstance) P_inf := by
  rw [obsFiltration_def]
  exact hM.iIndepFun_obsSlice_inf.indep_prefixFiltration (measurable_obsSlice X hM.measurable_obs) n

/-- Whenever `exp (channelIncrement f g lam X i 0)` is `P_inf`-integrable, its expectation is
strictly positive at every step `t : ℕ`. -/
theorem integral_exp_channelIncrement_pos (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) (t : ℕ) :
    0 < ∫ ω, Real.exp (channelIncrement f g lam X i t ω) ∂P_inf := by
  have := hM.prob_inf
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_channelIncrement_inf hM lam hint t)).mpr ?_
  have hsupp : Function.support (fun ω ↦ Real.exp (channelIncrement f g lam X i t ω)) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ (Real.exp_pos _).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

private noncomputable def channelNormStep (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (P_inf : Measure Ω) (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (channelIncrement f g lam X i n ω) /
    ∫ ω', Real.exp (channelIncrement f g lam X i n ω') ∂P_inf

private lemma channelNormStep_props (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) (n : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (obsSlice X n) inferInstance]
        (channelNormStep f g lam X P_inf i n) ∧
      Integrable (channelNormStep f g lam X P_inf i n) P_inf ∧
      ∫ ω, channelNormStep f g lam X P_inf i n ω ∂P_inf = 1 ∧
      IndepFun (normalizedExpLikelihood f g lam X P_inf i n)
        (channelNormStep f g lam X P_inf i n) P_inf := by
  have hZ_sm : StronglyMeasurable[MeasurableSpace.comap (obsSlice X n) inferInstance]
      (channelNormStep f g lam X P_inf i n) :=
    stronglyMeasurable_div_const
      (stronglyMeasurable_comap_obsSlice_exp_channelIncrement f g lam X i n) _
  have hZ_int : Integrable (channelNormStep f g lam X P_inf i n) P_inf :=
    (integrable_exp_channelIncrement_inf hM lam hint n).div_const _
  have hZ_mean : ∫ ω, channelNormStep f g lam X P_inf i n ω ∂P_inf = 1 := by
    simp only [channelNormStep, integral_div]
    exact div_self (integral_exp_channelIncrement_pos hM hint n).ne'
  have hG_meas : Measurable[obsFiltration X hM.measurable_obs n]
      (normalizedExpLikelihood f g lam X P_inf i n) :=
    (stronglyAdapted_normalizedExpLikelihood f g lam X hM.measurable_obs P_inf i n).measurable
  have hind : IndepFun (normalizedExpLikelihood f g lam X P_inf i n)
      (channelNormStep f g lam X P_inf i n) P_inf :=
    indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (indep_obsFiltration_obsSlice hM n) hZ_sm.measurable.comap_le)
      hG_meas.comap_le
  exact ⟨hZ_sm, hZ_int, hZ_mean, hind⟩

/-- `normalizedExpLikelihood f g lam X P_inf i n` is `P_inf`-integrable for every `n : ℕ`. -/
theorem integrable_normalizedExpLikelihood (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) (n : ℕ) :
    Integrable (normalizedExpLikelihood f g lam X P_inf i n) P_inf := by
  have := hM.prob_inf
  induction n with
  | zero =>
    exact (funext (normalizedExpLikelihood_zero f g lam X P_inf i)) ▸ integrable_const 1
  | succ n ih =>
    obtain ⟨_, hZ_int, _, hind⟩ := channelNormStep_props hM hint n
    have hs : normalizedExpLikelihood f g lam X P_inf i (n + 1) =
        normalizedExpLikelihood f g lam X P_inf i n * channelNormStep f g lam X P_inf i n :=
      funext (normalizedExpLikelihood_succ f g lam X P_inf i n)
    exact hs ▸ hind.integrable_mul ih hZ_int

/-- `normalizedExpLikelihood f g lam X P_inf i n` has `P_inf`-expectation `1` for every `n : ℕ`. -/
theorem integral_normalizedExpLikelihood (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) (n : ℕ) :
    ∫ ω, normalizedExpLikelihood f g lam X P_inf i n ω ∂P_inf = 1 := by
  have := hM.prob_inf
  induction n with
  | zero => simp [integral_const, probReal_univ]
  | succ n ih =>
    obtain ⟨_, hZ_int, hZ_mean, hind⟩ := channelNormStep_props hM hint n
    have hs : normalizedExpLikelihood f g lam X P_inf i (n + 1) =
        normalizedExpLikelihood f g lam X P_inf i n * channelNormStep f g lam X P_inf i n :=
      funext (normalizedExpLikelihood_succ f g lam X P_inf i n)
    have hmul := hind.integral_mul_eq_mul_integral
      (integrable_normalizedExpLikelihood hM hint n).aestronglyMeasurable
      hZ_int.aestronglyMeasurable
    rw [hs]; change ∫ ω, (normalizedExpLikelihood f g lam X P_inf i n *
      channelNormStep f g lam X P_inf i n) ω ∂P_inf = 1
    rw [hmul, ih, hZ_mean, mul_one]

/-- `normalizedExpLikelihood f g lam X P_inf i` is a `P_inf`-martingale with respect to
`obsFiltration X hM.measurable_obs`. -/
theorem martingale_normalizedExpLikelihood (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf) :
    Martingale (normalizedExpLikelihood f g lam X P_inf i)
      (obsFiltration X hM.measurable_obs) P_inf := by
  have := hM.prob_inf
  refine martingale_of_condExp_sub_eq_zero_nat
    (stronglyAdapted_normalizedExpLikelihood f g lam X hM.measurable_obs P_inf i)
    (integrable_normalizedExpLikelihood hM hint) fun n ↦ ?_
  let ℱ := obsFiltration X hM.measurable_obs
  obtain ⟨hZ_sm, hZ_int, hZ_mean, _⟩ := channelNormStep_props hM hint n
  have hZ_ce : P_inf[channelNormStep f g lam X P_inf i n | ℱ n] =ᵐ[P_inf] fun _ ↦ 1 := by
    have hce := condExp_indep_eq (measurable_obsSlice X hM.measurable_obs n).comap_le (ℱ.le n)
      hZ_sm (indep_obsFiltration_obsSlice hM n).symm
    filter_upwards [hce] with ω hω; rw [hω, hZ_mean]
  have hs : normalizedExpLikelihood f g lam X P_inf i (n + 1) =
      normalizedExpLikelihood f g lam X P_inf i n * channelNormStep f g lam X P_inf i n :=
    funext (normalizedExpLikelihood_succ f g lam X P_inf i n)
  have hprod_int : Integrable
      (normalizedExpLikelihood f g lam X P_inf i n * channelNormStep f g lam X P_inf i n) P_inf :=
    hs ▸ integrable_normalizedExpLikelihood hM hint (n + 1)
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (stronglyAdapted_normalizedExpLikelihood f g lam X hM.measurable_obs P_inf i n)
    hprod_int hZ_int
  have hself := condExp_of_stronglyMeasurable (ℱ.le n)
    (stronglyAdapted_normalizedExpLikelihood f g lam X hM.measurable_obs P_inf i n)
    (integrable_normalizedExpLikelihood hM hint n)
  have hsub := condExp_sub (integrable_normalizedExpLikelihood hM hint (n + 1))
    (integrable_normalizedExpLikelihood hM hint n) (ℱ n)
  filter_upwards [hsub, hpull, hZ_ce] with ω hsubω h1 h2
  change P_inf[normalizedExpLikelihood f g lam X P_inf i (n + 1) -
      normalizedExpLikelihood f g lam X P_inf i n | ℱ n] ω = 0
  rw [hsubω, Pi.sub_apply, hself, hs, h1, Pi.mul_apply, h2, mul_one, sub_self]

end LikelihoodMartingale

/-- Channel-wise Shiryaev–Roberts statistic `A_i(n)` initialized at `0` with factors
`exp (Y_i(X_{i,t}))`. -/
noncomputable def channelSRStat (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.shiryaevRobertsProcess
    (fun t ω' ↦ Real.exp (channelIncrement f g lam X i t ω')) 0 n ω

/-- Definitional bridge from `channelSRStat` to `ProbabilityTheory.shiryaevRobertsProcess`. -/
theorem channelSRStat_def (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) :
    channelSRStat f g lam X i = ProbabilityTheory.shiryaevRobertsProcess
      (fun t ω' ↦ Real.exp (channelIncrement f g lam X i t ω')) 0 := by rfl

/-- At horizon `0`, `channelSRStat` vanishes identically. -/
@[simp] theorem channelSRStat_zero (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (ω : Ω) :
    channelSRStat f g lam X i 0 ω = 0 := by rfl

/-- One-step recursion `A_i(n + 1) = (1 + A_i(n)) * exp (Y_i(X_{i,n}))` for `channelSRStat`. -/
@[simp] theorem channelSRStat_succ (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    channelSRStat f g lam X i (n + 1) ω =
      (1 + channelSRStat f g lam X i n ω) * Real.exp (channelIncrement f g lam X i n ω) := by rfl

/-- `channelSRStat` is everywhere nonnegative. -/
theorem channelSRStat_nonneg (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    0 ≤ channelSRStat f g lam X i n ω := by
  rw [channelSRStat_def]
  exact ProbabilityTheory.shiryaevRobertsProcess_nonneg
    (L := fun t ω' ↦ Real.exp (channelIncrement f g lam X i t ω'))
    le_rfl (fun _ ↦ (Real.exp_pos _).le) n

/-- Suffix-product expansion `A_i(n) = ∑_{k < n} ∏_{t ∈ [k, n)} exp (Y_i(X_{i,t}))`. -/
theorem channelSRStat_eq_sum_prod (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (i : ι) (n : ℕ) (ω : Ω) :
    channelSRStat f g lam X i n ω = ∑ k ∈ Finset.range n,
      ∏ t ∈ Finset.Ico k n, Real.exp (channelIncrement f g lam X i t ω) :=
  ProbabilityTheory.shiryaevRobertsProcess_zero_headStart_eq_sum_prod_Ico _ n ω

/-- `channelSRStat` is strongly adapted to `obsFiltration X hX`. -/
theorem stronglyAdapted_channelSRStat (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (i : ι) :
    StronglyAdapted (obsFiltration X hX) (channelSRStat f g lam X i) :=
  ProbabilityTheory.stronglyAdapted_shiryaevRobertsProcess
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hX i t)) 0

private lemma supermartingale_finset_sum {𝒢 : Filtration ℕ mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (s : Finset ι) (u : ι → ℕ → Ω → ℝ)
    (hu : ∀ i ∈ s, Supermartingale (u i) 𝒢 P) :
    Supermartingale (fun n ω ↦ ∑ i ∈ s, u i n ω) 𝒢 P := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (martingale_const 𝒢 P (0 : ℝ)).supermartingale
  | insert a s ha ih =>
    have heq : (fun n ω ↦ ∑ i ∈ insert a s, u i n ω) = u a + fun n ω ↦ ∑ i ∈ s, u i n ω := by
      ext n ω; simp [Finset.sum_insert ha]
    exact heq ▸ (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

section ChannelSRMartingale
variable [Fintype ι] {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

private lemma condExp_exp_channelIncrement_eq
    (hM : IsChangePointFamily f g X P_inf P_cp) (lam : ι → ℝ) (i : ι) (n : ℕ) :
    P_inf[fun ω ↦ Real.exp (channelIncrement f g lam X i n ω) |
        obsFiltration X hM.measurable_obs n] =ᵐ[P_inf]
      fun _ ↦ ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf := by
  have := hM.prob_inf
  have hce := condExp_indep_eq (measurable_obsSlice X hM.measurable_obs n).comap_le
    ((obsFiltration X hM.measurable_obs).le n)
    (stronglyMeasurable_comap_obsSlice_exp_channelIncrement f g lam X i n)
    (indep_obsFiltration_obsSlice hM n).symm
  filter_upwards [hce] with ω hω
  rw [hω, integral_exp_channelIncrement_eq_zero hM lam i n]

/-- Under `E_∞[exp (Y_i(X_{i,0}))] ≤ 1`, `channelSRStat ... n ω` is `P_inf`-integrable. -/
theorem integrable_channelSRStat_of_mgf_le_one (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) (n : ℕ) :
    Integrable (channelSRStat f g lam X i n) P_inf := by
  have := hM.prob_inf
  refine ProbabilityTheory.integrable_shiryaevRobertsProcess (r := 0) le_rfl
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hM.measurable_obs i t))
    (fun t ↦ integrable_exp_channelIncrement_inf hM lam hint t)
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (fun t ↦ ?_) n
  filter_upwards [condExp_exp_channelIncrement_eq hM lam i t] with ω hω using hω.le.trans hmgf

/-- Under `E_∞[exp (Y_i(X_{i,0}))] ≤ 1`, `A_i(n) - n` is a `P_inf`-supermartingale. -/
theorem supermartingale_channelSRStat_sub_nat_of_mgf_le_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) :
    Supermartingale (fun n ω ↦ channelSRStat f g lam X i n ω - (n : ℝ))
      (obsFiltration X hM.measurable_obs) P_inf := by
  have := hM.prob_inf
  have hsm := ProbabilityTheory.supermartingale_shiryaevRobertsProcess_sub_drift
    (ℱ := obsFiltration X hM.measurable_obs) (P₀ := P_inf) (r := 0) le_rfl
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hM.measurable_obs i t))
    (fun t ↦ integrable_exp_channelIncrement_inf hM lam hint t)
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) fun t ↦ by
      filter_upwards [condExp_exp_channelIncrement_eq hM lam i t] with ω hω
      exact hω.le.trans hmgf
  simpa only [zero_add, ← channelSRStat_def] using hsm

/-- Under `E_∞[exp (Y_i(X_{i,0}))] = 1`, `A_i(n) - n` is a `P_inf`-martingale. -/
theorem martingale_channelSRStat_sub_nat (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) :
    Martingale (fun n ω ↦ channelSRStat f g lam X i n ω - (n : ℝ))
      (obsFiltration X hM.measurable_obs) P_inf := by
  have := hM.prob_inf
  have hm := ProbabilityTheory.martingale_shiryaevRobertsProcess_sub_drift
    (ℱ := obsFiltration X hM.measurable_obs) (P₀ := P_inf) (r := 0) le_rfl
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hM.measurable_obs i t))
    (fun t ↦ integrable_exp_channelIncrement_inf hM lam hint t)
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) fun t ↦ by
      filter_upwards [condExp_exp_channelIncrement_eq hM lam i t] with ω hω
      exact hω.trans hmgf
  simpa only [zero_add, ← channelSRStat_def] using hm

/-- Under `E_∞[exp (Y_i(X_{i,0}))] = 1`, `E_∞[A_i(n)] = n`. -/
theorem integral_channelSRStat (hM : IsChangePointFamily f g X P_inf P_cp) {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (n : ℕ) :
    ∫ ω, channelSRStat f g lam X i n ω ∂P_inf = (n : ℝ) := by
  have := hM.prob_inf
  have heq := ProbabilityTheory.integral_shiryaevRobertsProcess
    (ℱ := obsFiltration X hM.measurable_obs) (P₀ := P_inf) (r := 0) le_rfl
    (fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_channelIncrement f g lam X hM.measurable_obs i t))
    (fun t ↦ integrable_exp_channelIncrement_inf hM lam hint t)
    (fun _ ↦ Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (fun t ↦ by
      filter_upwards [condExp_exp_channelIncrement_eq hM lam i t] with ω hω
      exact hω.trans hmgf) n
  simpa only [zero_add, ← channelSRStat_def] using heq

/-- Under `E_∞[exp (Y_i(X_{i,0}))] ≤ 1` for all `i`, `∑ i, (A_i(n) - n)` is a
`P_inf`-supermartingale. -/
theorem supermartingale_sum_channelSRStat_sub_of_mgf_le_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) :
    Supermartingale (fun n ω ↦ ∑ i : ι, (channelSRStat f g lam X i n ω - (n : ℝ)))
      (obsFiltration X hM.measurable_obs) P_inf :=
  have := hM.prob_inf
  supermartingale_finset_sum Finset.univ _ fun i _ ↦
    supermartingale_channelSRStat_sub_nat_of_mgf_le_one hM (hint i) (hmgf i)

/-- Under `E_∞[exp (Y_i(X_{i,0}))] = 1` for all `i`, `∑ i, (A_i(n) - n)` is a
`P_inf`-martingale. -/
theorem martingale_sum_channelSRStat_sub
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) :
    Martingale (fun n ω ↦ ∑ i : ι, (channelSRStat f g lam X i n ω - (n : ℝ)))
      (obsFiltration X hM.measurable_obs) P_inf := by
  have := hM.prob_inf
  classical
  have hgen : ∀ s : Finset ι,
      Martingale (fun n ω ↦ ∑ i ∈ s, (channelSRStat f g lam X i n ω - (n : ℝ)))
        (obsFiltration X hM.measurable_obs) P_inf := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simpa only [Finset.sum_empty] using
        martingale_const (obsFiltration X hM.measurable_obs) P_inf (0 : ℝ)
    | insert a s ha ih =>
      have heq : (fun n ω ↦ ∑ i ∈ insert a s, (channelSRStat f g lam X i n ω - (n : ℝ))) =
          (fun n ω ↦ channelSRStat f g lam X a n ω - (n : ℝ)) +
            fun n ω ↦ ∑ i ∈ s, (channelSRStat f g lam X i n ω - (n : ℝ)) := by
        ext n ω; simp [Finset.sum_insert ha]
      exact heq ▸ (martingale_channelSRStat_sub_nat hM (hint a) (hmgf a)).add ih
  exact hgen Finset.univ

end ChannelSRMartingale

/-- Multi-channel Shiryaev–Roberts stopping time `T'(b) = inf {n ≥ 1 : e^b ≤ ∑_i A_i(n)}`. -/
noncomputable def multiChannelSRStoppingTime [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) ''
    {n : ℕ | 1 ≤ n ∧ Real.exp b ≤ ∑ i : ι, channelSRStat f g lam X i n ω})

/-- Definitional formula for `multiChannelSRStoppingTime`. -/
theorem multiChannelSRStoppingTime_def [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) :
    multiChannelSRStoppingTime f g lam X b ω = sInf ((Nat.cast : ℕ → WithTop ℕ) ''
      {n : ℕ | 1 ≤ n ∧ Real.exp b ≤ ∑ i : ι, channelSRStat f g lam X i n ω}) := by rfl

/-- `multiChannelSRStoppingTime` coincides with `hittingAfter` of `∑ i, channelSRStat ...`. -/
theorem multiChannelSRStoppingTime_eq_hittingAfter [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) :
    multiChannelSRStoppingTime f g lam X b = MeasureTheory.hittingAfter
      (fun n ω ↦ ∑ i : ι, channelSRStat f g lam X i n ω) (Set.Ici (Real.exp b)) 1 := by
  classical
  ext ω; rw [multiChannelSRStoppingTime_def, hittingAfter_def]; simp only [mem_Ici]
  split_ifs with h
  · refine le_antisymm (natCast_eq_some _ ▸
      sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) (Nat.sInf_mem h))) (le_sInf ?_)
    rintro _ ⟨k, hk, rfl⟩; exact natCast_eq_some k ▸ WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
  · have hemp : {n : ℕ | 1 ≤ n ∧ Real.exp b ≤ ∑ i : ι, channelSRStat f g lam X i n ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
    simp [hemp]

/-- `multiChannelSRStoppingTime f g lam X b ω ≤ n` iff `∑ i, A_i(k) ≥ e^b` for some
`1 ≤ k ≤ n`. -/
theorem multiChannelSRStoppingTime_le_iff [Fintype ι] {b : ℝ} {n : ℕ} {ω : Ω} :
    multiChannelSRStoppingTime f g lam X b ω ≤ (n : WithTop ℕ) ↔
      ∃ k, 1 ≤ k ∧ k ≤ n ∧ Real.exp b ≤ ∑ i : ι, channelSRStat f g lam X i k ω := by
  rw [multiChannelSRStoppingTime_eq_hittingAfter, natCast_eq_some, hittingAfter_le_iff]
  simp [and_left_comm, and_assoc]

/-- Every `multiChannelSRStoppingTime` is at least `1`. -/
theorem one_le_multiChannelSRStoppingTime [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) (b : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ multiChannelSRStoppingTime f g lam X b ω := by
  rw [multiChannelSRStoppingTime_def]; refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, _⟩, rfl⟩; exact WithTop.coe_le_coe.mpr hn

/-- On `{T'(b) ≠ ⊤}`, the stopped total Shiryaev–Roberts statistic is at least `e^b`. -/
theorem stoppedValue_sum_channelSRStat_ge_of_ne_top [Fintype ι] {b : ℝ} {ω : Ω}
    (hne : multiChannelSRStoppingTime f g lam X b ω ≠ ⊤) :
    Real.exp b ≤ ∑ i : ι, stoppedValue (channelSRStat f g lam X i)
      (multiChannelSRStoppingTime f g lam X b) ω := by
  rw [multiChannelSRStoppingTime_eq_hittingAfter] at hne ⊢
  exact hittingAfter_mem_set_of_ne_top hne

/-- `multiChannelSRStoppingTime` is a stopping time with respect to `obsFiltration X hX`. -/
theorem isStoppingTime_multiChannelSRStoppingTime [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : ∀ (i : ι) (t : ℕ), Measurable (X i t)) (b : ℝ) :
    IsStoppingTime (obsFiltration X hX) (multiChannelSRStoppingTime f g lam X b) := by
  rw [multiChannelSRStoppingTime_eq_hittingAfter]
  have hadp : StronglyAdapted (obsFiltration X hX)
      (fun n ω ↦ ∑ i : ι, channelSRStat f g lam X i n ω) := fun n ↦ by
    dsimp only
    rw [show (fun ω ↦ ∑ i : ι, channelSRStat f g lam X i n ω) = ∑ i : ι, channelSRStat f g lam X i n
      by ext ω; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      stronglyAdapted_channelSRStat f g lam X hX i n
  exact hadp.adapted.isStoppingTime_hittingAfter measurableSet_Ici

/-- Pathwise dominance `T'(b) ≤ T(b)` for any positive threshold `0 < b`. -/
theorem multiChannelSRStoppingTime_le_minScusumStoppingTime [Fintype ι]
    (f g : ι → EuclideanSpace ℝ (Fin m) → ℝ) (lam : ι → ℝ)
    (X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)) {b : ℝ} (hb : 0 < b) (ω : Ω) :
    multiChannelSRStoppingTime f g lam X b ω ≤ minScusumStoppingTime f g lam X b ω := by
  rcases isEmpty_or_nonempty ι with hemp | hne_ι
  · simp [minScusumStoppingTime_def]
  · by_cases htop : minScusumStoppingTime f g lam X b ω = ⊤
    · simp [htop]
    · obtain ⟨i, _, hbi⟩ := exists_channel_achieving_minScusumStoppingTime htop
      have h1 := one_le_minScusumStoppingTime f g lam X b ω
      lift minScusumStoppingTime f g lam X b ω to ℕ using htop with n hn
      have hn1 : 1 ≤ n := WithTop.coe_le_coe.mp (hn ▸ h1)
      have hzn : b ≤ channelScusum f g lam X i n ω := by
        change b ≤ channelScusum f g lam X i (minScusumStoppingTime f g lam X b ω).untopA ω at hbi
        rwa [← hn] at hbi
      have hexp : Real.exp b ≤ Real.exp (channelScusum f g lam X i n ω) :=
        Real.exp_le_exp.mpr hzn
      let L : ℕ → Ω → ℝ := fun t ω' ↦ Real.exp (channelIncrement f g lam X i t ω')
      have hmul_gt : 1 < ProbabilityTheory.mulCusumProcess L n ω := by
        rw [← ProbabilityTheory.exp_cusumProcess, ← channelScusum_def]
        exact (Real.one_lt_exp_iff.mpr hb).trans_le hexp
      have hle_sr : Real.exp b ≤ channelSRStat f g lam X i n ω := by
        rw [channelSRStat_def]
        have hexp' : Real.exp b ≤ ProbabilityTheory.mulCusumProcess L n ω :=
          hexp.trans_eq (by rw [channelScusum_def, ProbabilityTheory.exp_cusumProcess])
        exact hexp'.trans (ProbabilityTheory.mulCusumProcess_le_shiryaevRobertsProcess_of_one_lt
          (L := L) (fun _ ↦ (Real.exp_pos _).le) hmul_gt)
      exact multiChannelSRStoppingTime_le_iff.mpr ⟨n, hn1, le_rfl, hle_sr.trans
        (Finset.single_le_sum (fun k _ ↦ channelSRStat_nonneg f g lam X k n ω)
          (Finset.mem_univ i))⟩

end MartingalesAndSR

/-! ### Theorem 1: Pre-change false-alarm lower bound and calibration -/

section FalseAlarmBound
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}

private lemma ofReal_untopA_eq_toENNReal_of_ne_top {t : WithTop ℕ} (ht : t ≠ ⊤) :
    ENNReal.ofReal (((t.untopA : ℕ) : ℝ)) = ENat.toENNReal t := by
  cases t with
  | top => exact absurd rfl ht
  | coe k => exact (ENNReal.ofReal_natCast k).trans (ENat.toENNReal_coe k).symm

private lemma ofReal_untopA_min_le_toENNReal (t : WithTop ℕ) (N : ℕ) :
    ENNReal.ofReal (((min t (WithTop.some N)).untopA : ℕ) : ℝ) ≤ ENat.toENNReal t :=
  (ofReal_untopA_eq_toENNReal_of_ne_top
    (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) (min_le_right _ _))).trans_le
    (ENat.toENNReal_mono (min_le_left _ _))

/-- If a stopping time `τ` has finite `ℝ≥0∞` expectation under `P`, then `(τ ·).untopA` is
`P`-integrable and `ENNReal.ofReal (∫ (τ ·).untopA ∂P) = ∫⁻ ENat.toENNReal (τ ·) ∂P`. -/
theorem integrable_untopA_of_lintegral_ne_top {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ⊤) :
    Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P ∧
      ENNReal.ofReal (∫ ω, (((τ ω).untopA : ℕ) : ℝ) ∂P) =
        ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  have hae_eq : (fun ω ↦ ENNReal.ofReal (((τ ω).untopA : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ ENat.toENNReal (τ ω) :=
    (hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hfin).mono fun _ ↦
      ofReal_untopA_eq_toENNReal_of_ne_top
  have hlint_eq := lintegral_congr_ae hae_eq
  have hm : Measurable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ((t.untopA : ℕ) : ℝ))).comp hτ.measurable'
  have hint : Integrable (fun ω ↦ (((τ ω).untopA : ℕ) : ℝ)) P := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), hlint_eq]
    exact lt_top_iff_ne_top.mpr hfin⟩
  exact ⟨hint, (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).trans hlint_eq⟩

section MultiChannelFA
variable [Fintype ι] {f g : ι → EuclideanSpace ℝ (Fin m) → ℝ}
  {X : ι → ℕ → Ω → EuclideanSpace ℝ (Fin m)} {P_inf : Measure Ω} {P_cp : ℕ → ι → Measure Ω}

private lemma ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime_aux
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1)
    (hsm : Supermartingale (fun n ω ↦ ∑ i : ι, (channelSRStat f g lam X i n ω - (n : ℝ)))
      (obsFiltration X hM.measurable_obs) P_inf) (b : ℝ) :
    ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤
      ∫⁻ ω, ENat.toENNReal (multiChannelSRStoppingTime f g lam X b ω) ∂P_inf := by
  have := hM.prob_inf
  rcases isEmpty_or_nonempty ι with hemp | hne_ι
  · simp
  let τ : Ω → WithTop ℕ := multiChannelSRStoppingTime f g lam X b
  by_cases htop : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf = ⊤
  · simp [τ, htop]
  · have hτ : IsStoppingTime (obsFiltration X hM.measurable_obs) τ :=
      isStoppingTime_multiChannelSRStoppingTime f g lam X hM.measurable_obs b
    let τN (N : ℕ) (ω : Ω) : WithTop ℕ := min (τ ω) (WithTop.some N)
    let S (n : ℕ) (ω : Ω) : ℝ := ∑ i : ι, (channelSRStat f g lam X i n ω - (n : ℝ))
    have hsum_int (n : ℕ) : Integrable (fun ω ↦ ∑ i : ι, channelSRStat f g lam X i n ω) P_inf :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_channelSRStat_of_mgf_le_one hM (hint i) (hmgf i) n
    have hstep (N : ℕ) : ∫⁻ ω, ENNReal.ofReal (stoppedValue
          (fun n ω' ↦ ∑ i : ι, channelSRStat f g lam X i n ω') (τN N) ω) ∂P_inf ≤
          (Fintype.card ι : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf := by
      have hopt : ∫ ω, stoppedValue S (τN N) ω ∂P_inf ≤ ∫ ω, S 0 ω ∂P_inf :=
        hsm.expected_stoppedValue_le (hτ.min_const N) (fun _ ↦ min_le_right _ _)
      have hS0 : ∫ ω, S 0 ω ∂P_inf = 0 := by simp [S]
      have hsumN_int := integrable_stoppedValue ℕ (hτ.min_const N) hsum_int
        (fun _ ↦ min_le_right _ _)
      have hut_int := ((hτ.min_const N).integral_untopA_eq_toReal_lintegral_of_le (P := P_inf)
        (fun _ ↦ min_le_right _ _)).1
      have hS_split : ∀ ω, stoppedValue S (τN N) ω =
          stoppedValue (fun n ω' ↦ ∑ i : ι, channelSRStat f g lam X i n ω') (τN N) ω -
            (Fintype.card ι : ℝ) * (((τN N ω).untopA : ℕ) : ℝ) := fun ω ↦ by
        change (∑ i : ι, (channelSRStat f g lam X i (τN N ω).untopA ω -
          (((τN N ω).untopA : ℕ) : ℝ))) = _
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      simp_rw [hS_split] at hopt
      rw [hS0, integral_sub hsumN_int (hut_int.const_mul _), integral_const_mul] at hopt
      have hsumN_nn : 0 ≤ᵐ[P_inf]
          stoppedValue (fun n ω ↦ ∑ i : ι, channelSRStat f g lam X i n ω) (τN N) :=
        Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦
          channelSRStat_nonneg f g lam X i _ ω
      rw [← ofReal_integral_eq_lintegral_ofReal hsumN_int hsumN_nn]
      refine (ENNReal.ofReal_le_ofReal (sub_nonpos.mp hopt)).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ofReal_integral_eq_lintegral_ofReal hut_int
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      exact mul_le_mul_right (lintegral_mono fun ω ↦ ofReal_untopA_min_le_toENNReal (τ ω) N) _
    have hae_exp : ∀ᵐ ω ∂P_inf, ENNReal.ofReal (Real.exp b) ≤ Filter.liminf (fun N : ℕ ↦
        ENNReal.ofReal (stoppedValue
          (fun n ω' ↦ ∑ i : ι, channelSRStat f g lam X i n ω') (τN N) ω)) atTop := by
      filter_upwards [hτ.ae_ne_top_of_lintegral_toENNReal_ne_top htop] with ω hω
      have hge := stoppedValue_sum_channelSRStat_ge_of_ne_top hω
      lift τ ω to ℕ using hω with k hk
      have hev : ∀ᶠ N : ℕ in atTop,
          ENNReal.ofReal (stoppedValue
            (fun n ω' ↦ ∑ i : ι, channelSRStat f g lam X i n ω') (τN N) ω) =
            ENNReal.ofReal (∑ i : ι, stoppedValue (channelSRStat f g lam X i) τ ω) := by
        filter_upwards [eventually_ge_atTop k] with N hN
        have hmin : τN N ω = τ ω := by
          dsimp only [τN]; rw [← hk]; exact min_eq_left (WithTop.coe_le_coe.mpr hN)
        simp [stoppedValue, hmin]
      rw [Filter.liminf_congr hev, Filter.liminf_const]
      exact ENNReal.ofReal_le_ofReal hge
    have hprod_le : ENNReal.ofReal (Real.exp b) ≤
        (Fintype.card ι : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf := by
      calc ENNReal.ofReal (Real.exp b)
          = ∫⁻ _, ENNReal.ofReal (Real.exp b) ∂P_inf := by simp
        _ ≤ Filter.liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue
              (fun n ω' ↦ ∑ i : ι, channelSRStat f g lam X i n ω') (τN N) ω) ∂P_inf) atTop :=
            (lintegral_mono_ae hae_exp).trans (lintegral_liminf_le' fun N ↦
              (integrable_stoppedValue ℕ (hτ.min_const N) hsum_int
                (fun _ ↦ min_le_right _ _)).aemeasurable.ennreal_ofReal)
        _ ≤ (Fintype.card ι : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf :=
            (Filter.liminf_le_liminf (Eventually.of_forall hstep)).trans_eq
              (Filter.liminf_const _)
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard_ne0 : ((Fintype.card ι : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hcard_ne_top : ((Fintype.card ι : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ENNReal.ofReal (Real.exp b / Fintype.card ι)
        = ENNReal.ofReal (Real.exp b) * (Fintype.card ι : ℝ≥0∞)⁻¹ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos b).le,
            ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
      _ ≤ ((Fintype.card ι : ℝ≥0∞) * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf) *
            (Fintype.card ι : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right hprod_le zero_le
      _ = ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_inf := by
          rw [mul_right_comm, ENNReal.mul_inv_cancel hcard_ne0 hcard_ne_top, one_mul]

/-- Supermartingale version of Theorem 1 for `multiChannelSRStoppingTime` under
`E_∞[exp (Y_i(X_{i,0}))] ≤ 1`. -/
theorem ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime_of_mgf_le_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) (b : ℝ) :
    ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤
      ∫⁻ ω, ENat.toENNReal (multiChannelSRStoppingTime f g lam X b ω) ∂P_inf :=
  ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime_aux hM hint hmgf
    (supermartingale_sum_channelSRStat_sub_of_mgf_le_one hM hint hmgf) b

/-- Theorem 1 (multi-channel SR lower bound): `e^b / |ℐ| ≤ E_∞[T'(b)]`. -/
theorem ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (b : ℝ) :
    ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤
      ∫⁻ ω, ENat.toENNReal (multiChannelSRStoppingTime f g lam X b ω) ∂P_inf :=
  ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime_aux hM hint (fun i ↦ (hmgf i).le)
    (martingale_sum_channelSRStat_sub hM hint hmgf).supermartingale b

/-- Supermartingale version of Theorem 1 for `minScusumStoppingTime` under
`E_∞[exp (Y_i(X_{i,0}))] ≤ 1`. -/
theorem ofReal_exp_div_card_le_lintegral_minScusumStoppingTime_of_mgf_le_one
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) (b : ℝ) :
    ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤
      ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf := by
  have := hM.prob_inf
  by_cases hb : 0 < b
  · exact (ofReal_exp_div_card_le_lintegral_multiChannelSRStoppingTime_of_mgf_le_one hM hint hmgf
      b).trans (lintegral_mono fun ω ↦
        ENat.toENNReal_mono (multiChannelSRStoppingTime_le_minScusumStoppingTime f g lam X hb ω))
  · rcases isEmpty_or_nonempty ι with hemp | hne_ι
    · simp
    · have hle1 : Real.exp b / Fintype.card ι ≤ 1 := by
        have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
        exact div_le_one_of_le₀ ((Real.exp_le_one_iff.mpr (not_lt.mp hb)).trans hcard)
          (Nat.cast_nonneg _)
      have h1_le : (1 : ℝ≥0∞) ≤
          ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf :=
        calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P_inf := by simp
          _ ≤ ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf :=
              lintegral_mono fun ω ↦ (ENat.toENNReal_one).symm.le.trans
                (ENat.toENNReal_mono (one_le_minScusumStoppingTime f g lam X b ω))
      exact (ENNReal.ofReal_le_ofReal hle1).trans (ENNReal.ofReal_one.le.trans h1_le)

/-- **Theorem 1 (`thm:FA`, `ℝ≥0∞` form)**: for the min-SCUSUM stopping time `T(b)` and any
threshold `b : ℝ`, `ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤ E_∞[T(b)]`. -/
theorem ofReal_exp_div_card_le_lintegral_minScusumStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (b : ℝ) :
    ENNReal.ofReal (Real.exp b / Fintype.card ι) ≤
      ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf :=
  ofReal_exp_div_card_le_lintegral_minScusumStoppingTime_of_mgf_le_one hM hint
    (fun i ↦ (hmgf i).le) b

/-- `toReal` form of Theorem 1 when `E_∞[T(b)] < ∞`. -/
theorem exp_div_card_le_toReal_lintegral_minScusumStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (b : ℝ)
    (hfin : ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf ≠ ⊤) :
    Real.exp b / Fintype.card ι ≤
      (∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf).toReal := by
  have hnn : 0 ≤ Real.exp b / Fintype.card ι := div_nonneg (Real.exp_pos b).le (Nat.cast_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hfin
    (ofReal_exp_div_card_le_lintegral_minScusumStoppingTime hM hint hmgf b)

/-- Bochner `untopA` form of Theorem 1 when `E_∞[T(b)] < ∞`. -/
theorem exp_div_card_le_integral_untopA_minScusumStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1) (b : ℝ)
    (hfin : ∫⁻ ω, ENat.toENNReal (minScusumStoppingTime f g lam X b ω) ∂P_inf ≠ ⊤) :
    Real.exp b / Fintype.card ι ≤
      ∫ ω, (((minScusumStoppingTime f g lam X b ω).untopA : ℕ) : ℝ) ∂P_inf := by
  have hτ := isStoppingTime_minScusumStoppingTime f g lam X hM.measurable_obs b
  have hle := ofReal_exp_div_card_le_lintegral_minScusumStoppingTime hM hint hmgf b
  rw [← (integrable_untopA_of_lintegral_ne_top hτ hfin).2] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)).mp hle

/-- False-alarm calibration: setting `b = Real.log (|ℐ| / α)` for `0 < α` places
`(minScusumStoppingTime, minScusumDiagnosis)` in `falseAlarmClass X hM.measurable_obs P_inf α`. -/
theorem minScusum_mem_falseAlarmClass [LinearOrder ι] [Nonempty ι]
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ}
    (hint : ∀ i : ι, Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∀ i : ι, ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf = 1)
    {α : ℝ} (hα : 0 < α) :
    (minScusumStoppingTime f g lam X (Real.log ((Fintype.card ι : ℝ) / α)),
      minScusumDiagnosis f g lam X (Real.log ((Fintype.card ι : ℝ) / α))) ∈
        falseAlarmClass X hM.measurable_obs P_inf α := by
  rw [mem_falseAlarmClass_iff]
  refine ⟨isSequentialDiagnosis_minScusum f g lam X hM.measurable_obs _, ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcal : Real.exp (Real.log ((Fintype.card ι : ℝ) / α)) / Fintype.card ι = 1 / α := by
    rw [Real.exp_log (div_pos hcard hα)]; field_simp [hcard.ne']
  simpa only [hcal] using ofReal_exp_div_card_le_lintegral_minScusumStoppingTime hM hint hmgf
    (Real.log ((Fintype.card ι : ℝ) / α))

/-- Single-channel pre-change ARL lower bound `e^b ≤ E_∞[T_i(b)]` for any `i : ι` and `b : ℝ`. -/
theorem ofReal_exp_le_lintegral_channelStoppingTime
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : ι → ℝ} {i : ι}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X i 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X i 0 ω) ∂P_inf ≤ 1) (b : ℝ) :
    ENNReal.ofReal (Real.exp b) ≤
      ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂P_inf := by
  have := hM.prob_inf
  by_cases hb : 0 < b
  · rw [channelStoppingTime_eq_cusumStoppingTime_of_pos f g lam X i hb]
    exact ProbabilityTheory.ofReal_exp_le_lintegral_cusumStoppingTime hb
      (stronglyMeasurable_channelIncrement f g lam X hM.measurable_obs i)
      (integrable_exp_channelIncrement_inf hM lam hint) fun t ↦ by
        filter_upwards [condExp_exp_channelIncrement_eq hM lam i t] with ω hω
        exact hω.le.trans hmgf
  · have hexp : ENNReal.ofReal (Real.exp b) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (not_lt.mp hb))
    have h1 : (1 : ℝ≥0∞) ≤
        ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂P_inf :=
      calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P_inf := by simp
        _ ≤ ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X i b ω) ∂P_inf :=
            lintegral_mono fun ω ↦ (ENat.toENNReal_one).symm.le.trans
              (ENat.toENNReal_mono (one_le_channelStoppingTime f g lam X i b ω))
    exact hexp.trans h1

end MultiChannelFA

/-- Single-stream SCUSUM false-alarm calibration (`eq:scusum_far`): for `ι = Unit` and
`b = |Real.log α|`, `1 / α ≤ E_∞[T_SCUSUM]`. -/
theorem ofReal_inv_le_lintegral_channelStoppingTime_unit
    {f g : Unit → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : Unit → ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    {P_inf : Measure Ω} {P_cp : ℕ → Unit → Measure Ω}
    (hM : IsChangePointFamily f g X P_inf P_cp) {lam : Unit → ℝ}
    (hint : Integrable (fun ω ↦ Real.exp (channelIncrement f g lam X () 0 ω)) P_inf)
    (hmgf : ∫ ω, Real.exp (channelIncrement f g lam X () 0 ω) ∂P_inf = 1)
    {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (1 / α) ≤
      ∫⁻ ω, ENat.toENNReal (channelStoppingTime f g lam X () |Real.log α| ω) ∂P_inf := by
  have hle : 1 / α ≤ Real.exp |Real.log α| := by
    calc 1 / α = Real.exp (-Real.log α) := by rw [Real.exp_neg, Real.exp_log hα, one_div]
      _ ≤ Real.exp |Real.log α| := Real.exp_le_exp.mpr (neg_le_abs (Real.log α))
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (ofReal_exp_le_lintegral_channelStoppingTime hM hint hmgf.le |Real.log α|)

end FalseAlarmBound

end Papers.arxiv_2511_03967
