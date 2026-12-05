module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17851.Defs
public import Papers.arxiv_2505_17851.ExponentialFamily
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Papers.arxiv_2505_17851.CompositeIntegrated
import Papers.arxiv_2505_17851.CompositeMinimax
import Papers.arxiv_2505_17851.CompositeSupremumEndpoint
import Papers.arxiv_2505_17851.ExponentialTilting
import Papers.arxiv_2505_17851.StructuralResults

/-!
# Composite Supremum False-Alarm Control in Single-Parameter Exponential Families

This module formalizes Section VI (Theorem 11 and the Section VI-A normal supremum-null example)
and Appendix F of the paper under standard Lean axioms (building on the worst-case endpoint
attainment lemma `powerFun_twoSidedStatRule_sup_eq_max_endpoints` in
`CompositeSupremumEndpoint.lean`):

1. **Composite supremum exponential-family optimality (Theorem 11)**:
   - `compositeSup_exponentialFamily` establishes the sharp repaired optimality theorem with
     `ℓ ≤ u`, `sSup (powerFun ... '' Θ₀) = α`, and `max (p a) (p b) = α` without requiring
     atomlessness of `T`.
   - `compositeSup_exponentialFamily_det` specializes to strict `ℓ < u` and the deterministic rule
     `detTwoSidedStatRule T ℓ u` when `T` has no point masses under `μ`.
2. **Section VI-A normal supremum-null example**: `powerFun_gaussian_detTwoSidedStatRule`,
   `normalSupAltPrior`, `normalCompositeSup_exists_detTwoSided`, and
   `normalCompositeSup_lebesgue_exists_detTwoSided` instantiate Theorem 11 on the unit-variance
   normal location model over `Θ = [-1, 1]`, `Θ₀ = [-1/5, 1/5]`, `g(t) = √t`, and `α = 1 / 10`.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{theorem:composiste_exponential_supremum}`, `\label{app:composite_supremum}` —
  `compositeSup_exponentialFamily`, `compositeSup_exponentialFamily_det`
- Section VI-A (`lines 786–811`) — `powerFun_gaussian_detTwoSidedStatRule`, `normalSupAltPrior`,
  `normalCompositeSup_exists_detTwoSided`, `normalCompositeSup_lebesgue_exists_detTwoSided`

## Formalization Notes

In Theorem 11 (`arXiv:2505.17851v1`, line 775), strict inequality `ℓ < u` is claimed under the
assumption that `T` takes more than two values; as shown in `StrictIntervalCounterexamples.lean`,
atoms of `T` allow `ℓ = u` even when `T` takes infinitely many values. The sharp general statement
`compositeSup_exponentialFamily` yields `ℓ ≤ u`, while strict `ℓ < u` and deterministic rejection
hold under atomlessness `∀ c, μ {y | T y = c} = 0` (`compositeSup_exponentialFamily_det`).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

private lemma expFamily_density_tvCont {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K : ℝ} (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T) :
    IsDensityFamily μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ) ∧
      HasTVContinuousMutuallyAbsCont μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ) :=
  ⟨isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hDom,
    hasTVContinuousMutuallyAbsCont_expFamilyDensity hh_nonneg hh_pos isCompact_Icc hDom⟩

/-! ### 1. Theorem 11: Composite Supremum Control in Exponential Families -/

section Theorem11

private lemma twoSided_of_threshold_expFamily {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K a b : ℝ} (hmax_lt : max |a| |b| < K) (hab : a ≤ b)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T)
    {g : ℝ → ℝ}
    (Λ₁ : Measure ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ : Set (Icc (-K) K)))
    [IsProbabilityMeasure Λ₁]
    (Λ₀ : Measure {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b})
    [IsProbabilityMeasure Λ₀]
    {α κ : ℝ} (_hα : α ∈ Ioo (0 : ℝ) 1) (hκ_nn : 0 ≤ κ)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g)
    {δStar γ : Y → ℝ} (hδStar : IsRandomizedTest δStar)
    (hIoo : ∀ θ : Icc (-K) K,
      powerFun μ (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η) δStar θ ∈ Ioo (0 : ℝ) 1)
    (_hsSup_eq : sSup (powerFun μ (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η) δStar ''
      {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}) = α)
    (hδStar_eq : ∀ y : Y, δStar y = thresholdDensityRule
      (weightedAltDensity μ (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η)
        ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ) g Λ₁ δStar)
      (integratedNullDensity (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η)
        {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b} Λ₀) κ γ y) :
    ∃ ℓ u : EReal, ℓ ≤ u ∧
      powerFun μ (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η)
        (twoSidedStatRule T ℓ u γ) =
        powerFun μ (fun η : Icc (-K) K ↦ expFamilyDensity μ h T η) δStar := by
  let Θ := Icc (-K) K
  let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc a b}
  let Θ₁ : Set Θ := Θ₀ᶜ
  let f : Θ → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
  obtain ⟨hf, hcont⟩ := expFamily_density_tvCont hh_meas hh_nonneg hT_meas hh_pos hDom
  let H : Y → ℝ := weightedAltDensity μ f Θ₁ g Λ₁ δStar
  let f₀ : Y → ℝ := integratedNullDensity f Θ₀ Λ₀
  have hp_cont : Continuous (powerFun μ f δStar) := hf.continuous_powerFun hcont hδStar
  have hc_cont : Continuous (fun θ : Θ ↦ expFamilyNormConst μ h T θ) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_expFamilyNormConst hh_nonneg hh_pos isCompact_Icc hDom)
  have hdg_cont : Continuous (fun θ : Θ ↦ deriv g (powerFun μ f δStar θ)) := by
    have hcomp : ContinuousOn (fun θ : Θ ↦ deriv g (powerFun μ f δStar θ)) univ :=
      hg.continuousOn_deriv.comp hp_cont.continuousOn fun θ _ ↦ hIoo θ
    exact continuousOn_univ.mp hcomp
  let w₁ : Θ₁ → ℝ := fun θ ↦ deriv g (powerFun μ f δStar θ.1) * expFamilyNormConst μ h T θ.1
  let w₀ : Θ₀ → ℝ := fun θ ↦ expFamilyNormConst μ h T θ.1
  have hw₁_cont : Continuous w₁ :=
    (hdg_cont.comp continuous_subtype_val).mul (hc_cont.comp continuous_subtype_val)
  have hw₀_cont : Continuous w₀ := hc_cont.comp continuous_subtype_val
  have hw₁_pos : ∀ θ : Θ₁, 0 < w₁ θ := fun θ ↦
    mul_pos (hasPosDerivOnOpenUnit_iff.mp hg_pos _ (hIoo θ.1))
      (expFamilyNormConst_pos hh_nonneg hh_pos (hDom θ.1.2))
  have hw₀_pos : ∀ θ : Θ₀, 0 < w₀ θ := fun θ ↦
    expFamilyNormConst_pos hh_nonneg hh_pos (hDom θ.1.2)
  have hw₁_bdd : ∃ M₁ : ℝ, ∀ θ : Θ,
      |deriv g (powerFun μ f δStar θ) * expFamilyNormConst μ h T θ| ≤ M₁ := by
    have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
    have h0_mem : (-K : ℝ) ∈ Θ := left_mem_Icc.mpr (by linarith [abs_nonneg a])
    have hc_prod : Continuous (fun θ : Θ ↦
        |deriv g (powerFun μ f δStar θ) * expFamilyNormConst μ h T θ|) :=
      (hdg_cont.mul hc_cont).abs
    obtain ⟨θm, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨⟨-K, h0_mem⟩, mem_univ _⟩
      hc_prod.continuousOn
    exact ⟨|deriv g (powerFun μ f δStar θm) * expFamilyNormConst μ h T θm|,
      fun θ ↦ hmax (mem_univ θ)⟩
  obtain ⟨M₁, hM₁⟩ := hw₁_bdd
  have hw₀_bdd : ∃ M₀ : ℝ, ∀ θ : Θ, |expFamilyNormConst μ h T θ| ≤ M₀ := by
    have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
    have h0_mem : (-K : ℝ) ∈ Θ := left_mem_Icc.mpr (by linarith [abs_nonneg a])
    obtain ⟨θm, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨⟨-K, h0_mem⟩, mem_univ _⟩
      hc_cont.abs.continuousOn
    exact ⟨|expFamilyNormConst μ h T θm|, fun θ ↦ hmax (mem_univ θ)⟩
  obtain ⟨M₀, hM₀⟩ := hw₀_bdd
  have hw₁_int : Integrable w₁ Λ₁ :=
    Integrable.of_bound hw₁_cont.measurable.aestronglyMeasurable M₁
      (Filter.Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hM₁ θ.1)
  have hw₀_int : Integrable w₀ Λ₀ :=
    Integrable.of_bound hw₀_cont.measurable.aestronglyMeasurable M₀
      (Filter.Eventually.of_forall fun θ ↦ by rw [Real.norm_eq_abs]; exact hM₀ θ.1)
  have hw₁_exp_int : ∀ z : ℝ, Integrable (fun θ : Θ₁ ↦ w₁ θ * Real.exp (θ.1 * z)) Λ₁ := fun z ↦ by
    have heq : (fun θ : Θ₁ ↦ w₁ θ * Real.exp ((θ.1 : ℝ) * z)) =
        fun θ ↦ Real.exp ((θ.1 : ℝ) * z) * w₁ θ := funext fun _ ↦ mul_comm _ _
    rw [heq]
    refine hw₁_int.bdd_mul (c := Real.exp (K * |z|))
      (Real.continuous_exp.comp
        ((continuous_subtype_val.comp continuous_subtype_val).mul
          continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : |(θ.1 : ℝ)| ≤ K := abs_le.mpr θ.1.2
    exact Real.exp_le_exp.mpr ((le_abs_self ((θ.1 : ℝ) * z)).trans
      ((abs_mul (θ.1 : ℝ) z).trans_le (mul_le_mul_of_nonneg_right h1 (abs_nonneg z))))
  have hw₀_exp_int : ∀ z : ℝ, Integrable (fun θ : Θ₀ ↦ w₀ θ * Real.exp (θ.1 * z)) Λ₀ := fun z ↦ by
    have heq : (fun θ : Θ₀ ↦ w₀ θ * Real.exp ((θ.1 : ℝ) * z)) =
        fun θ ↦ Real.exp ((θ.1 : ℝ) * z) * w₀ θ := funext fun _ ↦ mul_comm _ _
    rw [heq]
    refine hw₀_int.bdd_mul (c := Real.exp (K * |z|))
      (Real.continuous_exp.comp
        ((continuous_subtype_val.comp continuous_subtype_val).mul
          continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : |(θ.1 : ℝ)| ≤ K := abs_le.mpr θ.1.2
    exact Real.exp_le_exp.mpr ((le_abs_self ((θ.1 : ℝ) * z)).trans
      ((abs_mul (θ.1 : ℝ) z).trans_le (mul_le_mul_of_nonneg_right h1 (abs_nonneg z))))
  have hH_factor : ∀ y : Y, H y = h y * ∫ θ : Θ₁, w₁ θ * Real.exp (θ.1 * T y) ∂Λ₁ := fun y ↦ by
    dsimp only [H]
    rw [weightedAltDensity_apply]
    have heq : (fun θ : Θ₁ ↦ deriv g (powerFun μ f δStar θ.1) * f θ.1 y) =
        fun θ : Θ₁ ↦ h y * (w₁ θ * Real.exp (θ.1 * T y)) := by
      ext θ; dsimp [f, w₁]; rw [expFamilyDensity_apply]; ring
    rw [heq, integral_const_mul]
  have hf₀_factor : ∀ y : Y, f₀ y = h y * ∫ θ : Θ₀, w₀ θ * Real.exp (θ.1 * T y) ∂Λ₀ := fun y ↦ by
    dsimp only [f₀]
    rw [integratedNullDensity_apply]
    have heq : (fun θ : Θ₀ ↦ f θ.1 y) = fun θ : Θ₀ ↦ h y * (w₀ θ * Real.exp (θ.1 * T y)) := by
      ext θ; dsimp [f, w₀]; rw [expFamilyDensity_apply]; ring
    rw [heq, integral_const_mul]
  have hH_pos_of_h : ∀ y : Y, 0 < h y → 0 < H y := fun y hy ↦ by
    rw [hH_factor y]
    refine mul_pos hy ?_
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (hw₁_pos θ).le (Real.exp_pos _).le)
      (hw₁_exp_int (T y))]
    have hsupp : Function.support (fun θ : Θ₁ ↦ w₁ θ * Real.exp (θ.1 * T y)) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hw₁_pos θ) (Real.exp_pos _)).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hκ_pos : 0 < κ := by
    refine lt_of_le_of_ne hκ_nn ?_
    intro h0
    have hκ0 : κ = 0 := h0.symm
    have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
    have ha_mem : a ∈ Θ := ⟨by linarith [(abs_lt.mp ha_abs).1],
      by linarith [(abs_lt.mp ha_abs).2]⟩
    have h1_all : ∀ y : Y, δStar y * f ⟨a, ha_mem⟩ y = f ⟨a, ha_mem⟩ y := fun y ↦ by
      rcases eq_or_lt_of_le (hh_nonneg y) with hy0 | hy_pos
      · simp [f, expFamilyDensity_apply, ← hy0]
      · have hδ1 : δStar y = 1 := by
          rw [hδStar_eq y, thresholdDensityRule_apply, ite_eq_left]
          rw [hκ0, zero_mul]
          exact hH_pos_of_h y hy_pos
        rw [hδ1, one_mul]
    have hp1 : powerFun μ f δStar ⟨a, ha_mem⟩ = 1 := by
      rw [powerFun_apply]
      simp_rw [h1_all]
      exact hf.integral_eq_one ⟨a, ha_mem⟩
    linarith [(hIoo ⟨a, ha_mem⟩).2]
  have hK₁_pos : 0 < ∫ θ : Θ₁, w₁ θ ∂Λ₁ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ (hw₁_pos θ).le) hw₁_int]
    have hsupp : Function.support w₁ = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hw₁_pos θ).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hK₂_pos : 0 < ∫ θ : Θ₀, w₀ θ ∂Λ₀ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ (hw₀_pos θ).le) hw₀_int]
    have hsupp : Function.support w₀ = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]; exact (hw₀_pos θ).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  let K₁ : ℝ := ∫ θ : Θ₁, w₁ θ ∂Λ₁
  let K₂ : ℝ := ∫ θ : Θ₀, w₀ θ ∂Λ₀
  let P₁ : Measure Θ₁ := Λ₁.withDensity (fun θ ↦ ENNReal.ofReal (w₁ θ / K₁))
  let P₀ : Measure Θ₀ := Λ₀.withDensity (fun θ ↦ ENNReal.ofReal (w₀ θ / K₂))
  have hP₁_prob : IsProbabilityMeasure P₁ := by
    rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw₁_int.div_const K₁)
        (Filter.Eventually.of_forall fun θ ↦ div_nonneg (hw₁_pos θ).le hK₁_pos.le),
      integral_div, div_self hK₁_pos.ne', ENNReal.ofReal_one]
  have hP₀_prob : IsProbabilityMeasure P₀ := by
    rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw₀_int.div_const K₂)
        (Filter.Eventually.of_forall fun θ ↦ div_nonneg (hw₀_pos θ).le hK₂_pos.le),
      integral_div, div_self hK₂_pos.ne', ENNReal.ofReal_one]
  let φ₁ : Θ₁ → ℝ := fun θ ↦ (θ.1 : ℝ)
  let φ₀ : Θ₀ → ℝ := fun θ ↦ (θ.1 : ℝ)
  have hφ₁_meas : Measurable φ₁ := measurable_subtype_coe.comp measurable_subtype_coe
  have hφ₀_meas : Measurable φ₀ := measurable_subtype_coe.comp measurable_subtype_coe
  let F_U : Measure ℝ := P₁.map φ₁
  let F_V : Measure ℝ := P₀.map φ₀
  have hFU_prob : IsProbabilityMeasure F_U :=
    (Measure.isProbabilityMeasure_map_iff hφ₁_meas.aemeasurable).mpr hP₁_prob
  have hFV_prob : IsProbabilityMeasure F_V :=
    (Measure.isProbabilityMeasure_map_iff hφ₀_meas.aemeasurable).mpr hP₀_prob
  have hFU_bdd : F_U (Icc (-K) K)ᶜ = 0 := by
    rw [Measure.map_apply hφ₁_meas measurableSet_Icc.compl]
    have h_pre : φ₁ ⁻¹' (Icc (-K) K)ᶜ = ∅ := by
      ext θ; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, φ₁]
      exact θ.1.2
    rw [h_pre, measure_empty]
  have hFV_bdd : F_V (Icc (-K) K)ᶜ = 0 := by
    rw [Measure.map_apply hφ₀_meas measurableSet_Icc.compl]
    have h_pre : φ₀ ⁻¹' (Icc (-K) K)ᶜ = ∅ := by
      ext θ; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not, φ₀]
      exact θ.1.2
    rw [h_pre, measure_empty]
  have hFU_out : F_U (Icc a b) = 0 := by
    rw [Measure.map_apply hφ₁_meas measurableSet_Icc]
    have h_pre : φ₁ ⁻¹' Icc a b = ∅ := by
      ext θ
      have hnot : (θ.1 : ℝ) ∉ Icc a b := θ.2
      simp [φ₁, hnot]
    rw [h_pre, measure_empty]
  have hFV_in : F_V (Icc a b)ᶜ = 0 := by
    rw [Measure.map_apply hφ₀_meas measurableSet_Icc.compl]
    have h_pre : φ₀ ⁻¹' (Icc a b)ᶜ = ∅ := by
      ext θ
      have hmem : (θ.1 : ℝ) ∈ Icc a b := θ.2
      simp [φ₀, hmem]
    rw [h_pre, measure_empty]
  obtain ⟨_, han_U, _, htilt_U⟩ := tilted_bounded_same_support_and_cgf_derivs ⟨K, hFU_bdd⟩
  obtain ⟨_, han_V, _, htilt_V⟩ := tilted_bounded_same_support_and_cgf_derivs ⟨K, hFV_bdd⟩
  have hc_U_eq : ∀ z : ℝ, ∫ u, Real.exp (z * u) ∂F_U =
      K₁⁻¹ * ∫ θ : Θ₁, w₁ θ * Real.exp (θ.1 * z) ∂Λ₁ := fun z ↦ by
    rw [integral_map hφ₁_meas.aemeasurable
        (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (z * u)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (hw₁_cont.measurable.div_const K₁).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun θ : Θ₁ ↦ (ENNReal.ofReal (w₁ θ / K₁)).toReal • Real.exp (z * φ₁ θ)) =
        fun θ : Θ₁ ↦ K₁⁻¹ * (w₁ θ * Real.exp (θ.1 * z)) := by
      ext θ
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hw₁_pos θ).le hK₁_pos.le)]
      rw [mul_comm z (φ₁ θ)]; dsimp [φ₁]; ring
    rw [heq, integral_const_mul]
  have hc_V_eq : ∀ z : ℝ, ∫ v, Real.exp (z * v) ∂F_V =
      K₂⁻¹ * ∫ θ : Θ₀, w₀ θ * Real.exp (θ.1 * z) ∂Λ₀ := fun z ↦ by
    rw [integral_map hφ₀_meas.aemeasurable
        (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (z * v)).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul
        (hw₀_cont.measurable.div_const K₂).ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun θ : Θ₀ ↦ (ENNReal.ofReal (w₀ θ / K₂)).toReal • Real.exp (z * φ₀ θ)) =
        fun θ : Θ₀ ↦ K₂⁻¹ * (w₀ θ * Real.exp (θ.1 * z)) := by
      ext θ
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hw₀_pos θ).le hK₂_pos.le)]
      rw [mul_comm z (φ₀ θ)]; dsimp [φ₀]; ring
    rw [heq, integral_const_mul]
  have hc_U_pos : ∀ z : ℝ, 0 < ∫ u, Real.exp (z * u) ∂F_U := fun z ↦ by
    rw [hc_U_eq z]
    refine mul_pos (inv_pos.mpr hK₁_pos) ?_
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (hw₁_pos θ).le (Real.exp_pos _).le)
      (hw₁_exp_int z)]
    have hsupp : Function.support (fun θ : Θ₁ ↦ w₁ θ * Real.exp (θ.1 * z)) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hw₁_pos θ) (Real.exp_pos _)).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hc_V_pos : ∀ z : ℝ, 0 < ∫ v, Real.exp (z * v) ∂F_V := fun z ↦ by
    rw [hc_V_eq z]
    refine mul_pos (inv_pos.mpr hK₂_pos) ?_
    rw [integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (hw₀_pos θ).le (Real.exp_pos _).le)
      (hw₀_exp_int z)]
    have hsupp : Function.support (fun θ : Θ₀ ↦ w₀ θ * Real.exp (θ.1 * z)) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hw₀_pos θ) (Real.exp_pos _)).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  let c₀ : ℝ := Real.log (κ * K₂ / K₁)
  let ψ : ℝ → ℝ := fun z ↦ cgf (id : ℝ → ℝ) F_U z - cgf (id : ℝ → ℝ) F_V z - c₀
  have hcgf_U : cgf (id : ℝ → ℝ) F_U = fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F_U) := rfl
  have hcgf_V : cgf (id : ℝ → ℝ) F_V = fun t ↦ Real.log (∫ v, Real.exp (t * v) ∂F_V) := rfl
  have han_ψ : AnalyticOnNhd ℝ ψ univ := (han_U.sub han_V).sub analyticOnNhd_const
  have hψ_d1 : deriv ψ = fun t ↦
      deriv (cgf (id : ℝ → ℝ) F_U) t - deriv (cgf (id : ℝ → ℝ) F_V) t := by
    ext t
    exact (((han_U t (mem_univ t)).differentiableAt.hasDerivAt.sub
      (han_V t (mem_univ t)).differentiableAt.hasDerivAt).sub_const c₀).deriv
  have hψ_deriv2 : ∀ x : ℝ, deriv ψ x = 0 → 0 < deriv (deriv ψ) x := by
    intro x hx
    obtain ⟨hUx_prob, hUx_ac, _, _, hUx_lp, hUx_mean, hUx_var⟩ := htilt_U x
    obtain ⟨hVx_prob, hVx_ac, _, _, hVx_lp, hVx_mean, hVx_var⟩ := htilt_V x
    have hmean_eq : ∫ u, u ∂(F_U.tilted (fun u : ℝ ↦ x * u)) =
        ∫ v, v ∂(F_V.tilted (fun v : ℝ ↦ x * v)) := by
      change _ = ∫ v, v ∂(F_V.tilted (fun u : ℝ ↦ x * u))
      rw [hUx_mean, hVx_mean]
      have hx' := hx
      rw [hψ_d1] at hx'
      exact sub_eq_zero.mp hx'
    have hUx_out : (F_U.tilted (fun u : ℝ ↦ x * u)) (Icc a b) = 0 := hUx_ac hFU_out
    have hVx_in : (F_V.tilted (fun v : ℝ ↦ x * v)) (Icc a b)ᶜ = 0 := hVx_ac hFV_in
    have hvar_lt := variance_lt_of_supported_Icc_and_outside hab hVx_in hUx_out hUx_lp hmean_eq
    have hd2 : deriv (deriv ψ) x =
        deriv (deriv (cgf (id : ℝ → ℝ) F_U)) x - deriv (deriv (cgf (id : ℝ → ℝ) F_V)) x := by
      rw [hψ_d1]
      exact ((han_U.deriv x (mem_univ x)).differentiableAt.hasDerivAt.sub
        (han_V.deriv x (mem_univ x)).differentiableAt.hasDerivAt).deriv
    rw [hd2, hcgf_U, hcgf_V, ← hUx_var, ← hVx_var]
    exact sub_pos.mpr hvar_lt
  have hψ_sqc := strictQuasiconvex_of_analytic_deriv_snd_pos han_ψ hψ_deriv2
  have hψ_cont : Continuous ψ := han_ψ.continuous
  have hψ_sign : ∀ y : Y, 0 < h y →
      (0 < ψ (T y) ↔ κ * f₀ y < H y) ∧
      (ψ (T y) = 0 ↔ H y = κ * f₀ y) ∧
      (ψ (T y) < 0 ↔ H y < κ * f₀ y) := by
    intro y hy
    have hU_ty := hc_U_pos (T y)
    have hV_ty := hc_V_pos (T y)
    have hH_eq : H y = h y * K₁ * ∫ u, Real.exp (T y * u) ∂F_U := by
      rw [hH_factor y, hc_U_eq (T y)]
      have hcancel : K₁ * (K₁⁻¹ * ∫ θ : Θ₁, w₁ θ * Real.exp (θ.1 * T y) ∂Λ₁) =
          ∫ θ : Θ₁, w₁ θ * Real.exp (θ.1 * T y) ∂Λ₁ := by
        rw [← mul_assoc, mul_inv_cancel₀ hK₁_pos.ne', one_mul]
      rw [mul_assoc (h y) K₁, hcancel]
    have hf₀_eq : f₀ y = h y * K₂ * ∫ v, Real.exp (T y * v) ∂F_V := by
      rw [hf₀_factor y, hc_V_eq (T y)]
      have hcancel : K₂ * (K₂⁻¹ * ∫ θ : Θ₀, w₀ θ * Real.exp (θ.1 * T y) ∂Λ₀) =
          ∫ θ : Θ₀, w₀ θ * Real.exp (θ.1 * T y) ∂Λ₀ := by
        rw [← mul_assoc, mul_inv_cancel₀ hK₂_pos.ne', one_mul]
      rw [mul_assoc (h y) K₂, hcancel]
    have hlog_eq : Real.log (H y) - Real.log (κ * f₀ y) = ψ (T y) := by
      rw [hH_eq, hf₀_eq]
      have h1 : Real.log (h y * K₁ * ∫ u, Real.exp (T y * u) ∂F_U) =
          Real.log (h y) + Real.log K₁ + Real.log (∫ u, Real.exp (T y * u) ∂F_U) := by
        rw [Real.log_mul (mul_pos hy hK₁_pos).ne' hU_ty.ne',
          Real.log_mul hy.ne' hK₁_pos.ne']
      have h2 : Real.log (κ * (h y * K₂ * ∫ v, Real.exp (T y * v) ∂F_V)) =
          Real.log κ + Real.log (h y) + Real.log K₂ +
            Real.log (∫ v, Real.exp (T y * v) ∂F_V) := by
        rw [Real.log_mul hκ_pos.ne' (mul_pos (mul_pos hy hK₂_pos) hV_ty).ne',
          Real.log_mul (mul_pos hy hK₂_pos).ne' hV_ty.ne',
          Real.log_mul hy.ne' hK₂_pos.ne']
        ring
      have h3 : c₀ = Real.log κ + Real.log K₂ - Real.log K₁ := by
        dsimp [c₀]
        rw [Real.log_div (mul_pos hκ_pos hK₂_pos).ne' hK₁_pos.ne',
          Real.log_mul hκ_pos.ne' hK₂_pos.ne']
      have hψ_val : ψ (T y) = Real.log (∫ u, Real.exp (T y * u) ∂F_U) -
          Real.log (∫ v, Real.exp (T y * v) ∂F_V) - c₀ := rfl
      rw [hψ_val, h1, h2, h3]
      ring
    have hH_y_pos : 0 < H y := hH_pos_of_h y hy
    have hκf_pos : 0 < κ * f₀ y := by
      rw [hf₀_eq]; exact mul_pos hκ_pos (mul_pos (mul_pos hy hK₂_pos) hV_ty)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hlog_eq, sub_pos, Real.log_lt_log_iff hκf_pos hH_y_pos]
    · rw [← hlog_eq, sub_eq_zero, Real.log_injOn_pos.eq_iff hH_y_pos hκf_pos]
    · rw [← hlog_eq, sub_neg, Real.log_lt_log_iff hH_y_pos hκf_pos]
  have hψ_ne : ∃ x : ℝ, ψ x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
    have ha_mem : a ∈ Θ := ⟨by linarith [(abs_lt.mp ha_abs).1],
      by linarith [(abs_lt.mp ha_abs).2]⟩
    have h1_all : ∀ y : Y, δStar y * f ⟨a, ha_mem⟩ y = f ⟨a, ha_mem⟩ y := fun y ↦ by
      rcases eq_or_lt_of_le (hh_nonneg y) with hy0 | hy_pos
      · simp [f, expFamilyDensity_apply, ← hy0]
      · have hκ_lt : κ * f₀ y < H y := (hψ_sign y hy_pos).1.mp (hpos (T y))
        have hδ1 : δStar y = 1 := by
          rw [hδStar_eq y, thresholdDensityRule_apply, ite_eq_left hκ_lt]
        rw [hδ1, one_mul]
    have hp1 : powerFun μ f δStar ⟨a, ha_mem⟩ = 1 := by
      rw [powerFun_apply]; simp_rw [h1_all]; exact hf.integral_eq_one ⟨a, ha_mem⟩
    linarith [(hIoo ⟨a, ha_mem⟩).2]
  let J : Set ℝ := {x : ℝ | ψ x ≤ 0}
  let ℓ : EReal := sInf ((fun x : ℝ ↦ (x : EReal)) '' J)
  let u : EReal := sSup ((fun x : ℝ ↦ (x : EReal)) '' J)
  have hbounds := exists_ereal_bounds_of_strictQuasiconvex hψ_cont hψ_sqc hψ_ne
  dsimp only at hbounds
  obtain ⟨hℓu, h_out, h_in, h_bd, _⟩ := hbounds
  have hmatch : ∀ y : Y, 0 < h y → twoSidedStatRule T ℓ u γ y = δStar y := fun y hy ↦ by
    rw [hδStar_eq y, thresholdDensityRule_apply, twoSidedStatRule_apply]
    by_cases hout : u < (T y : EReal) ∨ (T y : EReal) < ℓ
    · rw [ite_eq_left hout, ite_eq_left ((hψ_sign y hy).1.mp (h_out (T y) hout))]
    · rw [ite_eq_right hout]
      by_cases hbd : (T y : EReal) = ℓ ∨ (T y : EReal) = u
      · have heq := (hψ_sign y hy).2.1.mp (h_bd (T y) hbd)
        rw [ite_eq_left hbd, ite_eq_right (not_lt_of_ge heq.le), ite_eq_left heq]
      · have hℓ_lt : ℓ < (T y : EReal) := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inr h)) fun h ↦ hbd (Or.inl h.symm)
        have hlt_u : (T y : EReal) < u := lt_of_le_of_ne
          (not_lt.mp fun h ↦ hout (Or.inl h)) fun h ↦ hbd (Or.inr h)
        have hlt := (hψ_sign y hy).2.2.mp (h_in (T y) hℓ_lt hlt_u)
        rw [ite_eq_right hbd, ite_eq_right (not_lt_of_gt hlt), ite_eq_right hlt.ne]
  refine ⟨ℓ, u, hℓu, ?_⟩
  ext θ
  rw [powerFun_apply, powerFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rcases eq_or_lt_of_le (hh_nonneg y) with hy0 | hy_pos
  · simp [expFamilyDensity_apply, ← hy0]
  · rw [hmatch y hy_pos]

/-- **Theorem 11 (Repaired General Form)**: for a single-parameter exponential family on
`Θ = Icc (-K) K ⊆ expFamilyDomain μ h T` with composite null `Θ₀ = [a, b]` (`max |a| |b| < K`,
`a ≤ b`) and regular utility `g` with `HasPosDerivOnOpenUnit g`, there exist `ℓ ≤ u` in `EReal`
and a randomized boundary tie-breaker `γ` such that `twoSidedStatRule T ℓ u γ` is optimal for
supremum false-alarm control and attains `sSup (powerFun '' Θ₀) = max (p a) (p b) = α`. -/
theorem compositeSup_exponentialFamily {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K a b : ℝ} (hmax_lt : max |a| |b| < K) (hab : a ≤ b)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T)
    {g : ℝ → ℝ}
    (Λ₁ : Measure ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ : Set (Icc (-K) K)))
    [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ (ℓ u : EReal) (γ : Y → ℝ), ℓ ≤ u ∧ IsRandomizedTest γ ∧
      IsOptimalCompositeSup μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ)
        {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b} ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ)
        g Λ₁ α (twoSidedStatRule T ℓ u γ) ∧
      sSup (powerFun μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ)
        (twoSidedStatRule T ℓ u γ) '' {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}) = α ∧
      max (powerFun μ (expFamilyDensity μ h T) (twoSidedStatRule T ℓ u γ) a)
        (powerFun μ (expFamilyDensity μ h T) (twoSidedStatRule T ℓ u γ) b) = α := by
  let Θ := Icc (-K) K
  let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc a b}
  let Θ₁ : Set Θ := Θ₀ᶜ
  let f : Θ → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
  obtain ⟨hf, hcont⟩ := expFamily_density_tvCont hh_meas hh_nonneg hT_meas hh_pos hDom
  have hΘ₀_closed : IsClosed Θ₀ := isClosed_Icc.preimage continuous_subtype_val
  have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
  have hb_abs : |b| < K := (le_max_right _ _).trans_lt hmax_lt
  have ha_mem : a ∈ Θ := ⟨by linarith [(abs_lt.mp ha_abs).1],
    by linarith [(abs_lt.mp ha_abs).2]⟩
  have hb_mem : b ∈ Θ := ⟨by linarith [(abs_lt.mp hb_abs).1],
    by linarith [(abs_lt.mp hb_abs).2]⟩
  have hΘ₀_ne : Θ₀.Nonempty := ⟨⟨a, ha_mem⟩, left_mem_Icc.mpr hab⟩
  obtain ⟨δStar, Λ₀, κ, γ, hopt, hsSup_eq, hΛ₀, hκ_nn, hγ, _, _, hδStar_eq⟩ :=
    compositeSup_exists_thresholdDensityRule hf hcont hΘ₀_closed hΘ₀_ne Λ₁ hα hg hg_pos
  have hIoo : ∀ θ : Θ, powerFun μ f δStar θ ∈ Ioo (0 : ℝ) 1 :=
    (compositeSup_sSup_eq_alpha_of_optimal hf hcont hΘ₀_ne Λ₁ hα hg hg_pos hopt).2.1
  have hδStar : IsRandomizedTest δStar := (isOptimalCompositeSup_iff.mp hopt).1
  obtain ⟨ℓ, u, hℓu, hp_eq⟩ := twoSided_of_threshold_expFamily hh_meas hh_nonneg hT_meas hh_pos
    hmax_lt hab hDom Λ₁ Λ₀ hα hκ_nn hg hg_pos hδStar hIoo hsSup_eq hδStar_eq
  let δTS : Y → ℝ := twoSidedStatRule T ℓ u γ
  have hδTS : IsRandomizedTest δTS := isRandomizedTest_twoSidedStatRule hT_meas ℓ u hγ
  have hopt_ts : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δTS := by
    rw [isOptimalCompositeSup_iff] at hopt ⊢
    refine ⟨hδTS, fun θ hθ ↦ ?_, fun δ hδ hfeas ↦ ?_⟩
    · rw [hp_eq]; exact hopt.2.1 θ hθ
    · have hle := hopt.2.2 δ hδ hfeas
      have heq : (∫ θ : Θ₁, g (powerFun μ f δTS θ) ∂Λ₁) =
          ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hp_eq])
      exact hle.trans_eq heq.symm
  have hsSup_ts : sSup (powerFun μ f δTS '' Θ₀) = α := by rw [hp_eq, hsSup_eq]
  have hp_coe : ∀ θ : Θ, powerFun μ f δTS θ = powerFun μ (expFamilyDensity μ h T) δTS (θ : ℝ) :=
    fun θ ↦ by rw [powerFun_apply, powerFun_apply]
  have himg : powerFun μ f δTS '' Θ₀ =
      powerFun μ (expFamilyDensity μ h T) δTS '' Icc a b := by
    ext r
    constructor
    · rintro ⟨⟨θ, hθK⟩, hθ₀, rfl⟩; exact ⟨θ, hθ₀, (hp_coe ⟨θ, hθK⟩).symm⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hθK : θ ∈ Θ :=
        ⟨by linarith [(abs_lt.mp ha_abs).1, hθ.1], by linarith [(abs_lt.mp hb_abs).2, hθ.2]⟩
      exact ⟨⟨θ, hθK⟩, hθ, hp_coe ⟨θ, hθK⟩⟩
  have hmax_eq :
      max (powerFun μ (expFamilyDensity μ h T) δTS a)
        (powerFun μ (expFamilyDensity μ h T) δTS b) = α := by
    rw [← powerFun_twoSidedStatRule_sup_eq_max_endpoints hh_meas hh_nonneg hT_meas hh_pos
      hmax_lt hab hDom hℓu hγ, ← himg, hsSup_ts]
  exact ⟨ℓ, u, γ, hℓu, hγ, hopt_ts, hsSup_ts, hmax_eq⟩

/-- **Theorem 11 (Deterministic Strict-Interval Specialization)**: when the sufficient statistic `T`
has no point masses under `μ` (`∀ c, μ {y | T y = c} = 0`), the optimal two-sided rule simplifies
to the deterministic test `detTwoSidedStatRule T ℓ u` with strict inequality `ℓ < u`. -/
theorem compositeSup_exponentialFamily_det {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h T : Y → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
    (hT_meas : Measurable T) (hT_atomless : ∀ c : ℝ, μ {y | T y = c} = 0)
    (hh_pos : μ {y | 0 < h y} ≠ 0)
    {K a b : ℝ} (hmax_lt : max |a| |b| < K) (hab : a ≤ b)
    (hDom : Icc (-K) K ⊆ expFamilyDomain μ h T)
    {g : ℝ → ℝ}
    (Λ₁ : Measure ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ : Set (Icc (-K) K)))
    [IsProbabilityMeasure Λ₁]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hg : IsRegularUtility g) (hg_pos : HasPosDerivOnOpenUnit g) :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalCompositeSup μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ)
        {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b} ({θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}ᶜ)
        g Λ₁ α (detTwoSidedStatRule T ℓ u) ∧
      sSup (powerFun μ (fun θ : Icc (-K) K ↦ expFamilyDensity μ h T θ)
        (detTwoSidedStatRule T ℓ u) '' {θ : Icc (-K) K | (θ : ℝ) ∈ Icc a b}) = α ∧
      max (powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) a)
        (powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) b) = α := by
  let Θ := Icc (-K) K
  let Θ₀ : Set Θ := {θ : Θ | (θ : ℝ) ∈ Icc a b}
  let Θ₁ : Set Θ := Θ₀ᶜ
  let f : Θ → Y → ℝ := fun θ ↦ expFamilyDensity μ h T θ
  have hf : IsDensityFamily μ f :=
    isDensityFamily_expFamilyDensity hh_meas hh_nonneg hT_meas hh_pos hDom
  obtain ⟨ℓ, u, γ, hℓu, _, hopt, hsSup_eq, _⟩ :=
    compositeSup_exponentialFamily hh_meas hh_nonneg hT_meas hh_pos hmax_lt hab hDom Λ₁ hα hg
      hg_pos
  have hT_null : ∀ e : EReal, μ {y | (T y : EReal) = e} = 0 := fun e ↦ by
    induction e using EReal.rec with
    | bot => simp
    | coe c => simpa using hT_atomless c
    | top => simp
  have ha_abs : |a| < K := (le_max_left _ _).trans_lt hmax_lt
  have ha_mem : a ∈ Θ := ⟨by linarith [(abs_lt.mp ha_abs).1],
    by linarith [(abs_lt.mp ha_abs).2]⟩
  have hℓ_ne : ℓ ≠ u := by
    rintro rfl
    have hae_ne : ∀ᵐ y ∂μ, (T y : EReal) ≠ ℓ := ae_iff.mpr (by simpa using hT_null ℓ)
    have hae_one : twoSidedStatRule T ℓ ℓ γ =ᵐ[μ] alwaysRejectRule := by
      filter_upwards [hae_ne] with y hy
      rw [twoSidedStatRule_apply, alwaysRejectRule_apply]
      rcases lt_trichotomy (T y : EReal) ℓ with h1 | h1 | h1
      · exact ite_eq_left (Or.inr h1)
      · exact absurd h1 hy
      · exact ite_eq_left (Or.inl h1)
    have hpow1 : powerFun μ f (twoSidedStatRule T ℓ ℓ γ) ⟨a, ha_mem⟩ = 1 := by
      rw [powerFun_congr_ae hae_one, hf.powerFun_alwaysRejectRule]
    have hle := (isOptimalCompositeSup_iff.mp hopt).2.1 ⟨a, ha_mem⟩ (left_mem_Icc.mpr hab)
    linarith [hα.2]
  have hbd_null : μ {y | (T y : EReal) = ℓ ∨ (T y : EReal) = u} = 0 :=
    measure_union_null (hT_null ℓ) (hT_null u)
  have hae_det : detTwoSidedStatRule T ℓ u =ᵐ[μ] twoSidedStatRule T ℓ u γ := by
    have hae_not : ∀ᵐ y ∂μ, ¬ ((T y : EReal) = ℓ ∨ (T y : EReal) = u) := by
      rw [ae_iff]; convert hbd_null using 2; ext y; simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae_not] with y hy
    rw [detTwoSidedStatRule_eq_twoSidedStatRule, twoSidedStatRule_apply, twoSidedStatRule_apply]
    by_cases h1 : u < (T y : EReal) ∨ (T y : EReal) < ℓ <;> simp [h1, hy]
  have hp_eq : powerFun μ f (detTwoSidedStatRule T ℓ u) =
      powerFun μ f (twoSidedStatRule T ℓ u γ) := powerFun_congr_ae hae_det
  have hopt_det : IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α (detTwoSidedStatRule T ℓ u) := by
    rw [isOptimalCompositeSup_iff] at hopt ⊢
    refine ⟨isRandomizedTest_detTwoSidedStatRule hT_meas ℓ u, fun θ hθ ↦ ?_, fun δ hδ hfeas ↦ ?_⟩
    · rw [hp_eq]; exact hopt.2.1 θ hθ
    · have hle := hopt.2.2 δ hδ hfeas
      have heq : (∫ θ : Θ₁, g (powerFun μ f (detTwoSidedStatRule T ℓ u) θ) ∂Λ₁) =
          ∫ θ : Θ₁, g (powerFun μ f (twoSidedStatRule T ℓ u γ) θ) ∂Λ₁ :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by dsimp only; rw [hp_eq])
      exact hle.trans_eq heq.symm
  have hsSup_det : sSup (powerFun μ f (detTwoSidedStatRule T ℓ u) '' Θ₀) = α := by
    rw [hp_eq, hsSup_eq]
  have hp_coe : ∀ θ : Θ, powerFun μ f (detTwoSidedStatRule T ℓ u) θ =
      powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) (θ : ℝ) := fun θ ↦ by
    rw [powerFun_apply, powerFun_apply]
  have hmax_det :
      max (powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) a)
        (powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) b) = α := by
    rw [detTwoSidedStatRule_eq_twoSidedStatRule,
      ← powerFun_twoSidedStatRule_sup_eq_max_endpoints hh_meas hh_nonneg hT_meas hh_pos
        hmax_lt hab hDom hℓu isRandomizedTest_alwaysRejectRule]
    have himg : powerFun μ f (detTwoSidedStatRule T ℓ u) '' Θ₀ =
        powerFun μ (expFamilyDensity μ h T) (detTwoSidedStatRule T ℓ u) '' Icc a b := by
      ext r
      constructor
      · rintro ⟨⟨θ, hθK⟩, hθ₀, rfl⟩; exact ⟨θ, hθ₀, (hp_coe ⟨θ, hθK⟩).symm⟩
      · rintro ⟨θ, hθ, rfl⟩
        have hb_abs : |b| < K := (le_max_right _ _).trans_lt hmax_lt
        have hθK : θ ∈ Θ :=
          ⟨by linarith [(abs_lt.mp ha_abs).1, hθ.1], by linarith [(abs_lt.mp hb_abs).2, hθ.2]⟩
        exact ⟨⟨θ, hθK⟩, hθ, hp_coe ⟨θ, hθK⟩⟩
    rw [← detTwoSidedStatRule_eq_twoSidedStatRule, ← himg, hsSup_det]
  exact ⟨ℓ, u, lt_of_le_of_ne hℓu hℓ_ne, hopt_det, hsSup_det, hmax_det⟩

end Theorem11

/-! ### 2. Section VI-A Normal Supremum-Null Example -/

section NormalExample

/-- Closed-form CDF representation of the power function of a deterministic two-sided threshold
rule `detTwoSidedStatRule id ℓ u` (`ℓ < u`) in the unit-variance Gaussian location family. -/
theorem powerFun_gaussian_detTwoSidedStatRule {ℓ u : EReal} (hℓu : ℓ < u) (θ : ℝ) :
    powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) θ =
      (match ℓ with
      | (⊥ : EReal) => (0 : ℝ)
      | (a : ℝ) => cdf (gaussianReal 0 1) (a - θ)
      | (⊤ : EReal) => 1) +
      (match u with
      | (⊥ : EReal) => (1 : ℝ)
      | (b : ℝ) => 1 - cdf (gaussianReal 0 1) (b - θ)
      | (⊤ : EReal) => 0) := by
  rw [normalDetRulePower hℓu.le θ]
  induction ℓ using EReal.rec <;> induction u using EReal.rec <;> rfl

/-- Canonical measurable embedding of `ℝ` into `Θ₁ = [-1, -1/5) ∪ (1/5, 1]` inside
`[-1, 1]`, acting as the identity on `[-1, -1/5) ∪ (1/5, 1]` and mapping points outside to `1`. -/
noncomputable def normalSupAltEmbed (x : ℝ) :
    ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)) :=
  if hx : x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1 then
    ⟨⟨x, hx.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩,
      fun hc ↦ hx.elim (fun h ↦ not_le_of_gt h.2 hc.1) (fun h ↦ not_le_of_gt h.1 hc.2)⟩
  else
    ⟨⟨1, by norm_num, le_rfl⟩, fun hc ↦ by norm_num at hc⟩

/-- Unapplied definitional equality for `normalSupAltEmbed`. -/
theorem normalSupAltEmbed_def :
    normalSupAltEmbed = fun x : ℝ ↦
      if hx : x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1 then
        (⟨⟨x, hx.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)⟩,
          fun hc ↦ hx.elim (fun h ↦ not_le_of_gt h.2 hc.1)
            (fun h ↦ not_le_of_gt h.1 hc.2)⟩ :
          ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
            Set (Icc (-1 : ℝ) 1)))
      else
        ⟨⟨1, by norm_num, le_rfl⟩, fun hc ↦ by norm_num at hc⟩ := (rfl)

/-- On `[-1, -1/5) ∪ (1/5, 1]`, `normalSupAltEmbed` preserves real coordinates. -/
theorem normalSupAltEmbed_coe_of_mem {x : ℝ}
    (hx : x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1) :
    ((normalSupAltEmbed x : Icc (-1 : ℝ) 1) : ℝ) = x := by
  dsimp [normalSupAltEmbed]; split_ifs with h
  · rfl
  · exact absurd hx h

private lemma measurable_normalSupAltEmbed : Measurable normalSupAltEmbed := by
  have hmem : MeasurableSet (Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1) :=
    measurableSet_Ico.union measurableSet_Ioc
  have heq : (fun x : ℝ ↦ ((normalSupAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) =
      fun x ↦ if x ∈ Ico (-1 : ℝ) (-1 / 5) ∪ Ioc (1 / 5 : ℝ) 1 then x else 1 := by
    ext x; dsimp [normalSupAltEmbed]; split_ifs <;> rfl
  have hcoe : Measurable (fun x : ℝ ↦ ((normalSupAltEmbed x : Icc (-1 : ℝ) 1) : ℝ)) := by
    rw [heq]; exact Measurable.ite hmem measurable_id measurable_const
  exact (hcoe.subtype_mk).subtype_mk

/-- Normalized `β`-weighted Lebesgue prior on `Θ₁ = [-1, -1/5) ∪ (1/5, 1]` appearing in the
Section VI-A normal supremum-null objective `β ∫_{-1}^{-0.2} √p + ∫_{0.2}^1 √p`. -/
noncomputable def normalSupAltPrior (β : ℝ) :
    Measure ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)) :=
  let ν : Measure ℝ :=
    ENNReal.ofReal ((5 / 4 : ℝ) / (β + 1)) •
      (ENNReal.ofReal β • volume.restrict (Ico (-1 : ℝ) (-1 / 5)) +
        volume.restrict (Ioc (1 / 5 : ℝ) 1))
  ν.map normalSupAltEmbed

/-- Unapplied definitional equality for `normalSupAltPrior`. -/
theorem normalSupAltPrior_def (β : ℝ) :
    normalSupAltPrior β =
      (ENNReal.ofReal ((5 / 4 : ℝ) / (β + 1)) •
        (ENNReal.ofReal β • volume.restrict (Ico (-1 : ℝ) (-1 / 5)) +
          volume.restrict (Ioc (1 / 5 : ℝ) 1))).map normalSupAltEmbed := (rfl)

/-- For every `β > 0`, `normalSupAltPrior β` is a probability measure on
`{θ : [-1, 1] | θ ∉ [-1/5, 1/5]}`. -/
theorem isProbabilityMeasure_normalSupAltPrior {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (normalSupAltPrior β) := by
  rw [normalSupAltPrior_def]
  have hprob_ν : IsProbabilityMeasure
      (ENNReal.ofReal ((5 / 4 : ℝ) / (β + 1)) •
        (ENNReal.ofReal β • volume.restrict (Ico (-1 : ℝ) (-1 / 5)) +
          volume.restrict (Ioc (1 / 5 : ℝ) 1))) := by
    rw [isProbabilityMeasure_iff, smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, univ_inter, Real.volume_Ico, Real.volume_Ioc]
    have h1 : (-1 / 5 : ℝ) - (-1 : ℝ) = 4 / 5 := by norm_num
    have h2 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h1, h2, ← ENNReal.ofReal_mul hβ.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have hval : (5 / 4 : ℝ) / (β + 1) * (β * (4 / 5) + 4 / 5) = 1 := by
      field_simp [show β + 1 ≠ 0 by linarith]
    rw [hval, ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff measurable_normalSupAltEmbed.aemeasurable).mpr hprob_ν

/-- Integration formula for `normalSupAltPrior β`: integrating `ψ` against `normalSupAltPrior β`
computes the normalized `β`-weighted Lebesgue integral
`((5 / 4) / (β + 1)) * (β * ∫_{-1}^{-1/5} ψ + ∫_{1/5}^1 ψ)`. -/
theorem integral_normalSupAltPrior {β : ℝ} (hβ : 0 < β)
    {ψ : ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)) → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ M : ℝ, ∀ θ, |ψ θ| ≤ M) :
    ∫ θ, ψ θ ∂normalSupAltPrior β =
      ((5 / 4 : ℝ) / (β + 1)) *
        (β * (∫ x in Ico (-1 : ℝ) (-1 / 5), ψ (normalSupAltEmbed x) ∂volume) +
         ∫ x in Ioc (1 / 5 : ℝ) 1, ψ (normalSupAltEmbed x) ∂volume) := by
  rw [normalSupAltPrior_def]
  obtain ⟨M, hM⟩ := hψ_bdd
  let μL : Measure ℝ := volume.restrict (Ico (-1 : ℝ) (-1 / 5))
  let μR : Measure ℝ := volume.restrict (Ioc (1 / 5 : ℝ) 1)
  have hμL_fin : IsFiniteMeasure μL :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
        exact ENNReal.ofReal_lt_top⟩
  have hμR_fin : IsFiniteMeasure μR :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hμLβ_fin : IsFiniteMeasure (ENNReal.ofReal β • μL) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμL_fin.measure_univ_lt_top⟩
  have hψ_comp_meas : Measurable (fun x ↦ ψ (normalSupAltEmbed x)) :=
    hψ_cont.measurable.comp measurable_normalSupAltEmbed
  have hint_fn : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      Integrable (fun x ↦ ψ (normalSupAltEmbed x)) ν := fun ν _ ↦
    Integrable.of_bound hψ_comp_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM _)
  rw [integral_map measurable_normalSupAltEmbed.aemeasurable
      hψ_cont.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_add_measure (hint_fn (ENNReal.ofReal β • μL)) (hint_fn μR),
    integral_smul_measure, ENNReal.toReal_ofReal hβ.le, smul_eq_mul]

/-- **Section VI-A Normal Supremum-Null Example**: on `Θ = [-1, 1]`, `Θ₀ = [-1/5, 1/5]`,
`Θ₁ = Θ₀ᶜ`, unit-variance Gaussian location family `gaussianLocationDensity 1`, square-root
utility `t ↦ t ^ (1 / 2 : ℝ)`, and false-alarm level `α = 1 / 10`, there exist `ℓ < u` in `EReal`
such that `detTwoSidedStatRule id ℓ u` is optimal for `IsOptimalCompositeSup`, attains
`sSup = max (p (-1/5)) (p (1/5)) = 1 / 10`, and has explicit `cdf (gaussianReal 0 1)` power. -/
theorem normalCompositeSup_exists_detTwoSided
    (Λ₁ : Measure ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ :
      Set (Icc (-1 : ℝ) 1)))
    [IsProbabilityMeasure Λ₁] :
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalCompositeSup volume
        (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
        {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}
        ({θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}ᶜ)
        (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) Λ₁ (1 / 10 : ℝ) (detTwoSidedStatRule id ℓ u) ∧
      sSup (powerFun volume (fun θ : Icc (-1 : ℝ) 1 ↦ gaussianLocationDensity 1 θ)
        (detTwoSidedStatRule id ℓ u) ''
        {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5 : ℝ)}) = 1 / 10 ∧
      max (powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) (-1 / 5))
        (powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) (1 / 5)) =
        1 / 10 ∧
      ((∃ ℓ₀ u₀ : ℝ, ℓ = (ℓ₀ : EReal) ∧ u = (u₀ : EReal) ∧ ℓ₀ < u₀ ∧
          ∀ θ : ℝ, powerFun volume (gaussianLocationDensity 1)
            (detTwoSidedStatRule id ℓ u) θ =
              cdf (gaussianReal 0 1) (ℓ₀ - θ) + (1 - cdf (gaussianReal 0 1) (u₀ - θ))) ∨
        (∃ u₀ : ℝ, ℓ = ⊥ ∧ u = (u₀ : EReal) ∧
          ∀ θ : ℝ, powerFun volume (gaussianLocationDensity 1)
            (detTwoSidedStatRule id ℓ u) θ = 1 - cdf (gaussianReal 0 1) (u₀ - θ)) ∨
        (∃ ℓ₀ : ℝ, ℓ = (ℓ₀ : EReal) ∧ u = ⊤ ∧
          ∀ θ : ℝ, powerFun volume (gaussianLocationDensity 1)
            (detTwoSidedStatRule id ℓ u) θ = cdf (gaussianReal 0 1) (ℓ₀ - θ))) := by
  let h₀ : ℝ → ℝ := gaussianBaseMeasureDensity 1
  have hh_meas : Measurable h₀ := by
    dsimp [h₀]; simp_rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn : ∀ y, 0 ≤ h₀ y := fun y ↦ by
    dsimp [h₀]; rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : volume {y : ℝ | 0 < h₀ y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < h₀ y} = univ := eq_univ_of_forall fun y ↦ by
      dsimp [h₀]; rw [gaussianBaseMeasureDensity_apply]; positivity
    rw [huniv, Real.volume_univ]; exact ENNReal.top_ne_zero
  have hDom : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume h₀ id := by
    have hdom' := expFamilyDomain_gaussian_eq_univ zero_lt_one
    rw [show gaussianSuffStat 1 = (id : ℝ → ℝ) from funext fun z ↦ by
      simp [gaussianSuffStat_apply]] at hdom'
    rw [hdom']; exact subset_univ _
  have hT_atom : ∀ c : ℝ, volume {y : ℝ | (id : ℝ → ℝ) y = c} = 0 := fun c ↦ by
    change volume {c} = 0; exact Real.volume_singleton
  have hfam_eq : expFamilyDensity volume h₀ id = gaussianLocationDensity 1 := by
    ext θ y
    have h1 := gaussianLocationDensity_one_eq_expFamilyDensity_id θ y
    have hbase : (fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) = h₀ := by
      ext z; simp [h₀, gaussianBaseMeasureDensity_apply]
    rw [hbase] at h1
    exact h1.symm
  obtain ⟨ℓ, u, hℓu, hopt, hsSup, hmax⟩ :=
    compositeSup_exponentialFamily_det (g := fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      hh_meas hh_nn measurable_id hT_atom hh_pos (K := 1) (a := -1 / 5) (b := 1 / 5)
      (α := 1 / 10) (by norm_num) (by norm_num) hDom Λ₁ (by constructor <;> norm_num)
      (isRegularUtility_rpow (κ := 1 / 2) (by norm_num))
      (hasPosDerivOnOpenUnit_rpow (κ := 1 / 2) (by norm_num))
  rw [hfam_eq] at hopt hsSup hmax
  refine ⟨ℓ, u, hℓu, hopt, hsSup, hmax, ?_⟩
  have hp := fun θ ↦ powerFun_gaussian_detTwoSidedStatRule hℓu θ
  induction ℓ using EReal.rec with
  | top => exact absurd hℓu (not_lt_of_ge le_top)
  | bot =>
    induction u using EReal.rec with
    | bot => exact absurd hℓu (lt_irrefl ⊥)
    | top =>
      exfalso
      have h0a : powerFun volume (gaussianLocationDensity 1)
          (detTwoSidedStatRule id ⊥ ⊤) (-1 / 5) = 0 :=
        (hp (-1 / 5)).trans (add_zero 0)
      have h0b : powerFun volume (gaussianLocationDensity 1)
          (detTwoSidedStatRule id ⊥ ⊤) (1 / 5) = 0 :=
        (hp (1 / 5)).trans (add_zero 0)
      rw [h0a, h0b, max_self] at hmax
      norm_num at hmax
    | coe u₀ =>
      exact Or.inr (Or.inl ⟨u₀, rfl, rfl, fun θ ↦ (hp θ).trans (zero_add _)⟩)
  | coe ℓ₀ =>
    induction u using EReal.rec with
    | bot => exact absurd hℓu (not_lt_of_ge (EReal.bot_lt_coe ℓ₀).le)
    | top =>
      exact Or.inr (Or.inr ⟨ℓ₀, rfl, rfl, fun θ ↦ (hp θ).trans (add_zero _)⟩)
    | coe u₀ =>
      exact Or.inl ⟨ℓ₀, u₀, rfl, rfl, EReal.coe_lt_coe_iff.mp hℓu, fun θ ↦ hp θ⟩

/-- Unnormalized `β`-weighted Lebesgue Section VI-A normal supremum-null problem: for every
`β > 0`, there exist `ℓ < u` in `EReal` such that `detTwoSidedStatRule id ℓ u` maximizes both the
normalized `normalSupAltPrior β` objective and the paper's unnormalized objective
`β * ∫_{-1}^{-1/5} √p + ∫_{1/5}^1 √p` subject to `sup_{[-1/5, 1/5]} p ≤ 1 / 10`. -/
theorem normalCompositeSup_lebesgue_exists_detTwoSided {β : ℝ} (hβ : 0 < β) :
    let Θ₀ : Set (Icc (-1 : ℝ) 1) := {θ : Icc (-1 : ℝ) 1 | (θ : ℝ) ∈ Icc (-1 / 5 : ℝ) (1 / 5)}
    let f : Icc (-1 : ℝ) 1 → ℝ → ℝ := fun θ ↦ gaussianLocationDensity 1 θ
    let obj : (ℝ → ℝ) → ℝ := fun δ ↦
      β * (∫ x in Ico (-1 : ℝ) (-1 / 5),
        Real.sqrt (powerFun volume (gaussianLocationDensity 1) δ x) ∂volume) +
      ∫ x in Ioc (1 / 5 : ℝ) 1,
        Real.sqrt (powerFun volume (gaussianLocationDensity 1) δ x) ∂volume
    ∃ ℓ u : EReal, ℓ < u ∧
      IsOptimalCompositeSup volume f Θ₀ Θ₀ᶜ Real.sqrt (normalSupAltPrior β) (1 / 10 : ℝ)
        (detTwoSidedStatRule id ℓ u) ∧
      (∀ θ ∈ Θ₀, powerFun volume f (detTwoSidedStatRule id ℓ u) θ ≤ 1 / 10) ∧
      (∀ δ : ℝ → ℝ, IsRandomizedTest δ →
        (∀ θ ∈ Θ₀, powerFun volume f δ θ ≤ 1 / 10) →
        obj δ ≤ obj (detTwoSidedStatRule id ℓ u)) ∧
      max (powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) (-1 / 5))
        (powerFun volume (gaussianLocationDensity 1) (detTwoSidedStatRule id ℓ u) (1 / 5)) =
        1 / 10 := by
  intro Θ₀ f obj
  have : IsProbabilityMeasure (normalSupAltPrior β) := isProbabilityMeasure_normalSupAltPrior hβ
  obtain ⟨ℓ, u, hℓu, hopt, _, hmax, _⟩ :=
    normalCompositeSup_exists_detTwoSided (normalSupAltPrior β)
  have hDom : Icc (-1 : ℝ) 1 ⊆ expFamilyDomain volume (gaussianBaseMeasureDensity 1) id := by
    have hdom' := expFamilyDomain_gaussian_eq_univ zero_lt_one
    rw [show gaussianSuffStat 1 = (id : ℝ → ℝ) from funext fun z ↦ by
      simp [gaussianSuffStat_apply]] at hdom'
    rw [hdom']; exact subset_univ _
  have hh_meas : Measurable (gaussianBaseMeasureDensity 1) := by
    simp_rw [gaussianBaseMeasureDensity_def]; fun_prop
  have hh_nn : ∀ y, 0 ≤ gaussianBaseMeasureDensity 1 y := fun y ↦ by
    rw [gaussianBaseMeasureDensity_apply]; positivity
  have hh_pos : volume {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} ≠ 0 := by
    have huniv : {y : ℝ | 0 < gaussianBaseMeasureDensity 1 y} = univ := eq_univ_of_forall fun y ↦ by
      simp only [mem_ofPred_eq, gaussianBaseMeasureDensity_apply]; positivity
    rw [huniv, Real.volume_univ]; exact ENNReal.top_ne_zero
  have hfam_eq : (fun θ : Icc (-1 : ℝ) 1 ↦
      expFamilyDensity volume (gaussianBaseMeasureDensity 1) id θ) = f := by
    ext θ y
    have h1 := (gaussianLocationDensity_one_eq_expFamilyDensity_id (θ : ℝ) y).symm
    have hbase : (fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) =
        gaussianBaseMeasureDensity 1 := by
      ext z; simp [gaussianBaseMeasureDensity_apply]
    rw [hbase] at h1
    exact h1
  obtain ⟨hf, hcont⟩ :=
    expFamily_density_tvCont hh_meas hh_nn measurable_id hh_pos hDom
  rw [hfam_eq] at hf hcont
  have hsqrt_eq : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt :=
    funext fun t ↦ (Real.sqrt_eq_rpow t).symm
  rw [hsqrt_eq] at hopt
  refine ⟨ℓ, u, hℓu, hopt, (isOptimalCompositeSup_iff.mp hopt).2.1, fun δ hδ hfeas ↦ ?_, hmax⟩
  have hle := (isOptimalCompositeSup_iff.mp hopt).2.2 δ hδ hfeas
  have hobj_eq : ∀ ψ_δ : ℝ → ℝ, IsRandomizedTest ψ_δ →
      ∫ θ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)), Real.sqrt (powerFun volume f ψ_δ θ) ∂normalSupAltPrior β =
        ((5 / 4 : ℝ) / (β + 1)) * obj ψ_δ := fun ψ_δ hψ_δ ↦ by
    have hp_cont : Continuous (fun θ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)) ↦
        Real.sqrt (powerFun volume f ψ_δ θ)) :=
      Real.continuous_sqrt.comp ((hf.continuous_powerFun hcont hψ_δ).comp continuous_subtype_val)
    have hp_bdd : ∃ M : ℝ, ∀ θ : (Θ₀ᶜ : Set (Icc (-1 : ℝ) 1)),
        |Real.sqrt (powerFun volume f ψ_δ θ)| ≤ M := by
      refine ⟨1, fun θ ↦ ?_⟩
      have hmem := hf.powerFun_mem_Icc hψ_δ θ.1
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; exact hmem.2
    have hp_coe : ∀ θ : Icc (-1 : ℝ) 1,
        powerFun volume f ψ_δ θ = powerFun volume (gaussianLocationDensity 1) ψ_δ (θ : ℝ) :=
      fun θ ↦ by rw [powerFun_apply, powerFun_apply]
    rw [integral_normalSupAltPrior hβ hp_cont hp_bdd]
    congr 1
    have hL : (∫ x in Ico (-1 : ℝ) (-1 / 5),
        Real.sqrt (powerFun volume f ψ_δ (normalSupAltEmbed x)) ∂volume) =
        ∫ x in Ico (-1 : ℝ) (-1 / 5),
          Real.sqrt (powerFun volume (gaussianLocationDensity 1) ψ_δ x) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
      rw [hp_coe, normalSupAltEmbed_coe_of_mem (Or.inl hx)]
    have hR : (∫ x in Ioc (1 / 5 : ℝ) 1,
        Real.sqrt (powerFun volume f ψ_δ (normalSupAltEmbed x)) ∂volume) =
        ∫ x in Ioc (1 / 5 : ℝ) 1,
          Real.sqrt (powerFun volume (gaussianLocationDensity 1) ψ_δ x) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [hp_coe, normalSupAltEmbed_coe_of_mem (Or.inr hx)]
    rw [hL, hR]
  rw [hobj_eq δ hδ, hobj_eq _ (isRandomizedTest_detTwoSidedStatRule measurable_id ℓ u)] at hle
  have hpos_fac : 0 < (5 / 4 : ℝ) / (β + 1) := by positivity
  exact le_of_mul_le_mul_left hle hpos_fac

end NormalExample

end Papers.arxiv_2505_17851
