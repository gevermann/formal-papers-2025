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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2505_17851.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential Family Regularity and Concrete Parametric Models

This module establishes the structural regularity properties of single-parameter exponential
families and instantiates the concrete continuous, discrete, and product-sample models under
standard Lean axioms:

1. **Exponential family regularity and likelihood-ratio convexity**:
   `continuousOn_expFamilyNormConst`, `continuousOn_expFamilyNormConst_of_isOpen`,
   `absCont_obsMeasure_expFamilyDensity`, `hasTVContinuousMutuallyAbsCont_expFamilyDensity`,
   `expFamilyLikelihoodRatio`, `strictConvexOn_expFamilyLikelihoodRatio`, and
   `expFamilyDensity_likelihood_ratio_strictConvexOn`.
2. **Concrete continuous, discrete, and i.i.d. product exponential families**:
   - Gaussian location family (`gaussianLocationDensity`, `gaussianBaseMeasureDensity`,
     `gaussianSuffStat`), Exponential rate family (`expRateBaseDensity`, `expRateSuffStat`),
     single-shape Beta family (`betaShapeBaseDensity`, `betaShapeSuffStat`), $n$-sample i.i.d.
     product family (`iidBaseDensity`, `iidSuffStat`), and discrete Binomial family on
     `Fin (n + 1)` (`binomialBaseDensity`, `binomialSuffStat`, `binomialProbDensity`).

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{cor:exponential_family}`,
  `\label{app:proof_corollaries}` — `continuousOn_expFamilyNormConst`,
  `hasTVContinuousMutuallyAbsCont_expFamilyDensity`, `expFamilyLikelihoodRatio`,
  `expFamilyDensity_likelihood_ratio_strictConvexOn`
- `\label{def:exponential_family}` — `gaussianLocationDensity`, `expRateBaseDensity`,
  `betaShapeBaseDensity`, `iidBaseDensity`, `binomialBaseDensity`, `binomialSuffStat`,
  `binomialProbDensity`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Exponential Family Regularity & Likelihood-Ratio Convexity -/

private lemma mul_exp_le_compact_endpoints {Y : Type*} {h T : Y → ℝ}
    (hh_nonneg : ∀ y, 0 ≤ h y) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    {θ : ℝ} (hθ : θ ∈ Θ) (y : Y) :
    h y * Real.exp (θ * T y) ≤
      h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y) := by
  have hlo : sInf Θ ≤ θ := csInf_le hΘ_compact.bddBelow hθ
  have hhi : θ ≤ sSup Θ := le_csSup hΘ_compact.bddAbove hθ
  have hexp : Real.exp (θ * T y) ≤ Real.exp (sInf Θ * T y) + Real.exp (sSup Θ * T y) := by
    rcases le_or_gt 0 (T y) with ht | ht
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi ht),
        Real.exp_pos (sInf Θ * T y)]
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlo ht.le),
        Real.exp_pos (sSup Θ * T y)]
  calc h y * Real.exp (θ * T y)
    _ ≤ h y * (Real.exp (sInf Θ * T y) + Real.exp (sSup Θ * T y)) :=
        mul_le_mul_of_nonneg_left hexp (hh_nonneg y)
    _ = h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y) := by ring

private lemma integrable_compact_bound_expFamily {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) (hΘ_sub : Θ ⊆ expFamilyDomain μ h T) :
    Integrable (fun y ↦ h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)) μ :=
  (mem_expFamilyDomain_iff.mp (hΘ_sub (hΘ_compact.sInf_mem hΘ_ne))).add
    (mem_expFamilyDomain_iff.mp (hΘ_sub (hΘ_compact.sSup_mem hΘ_ne)))

/-- Continuity of the normalizing constant `expFamilyNormConst μ h T` on any compact subset
`Θ ⊆ expFamilyDomain μ h T`. -/
theorem continuousOn_expFamilyNormConst {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ expFamilyDomain μ h T) :
    ContinuousOn (expFamilyNormConst μ h T) Θ := by
  rcases Θ.eq_empty_or_nonempty with rfl | hΘ_ne
  · exact continuousOn_empty _
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro θs θ hθs
  have hθs_coe : Tendsto (fun n ↦ (θs n : ℝ)) atTop (𝓝 (θ : ℝ)) :=
    (continuous_subtype_val.tendsto θ).comp hθs
  have hB := integrable_compact_bound_expFamily hΘ_compact hΘ_ne hΘ_sub
  have hint : Tendsto (fun n ↦ ∫ y, h y * Real.exp ((θs n : ℝ) * T y) ∂μ) atTop
      (𝓝 (∫ y, h y * Real.exp ((θ : ℝ) * T y) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y))
      (fun n ↦ (mem_expFamilyDomain_iff.mp (hΘ_sub (θs n).2)).aestronglyMeasurable) hB
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le)]
      exact mul_exp_le_compact_endpoints hh_nonneg hΘ_compact (θs n).2 y
    · exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hθs_coe.mul tendsto_const_nhds))
  have hpos := expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub θ.2)
  rw [expFamilyNormConst_apply] at hpos
  simpa [Function.comp_def] using hint.inv₀ (inv_pos.mp hpos).ne'

/-- Continuity of `expFamilyNormConst μ h T` on `expFamilyDomain μ h T` whenever the natural
parameter domain is open. -/
theorem continuousOn_expFamilyNormConst_of_isOpen {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) (hopen : IsOpen (expFamilyDomain μ h T)) :
    ContinuousOn (expFamilyNormConst μ h T) (expFamilyDomain μ h T) := by
  intro θ hθ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen θ hθ
  have hsub : Icc (θ - ε / 2) (θ + ε / 2) ⊆ expFamilyDomain μ h T := fun x hx ↦ by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont := continuousOn_expFamilyNormConst hh_nonneg hh_pos isCompact_Icc hsub
  have hmem : Icc (θ - ε / 2) (θ + ε / 2) ∈ 𝓝 θ := Icc_mem_nhds (by linarith) (by linarith)
  exact (hcont.continuousAt hmem).continuousWithinAt

/-- Mutual absolute continuity between any two observation distributions in a single-parameter
exponential family. -/
theorem absCont_obsMeasure_expFamilyDensity {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {θ θ' : ℝ}
    (hθ : θ ∈ expFamilyDomain μ h T) (hθ' : θ' ∈ expFamilyDomain μ h T) :
    obsMeasure μ (expFamilyDensity μ h T) θ ≪ obsMeasure μ (expFamilyDensity μ h T) θ' := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  have hint : ∀ {η : ℝ}, η ∈ expFamilyDomain μ h T →
      AEMeasurable (fun y ↦ ENNReal.ofReal (expFamilyDensity μ h T η y)) μ := fun {η} hη ↦ by
    have heq : expFamilyDensity μ h T η =
        fun y ↦ expFamilyNormConst μ h T η * (h y * Real.exp (η * T y)) := by
      ext y; simp [expFamilyDensity_apply, mul_assoc]
    exact (heq ▸ (mem_expFamilyDomain_iff.mp hη).const_mul _).aestronglyMeasurable
      |>.aemeasurable.ennreal_ofReal
  have hzero_iff : ∀ {η : ℝ} (hη : η ∈ expFamilyDomain μ h T),
      obsMeasure μ (expFamilyDensity μ h T) η s = 0 ↔ ∀ᵐ y ∂(μ.restrict s), h y = 0 := by
    intro η hη
    have hc := expFamilyNormConst_pos hh_nonneg hh_pos hη
    rw [obsMeasure_apply, withDensity_apply _ hs, lintegral_eq_zero_iff' (hint hη).restrict]
    refine eventually_congr (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, expFamilyDensity_apply]
    constructor
    · intro hle
      have hge : 0 ≤ expFamilyNormConst μ h T η * h y * Real.exp (η * T y) :=
        mul_nonneg (mul_nonneg hc.le (hh_nonneg y)) (Real.exp_pos _).le
      rcases mul_eq_zero.mp (le_antisymm hle hge) with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hc.ne'
      · exact absurd h2 (Real.exp_pos _).ne'
    · intro hy; simp [hy]
  exact (hzero_iff hθ).mpr ((hzero_iff hθ').mp hzero)

private lemma obsMeasure_comp_coe {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : ℝ → Y → ℝ) (Θ : Set ℝ) (θ : Θ) :
    obsMeasure μ (fun η : Θ ↦ f η) θ = obsMeasure μ f θ := by
  rw [obsMeasure_apply, obsMeasure_apply]

/-- Sequential `L¹(μ)` continuity and mutual absolute continuity for a single-parameter exponential
family restricted to any compact subset `Θ ⊆ expFamilyDomain μ h T`. -/
theorem hasTVContinuousMutuallyAbsCont_expFamilyDensity {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {Θ : Set ℝ} (hΘ_compact : IsCompact Θ)
    (hΘ_sub : Θ ⊆ expFamilyDomain μ h T) :
    HasTVContinuousMutuallyAbsCont μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) := by
  rw [hasTVContinuousMutuallyAbsCont_iff]
  refine ⟨fun θs θ hθs ↦ ?_, fun θ θ' ↦ ?_⟩
  · have hΘ_ne : Θ.Nonempty := ⟨θ.1, θ.2⟩
    have hcont_c := continuousOn_expFamilyNormConst hh_nonneg hh_pos hΘ_compact hΘ_sub
    have hc_compact : IsCompact (expFamilyNormConst μ h T '' Θ) :=
      hΘ_compact.image_of_continuousOn hcont_c
    obtain ⟨C, hC_mem, hC_max⟩ := hc_compact.exists_isMaxOn (hΘ_ne.image _) continuousOn_id
    have hC_pos : 0 < C := by
      rcases hC_mem with ⟨η, hη, rfl⟩
      exact expFamilyNormConst_pos hh_nonneg hh_pos (hΘ_sub hη)
    have hC_bound : ∀ η ∈ Θ, expFamilyNormConst μ h T η ≤ C := fun η hη ↦
      hC_max (mem_image_of_mem _ hη)
    have hB := (integrable_compact_bound_expFamily hΘ_compact hΘ_ne hΘ_sub).const_mul (2 * C)
    have hf_int : ∀ η : Θ, Integrable (expFamilyDensity μ h T η) μ := fun η ↦ by
      have heq : expFamilyDensity μ h T η =
          fun y ↦ expFamilyNormConst μ h T η * (h y * Real.exp ((η : ℝ) * T y)) := by
        ext y; simp [expFamilyDensity_apply, mul_assoc]
      rw [heq]; exact (mem_expFamilyDomain_iff.mp (hΘ_sub η.2)).const_mul _
    have hθs_coe : Tendsto (fun n ↦ (θs n : ℝ)) atTop (𝓝 (θ : ℝ)) :=
      (continuous_subtype_val.tendsto θ).comp hθs
    have hc_tendsto : Tendsto (fun n ↦ expFamilyNormConst μ h T (θs n)) atTop
        (𝓝 (expFamilyNormConst μ h T θ)) := by
      rw [continuousOn_iff_continuous_domRestrict] at hcont_c
      exact (hcont_c.tendsto θ).comp hθs
    rw [show (0 : ℝ) = ∫ _ : Y, (0 : ℝ) ∂μ from (integral_zero Y ℝ).symm]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (2 * C) * (h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)))
      (fun n ↦ ((hf_int (θs n)).sub (hf_int θ)).norm.aestronglyMeasurable) hB
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      have hf1 : 0 ≤ expFamilyDensity μ h T (θs n) y := expFamilyDensity_nonneg hh_nonneg _ y
      have hf2 : 0 ≤ expFamilyDensity μ h T θ y := expFamilyDensity_nonneg hh_nonneg _ y
      have hf_le : ∀ η : Θ, expFamilyDensity μ h T η y ≤
          C * (h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)) := fun η ↦ by
        rw [expFamilyDensity_apply, mul_assoc]
        exact mul_le_mul (hC_bound η.1 η.2)
          (mul_exp_le_compact_endpoints hh_nonneg hΘ_compact η.2 y)
          (mul_nonneg (hh_nonneg y) (Real.exp_pos _).le) hC_pos.le
      calc |expFamilyDensity μ h T (θs n) y - expFamilyDensity μ h T θ y|
        _ ≤ expFamilyDensity μ h T (θs n) y + expFamilyDensity μ h T θ y := by
            rw [abs_le]; constructor <;> linarith
        _ ≤ C * (h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)) +
              C * (h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)) :=
            add_le_add (hf_le (θs n)) (hf_le θ)
        _ = (2 * C) * (h y * Real.exp (sInf Θ * T y) + h y * Real.exp (sSup Θ * T y)) := by ring
    · have hpt : Tendsto (fun n ↦ expFamilyDensity μ h T (θs n) y) atTop
          (𝓝 (expFamilyDensity μ h T θ y)) := by
        simp only [expFamilyDensity_apply]
        exact (hc_tendsto.mul tendsto_const_nhds).mul
          (Real.continuous_exp.continuousAt.tendsto.comp (hθs_coe.mul tendsto_const_nhds))
      simpa using (hpt.sub_const (expFamilyDensity μ h T θ y)).abs
  · rw [obsMeasure_comp_coe, obsMeasure_comp_coe]
    exact absCont_obsMeasure_expFamilyDensity hh_nonneg hh_pos (hΘ_sub θ.2) (hΘ_sub θ'.2)

/-- Likelihood-ratio link function
`φ(z) = (c(θ) / c(θ₀)) exp((θ - θ₀) z)` factoring `expFamilyDensity` through `T(y)`. -/
noncomputable def expFamilyLikelihoodRatio {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ₀ θ z : ℝ) : ℝ :=
  (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀) * Real.exp ((θ - θ₀) * z)

/-- Unapplied definitional equality for `expFamilyLikelihoodRatio`. -/
theorem expFamilyLikelihoodRatio_def {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ₀ θ : ℝ) :
    expFamilyLikelihoodRatio μ h T θ₀ θ = fun z ↦
      (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀) * Real.exp ((θ - θ₀) * z) :=
  (rfl)

/-- Pointwise evaluation of `expFamilyLikelihoodRatio`. -/
@[simp, grind =] theorem expFamilyLikelihoodRatio_apply {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ₀ θ z : ℝ) :
    expFamilyLikelihoodRatio μ h T θ₀ θ z =
      (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀) * Real.exp ((θ - θ₀) * z) :=
  (rfl)

/-- Strict convexity of `expFamilyLikelihoodRatio μ h T θ₀ θ` on `ℝ` whenever `θ ≠ θ₀` lie in
`expFamilyDomain μ h T`. -/
theorem strictConvexOn_expFamilyLikelihoodRatio {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ expFamilyDomain μ h T) (hθ : θ ∈ expFamilyDomain μ h T) (hne : θ ≠ θ₀) :
    StrictConvexOn ℝ univ (expFamilyLikelihoodRatio μ h T θ₀ θ) := by
  have hc₀ := expFamilyNormConst_pos hh_nonneg hh_pos hθ₀
  have hc := expFamilyNormConst_pos hh_nonneg hh_pos hθ
  have hratio : 0 < expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀ := div_pos hc hc₀
  have hsub : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [expFamilyLikelihoodRatio_apply, smul_eq_mul]
  have hlin_ne : (θ - θ₀) * x ≠ (θ - θ₀) * y := fun hmul ↦ hxy (mul_left_cancel₀ hsub hmul)
  have hexp_lt : Real.exp (a * ((θ - θ₀) * x) + b * ((θ - θ₀) * y)) <
      a * Real.exp ((θ - θ₀) * x) + b * Real.exp ((θ - θ₀) * y) := by
    simpa [smul_eq_mul] using
      strictConvexOn_exp.2 (mem_univ ((θ - θ₀) * x)) (mem_univ ((θ - θ₀) * y)) hlin_ne ha hb hab
  have harg : (θ - θ₀) * (a * x + b * y) = a * ((θ - θ₀) * x) + b * ((θ - θ₀) * y) := by ring
  rw [harg]
  calc (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀) *
        Real.exp (a * ((θ - θ₀) * x) + b * ((θ - θ₀) * y))
    _ < (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀) *
        (a * Real.exp ((θ - θ₀) * x) + b * Real.exp ((θ - θ₀) * y)) :=
        mul_lt_mul_of_pos_left hexp_lt hratio
    _ = a * (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀ *
          Real.exp ((θ - θ₀) * x)) +
        b * (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀ *
          Real.exp ((θ - θ₀) * y)) := by ring

/-- Strict convexity likelihood-ratio factorization of `expFamilyDensity` through `T(y)`. -/
theorem expFamilyDensity_likelihood_ratio_strictConvexOn {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ expFamilyDomain μ h T) (hθ : θ ∈ expFamilyDomain μ h T) (hne : θ ≠ θ₀) :
    StrictConvexOn ℝ univ (expFamilyLikelihoodRatio μ h T θ₀ θ) ∧
      (∀ y : Y, expFamilyDensity μ h T θ y =
        expFamilyLikelihoodRatio μ h T θ₀ θ (T y) * expFamilyDensity μ h T θ₀ y) ∧
      (∀ y : Y, 0 < h y →
        expFamilyDensity μ h T θ y / expFamilyDensity μ h T θ₀ y =
          expFamilyLikelihoodRatio μ h T θ₀ θ (T y)) := by
  have hc₀ := (expFamilyNormConst_pos hh_nonneg hh_pos hθ₀).ne'
  have hmul : ∀ y : Y, expFamilyDensity μ h T θ y =
      expFamilyLikelihoodRatio μ h T θ₀ θ (T y) * expFamilyDensity μ h T θ₀ y := fun y ↦ by
    simp only [expFamilyDensity_apply, expFamilyLikelihoodRatio_apply]
    have hexp : Real.exp ((θ - θ₀) * T y) * Real.exp (θ₀ * T y) = Real.exp (θ * T y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc expFamilyNormConst μ h T θ * h y * Real.exp (θ * T y)
      _ = (expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀ *
            expFamilyNormConst μ h T θ₀) * h y *
            (Real.exp ((θ - θ₀) * T y) * Real.exp (θ₀ * T y)) := by
          rw [div_mul_cancel₀ _ hc₀, hexp]
      _ = expFamilyNormConst μ h T θ / expFamilyNormConst μ h T θ₀ *
            Real.exp ((θ - θ₀) * T y) *
            (expFamilyNormConst μ h T θ₀ * h y * Real.exp (θ₀ * T y)) := by ring
  refine ⟨strictConvexOn_expFamilyLikelihoodRatio hh_nonneg hh_pos hθ₀ hθ hne, hmul,
    fun y hy ↦ ?_⟩
  have hf₀_ne : expFamilyDensity μ h T θ₀ y ≠ 0 := by
    rw [expFamilyDensity_apply]
    exact mul_ne_zero (mul_ne_zero hc₀ hy.ne') (Real.exp_pos _).ne'
  rw [hmul y, mul_div_cancel_right₀ _ hf₀_ne]

/-! ### 2. Concrete Exponential Family Instantiations -/

/-- Gaussian location density `f_θ(y) = (√(2π) σ)⁻¹ exp(-(y - θ)² / (2 σ²))`. -/
noncomputable def gaussianLocationDensity (σ θ y : ℝ) : ℝ :=
  (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - θ) ^ 2 / (2 * σ ^ 2))

/-- Unapplied definitional equality for `gaussianLocationDensity`. -/
theorem gaussianLocationDensity_def (σ θ : ℝ) :
    gaussianLocationDensity σ θ =
      fun y ↦ (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - θ) ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- Pointwise evaluation of `gaussianLocationDensity`. -/
@[simp, grind =] theorem gaussianLocationDensity_apply (σ θ y : ℝ) :
    gaussianLocationDensity σ θ y =
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(y - θ) ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- Identification of `gaussianLocationDensity σ θ` with `ProbabilityTheory.gaussianPDFReal`. -/
theorem gaussianLocationDensity_eq_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (θ y : ℝ) :
    gaussianLocationDensity σ θ y = gaussianPDFReal θ (.mk (σ ^ 2) (sq_nonneg σ)) y := by
  rw [gaussianLocationDensity_apply, gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]

/-- Specialization of `gaussianLocationDensity` at unit standard deviation `σ = 1`. -/
theorem gaussianLocationDensity_one_eq_gaussianPDFReal (θ y : ℝ) :
    gaussianLocationDensity 1 θ y = gaussianPDFReal θ 1 y := by
  simpa using gaussianLocationDensity_eq_gaussianPDFReal zero_lt_one θ y

/-- For every `σ > 0`, `gaussianLocationDensity σ` is a valid probability density family on `ℝ`. -/
theorem isDensityFamily_gaussianLocationDensity {σ : ℝ} (hσ : 0 < σ) :
    IsDensityFamily volume (gaussianLocationDensity σ) := by
  rw [isDensityFamily_iff]
  refine ⟨?_, fun θ y ↦ ?_, fun θ ↦ ?_⟩
  · change Measurable (fun p : ℝ × ℝ ↦
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (2 * σ ^ 2)))
    fun_prop
  · rw [gaussianLocationDensity_eq_gaussianPDFReal hσ]
    exact gaussianPDFReal_nonneg _ _ _
  · have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := Subtype.ext_iff.not.mpr (by simp [hσ.ne'])
    simp_rw [gaussianLocationDensity_eq_gaussianPDFReal hσ]
    exact integral_gaussianPDFReal_eq_one θ hv

/-- Exponential-family base density `h_σ(y) = (√(2π) σ)⁻¹ exp(-y² / (2 σ²))`. -/
noncomputable def gaussianBaseMeasureDensity (σ y : ℝ) : ℝ :=
  (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2))

/-- Unapplied definitional equality for `gaussianBaseMeasureDensity`. -/
theorem gaussianBaseMeasureDensity_def (σ : ℝ) :
    gaussianBaseMeasureDensity σ =
      fun y ↦ (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- Pointwise evaluation of `gaussianBaseMeasureDensity`. -/
@[simp, grind =] theorem gaussianBaseMeasureDensity_apply (σ y : ℝ) :
    gaussianBaseMeasureDensity σ y =
      (√(2 * Real.pi) * σ)⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := (rfl)

/-- Sufficient statistic `T_σ(y) = y / σ²` for the Gaussian location model. -/
noncomputable def gaussianSuffStat (σ y : ℝ) : ℝ := y / σ ^ 2

/-- Unapplied definitional equality for `gaussianSuffStat`. -/
theorem gaussianSuffStat_def (σ : ℝ) : gaussianSuffStat σ = fun y ↦ y / σ ^ 2 := (rfl)

/-- Pointwise evaluation of `gaussianSuffStat`. -/
@[simp, grind =] theorem gaussianSuffStat_apply (σ y : ℝ) : gaussianSuffStat σ y = y / σ ^ 2 :=
  (rfl)

private lemma gaussian_exp_factor {σ : ℝ} (hσ : 0 < σ) (θ y : ℝ) :
    gaussianBaseMeasureDensity σ y * Real.exp (θ * gaussianSuffStat σ y) =
      Real.exp (θ ^ 2 / (2 * σ ^ 2)) * gaussianLocationDensity σ θ y := by
  simp only [gaussianBaseMeasureDensity_apply, gaussianSuffStat_apply,
    gaussianLocationDensity_apply]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hexp : Real.exp (-y ^ 2 / (2 * σ ^ 2)) * Real.exp (θ * (y / σ ^ 2)) =
      Real.exp (θ ^ 2 / (2 * σ ^ 2)) * Real.exp (-(y - θ) ^ 2 / (2 * σ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hσ2]; ring
  rw [mul_assoc, hexp]; ring

/-- The natural parameter domain of the Gaussian location model with `σ > 0` is all of `ℝ`. -/
theorem expFamilyDomain_gaussian_eq_univ {σ : ℝ} (hσ : 0 < σ) :
    expFamilyDomain volume (gaussianBaseMeasureDensity σ) (gaussianSuffStat σ) = univ := by
  ext θ
  simp only [mem_expFamilyDomain_iff, mem_univ, iff_true]
  simp_rw [gaussian_exp_factor hσ θ]
  exact ((isDensityFamily_gaussianLocationDensity hσ).integrable θ).const_mul _

/-- Normalizing constant `exp(-θ² / (2 σ²))` for the Gaussian location exponential family. -/
theorem expFamilyNormConst_gaussian {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    expFamilyNormConst volume (gaussianBaseMeasureDensity σ) (gaussianSuffStat σ) θ =
      Real.exp (-θ ^ 2 / (2 * σ ^ 2)) := by
  rw [expFamilyNormConst_apply]
  simp_rw [gaussian_exp_factor hσ θ]
  rw [integral_const_mul, (isDensityFamily_gaussianLocationDensity hσ).integral_eq_one θ, mul_one,
    ← Real.exp_neg]
  congr 1; ring

/-- Representation of `gaussianLocationDensity σ θ y` as an `expFamilyDensity` for `σ > 0`. -/
theorem gaussianLocationDensity_eq_expFamilyDensity {σ : ℝ} (hσ : 0 < σ) (θ y : ℝ) :
    gaussianLocationDensity σ θ y =
      expFamilyDensity volume (gaussianBaseMeasureDensity σ) (gaussianSuffStat σ) θ y := by
  rw [expFamilyDensity_apply, expFamilyNormConst_gaussian hσ θ, mul_assoc,
    gaussian_exp_factor hσ θ, ← mul_assoc, ← Real.exp_add]
  have : -θ ^ 2 / (2 * σ ^ 2) + θ ^ 2 / (2 * σ ^ 2) = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-- Standard normal location representation `gaussianLocationDensity 1 θ y` as an exponential
family with sufficient statistic `id`. -/
theorem gaussianLocationDensity_one_eq_expFamilyDensity_id (θ y : ℝ) :
    gaussianLocationDensity 1 θ y =
      expFamilyDensity volume (fun z ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) id θ y := by
  have h1 := gaussianLocationDensity_eq_expFamilyDensity zero_lt_one θ y
  have hbase : gaussianBaseMeasureDensity 1 =
      fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) := by
    ext z; simp [gaussianBaseMeasureDensity_apply]
  have hstat : gaussianSuffStat 1 = (id : ℝ → ℝ) := by
    ext z; simp [gaussianSuffStat_apply]
  rwa [hbase, hstat] at h1

/-- Atomlessness of the Gaussian sufficient statistic under Lebesgue measure for `σ > 0`. -/
theorem volume_gaussianSuffStat_eq_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    volume {y : ℝ | gaussianSuffStat σ y = c} = 0 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hset : {y : ℝ | gaussianSuffStat σ y = c} = {c * σ ^ 2} := by
    ext y; simp [gaussianSuffStat_apply, div_eq_iff hσ2]
  rw [hset, Real.volume_singleton]

/-- Base density `1_{(0, ∞)}(y)` for the exponential rate family. -/
noncomputable def expRateBaseDensity (y : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator 1 y

/-- Unapplied definitional equality for `expRateBaseDensity`. -/
theorem expRateBaseDensity_def :
    expRateBaseDensity = fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator 1 y := (rfl)

/-- Pointwise evaluation of `expRateBaseDensity`. -/
@[simp, grind =] theorem expRateBaseDensity_apply (y : ℝ) :
    expRateBaseDensity y = (Ioi (0 : ℝ)).indicator 1 y := (rfl)

/-- Sufficient statistic `T(y) = -y` for the exponential rate family. -/
def expRateSuffStat (y : ℝ) : ℝ := -y

/-- Unapplied definitional equality for `expRateSuffStat`. -/
theorem expRateSuffStat_def : expRateSuffStat = fun y : ℝ ↦ -y := (rfl)

/-- Pointwise evaluation of `expRateSuffStat`. -/
@[simp, grind =] theorem expRateSuffStat_apply (y : ℝ) : expRateSuffStat y = -y := (rfl)

private lemma expRate_integrand_eq (θ : ℝ) :
    (fun y : ℝ ↦ expRateBaseDensity y * Real.exp (θ * expRateSuffStat y)) =
      (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-θ * y)) := by
  ext y
  by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [expRateBaseDensity_apply, expRateSuffStat_apply, hy]

/-- Exact natural parameter domain `(0, ∞)` of the exponential rate family. -/
theorem expFamilyDomain_expRate_eq_Ioi :
    expFamilyDomain volume expRateBaseDensity expRateSuffStat = Ioi (0 : ℝ) := by
  ext θ
  rw [mem_expFamilyDomain_iff, expRate_integrand_eq, integrable_indicator_iff measurableSet_Ioi,
    mem_Ioi]
  constructor
  · intro hint
    by_contra hle
    push Not at hle
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) volume := by
      refine hint.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_one]
      exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hle) (mem_Ioi.mp hy).le)
    have hfin := hconst.integrable.lintegral_lt_top
    simp [Measure.restrict_apply, MeasurableSet.univ, Real.volume_Ioi] at hfin
  · intro hθ
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0

/-- Normalizing constant `c(θ) = θ` for the exponential rate family at `θ > 0`. -/
theorem expFamilyNormConst_expRate {θ : ℝ} (hθ : 0 < θ) :
    expFamilyNormConst volume expRateBaseDensity expRateSuffStat θ = θ := by
  rw [expFamilyNormConst_apply, expRate_integrand_eq, integral_indicator measurableSet_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0]
  simp

/-- Exponential rate density formula `θ exp(-θ y) 1_{(0, ∞)}(y)` for `θ > 0`. -/
theorem expFamilyDensity_expRate {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    expFamilyDensity volume expRateBaseDensity expRateSuffStat θ y =
      (Ioi (0 : ℝ)).indicator (fun z ↦ θ * Real.exp (-θ * z)) y := by
  rw [expFamilyDensity_apply, expFamilyNormConst_expRate hθ]
  by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [expRateBaseDensity_apply, expRateSuffStat_apply, hy]

/-- Atomlessness of `expRateSuffStat` under Lebesgue measure. -/
theorem volume_expRateSuffStat_eq_const (c : ℝ) :
    volume {y : ℝ | expRateSuffStat y = c} = 0 := by
  have hset : {y : ℝ | expRateSuffStat y = c} = {-c} := by
    ext y; simp [expRateSuffStat_apply, neg_eq_iff_eq_neg]
  rw [hset, Real.volume_singleton]

/-- Base density `y⁻¹ 1_{(0, 1)}(y)` for the single-shape Beta exponential family. -/
noncomputable def betaShapeBaseDensity (y : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun z ↦ z⁻¹) y

/-- Unapplied definitional equality for `betaShapeBaseDensity`. -/
theorem betaShapeBaseDensity_def :
    betaShapeBaseDensity = fun y : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun z ↦ z⁻¹) y := (rfl)

/-- Pointwise evaluation of `betaShapeBaseDensity`. -/
@[simp, grind =] theorem betaShapeBaseDensity_apply (y : ℝ) :
    betaShapeBaseDensity y = (Ioo (0 : ℝ) 1).indicator (fun z ↦ z⁻¹) y := (rfl)

/-- Sufficient statistic `T(y) = log y` for the single-shape Beta exponential family. -/
noncomputable def betaShapeSuffStat (y : ℝ) : ℝ := Real.log y

/-- Unapplied definitional equality for `betaShapeSuffStat`. -/
theorem betaShapeSuffStat_def : betaShapeSuffStat = Real.log := (rfl)

/-- Pointwise evaluation of `betaShapeSuffStat`. -/
@[simp, grind =] theorem betaShapeSuffStat_apply (y : ℝ) : betaShapeSuffStat y = Real.log y := (rfl)

private lemma betaShape_integrand_eq (θ : ℝ) :
    (fun y : ℝ ↦ betaShapeBaseDensity y * Real.exp (θ * betaShapeSuffStat y)) =
      (Ioo (0 : ℝ) 1).indicator (fun y ↦ y ^ (θ - 1)) := by
  ext y
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · simp only [betaShapeBaseDensity_apply, betaShapeSuffStat_apply, indicator_of_mem hy]
    rw [Real.rpow_sub_one hy.1.ne' θ, Real.rpow_def_of_pos hy.1, mul_comm (Real.log y) θ,
      div_eq_inv_mul]
  · simp [betaShapeBaseDensity_apply, hy]

/-- Exact natural parameter domain `(0, ∞)` of the single-shape Beta exponential family. -/
theorem expFamilyDomain_betaShape_eq_Ioi :
    expFamilyDomain volume betaShapeBaseDensity betaShapeSuffStat = Ioi (0 : ℝ) := by
  ext θ
  rw [mem_expFamilyDomain_iff, betaShape_integrand_eq, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one, mem_Ioi]
  constructor <;> intro h <;> linarith

/-- Normalizing constant `c(θ) = θ` for the single-shape Beta exponential family at `θ > 0`. -/
theorem expFamilyNormConst_betaShape {θ : ℝ} (hθ : 0 < θ) :
    expFamilyNormConst volume betaShapeBaseDensity betaShapeSuffStat θ = θ := by
  rw [expFamilyNormConst_apply, betaShape_integrand_eq, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1 < θ - 1))]
  simp [Real.zero_rpow hθ.ne']

/-- Single-shape Beta density formula `θ y^(θ - 1) 1_{(0, 1)}(y)` for `θ > 0`. -/
theorem expFamilyDensity_betaShape {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    expFamilyDensity volume betaShapeBaseDensity betaShapeSuffStat θ y =
      (Ioo (0 : ℝ) 1).indicator (fun z ↦ θ * z ^ (θ - 1)) y := by
  have hfun := congr_fun (betaShape_integrand_eq θ) y
  rw [expFamilyDensity_apply, expFamilyNormConst_betaShape hθ, mul_assoc, hfun]
  by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [hy]

/-- Atomlessness of `betaShapeSuffStat` under Lebesgue measure across `ℝ`. -/
theorem volume_betaShapeSuffStat_eq_const (c : ℝ) :
    volume {y : ℝ | betaShapeSuffStat y = c} = 0 := by
  have hsub : {y : ℝ | betaShapeSuffStat y = c} ⊆ {0, Real.exp c, -Real.exp c} := by
    intro y hy
    rw [mem_ofPred_eq, betaShapeSuffStat_apply] at hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have habs : |y| = Real.exp c := by
        rw [← Real.log_abs] at hy
        rw [← hy, Real.exp_log (abs_pos.mpr hy0)]
      rcases abs_eq (Real.exp_pos c).le |>.mp habs with rfl | rfl <;> simp
  exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)

/-- Product base density `∏ i, h (y i)` for an `n`-sample i.i.d. exponential family. -/
noncomputable def iidBaseDensity {Y : Type*} (n : ℕ) (h : Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, h (y i)

/-- Unapplied definitional equality for `iidBaseDensity`. -/
theorem iidBaseDensity_def {Y : Type*} (n : ℕ) (h : Y → ℝ) :
    iidBaseDensity n h = fun y : Fin n → Y ↦ ∏ i : Fin n, h (y i) := (rfl)

/-- Pointwise evaluation of `iidBaseDensity`. -/
@[simp, grind =] theorem iidBaseDensity_apply {Y : Type*} (n : ℕ) (h : Y → ℝ) (y : Fin n → Y) :
    iidBaseDensity n h y = ∏ i : Fin n, h (y i) := (rfl)

/-- Summed sufficient statistic `∑ i, T (y i)` for an `n`-sample i.i.d. exponential family. -/
def iidSuffStat {Y : Type*} (n : ℕ) (T : Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∑ i : Fin n, T (y i)

/-- Unapplied definitional equality for `iidSuffStat`. -/
theorem iidSuffStat_def {Y : Type*} (n : ℕ) (T : Y → ℝ) :
    iidSuffStat n T = fun y : Fin n → Y ↦ ∑ i : Fin n, T (y i) := (rfl)

/-- Pointwise evaluation of `iidSuffStat`. -/
@[simp, grind =] theorem iidSuffStat_apply {Y : Type*} (n : ℕ) (T : Y → ℝ) (y : Fin n → Y) :
    iidSuffStat n T y = ∑ i : Fin n, T (y i) := (rfl)

private lemma iid_integrand_eq_prod {Y : Type*} (n : ℕ) (h T : Y → ℝ) (θ : ℝ) (y : Fin n → Y) :
    iidBaseDensity n h y * Real.exp (θ * iidSuffStat n T y) =
      ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i))) := by
  rw [iidBaseDensity_apply, iidSuffStat_apply, Finset.mul_sum, Real.exp_sum,
    Finset.prod_mul_distrib]

/-- For any positive sample size `n`, the `n`-sample i.i.d. product exponential family has the exact
same natural parameter domain as its single-observation base model. -/
theorem expFamilyDomain_iid_eq {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] (n : ℕ) [NeZero n] {h T : Y → ℝ}
    (hh_nonneg : ∀ y, 0 ≤ h y) (hh_pos : μ {y | 0 < h y} ≠ 0) :
    expFamilyDomain (Measure.pi fun _ : Fin n ↦ μ) (iidBaseDensity n h) (iidSuffStat n T) =
      expFamilyDomain μ h T := by
  ext θ
  simp only [mem_expFamilyDomain_iff]
  simp_rw [iid_integrand_eq_prod]
  constructor
  · intro hint
    by_contra hnot
    have hzero_int : ∫ z, h z * Real.exp (θ * T z) ∂μ = 0 := integral_undef hnot
    have hpow_int : ∫ y : Fin n → Y, ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i)))
        ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
      rw [MeasureTheory.integral_fintype_prod_eq_pow (f := fun z ↦ h z * Real.exp (θ * T z)),
        Fintype.card_fin, hzero_int, zero_pow (NeZero.ne n)]
    have hnonneg_prod : 0 ≤ᵐ[Measure.pi fun _ : Fin n ↦ μ]
        fun y : Fin n → Y ↦ ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i))) :=
      Filter.Eventually.of_forall fun y ↦
        Finset.prod_nonneg fun i _ ↦ mul_nonneg (hh_nonneg (y i)) (Real.exp_pos _).le
    have hpos_int : 0 < ∫ y : Fin n → Y, ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i)))
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      rw [integral_pos_iff_support_of_nonneg_ae hnonneg_prod hint]
      have hsupp : Function.support
          (fun y : Fin n → Y ↦ ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i)))) =
          Set.univ.pi (fun _ : Fin n ↦ {z : Y | 0 < h z}) := by
        ext y
        simp only [Function.mem_support, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies,
          Set.mem_univ_pi, mem_ofPred_eq, mul_ne_zero_iff]
        exact forall_congr' fun i ↦
          ⟨fun ⟨hne, _⟩ ↦ lt_of_le_of_ne (hh_nonneg (y i)) hne.symm,
           fun hpos ↦ ⟨hpos.ne', (Real.exp_pos _).ne'⟩⟩
      rw [hsupp, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pos_iff_ne_zero.mpr (pow_ne_zero n hh_pos)
    exact hpos_int.ne' hpow_int
  · intro hθ
    exact MeasureTheory.Integrable.fintype_prod fun _ ↦ hθ

/-- Normalizing constant `(c(θ)) ^ n` of the `n`-sample i.i.d. product exponential family. -/
theorem expFamilyNormConst_iid {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SigmaFinite μ] (n : ℕ) (h T : Y → ℝ) (θ : ℝ) :
    expFamilyNormConst (Measure.pi fun _ : Fin n ↦ μ) (iidBaseDensity n h) (iidSuffStat n T) θ =
      (expFamilyNormConst μ h T θ) ^ n := by
  simp only [expFamilyNormConst_apply]
  simp_rw [iid_integrand_eq_prod]
  rw [MeasureTheory.integral_fintype_prod_eq_pow (f := fun z ↦ h z * Real.exp (θ * T z)),
    Fintype.card_fin, inv_pow]

/-- Exact product factorization of `expFamilyDensity` for an `n`-sample i.i.d. exponential
family. -/
theorem expFamilyDensity_iid {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [SigmaFinite μ] (n : ℕ) (h T : Y → ℝ) (θ : ℝ) (y : Fin n → Y) :
    expFamilyDensity (Measure.pi fun _ : Fin n ↦ μ) (iidBaseDensity n h) (iidSuffStat n T) θ y =
      ∏ i : Fin n, expFamilyDensity μ h T θ (y i) := by
  rw [expFamilyDensity_apply, expFamilyNormConst_iid, mul_assoc, iid_integrand_eq_prod]
  calc (expFamilyNormConst μ h T θ) ^ n * ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i)))
    _ = (∏ _ : Fin n, expFamilyNormConst μ h T θ) *
          ∏ i : Fin n, (h (y i) * Real.exp (θ * T (y i))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∏ i : Fin n, expFamilyDensity μ h T θ (y i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [expFamilyDensity_apply, mul_assoc]

/-- Base density `h(y) = C(n, y)` for the discrete Binomial exponential family on `Fin (n + 1)`. -/
def binomialBaseDensity (n : ℕ) (y : Fin (n + 1)) : ℝ := (Nat.choose n y.1 : ℝ)

/-- Unapplied definitional equality for `binomialBaseDensity`. -/
theorem binomialBaseDensity_def (n : ℕ) :
    binomialBaseDensity n = fun y : Fin (n + 1) ↦ (Nat.choose n y.1 : ℝ) := (rfl)

/-- Pointwise evaluation of `binomialBaseDensity`. -/
@[simp, grind =] theorem binomialBaseDensity_apply (n : ℕ) (y : Fin (n + 1)) :
    binomialBaseDensity n y = (Nat.choose n y.1 : ℝ) := (rfl)

/-- Sufficient statistic `T(y) = y` for the discrete Binomial exponential family on `Fin (n + 1)`.
-/
def binomialSuffStat (n : ℕ) (y : Fin (n + 1)) : ℝ := (y.1 : ℝ)

/-- Unapplied definitional equality for `binomialSuffStat`. -/
theorem binomialSuffStat_def (n : ℕ) :
    binomialSuffStat n = fun y : Fin (n + 1) ↦ (y.1 : ℝ) := (rfl)

/-- Pointwise evaluation of `binomialSuffStat`. -/
@[simp, grind =] theorem binomialSuffStat_apply (n : ℕ) (y : Fin (n + 1)) :
    binomialSuffStat n y = (y.1 : ℝ) := (rfl)

/-- Nonnegativity of `binomialBaseDensity`. -/
theorem binomialBaseDensity_nonneg (n : ℕ) (y : Fin (n + 1)) : 0 ≤ binomialBaseDensity n y :=
  Nat.cast_nonneg _

/-- Positivity of `{y | 0 < binomialBaseDensity n y}` under `Measure.count`. -/
theorem measure_count_pos_binomialBaseDensity (n : ℕ) :
    (Measure.count : Measure (Fin (n + 1))) {y | 0 < binomialBaseDensity n y} ≠ 0 := by
  intro hzero
  have hmem : (0 : Fin (n + 1)) ∈ {y : Fin (n + 1) | 0 < binomialBaseDensity n y} := by
    simp [binomialBaseDensity_apply]
  have hle : (Measure.count : Measure (Fin (n + 1))) {0} ≤
      (Measure.count : Measure (Fin (n + 1))) {y | 0 < binomialBaseDensity n y} :=
    measure_mono (singleton_subset_iff.mpr hmem)
  rw [hzero, Measure.count_singleton] at hle
  simp at hle

/-- The natural parameter domain of the `n`-trial Binomial exponential family is all of `ℝ`. -/
theorem expFamilyDomain_binomial_eq_univ (n : ℕ) :
    expFamilyDomain Measure.count (binomialBaseDensity n) (binomialSuffStat n) = univ := by
  ext θ
  simp only [mem_expFamilyDomain_iff, mem_univ, iff_true]
  exact MeasureTheory.Integrable.of_finite

/-- Normalizing constant `(1 + exp θ)⁻ⁿ` of the `n`-trial Binomial exponential family. -/
theorem expFamilyNormConst_binomial (n : ℕ) (θ : ℝ) :
    expFamilyNormConst Measure.count (binomialBaseDensity n) (binomialSuffStat n) θ =
      ((1 + Real.exp θ) ^ n)⁻¹ := by
  rw [expFamilyNormConst_apply, MeasureTheory.integral_count]
  congr 1
  simp only [binomialBaseDensity_apply, binomialSuffStat_apply, mul_comm θ _, Real.exp_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose n k : ℝ) * Real.exp θ ^ k) (n + 1),
    add_comm 1 (Real.exp θ), add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Binomial probability mass formula in natural parameter `θ`. -/
theorem expFamilyDensity_binomial (n : ℕ) (θ : ℝ) (y : Fin (n + 1)) :
    expFamilyDensity Measure.count (binomialBaseDensity n) (binomialSuffStat n) θ y =
      (Nat.choose n y.1 : ℝ) * (Real.exp θ / (1 + Real.exp θ)) ^ y.1 *
        (1 / (1 + Real.exp θ)) ^ (n - y.1) := by
  have hden : 1 + Real.exp θ ≠ 0 := by positivity
  have hsplit : y.1 + (n - y.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.2)
  rw [expFamilyDensity_apply, expFamilyNormConst_binomial, binomialBaseDensity_apply,
    binomialSuffStat_apply, mul_comm θ (y.1 : ℝ), Real.exp_nat_mul]
  calc ((1 + Real.exp θ) ^ n)⁻¹ * (Nat.choose n y.1 : ℝ) * Real.exp θ ^ y.1
    _ = (Nat.choose n y.1 : ℝ) * (Real.exp θ ^ y.1 / (1 + Real.exp θ) ^ (y.1 + (n - y.1))) := by
        rw [hsplit]; ring
    _ = (Nat.choose n y.1 : ℝ) * (Real.exp θ / (1 + Real.exp θ)) ^ y.1 *
          (1 / (1 + Real.exp θ)) ^ (n - y.1) := by
        rw [pow_add, div_pow, one_div, inv_pow]; ring

/-- The `n`-trial Binomial exponential family is a valid `IsDensityFamily` on `ℝ`. -/
theorem isDensityFamily_binomial_expFamily (n : ℕ) :
    IsDensityFamily Measure.count
      (expFamilyDensity Measure.count (binomialBaseDensity n) (binomialSuffStat n)) := by
  rw [isDensityFamily_iff]
  refine ⟨?_, fun θ y ↦ expFamilyDensity_nonneg (binomialBaseDensity_nonneg n) θ y, fun θ ↦ ?_⟩
  · have hsum : Function.uncurry
        (expFamilyDensity Measure.count (binomialBaseDensity n) (binomialSuffStat n)) =
        fun q : ℝ × Fin (n + 1) ↦ ∑ k : Fin (n + 1), if q.2 = k then
          (Nat.choose n k.1 : ℝ) * (Real.exp q.1 / (1 + Real.exp q.1)) ^ k.1 *
            (1 / (1 + Real.exp q.1)) ^ (n - k.1) else 0 := by
      ext q
      rw [Function.uncurry_apply_pair, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
        expFamilyDensity_binomial]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
      (measurable_snd (measurableSet_singleton k)) ?_ measurable_const
    have he : Measurable (fun q : ℝ × Fin (n + 1) ↦ Real.exp q.1) :=
      Real.continuous_exp.measurable.comp measurable_fst
    exact (measurable_const.mul ((he.div (measurable_const.add he)).pow_const k.1)).mul
      ((measurable_const.div (measurable_const.add he)).pow_const (n - k.1))
  · exact integral_expFamilyDensity (binomialBaseDensity_nonneg n)
      (measure_count_pos_binomialBaseDensity n) (by simp [expFamilyDomain_binomial_eq_univ])

/-- Binomial probability mass function `C(n, y) p^y (1 - p)^(n - y)` in success probability `p`. -/
def binomialProbDensity (n : ℕ) (p : ℝ) (y : Fin (n + 1)) : ℝ :=
  (Nat.choose n y.1 : ℝ) * p ^ y.1 * (1 - p) ^ (n - y.1)

/-- Unapplied definitional equality for `binomialProbDensity`. -/
theorem binomialProbDensity_def (n : ℕ) (p : ℝ) :
    binomialProbDensity n p = fun y : Fin (n + 1) ↦
      (Nat.choose n y.1 : ℝ) * p ^ y.1 * (1 - p) ^ (n - y.1) := (rfl)

/-- Pointwise evaluation of `binomialProbDensity`. -/
@[simp, grind =] theorem binomialProbDensity_apply (n : ℕ) (p : ℝ) (y : Fin (n + 1)) :
    binomialProbDensity n p y = (Nat.choose n y.1 : ℝ) * p ^ y.1 * (1 - p) ^ (n - y.1) := (rfl)

/-- Nonnegativity of `binomialProbDensity n p y` for `p ∈ [0, 1]`. -/
theorem binomialProbDensity_nonneg {n : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (y : Fin (n + 1)) :
    0 ≤ binomialProbDensity n p y :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Total-mass identity `∫ y, binomialProbDensity n p y ∂Measure.count = 1` for every `p : ℝ`. -/
theorem integral_binomialProbDensity (n : ℕ) (p : ℝ) :
    ∫ y : Fin (n + 1), binomialProbDensity n p y ∂Measure.count = 1 := by
  rw [MeasureTheory.integral_count]
  simp only [binomialProbDensity_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k))
    (n + 1)]
  have hpow := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at hpow
  calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
    _ = ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (Nat.choose n m : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 1 := hpow.symm

/-- Bridge between `binomialProbDensity n p` and `expFamilyDensity` at `θ = log (p / (1 - p))`. -/
theorem binomialProbDensity_eq_expFamilyDensity {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : Fin (n + 1)) :
    binomialProbDensity n p y = expFamilyDensity Measure.count
      (binomialBaseDensity n) (binomialSuffStat n) (Real.log (p / (1 - p))) y := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hexp : Real.exp (Real.log (p / (1 - p))) = p / (1 - p) := Real.exp_log (div_pos hp0 h1p)
  rw [expFamilyDensity_binomial, binomialProbDensity_apply, hexp]
  have h1 : p / (1 - p) / (1 + p / (1 - p)) = p := by field_simp [h1p.ne']; ring
  have h2 : 1 / (1 + p / (1 - p)) = 1 - p := by field_simp [h1p.ne']; ring
  rw [h1, h2]

/-- Reflection symmetry `binomialProbDensity n (1 - p) y.rev = binomialProbDensity n p y`. -/
theorem binomialProbDensity_symm (n : ℕ) (p : ℝ) (y : Fin (n + 1)) :
    binomialProbDensity n (1 - p) y.rev = binomialProbDensity n p y := by
  have hy_le : y.1 ≤ n := Nat.lt_succ_iff.mp y.2
  have hrev : y.rev.1 = n - y.1 := by rw [Fin.val_rev]; omega
  have hsub : n - y.rev.1 = y.1 := by rw [hrev]; omega
  rw [binomialProbDensity_apply, binomialProbDensity_apply, hsub, hrev, Nat.choose_symm hy_le,
    sub_sub_cancel]
  ring

/-- `binomialProbDensity n` restricted to `Icc (0 : ℝ) 1` is an `IsDensityFamily` relative to
`Measure.count`. -/
theorem isDensityFamily_binomialProbDensity (n : ℕ) :
    IsDensityFamily Measure.count (fun p : Icc (0 : ℝ) 1 ↦ binomialProbDensity n (p : ℝ)) := by
  rw [isDensityFamily_iff]
  refine ⟨?_, fun p y ↦ binomialProbDensity_nonneg p.2 y,
    fun p ↦ integral_binomialProbDensity n p⟩
  have hsum : Function.uncurry (fun p : Icc (0 : ℝ) 1 ↦ binomialProbDensity n (p : ℝ)) =
      fun q : Icc (0 : ℝ) 1 × Fin (n + 1) ↦ ∑ k : Fin (n + 1), if q.2 = k then
        (Nat.choose n k.1 : ℝ) * (q.1 : ℝ) ^ k.1 * (1 - (q.1 : ℝ)) ^ (n - k.1) else 0 := by
    ext q
    rw [Function.uncurry_apply_pair, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      binomialProbDensity_apply]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
    (measurable_snd (measurableSet_singleton k)) ?_ measurable_const
  have hm : Measurable (fun q : Icc (0 : ℝ) 1 × Fin (n + 1) ↦ (q.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  exact (measurable_const.mul (hm.pow_const k.1)).mul
    ((measurable_const.sub hm).pow_const (n - k.1))

end Papers.arxiv_2505_17851
