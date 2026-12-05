module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.PrimalOptimality
public import Papers.arxiv_2509_25472.SliceVariational

import PaperLib.Probability.Diffusion.BakryEmery
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparative Statics, Asymptotic Regimes, and Ornstein–Uhlenbeck Parameter Rescaling

Comparative statics, market-depth and long-horizon asymptotics, feedback target analysis, and
general $(\kappa, \sigma)$ Ornstein–Uhlenbeck parameter rescaling from Section 1 (lines 152–254)
of `arXiv:2509.25472` under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

/-! ### 1. Monotonicity in Horizon $T$, Distance $|\mu - S_0|$, and Market Depth $\delta$ -/

section Monotonicity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Strict monotonicity of $T \mapsto \int_0^T \mathcal{V}(\delta, t)\,\mathrm{d}t$ on
$[0, \infty)$ (`0 < δ`). -/
theorem integral_hedgingValueKernel_strictMono {δ : ℝ} (hδ : 0 < δ) :
    StrictMonoOn (fun T ↦ ∫ t in (0 : ℝ)..T, hedgingValueKernel δ t) (Ici 0) := by
  intro T₁ hT₁ T₂ _ hlt
  have hc := continuousOn_hedgingValueKernel hδ
  have hsub : Icc T₁ T₂ ⊆ Ici 0 := fun _ hx ↦ hT₁.trans hx.1
  have hpos : 0 < ∫ t in T₁..T₂, hedgingValueKernel δ t :=
    intervalIntegral.integral_pos hlt (hc.mono hsub)
      (fun t ht ↦ hedgingValueKernel_nonneg hδ (hT₁.trans ht.1.le))
      ⟨T₂, ⟨hlt.le, le_rfl⟩, hedgingValueKernel_pos hδ (hT₁.trans_lt hlt)⟩
  dsimp only; linarith [intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT₁)
    ((hc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hlt.le)]

/-- Strict horizon monotonicity of `optimalCertaintyEquivalent δ 0 μ S₀` (`0 < δ`). -/
theorem optimalCertaintyEquivalent_zero_strictMono_horizon {δ : ℝ} (hδ : 0 < δ) (μ S₀ : ℝ) :
    StrictMono (fun T : ℝ≥0 ↦ optimalCertaintyEquivalent δ 0 μ S₀ T) := by
  intro T₁ T₂ hT; dsimp only
  rw [optimalCertaintyEquivalent_zero, optimalCertaintyEquivalent_zero]
  have hTcoe : (T₁ : ℝ) < (T₂ : ℝ) := NNReal.coe_lt_coe.mpr hT
  have hker := (strictMonoOn_hedgingValueKernel hδ T₁.coe_nonneg T₂.coe_nonneg hTcoe).le
  have hint := integral_hedgingValueKernel_strictMono hδ T₁.coe_nonneg T₂.coe_nonneg hTcoe
  nlinarith [sq_nonneg (μ - S₀)]

/-- Strict horizon monotonicity of zero-initial-share optimal expected utility (`0 < δ`). -/
theorem expectedExpUtility_optimal_zero_strictMono_horizon {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ) (μ S₀ : ℝ) :
    StrictMono (fun T : ℝ≥0 ↦ expectedExpUtility P 1 (fun ω ↦
      portfolioWealth δ 0 (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω)) := fun T₁ T₂ hT ↦ by
  simp only [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0 μ S₀]
  exact neg_lt_neg (Real.exp_lt_exp.mpr
    (neg_lt_neg (optimalCertaintyEquivalent_zero_strictMono_horizon hδ μ S₀ hT)))

/-- Monotonicity of `optimalCertaintyEquivalent δ 0` in $|\mu - S_0|$ (`0 < δ`). -/
theorem optimalCertaintyEquivalent_zero_mono_dist {δ : ℝ} (hδ : 0 < δ)
    {μ₁ S₀₁ μ₂ S₀₂ : ℝ} (hdist : |μ₁ - S₀₁| ≤ |μ₂ - S₀₂|) (T : ℝ≥0) :
    optimalCertaintyEquivalent δ 0 μ₁ S₀₁ T ≤ optimalCertaintyEquivalent δ 0 μ₂ S₀₂ T := by
  rw [optimalCertaintyEquivalent_zero, optimalCertaintyEquivalent_zero]
  have hsq : (μ₁ - S₀₁) ^ 2 ≤ (μ₂ - S₀₂) ^ 2 := by
    rw [← sq_abs (μ₁ - S₀₁), ← sq_abs (μ₂ - S₀₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
  nlinarith [hedgingValueKernel_nonneg hδ T.coe_nonneg]

/-- Strict monotonicity of `optimalCertaintyEquivalent δ 0` in $|\mu - S_0|$ for $T > 0$
(`0 < δ`). -/
theorem optimalCertaintyEquivalent_zero_strictMono_dist {δ : ℝ} (hδ : 0 < δ)
    {μ₁ S₀₁ μ₂ S₀₂ : ℝ} (hdist : |μ₁ - S₀₁| < |μ₂ - S₀₂|) {T : ℝ≥0} (hT : 0 < T) :
    optimalCertaintyEquivalent δ 0 μ₁ S₀₁ T < optimalCertaintyEquivalent δ 0 μ₂ S₀₂ T := by
  rw [optimalCertaintyEquivalent_zero, optimalCertaintyEquivalent_zero]
  have hsq : (μ₁ - S₀₁) ^ 2 < (μ₂ - S₀₂) ^ 2 := by
    rw [← sq_abs (μ₁ - S₀₁), ← sq_abs (μ₂ - S₀₂)]
    exact pow_lt_pow_left₀ hdist (abs_nonneg _) (by norm_num)
  nlinarith [hedgingValueKernel_pos hδ (NNReal.coe_pos.mpr hT)]

/-- Monotonicity of zero-initial-share optimal expected utility in $|\mu - S_0|$ (`0 < δ`). -/
theorem expectedExpUtility_optimal_zero_mono_dist {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    {μ₁ S₀₁ μ₂ S₀₂ : ℝ} (hdist : |μ₁ - S₀₁| ≤ |μ₂ - S₀₂|) (T : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ₁ S₀₁ W)
        (optimalFeedbackStrategy δ 0 μ₁ S₀₁ W T) T ω) ≤
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ₂ S₀₂ W)
        (optimalFeedbackStrategy δ 0 μ₂ S₀₂ W T) T ω) := by
  simp only [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0]
  exact neg_le_neg (Real.exp_le_exp.mpr
    (neg_le_neg (optimalCertaintyEquivalent_zero_mono_dist hδ hdist T)))

/-- Strict monotonicity of zero-initial-share optimal expected utility in $|\mu - S_0|$ when
$T > 0$ (`0 < δ`). -/
theorem expectedExpUtility_optimal_zero_strictMono_dist {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    {μ₁ S₀₁ μ₂ S₀₂ : ℝ} (hdist : |μ₁ - S₀₁| < |μ₂ - S₀₂|) {T : ℝ≥0} (hT : 0 < T) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ₁ S₀₁ W)
        (optimalFeedbackStrategy δ 0 μ₁ S₀₁ W T) T ω) <
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ₂ S₀₂ W)
        (optimalFeedbackStrategy δ 0 μ₂ S₀₂ W T) T ω) := by
  simp only [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0]
  exact neg_lt_neg (Real.exp_lt_exp.mpr
    (neg_lt_neg (optimalCertaintyEquivalent_zero_strictMono_dist hδ hdist hT)))

/-- Pathwise monotonicity of `portfolioWealth` in market depth $\delta$ (`0 < δ₁ ≤ δ₂`). -/
theorem portfolioWealth_mono_depth {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (Φ₀ : ℝ)
    (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    portfolioWealth δ₁ Φ₀ S φ T ω ≤ portfolioWealth δ₂ Φ₀ S φ T ω := by
  rw [portfolioWealth_apply, portfolioWealth_apply]
  have hI : 0 ≤ ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  nlinarith [one_div_le_one_div_of_le (by linarith : 0 < 2 * δ₁) (by linarith : 2 * δ₁ ≤ 2 * δ₂)]

/-- Strict pathwise monotonicity of `portfolioWealth` in $\delta$ for positive $L^2$ turnover
(`0 < δ₁ < δ₂`). -/
theorem portfolioWealth_strictMono_depth {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (Φ₀ : ℝ)
    (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω)
    (hpos : 0 < ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) :
    portfolioWealth δ₁ Φ₀ S φ T ω < portfolioWealth δ₂ Φ₀ S φ T ω := by
  rw [portfolioWealth_apply, portfolioWealth_apply]
  nlinarith [one_div_lt_one_div_of_lt (by linarith : 0 < 2 * δ₁) (by linarith : 2 * δ₁ < 2 * δ₂)]

/-- Monotonicity of expected exponential utility of any fixed strategy in $\delta$
(`0 < δ₁ ≤ δ₂`). -/
theorem expectedExpUtility_mono_depth {P : Measure Ω} {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₁₂ : δ₁ ≤ δ₂) (Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hint₁ : Integrable (fun ω ↦ Real.exp (-portfolioWealth δ₁ Φ₀ S φ T ω)) P)
    (hint₂ : Integrable (fun ω ↦ Real.exp (-portfolioWealth δ₂ Φ₀ S φ T ω)) P) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ₁ Φ₀ S φ T ω) ≤
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ₂ Φ₀ S φ T ω) := by
  simp only [expectedExpUtility_apply, expUtility_apply, neg_mul, one_mul, integral_neg]
  exact neg_le_neg (integral_mono hint₂ hint₁ fun ω ↦ Real.exp_le_exp.mpr
    (neg_le_neg (portfolioWealth_mono_depth hδ₁ hδ₁₂ Φ₀ S φ T ω)))

/-- Market-depth monotonicity of `riccatiQuadForm` via the $L^2[0, t]$ slice variational
problem (`0 < δ₁ ≤ δ₂`, `0 ≤ t`). -/
theorem riccatiQuadForm_mono_depth {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) {t : ℝ}
    (ht : 0 ≤ t) (θ Φ₀ : ℝ) :
    riccatiQuadForm δ₁ t θ Φ₀ ≤ riccatiQuadForm δ₂ t θ Φ₀ := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ₁₂
  rcases ht.eq_or_lt with rfl | hpos
  · rw [riccatiQuadForm_zero hδ₁.le, riccatiQuadForm_zero hδ₂.le]
  · let h₂ := dualSliceMinimizer δ₂ Φ₀ θ 0 t
    have hmin : riccatiQuadForm δ₁ t θ Φ₀ ≤ dualSliceFunctional δ₁ Φ₀ θ 0 t h₂ := by
      conv_lhs => rw [← sub_zero t, ← dualSliceMinValue_def]
      exact dualSliceMinValue_le_dualSliceFunctional hδ₁ Φ₀ θ hpos
        (memLp_dualSliceMinimizer δ₂ Φ₀ θ 0 t)
    have hfunc : dualSliceFunctional δ₁ Φ₀ θ 0 t h₂ ≤ dualSliceFunctional δ₂ Φ₀ θ 0 t h₂ := by
      rw [dualSliceFunctional_def, dualSliceFunctional_def]
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (∫ v in u..t, h₂ v) ^ 2 :=
        intervalIntegral.integral_nonneg hpos.le fun _ _ ↦ sq_nonneg _
      nlinarith
    have hmax : dualSliceFunctional δ₂ Φ₀ θ 0 t h₂ = riccatiQuadForm δ₂ t θ Φ₀ := by
      rw [dualSliceFunctional_dualSliceMinimizer hδ₂ Φ₀ θ hpos, dualSliceMinValue_def, sub_zero]
    exact hmin.trans (hfunc.trans_eq hmax)

/-- Market-depth monotonicity of `hedgingValueKernel δ t` (`0 < δ₁ ≤ δ₂`, `0 ≤ t`). -/
theorem hedgingValueKernel_mono_depth {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) {t : ℝ}
    (ht : 0 ≤ t) : hedgingValueKernel δ₁ t ≤ hedgingValueKernel δ₂ t := by
  have hq := riccatiQuadForm_mono_depth hδ₁ hδ₁₂ ht 1 0
  simp only [riccatiQuadForm_apply, riccatiP11_apply, one_pow, mul_one, mul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hq
  linarith

/-- Market-depth monotonicity of `optimalCertaintyEquivalent` (`0 < δ₁ ≤ δ₂`). -/
theorem optimalCertaintyEquivalent_mono_depth {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    optimalCertaintyEquivalent δ₁ Φ₀ μ S₀ T ≤ optimalCertaintyEquivalent δ₂ Φ₀ μ S₀ T := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ₁₂
  rw [optimalCertaintyEquivalent_def, optimalCertaintyEquivalent_def]
  have hq := riccatiQuadForm_mono_depth hδ₁ hδ₁₂ T.coe_nonneg (μ - S₀) Φ₀
  have hint := intervalIntegral.integral_mono_on T.coe_nonneg
    (((continuousOn_hedgingValueKernel hδ₁).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (μ := volume) T.coe_nonneg)
    (((continuousOn_hedgingValueKernel hδ₂).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (μ := volume) T.coe_nonneg)
    fun t ht ↦ hedgingValueKernel_mono_depth hδ₁ hδ₁₂ ht.1
  linarith

/-- Market-depth monotonicity of optimal expected utility for all $\Phi_0$ (`0 < δ₁ ≤ δ₂`). -/
theorem expectedExpUtility_optimal_mono_depth {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ₁ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ₁ Φ₀ μ S₀ W T) T ω) ≤
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ₂ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ₂ Φ₀ μ S₀ W T) T ω) := by
  rw [expectedExpUtility_optimalFeedbackStrategy hW hWc hδ₁ Φ₀ μ S₀ T,
    expectedExpUtility_optimalFeedbackStrategy hW hWc (hδ₁.trans_le hδ₁₂) Φ₀ μ S₀ T]
  exact neg_le_neg (Real.exp_le_exp.mpr
    (neg_le_neg (optimalCertaintyEquivalent_mono_depth hδ₁ hδ₁₂ Φ₀ μ S₀ T)))

end Monotonicity

/-! ### 2. Market-Depth ($\delta \downarrow 0$, $\delta \to \infty$) and Long-Horizon Limits -/

section AsymptoticsAndCertaintyEquivalent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- For $\Phi_0 = 0$ and $\phi = 0$, the expected exponential utility is $-1$. -/
theorem expectedExpUtility_zero_strategy_eq_neg_one {P : Measure Ω} [IsProbabilityMeasure P]
    (δ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 S 0 T ω) = -1 := by
  simp [expectedExpUtility_apply, expUtility_apply]

/-- As $\delta \downarrow 0$, any strategy with positive turnover diverges to $-\infty$. -/
theorem tendsto_portfolioWealth_nhdsWithin_zero_atBot (Φ₀ : ℝ) (S φ : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (ω : Ω) (hpos : 0 < ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume) :
    Tendsto (fun δ ↦ portfolioWealth δ Φ₀ S φ T ω) (𝓝[>] 0) atBot := by
  let C : ℝ := Φ₀ * (S T ω - S 0 ω) + ∫ t in Ioc 0 T, φ t ω * (S T ω - S t ω) ∂nnvolume
  let I : ℝ := ∫ t in Ioc 0 T, (φ t ω) ^ 2 ∂nnvolume
  have hinv : Tendsto (fun δ : ℝ ↦ (2 * δ)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have h0 := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul 2).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      rwa [mul_zero] at h0
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ); rw [mem_Ioi]; positivity
  have hlim : Tendsto (fun δ : ℝ ↦ C + -((2 * δ)⁻¹ * I)) (𝓝[>] 0) atBot :=
    (tendsto_const_nhds (x := C)).add_atBot
      (tendsto_neg_atTop_atBot.comp (hinv.atTop_mul_const hpos))
  refine hlim.congr fun δ ↦ ?_
  rw [portfolioWealth_apply, one_div]; dsimp only [C, I]; ring

/-- As $\delta \downarrow 0$, `optimalCertaintyEquivalent δ 0 μ S₀ T → 0`. -/
theorem tendsto_optimalCertaintyEquivalent_zero_nhdsWithin_zero (μ S₀ : ℝ) (T : ℝ≥0) :
    Tendsto (fun δ ↦ optimalCertaintyEquivalent δ 0 μ S₀ T) (𝓝[>] 0) (𝓝 0) := by
  have hsum : Tendsto (fun δ ↦ (1 / 2 : ℝ) * hedgingValueKernel δ T * (μ - S₀) ^ 2 +
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(T : ℝ), hedgingValueKernel δ t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_hedgingValueKernel_nhdsWithin_zero (T : ℝ))).mul
      (tendsto_const_nhds (x := (μ - S₀) ^ 2))).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_integral_hedgingValueKernel_nhdsWithin_zero T.coe_nonneg))
  exact hsum.congr fun δ ↦ (optimalCertaintyEquivalent_zero δ μ S₀ T).symm

/-- As $\delta \downarrow 0$, zero-initial-share optimal expected utility converges to $-1$. -/
theorem tendsto_expectedExpUtility_optimal_zero_nhdsWithin_zero {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    Tendsto (fun δ ↦ expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω)) (𝓝[>] 0) (𝓝 (-1)) := by
  have h0 := (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_optimalCertaintyEquivalent_zero_nhdsWithin_zero μ S₀ T).neg).neg
  rw [neg_zero, Real.exp_zero] at h0
  refine h0.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun δ (hδ : 0 < δ) ↦ ?_))
  exact (expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0 μ S₀ T).symm

/-- Frictionless limit ($\delta \to \infty$) of `optimalCertaintyEquivalent δ 0 μ S₀ T`. -/
theorem tendsto_optimalCertaintyEquivalent_zero_atTop_depth (μ S₀ : ℝ) (T : ℝ≥0) :
    Tendsto (fun δ ↦ optimalCertaintyEquivalent δ 0 μ S₀ T) atTop
      (𝓝 ((1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 + (1 / 4 : ℝ) * (T : ℝ) ^ 2)) := by
  have hsum := (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    (tendsto_hedgingValueKernel_atTop_left T.coe_nonneg)).mul
    (tendsto_const_nhds (x := (μ - S₀) ^ 2))).add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    (tendsto_integral_hedgingValueKernel_atTop_left T.coe_nonneg))
  rw [show (1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 + (1 / 2 : ℝ) * ((T : ℝ) ^ 2 / 2) =
      (1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 + (1 / 4 : ℝ) * (T : ℝ) ^ 2 by ring] at hsum
  exact hsum.congr fun δ ↦ (optimalCertaintyEquivalent_zero δ μ S₀ T).symm

/-- Frictionless limit ($\delta \to \infty$) of optimal expected utility:
$-\exp\bigl(-\frac{1}{2}T(\mu - S_0)^2 - \frac{1}{4}T^2\bigr)$. -/
theorem tendsto_expectedExpUtility_optimal_zero_atTop_depth {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) :
    Tendsto (fun δ ↦ expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω)) atTop
      (𝓝 (-Real.exp (-(1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 - (1 / 4 : ℝ) * (T : ℝ) ^ 2))) := by
  have h0 := (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_optimalCertaintyEquivalent_zero_atTop_depth μ S₀ T).neg).neg
  rw [show -((1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 + (1 / 4 : ℝ) * (T : ℝ) ^ 2) =
      -(1 / 2 : ℝ) * (T : ℝ) * (μ - S₀) ^ 2 - (1 / 4 : ℝ) * (T : ℝ) ^ 2 by ring] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  exact (expectedExpUtility_optimalFeedbackStrategy hW hWc hδ 0 μ S₀ T).symm

/-- Certainty equivalent $c(V) = -\log(-\mathbb{E}_P[-\exp(-V)])$ for $\alpha = 1$. -/
def certaintyEquivalent (P : Measure Ω) (V : Ω → ℝ) : ℝ := -Real.log (-expectedExpUtility P 1 V)
/-- Unfolding equation for `certaintyEquivalent`. -/
theorem certaintyEquivalent_def (P : Measure Ω) (V : Ω → ℝ) :
    certaintyEquivalent P V = -Real.log (-expectedExpUtility P 1 V) := by rfl
/-- Pointwise evaluation rule for `certaintyEquivalent`. -/
@[simp, grind =] theorem certaintyEquivalent_apply (P : Measure Ω) (V : Ω → ℝ) :
    certaintyEquivalent P V = -Real.log (-expectedExpUtility P 1 V) := by rfl

/-- Certainty equivalent of `optimalFeedbackStrategy` for general $\Phi_0$. -/
theorem certaintyEquivalent_optimalFeedbackStrategy {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    certaintyEquivalent P (fun ω ↦ portfolioWealth δ Φ₀ (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ Φ₀ μ S₀ W T) T ω) =
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T := by
  rw [certaintyEquivalent_apply, expectedExpUtility_optimalFeedbackStrategy hW hWc hδ Φ₀ μ S₀ T,
    neg_neg, Real.log_exp, neg_neg]

/-- Certainty equivalent $c(T)$ of the zero-initial-share optimal feedback strategy (`0 < δ`). -/
theorem certaintyEquivalent_optimalFeedbackStrategy_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (μ S₀ : ℝ) (T : ℝ≥0) :
    certaintyEquivalent P (fun ω ↦ portfolioWealth δ 0 (ouStockPrice μ S₀ W)
        (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω) =
      optimalCertaintyEquivalent δ 0 μ S₀ T :=
  certaintyEquivalent_optimalFeedbackStrategy hW hWc hδ 0 μ S₀ T

/-- Long-horizon asymptotic certainty-equivalent growth rate `\eqref{limit}` (`0 < δ`). -/
theorem tendsto_certaintyEquivalent_div_atTop {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ) (μ S₀ : ℝ) :
    Tendsto (fun T : ℝ≥0 ↦ certaintyEquivalent P (fun ω ↦ portfolioWealth δ 0
        (ouStockPrice μ S₀ W) (optimalFeedbackStrategy δ 0 μ S₀ W T) T ω) / (T : ℝ))
      atTop (𝓝 ((Real.sqrt (1 + δ) - 1) / 2)) := by
  refine ((tendsto_certaintyEquivalentRate_atTop hδ (μ - S₀)).comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun T ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [certaintyEquivalent_optimalFeedbackStrategy_zero hW hWc hδ μ S₀ T,
    optimalCertaintyEquivalent_zero]

end AsymptoticsAndCertaintyEquivalent

/-! ### 3. Feedback Target Process $X_t$ and Asymptotic Regimes -/

section FeedbackTargetAndRegimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
    div_le_one (Real.cosh_pos _), abs_le, Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- Optimal feedback target share position $X_t(\omega)$. -/
def feedbackTarget (δ μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) : ℝ :=
  feedbackNumerCoeff δ ((T : ℝ) - (t : ℝ)) * (μ - S t ω)
/-- Unfolding equation for `feedbackTarget`. -/
theorem feedbackTarget_def (δ μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    feedbackTarget δ μ S T = fun (t : ℝ≥0) ω ↦
      feedbackNumerCoeff δ ((T : ℝ) - (t : ℝ)) * (μ - S t ω) := by rfl
/-- Pointwise evaluation rule for `feedbackTarget`. -/
@[simp, grind =] theorem feedbackTarget_apply (δ μ : ℝ) (S : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (ω : Ω) :
    feedbackTarget δ μ S T t ω = feedbackNumerCoeff δ ((T : ℝ) - (t : ℝ)) * (μ - S t ω) := by rfl

/-- Mean-reverting feedback form `\eqref{port}` towards `feedbackTarget` for $t < T$ (`0 < δ`). -/
theorem optimalFeedbackStrategy_eq_div_sub_feedbackTarget {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) {T t : ℝ≥0} (ht : t < T) (ω : Ω) :
    optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω =
      δ * (feedbackTarget δ μ (ouStockPrice μ S₀ W) T t ω -
        optimalSharePosition δ Φ₀ μ S₀ W T t ω) / feedbackDenomCoeff δ ((T : ℝ) - (t : ℝ)) := by
  have hu : 0 < (T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  rw [optimalFeedbackStrategy_apply, ite_eq_left ht.le, mul_riccati_eq_feedbackRate hδ hu,
    feedbackRate_apply, feedbackTarget_apply]

/-- As remaining time $u \to 0$, `feedbackNumerCoeff δ u → 1`. -/
theorem tendsto_feedbackNumerCoeff_nhds_zero (δ : ℝ) :
    Tendsto (feedbackNumerCoeff δ) (𝓝 0) (𝓝 1) := by
  have h := ((contDiff_feedbackNumerCoeff δ (n := 0)).continuous.continuousAt (x := 0)).tendsto
  rwa [feedbackNumerCoeff_zero] at h

/-- As remaining time $u \downarrow 0$, `feedbackNumerCoeff δ u → 1`. -/
theorem tendsto_feedbackNumerCoeff_nhdsWithin_zero (δ : ℝ) :
    Tendsto (feedbackNumerCoeff δ) (𝓝[≥] 0) (𝓝 1) :=
  (tendsto_feedbackNumerCoeff_nhds_zero δ).mono_left nhdsWithin_le_nhds

/-- Near maturity $t \uparrow T$, `feedbackTarget δ μ S T t ω → μ - S T ω`. -/
theorem tendsto_feedbackTarget_nhdsWithin_maturity (δ μ : ℝ) {S : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ω : Ω} (hSc : ContinuousAt (fun t : ℝ≥0 ↦ S t ω) T) :
    Tendsto (fun t : ℝ≥0 ↦ feedbackTarget δ μ S T t ω) (𝓝[≤] T) (𝓝 (μ - S T ω)) := by
  have ht := (continuousAt_const (x := T) (y := (T : ℝ))).sub
    NNReal.continuous_coe.continuousAt |>.tendsto
  simp only [Pi.sub_apply, sub_self] at ht
  have hnum := (tendsto_feedbackNumerCoeff_nhds_zero δ).comp
    (ht.mono_left (nhdsWithin_le_nhds : 𝓝[≤] T ≤ 𝓝 T))
  have hS := ((continuousAt_const (y := μ)).sub hSc).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≤] T ≤ 𝓝 T)
  simpa [feedbackTarget_apply] using hnum.mul hS

/-- Large remaining-horizon linear order: `feedbackNumerCoeff δ u / u → δ / (1 + δ)`. -/
theorem tendsto_feedbackNumerCoeff_div_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u ↦ feedbackNumerCoeff δ u / u) atTop (𝓝 (δ / (1 + δ))) := by
  have htanh_bdd : Tendsto (fun u : ℝ ↦ Real.tanh (Real.sqrt (1 + δ) * u / 2) / u)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hinv.neg) hinv ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    · simpa [neg_div, one_div] using
        div_le_div_of_nonneg_right (abs_le.mp (abs_tanh_le_one _)).1 hu.le
    · simpa [one_div] using div_le_div_of_nonneg_right (abs_le.mp (abs_tanh_le_one _)).2 hu.le
  have hlim : Tendsto (fun u : ℝ ↦ u⁻¹ + (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) *
      (Real.tanh (Real.sqrt (1 + δ) * u / 2) / u) + δ / (1 + δ)) atTop
      (𝓝 (0 + (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * 0 + δ / (1 + δ))) :=
    (tendsto_inv_atTop_zero.add (tendsto_const_nhds.mul htanh_bdd)).add tendsto_const_nhds
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [feedbackNumerCoeff_apply]; field_simp [hu.ne']

/-- Slow trading near maturity: as $u \downarrow 0$, `feedbackDenomCoeff δ u → ∞` (`0 < δ`). -/
theorem tendsto_feedbackDenomCoeff_nhdsWithin_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (feedbackDenomCoeff δ) (𝓝[>] 0) atTop := by
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  have harg : Tendsto (fun u : ℝ ↦ Real.sqrt (1 + δ) * u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 := ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul
        (Real.sqrt (1 + δ))).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      rwa [mul_zero] at h0
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact mul_pos ha hu
  have hsinh : Tendsto (fun u : ℝ ↦ Real.sinh (Real.sqrt (1 + δ) * u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 := (Real.continuous_sinh.continuousAt.tendsto).comp
        (harg.mono_right nhdsWithin_le_nhds)
      rwa [Real.sinh_zero] at h0
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact Real.sinh_pos_iff.mpr (mul_pos ha hu)
  have hinv : Tendsto (fun u : ℝ ↦ Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u))
      (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]; exact (tendsto_inv_nhdsGT_zero.comp hsinh).const_mul_atTop ha
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [feedbackDenomCoeff_apply]
  have hth : 0 ≤ Real.tanh (Real.sqrt (1 + δ) * u / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  linarith [mul_nonneg (show 0 ≤ (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) by positivity) hth,
    show (0 : ℝ) ≤ δ * u / (1 + δ) by positivity]

/-- Slow trading for large remaining horizon: `feedbackDenomCoeff δ u → ∞` as $u \to \infty$
(`0 < δ`). -/
theorem tendsto_feedbackDenomCoeff_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (feedbackDenomCoeff δ) atTop atTop := by
  have hlin : Tendsto (fun u : ℝ ↦ 1 + δ * u / (1 + δ)) atTop atTop :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
      (tendsto_id.const_mul_atTop (show 0 < δ / (1 + δ) by positivity))).congr
      fun u ↦ by dsimp only [id_eq]; ring
  refine tendsto_atTop_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [feedbackDenomCoeff_apply]
  have hs : 0 ≤ Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * u) :=
    div_nonneg (Real.sqrt_nonneg _)
      (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) hu))
  have hth : 0 ≤ Real.tanh (Real.sqrt (1 + δ) * u / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  linarith [mul_nonneg (show 0 ≤ (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) by positivity) hth]

/-- Frictionless convergence ($\delta \to \infty$) of `feedbackTarget` for $t \le T$. -/
theorem tendsto_feedbackTarget_atTop_depth (μ : ℝ) (S : ℝ≥0 → Ω → ℝ) {T t : ℝ≥0} (ht : t ≤ T)
    (ω : Ω) :
    Tendsto (fun δ ↦ feedbackTarget δ μ S T t ω) atTop
      (𝓝 ((1 + ((T : ℝ) - (t : ℝ))) * (μ - S t ω))) := by
  simpa [feedbackTarget_apply] using
    (tendsto_feedbackNumerCoeff_atTop_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))).mul
      (tendsto_const_nhds (x := μ - S t ω))

private lemma abs_feedbackNumerCoeff_sub_le {δ u : ℝ} (hδ : 1 ≤ δ) (hu : 0 ≤ u) :
    |feedbackNumerCoeff δ u - (1 + u)| ≤ (1 + u) / Real.sqrt (1 + δ) := by
  have h1 : 0 < 1 + δ := by linarith
  have heq : feedbackNumerCoeff δ u - (1 + u) =
      (1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) * Real.tanh (Real.sqrt (1 + δ) * u / 2) - u / (1 + δ) := by
    rw [feedbackNumerCoeff_apply]; field_simp [h1.ne']; ring
  have hterm1 : |(1 - δ) / (1 + δ) ^ (3 / 2 : ℝ) *
      Real.tanh (Real.sqrt (1 + δ) * u / 2)| ≤ 1 / Real.sqrt (1 + δ) := by
    rw [abs_mul, abs_div, one_add_rpow_three_halves h1.le,
      abs_of_pos (mul_pos h1 (by positivity))]
    have hdiv : |1 - δ| / ((1 + δ) * Real.sqrt (1 + δ)) ≤ 1 / Real.sqrt (1 + δ) := by
      rw [div_le_div_iff₀ (mul_pos h1 (by positivity)) (by positivity)]
      have hnum : |1 - δ| ≤ 1 + δ := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [show 0 < Real.sqrt (1 + δ) by positivity]
    exact (mul_le_mul hdiv (abs_tanh_le_one _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hterm2 : |u / (1 + δ)| ≤ u / Real.sqrt (1 + δ) := by
    rw [abs_of_nonneg (div_nonneg hu h1.le)]
    exact div_le_div_of_nonneg_left hu (by positivity) (by nlinarith [Real.sq_sqrt h1.le])
  rw [heq, add_div]; exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)

private lemma feedbackDenomCoeff_le_of_pos {δ v v₀ : ℝ} (hδ : 1 ≤ δ) (hv₀ : 0 < v₀)
    (hv : v₀ ≤ v) : feedbackDenomCoeff δ v ≤ 1 + v + v₀⁻¹ + Real.sqrt (1 + δ) := by
  have h1 : 0 < 1 + δ := by linarith
  have ha : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr h1
  have hv_pos : 0 < v := hv₀.trans_le hv
  have hlin : δ * v / (1 + δ) ≤ v := by rw [div_le_iff₀ h1]; nlinarith
  have hsinh : Real.sqrt (1 + δ) / Real.sinh (Real.sqrt (1 + δ) * v) ≤ v₀⁻¹ := by
    rw [div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos ha hv_pos))]
    calc Real.sqrt (1 + δ) = v⁻¹ * (Real.sqrt (1 + δ) * v) := by field_simp [hv_pos.ne']
      _ ≤ v₀⁻¹ * (Real.sqrt (1 + δ) * v) :=
          mul_le_mul_of_nonneg_right ((inv_le_inv₀ hv_pos hv₀).mpr hv) (by positivity)
      _ ≤ v₀⁻¹ * Real.sinh (Real.sqrt (1 + δ) * v) := mul_le_mul_of_nonneg_left
          (Real.self_le_sinh_iff.mpr (mul_nonneg ha.le hv_pos.le)) (inv_nonneg.mpr hv₀.le)
  have htail : (1 + δ ^ 2) / (1 + δ) ^ (3 / 2 : ℝ) *
      Real.tanh (Real.sqrt (1 + δ) * v / 2) ≤ Real.sqrt (1 + δ) := by
    rw [one_add_rpow_three_halves h1.le]
    have hc : (1 + δ ^ 2) / ((1 + δ) * Real.sqrt (1 + δ)) ≤ Real.sqrt (1 + δ) := by
      rw [div_le_iff₀ (mul_pos h1 ha)]; nlinarith [Real.mul_self_sqrt h1.le]
    exact (mul_le_of_le_one_right (by positivity) (abs_le.mp (abs_tanh_le_one _)).2).trans hc
  rw [feedbackDenomCoeff_apply]; linarith

private lemma tendsto_exp_neg_mul_div_sqrt (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    Tendsto (fun δ : ℝ ↦ Real.exp (-(η * (δ / (C + Real.sqrt (1 + δ)))))) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  have hdiv : Tendsto (fun δ : ℝ ↦ (C * δ⁻¹ + Real.sqrt (δ⁻¹ ^ 2 + δ⁻¹))⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
        ((Real.continuous_sqrt.tendsto _).comp
          ((tendsto_inv_atTop_zero.pow 2).add tendsto_inv_atTop_zero))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
      have : 0 < Real.sqrt (δ⁻¹ ^ 2 + δ⁻¹) := Real.sqrt_pos.mpr (by positivity)
      rw [mem_Ioi]; linarith [mul_nonneg hC (inv_nonneg.mpr hδ.le)]
  refine (hdiv.const_mul_atTop hη).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have hsq : Real.sqrt (δ⁻¹ ^ 2 + δ⁻¹) = Real.sqrt (1 + δ) / δ := by
    rw [show δ⁻¹ ^ 2 + δ⁻¹ = (1 + δ) / δ ^ 2 by field_simp [hδ.ne'],
      Real.sqrt_div (by linarith), Real.sqrt_sq hδ.le]
  have hden_ne : C + Real.sqrt (1 + δ) ≠ 0 := by positivity
  rw [hsq]; field_simp [hδ.ne', hden_ne]

/-- Frictionless convergence ($\delta \to \infty$) of `optimalSharePosition` for $0 < t \le T$. -/
theorem tendsto_optimalSharePosition_atTop_depth (Φ₀ μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) :
    Tendsto (fun δ ↦ optimalSharePosition δ Φ₀ μ S₀ W T t ω) atTop
      (𝓝 ((1 + ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω))) := by
  let Y : ℝ → ℝ := fun s ↦ μ - ouStockPrice μ S₀ W s.toNNReal ω
  have hYc : Continuous Y :=
    continuous_const.sub ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal)
  let X_lim : ℝ → ℝ := fun s ↦ (1 + ((T : ℝ) - s)) * Y s
  have hX_cont : Continuous X_lim :=
    (continuous_const.add (continuous_const.sub continuous_id)).mul hYc
  let f_diff : ℝ → ℝ := fun s ↦ X_lim s - X_lim (t : ℝ)
  have hf_diff : Continuous f_diff := hX_cont.sub continuous_const
  have htT_r : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hYt_eq : X_lim (t : ℝ) = (1 + ((T : ℝ) - (t : ℝ))) * (μ - ouStockPrice μ S₀ W t ω) := by
    simp [X_lim, Y, Real.toNNReal_coe]
  rw [← hYt_eq, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M_Y₀, hMY₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    hYc.continuousOn
  obtain ⟨M_X₀, hMX₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (t : ℝ))
    hf_diff.continuousOn
  let M_Y : ℝ := max M_Y₀ 0
  let M_X : ℝ := max M_X₀ 0
  obtain ⟨η₀, hη₀, hη_ball⟩ :=
    Metric.continuousAt_iff.mp hX_cont.continuousAt (ε / 4) (by linarith)
  let η : ℝ := min (t : ℝ) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (NNReal.coe_pos.mpr ht0) (half_pos hη₀)
  let a : ℝ := (t : ℝ) - η; let b : ℝ := (t : ℝ) - η / 2
  have ha0 : 0 ≤ a := sub_nonneg.mpr (min_le_left _ _)
  have hab : a < b := by dsimp [a, b]; linarith
  have hbt : b ≤ (t : ℝ) := by dsimp [b]; linarith
  have hX_near : ∀ s ∈ Icc a (t : ℝ), |f_diff s| ≤ ε / 4 := fun s hs ↦ by
    have hdist : dist s (t : ℝ) < η₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      have h1 : (t : ℝ) - s ≤ η := by dsimp [a] at hs; linarith [hs.1]
      linarith [(min_le_right (t : ℝ) (η₀ / 2)).trans_lt (half_lt_self hη₀)]
    exact (hη_ball hdist).le
  let C_den : ℝ := 1 + (T : ℝ) + (η / 2)⁻¹
  let B_err : ℝ := |Φ₀ - X_lim (t : ℝ)| + M_X + 1
  have hB_pos : 0 < B_err := by dsimp [B_err]; positivity
  obtain ⟨D₁, hD₁⟩ := (Metric.tendsto_atTop.mp (tendsto_exp_neg_mul_div_sqrt (η / 2) C_den
    (half_pos hη_pos) (by dsimp [C_den]; positivity)))
    ((ε / 4) / B_err) (div_pos (by linarith) hB_pos)
  have hsqrt_lim : Tendsto (fun δ : ℝ ↦ ((1 + (T : ℝ)) * M_Y) / Real.sqrt (1 + δ)) atTop (𝓝 0) :=
    by
    have hinv := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id : Tendsto id atTop atTop)))
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 + (T : ℝ)) * M_Y)).mul hinv
  obtain ⟨D₂, hD₂⟩ := (Metric.tendsto_atTop.mp hsqrt_lim) (ε / 4) (by linarith)
  refine ⟨max 1 (max D₁ D₂), fun δ hδ ↦ ?_⟩
  have hδ1 : 1 ≤ δ := (le_max_left _ _).trans hδ
  have hδ_pos : 0 < δ := by linarith
  have hδD₁ : D₁ ≤ δ := ((le_max_left _ _).trans (le_max_right _ _)).trans hδ
  have hδD₂ : D₂ ≤ δ := ((le_max_right _ _).trans (le_max_right _ _)).trans hδ
  let α : ℝ → ℝ := fun u ↦ -(δ * riccatiP22 δ (max 0 ((T : ℝ) - u)))
  have hα_cont : Continuous α :=
    ((contDiffOn_riccatiP22 hδ_pos (n := 0)).continuousOn.comp_continuous
      (continuous_const.max (continuous_const.sub continuous_id))
      fun _ ↦ le_max_left 0 _).const_mul δ |>.neg
  have hα_nn (u : ℝ) : 0 ≤ α u := by
    dsimp [α]; rcases le_or_gt ((T : ℝ) - u) 0 with hle | hlt
    · rw [max_eq_left hle, riccatiP22_zero, mul_zero, neg_zero]
    · rw [max_eq_right hlt.le, riccatiP22_eq_neg_inv_feedback hδ_pos hlt, mul_neg, neg_neg]
      exact mul_nonneg hδ_pos.le (inv_nonneg.mpr (feedbackDenomCoeff_pos hδ_pos hlt).le)
  let A : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, α u
  have hA_deriv (s : ℝ) : HasDerivAt A (α s) s :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hα_cont.intervalIntegrable 0 s)
      (hα_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hα_cont.continuousAt).hasDerivAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun s ↦ (hA_deriv s).continuousAt
  let K : ℝ → ℝ := fun s ↦ Real.exp (-(A (t : ℝ) - A s))
  have hK_cont : Continuous K := Real.continuous_exp.comp (continuous_const.sub hA_cont).neg
  have hK_int (u v : ℝ) : ∫ s in u..v, K s * α s = K v - K u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (((hasDerivAt_const s (A (t : ℝ))).sub (hA_deriv s)).neg).exp.congr_deriv
        (by dsimp [K, Pi.neg_apply, Pi.sub_apply]; ring))
      ((hK_cont.mul hα_cont).intervalIntegrable u v)
  have hKt : K (t : ℝ) = 1 := by simp [K]
  have hK_a_bd : K a ≤ Real.exp (-((η / 2) * (δ / (C_den + Real.sqrt (1 + δ))))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hα_cont.intervalIntegrable (μ := volume) 0 a)
      (hα_cont.intervalIntegrable (μ := volume) a t)
    have hge_ab : ∫ u in a..b, α u ≤ A (t : ℝ) - A a := by
      have hA_diff : A (t : ℝ) - A a = ∫ u in a..(t : ℝ), α u := by dsimp [A]; linarith
      rw [hA_diff, ← intervalIntegral.integral_add_adjacent_intervals
        (hα_cont.intervalIntegrable a b) (hα_cont.intervalIntegrable b (t : ℝ))]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hbt fun u _ ↦ hα_nn u]
    have hpt_ab : ∀ u ∈ Icc a b, δ / (C_den + Real.sqrt (1 + δ)) ≤ α u := fun u hu ↦ by
      have huT : η / 2 ≤ (T : ℝ) - u := by dsimp [b] at hu; linarith [hu.2, htT_r]
      have hu_pos : 0 < (T : ℝ) - u := lt_of_lt_of_le (half_pos hη_pos) huT
      dsimp [α]; rw [max_eq_right hu_pos.le, riccatiP22_eq_neg_inv_feedback hδ_pos hu_pos,
        mul_neg, neg_neg, ← div_eq_mul_inv]
      have hden_le := feedbackDenomCoeff_le_of_pos hδ1 (half_pos hη_pos) huT
      exact div_le_div_of_nonneg_left hδ_pos.le (feedbackDenomCoeff_pos hδ_pos hu_pos)
        (by dsimp [C_den]; linarith [ha0.trans hu.1])
    have hc := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
      (hα_cont.intervalIntegrable a b) hpt_ab
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show b - a = η / 2 by dsimp [a, b]; ring] at hc
    exact hc.trans hge_ab
  have hK0_le_Ka : K 0 ≤ K a := by
    rw [← sub_nonneg, ← hK_int 0 a]
    exact intervalIntegral.integral_nonneg ha0 fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hα_nn u)
  have hKa_err : K a < (ε / 4) / B_err := by
    have hd := hD₁ δ hδD₁
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hd
    exact hK_a_bd.trans_lt hd
  have hΦ_eq : optimalSharePosition δ Φ₀ μ S₀ W T t ω =
      K 0 * Φ₀ +
        ∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (feedbackNumerCoeff δ ((T : ℝ) - s) * Y s) := by
    rw [optimalSharePosition_apply, min_eq_left htT]; dsimp only
    have hA_sub : ∀ r ∈ Icc (0 : ℝ) (t : ℝ),
        (∫ s in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - s)) = -A r := fun r hr ↦ by
      dsimp [A, α]; rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      rw [max_eq_right (sub_nonneg.mpr (hs.2.trans (hr.2.trans htT_r))), neg_neg]
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA_sub (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩, mul_add, ← intervalIntegral.integral_const_mul,
      show Real.exp (-A (t : ℝ)) * Φ₀ = K 0 * Φ₀ by simp [K, hA0]]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [hA_sub s hs, neg_neg, ← mul_assoc, ← Real.exp_add,
      show -A (t : ℝ) + A s = -(A (t : ℝ) - A s) by ring]
    change K s * (δ * riccatiP12 δ ((T : ℝ) - s) * Y s) =
      K s * α s * (feedbackNumerCoeff δ ((T : ℝ) - s) * Y s)
    rcases eq_or_lt_of_le (hs.2.trans htT_r) with rfl | hlt
    · dsimp [α]; rw [sub_self, max_self, riccatiP12_zero, riccatiP22_zero]; ring
    · have hu := sub_pos.mpr hlt; dsimp [α]
      rw [max_eq_right hu.le, riccatiP12_eq_div_feedback hδ_pos hu,
        riccatiP22_eq_neg_inv_feedback hδ_pos hu]; ring
  let X_δ : ℝ → ℝ := fun s ↦ feedbackNumerCoeff δ ((T : ℝ) - s) * Y s
  have hXδ_cont : Continuous X_δ := ((contDiff_feedbackNumerCoeff δ (n := 0)).continuous.comp
    (continuous_const.sub continuous_id)).mul hYc
  have h_bd {g : ℝ → ℝ} (hg : Continuous g) {u v M : ℝ} (huv : u ≤ v)
      (hM : ∀ s ∈ Icc u v, |g s| ≤ M) : |∫ s in u..v, K s * α s * g s| ≤ (K v - K u) * M := by
    have hle := (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv
        (((hK_cont.mul hα_cont).mul hg).intervalIntegrable (μ := volume) u v).abs
        (((hK_cont.mul hα_cont).intervalIntegrable (μ := volume) u v).mul_const M)
        fun s hs ↦ by
        have hKα : 0 ≤ K s * α s := mul_nonneg (Real.exp_pos _).le (hα_nn s)
        rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_of_nonneg hKα]
        exact mul_le_mul_of_nonneg_left (hM s hs) hKα)
    simp only [Pi.mul_apply] at hle; rwa [intervalIntegral.integral_mul_const, hK_int u v] at hle
  have hi1 : IntervalIntegrable (fun s ↦ K s * α s * (X_δ s - X_lim s)) volume 0 (t : ℝ) :=
    ((hK_cont.mul hα_cont).mul (hXδ_cont.sub hX_cont)).intervalIntegrable (μ := volume) 0 (t : ℝ)
  have hi2 : IntervalIntegrable (fun s ↦ K s * α s * f_diff s) volume 0 (t : ℝ) :=
    ((hK_cont.mul hα_cont).mul hf_diff).intervalIntegrable (μ := volume) 0 (t : ℝ)
  have hi3 : IntervalIntegrable (fun s ↦ K s * α s * X_lim (t : ℝ)) volume 0 (t : ℝ) :=
    ((hK_cont.mul hα_cont).mul
      (continuous_const (y := X_lim (t : ℝ)))).intervalIntegrable (μ := volume) 0 (t : ℝ)
  have hsplit_int : (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * X_δ s) =
      (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (X_δ s - X_lim s)) +
      (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * f_diff s) + (1 - K 0) * X_lim (t : ℝ) := by
    have heq : (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * X_δ s) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (K s * α s * (X_δ s - X_lim s) + K s * α s * f_diff s) + K s * α s * X_lim (t : ℝ) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [f_diff]; ring
    rw [heq, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const,
      hK_int 0 (t : ℝ), hKt]
  have herr1 : |∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (X_δ s - X_lim s)| < ε / 4 := by
    have hbd := h_bd (hXδ_cont.sub hX_cont) t.coe_nonneg
      (M := ((1 + (T : ℝ)) * M_Y) / Real.sqrt (1 + δ)) fun s hs ↦ by
        have hnum := abs_feedbackNumerCoeff_sub_le hδ1 (sub_nonneg.mpr (hs.2.trans htT_r))
        have hYs : |Y s| ≤ M_Y := (hMY₀ s ⟨hs.1, hs.2.trans htT_r⟩).trans (le_max_left _ _)
        have hnum_le : (1 + ((T : ℝ) - s)) / Real.sqrt (1 + δ) ≤
            (1 + (T : ℝ)) / Real.sqrt (1 + δ) :=
          div_le_div_of_nonneg_right (by linarith [hs.1]) (Real.sqrt_nonneg _)
        calc |X_δ s - X_lim s|
            = |feedbackNumerCoeff δ ((T : ℝ) - s) - (1 + ((T : ℝ) - s))| * |Y s| := by
                dsimp [X_δ, X_lim]; rw [← abs_mul]; congr 1; ring
          _ ≤ ((1 + (T : ℝ)) * M_Y) / Real.sqrt (1 + δ) := by
              rw [← div_mul_eq_mul_div]
              exact mul_le_mul (hnum.trans hnum_le) hYs (abs_nonneg _) (by positivity)
    rw [hKt] at hbd; have hd2 := hD₂ δ hδD₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [M_Y]; positivity)] at hd2
    have hle1 : (1 - K 0) * (((1 + (T : ℝ)) * M_Y) / Real.sqrt (1 + δ)) ≤
        ((1 + (T : ℝ)) * M_Y) / Real.sqrt (1 + δ) := mul_le_of_le_one_left
      (by dsimp [M_Y]; positivity) (by linarith [Real.exp_pos (-(A (t : ℝ) - A 0))])
    exact hbd.trans_lt (hle1.trans_lt hd2)
  have herr2 : |∫ s in (0 : ℝ)..(t : ℝ), K s * α s * f_diff s| ≤ M_X * K a + ε / 4 := by
    have hi2a : IntervalIntegrable (fun s ↦ K s * α s * f_diff s) volume 0 a :=
      ((hK_cont.mul hα_cont).mul hf_diff).intervalIntegrable (μ := volume) 0 a
    have hi2b : IntervalIntegrable (fun s ↦ K s * α s * f_diff s) volume a (t : ℝ) :=
      ((hK_cont.mul hα_cont).mul hf_diff).intervalIntegrable (μ := volume) a (t : ℝ)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi2a hi2b]
    have h1 : |∫ s in (0 : ℝ)..a, K s * α s * f_diff s| ≤ M_X * K a := by
      have hbd := h_bd hf_diff ha0 (M := M_X) fun s hs ↦
        (hMX₀ s ⟨hs.1, hs.2.trans (hab.le.trans hbt)⟩).trans (le_max_left _ _)
      have hKa_sub : K a - K 0 ≤ K a := by linarith [Real.exp_pos (-(A (t : ℝ) - A 0))]
      exact hbd.trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hKa_sub (le_max_right _ _))
    have h2 : |∫ s in a..(t : ℝ), K s * α s * f_diff s| ≤ ε / 4 := by
      have hbd := h_bd hf_diff (by linarith : a ≤ t) hX_near
      rw [hKt] at hbd; exact hbd.trans (by nlinarith [Real.exp_pos (-(A (t : ℝ) - A a))])
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have herr_bdry : |K 0 * (Φ₀ - X_lim (t : ℝ))| ≤ |Φ₀ - X_lim (t : ℝ)| * K a := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_left hK0_le_Ka (abs_nonneg _)
  have hKa_mul : (|Φ₀ - X_lim (t : ℝ)| + M_X) * K a < ε / 4 := by
    have hlt := mul_lt_mul_of_pos_left hKa_err hB_pos
    have hle : (|Φ₀ - X_lim (t : ℝ)| + M_X) * K a ≤ B_err * K a :=
      mul_le_mul_of_nonneg_right (by dsimp [B_err]; linarith) (Real.exp_pos _).le
    rw [mul_div_cancel₀ _ hB_pos.ne'] at hlt; linarith
  rw [Real.dist_eq, show optimalSharePosition δ Φ₀ μ S₀ W T t ω - X_lim (t : ℝ) =
      K 0 * (Φ₀ - X_lim (t : ℝ)) + (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (X_δ s - X_lim s)) +
      (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * f_diff s) by rw [hΦ_eq, hsplit_int]; ring]
  linarith [abs_add_le (K 0 * (Φ₀ - X_lim (t : ℝ)) +
      ∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (X_δ s - X_lim s))
      (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * f_diff s),
    abs_add_le (K 0 * (Φ₀ - X_lim (t : ℝ)))
      (∫ s in (0 : ℝ)..(t : ℝ), K s * α s * (X_δ s - X_lim s))]

end FeedbackTargetAndRegimes

/-! ### 4. Remark 1.2 General $(\kappa, \sigma)$ Ornstein–Uhlenbeck Rescaling -/

section ParameterRescaling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma map_nnvolume_Ioc_coe (t : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) t) := by
  have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) t = Set.Ioc (0 : ℝ) t :=
    Set.inter_eq_right.mpr fun _ hu ↦ Set.mem_Ici.mpr hu.1.le
  rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ici, hsub]

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_cs (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂nnvolume) = ∫ u in (0 : ℝ)..(t : ℝ), f u := by
  have hmap := map_nnvolume_Ioc_coe t
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) t) volume
  · rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 t) nnvolume := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]; exact
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le t.coe_nonneg, integral_undef hnot, integral_undef hint]

private lemma integrableOn_nnvolume_Ioc_div {κ T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Ioc 0 T) nnvolume) :
    IntegrableOn (fun t : ℝ≥0 ↦ f (t / κ)) (Ioc 0 (κ * T)) nnvolume := by
  let fR : ℝ → ℝ := fun x ↦ f x.toNNReal
  have hfR : IntegrableOn fR (Ioc (0 : ℝ) T) volume := by
    rw [IntegrableOn, ← map_nnvolume_Ioc_coe T]
    exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr
      (hf.congr_fun (fun u _ ↦ by simp [fR, Real.toNNReal_coe]) measurableSet_Ioc)
  have hfI : IntervalIntegrable (fun x : ℝ ↦ fR ((κ : ℝ)⁻¹ * x)) volume 0
      ((κ * T : ℝ≥0) : ℝ) := by
    have hc :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hfR).comp_mul_left
        (c := (κ : ℝ)⁻¹)
    rwa [zero_div, div_inv_eq_mul, mul_comm (T : ℝ) (κ : ℝ), ← NNReal.coe_mul] at hc
  have hfR_sc : IntegrableOn (fun x : ℝ ↦ fR ((κ : ℝ)⁻¹ * x))
      (Ioc (0 : ℝ) ((κ * T : ℝ≥0) : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (κ * T).coe_nonneg).mp hfI
  rw [IntegrableOn, ← map_nnvolume_Ioc_coe (κ * T)] at hfR_sc
  have hback : IntegrableOn (fun t : ℝ≥0 ↦ fR ((κ : ℝ)⁻¹ * (t : ℝ)))
      (Ioc 0 (κ * T)) nnvolume :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mp hfR_sc
  refine hback.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  dsimp [fR]; rw [← NNReal.coe_inv, ← NNReal.coe_mul, Real.toNNReal_coe, inv_mul_eq_div]

/-- Identification of `rescaledOUStock` with `ProbabilityTheory.ornsteinUhlenbeckPathwise` at
general $(\kappa, \sigma)$ (`arxiv.tex` Remark 1.2). -/
theorem rescaledOUStock_eq_ornsteinUhlenbeckPathwise {κ : ℝ≥0} (hκ : 0 < κ) (σ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω) (t : ℝ≥0) :
    rescaledOUStock κ σ (ouStockPrice μ S₀ W) t ω =
      ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) (σ * μ / Real.sqrt (κ : ℝ)) σ
        (σ * S₀ / Real.sqrt (κ : ℝ)) (rescaledBrownian κ W) t ω := by
  let Y : ℝ≥0 → ℝ := fun s ↦ rescaledOUStock κ σ (ouStockPrice μ S₀ W) s ω
  have hYc : Continuous Y :=
    continuous_const.mul
      ((continuous_ouStockPrice μ S₀ hWc).comp (continuous_const.mul continuous_id))
  have hWc_res : Continuous fun s : ℝ≥0 ↦ rescaledBrownian κ W s ω :=
    continuous_const.mul (hWc.comp (continuous_const.mul continuous_id))
  have hY_eq : ∀ s : ℝ≥0, Y s = (σ * S₀ / Real.sqrt (κ : ℝ)) -
      (κ : ℝ) * (∫ u in (0 : ℝ)..(s : ℝ), (Y u.toNNReal - σ * μ / Real.sqrt (κ : ℝ))) +
      σ * (rescaledBrownian κ W s ω - rescaledBrownian κ W 0 ω) := fun s ↦ by
    have h1 : (∫ r in Ioc 0 s, (κ : ℝ) * (σ * μ / Real.sqrt (κ : ℝ) - Y r) ∂nnvolume) =
        ∫ u in (0 : ℝ)..(s : ℝ), (κ : ℝ) * (σ * μ / Real.sqrt (κ : ℝ) - Y u.toNNReal) := by
      rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_cs s _]
      exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by simp [Real.toNNReal_coe]
    have hnn : (∫ r in Ioc 0 s, (κ : ℝ) * (σ * μ / Real.sqrt (κ : ℝ) - Y r) ∂nnvolume) =
        -(κ : ℝ) * ∫ u in (0 : ℝ)..(s : ℝ), (Y u.toNNReal - σ * μ / Real.sqrt (κ : ℝ)) := by
      rw [h1, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    dsimp only [Y] at hnn ⊢; rw [rescaledOUStock_eq_integral hκ σ μ S₀ hWc s, hnn]; ring
  exact congrFun (eq_ornsteinUhlenbeckPathwise_of_integral_eq (κ : ℝ)
    (σ * μ / Real.sqrt (κ : ℝ)) σ (σ * S₀ / Real.sqrt (κ : ℝ)) hWc_res hYc hY_eq) t

/-- Rescaled normalized market depth $\delta = \frac{\sigma^2}{\kappa^2}\hat{\delta}$. -/
def normDepth (κ : ℝ≥0) (σ δ_hat : ℝ) : ℝ := σ ^ 2 / (κ : ℝ) ^ 2 * δ_hat
/-- Unfolding equation for `normDepth`. -/
theorem normDepth_def (κ : ℝ≥0) (σ δ_hat : ℝ) :
    normDepth κ σ δ_hat = σ ^ 2 / (κ : ℝ) ^ 2 * δ_hat := by rfl
/-- Pointwise evaluation rule for `normDepth`. -/
@[simp, grind =] theorem normDepth_apply (κ : ℝ≥0) (σ δ_hat : ℝ) :
    normDepth κ σ δ_hat = σ ^ 2 / (κ : ℝ) ^ 2 * δ_hat := by rfl

/-- Rescaled normalized long-term mean $\mu = \frac{\sqrt{\kappa}}{\sigma}\hat{\mu}$. -/
def normMean (κ : ℝ≥0) (σ μ_hat : ℝ) : ℝ := Real.sqrt (κ : ℝ) / σ * μ_hat
/-- Unfolding equation for `normMean`. -/
theorem normMean_def (κ : ℝ≥0) (σ μ_hat : ℝ) :
    normMean κ σ μ_hat = Real.sqrt (κ : ℝ) / σ * μ_hat := by rfl
/-- Pointwise evaluation rule for `normMean`. -/
@[simp, grind =] theorem normMean_apply (κ : ℝ≥0) (σ μ_hat : ℝ) :
    normMean κ σ μ_hat = Real.sqrt (κ : ℝ) / σ * μ_hat := by rfl

/-- Rescaled normalized initial stock price $S_0 = \frac{\sqrt{\kappa}}{\sigma}\hat{S}_0$. -/
def normInitPrice (κ : ℝ≥0) (σ S₀_hat : ℝ) : ℝ := Real.sqrt (κ : ℝ) / σ * S₀_hat
/-- Unfolding equation for `normInitPrice`. -/
theorem normInitPrice_def (κ : ℝ≥0) (σ S₀_hat : ℝ) :
    normInitPrice κ σ S₀_hat = Real.sqrt (κ : ℝ) / σ * S₀_hat := by rfl
/-- Pointwise evaluation rule for `normInitPrice`. -/
@[simp, grind =] theorem normInitPrice_apply (κ : ℝ≥0) (σ S₀_hat : ℝ) :
    normInitPrice κ σ S₀_hat = Real.sqrt (κ : ℝ) / σ * S₀_hat := by rfl

/-- Rescaled normalized time horizon $T = \kappa\hat{T}$. -/
def normHorizon (κ T_hat : ℝ≥0) : ℝ≥0 := κ * T_hat
/-- Unfolding equation for `normHorizon`. -/
theorem normHorizon_def (κ T_hat : ℝ≥0) : normHorizon κ T_hat = κ * T_hat := by rfl
/-- Pointwise evaluation rule for `normHorizon`. -/
@[simp, grind =] theorem normHorizon_apply (κ T_hat : ℝ≥0) :
    normHorizon κ T_hat = κ * T_hat := by rfl

/-- Rescaled optimal certainty equivalent for $(\kappa, \sigma)$ ($\Phi_0 = 0$). -/
def rescaledOptimalCertaintyEquivalent (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) : ℝ :=
  optimalCertaintyEquivalent (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
    (normInitPrice κ σ S₀_hat) (normHorizon κ T_hat)
/-- Unfolding equation for `rescaledOptimalCertaintyEquivalent`. -/
theorem rescaledOptimalCertaintyEquivalent_def (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ)
    (T_hat : ℝ≥0) :
    rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat =
      optimalCertaintyEquivalent (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
        (normInitPrice κ σ S₀_hat) (normHorizon κ T_hat) := by rfl
/-- Pointwise evaluation rule for `rescaledOptimalCertaintyEquivalent`. -/
@[simp, grind =] theorem rescaledOptimalCertaintyEquivalent_apply (κ : ℝ≥0)
    (σ δ_hat μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat =
      optimalCertaintyEquivalent (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
        (normInitPrice κ σ S₀_hat) (normHorizon κ T_hat) := by rfl

/-- Rescaled optimal expected exponential utility for $(\kappa, \sigma)$ ($\Phi_0 = 0$). -/
def rescaledOptimalValue (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) : ℝ :=
  -Real.exp (-rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat)
/-- Unfolding equation for `rescaledOptimalValue`. -/
theorem rescaledOptimalValue_def (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat =
      -Real.exp (-rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat) := by rfl
/-- Pointwise evaluation rule for `rescaledOptimalValue`. -/
@[simp, grind =] theorem rescaledOptimalValue_apply (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ)
    (T_hat : ℝ≥0) :
    rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat =
      -Real.exp (-rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat) := by rfl

/-- Optimal feedback trading rate in the general $(\kappa, \sigma)$ market ($\Phi_0 = 0$). -/
def rescaledOptimalFeedbackStrategy (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ)
    (W_hat : ℝ≥0 → Ω → ℝ) (T_hat : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  rescaledStrategy κ σ (optimalFeedbackStrategy (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
    (normInitPrice κ σ S₀_hat) (fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω)
    (normHorizon κ T_hat))
/-- Unfolding equation for `rescaledOptimalFeedbackStrategy`. -/
theorem rescaledOptimalFeedbackStrategy_def (κ : ℝ≥0) (σ δ_hat μ_hat S₀_hat : ℝ)
    (W_hat : ℝ≥0 → Ω → ℝ) (T_hat : ℝ≥0) :
    rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat =
      rescaledStrategy κ σ (optimalFeedbackStrategy (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
        (normInitPrice κ σ S₀_hat) (fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω)
        (normHorizon κ T_hat)) := by rfl
/-- Pointwise evaluation rule for `rescaledOptimalFeedbackStrategy`. -/
@[simp, grind =] theorem rescaledOptimalFeedbackStrategy_apply (κ : ℝ≥0)
    (σ δ_hat μ_hat S₀_hat : ℝ) (W_hat : ℝ≥0 → Ω → ℝ) (T_hat : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat t ω =
      rescaledStrategy κ σ (optimalFeedbackStrategy (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
        (normInitPrice κ σ S₀_hat) (fun s ω' ↦ Real.sqrt (κ : ℝ) * W_hat (s / κ) ω')
        (normHorizon κ T_hat)) t ω := by rfl

private abbrev timeScaledFiltration (ℱ_hat : Filtration ℝ≥0 mΩ) (κ : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  ⟨fun t ↦ ℱ_hat (t / κ), fun _ _ hst ↦ ℱ_hat.mono (div_le_div_of_nonneg_right hst bot_le),
    fun _ ↦ ℱ_hat.le _⟩

private lemma normDepth_pos {κ : ℝ≥0} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ}
    (hδ_hat : 0 < δ_hat) : 0 < normDepth κ σ δ_hat := by
  rw [normDepth_apply]; exact mul_pos (div_pos (sq_pos_of_ne_zero hσ.ne') (by positivity)) hδ_hat

private lemma isFilteredPreBrownianReal_timeScaled {ℱ_hat : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W_hat : ℝ≥0 → Ω → ℝ} (hW_hat : IsFilteredPreBrownianReal ℱ_hat W_hat P)
    {κ : ℝ≥0} (hκ : 0 < κ) :
    IsFilteredPreBrownianReal (timeScaledFiltration ℱ_hat κ)
      (fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω) P where
  toIsPreBrownianReal :=
    (hW_hat.toIsPreBrownianReal.smul (c := κ⁻¹) (inv_ne_zero hκ.ne')).congr fun t ↦
      Filter.Eventually.of_forall fun ω ↦ by
        rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv, inv_mul_eq_div]
  adapted t := (hW_hat.adapted (t / κ)).const_mul _
  indep_sub s t hst := by
    refine indep_of_indep_of_le_left
      (hW_hat.indep_sub (div_le_div_of_nonneg_right hst bot_le)) ?_
    have hmul : (fun ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω) -
        (fun ω ↦ Real.sqrt (κ : ℝ) * W_hat (s / κ) ω) =
        (fun x ↦ Real.sqrt (κ : ℝ) * x) ∘ (W_hat (t / κ) - W_hat (s / κ)) := by
      ext ω; simp [mul_sub]
    rw [hmul, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const.mul measurable_id).comap_le

private lemma isCadlag_comp_div_nnreal {κ : ℝ≥0} (hκ : 0 < κ) {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : ℝ≥0 ↦ f (t / κ)) := by
  have hgc : Continuous (fun t : ℝ≥0 ↦ t / κ) := continuous_id.div_const κ
  have hgm : StrictMono (fun t : ℝ≥0 ↦ t / κ) := fun a b hab ↦ div_lt_div_of_pos_right hab hκ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hmem : Tendsto (fun s : ℝ≥0 ↦ s / κ) (𝓝[>] t) (𝓝[>] (t / κ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hgc.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hs ↦ hgm hs⟩
    exact Tendsto.comp (hf.isRightContinuous (t / κ)) hmem
  · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (t / κ)
    have hmem : Tendsto (fun s : ℝ≥0 ↦ s / κ) (𝓝[<] t) (𝓝[<] (t / κ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hgc.tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hs ↦ hgm hs⟩
    exact ⟨l, hl.comp hmem⟩

private lemma isStronglyOptional_timeScaled {ℱ_hat : Filtration ℝ≥0 mΩ} {κ : ℝ≥0} (hκ : 0 < κ)
    {φ_hat : ℝ≥0 → Ω → ℝ} (hφ : IsStronglyOptional ℱ_hat φ_hat) :
    IsStronglyOptional (timeScaledFiltration ℱ_hat κ) (fun t ω ↦ φ_hat (t / κ) ω) := by
  have he_meas : Measurable[(timeScaledFiltration ℱ_hat κ).optional, ℱ_hat.optional]
      (fun p : ℝ≥0 × Ω ↦ (p.1 / κ, p.2)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map, Filtration.optional_def]
    refine iSup₂_le fun X hX ↦ iSup_le fun hc ↦ ?_
    rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    have hX' : Adapted (timeScaledFiltration ℱ_hat κ) (fun t ω ↦ X (t / κ) ω) :=
      fun t ↦ hX (t / κ)
    exact (hX'.isOptional_real_of_isCadlag fun ω ↦ isCadlag_comp_div_nnreal hκ (hc ω)).comap_le
  exact (hφ.measurable.comp he_meas).stronglyMeasurable

private lemma rescaledOUStock_timeScaled {κ : ℝ≥0} (hκ : 0 < κ) {σ : ℝ} (hσ : σ ≠ 0)
    (μ_hat S₀_hat : ℝ) {W_hat : ℝ≥0 → Ω → ℝ} (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) :
    rescaledOUStock κ σ (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat)
      (fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω)) =
      ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat := by
  ext t ω
  have hWc : Continuous fun s : ℝ≥0 ↦ Real.sqrt (κ : ℝ) * W_hat (s / κ) ω :=
    continuous_const.mul ((hWc_hat ω).comp (continuous_id.div_const κ))
  have hWres : rescaledBrownian κ (fun s ω' ↦ Real.sqrt (κ : ℝ) * W_hat (s / κ) ω') = W_hat := by
    ext s ω'; rw [rescaledBrownian_apply, mul_div_cancel_left₀ s hκ.ne']
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hκ)).ne' _
  rw [rescaledOUStock_eq_ornsteinUhlenbeckPathwise hκ σ _ _ hWc t, hWres, normMean_apply,
    normInitPrice_apply]
  have hsq_ne : Real.sqrt (κ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hκ)).ne'
  rw [show σ * (Real.sqrt (κ : ℝ) / σ * μ_hat) / Real.sqrt (κ : ℝ) = μ_hat by
      field_simp [hσ, hsq_ne],
    show σ * (Real.sqrt (κ : ℝ) / σ * S₀_hat) / Real.sqrt (κ : ℝ) = S₀_hat by
      field_simp [hσ, hsq_ne]]

private lemma portfolioWealth_rescaled_timeScaled {κ : ℝ≥0} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 < σ)
    {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) {W_hat : ℝ≥0 → Ω → ℝ}
    (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) (φ : ℝ≥0 → Ω → ℝ) (T_hat : ℝ≥0)
    (ω : Ω) :
    portfolioWealth (normDepth κ σ δ_hat) 0
      (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat)
        (fun t ω' ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω'))
      φ (normHorizon κ T_hat) ω =
      portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        (rescaledStrategy κ σ φ) T_hat ω := by
  have hr := portfolioWealth_eq_rescaled hκ hσ.ne' (normDepth_pos hκ hσ hδ_hat).ne' 0
    (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat)
      (fun t ω' ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω')) φ (normHorizon κ T_hat) ω
  have hδ_eq : (κ : ℝ) ^ 2 * normDepth κ σ δ_hat / σ ^ 2 = δ_hat := by
    rw [normDepth_apply]; field_simp [hσ.ne', (NNReal.coe_pos.mpr hκ).ne']
  have hT_eq : normHorizon κ T_hat / κ = T_hat := by
    rw [normHorizon_apply, mul_div_cancel_left₀ T_hat hκ.ne']
  have hS_eq := rescaledOUStock_timeScaled hκ hσ.ne' μ_hat S₀_hat hWc_hat
  rwa [hδ_eq, hT_eq, zero_mul, zero_div, hS_eq] at hr

/-- In the general $(\kappa, \sigma)$ market, `rescaledOptimalFeedbackStrategy` is admissible in
$\mathcal{A}$ (`0 < κ`, `0 < σ`, `0 < δ_hat`). -/
theorem isAdmissibleStrategy_rescaledOptimalFeedbackStrategy {ℱ_hat : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W_hat : ℝ≥0 → Ω → ℝ} (hW_hat : IsFilteredPreBrownianReal ℱ_hat W_hat P)
    (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    IsAdmissibleStrategy ℱ_hat P T_hat
      (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat) := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := fun ω ↦
    continuous_const.mul ((hWc_hat ω).comp (continuous_id.div_const κ))
  have hW := isFilteredPreBrownianReal_timeScaled hW_hat hκ
  have hδ := normDepth_pos hκ hσ hδ_hat
  have hφ_adp := stronglyAdapted_optimalFeedbackStrategy hδ (Φ₀ := 0) (normMean κ σ μ_hat)
    (normInitPrice κ σ S₀_hat) (fun t ↦ (hW.adapted t).stronglyMeasurable) hWc
    (normHorizon κ T_hat)
  have hφ_cont : ∀ ω, Continuous fun t : ℝ≥0 ↦ optimalFeedbackStrategy (normDepth κ σ δ_hat) 0
      (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) W (normHorizon κ T_hat) t ω := fun ω ↦
    continuous_optimalFeedbackStrategy hδ 0 _ _ (hWc ω)
  refine isAdmissibleStrategy_of_continuous P T_hat (fun t ↦ ?_)
    (fun ω ↦ continuous_const.mul ((hφ_cont ω).comp (continuous_const.mul continuous_id)))
  have hm := (hφ_adp (κ * t)).const_mul ((κ : ℝ) * Real.sqrt (κ : ℝ) / σ)
  have heq : timeScaledFiltration ℱ_hat κ (κ * t) = ℱ_hat t := by
    change ℱ_hat ((κ * t) / κ) = ℱ_hat t; rw [mul_div_cancel_left₀ t hκ.ne']
  change StronglyMeasurable[ℱ_hat t]
    (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat t)
  rwa [← heq]

/-- Expected exponential utility achieved by `rescaledOptimalFeedbackStrategy` equals
`rescaledOptimalValue` (`0 < κ`, `0 < σ`, `0 < δ_hat`). -/
theorem expectedExpUtility_rescaledOptimalFeedbackStrategy {ℱ_hat : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W_hat : ℝ≥0 → Ω → ℝ} (hW_hat : IsFilteredPreBrownianReal ℱ_hat W_hat P)
    (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat) T_hat ω) =
      rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := fun ω ↦
    continuous_const.mul ((hWc_hat ω).comp (continuous_id.div_const κ))
  have hwealth_eq : (fun ω ↦ portfolioWealth δ_hat 0
      (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
      (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat) T_hat ω) =
      fun ω ↦ portfolioWealth (normDepth κ σ δ_hat) 0
        (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) W)
        (optimalFeedbackStrategy (normDepth κ σ δ_hat) 0 (normMean κ σ μ_hat)
          (normInitPrice κ σ S₀_hat) W (normHorizon κ T_hat)) (normHorizon κ T_hat) ω :=
    funext fun ω ↦
      (portfolioWealth_rescaled_timeScaled hκ hσ hδ_hat μ_hat S₀_hat hWc_hat _ _ ω).symm
  rw [hwealth_eq, expectedExpUtility_optimalFeedbackStrategy
      (isFilteredPreBrownianReal_timeScaled hW_hat hκ) hWc (normDepth_pos hκ hσ hδ_hat) 0 _ _,
    rescaledOptimalValue_apply, rescaledOptimalCertaintyEquivalent_apply]

/-- Certainty equivalent of `rescaledOptimalFeedbackStrategy` equals
`rescaledOptimalCertaintyEquivalent` (`0 < κ`, `0 < σ`, `0 < δ_hat`). -/
theorem certaintyEquivalent_rescaledOptimalFeedbackStrategy {ℱ_hat : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W_hat : ℝ≥0 → Ω → ℝ} (hW_hat : IsFilteredPreBrownianReal ℱ_hat W_hat P)
    (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    certaintyEquivalent P (fun ω ↦ portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat) T_hat ω) =
      rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat := by
  rw [certaintyEquivalent_apply, expectedExpUtility_rescaledOptimalFeedbackStrategy hW_hat hWc_hat
    hκ hσ hδ_hat, rescaledOptimalValue_apply, neg_neg, Real.log_exp, neg_neg]

/-- Remark 1.2 optimality of `rescaledOptimalFeedbackStrategy` over admissible strategies in the
general $(\kappa, \sigma)$ market (`0 < κ`, `0 < σ`, `0 < δ_hat`). -/
theorem expectedExpUtility_rescaled_le_optimal {ℱ_hat : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W_hat : ℝ≥0 → Ω → ℝ} (hW_hat : IsFilteredPreBrownianReal ℱ_hat W_hat P)
    (hWc_hat : ∀ ω, Continuous fun t : ℝ≥0 ↦ W_hat t ω) {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) {T_hat : ℝ≥0}
    {φ_hat : ℝ≥0 → Ω → ℝ} (hφ_hat : IsAdmissibleStrategy ℱ_hat P T_hat φ_hat)
    (hint : Integrable (fun ω ↦ Real.exp (-portfolioWealth δ_hat 0
      (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
      φ_hat T_hat ω)) P) :
    expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        φ_hat T_hat ω) ≤
      expectedExpUtility P 1 (fun ω ↦ portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        (rescaledOptimalFeedbackStrategy κ σ δ_hat μ_hat S₀_hat W_hat T_hat) T_hat ω) := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.sqrt (κ : ℝ) * W_hat (t / κ) ω
  have hW_scaled : IsFilteredPreBrownianReal (timeScaledFiltration ℱ_hat κ) W P :=
    isFilteredPreBrownianReal_timeScaled hW_hat hκ
  have hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω := fun ω ↦
    continuous_const.mul ((hWc_hat ω).comp (continuous_id.div_const κ))
  let c : ℝ := σ / ((κ : ℝ) * Real.sqrt (κ : ℝ))
  let φ : ℝ≥0 → Ω → ℝ := fun t ω ↦ c * φ_hat (t / κ) ω
  have hφ_opt :=
    ((isOptional_const _ c).isStronglyOptional).mul (isStronglyOptional_timeScaled hκ hφ_hat.1)
  have hφ_sq : ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ≥0 ↦ (φ t ω) ^ 2)
      (Ioc 0 (normHorizon κ T_hat)) nnvolume := by
    refine hφ_hat.2.mono fun ω hω ↦ ?_
    rw [show (fun t : ℝ≥0 ↦ (φ t ω) ^ 2) = fun t ↦ c ^ 2 * (φ_hat (t / κ) ω) ^ 2 by
      ext t; dsimp [φ]; ring, normHorizon_apply]
    exact (integrableOn_nnvolume_Ioc_div hω).const_mul (c ^ 2)
  have hφ_res : rescaledStrategy κ σ φ = φ_hat := by
    ext t ω; rw [rescaledStrategy_apply]; dsimp [φ, c]; rw [mul_div_cancel_left₀ t hκ.ne']
    field_simp [hσ.ne', (NNReal.coe_pos.mpr hκ).ne',
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hκ)).ne']
  have hwealth_eq (ω : Ω) : portfolioWealth (normDepth κ σ δ_hat) 0
      (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) W) φ
      (normHorizon κ T_hat) ω =
      portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        φ_hat T_hat ω := by
    have hr := portfolioWealth_rescaled_timeScaled hκ hσ hδ_hat μ_hat S₀_hat hWc_hat φ T_hat ω
    rwa [hφ_res] at hr
  have hint' : Integrable (fun ω ↦ Real.exp (-portfolioWealth (normDepth κ σ δ_hat) 0
      (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) W) φ
      (normHorizon κ T_hat) ω)) P := by simpa only [hwealth_eq] using hint
  have hopt := expectedExpUtility_le_optimalFeedbackStrategy hW_scaled hWc
    (normDepth_pos hκ hσ hδ_hat) 0 (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat)
    ⟨hφ_opt, hφ_sq⟩ hint'
  have hleft : (fun ω ↦ portfolioWealth (normDepth κ σ δ_hat) 0
      (ouStockPrice (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) W) φ
      (normHorizon κ T_hat) ω) =
      fun ω ↦ portfolioWealth δ_hat 0
        (ProbabilityTheory.ornsteinUhlenbeckPathwise (κ : ℝ) μ_hat σ S₀_hat W_hat)
        φ_hat T_hat ω := funext hwealth_eq
  rw [hleft, expectedExpUtility_optimalFeedbackStrategy hW_scaled hWc
      (normDepth_pos hκ hσ hδ_hat) 0 _ _ _,
    ← rescaledOptimalCertaintyEquivalent_apply, ← rescaledOptimalValue_apply,
    ← expectedExpUtility_rescaledOptimalFeedbackStrategy hW_hat hWc_hat hκ hσ hδ_hat] at hopt
  exact hopt

/-- Normalized-horizon asymptotic certainty-equivalent rate in Remark 1.2. -/
theorem tendsto_rescaledCertaintyEquivalent_div_normHorizon_atTop {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) :
    Tendsto (fun T_hat : ℝ≥0 ↦
        rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat /
          ((normHorizon κ T_hat : ℝ≥0) : ℝ))
      atTop (𝓝 ((Real.sqrt (1 + σ ^ 2 * δ_hat / (κ : ℝ) ^ 2) - 1) / 2)) := by
  have htop_norm : Tendsto (fun T_hat : ℝ≥0 ↦ ((normHorizon κ T_hat : ℝ≥0) : ℝ)) atTop atTop := by
    rw [show (fun T_hat : ℝ≥0 ↦ ((normHorizon κ T_hat : ℝ≥0) : ℝ)) =
        fun T_hat : ℝ≥0 ↦ (κ : ℝ) * (T_hat : ℝ) by ext T_hat; simp [normHorizon_apply]]
    exact (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (NNReal.coe_pos.mpr hκ)
  have hrate := (tendsto_certaintyEquivalentRate_atTop (normDepth_pos hκ hσ hδ_hat)
    (normMean κ σ μ_hat - normInitPrice κ σ S₀_hat)).comp htop_norm
  rw [show Real.sqrt (1 + normDepth κ σ δ_hat) = Real.sqrt (1 + σ ^ 2 * δ_hat / (κ : ℝ) ^ 2) by
    rw [normDepth_apply, div_mul_eq_mul_div]] at hrate
  exact hrate.congr fun T_hat ↦ by
    dsimp only [Function.comp_apply]
    rw [rescaledOptimalCertaintyEquivalent_apply, optimalCertaintyEquivalent_zero]

/-- Physical-horizon asymptotic certainty-equivalent growth rate in Remark 1.2. -/
theorem tendsto_rescaledCertaintyEquivalent_div_atTop {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) {δ_hat : ℝ} (hδ_hat : 0 < δ_hat) (μ_hat S₀_hat : ℝ) :
    Tendsto (fun T_hat : ℝ≥0 ↦
        rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat / (T_hat : ℝ))
      atTop (𝓝 ((κ : ℝ) * ((Real.sqrt (1 + σ ^ 2 * δ_hat / (κ : ℝ) ^ 2) - 1) / 2))) := by
  refine ((tendsto_rescaledCertaintyEquivalent_div_normHorizon_atTop
    hκ hσ hδ_hat μ_hat S₀_hat).const_mul (κ : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T_hat hT
  rw [normHorizon_apply, NNReal.coe_mul]
  field_simp [(NNReal.coe_pos.mpr hκ).ne', (NNReal.coe_pos.mpr hT).ne']

/-- Strict monotonicity of the normalized asymptotic rate in $\kappa > 0$ (strictly decreasing).
-/
theorem strictAntiOn_rescaledRate_kappa {σ δ_hat : ℝ} (hσ : 0 < σ) (hδ_hat : 0 < δ_hat) :
    StrictAntiOn (fun κ : ℝ ↦ (Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) - 1) / 2) (Ioi 0) := by
  intro κ₁ hκ₁ κ₂ _ hlt
  have hdiv : σ ^ 2 * δ_hat / κ₂ ^ 2 < σ ^ 2 * δ_hat / κ₁ ^ 2 := div_lt_div_of_pos_left
    (mul_pos (sq_pos_of_pos hσ) hδ_hat) (sq_pos_of_pos hκ₁)
    (pow_lt_pow_left₀ hlt (le_of_lt hκ₁) (by norm_num))
  linarith [Real.sqrt_lt_sqrt (by positivity) (by linarith : 1 + σ ^ 2 * δ_hat / κ₂ ^ 2 <
    1 + σ ^ 2 * δ_hat / κ₁ ^ 2)]

/-- Strict monotonicity of the normalized asymptotic rate in $\sigma > 0$ (strictly increasing).
-/
theorem strictMonoOn_rescaledRate_sigma {κ δ_hat : ℝ} (hκ : 0 < κ) (hδ_hat : 0 < δ_hat) :
    StrictMonoOn (fun σ : ℝ ↦ (Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) - 1) / 2) (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ _ hlt
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hσ₁) (by norm_num)
  have hdiv : 1 + σ₁ ^ 2 * δ_hat / κ ^ 2 < 1 + σ₂ ^ 2 * δ_hat / κ ^ 2 := by
    have := mul_lt_mul_of_pos_right hsq (show 0 < δ_hat / κ ^ 2 by positivity)
    linarith [mul_div_assoc (σ₁ ^ 2) δ_hat (κ ^ 2), mul_div_assoc (σ₂ ^ 2) δ_hat (κ ^ 2)]
  linarith [Real.sqrt_lt_sqrt (by positivity) hdiv]

/-- Strict monotonicity of the physical-time asymptotic rate in $\kappa > 0$
(strictly decreasing). -/
theorem strictAntiOn_physicalRescaledRate_kappa {σ δ_hat : ℝ} (hσ : 0 < σ) (hδ_hat : 0 < δ_hat) :
    StrictAntiOn (fun κ : ℝ ↦ κ * (Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) - 1) / 2) (Ioi 0) := by
  have heq : ∀ κ ∈ Ioi (0 : ℝ), κ * (Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) - 1) / 2 =
      (σ ^ 2 * δ_hat) / (2 * (Real.sqrt (κ ^ 2 + σ ^ 2 * δ_hat) + κ)) := fun κ (hκ : 0 < κ) ↦ by
    have h1 : κ * Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) = Real.sqrt (κ ^ 2 + σ ^ 2 * δ_hat) := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq hκ.le]
      rw [← Real.sqrt_mul (sq_nonneg κ)]; congr 1
      rw [mul_add, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hκ).ne']
    have hdiff : (Real.sqrt (κ ^ 2 + σ ^ 2 * δ_hat) - κ) *
        (Real.sqrt (κ ^ 2 + σ ^ 2 * δ_hat) + κ) = σ ^ 2 * δ_hat := by
      linarith [sq_sub_sq (Real.sqrt (κ ^ 2 + σ ^ 2 * δ_hat)) κ,
        Real.sq_sqrt (show 0 ≤ κ ^ 2 + σ ^ 2 * δ_hat by positivity)]
    rw [mul_sub, h1, mul_one, div_eq_div_iff (by norm_num) (by positivity)]; linarith
  intro κ₁ hκ₁ κ₂ hκ₂ hlt; dsimp only; rw [heq κ₁ hκ₁, heq κ₂ hκ₂]
  have hκ₁_pos : 0 < κ₁ := hκ₁
  have hsq : κ₁ ^ 2 < κ₂ ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hκ₁_pos) (by norm_num)
  have hrt : Real.sqrt (κ₁ ^ 2 + σ ^ 2 * δ_hat) < Real.sqrt (κ₂ ^ 2 + σ ^ 2 * δ_hat) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (mul_pos (sq_pos_of_pos hσ) hδ_hat)
    (by positivity : 0 < 2 * (Real.sqrt (κ₁ ^ 2 + σ ^ 2 * δ_hat) + κ₁)) (by linarith)

/-- Strict monotonicity of the physical-time asymptotic rate in $\sigma > 0$
(strictly increasing). -/
theorem strictMonoOn_physicalRescaledRate_sigma {κ δ_hat : ℝ} (hκ : 0 < κ) (hδ_hat : 0 < δ_hat) :
    StrictMonoOn (fun σ : ℝ ↦ κ * (Real.sqrt (1 + σ ^ 2 * δ_hat / κ ^ 2) - 1) / 2) (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have h := strictMonoOn_rescaledRate_sigma hκ hδ_hat hσ₁ hσ₂ hlt
  nlinarith

/-- Frictionless limit ($\hat{\delta} \to \infty$) of `rescaledOptimalCertaintyEquivalent`. -/
theorem tendsto_rescaledCertaintyEquivalent_atTop_depth {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    Tendsto (fun δ_hat ↦ rescaledOptimalCertaintyEquivalent κ σ δ_hat μ_hat S₀_hat T_hat) atTop
      (𝓝 ((1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 +
        (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2)) := by
  have hbase := (tendsto_optimalCertaintyEquivalent_zero_atTop_depth
    (normMean κ σ μ_hat) (normInitPrice κ σ S₀_hat) (normHorizon κ T_hat)).comp
    (tendsto_id.const_mul_atTop (show 0 < σ ^ 2 / (κ : ℝ) ^ 2 by positivity))
  have hlim_eq : (1 / 2 : ℝ) * ((normHorizon κ T_hat : ℝ≥0) : ℝ) *
        (normMean κ σ μ_hat - normInitPrice κ σ S₀_hat) ^ 2 +
        (1 / 4 : ℝ) * ((normHorizon κ T_hat : ℝ≥0) : ℝ) ^ 2 =
      (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 +
        (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2 := by
    rw [normHorizon_apply, NNReal.coe_mul, normMean_apply, normInitPrice_apply]
    have hsq : Real.sqrt (κ : ℝ) ^ 2 = (κ : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg κ)
    field_simp [hσ.ne']; rw [show Real.sqrt (κ : ℝ) ^ 2 = (κ : ℝ) from hsq]; ring
  rwa [hlim_eq] at hbase

/-- Frictionless limit ($\hat{\delta} \to \infty$) of `rescaledOptimalValue`. -/
theorem tendsto_rescaledExpectedExpUtility_atTop_depth {κ : ℝ≥0} (hκ : 0 < κ)
    {σ : ℝ} (hσ : 0 < σ) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    Tendsto (fun δ_hat ↦ rescaledOptimalValue κ σ δ_hat μ_hat S₀_hat T_hat) atTop
      (𝓝 (-Real.exp (-(1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) *
        (μ_hat - S₀_hat) ^ 2 - (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2))) := by
  have h0 := (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_rescaledCertaintyEquivalent_atTop_depth hκ hσ μ_hat S₀_hat T_hat).neg).neg
  rw [show -((1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 +
      (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2) =
      -(1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 -
        (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2 by ring] at h0
  exact h0.congr fun _ ↦ rfl

/-- Strict monotonicity of the frictionless value in $\kappa > 0$ when $\hat{T} > 0$. -/
theorem strictMonoOn_rescaledFrictionlessValue_kappa {σ : ℝ} (hσ : 0 < σ) (μ_hat S₀_hat : ℝ)
    {T_hat : ℝ≥0} (hT : 0 < T_hat) :
    StrictMonoOn (fun κ : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * (κ ^ 2 * (T_hat : ℝ) / σ ^ 2) *
      (μ_hat - S₀_hat) ^ 2 - (1 / 4 : ℝ) * κ ^ 2 * (T_hat : ℝ) ^ 2)) (Ioi 0) := by
  intro κ₁ hκ₁ κ₂ _ hlt
  have hsq : κ₁ ^ 2 < κ₂ ^ 2 := pow_lt_pow_left₀ hlt (le_of_lt hκ₁) (by norm_num)
  have hT_pos : (0 : ℝ) < (T_hat : ℝ) := NNReal.coe_pos.mpr hT
  have h1 : (1 / 2 : ℝ) * (κ₁ ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 ≤
      (1 / 2 : ℝ) * (κ₂ ^ 2 * (T_hat : ℝ) / σ ^ 2) * (μ_hat - S₀_hat) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq.le hT_pos.le)
        (sq_pos_of_pos hσ).le) (by norm_num)) (sq_nonneg _)
  have h2 : (1 / 4 : ℝ) * κ₁ ^ 2 * (T_hat : ℝ) ^ 2 < (1 / 4 : ℝ) * κ₂ ^ 2 * (T_hat : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq (by norm_num)) (pow_pos hT_pos 2)
  exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))

/-- Antitonicity of the frictionless value in $\sigma > 0$. -/
theorem antitoneOn_rescaledFrictionlessValue_sigma (κ : ℝ≥0) (μ_hat S₀_hat : ℝ) (T_hat : ℝ≥0) :
    AntitoneOn (fun σ : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) *
      (μ_hat - S₀_hat) ^ 2 - (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2)) (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hle
  have hinv : (σ₂ ^ 2)⁻¹ ≤ (σ₁ ^ 2)⁻¹ := (inv_le_inv₀ (sq_pos_of_pos hσ₂)
    (sq_pos_of_pos hσ₁)).mpr (pow_le_pow_left₀ (le_of_lt hσ₁) hle 2)
  have h1 : (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ₂ ^ 2) * (μ_hat - S₀_hat) ^ 2 ≤
      (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ₁ ^ 2) * (μ_hat - S₀_hat) ^ 2 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hinv
        (show 0 ≤ (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ)) * (μ_hat - S₀_hat) ^ 2 by positivity)
  exact neg_le_neg (Real.exp_le_exp.mpr (by linarith))

/-- Strict antitonicity of the frictionless value in $\sigma > 0$ ($\kappa > 0$, $\hat{T} > 0$,
$\hat{\mu} \ne \hat{S}_0$). -/
theorem strictAntiOn_rescaledFrictionlessValue_sigma {κ : ℝ≥0} (hκ : 0 < κ) {μ_hat S₀_hat : ℝ}
    (hne : μ_hat ≠ S₀_hat) {T_hat : ℝ≥0} (hT : 0 < T_hat) :
    StrictAntiOn (fun σ : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ ^ 2) *
      (μ_hat - S₀_hat) ^ 2 - (1 / 4 : ℝ) * (κ : ℝ) ^ 2 * (T_hat : ℝ) ^ 2)) (Ioi 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have hinv : (σ₂ ^ 2)⁻¹ < (σ₁ ^ 2)⁻¹ := (inv_lt_inv₀ (sq_pos_of_pos hσ₂)
    (sq_pos_of_pos hσ₁)).mpr (pow_lt_pow_left₀ hlt (le_of_lt hσ₁) (by norm_num))
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := NNReal.coe_pos.mpr hκ
  have hT_pos : (0 : ℝ) < (T_hat : ℝ) := NNReal.coe_pos.mpr hT
  have hd_pos : 0 < (μ_hat - S₀_hat) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1 : (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ₂ ^ 2) * (μ_hat - S₀_hat) ^ 2 <
      (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ) / σ₁ ^ 2) * (μ_hat - S₀_hat) ^ 2 := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      mul_lt_mul_of_pos_left hinv
        (show 0 < (1 / 2 : ℝ) * ((κ : ℝ) ^ 2 * (T_hat : ℝ)) * (μ_hat - S₀_hat) ^ 2 by positivity)
  exact neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))

end ParameterRescaling

end Papers.arxiv_2509_25472

end
