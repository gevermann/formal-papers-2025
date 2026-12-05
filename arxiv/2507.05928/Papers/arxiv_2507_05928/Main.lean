module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928,
   https://arxiv.org/abs/2507.05928, DOI: https://doi.org/10.1214/26-ecp761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubgaussianParam
public import Papers.arxiv_2507_05928.Defs

import Papers.arxiv_2507_05928.BinaryBound
import Papers.arxiv_2507_05928.Reduction

/-!
# Sharp Constants Relating the Sub-Gaussian Norm and the Sub-Gaussian Parameter

Formalizes Theorem 1.1, Examples 1.2–1.3, the upper-bound conclusion in
Section 2.3 (`\label{sec:ConclusionUB}`, `\eqref{eq:MGFBoundY}`), the lower-bound Gaussian MGF
argument in Section 3, and sharpness of both constants
$\sqrt{3/8}$ and $\sqrt{\log 2}$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05928.mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one`,
  `Papers.arxiv_2507_05928.subgaussianParam_le_sqrt_log_two_mul_eOrliczPsiNorm_two`:
  Section 2.3, proving $\mathbb{E}[e^{sY}] \le e^{(\log 2)s^2/2}$
  when $\|Y\|_{\psi_2} \le 1$ and $\sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}$ for any centered
  random variable $X$.
* `Papers.arxiv_2507_05928.integral_exp_div_sq_le_one_sub_inv_sqrt`,
  `Papers.arxiv_2507_05928.sqrt_three_eighths_mul_eOrliczPsiNorm_two_le_subgaussianParam`:
  Section 3, proving
  $\mathbb{E}[e^{X^2/K^2}] \le (1 - 2\sigma_X^2/K^2)^{-1/2}$ for $K > \sqrt{2}\,\sigma_X$ and
  $\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X$.
* `Papers.arxiv_2507_05928.subgaussianParam_bounds_the_Main`,
  `Papers.arxiv_2507_05928.rsubgaussianParam_bounds_the_Main`:
  Theorem 1.1, establishing
  $\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}$ in both
  `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2507_05928.standardGaussian_sharp_lower_bound`,
  `Papers.arxiv_2507_05928.rademacher_sharp_upper_bound`,
  `Papers.arxiv_2507_05928.sharpness_constants_the_Main`:
  Examples 1.2 and 1.3 and universal optimality of $\sqrt{3/8}$ and $\sqrt{\log 2}$.

## Source correspondence

`Paper.tex` (`arXiv:2507.05928v1`):
* `\label{the:Main}` (Theorem 1.1): `subgaussianParam_bounds_the_Main`,
  `rsubgaussianParam_bounds_the_Main`, `sharpness_constants_the_Main`.
* Example 1.2 (`Paper.tex:260-262`): `standardGaussian_sharp_lower_bound`.
* Example 1.3 (`Paper.tex:264-266`): `rademacher_sharp_upper_bound`.
* `\label{sec:ConclusionUB}` (`\eqref{eq:MGFBoundY}`, `Paper.tex:1657-1702`):
  `mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one`,
  `subgaussianParam_le_sqrt_log_two_mul_eOrliczPsiNorm_two`.
* `\label{sec:LowerBound}` (`Paper.tex:1707-1759`):
  `integral_exp_div_sq_le_one_sub_inv_sqrt`,
  `sqrt_three_eighths_mul_eOrliczPsiNorm_two_le_subgaussianParam`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_05928

/-! ### Section 2.3: Concluding the upper bound $\sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}$ -/

section UpperBoundConclusion

/-- **Equation `\eqref{eq:MGFBoundY}` (Section 2.3)**: if $Y$ is a centered real random variable
with $\|Y\|_{\psi_2} \le 1$, then its moment-generating function satisfies
$\mathbb{E}[\exp(s Y)] \le \exp(\log 2 \cdot s^2 / 2)$ for every $s \in \mathbb{R}$. -/
theorem mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hmean : ∫ ω, Y ω ∂μ = 0)
    (hnorm : eOrliczPsiNorm 2 Y μ ≤ 1) (s : ℝ) :
    mgf Y μ s ≤ Real.exp (Real.log 2 * s ^ 2 / 2) := by
  have hY_meas : AEMeasurable Y μ := hY.aemeasurable
  have hprob_map : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas).mpr ‹_›
  let ν : ProbabilityMeasure ℝ := (μ.map Y).toProbabilityMeasure
  have hν_coe : (ν : Measure ℝ) = μ.map Y := (μ.map Y).coe_toProbabilityMeasure
  have hν_mem : ν ∈ momentSet := by
    rw [mem_momentSet_iff, hν_coe]
    refine ⟨?_, ?_⟩
    · have hm_exp : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x ^ 2)) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_pow 2)).measurable
      rw [lintegral_map' hm_exp.aemeasurable hY_meas]
      have hnorm1 : eOrliczPsiNorm 2 Y μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hnorm
      have hlint := (eOrliczPsiNorm_two_le_coe_iff_lintegral hY zero_lt_one).mp hnorm1
      simpa using hlint
    · rw [integral_map (f := fun x : ℝ ↦ x) hY_meas aestronglyMeasurable_id]
      simpa using hmean
  obtain ⟨μ_star, hμ_star, hmax⟩ := exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF s
  have hle_star : measureMGF ν s ≤ measureMGF μ_star s := hmax hν_mem
  have hparam_star :=
    momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two hμ_star
  set σ₀ : ℝ≥0 := ⟨√(Real.log 2), Real.sqrt_nonneg _⟩
  have hparam_coe : momentSubgaussianParam μ_star ≤ (σ₀ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hparam_star
  have hstar_mgf : measureMGF μ_star s ≤ Real.exp (Real.log 2 * s ^ 2 / 2) := by
    have h1 := measureMGF_le_exp_of_momentSubgaussianParam_le hμ_star.1.2 hparam_coe s
    have hσ₀_sq : (σ₀ : ℝ) ^ 2 = Real.log 2 :=
      Real.sq_sqrt (Real.log_pos one_lt_two).le
    rwa [hσ₀_sq] at h1
  have hmgf_eq : mgf Y μ s = measureMGF ν s := by
    rw [measureMGF_def, mgf, mgf, hν_coe]
    simp only [id_eq]
    rw [integral_map (f := fun y : ℝ ↦ Real.exp (s * y)) hY_meas (by fun_prop)]
  rw [hmgf_eq]
  exact hle_star.trans hstar_mgf

/-- **Upper bound of Theorem 1.1**: for every centered real random
variable $X$, $\sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}$ in `ℝ≥0∞`. -/
theorem subgaussianParam_le_sqrt_log_two_mul_eOrliczPsiNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    subgaussianParam X μ ≤ ENNReal.ofReal (√(Real.log 2)) * eOrliczPsiNorm 2 X μ := by
  by_cases htop : eOrliczPsiNorm 2 X μ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.sqrt_pos.mpr (Real.log_pos one_lt_two))).ne']
    exact le_top
  · by_cases hzero : eOrliczPsiNorm 2 X μ = 0
    · rw [hzero, mul_zero]
      have hae0 : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp hzero
      rw [subgaussianParam_congr_ae hae0, subgaussianParam_zero]
    · set K : ℝ := (eOrliczPsiNorm 2 X μ).toReal
      have hK_pos : 0 < K := ENNReal.toReal_pos hzero htop
      have hK_coe : ENNReal.ofReal K = eOrliczPsiNorm 2 X μ := ENNReal.ofReal_toReal htop
      let Y : Ω → ℝ := fun ω ↦ X ω / K
      have hY_eq : Y = fun ω ↦ K⁻¹ * X ω := funext fun ω ↦ div_eq_inv_mul (X ω) K
      have hY_meas : AEStronglyMeasurable Y μ := hY_eq ▸ hX.const_mul K⁻¹
      have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
        simp only [Y]
        rw [integral_div, hmean, zero_div]
      have hY_norm : eOrliczPsiNorm 2 Y μ ≤ 1 := by
        rw [hY_eq, eOrliczPsiNorm_const_mul zero_lt_two, abs_inv, abs_of_pos hK_pos,
          ← hK_coe, ← ENNReal.ofReal_mul (inv_nonneg.mpr hK_pos.le),
          inv_mul_cancel₀ hK_pos.ne', ENNReal.ofReal_one]
      set τ : ℝ≥0 := ⟨√(Real.log 2) * K,
        mul_nonneg (Real.sqrt_nonneg _) hK_pos.le⟩
      have hτ_eq : (τ : ℝ≥0∞) = ENNReal.ofReal (√(Real.log 2)) * eOrliczPsiNorm 2 X μ := by
        rw [← hK_coe, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_coe_nnreal]
        rfl
      rw [← hτ_eq, subgaussianParam_le_iff]
      have hcent : (fun ω ↦ X ω - μ[X]) = X := by
        ext ω; simp [hmean]
      rw [hcent]
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · have hint_exp : Integrable (fun ω ↦ Real.exp ((s * K) * Y ω)) μ := by
          set σY : ℝ≥0 := ⟨√(Real.log 2), Real.sqrt_nonneg _⟩
          have hY_sub : HasSubgaussianMGF Y (σY ^ 2) μ := by
            have hle : subgaussianParam Y μ ≤ (σY : ℝ≥0∞) := by
              rw [subgaussianParam_le_iff]
              have hcentY : (fun ω ↦ Y ω - μ[Y]) = Y := by ext ω; simp [hY_mean]
              rw [hcentY]
              refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
              · have hlintY :
                    ∫⁻ ω, ENNReal.ofReal (Real.exp ((Y ω) ^ 2)) ∂μ ≤ 2 := by
                  have h1 : eOrliczPsiNorm 2 Y μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hY_norm
                  simpa using (eOrliczPsiNorm_two_le_coe_iff_lintegral hY_meas zero_lt_one).mp h1
                have hdom_sq : Integrable (fun ω ↦ Real.exp ((Y ω) ^ 2)) μ :=
                  ⟨(Real.continuous_exp.comp (continuous_pow 2)).comp_aestronglyMeasurable
                      hY_meas,
                    (hasFiniteIntegral_iff_ofReal
                      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr
                      (hlintY.trans_lt ENNReal.ofNat_lt_top)⟩
                have hdom := hdom_sq.const_mul (Real.exp (t ^ 2 / 4))
                refine hdom.mono'
                  ((Real.continuous_exp.comp
                    (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hY_meas)
                  (ae_of_all _ fun ω ↦ ?_)
                rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
                have hsq : 0 ≤ (Y ω - t / 2) ^ 2 := sq_nonneg _
                nlinarith
              · have hσY_sq : (σY : ℝ) ^ 2 = Real.log 2 :=
                  Real.sq_sqrt (Real.log_pos one_lt_two).le
                rw [NNReal.coe_pow, hσY_sq]
                exact mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one hY_meas hY_mean
                  hY_norm t
            have h1 := subgaussianParam_le_iff.mp hle
            have hcentY : (fun ω ↦ Y ω - μ[Y]) = Y := by ext ω; simp [hY_mean]
            rwa [hcentY] at h1
          exact hY_sub.integrable_exp_mul (s * K)
        refine hint_exp.congr (ae_of_all _ fun ω ↦ ?_)
        dsimp only [Y]
        congr 1
        field_simp [hK_pos.ne']
      · have hmgf_eq : mgf X μ s = mgf Y μ (s * K) := by
          simp only [mgf, Y]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          field_simp [hK_pos.ne']
        rw [hmgf_eq]
        refine (mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one hY_meas hY_mean hY_norm
          (s * K)).trans_eq ?_
        congr 1
        have hτ_sq : ((τ : ℝ) ^ 2) = Real.log 2 * K ^ 2 := by
          change (√(Real.log 2) * K) ^ 2 = _
          rw [mul_pow, Real.sq_sqrt (Real.log_pos one_lt_two).le]
        rw [NNReal.coe_pow, hτ_sq]
        ring

end UpperBoundConclusion

/-! ### Section 3: Lower bound $\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X$ -/

section LowerBound

/-- **Intermediate Gaussian-MGF inequality (Section 3)**: for any centered
real random variable $X$ with finite sub-Gaussian parameter $\sigma_X$ and any
$K > \sqrt{2}\,\sigma_X$, $\mathbb{E}[\exp(X^2/K^2)] \le (1 - 2\sigma_X^2/K^2)^{-1/2}$. -/
theorem integral_exp_div_sq_le_one_sub_inv_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hmean : ∫ ω, X ω ∂μ = 0) (hfin : subgaussianParam X μ < ⊤)
    {K : ℝ} (hK : √2 * rsubgaussianParam X μ < K) :
    Integrable (fun ω ↦ Real.exp ((X ω) ^ 2 / K ^ 2)) μ ∧
      ∫ ω, Real.exp ((X ω) ^ 2 / K ^ 2) ∂μ ≤
        (√(1 - 2 * (rsubgaussianParam X μ) ^ 2 / K ^ 2))⁻¹ := by
  have hK_pos : 0 < K :=
    lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg 2) (rsubgaussianParam_nonneg X μ)) hK
  have hsub := hasSubgaussianMGF_sub_integral_of_subgaussianParam_lt_top hfin
  have hcent : (fun ω ↦ X ω - μ[X]) = X := by ext ω; simp [hmean]
  rw [hcent] at hsub
  set σ : ℝ≥0 := (subgaussianParam X μ).toNNReal
  have hσ_coe : (σ : ℝ) = rsubgaussianParam X μ := rfl
  have hlt_sq : 2 * (rsubgaussianParam X μ) ^ 2 < K ^ 2 := by
    have h1 : (√2 * rsubgaussianParam X μ) ^ 2 < K ^ 2 :=
      pow_lt_pow_left₀ hK (mul_nonneg (Real.sqrt_nonneg 2) (rsubgaussianParam_nonneg X μ))
        (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt zero_le_two] at h1
    exact h1
  have ht_cond : 2 * (K ^ 2)⁻¹ * (σ : ℝ) ^ 2 < 1 := by
    rw [hσ_coe]
    have hmul : 2 * (K ^ 2)⁻¹ * (rsubgaussianParam X μ) ^ 2 =
        (2 * (rsubgaussianParam X μ) ^ 2) / K ^ 2 := by ring
    rw [hmul, div_lt_one (sq_pos_of_pos hK_pos)]
    exact hlt_sq
  obtain ⟨hint, hle⟩ :=
    integral_exp_mul_sq_le_of_hasSubgaussianMGF hsub (inv_nonneg.mpr (sq_nonneg K)) ht_cond
  simp_rw [← div_eq_inv_mul] at hint hle
  rw [hσ_coe] at hle
  have harg : 1 - 2 * (K ^ 2)⁻¹ * (rsubgaussianParam X μ) ^ 2 =
      1 - 2 * (rsubgaussianParam X μ) ^ 2 / K ^ 2 := by ring
  rw [harg] at hle
  exact ⟨hint, hle⟩

/-- **Lower bound of Theorem 1.1**: for every centered real random
variable $X$, $\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X$ in `ℝ≥0∞`. -/
theorem sqrt_three_eighths_mul_eOrliczPsiNorm_two_le_subgaussianParam
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hmean : ∫ ω, X ω ∂μ = 0) :
    ENNReal.ofReal (√(3 / 8)) * eOrliczPsiNorm 2 X μ ≤ subgaussianParam X μ := by
  have h := eOrliczPsiNorm_two_sub_integral_le_subgaussianParam X μ
  have hcent : (fun ω ↦ X ω - μ[X]) = X := by ext ω; simp [hmean]
  rw [hcent] at h
  have hprod : ENNReal.ofReal (√(3 / 8)) * ENNReal.ofReal (√(8 / 3)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by norm_num),
      show (3 / 8 : ℝ) * (8 / 3) = 1 by norm_num, Real.sqrt_one, ENNReal.ofReal_one]
  calc ENNReal.ofReal (√(3 / 8)) * eOrliczPsiNorm 2 X μ
      ≤ ENNReal.ofReal (√(3 / 8)) * (ENNReal.ofReal (√(8 / 3)) * subgaussianParam X μ) :=
        mul_le_mul_of_nonneg_left h zero_le
    _ = (ENNReal.ofReal (√(3 / 8)) * ENNReal.ofReal (√(8 / 3))) * subgaussianParam X μ := by
        rw [mul_assoc]
    _ = subgaussianParam X μ := by rw [hprod, one_mul]

end LowerBound

/-! ### Theorem 1.1, Examples 1.2–1.3, and sharpness -/

section MainTheoremAndExamples

/-- **Theorem 1.1 (`\label{the:Main}`, extended `ℝ≥0∞` form)**: for any centered real random
variable $X$,
$$\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}.$$ -/
theorem subgaussianParam_bounds_the_Main {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    ENNReal.ofReal (√(3 / 8)) * eOrliczPsiNorm 2 X μ ≤ subgaussianParam X μ ∧
      subgaussianParam X μ ≤ ENNReal.ofReal (√(Real.log 2)) * eOrliczPsiNorm 2 X μ :=
  ⟨sqrt_three_eighths_mul_eOrliczPsiNorm_two_le_subgaussianParam hmean,
    subgaussianParam_le_sqrt_log_two_mul_eOrliczPsiNorm_two hX hmean⟩

/-- **Theorem 1.1 (`\label{the:Main}`, real-valued `ℝ` form)**: for any centered real random
variable $X$,
$$\sqrt{3/8}\,\|X\|_{\psi_2} \le \sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}.$$ -/
theorem rsubgaussianParam_bounds_the_Main {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmean : ∫ ω, X ω ∂μ = 0) :
    √(3 / 8) * psiOrliczNorm 2 X μ ≤ rsubgaussianParam X μ ∧
      rsubgaussianParam X μ ≤ √(Real.log 2) * psiOrliczNorm 2 X μ := by
  obtain ⟨hlow, hup⟩ := subgaussianParam_bounds_the_Main hX hmean
  by_cases htop : eOrliczPsiNorm 2 X μ = ⊤
  · have hsub_top : subgaussianParam X μ = ⊤ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
        (Real.sqrt_pos.mpr (by norm_num))).ne'] at hlow
      exact top_unique hlow
    simp [psiOrliczNorm_def, rsubgaussianParam_def, htop, hsub_top]
  · have hsub_lt : subgaussianParam X μ < ⊤ :=
      lt_of_le_of_lt hup (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htop))
    refine ⟨?_, ?_⟩
    · have h1 := ENNReal.toReal_mono hsub_lt.ne hlow
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ← psiOrliczNorm_def, ← rsubgaussianParam_def] at h1
    · have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hup
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ← psiOrliczNorm_def, ← rsubgaussianParam_def] at h2

/-- **Example 1.2 (`Paper.tex:260-262`)**: for $X \sim \mathcal{N}(0, 1)$, $\sigma_X = 1$ and
$\|X\|_{\psi_2} = \sqrt{8/3}$, attaining equality in the lower bound of Theorem 1.1. -/
theorem standardGaussian_sharp_lower_bound :
    subgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) = 1 ∧
      rsubgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) = 1 ∧
      eOrliczPsiNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = ENNReal.ofReal (√(8 / 3)) ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) = √(8 / 3) ∧
      √(3 / 8) * psiOrliczNorm 2 (id : ℝ → ℝ) (gaussianReal 0 1) =
        rsubgaussianParam (id : ℝ → ℝ) (gaussianReal 0 1) := by
  refine ⟨?_, ?_, eOrliczPsiNorm_two_id_gaussianReal_zero_one,
    psiOrliczNorm_two_id_gaussianReal_zero_one, ?_⟩
  · simpa using subgaussianParam_id_gaussianReal 0 1
  · simpa using rsubgaussianParam_id_gaussianReal 0 1
  · rw [psiOrliczNorm_two_id_gaussianReal_zero_one, rsubgaussianParam_id_gaussianReal]
    simp only [NNReal.coe_one, Real.sqrt_one]
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num

/-- **Example 1.3 (`Paper.tex:264-266`)**: for a symmetric Rademacher variable
$X \in \{-1, 1\}$ with $\mathbb{P}(X = \pm 1) = 1/2$, $\sigma_X = 1$ and
$\|X\|_{\psi_2} = (\sqrt{\log 2})^{-1}$, attaining equality in the upper bound of Theorem 1.1. -/
theorem rademacher_sharp_upper_bound :
    subgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 ∧
      rsubgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = 1 ∧
      eOrliczPsiNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
        ENNReal.ofReal ((√(Real.log 2))⁻¹) ∧
      psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = (√(Real.log 2))⁻¹ ∧
      rsubgaussianParam (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
        √(Real.log 2) * psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_pos : 0 < √(Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hrad := memOrliczPsi_id_rademacherMeasure zero_lt_two
  have hpsi : psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
      (√(Real.log 2))⁻¹ := by
    rw [hrad.2, Real.sqrt_eq_rpow]
    norm_num
  have hepsi : eOrliczPsiNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure =
      ENNReal.ofReal ((√(Real.log 2))⁻¹) := by
    have hlt : eOrliczPsiNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure < ⊤ :=
      memOrliczPsi_iff_lt_top.mp hrad.1
    rw [← ENNReal.ofReal_toReal hlt.ne, ← psiOrliczNorm_def, hpsi]
  refine ⟨subgaussianParam_id_rademacherMeasure, rsubgaussianParam_id_rademacherMeasure,
    hepsi, hpsi, ?_⟩
  rw [rsubgaussianParam_id_rademacherMeasure, hpsi, mul_inv_cancel₀ hsqrt_pos.ne']

/-- **Sharpness of universal constants in Theorem 1.1**: if
$c_1\,\|X\|_{\psi_2} \le \sigma_X \le c_2\,\|X\|_{\psi_2}$ holds for every centered real random
variable $X$ on every probability space, then $c_1 \le \sqrt{3/8}$ and $\sqrt{\log 2} \le c_2$. -/
theorem sharpness_constants_the_Main {c₁ c₂ : ℝ}
    (huniv : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), AEStronglyMeasurable X μ → Integrable X μ → ∫ ω, X ω ∂μ = 0 →
      c₁ * psiOrliczNorm 2 X μ ≤ rsubgaussianParam X μ ∧
        rsubgaussianParam X μ ≤ c₂ * psiOrliczNorm 2 X μ) :
    c₁ ≤ √(3 / 8) ∧ √(Real.log 2) ≤ c₂ := by
  have hint_g : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    integrable_of_subgaussianParam_lt_top (by
      rw [subgaussianParam_id_gaussianReal]; exact ENNReal.ofReal_lt_top)
  have hint_r : Integrable (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure :=
    integrable_of_subgaussianParam_lt_top (by
      rw [subgaussianParam_id_rademacherMeasure]; exact ENNReal.one_lt_top)
  have hg := huniv ℝ (gaussianReal 0 1) (id : ℝ → ℝ) aestronglyMeasurable_id
    hint_g integral_id_gaussianReal
  have hr := huniv ℝ TauCeti.Probability.rademacherMeasure (id : ℝ → ℝ) aestronglyMeasurable_id
    hint_r (by simp [TauCeti.Probability.integral_id_rademacherMeasure])
  obtain ⟨_, hσg, _, hψg, _⟩ := standardGaussian_sharp_lower_bound
  obtain ⟨_, hσr, _, hψr, _⟩ := rademacher_sharp_upper_bound
  rw [hσg, hψg] at hg
  rw [hσr, hψr] at hr
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_log2 : 0 < √(Real.log 2) := Real.sqrt_pos.mpr hlog2
  refine ⟨?_, ?_⟩
  · have hmul : c₁ * √(8 / 3) ≤ √(3 / 8) * √(8 / 3) := by
      have hprod : √(3 / 8 : ℝ) * √(8 / 3) = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]
        norm_num
      linarith [hg.1]
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr (by norm_num))
  · have hmul : √(Real.log 2) * (√(Real.log 2))⁻¹ ≤ c₂ * (√(Real.log 2))⁻¹ := by
      rw [mul_inv_cancel₀ hsqrt_log2.ne']
      exact hr.2
    exact le_of_mul_le_mul_right hmul (inv_pos.mpr hsqrt_log2)

end MainTheoremAndExamples

end Papers.arxiv_2507_05928
end
