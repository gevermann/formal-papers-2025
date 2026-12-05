module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.AppendixA
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Section 5: Bounds in the Kullback–Leibler Divergence (`arXiv:2505.23541`)

Formalization of Section 5 (`\Cref{sectionKLbounds}`) and Appendix E
(`\Cref{section_KLbounds_proofs}`) of Cvetković–Lie, *Upper and lower bounds for local Lipschitz
stability of Bayesian posteriors* (`arXiv:2505.23541`): the joint-perturbation KL identity, upper
and lower bounds on posterior KL divergence and evidence log-ratios, comparisons with Sprungk's
Theorems 11 and 12, and two-regime misfit-to-posterior and prior-to-posterior bounds using the
quadratic-root envelope inequalities from
`PaperLib.InformationTheory.KullbackLeibler.AbsLogRatio` (`add_sqrt_two_mul_le`,
`piecewise_add_sqrt_two_mul_le`, `add_sqrt_two_mul_le_iff`).

## Main declarations

* Exact KL identity and joint-perturbation bounds
  (`\Cref{proposition_KL_bounds_misfit_and_prior_perturbations}`):
  `klDiv_gibbsPosterior_ne_top_and_eq`, `klDiv_gibbsPosterior_le`,
  `abs_log_gibbsPartition_div_le`, `klDiv_gibbsPosterior_ge`.
* Comparisons with Sprungk's Theorems 11 and 12 (`L816–835`):
  `klDiv_gibbsPosterior_misfit_le_sprungk`, `klDiv_gibbsPosterior_prior_le`,
  `klDiv_gibbsPosterior_prior_le_sprungk`.
* Two-regime misfit-to-posterior and prior-to-posterior bounds (`L838–866`):
  `klDiv_gibbsPosterior_misfit_two_regime`, `klDiv_gibbsPosterior_prior_two_regime`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 5 (`L768–869`) and
  Appendix E (`L1827–1913`).

## Formalization notes

* `L799` wrote `Z_{Φ₁, μ₂} ⊓ Z_{Φ₂, μ₂}` as the denominator of the second term instead of
  `Z_{Φ₁, μ₁} ⊓ Z_{Φ₁, μ₂}` (as in `L1892`).
* `L806` inserted an intermediate upper bound
  `Z₁⁻¹ exp(-‖Φ₁‖_∞) (‖Φ₂ - Φ₁‖₁ + |log(Z₂ / Z₁)| + ‖llr‖₁)` which is not bounded above by
  `klDiv + √(2 * klDiv)` when canceling terms occur; the same replacement propagated into the
  two-regime misfit lower bound (`L855`).
* `L857` requires `0 ≤ᵐ[μ] Φ₁` (or `essInf Φ₁ μ = 0`), omitted in `L853`.
* `L864` omitted the factor `(gibbsPartition μ₁ Φ)⁻¹` multiplying `2 * √2 * (klDiv μ₁ μ₂)^ξ`, and
  `L860` omitted `0 ≤ᵐ[μ₁] Φ`.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section PrivateHelpers

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma integrable_gibbsPosterior_of_nonneg {μ : Measure Θ}
    {Φ : Θ → ℝ} (hpost : IsProbabilityMeasure (gibbsPosterior μ Φ)) (hnn : 0 ≤ᵐ[μ] Φ)
    {f : Θ → ℝ} (hf : Integrable f μ) :
    Integrable f (gibbsPosterior μ Φ) := by
  rw [integrable_gibbsPosterior_iff hpost]
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hpost
  have hd := integrable_gibbsDensity_of_isProbabilityMeasure hpost
  refine (hf.norm.const_mul (gibbsPartition μ Φ)⁻¹).mono'
    (hd.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [gibbsDensity_le_inv_gibbsPartition_of_nonneg hZ hnn] with θ hθ
  rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (gibbsDensity_nonneg μ Φ θ)]
  exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)

private lemma integral_abs_gibbsPosterior_le {μ : Measure Θ}
    {Φ : Θ → ℝ} (hpost : IsProbabilityMeasure (gibbsPosterior μ Φ)) (hnn : 0 ≤ᵐ[μ] Φ)
    {f : Θ → ℝ} (hf : Integrable f μ) :
    ∫ θ, |f θ| ∂(gibbsPosterior μ Φ) ≤ (gibbsPartition μ Φ)⁻¹ * lpNorm f 1 μ := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hpost
  have h_int : Integrable (fun θ ↦ gibbsDensity μ Φ θ • |f θ|) μ :=
    (integrable_gibbsPosterior_iff hpost _).mp
      (integrable_gibbsPosterior_of_nonneg hpost hnn hf.abs)
  rw [integral_gibbsPosterior_eq hpost, lpNorm_one_eq_integral_abs hf, ← integral_const_mul]
  refine integral_mono_ae h_int (hf.abs.const_mul _) ?_
  filter_upwards [gibbsDensity_le_inv_gibbsPartition_of_nonneg hZ hnn] with θ hθ
  rw [smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hθ (abs_nonneg _)

private lemma isProbabilityMeasure_gibbsPosterior_of_memLp_top {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ : Θ → ℝ} (hΦ : MemLp Φ ∞ μ) :
    IsProbabilityMeasure (gibbsPosterior μ Φ) := by
  refine isProbabilityMeasure_gibbsPosterior ?_
  have hbdd : ∀ᵐ θ ∂μ, -lpNorm Φ ∞ μ ≤ Φ θ := by
    filter_upwards [ae_le_lpNorm_exponent_top hΦ] with θ hθ
    rw [Real.norm_eq_abs] at hθ
    exact (abs_le.mp hθ).1
  simpa [weightedGibbsLikelihood_def] using
    integrable_weightedGibbsLikelihood (integrable_const (1 : ℝ)) hΦ.aestronglyMeasurable hbdd

private lemma isProbabilityMeasure_gibbsPosterior_of_nonneg_of_sub_integrable {μ : Measure Θ}
    [IsProbabilityMeasure μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂)) (hnn₁ : 0 ≤ᵐ[μ] Φ₁)
    (hdiff : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ) :
    IsProbabilityMeasure (gibbsPosterior μ Φ₁) := by
  refine isProbabilityMeasure_gibbsPosterior ?_
  have hmeas : AEStronglyMeasurable Φ₁ μ := by
    have heq : Φ₁ = fun θ ↦ (Φ₁ θ - Φ₂ θ) + Φ₂ θ := by ext θ; ring
    rw [heq]
    exact hdiff.aestronglyMeasurable.add
      (aestronglyMeasurable_of_isProbabilityMeasure_gibbsPosterior hpost₂)
  simpa [weightedGibbsLikelihood_def] using
    integrable_weightedGibbsLikelihood (integrable_const (1 : ℝ)) hmeas hnn₁

private lemma abs_gibbsPartition_prior_sub_le_sqrt_kl {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| ≤ √(2 * (klDiv μ₁ μ₂).toReal) := by
  obtain ⟨hμ₁₂, _⟩ := klDiv_ne_top_iff.mp hkl
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hpost₁
  have hL₂ := integrable_exp_neg_of_isProbabilityMeasure hpost₂
  have hp := abs_gibbsPartition_sub_le_integral_exp_neg_mul_abs_rnDeriv_sub
    hμ₁₂ Measure.AbsolutelyContinuous.rfl hL₁ hL₂
  have htv_int : Integrable (fun θ ↦ |(μ₂.rnDeriv μ₂ θ).toReal - (μ₁.rnDeriv μ₂ θ).toReal|) μ₂ :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
  have hexp_int : Integrable (fun θ ↦ Real.exp (-Φ θ) *
      |(μ₂.rnDeriv μ₂ θ).toReal - (μ₁.rnDeriv μ₂ θ).toReal|) μ₂ := by
    refine htv_int.mono' (hL₂.aestronglyMeasurable.mul htv_int.aestronglyMeasurable) ?_
    filter_upwards [hnn₂] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
  have htv_eq : tvDist μ₁ μ₂ =
      ∫ θ, |(μ₂.rnDeriv μ₂ θ).toReal - (μ₁.rnDeriv μ₂ θ).toReal| ∂μ₂ := by
    have h := half_tvDist_eq_integral_abs_sub_rnDeriv hμ₁₂ Measure.AbsolutelyContinuous.rfl
    have h1 : tvDist μ₁ μ₂ =
        ∫ θ, |(μ₁.rnDeriv μ₂ θ).toReal - (μ₂.rnDeriv μ₂ θ).toReal| ∂μ₂ := by linarith
    rw [h1]; congr 1; ext θ; exact abs_sub_comm _ _
  have hle_tv : ∫ θ, Real.exp (-Φ θ) *
      |(μ₂.rnDeriv μ₂ θ).toReal - (μ₁.rnDeriv μ₂ θ).toReal| ∂μ₂ ≤ tvDist μ₁ μ₂ := by
    rw [htv_eq]
    refine integral_mono_ae hexp_int htv_int ?_
    filter_upwards [hnn₂] with θ hθ
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
  exact hp.trans (hle_tv.trans (tvDist_le_sqrt_two_mul_toReal_klDiv hkl))

end PrivateHelpers

/-! ### Exact KL identity and joint-perturbation bounds -/

section JointKLBounds

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Exact KL divergence identity between Gibbs posteriors under joint misfit and prior
perturbations. -/
theorem klDiv_gibbsPosterior_ne_top_and_eq {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ₁ Φ₂ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ₁) (hΦ₁_int : Integrable Φ₁ μ₁) (hΦ₂_int : Integrable Φ₂ μ₁) :
    klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) ≠ ∞ ∧
      (klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂)).toReal =
        ∫ θ, (Φ₂ θ - Φ₁ θ) ∂(gibbsPosterior μ₁ Φ₁) +
          Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) +
          ∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ₁) := by
  obtain ⟨hμ₁₂, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  have hac := gibbsPosterior_ac_gibbsPosterior (Φ₁ := Φ₁) hμ₁₂ hpost₂
  have hchain := llr_gibbsPosterior_gibbsPosterior hμ₁₂ hpost₁ hpost₂
  have hp_diff : Integrable (fun θ ↦ Φ₂ θ - Φ₁ θ) (gibbsPosterior μ₁ Φ₁) :=
    integrable_gibbsPosterior_of_nonneg hpost₁ hnn₁ (hΦ₂_int.sub hΦ₁_int)
  have hp_llr : Integrable (llr μ₁ μ₂) (gibbsPosterior μ₁ Φ₁) :=
    integrable_gibbsPosterior_of_nonneg hpost₁ hnn₁ hllr_int
  have h_rhs_eq : (fun θ ↦ -Φ₁ θ - Real.log (gibbsPartition μ₁ Φ₁) + llr μ₁ μ₂ θ + Φ₂ θ +
        Real.log (gibbsPartition μ₂ Φ₂)) =
      fun θ ↦ (Φ₂ θ - Φ₁ θ) + Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) +
        llr μ₁ μ₂ θ := by
    ext θ; rw [Real.log_div hZ₂.ne' hZ₁.ne']; ring
  have hp_sum : Integrable (fun θ ↦ (Φ₂ θ - Φ₁ θ) +
      Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)) (gibbsPosterior μ₁ Φ₁) :=
    hp_diff.add (integrable_const _)
  have hp_rhs : Integrable (fun θ ↦ (Φ₂ θ - Φ₁ θ) +
      Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) + llr μ₁ μ₂ θ)
      (gibbsPosterior μ₁ Φ₁) :=
    hp_sum.add hp_llr
  have hllr_post : Integrable (llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂))
      (gibbsPosterior μ₁ Φ₁) :=
    hp_rhs.congr (by simpa only [h_rhs_eq] using hchain.symm)
  have hfin : klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) ≠ ∞ :=
    klDiv_ne_top_iff.mpr ⟨hac, hllr_post⟩
  refine ⟨hfin, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hchain, h_rhs_eq,
    integral_add hp_sum hp_llr, integral_add hp_diff (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- Joint-perturbation KL upper bound in terms of `‖Φ₂ - Φ₁‖₁`, `|log (Z₂ / Z₁)|`, and
`klDiv μ₁ μ₂ + √(2 * klDiv μ₁ μ₂)`. -/
theorem klDiv_gibbsPosterior_le {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ₁ Φ₂ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ₁) (hΦ₁_int : Integrable Φ₁ μ₁) (hΦ₂_int : Integrable Φ₂ μ₁) :
    klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) ≠ ∞ ∧
      (klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂)).toReal ≤
        (gibbsPartition μ₁ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ₁ +
          |Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)| +
          (gibbsPartition μ₁ Φ₁)⁻¹ *
            ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) := by
  obtain ⟨hfin, heq⟩ := klDiv_gibbsPosterior_ne_top_and_eq hkl hpost₁ hpost₂ hnn₁ hΦ₁_int hΦ₂_int
  refine ⟨hfin, ?_⟩
  obtain ⟨_, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have h1 : ∫ θ, (Φ₂ θ - Φ₁ θ) ∂(gibbsPosterior μ₁ Φ₁) ≤
      (gibbsPartition μ₁ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ₁ :=
    (le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (integral_abs_gibbsPosterior_le hpost₁ hnn₁ (hΦ₂_int.sub hΦ₁_int)))
  have h2 : Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) ≤
      |Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)| := le_abs_self _
  have h3 : ∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ₁) ≤
      (gibbsPartition μ₁ Φ₁)⁻¹ * ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) := by
    have ha := integral_abs_gibbsPosterior_le hpost₁ hnn₁ hllr_int
    rw [lpNorm_one_eq_integral_abs hllr_int] at ha
    exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans (ha.trans
      (mul_le_mul_of_nonneg_left (integral_abs_llr_le_toReal_klDiv_add_sqrt hkl)
        (inv_nonneg.mpr hZ₁.le))))
  linarith

/-- Joint-perturbation log-evidence ratio bound with repaired denominator `Z_{Φ₁, μ₁} ⊓ Z_{Φ₁, μ₂}`
on the prior-perturbation term. -/
theorem abs_log_gibbsPartition_div_le {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ₁ Φ₂ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂))
    (hdiff₂ : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ₂)
    (hnn₁₂ : 0 ≤ᵐ[μ₂] Φ₁) (hnn₂₂ : 0 ≤ᵐ[μ₂] Φ₂) :
    |Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)| ≤
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ₂ / (gibbsPartition μ₂ Φ₁ ⊓ gibbsPartition μ₂ Φ₂) +
        √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ₁ ⊓ gibbsPartition μ₂ Φ₁) := by
  have hpost₁₂ :=
    isProbabilityMeasure_gibbsPosterior_of_nonneg_of_sub_integrable hpost₂ hnn₁₂ hdiff₂
  have hZ₁₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  have hZ₁₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁₂
  have hL₂₂ := integrable_exp_neg_of_isProbabilityMeasure hpost₂
  have hL₁₂ := integrable_exp_neg_of_isProbabilityMeasure hpost₁₂
  have hsplit : Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) =
      Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₂ Φ₁) +
        Real.log (gibbsPartition μ₂ Φ₁ / gibbsPartition μ₁ Φ₁) := by
    rw [Real.log_div hZ₂₂.ne' hZ₁₁.ne', Real.log_div hZ₂₂.ne' hZ₁₂.ne',
      Real.log_div hZ₁₂.ne' hZ₁₁.ne']; ring
  have hterm1 : |Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₂ Φ₁)| ≤
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ₂ / (gibbsPartition μ₂ Φ₁ ⊓ gibbsPartition μ₂ Φ₂) := by
    have hlog := (abs_log_sub_log_ge_and_le hZ₁₂ hZ₂₂).2
    rw [← Real.log_div hZ₂₂.ne' hZ₁₂.ne'] at hlog
    have hpart : |gibbsPartition μ₂ Φ₁ - gibbsPartition μ₂ Φ₂| ≤
        lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ₂ := by
      refine (abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub hL₁₂ hL₂₂).trans ?_
      rw [lpNorm_one_eq_integral_abs hdiff₂]
      refine integral_mono_ae ((hL₁₂.sub hL₂₂).abs) hdiff₂.abs ?_
      filter_upwards [hnn₁₂, hnn₂₂] with θ hθ₁ hθ₂
      have hexp := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ₁ θ) (Φ₂ θ)).2
      have hmax : Real.exp (-Φ₁ θ) ⊔ Real.exp (-Φ₂ θ) ≤ 1 :=
        max_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ₁))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ₂))
      exact hexp.trans (mul_le_of_le_one_left (abs_nonneg _) hmax)
    refine hlog.trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hpart (le_min hZ₁₂.le hZ₂₂.le)
  have hterm2 : |Real.log (gibbsPartition μ₂ Φ₁ / gibbsPartition μ₁ Φ₁)| ≤
      √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ₁ ⊓ gibbsPartition μ₂ Φ₁) := by
    have hlog := (abs_log_sub_log_ge_and_le hZ₁₁ hZ₁₂).2
    rw [← Real.log_div hZ₁₂.ne' hZ₁₁.ne', abs_sub_comm (gibbsPartition μ₁ Φ₁)] at hlog
    have hpart := abs_gibbsPartition_prior_sub_le_sqrt_kl hkl hpost₁ hpost₁₂ hnn₁₂
    refine hlog.trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hpart (le_min hZ₁₁.le hZ₁₂.le)
  exact (hsplit ▸ abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Joint-perturbation KL lower bound (`klDiv + √(2 * klDiv)` form) for `L^∞` misfits. -/
theorem klDiv_gibbsPosterior_ge {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ₁ Φ₂ : Θ → ℝ}
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ₁))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ₂))
    (hkl_post : klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) ≠ ∞)
    (hkl : klDiv μ₁ μ₂ ≠ ∞) (hΦ₁_inf : MemLp Φ₁ ∞ μ₁) (hΦ₂_int : Integrable Φ₂ μ₁) :
    Real.exp (-lpNorm Φ₁ ∞ μ₁) / gibbsPartition μ₁ Φ₁ *
        |∫ θ, (Φ₂ θ - Φ₁ θ) ∂μ₁ + Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) +
          (klDiv μ₁ μ₂).toReal| ≤
      (klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂)).toReal +
        √(2 * (klDiv (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂)).toReal) := by
  obtain ⟨hμ₁₂, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  have hΦ₁_int : Integrable Φ₁ μ₁ := hΦ₁_inf.integrable le_top
  have hchain := llr_gibbsPosterior_gibbsPosterior hμ₁₂ hpost₁ hpost₂
  have hchain_μ₁ := (prior_ac_gibbsPosterior hpost₁).ae_le hchain
  let f : Θ → ℝ := fun θ ↦
    -Φ₁ θ - Real.log (gibbsPartition μ₁ Φ₁) + llr μ₁ μ₂ θ + Φ₂ θ +
      Real.log (gibbsPartition μ₂ Φ₂)
  have hf_int : Integrable f μ₁ :=
    ((((hΦ₁_int.neg.sub (integrable_const _)).add hllr_int).add hΦ₂_int).add
      (integrable_const _))
  have hpost_abs_int : Integrable (fun θ ↦ gibbsDensity μ₁ Φ₁ θ *
      |llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) θ|) μ₁ := by
    have h1 := (integrable_abs_llr_iff_klDiv_ne_top (klDiv_ne_top_iff.mp hkl_post).1).mpr hkl_post
    simpa [smul_eq_mul] using (integrable_gibbsPosterior_iff hpost₁ _).mp h1
  have h_mean_eq : ∫ θ, f θ ∂μ₁ =
      ∫ θ, (Φ₂ θ - Φ₁ θ) ∂μ₁ + Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) +
        (klDiv μ₁ μ₂).toReal := by
    have hsplit : f = fun θ ↦ (Φ₂ θ - Φ₁ θ) +
        Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁) + llr μ₁ μ₂ θ := by
      ext θ; dsimp [f]; rw [Real.log_div hZ₂.ne' hZ₁.ne']; ring
    have hdiff1 : Integrable (fun θ ↦ Φ₂ θ - Φ₁ θ) μ₁ := hΦ₂_int.sub hΦ₁_int
    have hsum1 : Integrable (fun θ ↦ (Φ₂ θ - Φ₁ θ) +
        Real.log (gibbsPartition μ₂ Φ₂ / gibbsPartition μ₁ Φ₁)) μ₁ :=
      hdiff1.add (integrable_const _)
    rw [hsplit, integral_add hsum1 hllr_int,
      integral_add hdiff1 (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, ← toReal_klDiv_of_measure_eq hμ₁₂ (by simp)]
  have hlo1 : Real.exp (-lpNorm Φ₁ ∞ μ₁) / gibbsPartition μ₁ Φ₁ * |∫ θ, f θ ∂μ₁| ≤
      Real.exp (-lpNorm Φ₁ ∞ μ₁) / gibbsPartition μ₁ Φ₁ * ∫ θ, |f θ| ∂μ₁ :=
    mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
  have hlo2 : Real.exp (-lpNorm Φ₁ ∞ μ₁) / gibbsPartition μ₁ Φ₁ * ∫ θ, |f θ| ∂μ₁ ≤
      ∫ θ, |llr (gibbsPosterior μ₁ Φ₁) (gibbsPosterior μ₂ Φ₂) θ| ∂(gibbsPosterior μ₁ Φ₁) := by
    rw [integral_gibbsPosterior_eq hpost₁, ← integral_const_mul]
    refine integral_mono_ae (hf_int.abs.const_mul _) hpost_abs_int ?_
    filter_upwards [gibbsDensity_mem_bounds_of_memLp_top hZ₁ hΦ₁_inf, hchain_μ₁] with θ hbd hc
    rw [smul_eq_mul, hc]
    exact mul_le_mul_of_nonneg_right hbd.1 (abs_nonneg _)
  rw [← h_mean_eq]
  exact (hlo1.trans hlo2).trans (integral_abs_llr_le_toReal_klDiv_add_sqrt hkl_post)

end JointKLBounds

/-! ### Comparisons with Sprungk's Theorems 11 and 12 -/

section SprungkComparisons

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Misfit-only KL upper bound, strictly tighter than Sprungk's misfit-perturbation bound. -/
theorem klDiv_gibbsPosterior_misfit_le_sprungk {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) (hnn₂ : 0 ≤ᵐ[μ] Φ₂)
    (hΦ₁_int : Integrable Φ₁ μ) (hΦ₂_int : Integrable Φ₂ μ) :
    klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≠ ∞ ∧
      (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal ≤
        lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / gibbsPartition μ Φ₁ +
          lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) ∧
      lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / gibbsPartition μ Φ₁ +
          lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) ≤
        2 / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) *
          lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  have hkl_fin : klDiv μ μ ≠ ∞ := by simp
  obtain ⟨hfin, hup⟩ := klDiv_gibbsPosterior_le hkl_fin hpost₁ hpost₂ hnn₁ hΦ₁_int hΦ₂_int
  have hlog := abs_log_gibbsPartition_div_le hkl_fin hpost₁ hpost₂ (hΦ₁_int.sub hΦ₂_int) hnn₁ hnn₂
  simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero, add_zero,
    zero_div] at hup hlog
  have hd12 : Integrable (fun θ ↦ Φ₁ θ - Φ₂ θ) μ := hΦ₁_int.sub hΦ₂_int
  have hd21 : Integrable (fun θ ↦ Φ₂ θ - Φ₁ θ) μ := hΦ₂_int.sub hΦ₁_int
  have hnorm_symm :
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) 1 μ = lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ := by
    rw [lpNorm_one_eq_integral_abs hd12, lpNorm_one_eq_integral_abs hd21]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ abs_sub_comm _ _)
  rw [hnorm_symm] at hlog
  refine ⟨hfin, ?_, ?_⟩
  · calc (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal
        ≤ (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ +
            |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)| := hup
      _ ≤ lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / gibbsPartition μ Φ₁ +
            lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) := by
          rw [inv_mul_eq_div]; exact add_le_add le_rfl hlog
  · have hle : lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / gibbsPartition μ Φ₁ ≤
        lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) :=
      div_le_div_of_nonneg_left lpNorm_nonneg (lt_min hZ₁ hZ₂) (min_le_left _ _)
    linarith [show 2 * (lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ /
        (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂)) =
        2 / (gibbsPartition μ Φ₁ ⊓ gibbsPartition μ Φ₂) *
          lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ from by ring]

/-- Prior-only KL upper bound requiring only `klDiv μ₁ μ₂ ≠ ∞` (in particular `μ₁ ≪ μ₂`). -/
theorem klDiv_gibbsPosterior_prior_le {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ) :
    klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≠ ∞ ∧
      (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
        ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ +
          √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) := by
  obtain ⟨hμ₁₂, hllr_int⟩ := klDiv_ne_top_iff.mp hkl
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  have hac := gibbsPosterior_ac_gibbsPosterior (Φ₁ := Φ) hμ₁₂ hpost₂
  have hchain := llr_gibbsPosterior_gibbsPosterior (Φ₁ := Φ) (Φ₂ := Φ) hμ₁₂ hpost₁ hpost₂
  have hp_llr : Integrable (llr μ₁ μ₂) (gibbsPosterior μ₁ Φ) :=
    integrable_gibbsPosterior_of_nonneg hpost₁ hnn₁ hllr_int
  have h_rhs_eq : (fun θ ↦ -Φ θ - Real.log (gibbsPartition μ₁ Φ) + llr μ₁ μ₂ θ + Φ θ +
        Real.log (gibbsPartition μ₂ Φ)) =
      fun θ ↦ Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) + llr μ₁ μ₂ θ := by
    ext θ; rw [Real.log_div hZ₂.ne' hZ₁.ne']; ring
  have hsum_int : Integrable (fun θ ↦
      Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) + llr μ₁ μ₂ θ)
      (gibbsPosterior μ₁ Φ) :=
    (integrable_const _).add hp_llr
  have hllr_post : Integrable (llr (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ))
      (gibbsPosterior μ₁ Φ) :=
    hsum_int.congr (by simpa only [h_rhs_eq] using hchain.symm)
  have hfin : klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≠ ∞ :=
    klDiv_ne_top_iff.mpr ⟨hac, hllr_post⟩
  refine ⟨hfin, ?_⟩
  have heq : (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal =
      Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) +
        ∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ) := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hchain, h_rhs_eq,
      integral_add (integrable_const _) hp_llr, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hlog : |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| ≤
      √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) := by
    have h1 := (abs_log_sub_log_ge_and_le hZ₁ hZ₂).2
    rw [← Real.log_div hZ₂.ne' hZ₁.ne', abs_sub_comm (gibbsPartition μ₁ Φ)] at h1
    have h2 := abs_gibbsPartition_prior_sub_le_sqrt_kl hkl hpost₁ hpost₂ hnn₂
    rw [one_div_mul_eq_div] at h1
    exact h1.trans (div_le_div_of_nonneg_right h2 (le_min hZ₁.le hZ₂.le))
  have h3 : ∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ) ≤
      ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ := by
    have ha := integral_abs_gibbsPosterior_le hpost₁ hnn₁ hllr_int
    rw [lpNorm_one_eq_integral_abs hllr_int] at ha
    calc ∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ)
        ≤ |∫ θ, llr μ₁ μ₂ θ ∂(gibbsPosterior μ₁ Φ)| := le_abs_self _
      _ ≤ ∫ θ, |llr μ₁ μ₂ θ| ∂(gibbsPosterior μ₁ Φ) := abs_integral_le_integral_abs
      _ ≤ (gibbsPartition μ₁ Φ)⁻¹ * ∫ θ, |llr μ₁ μ₂ θ| ∂μ₁ := ha
      _ ≤ (gibbsPartition μ₁ Φ)⁻¹ * ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) :=
          mul_le_mul_of_nonneg_left (integral_abs_llr_le_toReal_klDiv_add_sqrt hkl)
            (inv_nonneg.mpr hZ₁.le)
      _ = ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ := by
          rw [inv_mul_eq_div]
  linarith [le_abs_self (Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ))]

/-- Under `2 * √(2 * (klDiv μ₁ μ₂).toReal) ≤ (klDiv μ₂ μ₁).toReal` (with `klDiv μ₂ μ₁ ≠ ∞`),
the prior-only KL bound implies and is at least as tight as Sprungk's symmetric KL prior
stability bound. -/
theorem klDiv_gibbsPosterior_prior_le_sprungk {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞) (hkl₂₁ : klDiv μ₂ μ₁ ≠ ∞)
    (hpost₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hpost₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ))
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) (hnn₂ : 0 ≤ᵐ[μ₂] Φ)
    (hcmp : 2 * √(2 * (klDiv μ₁ μ₂).toReal) ≤ (klDiv μ₂ μ₁).toReal) :
    klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≠ ∞ ∧
      (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal ≤
        ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ +
          √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) ∧
      ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ +
          √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) ≤
        (klDiv μ₁ μ₂ + klDiv μ₂ μ₁).toReal /
          (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hpost₂
  obtain ⟨hfin, hup⟩ := klDiv_gibbsPosterior_prior_le hkl hpost₁ hpost₂ hnn₁ hnn₂
  refine ⟨hfin, hup, ?_⟩
  have h1 : ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ ≤
      ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) /
        (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) :=
    div_le_div_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
      (lt_min hZ₁ hZ₂) (min_le_left _ _)
  rw [ENNReal.toReal_add hkl hkl₂₁]
  calc ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) / gibbsPartition μ₁ Φ +
        √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ)
      ≤ ((klDiv μ₁ μ₂).toReal + 2 * √(2 * (klDiv μ₁ μ₂).toReal)) /
          (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) := by linarith [show
            ((klDiv μ₁ μ₂).toReal + √(2 * (klDiv μ₁ μ₂).toReal)) /
              (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) +
            √(2 * (klDiv μ₁ μ₂).toReal) / (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) =
            ((klDiv μ₁ μ₂).toReal + 2 * √(2 * (klDiv μ₁ μ₂).toReal)) /
              (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) from by ring]
    _ ≤ ((klDiv μ₁ μ₂).toReal + (klDiv μ₂ μ₁).toReal) /
          (gibbsPartition μ₁ Φ ⊓ gibbsPartition μ₂ Φ) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl hcmp) (le_min hZ₁.le hZ₂.le)

end SprungkComparisons

/-! ### Two-regime posterior KL bounds -/

section TwoRegimeBounds

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Two-regime misfit-to-posterior KL sandwich for bounded misfits. -/
theorem klDiv_gibbsPosterior_misfit_two_regime {μ : Measure Θ} [IsProbabilityMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hΦ₁_inf : MemLp Φ₁ ∞ μ) (hΦ₂_inf : MemLp Φ₂ ∞ μ)
    (hnn₁ : 0 ≤ᵐ[μ] Φ₁) :
    let d := (klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂)).toReal
    let γ : ℝ := if d < 2 then 2 else 1
    klDiv (gibbsPosterior μ Φ₁) (gibbsPosterior μ Φ₂) ≠ ∞ ∧
      (1 / 8 : ℝ) * (Real.exp (-lpNorm Φ₁ ∞ μ) / gibbsPartition μ Φ₁ *
          |∫ θ, (Φ₂ θ - Φ₁ θ) ∂μ + Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)|) ^ γ ≤
        d ∧
      d ≤ (gibbsPartition μ Φ₁)⁻¹ * lpNorm (fun θ ↦ Φ₂ θ - Φ₁ θ) 1 μ +
        |Real.log (gibbsPartition μ Φ₂ / gibbsPartition μ Φ₁)| := by
  intro d γ
  have hpost₁ := isProbabilityMeasure_gibbsPosterior_of_memLp_top hΦ₁_inf
  have hpost₂ := isProbabilityMeasure_gibbsPosterior_of_memLp_top hΦ₂_inf
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  have hΦ₁_int : Integrable Φ₁ μ := hΦ₁_inf.integrable le_top
  have hΦ₂_int : Integrable Φ₂ μ := hΦ₂_inf.integrable le_top
  have hkl_fin : klDiv μ μ ≠ ∞ := by simp
  obtain ⟨hfin, hup⟩ := klDiv_gibbsPosterior_le hkl_fin hpost₁ hpost₂ hnn₁ hΦ₁_int hΦ₂_int
  simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero, add_zero] at hup
  have hge := klDiv_gibbsPosterior_ge hpost₁ hpost₂ hfin hkl_fin hΦ₁_inf hΦ₂_int
  simp only [klDiv_self, ENNReal.toReal_zero, add_zero] at hge
  have hlo := eighth_mul_rpow_le_of_le_add_sqrt_two_mul ENNReal.toReal_nonneg
    (by have := hZ₁.le; positivity) hge
  exact ⟨hfin, hlo, hup⟩

/-- Two-regime prior-to-posterior KL sandwich for bounded misfits. -/
theorem klDiv_gibbsPosterior_prior_two_regime {μ₁ μ₂ : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hkl : klDiv μ₁ μ₂ ≠ ∞) (hΦ₁_inf : MemLp Φ ∞ μ₁) (hΦ₂_inf : MemLp Φ ∞ μ₂)
    (hnn₁ : 0 ≤ᵐ[μ₁] Φ) :
    let d := (klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ)).toReal
    let γ : ℝ := if d < 2 then 2 else 1
    let ξ : ℝ := if 2 ≤ (klDiv μ₁ μ₂).toReal then 1 else 1 / 2
    klDiv (gibbsPosterior μ₁ Φ) (gibbsPosterior μ₂ Φ) ≠ ∞ ∧
      (1 / 8 : ℝ) * (Real.exp (-lpNorm Φ ∞ μ₁) / gibbsPartition μ₁ Φ *
          |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ) + (klDiv μ₁ μ₂).toReal|) ^ γ ≤
        d ∧
      d ≤ |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| +
        (gibbsPartition μ₁ Φ)⁻¹ * (2 * √2 * (klDiv μ₁ μ₂).toReal ^ ξ) := by
  intro d γ ξ
  have hpost₁ := isProbabilityMeasure_gibbsPosterior_of_memLp_top hΦ₁_inf
  have hpost₂ := isProbabilityMeasure_gibbsPosterior_of_memLp_top hΦ₂_inf
  have hΦ₁_int : Integrable Φ μ₁ := hΦ₁_inf.integrable le_top
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hpost₁
  obtain ⟨hfin, hup⟩ := klDiv_gibbsPosterior_le hkl hpost₁ hpost₂ hnn₁ hΦ₁_int hΦ₁_int
  simp only [sub_self, lpNorm_fun_zero, mul_zero, zero_add] at hup
  have hge := klDiv_gibbsPosterior_ge hpost₁ hpost₂ hfin hkl hΦ₁_inf hΦ₁_int
  simp only [sub_self, integral_zero, zero_add] at hge
  have hlo := eighth_mul_rpow_le_of_le_add_sqrt_two_mul ENNReal.toReal_nonneg
    (by have := hZ₁.le; positivity) hge
  have henv := add_sqrt_two_mul_le_two_mul_sqrt_two_mul_rpow
    (ENNReal.toReal_nonneg (a := klDiv μ₁ μ₂))
  have hξ_eq : (if (klDiv μ₁ μ₂).toReal < 2 then (2⁻¹ : ℝ) else 1) = ξ := by
    dsimp [ξ]; split_ifs with h1 h2 <;> norm_num at * <;> linarith
  rw [hξ_eq] at henv
  have hup' : d ≤ |Real.log (gibbsPartition μ₂ Φ / gibbsPartition μ₁ Φ)| +
      (gibbsPartition μ₁ Φ)⁻¹ * (2 * √2 * (klDiv μ₁ μ₂).toReal ^ ξ) :=
    hup.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left henv (inv_nonneg.mpr hZ₁.le)))
  exact ⟨hfin, hlo, hup'⟩

end TwoRegimeBounds

end Papers.arxiv_2505_23541
