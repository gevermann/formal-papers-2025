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

public import Papers.arxiv_2505_23541.Preliminaries
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Appendix A: Preliminary Measure-Theoretic Results (`arXiv:2505.23541`)

Essential supremum/infimum monotonicity and subadditivity lemmas, pointwise local Lipschitz bounds
for roots of Gibbs densities, monotonicity and strict-triangle characterizations for Gibbs
partition functions, total variation Radon–Nikodym set-integral representations, and Lipschitz
bounds for unnormalised likelihoods.

## Main declarations

* Essential supremum/infimum monotonicity, convex combinations, `L^∞` additivity, and sum bounds:
  `essSup_le_of_ac`, `le_essInf_of_ac`, `essSup_add_measure_eq`, `essInf_add_measure_eq`,
  `lpNorm_top_add_measure_eq`, `essSup_add_le`, `le_essInf_add`.
* Pointwise `1/p`-root Gibbs density comparison:
  `ae_abs_rpow_gibbsDensity_sub_le`, `ae_abs_rpow_gibbsDensity_sub_ge`.
* Monotonicity and `L¹`/evidence triangle characterizations for Gibbs partition functions:
  `gibbsPartition_antitone_ae`, `gibbsPartition_strictAnti_ae`,
  `abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub`, `abs_gibbsPartition_sub_lt_integral_iff`,
  `half_integral_abs_exp_neg_sub_sub_abs_gibbsPartition_eq`.
* Total variation one-sided set-integral representation and prior-perturbation evidence bounds:
  `half_tvDist_eq_setIntegral_rnDeriv_lt`, `tvDist_pos_iff_measure_rnDeriv_lt`,
  `abs_gibbsPartition_sub_le_integral_exp_neg_mul_abs_rnDeriv_sub`,
  `abs_gibbsPartition_sub_lt_integral_exp_neg_iff`.
* Lipschitz constant sandwich for `exp (-Φ)` and `Φ`:
  `lipOnNorm_exp_neg_sandwich`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Appendix A (`L1133–1334`),
  `\Cref{lemma_esssup_essinf_different_measures_different_functions}`,
  `\Cref{lemma_preliminary_bounds_on_pth_root_likelihoods}`,
  `\Cref{lemma_L1norm_difference_of_unnormalised_likelihoods_minus_abs_diff_`
  `normalisation_constants_misfit_perturbation}`,
  `\Cref{lemma_L1norm_difference_of_unnormalised_likelihoods_minus_abs_diff_`
  `normalisation_constants_prior_perturbation}`,
  and `\Cref{lemma_local_Lipschitz_continuity_unnormalised_likelihoods}`.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section AppendixA

variable {Θ : Type*} [MeasurableSpace Θ]

private lemma ae_isCoboundedUnder_le {μ : Measure Θ} (hμ : μ ≠ 0) (f : Θ → ℝ) :
    IsCoboundedUnder (· ≤ ·) (ae μ) f := by
  by_contra h
  simp only [IsCoboundedUnder, IsCobounded, eventually_map, not_exists, not_forall, not_le] at h
  have hall : ∀ n : ℤ, ∀ᵐ θ ∂μ, f θ ≤ (n : ℝ) := fun n ↦ by
    obtain ⟨a, ha, han⟩ := h (n : ℝ)
    exact ha.mono fun θ hθ ↦ hθ.trans han.le
  have hfalse : ∀ᵐ θ ∂μ, False := (ae_all_iff.mpr hall).mono fun θ hθ ↦ by
    obtain ⟨n, hn⟩ := exists_int_lt (f θ)
    exact (hθ n).not_gt hn
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  exact hfalse.exists.choose_spec

private lemma ae_isCoboundedUnder_ge {μ : Measure Θ} (hμ : μ ≠ 0) (f : Θ → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  by_contra h
  simp only [IsCoboundedUnder, IsCobounded, eventually_map, not_exists, not_forall, not_le] at h
  have hall : ∀ n : ℤ, ∀ᵐ θ ∂μ, (n : ℝ) ≤ f θ := fun n ↦ by
    obtain ⟨a, ha, hna⟩ := h (n : ℝ)
    exact ha.mono fun θ hθ ↦ hna.le.trans hθ
  have hfalse : ∀ᵐ θ ∂μ, False := (ae_all_iff.mpr hall).mono fun θ hθ ↦ by
    obtain ⟨n, hn⟩ := exists_int_gt (f θ)
    exact (hθ n).not_gt hn
  have : (ae μ).NeBot := ae_neBot.mpr hμ
  exact hfalse.exists.choose_spec

/-- If `μ ≪ ν`, `μ ≠ 0`, and `f : Θ → ℝ` is `ν`-a.e. bounded above, then
`essSup f μ ≤ essSup f ν`. -/
theorem essSup_le_of_ac {μ ν : Measure Θ} [NeZero μ] {f : Θ → ℝ} (hμν : μ ≪ ν)
    (hbdd : IsBoundedUnder (· ≤ ·) (ae ν) f) :
    essSup f μ ≤ essSup f ν :=
  essSup_mono_measure hμν (ae_isCoboundedUnder_le (NeZero.ne μ) f) hbdd

/-- If `μ ≪ ν`, `μ ≠ 0`, and `f : Θ → ℝ` is `ν`-a.e. bounded below, then
`essInf f ν ≤ essInf f μ`. -/
theorem le_essInf_of_ac {μ ν : Measure Θ} [NeZero μ] {f : Θ → ℝ} (hμν : μ ≪ ν)
    (hbdd : IsBoundedUnder (· ≥ ·) (ae ν) f) :
    essInf f ν ≤ essInf f μ :=
  essInf_antitone_measure hμν hbdd (ae_isCoboundedUnder_ge (NeZero.ne μ) f)

/-- Essential supremum with respect to `μ₁ + μ₂` equals `essSup f μ₁ ⊔ essSup f μ₂`. -/
theorem essSup_add_measure_eq {μ₁ μ₂ : Measure Θ} [NeZero μ₁] [NeZero μ₂] {f : Θ → ℝ}
    (hb₁ : IsBoundedUnder (· ≤ ·) (ae μ₁) f) (hb₂ : IsBoundedUnder (· ≤ ·) (ae μ₂) f) :
    essSup f (μ₁ + μ₂) = essSup f μ₁ ⊔ essSup f μ₂ := by
  have hsum_ne : μ₁ + μ₂ ≠ 0 := fun h0 ↦ NeZero.ne μ₁ <|
    Measure.measure_univ_eq_zero.mp <| by
      have hu : μ₁ univ + μ₂ univ = 0 := by rw [← add_apply, h0]; rfl
      exact (add_eq_zero.mp hu).1
  have hb_sum : IsBoundedUnder (· ≤ ·) (ae (μ₁ + μ₂)) f := by
    rcases hb₁ with ⟨M₁, hM₁⟩; rcases hb₂ with ⟨M₂, hM₂⟩
    exact ⟨M₁ ⊔ M₂, ae_add_measure_iff.mpr ⟨(hM₁.mono fun _ h ↦ h.trans (le_max_left _ _)),
      (hM₂.mono fun _ h ↦ h.trans (le_max_right _ _))⟩⟩
  refine le_antisymm ?_ (max_le
    (essSup_le_of_ac (Measure.AbsolutelyContinuous.rfl.add_right μ₂) hb_sum)
    (essSup_le_of_ac (Measure.AbsolutelyContinuous.rfl.add_right' μ₁) hb_sum))
  refine essSup_le_of_ae_le _ (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
    (ae_isCoboundedUnder_le hsum_ne f)
  · exact (ae_le_essSup hb₁).mono fun _ h ↦ h.trans (le_max_left _ _)
  · exact (ae_le_essSup hb₂).mono fun _ h ↦ h.trans (le_max_right _ _)

/-- Essential infimum with respect to `μ₁ + μ₂` equals `essInf f μ₁ ⊓ essInf f μ₂`. -/
theorem essInf_add_measure_eq {μ₁ μ₂ : Measure Θ} [NeZero μ₁] [NeZero μ₂] {f : Θ → ℝ}
    (hb₁ : IsBoundedUnder (· ≥ ·) (ae μ₁) f) (hb₂ : IsBoundedUnder (· ≥ ·) (ae μ₂) f) :
    essInf f (μ₁ + μ₂) = essInf f μ₁ ⊓ essInf f μ₂ := by
  have hsum_ne : μ₁ + μ₂ ≠ 0 := fun h0 ↦ NeZero.ne μ₁ <|
    Measure.measure_univ_eq_zero.mp <| by
      have hu : μ₁ univ + μ₂ univ = 0 := by rw [← add_apply, h0]; rfl
      exact (add_eq_zero.mp hu).1
  have hb_sum : IsBoundedUnder (· ≥ ·) (ae (μ₁ + μ₂)) f := by
    rcases hb₁ with ⟨m₁, hm₁⟩; rcases hb₂ with ⟨m₂, hm₂⟩
    exact ⟨m₁ ⊓ m₂, ae_add_measure_iff.mpr ⟨(hm₁.mono fun _ h ↦ (min_le_left _ _).trans h),
      (hm₂.mono fun _ h ↦ (min_le_right _ _).trans h)⟩⟩
  refine le_antisymm (le_min
    (le_essInf_of_ac (Measure.AbsolutelyContinuous.rfl.add_right μ₂) hb_sum)
    (le_essInf_of_ac (Measure.AbsolutelyContinuous.rfl.add_right' μ₁) hb_sum)) ?_
  refine le_essInf_of_ae_le _ (ae_add_measure_iff.mpr ⟨?_, ?_⟩)
    (ae_isCoboundedUnder_ge hsum_ne f)
  · exact (ae_essInf_le hb₁).mono fun _ h ↦ (min_le_left _ _).trans h
  · exact (ae_essInf_le hb₂).mono fun _ h ↦ (min_le_right _ _).trans h

/-- `L^∞` norm on `μ₁ + μ₂` equals `lpNorm f ∞ μ₁ ⊔ lpNorm f ∞ μ₂`. -/
theorem lpNorm_top_add_measure_eq {μ₁ μ₂ : Measure Θ} {f : Θ → ℝ}
    (h₁ : MemLp f ∞ μ₁) (h₂ : MemLp f ∞ μ₂) :
    MemLp f ∞ (μ₁ + μ₂) ∧ lpNorm f ∞ (μ₁ + μ₂) = lpNorm f ∞ μ₁ ⊔ lpNorm f ∞ μ₂ := by
  have hmem : MemLp f ∞ (μ₁ + μ₂) := h₁.add_measure h₂
  refine ⟨hmem, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_exponent_top hmem.aestronglyMeasurable,
    eLpNorm_exponent_top h₁.aestronglyMeasurable,
    eLpNorm_exponent_top h₂.aestronglyMeasurable,
    eLpNormEssSup_add_measure]
  have ht1 : eLpNormEssSup f μ₁ ≠ ∞ := by
    rw [← eLpNorm_exponent_top h₁.aestronglyMeasurable]; exact h₁.eLpNorm_ne_top
  have ht2 : eLpNormEssSup f μ₂ ≠ ∞ := by
    rw [← eLpNorm_exponent_top h₂.aestronglyMeasurable]; exact h₂.eLpNorm_ne_top
  exact ENNReal.toReal_max ht1 ht2

/-- Subadditivity of `essSup` on `μ`-a.e. upper-bounded functions. -/
theorem essSup_add_le {μ : Measure Θ} [NeZero μ] {Φ Ψ : Θ → ℝ}
    (hΦ : IsBoundedUnder (· ≤ ·) (ae μ) Φ) (hΨ : IsBoundedUnder (· ≤ ·) (ae μ) Ψ) :
    essSup (fun θ ↦ Φ θ + Ψ θ) μ ≤ essSup Φ μ + essSup Ψ μ := by
  refine essSup_le_of_ae_le _ ?_ (ae_isCoboundedUnder_le (NeZero.ne μ) _)
  filter_upwards [ae_le_essSup hΦ, ae_le_essSup hΨ] with θ h1 h2
  exact add_le_add h1 h2

/-- Superadditivity of `essInf` on `μ`-a.e. lower-bounded functions. -/
theorem le_essInf_add {μ : Measure Θ} [NeZero μ] {Φ Ψ : Θ → ℝ}
    (hΦ : IsBoundedUnder (· ≥ ·) (ae μ) Φ) (hΨ : IsBoundedUnder (· ≥ ·) (ae μ) Ψ) :
    essInf Φ μ + essInf Ψ μ ≤ essInf (fun θ ↦ Φ θ + Ψ θ) μ := by
  refine le_essInf_of_ae_le _ ?_ (ae_isCoboundedUnder_ge (NeZero.ne μ) _)
  filter_upwards [ae_essInf_le hΦ, ae_essInf_le hΨ] with θ h1 h2
  exact add_le_add h1 h2

/-- Pointwise `μ.restrict A`-a.e. upper bound on `|ℓ_{Φ₁}^{1/p} - ℓ_{Φ₂}^{1/p}|` in terms of
`|log ℓ_{Φ₁} - log ℓ_{Φ₂}| / p`. -/
theorem ae_abs_rpow_gibbsDensity_sub_le {p : ℝ} (hp : 0 < p) {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    {A : Set Θ} (hA_meas : MeasurableSet A)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (h1 : IsBoundedUnder (· ≥ ·) (ae μ) (A.indicator Φ₁))
    (h2 : IsBoundedUnder (· ≥ ·) (ae μ) (A.indicator Φ₂)) :
    ∀ᵐ θ ∂(μ.restrict A),
      |(gibbsDensity μ Φ₁ θ) ^ (1 / p) - (gibbsDensity μ Φ₂ θ) ^ (1 / p)| ≤
        ((Real.exp (-(1 / p) * essInf (A.indicator Φ₁) μ) / gibbsPartition μ Φ₁ ^ (1 / p)) ⊔
          (Real.exp (-(1 / p) * essInf (A.indicator Φ₂) μ) / gibbsPartition μ Φ₂ ^ (1 / p))) *
          (|Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ Φ₂ θ)| / p) := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hae₁ := ae_restrict_of_ae (s := A) (ae_essInf_le h1)
  have hae₂ := ae_restrict_of_ae (s := A) (ae_essInf_le h2)
  filter_upwards [ae_restrict_mem hA_meas, hae₁, hae₂] with θ hθ hlo₁ hlo₂
  rw [Set.indicator_of_mem hθ] at hlo₁ hlo₂
  have hexp_eq (Φ : Θ → ℝ) (hZ : 0 < gibbsPartition μ Φ) :
      (gibbsDensity μ Φ θ) ^ (1 / p) = Real.exp (Real.log (gibbsDensity μ Φ θ) / p) := by
    rw [← Real.exp_log (gibbsDensity_pos hZ θ), ← Real.exp_mul,
      Real.exp_log (gibbsDensity_pos hZ θ)]
    congr 1; ring
  have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ Φ₁ θ) / p)
    (Real.log (gibbsDensity μ Φ₂ θ) / p)).2
  rw [← hexp_eq Φ₁ hZ₁, ← hexp_eq Φ₂ hZ₂, ← sub_div, abs_div, abs_of_pos hp] at he
  have hbd₁ : (gibbsDensity μ Φ₁ θ) ^ (1 / p) ≤
      Real.exp (-(1 / p) * essInf (A.indicator Φ₁) μ) / gibbsPartition μ Φ₁ ^ (1 / p) := by
    rw [gibbsDensity_apply, Real.mul_rpow (inv_nonneg.mpr hZ₁.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ₁.le, ← Real.exp_mul, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg hZ₁.le _)
    have hp_inv_nn : 0 ≤ 1 / p := by positivity
    nlinarith
  have hbd₂ : (gibbsDensity μ Φ₂ θ) ^ (1 / p) ≤
      Real.exp (-(1 / p) * essInf (A.indicator Φ₂) μ) / gibbsPartition μ Φ₂ ^ (1 / p) := by
    rw [gibbsDensity_apply, Real.mul_rpow (inv_nonneg.mpr hZ₂.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ₂.le, ← Real.exp_mul, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg hZ₂.le _)
    have hp_inv_nn : 0 ≤ 1 / p := by positivity
    nlinarith
  exact he.trans (mul_le_mul_of_nonneg_right (max_le_max hbd₁ hbd₂) (by positivity))

/-- Pointwise `μ.restrict A`-a.e. lower bound on `|ℓ_{Φ₁}^{1/p} - ℓ_{Φ₂}^{1/p}|` in terms of
`|log ℓ_{Φ₁} - log ℓ_{Φ₂}| / p`. -/
theorem ae_abs_rpow_gibbsDensity_sub_ge {p : ℝ} (hp : 0 < p) {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    {A : Set Θ} (hA_meas : MeasurableSet A)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁))
    (hΦ₂_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₂))
    (h1 : IsBoundedUnder (· ≤ ·) (ae μ) (A.indicator Φ₁))
    (h2 : IsBoundedUnder (· ≤ ·) (ae μ) (A.indicator Φ₂)) :
    ∀ᵐ θ ∂(μ.restrict A),
      ((Real.exp (-(1 / p) * essSup (A.indicator Φ₁) μ) / gibbsPartition μ Φ₁ ^ (1 / p)) ⊓
          (Real.exp (-(1 / p) * essSup (A.indicator Φ₂) μ) / gibbsPartition μ Φ₂ ^ (1 / p))) *
          (|Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ Φ₂ θ)| / p) ≤
        |(gibbsDensity μ Φ₁ θ) ^ (1 / p) - (gibbsDensity μ Φ₂ θ) ^ (1 / p)| := by
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hZ₂ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₂_prob
  have hae₁ := ae_restrict_of_ae (s := A) (ae_le_essSup h1)
  have hae₂ := ae_restrict_of_ae (s := A) (ae_le_essSup h2)
  filter_upwards [ae_restrict_mem hA_meas, hae₁, hae₂] with θ hθ hup₁ hup₂
  rw [Set.indicator_of_mem hθ] at hup₁ hup₂
  have hexp_eq (Φ : Θ → ℝ) (hZ : 0 < gibbsPartition μ Φ) :
      (gibbsDensity μ Φ θ) ^ (1 / p) = Real.exp (Real.log (gibbsDensity μ Φ θ) / p) := by
    rw [← Real.exp_log (gibbsDensity_pos hZ θ), ← Real.exp_mul,
      Real.exp_log (gibbsDensity_pos hZ θ)]
    congr 1; ring
  have he := (abs_exp_sub_exp_ge_and_le (Real.log (gibbsDensity μ Φ₁ θ) / p)
    (Real.log (gibbsDensity μ Φ₂ θ) / p)).1
  rw [← hexp_eq Φ₁ hZ₁, ← hexp_eq Φ₂ hZ₂, ← sub_div, abs_div, abs_of_pos hp] at he
  have hbd₁ : Real.exp (-(1 / p) * essSup (A.indicator Φ₁) μ) / gibbsPartition μ Φ₁ ^ (1 / p) ≤
      (gibbsDensity μ Φ₁ θ) ^ (1 / p) := by
    rw [gibbsDensity_apply, Real.mul_rpow (inv_nonneg.mpr hZ₁.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ₁.le, ← Real.exp_mul, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg hZ₁.le _)
    have hp_inv_nn : 0 ≤ 1 / p := by positivity
    nlinarith
  have hbd₂ : Real.exp (-(1 / p) * essSup (A.indicator Φ₂) μ) / gibbsPartition μ Φ₂ ^ (1 / p) ≤
      (gibbsDensity μ Φ₂ θ) ^ (1 / p) := by
    rw [gibbsDensity_apply, Real.mul_rpow (inv_nonneg.mpr hZ₂.le) (Real.exp_pos _).le,
      Real.inv_rpow hZ₂.le, ← Real.exp_mul, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.rpow_nonneg hZ₂.le _)
    have hp_inv_nn : 0 ≤ 1 / p := by positivity
    nlinarith
  exact (mul_le_mul_of_nonneg_right (min_le_min hbd₁ hbd₂) (by positivity)).trans he

/-- Weak antitonicity of the Gibbs partition function: `Φ₂ ≤ᵐ[μ] Φ₁` implies
`gibbsPartition μ Φ₁ ≤ gibbsPartition μ Φ₂`. -/
theorem gibbsPartition_antitone_ae {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ)
    (hle : Φ₂ ≤ᵐ[μ] Φ₁) :
    gibbsPartition μ Φ₁ ≤ gibbsPartition μ Φ₂ := by
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
  refine integral_mono_ae hL₁ hL₂ ?_
  filter_upwards [hle] with θ hθ
  exact Real.exp_le_exp.mpr (neg_le_neg hθ)

/-- Strict antitonicity of the Gibbs partition function: for `μ ≠ 0`, `∀ᵐ θ ∂μ, Φ₂ θ < Φ₁ θ`
implies `gibbsPartition μ Φ₁ < gibbsPartition μ Φ₂`. -/
theorem gibbsPartition_strictAnti_ae {μ : Measure Θ} [NeZero μ] {Φ₁ Φ₂ : Θ → ℝ}
    (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ)
    (hlt : ∀ᵐ θ ∂μ, Φ₂ θ < Φ₁ θ) :
    gibbsPartition μ Φ₁ < gibbsPartition μ Φ₂ := by
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← sub_pos, ← integral_sub hL₂ hL₁]
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (hL₂.sub hL₁)).mpr ?_
  · filter_upwards [hlt] with θ hθ
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hθ.le))
  · have hae : ∀ᵐ θ ∂μ,
        θ ∈ Function.support ((fun θ ↦ Real.exp (-Φ₂ θ)) - fun θ ↦ Real.exp (-Φ₁ θ)) :=
      hlt.mono fun θ hθ ↦ sub_ne_zero.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hθ)).ne'
    have hsup : Function.support ((fun θ ↦ Real.exp (-Φ₂ θ)) - fun θ ↦ Real.exp (-Φ₁ θ)) =ᵐ[μ]
        univ := ae_eq_univ.mpr hae
    rw [measure_congr hsup]
    exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp (NeZero.ne μ))

/-- Triangle upper bound `|Z_{Φ₁, μ} - Z_{Φ₂, μ}| ≤ ∫ θ, |exp (-Φ₁ θ) - exp (-Φ₂ θ)| ∂μ`. -/
theorem abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ}
    (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ) :
    |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| ≤
      ∫ θ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ := by
  rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_sub hL₁ hL₂]
  exact abs_integral_le_integral_abs

private lemma abs_integral_eq_integral_abs_iff_of_integrable {μ : Measure Θ} {g : Θ → ℝ}
    (hg : Integrable g μ) :
    |∫ θ, g θ ∂μ| = ∫ θ, |g θ| ∂μ ↔ (0 ≤ᵐ[μ] g) ∨ (g ≤ᵐ[μ] 0) := by
  constructor
  · intro heq
    rcases le_total 0 (∫ θ, g θ ∂μ) with hpos | hneg
    · rw [abs_of_nonneg hpos] at heq
      left
      have hzero : ∫ θ, (|g θ| - g θ) ∂μ = 0 := by
        rw [integral_sub hg.abs hg, heq, sub_self]
      have hae : (fun θ ↦ |g θ| - g θ) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun θ ↦ sub_nonneg.mpr (le_abs_self _))
          (hg.abs.sub hg)).mp hzero
      filter_upwards [hae] with θ hθ
      have h1 : |g θ| = g θ := sub_eq_zero.mp hθ
      rw [← h1]; exact abs_nonneg _
    · rw [abs_of_nonpos hneg] at heq
      right
      have hzero : ∫ θ, (|g θ| + g θ) ∂μ = 0 := by
        rw [integral_add hg.abs hg]; linarith
      have hae : (fun θ ↦ |g θ| + g θ) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun θ ↦ by
              rw [Pi.zero_apply, Pi.add_apply]; linarith [neg_le_abs (g θ)])
            (hg.abs.add hg)).mp hzero
      filter_upwards [hae] with θ hθ
      have h1 : g θ = -|g θ| := by linarith [show |g θ| + g θ = 0 from hθ]
      rw [h1]; exact neg_nonpos.mpr (abs_nonneg _)
  · rintro (hnn | hnp)
    · rw [abs_of_nonneg (integral_nonneg_of_ae hnn)]
      refine integral_congr_ae (hnn.mono fun θ hθ ↦ (abs_of_nonneg hθ).symm)
    · rw [abs_of_nonpos (integral_nonpos_of_ae hnp), ← integral_neg]
      refine integral_congr_ae (hnp.mono fun θ hθ ↦ by dsimp only; rw [abs_of_nonpos hθ])

/-- Strictness characterization: `|Z_{Φ₁, μ} - Z_{Φ₂, μ}| < ∫ |e^{-Φ₁} - e^{-Φ₂}| ∂μ` if and
only if both `{θ | 0 < Φ₁ θ - Φ₂ θ}` and `{θ | Φ₁ θ - Φ₂ θ < 0}` have positive `μ`-measure. -/
theorem abs_gibbsPartition_sub_lt_integral_iff {μ : Measure Θ} [IsFiniteMeasure μ]
    {Φ₁ Φ₂ : Θ → ℝ} (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ)
    (hΦ₁ : AEMeasurable Φ₁ μ) (hΦ₂ : AEMeasurable Φ₂ μ) :
    |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| <
        ∫ θ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ ↔
      0 < μ.real {θ | 0 < Φ₁ θ - Φ₂ θ} ∧ 0 < μ.real {θ | Φ₁ θ - Φ₂ θ < 0} := by
  have hle := abs_gibbsPartition_sub_le_integral_abs_exp_neg_sub hL₁ hL₂
  rw [lt_iff_le_and_ne, and_iff_right hle]
  have heq_iff :
      |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂| =
          ∫ θ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ ↔
        (Φ₂ ≤ᵐ[μ] Φ₁) ∨ (Φ₁ ≤ᵐ[μ] Φ₂) := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_sub hL₁ hL₂]
    change |∫ θ, ((fun θ ↦ Real.exp (-Φ₁ θ)) - fun θ ↦ Real.exp (-Φ₂ θ)) θ ∂μ| =
        ∫ θ, |((fun θ ↦ Real.exp (-Φ₁ θ)) - fun θ ↦ Real.exp (-Φ₂ θ)) θ| ∂μ ↔ _
    rw [abs_integral_eq_integral_abs_iff_of_integrable (hL₁.sub hL₂)]
    constructor <;> rintro (h | h)
    · right; filter_upwards [h] with θ hθ
      exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (sub_nonneg.mp hθ))
    · left; filter_upwards [h] with θ hθ
      exact neg_le_neg_iff.mp (Real.exp_le_exp.mp (sub_nonpos.mp hθ))
    · right; filter_upwards [h] with θ hθ
      exact sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hθ))
    · left; filter_upwards [h] with θ hθ
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hθ))
  rw [ne_eq, heq_iff, not_or]
  have hpos_iff {f : Θ → ℝ} (hf : AEMeasurable f μ) :
      0 < μ.real {θ | 0 < f θ} ↔ ¬ ∀ᵐ θ ∂μ, f θ ≤ 0 := by
    have hs' : MeasurableSet {θ | (0 : ℝ) < hf.mk f θ} :=
      measurableSet_lt (measurable_const (a := (0 : ℝ))) hf.measurable_mk
    have hs : NullMeasurableSet {θ | 0 < f θ} μ := by
      refine hs'.nullMeasurableSet.congr ?_
      filter_upwards [hf.ae_eq_mk] with θ hθ
      simp only [← hθ]
    rw [measureReal_def, ENNReal.toReal_pos_iff, and_iff_left (measure_lt_top _ _), pos_iff_ne_zero]
    constructor
    · intro hne hle
      refine hne (measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hle))
      exact not_le.mpr hθ
    · intro hnot hz
      apply hnot
      rw [ae_iff]
      simpa only [not_le] using hz
  have hs1 : (0 < μ.real {θ | 0 < Φ₁ θ - Φ₂ θ}) ↔ ¬ (Φ₁ ≤ᵐ[μ] Φ₂) := by
    rw [hpos_iff (f := fun θ ↦ Φ₁ θ - Φ₂ θ) (hΦ₁.sub hΦ₂)]
    refine not_congr ⟨fun h ↦ h.mono fun θ hθ ↦ ?_, fun h ↦ h.mono fun θ hθ ↦ ?_⟩
    · linarith
    · linarith
  have hs2 : (0 < μ.real {θ | Φ₁ θ - Φ₂ θ < 0}) ↔ ¬ (Φ₂ ≤ᵐ[μ] Φ₁) := by
    have heq_set : {θ | Φ₁ θ - Φ₂ θ < 0} = {θ | 0 < Φ₂ θ - Φ₁ θ} := by
      ext θ; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [heq_set, hpos_iff (f := fun θ ↦ Φ₂ θ - Φ₁ θ) (hΦ₂.sub hΦ₁)]
    refine not_congr ⟨fun h ↦ h.mono fun θ hθ ↦ ?_, fun h ↦ h.mono fun θ hθ ↦ ?_⟩
    · linarith
    · linarith
  rw [hs1, hs2, and_comm]

/-- Exact piecewise identity for `(‖e^{-Φ₁} - e^{-Φ₂}‖_{L¹_μ} - |Z₁ - Z₂|) / 2` when `Z₁ ≠ Z₂`.
-/
theorem half_integral_abs_exp_neg_sub_sub_abs_gibbsPartition_eq {μ : Measure Θ}
    {Φ₁ Φ₂ : Θ → ℝ} (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ₁ θ)) μ)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ₂ θ)) μ)
    (hΦ₁ : AEMeasurable Φ₁ μ) (hΦ₂ : AEMeasurable Φ₂ μ)
    (hne : gibbsPartition μ Φ₁ ≠ gibbsPartition μ Φ₂) :
    ((∫ θ, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ) -
        |gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂|) / 2 =
      if gibbsPartition μ Φ₂ < gibbsPartition μ Φ₁ then
        ∫ θ in {θ | Φ₂ θ < Φ₁ θ}, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ
      else
        ∫ θ in {θ | Φ₁ θ < Φ₂ θ}, |Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)| ∂μ := by
  let Sgt : Set Θ := {θ | Φ₂ θ < Φ₁ θ}
  let Slt : Set Θ := {θ | Φ₁ θ < Φ₂ θ}
  let g : Θ → ℝ := fun θ ↦ Real.exp (-Φ₁ θ) - Real.exp (-Φ₂ θ)
  have hg : Integrable g μ := hL₁.sub hL₂
  have hSgt_nm : NullMeasurableSet Sgt μ := by
    refine (measurableSet_lt hΦ₂.measurable_mk hΦ₁.measurable_mk).nullMeasurableSet.congr ?_
    filter_upwards [hΦ₁.ae_eq_mk, hΦ₂.ae_eq_mk] with θ h1 h2; simp [Sgt, h1, h2]
  have hSlt_nm : NullMeasurableSet Slt μ := by
    refine (measurableSet_lt hΦ₁.measurable_mk hΦ₂.measurable_mk).nullMeasurableSet.congr ?_
    filter_upwards [hΦ₁.ae_eq_mk, hΦ₂.ae_eq_mk] with θ h1 h2; simp [Slt, h1, h2]
  have h_abs_split : ∀ θ, |g θ| =
      (if θ ∈ Slt then g θ else 0) + (if θ ∈ Sgt then -g θ else 0) := fun θ ↦ by
    rcases lt_trichotomy (Φ₁ θ) (Φ₂ θ) with h | h | h
    · have hg_pos : 0 < g θ := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
      simp [Slt, Sgt, h, h.not_gt, abs_of_pos hg_pos]
    · have hg0 : g θ = 0 := by simp [g, h]
      simp [Slt, Sgt, h, hg0]
    · have hg_neg : g θ < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg h))
      simp [Slt, Sgt, h, h.not_gt, abs_of_neg hg_neg]
  have h_id_split : ∀ θ, g θ =
      (if θ ∈ Slt then g θ else 0) + (if θ ∈ Sgt then g θ else 0) := fun θ ↦ by
    rcases lt_trichotomy (Φ₁ θ) (Φ₂ θ) with h | h | h
    · simp [Slt, Sgt, h, h.not_gt]
    · simp [Slt, Sgt, h, g]
    · simp [Slt, Sgt, h, h.not_gt]
  have h1 : Integrable (fun θ ↦ if θ ∈ Slt then g θ else 0) μ := by
    have heq : (fun θ ↦ if θ ∈ Slt then g θ else 0) = Slt.indicator g := by
      ext θ; simp [Set.indicator]
    rw [heq]; exact hg.indicator₀ hSlt_nm
  have h2 : Integrable (fun θ ↦ if θ ∈ Sgt then g θ else 0) μ := by
    have heq : (fun θ ↦ if θ ∈ Sgt then g θ else 0) = Sgt.indicator g := by
      ext θ; simp [Set.indicator]
    rw [heq]; exact hg.indicator₀ hSgt_nm
  have h_int_abs : ∫ θ, |g θ| ∂μ =
      (∫ θ in Slt, g θ ∂μ) - (∫ θ in Sgt, g θ ∂μ) := by
    have h2' : Integrable (fun θ ↦ if θ ∈ Sgt then -g θ else 0) μ :=
      h2.neg.congr (ae_of_all _ fun θ ↦ by dsimp only; rw [Pi.neg_apply]; split_ifs <;> simp)
    rw [show (fun θ ↦ |g θ|) = fun θ ↦ (if θ ∈ Slt then g θ else 0) +
        (if θ ∈ Sgt then -g θ else 0) from funext h_abs_split,
      integral_add h1 h2']
    have e1 : ∫ θ, (if θ ∈ Slt then g θ else 0) ∂μ = ∫ θ in Slt, g θ ∂μ := by
      rw [← integral_indicator₀ hSlt_nm]; rfl
    have e2 : ∫ θ, (if θ ∈ Sgt then -g θ else 0) ∂μ = - ∫ θ in Sgt, g θ ∂μ := by
      rw [← integral_indicator₀ hSgt_nm, ← integral_neg]
      congr 1; ext θ; by_cases h : θ ∈ Sgt <;> simp [h]
    rw [e1, e2]; ring
  have h_int_g : gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂ =
      (∫ θ in Slt, g θ ∂μ) + (∫ θ in Sgt, g θ ∂μ) := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral, ← integral_sub hL₁ hL₂]
    change ∫ θ, g θ ∂μ = _
    conv_lhs =>
      rw [show g = fun θ ↦ (if θ ∈ Slt then g θ else 0) + (if θ ∈ Sgt then g θ else 0) from
        funext h_id_split]
    rw [integral_add h1 h2]
    have e1 : ∫ θ, (if θ ∈ Slt then g θ else 0) ∂μ = ∫ θ in Slt, g θ ∂μ := by
      rw [← integral_indicator₀ hSlt_nm]; rfl
    have e2 : ∫ θ, (if θ ∈ Sgt then g θ else 0) ∂μ = ∫ θ in Sgt, g θ ∂μ := by
      rw [← integral_indicator₀ hSgt_nm]; rfl
    rw [e1, e2]
  split_ifs with hlt
  · have hsub : 0 < gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂ := sub_pos.mpr hlt
    rw [abs_of_pos hsub, h_int_abs, h_int_g]
    have hneg_abs : - ∫ θ in Sgt, g θ ∂μ = ∫ θ in Sgt, |g θ| ∂μ := by
      rw [← integral_neg]
      refine setIntegral_congr_ae₀ hSgt_nm ?_
      filter_upwards with θ hθ
      have hg_neg : g θ < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hθ))
      rw [abs_of_neg hg_neg]
    linarith
  · have hlt' : gibbsPartition μ Φ₁ < gibbsPartition μ Φ₂ :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne
    have hsub : gibbsPartition μ Φ₁ - gibbsPartition μ Φ₂ < 0 := sub_neg.mpr hlt'
    rw [abs_of_neg hsub, h_int_abs, h_int_g]
    have hpos_abs : ∫ θ in Slt, g θ ∂μ = ∫ θ in Slt, |g θ| ∂μ := by
      refine setIntegral_congr_ae₀ hSlt_nm ?_
      filter_upwards with θ hθ
      have hg_pos : 0 < g θ := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hθ))
      rw [abs_of_pos hg_pos]
    linarith

/-- One-sided set-integral representation of total variation distance `(1 / 2) * tvDist μ₁ μ₂`
for equal-mass finite measures `μ₁, μ₂ ≪ ν`. -/
theorem half_tvDist_eq_setIntegral_rnDeriv_lt {μ₁ μ₂ ν : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [SigmaFinite ν] (hmass : μ₁ univ = μ₂ univ) (h₁ : μ₁ ≪ ν)
    (h₂ : μ₂ ≪ ν) :
    (1 / 2 : ℝ) * tvDist μ₁ μ₂ =
        ∫ θ in {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal},
          ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν ∧
      (1 / 2 : ℝ) * tvDist μ₁ μ₂ =
        ∫ θ in {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal},
          ((μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal) ∂ν := by
  let A : Set Θ := {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal}
  let B : Set Θ := {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal}
  have h1m : Measurable fun θ ↦ (μ₁.rnDeriv ν θ).toReal := (μ₁.measurable_rnDeriv ν).ennreal_toReal
  have h2m : Measurable fun θ ↦ (μ₂.rnDeriv ν θ).toReal := (μ₂.measurable_rnDeriv ν).ennreal_toReal
  have hA : MeasurableSet A := measurableSet_lt h2m h1m
  have hB : MeasurableSet B := measurableSet_lt h1m h2m
  have h1_int : Integrable (fun θ ↦ (μ₁.rnDeriv ν θ).toReal) ν := Measure.integrable_toReal_rnDeriv
  have h2_int : Integrable (fun θ ↦ (μ₂.rnDeriv ν θ).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hdiff_int : Integrable (fun θ ↦ (μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ν :=
    h1_int.sub h2_int
  have hzero : ∫ θ, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν = 0 := by
    rw [integral_sub h1_int h2_int, Measure.integral_toReal_rnDeriv h₁,
      Measure.integral_toReal_rnDeriv h₂, measureReal_def, measureReal_def, hmass, sub_self]
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _
    (ha : (μ₂.rnDeriv ν _).toReal < (μ₁.rnDeriv ν _).toReal)
    (hb : (μ₁.rnDeriv ν _).toReal < (μ₂.rnDeriv ν _).toReal) ↦ (lt_trans ha hb).false
  have h_sum_zero : ∫ θ in A, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν +
      ∫ θ in B, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν = 0 := by
    have hu : ∫ θ in A ∪ B, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν =
        ∫ θ, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν := by
      rw [← integral_indicator (hA.union hB)]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      by_cases hm : θ ∈ A ∪ B
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]
        have heq : (μ₁.rnDeriv ν θ).toReal = (μ₂.rnDeriv ν θ).toReal := by
          apply le_antisymm
          · exact not_lt.mp fun h ↦ hm (Or.inl h)
          · exact not_lt.mp fun h ↦ hm (Or.inr h)
        linarith
    rw [setIntegral_union hdisj hB hdiff_int.integrableOn hdiff_int.integrableOn] at hu
    linarith
  have h_tv : (1 / 2 : ℝ) * tvDist μ₁ μ₂ =
      (1 / 2 : ℝ) * (∫ θ in A, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν -
        ∫ θ in B, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν) := by
    rw [half_tvDist_eq_integral_abs_sub_rnDeriv h₁ h₂]
    congr 1
    have hu : ∫ θ, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν =
        ∫ θ in A ∪ B, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν := by
      rw [← integral_indicator (hA.union hB)]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      by_cases hm : θ ∈ A ∪ B
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]
        have heq : (μ₁.rnDeriv ν θ).toReal = (μ₂.rnDeriv ν θ).toReal := by
          apply le_antisymm
          · exact not_lt.mp fun h ↦ hm (Or.inl h)
          · exact not_lt.mp fun h ↦ hm (Or.inr h)
        simp [heq]
    rw [hu, setIntegral_union hdisj hB hdiff_int.abs.integrableOn hdiff_int.abs.integrableOn]
    have ha_eq : ∫ θ in A, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν =
        ∫ θ in A, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν :=
      setIntegral_congr_ae hA (ae_of_all _ fun θ hθ ↦ abs_of_pos (sub_pos.mpr hθ))
    have hb_eq : ∫ θ in B, |(μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal| ∂ν =
        - ∫ θ in B, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν := by
      rw [← integral_neg]
      refine setIntegral_congr_ae hB (ae_of_all _ fun θ hθ ↦ ?_)
      rw [abs_of_neg (sub_neg.mpr hθ)]
    rw [ha_eq, hb_eq, sub_eq_add_neg]
  have hb_neg : ∫ θ in B, ((μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal) ∂ν =
      - ∫ θ in B, ((μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) ∂ν := by
    rw [← integral_neg]; congr 1; ext θ; ring
  constructor <;> linarith

/-- Positivity characterization of total variation distance in terms of `ν`-positive strict
ordering sets of Radon–Nikodym densities. -/
theorem tvDist_pos_iff_measure_rnDeriv_lt {μ₁ μ₂ ν : Measure Θ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [SigmaFinite ν] (hmass : μ₁ univ = μ₂ univ) (h₁ : μ₁ ≪ ν)
    (h₂ : μ₂ ≪ ν) :
    (0 < tvDist μ₁ μ₂ ↔ 0 < ν {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal}) ∧
      (0 < tvDist μ₁ μ₂ ↔ 0 < ν {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal}) := by
  obtain ⟨hA_eq, hB_eq⟩ := half_tvDist_eq_setIntegral_rnDeriv_lt hmass h₁ h₂
  have h1m : Measurable fun θ ↦ (μ₁.rnDeriv ν θ).toReal := (μ₁.measurable_rnDeriv ν).ennreal_toReal
  have h2m : Measurable fun θ ↦ (μ₂.rnDeriv ν θ).toReal := (μ₂.measurable_rnDeriv ν).ennreal_toReal
  have hA : MeasurableSet {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal} :=
    measurableSet_lt h2m h1m
  have hB : MeasurableSet {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal} :=
    measurableSet_lt h1m h2m
  have hdiffA : IntegrableOn (fun θ ↦ (μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal)
      {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal} ν :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).integrableOn
  have hdiffB : IntegrableOn (fun θ ↦ (μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal)
      {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal} ν :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).integrableOn
  have h_half_pos : 0 < tvDist μ₁ μ₂ ↔ 0 < (1 / 2 : ℝ) * tvDist μ₁ μ₂ := by
    constructor <;> intro h <;> linarith
  constructor
  · rw [h_half_pos, hA_eq, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hA).mono fun θ
        (hθ : (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal) ↦ sub_nonneg.mpr hθ.le) hdiffA]
    have hsub : {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal} ⊆
        Function.support (fun θ ↦ (μ₁.rnDeriv ν θ).toReal - (μ₂.rnDeriv ν θ).toReal) :=
      fun θ hθ ↦ sub_ne_zero.mpr (ne_of_gt hθ)
    rw [Set.inter_eq_right.mpr hsub]
  · rw [h_half_pos, hB_eq, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem hB).mono fun θ
        (hθ : (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal) ↦ sub_nonneg.mpr hθ.le) hdiffB]
    have hsub : {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal} ⊆
        Function.support (fun θ ↦ (μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal) :=
      fun θ hθ ↦ sub_ne_zero.mpr (ne_of_gt hθ)
    rw [Set.inter_eq_right.mpr hsub]

private lemma integrable_exp_neg_mul_rnDeriv {μ ν : Measure Θ} [IsFiniteMeasure μ]
    [SigmaFinite ν] (hμν : μ ≪ ν) {Φ : Θ → ℝ}
    (hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ) :
    Integrable (fun θ ↦ Real.exp (-Φ θ) * (μ.rnDeriv ν θ).toReal) ν := by
  have h1 : Integrable (fun θ ↦ (μ.rnDeriv ν θ).toReal * Real.exp (-Φ θ)) ν :=
    (integrable_toReal_rnDeriv_mul_iff hμν).mpr hL
  exact h1.congr (ae_of_all _ fun θ ↦ mul_comm _ _)

/-- Upper bound `|Z_{Φ, μ₂} - Z_{Φ, μ₁}| ≤ ∫ exp(-Φ) |dμ₂/dν - dμ₁/dν| ∂ν` over any common
`σ`-finite dominating measure `ν`. -/
theorem abs_gibbsPartition_sub_le_integral_exp_neg_mul_abs_rnDeriv_sub {μ₁ μ₂ ν : Measure Θ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [SigmaFinite ν] (h₁ : μ₁ ≪ ν) (h₂ : μ₂ ≪ ν)
    {Φ : Θ → ℝ} (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ₁)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ₂) :
    |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| ≤
      ∫ θ, Real.exp (-Φ θ) * |(μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal| ∂ν := by
  have hi1 := integrable_exp_neg_mul_rnDeriv h₁ hL₁
  have hi2 := integrable_exp_neg_mul_rnDeriv h₂ hL₂
  have hZ₁ : gibbsPartition μ₁ Φ = ∫ θ, Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal ∂ν := by
    rw [gibbsPartition_eq_integral, ← integral_toReal_rnDeriv_mul h₁]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  have hZ₂ : gibbsPartition μ₂ Φ = ∫ θ, Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal ∂ν := by
    rw [gibbsPartition_eq_integral, ← integral_toReal_rnDeriv_mul h₂]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  rw [hZ₁, hZ₂, ← integral_sub hi2 hi1]
  refine abs_integral_le_integral_abs.trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- Strictness equivalence for equal-mass probability measures:
`|Z_{Φ, μ₂} - Z_{Φ, μ₁}| < ∫ exp(-Φ) |dμ₂/dν - dμ₁/dν| ∂ν ↔ 0 < tvDist μ₁ μ₂`. -/
theorem abs_gibbsPartition_sub_lt_integral_exp_neg_iff {μ₁ μ₂ ν : Measure Θ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [SigmaFinite ν] (h₁ : μ₁ ≪ ν)
    (h₂ : μ₂ ≪ ν) {Φ : Θ → ℝ} (hL₁ : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ₁)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ₂) :
    |gibbsPartition μ₂ Φ - gibbsPartition μ₁ Φ| <
        ∫ θ, Real.exp (-Φ θ) * |(μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal| ∂ν ↔
      0 < tvDist μ₁ μ₂ := by
  have hle := abs_gibbsPartition_sub_le_integral_exp_neg_mul_abs_rnDeriv_sub h₁ h₂ hL₁ hL₂
  rw [lt_iff_le_and_ne, and_iff_right hle]
  have hi1 := integrable_exp_neg_mul_rnDeriv h₁ hL₁
  have hi2 := integrable_exp_neg_mul_rnDeriv h₂ hL₂
  have hZ₁ : gibbsPartition μ₁ Φ = ∫ θ, Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal ∂ν := by
    rw [gibbsPartition_eq_integral, ← integral_toReal_rnDeriv_mul h₁]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  have hZ₂ : gibbsPartition μ₂ Φ = ∫ θ, Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal ∂ν := by
    rw [gibbsPartition_eq_integral, ← integral_toReal_rnDeriv_mul h₂]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  have heq_abs :
      ∫ θ, Real.exp (-Φ θ) * |(μ₂.rnDeriv ν θ).toReal - (μ₁.rnDeriv ν θ).toReal| ∂ν =
        ∫ θ, |Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal -
          Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal| ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hZ₁, hZ₂, ← integral_sub hi2 hi1, heq_abs]
  change |∫ θ, ((fun θ ↦ Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal) -
        fun θ ↦ Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal) θ ∂ν| ≠
      ∫ θ, |((fun θ ↦ Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal) -
        fun θ ↦ Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal) θ| ∂ν ↔ _
  rw [ne_eq, abs_integral_eq_integral_abs_iff_of_integrable (hi2.sub hi1)]
  have h_sign_iff :
      ((0 ≤ᵐ[ν] ((fun θ ↦ Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal) -
          fun θ ↦ Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal)) ∨
        (((fun θ ↦ Real.exp (-Φ θ) * (μ₂.rnDeriv ν θ).toReal) -
          fun θ ↦ Real.exp (-Φ θ) * (μ₁.rnDeriv ν θ).toReal) ≤ᵐ[ν] 0)) ↔
      tvDist μ₁ μ₂ = 0 := by
    have h_tv_zero : tvDist μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := tvDist_eq_zero_iff
    have hpos_meas := tvDist_pos_iff_measure_rnDeriv_lt (ν := ν) (by simp) h₁ h₂
    constructor
    · rintro (hnn | hnp)
      · by_contra hne
        have hpos : 0 < tvDist μ₁ μ₂ := lt_of_le_of_ne tvDist_nonneg (Ne.symm hne)
        have hbad : ∀ᵐ θ ∂ν, (μ₁.rnDeriv ν θ).toReal ≤ (μ₂.rnDeriv ν θ).toReal :=
          hnn.mono fun θ hθ ↦ by
            have hθ' : 0 ≤ Real.exp (-Φ θ) * ((μ₂.rnDeriv ν θ).toReal -
                (μ₁.rnDeriv ν θ).toReal) := by
              simpa [Pi.sub_apply, mul_sub] using hθ
            linarith [nonneg_of_mul_nonneg_right hθ' (Real.exp_pos (-Φ θ))]
        have hl : ν {θ | (μ₂.rnDeriv ν θ).toReal < (μ₁.rnDeriv ν θ).toReal} = 0 :=
          measure_mono_null (fun θ hθ ↦ not_le.mpr hθ) (ae_iff.mp hbad)
        exact ((hpos_meas.1.mp hpos).trans_eq hl).false
      · by_contra hne
        have hpos : 0 < tvDist μ₁ μ₂ := lt_of_le_of_ne tvDist_nonneg (Ne.symm hne)
        have hlt := hpos_meas.2.mp hpos
        have hbad : ∀ᵐ θ ∂ν, (μ₂.rnDeriv ν θ).toReal ≤ (μ₁.rnDeriv ν θ).toReal :=
          hnp.mono fun θ hθ ↦ by
            have hθ' : Real.exp (-Φ θ) * ((μ₂.rnDeriv ν θ).toReal -
                (μ₁.rnDeriv ν θ).toReal) ≤ 0 := by
              simpa [Pi.sub_apply, mul_sub] using hθ
            linarith [nonpos_of_mul_nonpos_right hθ' (Real.exp_pos (-Φ θ))]
        have hl : ν {θ | (μ₁.rnDeriv ν θ).toReal < (μ₂.rnDeriv ν θ).toReal} = 0 :=
          measure_mono_null (fun θ hθ ↦ not_le.mpr hθ) (ae_iff.mp hbad)
        exact (hlt.trans_eq hl).false
    · intro hz
      rw [h_tv_zero.mp hz]
      left; exact ae_of_all _ fun θ ↦ by simp
  rw [h_sign_iff]
  constructor
  · intro hne; exact lt_of_le_of_ne tvDist_nonneg (Ne.symm hne)
  · intro hpos; exact hpos.ne'

/-- Two-sided comparison of `lipOnNorm (exp (-Φ)) M` and `lipOnNorm Φ M` on any nonempty
bounded-range subset `M` of a pseudometric space. -/
theorem lipOnNorm_exp_neg_sandwich {X : Type*} [PseudoMetricSpace X] {Φ : X → ℝ} {M : Set X}
    (hM : M.Nonempty) (hbelow : BddBelow (Φ '' M)) (habove : BddAbove (Φ '' M))
    (hΦ : lipOnENorm Φ M ≠ ∞) :
    lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≠ ∞ ∧
      sInf ((fun x ↦ Real.exp (Φ x)) '' M) * lipOnNorm (fun x ↦ Real.exp (-Φ x)) M ≤
        lipOnNorm Φ M ∧
      lipOnNorm Φ M ≤
        lipOnNorm (fun x ↦ Real.exp (-Φ x)) M * sSup ((fun x ↦ Real.exp (Φ x)) '' M) := by
  have ⟨a, ha⟩ := hbelow
  have hmin_pos : 0 < sInf ((fun x ↦ Real.exp (Φ x)) '' M) :=
    (Real.exp_pos a).trans_le (le_csInf (hM.image _) fun _ ⟨x, hx, hx_eq⟩ ↦
      hx_eq ▸ Real.exp_le_exp.mpr (ha (mem_image_of_mem _ hx)))
  have ⟨b, hb⟩ := habove
  have habove_exp : BddAbove ((fun x ↦ Real.exp (Φ x)) '' M) :=
    ⟨Real.exp b, by rintro _ ⟨x, hx, rfl⟩; exact Real.exp_le_exp.mpr (hb (mem_image_of_mem _ hx))⟩
  have hexp : lipOnENorm (fun x ↦ Real.exp (-Φ x)) M ≠ ∞ :=
    (lipOnENorm_exp_neg_ne_top_iff hmin_pos habove_exp).mpr hΦ
  exact ⟨hexp, sInf_exp_mul_lipOnNorm_exp_neg_le hM hbelow habove hΦ,
    lipOnNorm_le_lipOnNorm_exp_neg_mul_sSup hM hbelow habove hexp⟩

end AppendixA

end Papers.arxiv_2505_23541
