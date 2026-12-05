module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova and Evelina Veleva,
"IAPO estimators in Exponentiated Fréchet case", arXiv:2506.12743 (v1),
https://arxiv.org/abs/2506.12743v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Probability.ExtremeValue.TailClass
public import Papers.arxiv_2506_12743.AsymmetricFences

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Exponentiated Fréchet Distribution and Asymmetric Outside-Value Probabilities

This module formalizes Section 2 of Pavlina K. Jordanova and Evelina Veleva,
*"IAPO estimators in Exponentiated Fréchet case"* (`arXiv:2506.12743v1`), constructing the
four-parameter location–scale Exponentiated Fréchet distribution `Exp-Fr(α, λ; μ, σ)` as a genuine
Borel measure on `ℝ` and deriving its quantile function, theoretical asymmetric `p`-fences, and
probabilities for asymmetric left and right `p`-outside values:

1. **Exponentiated Fréchet Lebesgue density, Borel measure, and cumulative distribution function**:
   `Papers.arxiv_2506_12743.expFrechetPDFReal`, `Papers.arxiv_2506_12743.expFrechetPDF`, and
   `Papers.arxiv_2506_12743.expFrechetMeasure`, together with density normalization, atomlessness,
   support on `(m, ∞)`, closed-form cumulative distribution function, continuity, strict
   monotonicity on `(m, ∞)`, infinite right endpoint, positive affine location–scale pushforward
   representation, specialization at `α = 1, m = 0` to `ProbabilityTheory.frechetScaleMeasure`, and
   regular variation of the right tail `1 - F_X(x)` with index `-(α * lam)`.
2. **Quantile function and theoretical asymmetric `p`-fences**: closed-form interior quantiles on
   `(0, 1)` and explicit formulas for `Papers.arxiv_2506_12743.asymLeftFence` and
   `Papers.arxiv_2506_12743.asymRightFence` on `(0, 1 / 2]` for both the standard `(0, 1)` law and
   the general `(m, σ)` location–scale family, together with strict positivity of the standard right
   fence (`m < R^A(X, p)` in general).
3. **Left-fence sign cutoff and probabilities for asymmetric left and right `p`-outside values**:
   counterexamples to the uncancelled `p` factor in the left-fence sign condition on lines 88–90,
   the repaired logarithmic cutoff characterization, existence and uniqueness of the interior root
   `Papers.arxiv_2506_12743.expFrechetLeftCutoff α lam ∈ (0, 1 / 2)`, piecewise closed form of
   `Papers.arxiv_2506_12743.asymLeftOutsideProb`, global closed form and strict monotonicity in
   `p` of `Papers.arxiv_2506_12743.asymRightOutsideProb`, and strict decrease of the right
   outside-value probability with respect to the shape parameter `lam > 0`.

## Main declarations

* `Papers.arxiv_2506_12743.expFrechetPDFReal`, `Papers.arxiv_2506_12743.expFrechetPDF`,
  `Papers.arxiv_2506_12743.expFrechetMeasure`: Lebesgue density and Borel measure of
  `Exp-Fr(α, lam; m, σ)`.
* `Papers.arxiv_2506_12743.isProbabilityMeasure_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.cdf_expFrechetMeasure_of_gt`,
  `Papers.arxiv_2506_12743.cdf_expFrechetMeasure_of_le`,
  `Papers.arxiv_2506_12743.cdf_expFrechetMeasure_eq`,
  `Papers.arxiv_2506_12743.expFrechetMeasure_eq_map_add_mul`,
  `Papers.arxiv_2506_12743.expFrechetMeasure_one_eq_frechetScaleMeasure`,
  `Papers.arxiv_2506_12743.isRegularlyVarying_one_sub_cdf_expFrechetMeasure`: normalization, CDF,
  location–scale pushforward, Fréchet specialization, and right-tail regular variation.
* `Papers.arxiv_2506_12743.quantile_expFrechetMeasure_zero_one`,
  `Papers.arxiv_2506_12743.quantile_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.asymLeftFence_expFrechetMeasure_zero_one`,
  `Papers.arxiv_2506_12743.asymLeftFence_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.asymRightFence_expFrechetMeasure_zero_one`,
  `Papers.arxiv_2506_12743.asymRightFence_expFrechetMeasure`: quantiles and asymmetric `p`-fences.
* `Papers.arxiv_2506_12743.expFrechetLeftCutoff`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_eq_zero`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_of_gt_cutoff`,
  `Papers.arxiv_2506_12743.asymLeftOutsideProb_expFrechetMeasure_eq`,
  `Papers.arxiv_2506_12743.asymRightOutsideProb_expFrechetMeasure`,
  `Papers.arxiv_2506_12743.strictAntiOn_lam_asymRightOutsideProb_expFrechetMeasure`: unique
  left-fence cutoff, outside-value probabilities, and strict decrease in `lam`.

## Source correspondence

From `AMEE2025ArXiv.tex` (`arXiv:2506.12743v1`, Section 2,
lines 62–134):

* `\label{EFD}` and surrounding definitions/notes (lines 64–71): `expFrechetPDFReal`,
  `expFrechetPDF`, `expFrechetMeasure`, `expFrechetMeasure_def`, `expFrechetPDF_eq_ofReal`,
  `expFrechetPDFReal_of_pos`, `expFrechetPDFReal_of_le`, `expFrechetPDFReal_nonneg`,
  `measurable_expFrechetPDFReal`, `measurable_expFrechetPDF`, `expFrechetMeasure_of_not_pos`,
  `expFrechetMeasure_Iic`, `ae_gt_expFrechetMeasure`, `nullSingletonClass_expFrechetMeasure`,
  `integrable_expFrechetPDFReal`, `isProbabilityMeasure_expFrechetMeasure`,
  `isProbabilityMeasure_expFrechetMeasure_iff`, `instIsFiniteMeasureExpFrechetMeasure`,
  `cdf_expFrechetMeasure_of_gt`, `cdf_expFrechetMeasure_of_le`, `cdf_expFrechetMeasure_eq`,
  `continuous_cdf_expFrechetMeasure`, `strictMonoOn_cdf_expFrechetMeasure`,
  `hasInfiniteRightEndpoint_cdf_expFrechetMeasure`, `expFrechetMeasure_eq_map_add_mul`,
  `expFrechetMeasure_one_eq_frechetScaleMeasure`, `isEquivalent_one_sub_cdf_expFrechetMeasure`,
  `isRegularlyVarying_one_sub_cdf_expFrechetMeasure`.
* Quantile function and `\label{EFaLF}`, `\label{EFaRF}` (lines 73–85):
  `quantile_expFrechetMeasure_zero_one`, `quantile_expFrechetMeasure`,
  `asymLeftFence_expFrechetMeasure_zero_one`, `asymLeftFence_expFrechetMeasure`,
  `asymRightFence_expFrechetMeasure_zero_one`, `asymRightFence_expFrechetMeasure_zero_one_pos`,
  `asymRightFence_expFrechetMeasure`, `lt_asymRightFence_expFrechetMeasure`.
* Left-fence cutoff and `\label{paL}`, `\label{paR}` (lines 87–114):
  `asymLeftFence_expFrechetMeasure_one_one_one_fourth_neg`,
  `not_exists_uncancelled_left_cutoff_one_one`,
  `asymLeftFence_expFrechetMeasure_zero_one_nonneg_iff`,
  `asymLeftFence_expFrechetMeasure_zero_one_eq_zero_iff`,
  `existsUnique_asymLeftFence_expFrechetMeasure_eq_zero`, `expFrechetLeftCutoff`,
  `expFrechetLeftCutoff_def`, `expFrechetLeftCutoff_of_not_pos`, `expFrechetLeftCutoff_mem_Ioo`,
  `asymLeftFence_expFrechetLeftCutoff`, `asymLeftFence_expFrechetMeasure_leftCutoff`,
  `eq_expFrechetLeftCutoff_of_asymLeftFence_eq_zero`, `expFrechetLeftCutoff_log_eq`,
  `asymLeftFence_expFrechetMeasure_nonpos_iff`, `asymLeftFence_expFrechetMeasure_pos_iff`,
  `asymLeftOutsideProb_expFrechetMeasure_eq_zero`,
  `asymLeftOutsideProb_expFrechetMeasure_of_gt_cutoff`, `asymLeftOutsideProb_expFrechetMeasure_eq`,
  `asymLeftOutsideProb_expFrechetMeasure_pos_iff`,
  `asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div`,
  `asymRightOutsideProb_expFrechetMeasure`, `asymRightOutsideProb_expFrechetMeasure_pos`,
  `strictMonoOn_asymRightOutsideProb_expFrechetMeasure`,
  `asymRightOutsideProb_expFrechetMeasure_lt_one_half`,
  `strictAntiOn_lam_asymRightOutsideProb_expFrechetMeasure`.

## Formalization Notes

* **Algebraic cancellation in the left-fence cutoff condition (Section 2, lines 88–90)**:
  Dividing `((2 - p) / p) * (-log (1 - (1 - p) ^ (1 / α))) ^ (-1 / λ) ≥
  2 * ((1 - p) / p) * (-log (1 - 2 ^ (-1 / α))) ^ (-1 / λ)` by `2 * ((1 - p) / p) > 0` for
  `p ∈ (0, 1 / 2]` cancels `1 / p`, giving `(2 - p) / (2 * (1 - p))` and
  `(2 * (1 - p) / (2 - p)) ^ λ * log (1 - (1 - p) ^ (1 / α)) ≥ log (1 - 2 ^ (-1 / α))`. In
  `arXiv:2506.12743v1` (lines 88–90), an uncancelled factor of `p` is retained as
  `(2 - p) / (2 * p * (1 - p))` and `(2 * p * (1 - p) / (2 - p)) ^ λ`. On `Exp-Fr(1, 1; 0, 1)`,
  `asymLeftFence_expFrechetMeasure_one_one_one_fourth_neg` shows that at `p = 1 / 4` the
  uncancelled inequality holds strictly while `L^A(X, 1 / 4) < 0` and `p_{A,L,1/4}(X) = 0`, and
  `not_exists_uncancelled_left_cutoff_one_one` shows that the uncancelled cutoff equation has no
  solution in `(0, 1 / 2]`. The repaired equivalence and unique root `p₀ ∈ (0, 1 / 2)` are proved
  in `asymLeftFence_expFrechetMeasure_zero_one_nonneg_iff`,
  `existsUnique_asymLeftFence_expFrechetMeasure_eq_zero`, and `expFrechetLeftCutoff_log_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2506_12743

open ProbabilityTheory

/-! ### 1. Lebesgue density and Borel measure -/

section DensityAndMeasure

/-- Real-valued Lebesgue density of the four-parameter Exponentiated Fréchet distribution
`Exp-Fr(α, lam; m, σ)` on `ℝ`, vanishing outside `0 < α ∧ 0 < lam ∧ 0 < σ ∧ m < x`. -/
def expFrechetPDFReal (α lam m σ x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < lam ∧ 0 < σ ∧ m < x then
    (α * lam / σ) * ((x - m) / σ) ^ (-lam - 1) * Real.exp (-(((x - m) / σ) ^ (-lam))) *
      (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ (α - 1)
  else 0

/-- `ℝ≥0∞`-valued Lebesgue density of the Exponentiated Fréchet distribution. -/
def expFrechetPDF (α lam m σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (expFrechetPDFReal α lam m σ x)

/-- Borel measure of the four-parameter Exponentiated Fréchet distribution `Exp-Fr(α, lam; m, σ)`
on `ℝ`, defined via `volume.withDensity` (zero measure when `α ≤ 0`, `lam ≤ 0`, or `σ ≤ 0`). -/
def expFrechetMeasure (α lam m σ : ℝ) : Measure ℝ :=
  volume.withDensity (expFrechetPDF α lam m σ)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.expFrechetMeasure` as `volume.withDensity`. -/
theorem expFrechetMeasure_def (α lam m σ : ℝ) :
    expFrechetMeasure α lam m σ = volume.withDensity (expFrechetPDF α lam m σ) := (rfl)

/-- Explicit unfolding of `Papers.arxiv_2506_12743.expFrechetPDF` via `ENNReal.ofReal`. -/
theorem expFrechetPDF_eq_ofReal (α lam m σ x : ℝ) :
    expFrechetPDF α lam m σ x = ENNReal.ofReal (expFrechetPDFReal α lam m σ x) := (rfl)

@[simp, grind =]
theorem expFrechetPDFReal_of_pos {α lam m σ x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (hx : m < x) :
    expFrechetPDFReal α lam m σ x =
      (α * lam / σ) * ((x - m) / σ) ^ (-lam - 1) * Real.exp (-(((x - m) / σ) ^ (-lam))) *
        (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ (α - 1) := by
  simp [expFrechetPDFReal, hα, hlam, hσ, hx]

@[simp, grind =]
theorem expFrechetPDFReal_of_le {α lam m σ x : ℝ} (hx : x ≤ m) :
    expFrechetPDFReal α lam m σ x = 0 := by
  simp [expFrechetPDFReal, not_lt.mpr hx]

private lemma one_sub_exp_neg_rpow_pos {lam m σ x : ℝ} (hσ : 0 < σ) (hx : m < x) :
    0 < 1 - Real.exp (-(((x - m) / σ) ^ (-lam))) := by
  have hw : 0 < ((x - m) / σ) ^ (-lam) := Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hx) hσ) (-lam)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw))

/-- `Papers.arxiv_2506_12743.expFrechetPDFReal` is everywhere nonnegative. -/
theorem expFrechetPDFReal_nonneg (α lam m σ x : ℝ) : 0 ≤ expFrechetPDFReal α lam m σ x := by
  rw [expFrechetPDFReal]
  split_ifs with h
  · obtain ⟨hα, hlam, hσ, hx⟩ := h
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα.le hlam.le) hσ.le)
      (Real.rpow_nonneg (div_pos (sub_pos.mpr hx) hσ).le _)) (Real.exp_pos _).le)
      (Real.rpow_nonneg (one_sub_exp_neg_rpow_pos hσ hx).le _)
  · exact le_rfl

/-- `Papers.arxiv_2506_12743.expFrechetPDFReal` is Borel measurable in the sample variable. -/
@[fun_prop]
theorem measurable_expFrechetPDFReal (α lam m σ : ℝ) :
    Measurable (expFrechetPDFReal α lam m σ) := by
  unfold expFrechetPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- `Papers.arxiv_2506_12743.expFrechetPDF` is Borel measurable in the sample variable. -/
@[fun_prop]
theorem measurable_expFrechetPDF (α lam m σ : ℝ) : Measurable (expFrechetPDF α lam m σ) :=
  (measurable_expFrechetPDFReal α lam m σ).ennreal_ofReal

/-- When `¬ (0 < α ∧ 0 < lam ∧ 0 < σ)`, `expFrechetMeasure α lam m σ` is the zero measure. -/
@[simp]
theorem expFrechetMeasure_of_not_pos {α lam σ : ℝ} (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < σ)) (m : ℝ) :
    expFrechetMeasure α lam m σ = 0 := by
  have hpdf : expFrechetPDF α lam m σ = 0 := by
    funext x; simp only [expFrechetPDF, expFrechetPDFReal]
    rw [ite_eq_right (fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩), ENNReal.ofReal_zero]; rfl
  rw [expFrechetMeasure_def, hpdf, withDensity_zero]

/-- Every Exponentiated Fréchet measure assigns zero mass to `(-∞, m]`. -/
@[simp, grind =]
theorem expFrechetMeasure_Iic (α lam m σ : ℝ) : expFrechetMeasure α lam m σ (Set.Iic m) = 0 := by
  rw [expFrechetMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simp only [Pi.zero_apply, expFrechetPDF_eq_ofReal, expFrechetPDFReal_of_le hy,
    ENNReal.ofReal_zero]

/-- Every Exponentiated Fréchet measure is concentrated strictly above `m`. -/
theorem ae_gt_expFrechetMeasure (α lam m σ : ℝ) :
    ∀ᵐ x ∂expFrechetMeasure α lam m σ, m < x := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using expFrechetMeasure_Iic α lam m σ

/-- Every Exponentiated Fréchet measure has null singletons (is atomless). -/
instance nullSingletonClass_expFrechetMeasure (α lam m σ : ℝ) :
    NullSingletonClass (expFrechetMeasure α lam m σ) := by
  rw [expFrechetMeasure_def]; infer_instance

end DensityAndMeasure

/-! ### 2. Antiderivative, normalization, and cumulative distribution function -/

section NormalizationAndCdf

private def expFrechetAuxCDF (α lam m σ t : ℝ) : ℝ :=
  if m < t then 1 - (1 - Real.exp (-(((t - m) / σ) ^ (-lam)))) ^ α else 0

private lemma hasDerivAt_expFrechetAuxCDF {α lam m σ t : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (ht : m < t) :
    HasDerivAt (expFrechetAuxCDF α lam m σ) (expFrechetPDFReal α lam m σ t) t := by
  have hz : 0 < (t - m) / σ := div_pos (sub_pos.mpr ht) hσ
  have hv : 0 < 1 - Real.exp (-(((t - m) / σ) ^ (-lam))) := one_sub_exp_neg_rpow_pos hσ ht
  have h1 := ((hasDerivAt_id t).sub_const m).div_const σ
  have h2 := h1.rpow_const (p := -lam) (Or.inl hz.ne')
  have h3 := (hasDerivAt_const t (1 : ℝ)).sub h2.neg.exp
  have h4 := (hasDerivAt_const t (1 : ℝ)).sub (h3.rpow_const (p := α) (Or.inl hv.ne'))
  have hraw : HasDerivAt (fun u : ℝ ↦ 1 - (1 - Real.exp (-(((u - m) / σ) ^ (-lam)))) ^ α)
      (expFrechetPDFReal α lam m σ t) t := by
    rw [expFrechetPDFReal_of_pos hα hlam hσ ht]
    refine h4.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.neg_apply, id_eq]
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact ite_eq_left hu

private lemma tendsto_expFrechetAuxCDF_nhdsGT {α lam m σ : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) :
    Tendsto (expFrechetAuxCDF α lam m σ) (𝓝[>] m) (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ (t - m) / σ) (𝓝[>] m) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ (t - m) / σ).tendsto m).mono_left
            nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : m < t)
           exact div_pos (sub_pos.mpr ht) hσ⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-((((t - m) / σ)⁻¹) ^ lam))) (𝓝[>] m) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hlam).comp (tendsto_inv_nhdsGT_zero.comp hdiv))
  have hsub1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-((((t - m) / σ)⁻¹) ^ lam))) (𝓝[>] m) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have hrpow : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-((((t - m) / σ)⁻¹) ^ lam))) ^ α)
      (𝓝[>] m) (𝓝 1) := by
    simpa [Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hsub1)
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.exp (-((((t - m) / σ)⁻¹) ^ lam))) ^ α)
      (𝓝[>] m) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : m < t)
  have hz : 0 ≤ (t - m) / σ := (div_pos (sub_pos.mpr ht) hσ).le
  simp only [expFrechetAuxCDF, ite_eq_left ht]
  rw [Real.inv_rpow hz, Real.rpow_neg hz]

private lemma continuousWithinAt_expFrechetAuxCDF_Ici {α lam m σ : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) :
    ContinuousWithinAt (expFrechetAuxCDF α lam m σ) (Set.Ici m) m := by
  have hm : expFrechetAuxCDF α lam m σ m = 0 := by simp [expFrechetAuxCDF]
  have hIci : Set.Ici m = insert m (Set.Ioi m) := by
    ext t; simp [le_iff_eq_or_lt]
  rw [ContinuousWithinAt, hm, hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [hm] using tendsto_pure_nhds (expFrechetAuxCDF α lam m σ) m,
    tendsto_expFrechetAuxCDF_nhdsGT hlam hσ⟩

private lemma tendsto_expFrechetAuxCDF_atTop {α lam m σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) :
    Tendsto (expFrechetAuxCDF α lam m σ) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun t : ℝ ↦ (t - m) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hσ
  have hpow : Tendsto (fun t : ℝ ↦ -(((t - m) / σ) ^ (-lam))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hlam).comp hdiv).neg
  have hexp : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(((t - m) / σ) ^ (-lam)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto 0).comp hpow)
  have hrpow : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-(((t - m) / σ) ^ (-lam)))) ^ α)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hexp)
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (1 - Real.exp (-(((t - m) / σ) ^ (-lam)))) ^ α)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop m] with t ht
  exact (ite_eq_left ht).symm

/-- `Papers.arxiv_2506_12743.expFrechetPDFReal` is Lebesgue integrable on `ℝ` for all real
parameters. -/
theorem integrable_expFrechetPDFReal (α lam m σ : ℝ) :
    Integrable (expFrechetPDFReal α lam m σ) := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < σ
  · obtain ⟨hα, hlam, hσ⟩ := h
    have hIoi : IntegrableOn (expFrechetPDFReal α lam m σ) (Set.Ioi m) :=
      integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_expFrechetAuxCDF_Ici hlam hσ)
        (fun t ht ↦ hasDerivAt_expFrechetAuxCDF hα hlam hσ ht)
        (fun t _ ↦ expFrechetPDFReal_nonneg α lam m σ t)
        (tendsto_expFrechetAuxCDF_atTop hα hlam hσ)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'; exact hy (expFrechetPDFReal_of_le (not_lt.mp hy'))
  · have hzero : expFrechetPDFReal α lam m σ = fun _ ↦ 0 := by
      funext y; simp only [expFrechetPDFReal]
      rw [ite_eq_right (fun hy ↦ h ⟨hy.1, hy.2.1, hy.2.2.1⟩)]
    rw [hzero]; exact integrable_zero ℝ ℝ volume

private lemma integral_expFrechetPDFReal_Ioc {α lam m σ x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (hx : m < x) :
    ∫ t in Set.Ioc m x, expFrechetPDFReal α lam m σ t =
      1 - (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ α := by
  have hcont : ContinuousOn (expFrechetAuxCDF α lam m σ) (Set.Icc m x) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hmt
    · exact (continuousWithinAt_expFrechetAuxCDF_Ici hlam hσ).mono Icc_subset_Ici_self
    · exact (hasDerivAt_expFrechetAuxCDF hα hlam hσ hmt).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo m x,
      HasDerivAt (expFrechetAuxCDF α lam m σ) (expFrechetPDFReal α lam m σ t) t :=
    fun t ht ↦ hasDerivAt_expFrechetAuxCDF hα hlam hσ ht.1
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv
      (integrable_expFrechetPDFReal α lam m σ).intervalIntegrable]
  simp [expFrechetAuxCDF, hx]

private lemma lintegral_expFrechetPDF_eq_one {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    ∫⁻ t, expFrechetPDF α lam m σ t = 1 := by
  have hint1 : ∫ t, expFrechetPDFReal α lam m σ t = 1 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi m)
        (fun t ht ↦ expFrechetPDFReal_of_le (not_lt.mp ht)),
      integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_expFrechetAuxCDF_Ici hlam hσ)
        (fun t ht ↦ hasDerivAt_expFrechetAuxCDF hα hlam hσ ht)
        (fun t _ ↦ expFrechetPDFReal_nonneg α lam m σ t)
        (tendsto_expFrechetAuxCDF_atTop hα hlam hσ)]
    simp [expFrechetAuxCDF]
  simp_rw [expFrechetPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_expFrechetPDFReal α lam m σ)
      (ae_of_all _ fun t ↦ expFrechetPDFReal_nonneg α lam m σ t), hint1, ENNReal.ofReal_one]

/-- For `0 < α`, `0 < lam`, and `0 < σ`, `expFrechetMeasure α lam m σ` is a probability measure. -/
theorem isProbabilityMeasure_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    IsProbabilityMeasure (expFrechetMeasure α lam m σ) := by
  constructor
  rw [expFrechetMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_expFrechetPDF_eq_one hα hlam hσ m]

@[simp]
theorem isProbabilityMeasure_expFrechetMeasure_iff {α lam m σ : ℝ} :
    IsProbabilityMeasure (expFrechetMeasure α lam m σ) ↔ 0 < α ∧ 0 < lam ∧ 0 < σ := by
  refine ⟨fun hp ↦ ?_, fun ⟨hα, hlam, hσ⟩ ↦ isProbabilityMeasure_expFrechetMeasure hα hlam hσ m⟩
  by_contra h
  rw [expFrechetMeasure_of_not_pos h m] at hp
  exact zero_ne_one (@IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp)

/-- Every Exponentiated Fréchet measure is finite (including the zero measure at invalid
parameters). -/
instance instIsFiniteMeasureExpFrechetMeasure (α lam m σ : ℝ) :
    IsFiniteMeasure (expFrechetMeasure α lam m σ) := by
  by_cases h : 0 < α ∧ 0 < lam ∧ 0 < σ
  · let _ := isProbabilityMeasure_expFrechetMeasure h.1 h.2.1 h.2.2 m
    infer_instance
  · rw [expFrechetMeasure_of_not_pos h m]; infer_instance

private lemma measureReal_expFrechetMeasure (α lam m σ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (expFrechetMeasure α lam m σ).real S = ∫ y in S, expFrechetPDFReal α lam m σ y := by
  rw [expFrechetMeasure_def, Measure.real, withDensity_apply _ hS]
  simp_rw [expFrechetPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_expFrechetPDFReal α lam m σ).integrableOn
    (ae_of_all _ (expFrechetPDFReal_nonneg α lam m σ)),
    ENNReal.toReal_ofReal (integral_nonneg (expFrechetPDFReal_nonneg α lam m σ))]

/-- Above `m < x`, the CDF of `expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) equals
`1 - (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ α`. -/
theorem cdf_expFrechetMeasure_of_gt {α lam m σ x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (hx : m < x) :
    cdf (expFrechetMeasure α lam m σ) x =
      1 - (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ α := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  rw [cdf_eq_real, measureReal_expFrechetMeasure α lam m σ measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic hx.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_expFrechetPDFReal α lam m σ).integrableOn
      (integrable_expFrechetPDFReal α lam m σ).integrableOn]
  have hzero : ∫ y in Set.Iic m, expFrechetPDFReal α lam m σ y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      expFrechetPDFReal_of_le hy)
  rw [hzero, zero_add, integral_expFrechetPDFReal_Ioc hα hlam hσ hx]

/-- On `(-∞, m]`, the CDF of `expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`)
vanishes. -/
theorem cdf_expFrechetMeasure_of_le {α lam m σ x : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (hx : x ≤ m) :
    cdf (expFrechetMeasure α lam m σ) x = 0 := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  rw [cdf_eq_real, measureReal_expFrechetMeasure α lam m σ measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    expFrechetPDFReal_of_le (hy.trans hx))

/-- Closed-form CDF of `expFrechetMeasure α lam m σ` on `ℝ` (`0 < α`, `0 < lam`, `0 < σ`). -/
theorem cdf_expFrechetMeasure_eq {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m x : ℝ) :
    cdf (expFrechetMeasure α lam m σ) x =
      if x ≤ m then 0 else 1 - (1 - Real.exp (-(((x - m) / σ) ^ (-lam)))) ^ α := by
  split_ifs with hx
  · exact cdf_expFrechetMeasure_of_le hα hlam hσ hx
  · exact cdf_expFrechetMeasure_of_gt hα hlam hσ (not_le.mp hx)

/-- For `0 < α`, `0 < lam`, and `0 < σ`, `cdf (expFrechetMeasure α lam m σ)` is continuous. -/
theorem continuous_cdf_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    Continuous (cdf (expFrechetMeasure α lam m σ)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  exact Measure.continuous_cdf_of_noAtoms (expFrechetMeasure α lam m σ)

/-- For `0 < α`, `0 < lam`, and `0 < σ`, `cdf (expFrechetMeasure α lam m σ)` is strictly
increasing on `(m, ∞)`. -/
theorem strictMonoOn_cdf_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    StrictMonoOn (cdf (expFrechetMeasure α lam m σ)) (Set.Ioi m) := by
  intro x hx y hy hxy
  rw [cdf_expFrechetMeasure_of_gt hα hlam hσ hx, cdf_expFrechetMeasure_of_gt hα hlam hσ hy]
  have hzx : 0 < (x - m) / σ := div_pos (sub_pos.mpr hx) hσ
  have hz_lt : (x - m) / σ < (y - m) / σ := div_lt_div_of_pos_right (sub_lt_sub_right hxy m) hσ
  have hw_lt : ((y - m) / σ) ^ (-lam) < ((x - m) / σ) ^ (-lam) :=
    Real.rpow_lt_rpow_of_neg hzx hz_lt (neg_lt_zero.mpr hlam)
  have hv_lt : 1 - Real.exp (-(((y - m) / σ) ^ (-lam))) <
      1 - Real.exp (-(((x - m) / σ) ^ (-lam))) :=
    sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg hw_lt)) 1
  exact sub_lt_sub_left (Real.rpow_lt_rpow (one_sub_exp_neg_rpow_pos hσ hy).le hv_lt hα) 1

/-- Every valid Exponentiated Fréchet CDF has an infinite right endpoint. -/
theorem hasInfiniteRightEndpoint_cdf_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    HasInfiniteRightEndpoint (cdf (expFrechetMeasure α lam m σ)) := by
  refine hasInfiniteRightEndpoint_iff.mpr fun x ↦ ?_
  rcases le_or_gt x m with hx | hx
  · rw [cdf_expFrechetMeasure_of_le hα hlam hσ hx]; exact zero_lt_one
  · rw [cdf_expFrechetMeasure_of_gt hα hlam hσ hx]
    exact sub_lt_self 1 (Real.rpow_pos_of_pos (one_sub_exp_neg_rpow_pos hσ hx) α)

end NormalizationAndCdf

/-! ### 3. Location–scale pushforward, Fréchet special case, and right-tail regular variation -/

section BridgesAndTail

/-- Location–scale pushforward representation: for `0 < α`, `0 < lam`, and `0 < σ`,
`expFrechetMeasure α lam m σ` is the pushforward of `expFrechetMeasure α lam 0 1` under
`x ↦ m + σ * x`. -/
theorem expFrechetMeasure_eq_map_add_mul {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    expFrechetMeasure α lam m σ = (expFrechetMeasure α lam 0 1).map (fun x ↦ m + σ * x) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  let _ : IsProbabilityMeasure ((expFrechetMeasure α lam 0 1).map (fun x ↦ m + σ * x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun x : ℝ ↦ m + σ * x).aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  have hpre : (fun y : ℝ ↦ m + σ * y) ⁻¹' Set.Iic x = Set.Iic ((x - m) / σ) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iic, ← le_sub_iff_add_le', le_div_iff₀' hσ]
  rw [Measure.cdf_map _ _ (by fun_prop), hpre, ← cdf_eq_real,
    cdf_expFrechetMeasure_eq hα hlam hσ m x,
    cdf_expFrechetMeasure_eq hα hlam one_pos 0 ((x - m) / σ), sub_zero, div_one]
  have hle_iff : (x - m) / σ ≤ 0 ↔ x ≤ m := by rw [div_le_iff₀ hσ, zero_mul, sub_nonpos]
  simp only [hle_iff]

/-- At `α = 1` and `m = 0` (`0 < lam`, `0 < σ`), `expFrechetMeasure 1 lam 0 σ` equals
`ProbabilityTheory.frechetScaleMeasure lam σ`. -/
theorem expFrechetMeasure_one_eq_frechetScaleMeasure {lam σ : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    expFrechetMeasure 1 lam 0 σ = frechetScaleMeasure lam σ := by
  let _ := isProbabilityMeasure_expFrechetMeasure one_pos hlam hσ 0
  let _ := isProbabilityMeasure_frechetScaleMeasure hlam hσ
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_expFrechetMeasure_eq one_pos hlam hσ 0 x, cdf_frechetScaleMeasure_eq hlam hσ x]
  split_ifs with hx
  · rfl
  · rw [sub_zero, Real.rpow_one, sub_sub_cancel]

/-- Exact power-law right-tail asymptotic equivalence: for `0 < α`, `0 < lam`, `0 < σ`, and
`m : ℝ`, `1 - cdf (expFrechetMeasure α lam m σ) x ~[atTop] σ ^ (α * lam) * x ^ (-(α * lam))`. -/
theorem isEquivalent_one_sub_cdf_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    (fun x ↦ 1 - cdf (expFrechetMeasure α lam m σ) x) ~[atTop]
      (fun x ↦ σ ^ (α * lam) * x ^ (-(α * lam))) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)).neg.exp).congr_deriv
      (by norm_num)
  have hslope : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  let u : ℝ → ℝ := fun x ↦ ((x - m) / σ) ^ (-lam)
  have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_rpow_neg_atTop hlam).comp
          ((tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hσ),
        (eventually_gt_atTop m).mono fun x hx ↦
          (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hx) hσ) (-lam)).ne'⟩
  have h1 : Tendsto (fun x ↦ (1 - Real.exp (-u x)) / u x) atTop (𝓝 1) := hslope.comp hu_nhds
  have hshift : Tendsto (fun x : ℝ ↦ ((x - m) / x) ^ (-lam)) atTop (𝓝 1) := by
    have hlin : Tendsto (fun x : ℝ ↦ 1 - m / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
    have hr := (Real.continuousAt_rpow_const 1 (-lam) (Or.inl one_ne_zero)).tendsto.comp hlin
    rw [Function.comp_def, Real.one_rpow] at hr
    refine hr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [sub_div, div_self hx.ne']
  have hprod : Tendsto (fun x ↦ ((1 - Real.exp (-u x)) / (σ ^ lam * x ^ (-lam))) ^ α)
      atTop (𝓝 1) := by
    have hm1 : Tendsto (fun x ↦ ((1 - Real.exp (-u x)) / u x) * (((x - m) / x) ^ (-lam)))
        atTop (𝓝 1) := by simpa using h1.mul hshift
    have hm2 : Tendsto (fun x ↦ (1 - Real.exp (-u x)) / (σ ^ lam * x ^ (-lam))) atTop (𝓝 1) := by
      refine hm1.congr' ((eventually_gt_atTop (max m 0)).mono fun x hx ↦ ?_)
      dsimp only
      have hxm : 0 < x - m := sub_pos.mpr ((le_max_left m 0).trans_lt hx)
      have hx0 : 0 < x := (le_max_right m 0).trans_lt hx
      have hu_eq : u x = σ ^ lam * (x - m) ^ (-lam) := by
        dsimp only [u]
        rw [Real.div_rpow hxm.le hσ.le, Real.rpow_neg hσ.le, div_inv_eq_mul, mul_comm]
      rw [Real.div_rpow hxm.le hx0.le]
      nth_rw 2 [hu_eq]
      field_simp [(Real.rpow_pos_of_pos hσ lam).ne', (Real.rpow_pos_of_pos hxm (-lam)).ne',
        (Real.rpow_pos_of_pos hx0 (-lam)).ne']
    simpa [Function.comp_def] using
      ((Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hm2)
  have hne : ∀ᶠ x in atTop, σ ^ (α * lam) * x ^ (-(α * lam)) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      (mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos hx _)).ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr (hprod.congr' ?_)
  filter_upwards [eventually_gt_atTop (max m 0)] with x hx
  have hxm : m < x := (le_max_left m 0).trans_lt hx
  have hx0 : 0 < x := (le_max_right m 0).trans_lt hx
  have hnum_nn : 0 ≤ 1 - Real.exp (-u x) := (one_sub_exp_neg_rpow_pos hσ hxm).le
  have hden_nn : 0 ≤ σ ^ lam * x ^ (-lam) :=
    mul_nonneg (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg hx0.le _)
  simp only [Pi.div_apply]
  rw [cdf_expFrechetMeasure_of_gt hα hlam hσ hxm, sub_sub_cancel,
    Real.div_rpow hnum_nn hden_nn,
    Real.mul_rpow (Real.rpow_nonneg hσ.le _) (Real.rpow_nonneg hx0.le _),
    ← Real.rpow_mul hσ.le, ← Real.rpow_mul hx0.le, mul_comm lam α,
    show -lam * α = -(α * lam) by ring]

/-- The right tail `x ↦ 1 - cdf (expFrechetMeasure α lam m σ) x` (`0 < α`, `0 < lam`, `0 < σ`) is
regularly varying at `+∞` with index `-(α * lam)`. -/
theorem isRegularlyVarying_one_sub_cdf_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    Asymptotics.IsRegularlyVarying (fun x ↦ 1 - cdf (expFrechetMeasure α lam m σ) x)
      (-(α * lam)) := by
  have hbase : Asymptotics.IsRegularlyVarying
      (fun x : ℝ ↦ σ ^ (α * lam) * x ^ (-(α * lam))) (-(α * lam)) := by
    simpa only [zero_add] using
      (Asymptotics.isSlowlyVarying_const
        (Real.rpow_pos_of_pos hσ (α * lam))).isRegularlyVarying.mul
        (Asymptotics.isRegularlyVarying_rpow (-(α * lam)))
  exact hbase.of_isEquivalent (isEquivalent_one_sub_cdf_expFrechetMeasure hα hlam hσ m)

end BridgesAndTail

/-! ### 4. Quantile function and theoretical asymmetric `p`-fences -/

section QuantileAndFences

private lemma one_sub_rpow_inv_mem_Ioo {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    1 - u ^ (1 / α) ∈ Set.Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hα)),
    sub_lt_self 1 (Real.rpow_pos_of_pos hu.1 _)⟩

private lemma neg_log_one_sub_rpow_pos {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 1) :
    0 < -Real.log (1 - u ^ (1 / α)) :=
  neg_pos.mpr (Real.log_neg (one_sub_rpow_inv_mem_Ioo hα hu).1 (one_sub_rpow_inv_mem_Ioo hα hu).2)

private lemma two_rpow_neg_inv_eq {α : ℝ} :
    (1 - (1 / 2 : ℝ)) ^ (1 / α) = (2 : ℝ) ^ (-1 / α) := by
  rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two, neg_div]

private lemma neg_log_one_sub_two_rpow_pos {α : ℝ} (hα : 0 < α) :
    0 < -Real.log (1 - (2 : ℝ) ^ (-1 / α)) := by
  rw [← two_rpow_neg_inv_eq]; exact neg_log_one_sub_rpow_pos hα ⟨by norm_num, by norm_num⟩

private lemma strictMonoOn_cdf_preimage_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    StrictMonoOn (cdf (expFrechetMeasure α lam 0 1))
      (cdf (expFrechetMeasure α lam 0 1) ⁻¹' Set.Ioo 0 1) := by
  refine (strictMonoOn_cdf_expFrechetMeasure hα hlam one_pos 0).mono fun x hx ↦ ?_
  by_contra hle
  rw [Set.mem_preimage, cdf_expFrechetMeasure_of_le hα hlam one_pos (not_lt.mp hle)] at hx
  exact hx.1.false

/-- Quantile function of `expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`) on `p ∈ (0, 1)`. -/
theorem quantile_expFrechetMeasure_zero_one {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioo 0 1) :
    (expFrechetMeasure α lam 0 1).quantile p =
      (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) := by
  have h1p : 1 - p ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hm := one_sub_rpow_inv_mem_Ioo hα h1p
  have hnlog : 0 < -Real.log (1 - (1 - p) ^ (1 / α)) := neg_log_one_sub_rpow_pos hα h1p
  let q : ℝ := (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam)
  have hcdf : cdf (expFrechetMeasure α lam 0 1) q = p := by
    rw [cdf_expFrechetMeasure_of_gt hα hlam one_pos (Real.rpow_pos_of_pos hnlog _), sub_zero,
      div_one]
    have hq_pow : q ^ (-lam) = -Real.log (1 - (1 - p) ^ (1 / α)) := by
      dsimp only [q]
      rw [← Real.rpow_mul hnlog.le, show (-1 / lam) * (-lam) = 1 by field_simp [hlam.ne'],
        Real.rpow_one]
    rw [hq_pow, neg_neg, Real.exp_log hm.1, sub_sub_cancel, ← Real.rpow_mul h1p.1.le,
      one_div_mul_cancel hα.ne', Real.rpow_one, sub_sub_cancel]
  exact (expFrechetMeasure α lam 0 1).quantile_eq_of_cdf_eq
    (strictMonoOn_cdf_preimage_Ioo hα hlam) hcdf hp

/-- Quantile function of `expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) on
`p ∈ (0, 1)`. -/
theorem quantile_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    (expFrechetMeasure α lam m σ).quantile p =
      m + σ * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, quantile_map_add_mul _ m hσ hp,
    quantile_expFrechetMeasure_zero_one hα hlam hp]

/-- Theoretical asymmetric left `p`-fence of `expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`)
for `p ∈ (0, 1 / 2]`. -/
theorem asymLeftFence_expFrechetMeasure_zero_one {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence (expFrechetMeasure α lam 0 1) p =
      ((2 - p) / p) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam) := by
  rw [asymLeftFence_eq_sub _ hp.1.ne',
    quantile_expFrechetMeasure_zero_one hα hlam ⟨hp.1, hp.2.trans_lt (by norm_num)⟩,
    quantile_expFrechetMeasure_zero_one hα hlam ⟨by norm_num, by norm_num⟩, two_rpow_neg_inv_eq]

/-- Theoretical asymmetric left `p`-fence of `expFrechetMeasure α lam m σ`
(`0 < α`, `0 < lam`, `0 < σ`) for `p ∈ (0, 1 / 2]`. -/
theorem asymLeftFence_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence (expFrechetMeasure α lam m σ) p =
      m + σ * (((2 - p) / p) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymLeftFence_map_add_mul _ m hσ hp,
    asymLeftFence_expFrechetMeasure_zero_one hα hlam hp]

/-- Theoretical asymmetric right `p`-fence of `expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`)
for `p ∈ (0, 1 / 2]`. -/
theorem asymRightFence_expFrechetMeasure_zero_one {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightFence (expFrechetMeasure α lam 0 1) p =
      ((2 - p) / p) * (-Real.log (1 - p ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam) := by
  rw [asymRightFence_eq_sub _ hp.1.ne',
    quantile_expFrechetMeasure_zero_one hα hlam ⟨by linarith [hp.2], by linarith [hp.1]⟩,
    sub_sub_cancel, quantile_expFrechetMeasure_zero_one hα hlam ⟨by norm_num, by norm_num⟩,
    two_rpow_neg_inv_eq]

/-- For `0 < α`, `0 < lam`, and `p ∈ (0, 1 / 2]`, `asymRightFence (expFrechetMeasure α lam 0 1) p`
is strictly positive. -/
theorem asymRightFence_expFrechetMeasure_zero_one_pos {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    0 < asymRightFence (expFrechetMeasure α lam 0 1) p := by
  have hmed_pos : 0 < (expFrechetMeasure α lam 0 1).quantile (1 / 2) := by
    rw [quantile_expFrechetMeasure_zero_one hα hlam ⟨by norm_num, by norm_num⟩, two_rpow_neg_inv_eq]
    exact Real.rpow_pos_of_pos (neg_log_one_sub_two_rpow_pos hα) _
  exact hmed_pos.trans_le (quantile_one_half_le_asymRightFence _ hp)

/-- Theoretical asymmetric right `p`-fence of `expFrechetMeasure α lam m σ`
(`0 < α`, `0 < lam`, `0 < σ`) for `p ∈ (0, 1 / 2]`. -/
theorem asymRightFence_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightFence (expFrechetMeasure α lam m σ) p =
      m + σ * (((2 - p) / p) * (-Real.log (1 - p ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) * (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymRightFence_map_add_mul _ m hσ hp,
    asymRightFence_expFrechetMeasure_zero_one hα hlam hp]

/-- For `0 < α`, `0 < lam`, `0 < σ`, and `p ∈ (0, 1 / 2]`, the asymmetric right `p`-fence of
`expFrechetMeasure α lam m σ` lies strictly above `m`. -/
theorem lt_asymRightFence_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    m < asymRightFence (expFrechetMeasure α lam m σ) p := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymRightFence_map_add_mul _ m hσ hp]
  linarith [mul_pos hσ (asymRightFence_expFrechetMeasure_zero_one_pos hα hlam hp)]

end QuantileAndFences

/-! ### 5. Left-fence sign cutoff, discrepancy counterexamples, and left outside probabilities -/

section LeftCutoffAndOutsideProb

/-- Standing-assumption counterexample on `expFrechetMeasure 1 1 0 1` at `p = 1 / 4 ∈ (0, 1 / 2]`:
the asymmetric left fence is strictly negative and the asymmetric left outside probability is zero,
while the uncancelled inequality with factor `p` holds strictly. -/
theorem asymLeftFence_expFrechetMeasure_one_one_one_fourth_neg :
    asymLeftFence (expFrechetMeasure 1 1 0 1) (1 / 4) < 0 ∧
      asymLeftOutsideProb (expFrechetMeasure 1 1 0 1) (1 / 4) = 0 ∧
      Real.log (1 - (2 : ℝ) ^ (-1 / (1 : ℝ))) <
        (2 * (1 / 4) * (1 - 1 / 4) / (2 - 1 / 4)) ^ (1 : ℝ) *
          Real.log (1 - (1 - 1 / 4) ^ (1 / (1 : ℝ))) := by
  have hp : (1 / 4 : ℝ) ∈ Set.Ioc 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_quarter : Real.log (1 - (1 - (1 / 4 : ℝ)) ^ (1 / (1 : ℝ))) = -2 * Real.log 2 := by
    rw [div_self one_ne_zero, Real.rpow_one,
      show (1 - (1 - (1 / 4 : ℝ))) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have hlog_half : Real.log (1 - (2 : ℝ) ^ (-1 / (1 : ℝ))) = -Real.log 2 := by
    rw [show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
      show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hfence : asymLeftFence (expFrechetMeasure 1 1 0 1) (1 / 4) < 0 := by
    rw [asymLeftFence_expFrechetMeasure_zero_one one_pos one_pos hp, hlog_quarter, hlog_half,
      show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have hval : ((2 - (1 / 4 : ℝ)) / (1 / 4)) * (-(-2 * Real.log 2))⁻¹ -
        2 * ((1 - (1 / 4 : ℝ)) / (1 / 4)) * (- -Real.log 2)⁻¹ = -(5 / 2) / Real.log 2 := by
      field_simp [hlog2.ne']; ring
    rw [hval]; exact div_neg_of_neg_of_pos (by norm_num) hlog2
  have hprob : asymLeftOutsideProb (expFrechetMeasure 1 1 0 1) (1 / 4) = 0 := by
    let _ := isProbabilityMeasure_expFrechetMeasure one_pos one_pos one_pos 0
    rw [asymLeftOutsideProb_eq_cdf_of_continuous _
      (continuous_cdf_expFrechetMeasure one_pos one_pos one_pos 0)]
    exact cdf_expFrechetMeasure_of_le one_pos one_pos one_pos hfence.le
  refine ⟨hfence, hprob, ?_⟩
  rw [hlog_half, hlog_quarter, Real.rpow_one]; linarith

/-- On `expFrechetMeasure 1 1 0 1`, the uncancelled cutoff equation
`(2 * p * (1 - p) / (2 - p)) ^ 1 * log (1 - (1 - p) ^ (1 / 1)) = log (1 - 2 ^ (-1 / 1))` has no
solution in `(0, 1 / 2]`. -/
theorem not_exists_uncancelled_left_cutoff_one_one :
    ¬ ∃ p ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (2 * p * (1 - p) / (2 - p)) ^ (1 : ℝ) * Real.log (1 - (1 - p) ^ (1 / (1 : ℝ))) =
        Real.log (1 - (2 : ℝ) ^ (-1 / (1 : ℝ))) := by
  rintro ⟨p, hp, heq⟩
  rw [Real.rpow_one, div_self one_ne_zero, Real.rpow_one, sub_sub_cancel,
    show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
    show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at heq
  have h2p : 0 < 2 - p := by linarith [hp.2]
  have heq' : 2 * p * (1 - p) * (-Real.log p) = (2 - p) * Real.log 2 := by
    have hmul := (div_eq_iff h2p.ne').mp
      (show (2 * p * (1 - p) * Real.log p) / (2 - p) = -Real.log 2 by
        rwa [div_mul_eq_mul_div] at heq)
    linarith
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos two_pos hp.1))
  rw [Real.log_inv, Real.log_mul two_pos.ne' hp.1.ne'] at hlog_inv
  have hp_log : 2 * p * (-Real.log p) ≤ 1 - 2 * p + 2 * p * Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_left hlog_inv (mul_pos two_pos hp.1).le
    rw [mul_sub, mul_inv_cancel₀ (mul_pos two_pos hp.1).ne'] at hm; linarith
  have hprod_le : 2 * p * (1 - p) * (-Real.log p) ≤
      (1 - p) * (1 - 2 * p + 2 * p * Real.log 2) := by
    linarith [mul_le_mul_of_nonneg_left hp_log (by linarith [hp.2] : 0 ≤ 1 - p)]
  have hdiff : (2 - p) * Real.log 2 - (1 - p) * (1 - 2 * p + 2 * p * Real.log 2) =
      (2 * Real.log 2 - 1) + p * (1 - Real.log 2) * (3 - 2 * p) := by ring
  have hpos_part : 0 < p * (1 - Real.log 2) * (3 - 2 * p) :=
    mul_pos (mul_pos hp.1 (by linarith [Real.log_two_lt_d9])) (by linarith [hp.2])
  linarith [Real.log_two_gt_d9]

private lemma asymLeftFence_zero_one_factor_and_rpow {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    let A := (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)
    let B := ((2 - p) / (2 * (1 - p))) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam)
    0 < A ∧ 0 < B ∧
      asymLeftFence (expFrechetMeasure α lam 0 1) p = 2 * ((1 - p) / p) * (B - A) ∧
      A ^ (-lam) = -Real.log (1 - (2 : ℝ) ^ (-1 / α)) ∧
      B ^ (-lam) = (2 * (1 - p) / (2 - p)) ^ lam * (-Real.log (1 - (1 - p) ^ (1 / α))) := by
  have h1p : 1 - p ∈ Set.Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hup : 0 < -Real.log (1 - (1 - p) ^ (1 / α)) := neg_log_one_sub_rpow_pos hα h1p
  have huh : 0 < -Real.log (1 - (2 : ℝ) ^ (-1 / α)) := neg_log_one_sub_two_rpow_pos hα
  have h2p_pos : 0 < 2 - p := by linarith [hp.2]
  have hc_div : 0 < (2 - p) / (2 * (1 - p)) := div_pos h2p_pos (mul_pos two_pos h1p.1)
  refine ⟨Real.rpow_pos_of_pos huh _, mul_pos hc_div (Real.rpow_pos_of_pos hup _), ?_, ?_, ?_⟩
  · rw [asymLeftFence_expFrechetMeasure_zero_one hα hlam hp]
    field_simp [hp.1.ne', h1p.1.ne']
  · rw [← Real.rpow_mul huh.le, show (-1 / lam) * (-lam) = 1 by field_simp [hlam.ne'],
      Real.rpow_one]
  · rw [Real.mul_rpow hc_div.le (Real.rpow_nonneg hup.le _),
      ← Real.rpow_mul hup.le, show (-1 / lam) * (-lam) = 1 by field_simp [hlam.ne'], Real.rpow_one,
      Real.rpow_neg hc_div.le, ← Real.inv_rpow hc_div.le, inv_div]

/-- Repaired logarithmic characterization of left-fence nonnegativity on `(0, 1 / 2]` for
`expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`). -/
theorem asymLeftFence_expFrechetMeasure_zero_one_nonneg_iff {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    0 ≤ asymLeftFence (expFrechetMeasure α lam 0 1) p ↔
      Real.log (1 - (2 : ℝ) ^ (-1 / α)) ≤
        (2 * (1 - p) / (2 - p)) ^ lam * Real.log (1 - (1 - p) ^ (1 / α)) := by
  obtain ⟨hA_pos, hB_pos, hfac, hA_pow, hB_pow⟩ :=
    asymLeftFence_zero_one_factor_and_rpow hα hlam hp
  have hc_pos : 0 < 2 * ((1 - p) / p) := mul_pos two_pos (div_pos (by linarith [hp.2]) hp.1)
  rw [hfac, mul_nonneg_iff_of_pos_left hc_pos, sub_nonneg]
  have hrpow_iff :
      (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam) ≤
        ((2 - p) / (2 * (1 - p))) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) ↔
      (((2 - p) / (2 * (1 - p))) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam)) ^ (-lam) ≤
        ((-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam) :=
    ⟨fun hab ↦ Real.rpow_le_rpow_of_nonpos hA_pos hab (neg_nonpos.mpr hlam.le), fun hpow ↦ by
      by_contra hlt
      exact (Real.rpow_lt_rpow_of_neg hB_pos (not_le.mp hlt) (neg_lt_zero.mpr hlam)).not_ge hpow⟩
  rw [hrpow_iff, hB_pow, hA_pow]
  constructor <;> intro h <;> linarith

/-- Repaired logarithmic characterization of the zero of `asymLeftFence` on `(0, 1 / 2]` for
`expFrechetMeasure α lam 0 1` (`0 < α`, `0 < lam`). -/
theorem asymLeftFence_expFrechetMeasure_zero_one_eq_zero_iff {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence (expFrechetMeasure α lam 0 1) p = 0 ↔
      (2 * (1 - p) / (2 - p)) ^ lam * Real.log (1 - (1 - p) ^ (1 / α)) =
        Real.log (1 - (2 : ℝ) ^ (-1 / α)) := by
  obtain ⟨hA_pos, hB_pos, hfac, hA_pow, hB_pow⟩ :=
    asymLeftFence_zero_one_factor_and_rpow hα hlam hp
  have hc_pos : 0 < 2 * ((1 - p) / p) := mul_pos two_pos (div_pos (by linarith [hp.2]) hp.1)
  rw [hfac, mul_eq_zero, or_iff_right hc_pos.ne', sub_eq_zero]
  have hrpow_eq :
      ((2 - p) / (2 * (1 - p))) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) =
        (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam) ↔
      (((2 - p) / (2 * (1 - p))) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam)) ^ (-lam) =
        ((-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam) := by
    refine ⟨fun h ↦ by rw [h], fun hpow ↦ ?_⟩
    have hinv := congr_arg (fun z : ℝ ↦ z ^ (-1 / lam)) hpow
    rwa [← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hA_pos.le,
      show (-lam) * (-1 / lam) = 1 by field_simp [hlam.ne'], Real.rpow_one, Real.rpow_one] at hinv
  rw [hrpow_eq, hB_pow, hA_pow]
  constructor <;> intro h <;> linarith

/-- For `0 < α` and `0 < lam`, there exists a unique interior level `p₀ ∈ (0, 1 / 2)` at which
`asymLeftFence (expFrechetMeasure α lam 0 1) p₀ = 0`. -/
theorem existsUnique_asymLeftFence_expFrechetMeasure_eq_zero {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∃! p₀, p₀ ∈ Set.Ioo 0 (1 / 2) ∧ asymLeftFence (expFrechetMeasure α lam 0 1) p₀ = 0 := by
  let μ : Measure ℝ := expFrechetMeasure α lam 0 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  let _ : NullSingletonClass μ := nullSingletonClass_expFrechetMeasure α lam 0 1
  have hstrict : StrictMonoOn (asymLeftFence μ) (Set.Ioc 0 (1 / 2)) := strictMonoOn_asymLeftFence μ
  have hhalf_pos : 0 < asymLeftFence μ (1 / 2) := by
    rw [asymLeftFence_one_half,
      quantile_expFrechetMeasure_zero_one hα hlam ⟨by norm_num, by norm_num⟩, two_rpow_neg_inv_eq]
    exact Real.rpow_pos_of_pos (neg_log_one_sub_two_rpow_pos hα) _
  have hq_Ioc : ContinuousOn μ.quantile (Set.Ioc 0 (1 / 2)) :=
    (μ.continuousOn_quantile (strictMonoOn_cdf_preimage_Ioo hα hlam)).mono
      fun p hp ↦ ⟨hp.1, hp.2.trans_lt (by norm_num)⟩
  have hf_cont : ContinuousOn (asymLeftFence μ) (Set.Ioc 0 (1 / 2)) := by
    have hcoef : ContinuousOn (fun p : ℝ ↦ 2 * ((1 - p) / p)) (Set.Ioc 0 (1 / 2)) :=
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div continuousOn_id
        fun p hp ↦ hp.1.ne')
    have hmed : ContinuousOn (fun _ : ℝ ↦ μ.quantile (1 / 2)) (Set.Ioc 0 (1 / 2)) :=
      continuousOn_const
    exact (hq_Ioc.sub (hcoef.mul (hmed.sub hq_Ioc))).congr fun p _ ↦ asymLeftFence_def μ p
  have hex_neg : ∃ p₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), asymLeftFence μ p₁ < 0 := by
    let med : ℝ := (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)
    have hmed_pos : 0 < med := Real.rpow_pos_of_pos (neg_log_one_sub_two_rpow_pos hα) _
    have h1p : Tendsto (fun p : ℝ ↦ 1 - (1 - p) ^ (1 / α)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
            have hc : ContinuousAt (fun p : ℝ ↦ 1 - (1 - p) ^ (1 / α)) 0 :=
              continuousAt_const.sub
                ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
          by
            filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p hp
            exact (one_sub_rpow_inv_mem_Ioo hα ⟨by linarith [hp.2], by linarith [hp.1]⟩).1⟩
    have hlog_top : Tendsto (fun p : ℝ ↦ -Real.log (1 - (1 - p) ^ (1 / α))) (𝓝[>] 0) atTop := by
      refine (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1p)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with p _
      simp only [Function.comp_apply, Real.log_inv]
    have hq_zero : Tendsto (fun p : ℝ ↦ (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, neg_div] using
        (tendsto_rpow_neg_atTop (one_div_pos.mpr hlam)).comp hlog_top
    have hnum : Tendsto (fun p : ℝ ↦
        (2 - p) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) - 2 * (1 - p) * med)
        (𝓝[>] 0) (𝓝 (-2 * med)) := by
      have hc1 : Tendsto (fun p : ℝ ↦ 2 - p) (𝓝[>] 0) (𝓝 2) := by
        simpa using ((by fun_prop : Continuous fun p : ℝ ↦ 2 - p).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hc2 : Tendsto (fun p : ℝ ↦ 2 * (1 - p) * med) (𝓝[>] 0) (𝓝 (2 * med)) := by
        simpa using ((by fun_prop : Continuous fun p : ℝ ↦ 2 * (1 - p) * med).tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa using (hc1.mul hq_zero).sub hc2
    have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Set.Ioo 0 (1 / 2) ∧
        (2 - p) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) - 2 * (1 - p) * med < 0 :=
      Filter.Eventually.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        (hnum.eventually (gt_mem_nhds (by linarith : -2 * med < 0)))
    obtain ⟨p₁, hp₁_Ioo, hp₁_num⟩ := hev.exists
    refine ⟨p₁, hp₁_Ioo, ?_⟩
    rw [show μ = expFrechetMeasure α lam 0 1 from rfl,
      asymLeftFence_expFrechetMeasure_zero_one hα hlam ⟨hp₁_Ioo.1, hp₁_Ioo.2.le⟩]
    have heq : ((2 - p₁) / p₁) * (-Real.log (1 - (1 - p₁) ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p₁) / p₁) * med =
        ((2 - p₁) * (-Real.log (1 - (1 - p₁) ^ (1 / α))) ^ (-1 / lam) - 2 * (1 - p₁) * med) /
          p₁ := by field_simp [hp₁_Ioo.1.ne']
    rw [heq]
    exact div_neg_of_neg_of_pos hp₁_num hp₁_Ioo.1
  obtain ⟨p₁, hp₁_Ioo, hp₁_neg⟩ := hex_neg
  obtain ⟨p₀, hp₀_Icc, hp₀_eq⟩ := intermediate_value_Icc hp₁_Ioo.2.le
    (hf_cont.mono fun p hp ↦ ⟨hp₁_Ioo.1.trans_le hp.1, hp.2⟩) ⟨hp₁_neg.le, hhalf_pos.le⟩
  have hp₀_gt : p₁ < p₀ := lt_of_le_of_ne hp₀_Icc.1 fun h ↦ hp₁_neg.ne (h ▸ hp₀_eq)
  have hp₀_lt : p₀ < 1 / 2 := lt_of_le_of_ne hp₀_Icc.2 fun h ↦ hhalf_pos.ne' (h ▸ hp₀_eq)
  refine ⟨p₀, ⟨⟨hp₁_Ioo.1.trans hp₀_gt, hp₀_lt⟩, hp₀_eq⟩, fun q ⟨hq_Ioo, hq_eq⟩ ↦ ?_⟩
  exact hstrict.injOn ⟨hq_Ioo.1, hq_Ioo.2.le⟩ ⟨hp₁_Ioo.1.trans hp₀_gt, hp₀_lt.le⟩
    (hq_eq.trans hp₀_eq.symm)

/-- Unique interior level `p₀ ∈ (0, 1 / 2)` at which `asymLeftFence (expFrechetMeasure α lam 0 1)`
vanishes (and `0` when `¬ (0 < α ∧ 0 < lam)`). -/
def expFrechetLeftCutoff (α lam : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < lam then
    (existsUnique_asymLeftFence_expFrechetMeasure_eq_zero h.1 h.2).choose
  else 0

/-- Explicit unfolding of `Papers.arxiv_2506_12743.expFrechetLeftCutoff`. -/
theorem expFrechetLeftCutoff_def (α lam : ℝ) :
    expFrechetLeftCutoff α lam =
      if h : 0 < α ∧ 0 < lam then
        (existsUnique_asymLeftFence_expFrechetMeasure_eq_zero h.1 h.2).choose
      else 0 := (rfl)

@[simp]
theorem expFrechetLeftCutoff_of_not_pos {α lam : ℝ} (h : ¬ (0 < α ∧ 0 < lam)) :
    expFrechetLeftCutoff α lam = 0 := by
  simp only [expFrechetLeftCutoff_def, h, ↓reduceDIte]

/-- For `0 < α` and `0 < lam`, `expFrechetLeftCutoff α lam ∈ (0, 1 / 2)`. -/
theorem expFrechetLeftCutoff_mem_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    expFrechetLeftCutoff α lam ∈ Set.Ioo 0 (1 / 2) := by
  simp only [expFrechetLeftCutoff_def, hα, hlam, and_self, ↓reduceDIte]
  exact (existsUnique_asymLeftFence_expFrechetMeasure_eq_zero hα hlam).choose_spec.1.1

/-- At `p = expFrechetLeftCutoff α lam` (`0 < α`, `0 < lam`), the standard asymmetric left fence
vanishes. -/
theorem asymLeftFence_expFrechetLeftCutoff {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    asymLeftFence (expFrechetMeasure α lam 0 1) (expFrechetLeftCutoff α lam) = 0 := by
  simp only [expFrechetLeftCutoff_def, hα, hlam, and_self, ↓reduceDIte]
  exact (existsUnique_asymLeftFence_expFrechetMeasure_eq_zero hα hlam).choose_spec.1.2

/-- At `p = expFrechetLeftCutoff α lam` (`0 < α`, `0 < lam`, `0 < σ`), the asymmetric left fence
of `expFrechetMeasure α lam m σ` equals `m`. -/
theorem asymLeftFence_expFrechetMeasure_leftCutoff {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    asymLeftFence (expFrechetMeasure α lam m σ) (expFrechetLeftCutoff α lam) = m := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hmem := expFrechetLeftCutoff_mem_Ioo hα hlam
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m,
    asymLeftFence_map_add_mul _ m hσ ⟨hmem.1, hmem.2.le⟩,
    asymLeftFence_expFrechetLeftCutoff hα hlam, mul_zero, add_zero]

/-- Any `p ∈ (0, 1 / 2]` where `asymLeftFence (expFrechetMeasure α lam 0 1) p = 0` equals
`expFrechetLeftCutoff α lam`. -/
theorem eq_expFrechetLeftCutoff_of_asymLeftFence_eq_zero {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2))
    (hf : asymLeftFence (expFrechetMeasure α lam 0 1) p = 0) :
    p = expFrechetLeftCutoff α lam := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hmem := expFrechetLeftCutoff_mem_Ioo hα hlam
  exact (strictMonoOn_asymLeftFence (expFrechetMeasure α lam 0 1)).injOn hp ⟨hmem.1, hmem.2.le⟩
    (hf.trans (asymLeftFence_expFrechetLeftCutoff hα hlam).symm)

/-- `expFrechetLeftCutoff α lam` (`0 < α`, `0 < lam`) satisfies the repaired logarithmic cutoff
equation `(2 * (1 - p₀) / (2 - p₀)) ^ lam * log (1 - (1 - p₀) ^ (1 / α)) = log (1 - 2 ^ (-1 / α))`.
-/
theorem expFrechetLeftCutoff_log_eq {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (2 * (1 - expFrechetLeftCutoff α lam) / (2 - expFrechetLeftCutoff α lam)) ^ lam *
        Real.log (1 - (1 - expFrechetLeftCutoff α lam) ^ (1 / α)) =
      Real.log (1 - (2 : ℝ) ^ (-1 / α)) := by
  have hmem := expFrechetLeftCutoff_mem_Ioo hα hlam
  exact (asymLeftFence_expFrechetMeasure_zero_one_eq_zero_iff hα hlam ⟨hmem.1, hmem.2.le⟩).mp
    (asymLeftFence_expFrechetLeftCutoff hα hlam)

/-- For `0 < α`, `0 < lam`, and `p ∈ (0, 1 / 2]`, the standard asymmetric left fence is
nonpositive iff `p ≤ expFrechetLeftCutoff α lam`. -/
theorem asymLeftFence_expFrechetMeasure_nonpos_iff {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftFence (expFrechetMeasure α lam 0 1) p ≤ 0 ↔ p ≤ expFrechetLeftCutoff α lam := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hmem := expFrechetLeftCutoff_mem_Ioo hα hlam
  have h0 := asymLeftFence_expFrechetLeftCutoff hα hlam
  simpa only [h0] using (strictMonoOn_asymLeftFence (expFrechetMeasure α lam 0 1)).le_iff_le hp
    ⟨hmem.1, hmem.2.le⟩

/-- For `0 < α`, `0 < lam`, and `p ∈ (0, 1 / 2]`, the standard asymmetric left fence is strictly
positive iff `expFrechetLeftCutoff α lam < p`. -/
theorem asymLeftFence_expFrechetMeasure_pos_iff {α lam p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    0 < asymLeftFence (expFrechetMeasure α lam 0 1) p ↔ expFrechetLeftCutoff α lam < p := by
  simpa only [not_le] using (asymLeftFence_expFrechetMeasure_nonpos_iff hα hlam hp).not

/-- For `0 < α`, `0 < lam`, `0 < σ`, and `p ∈ (0, expFrechetLeftCutoff α lam]`, the probability
for asymmetric left `p`-outside values of `expFrechetMeasure α lam m σ` vanishes. -/
theorem asymLeftOutsideProb_expFrechetMeasure_eq_zero {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ)
    (hp : p ∈ Set.Ioc 0 (expFrechetLeftCutoff α lam)) :
    asymLeftOutsideProb (expFrechetMeasure α lam m σ) p = 0 := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hp_Ioc : p ∈ Set.Ioc 0 (1 / 2) :=
    ⟨hp.1, hp.2.trans (expFrechetLeftCutoff_mem_Ioo hα hlam).2.le⟩
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymLeftOutsideProb_map_add_mul _ m hσ hp_Ioc,
    asymLeftOutsideProb_eq_cdf_of_continuous _
      (continuous_cdf_expFrechetMeasure hα hlam one_pos 0)]
  exact cdf_expFrechetMeasure_of_le hα hlam one_pos
    ((asymLeftFence_expFrechetMeasure_nonpos_iff hα hlam hp_Ioc).mpr hp.2)

/-- For `0 < α`, `0 < lam`, `0 < σ`, and `p ∈ (expFrechetLeftCutoff α lam, 1 / 2]`, the
probability for asymmetric left `p`-outside values of `expFrechetMeasure α lam m σ` equals the
closed-form Exponentiated Fréchet formula. -/
theorem asymLeftOutsideProb_expFrechetMeasure_of_gt_cutoff {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ)
    (hp : p ∈ Set.Ioc (expFrechetLeftCutoff α lam) (1 / 2)) :
    asymLeftOutsideProb (expFrechetMeasure α lam m σ) p =
      1 - (1 - Real.exp (-((((2 - p) / p) * (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) *
          (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  have hp_Ioc : p ∈ Set.Ioc 0 (1 / 2) :=
    ⟨(expFrechetLeftCutoff_mem_Ioo hα hlam).1.trans hp.1, hp.2⟩
  have hpos : 0 < asymLeftFence (expFrechetMeasure α lam 0 1) p :=
    (asymLeftFence_expFrechetMeasure_pos_iff hα hlam hp_Ioc).mpr hp.1
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymLeftOutsideProb_map_add_mul _ m hσ hp_Ioc,
    asymLeftOutsideProb_eq_cdf_of_continuous _
      (continuous_cdf_expFrechetMeasure hα hlam one_pos 0),
    cdf_expFrechetMeasure_of_gt hα hlam one_pos hpos, sub_zero, div_one,
    asymLeftFence_expFrechetMeasure_zero_one hα hlam hp_Ioc]

/-- Combined piecewise formula for `asymLeftOutsideProb (expFrechetMeasure α lam m σ)`
(`0 < α`, `0 < lam`, `0 < σ`) on `(0, 1 / 2]`. -/
theorem asymLeftOutsideProb_expFrechetMeasure_eq {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymLeftOutsideProb (expFrechetMeasure α lam m σ) p =
      if p ≤ expFrechetLeftCutoff α lam then 0
      else 1 - (1 - Real.exp (-((((2 - p) / p) *
        (-Real.log (1 - (1 - p) ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) *
          (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α := by
  split_ifs with hle
  · exact asymLeftOutsideProb_expFrechetMeasure_eq_zero hα hlam hσ m ⟨hp.1, hle⟩
  · exact asymLeftOutsideProb_expFrechetMeasure_of_gt_cutoff hα hlam hσ m ⟨not_le.mp hle, hp.2⟩

/-- Sharp positivity threshold for `asymLeftOutsideProb` on `(0, 1 / 2]`: for `0 < α`, `0 < lam`,
and `0 < σ`, `0 < asymLeftOutsideProb (expFrechetMeasure α lam m σ) p` iff
`expFrechetLeftCutoff α lam < p`. -/
theorem asymLeftOutsideProb_expFrechetMeasure_pos_iff {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    0 < asymLeftOutsideProb (expFrechetMeasure α lam m σ) p ↔
      expFrechetLeftCutoff α lam < p := by
  rcases le_or_gt p (expFrechetLeftCutoff α lam) with hle | hgt
  · rw [asymLeftOutsideProb_expFrechetMeasure_eq_zero hα hlam hσ m ⟨hp.1, hle⟩]
    exact ⟨fun h ↦ h.false.elim, fun h ↦ (hle.not_gt h).elim⟩
  · refine ⟨fun _ ↦ hgt, fun _ ↦ ?_⟩
    let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
    have hpos : 0 < asymLeftFence (expFrechetMeasure α lam 0 1) p :=
      (asymLeftFence_expFrechetMeasure_pos_iff hα hlam hp).mpr hgt
    rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymLeftOutsideProb_map_add_mul _ m hσ hp,
      asymLeftOutsideProb_eq_cdf_of_continuous _
        (continuous_cdf_expFrechetMeasure hα hlam one_pos 0),
      cdf_expFrechetMeasure_of_gt hα hlam one_pos hpos, sub_zero, div_one]
    have hbase_nn : 0 ≤ 1 -
        Real.exp (-((asymLeftFence (expFrechetMeasure α lam 0 1) p) ^ (-lam))) :=
      (one_sub_exp_neg_rpow_pos one_pos hpos).le.trans_eq (by rw [sub_zero, div_one])
    exact sub_pos.mpr (Real.rpow_lt_one hbase_nn (sub_lt_self 1 (Real.exp_pos _)) hα)

end LeftCutoffAndOutsideProb

/-! ### 6. Probabilities for asymmetric right `p`-outside values and `lam`-monotonicity -/

section RightOutsideProbAndDependence

/-- Population right-fence survival identity for `expFrechetMeasure α lam m σ`
(`0 < α`, `0 < lam`, `0 < σ`, `p ∈ (0, 1 / 2]`). -/
theorem asymRightOutsideProb_expFrechetMeasure_eq_rpow_sub_div {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb (expFrechetMeasure α lam m σ) p =
      (1 - Real.exp (-(((asymRightFence (expFrechetMeasure α lam m σ) p - m) / σ) ^ (-lam)))) ^
        α := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  rw [asymRightOutsideProb_eq_one_sub_cdf,
    cdf_expFrechetMeasure_of_gt hα hlam hσ (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp),
    sub_sub_cancel]

/-- Closed-form probability for asymmetric right `p`-outside values of
`expFrechetMeasure α lam m σ` (`0 < α`, `0 < lam`, `0 < σ`) on `(0, 1 / 2]`. -/
theorem asymRightOutsideProb_expFrechetMeasure {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioc 0 (1 / 2)) :
    asymRightOutsideProb (expFrechetMeasure α lam m σ) p =
      (1 - Real.exp (-((((2 - p) / p) * (-Real.log (1 - p ^ (1 / α))) ^ (-1 / lam) -
        2 * ((1 - p) / p) *
          (-Real.log (1 - (2 : ℝ) ^ (-1 / α))) ^ (-1 / lam)) ^ (-lam)))) ^ α := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam one_pos 0
  rw [expFrechetMeasure_eq_map_add_mul hα hlam hσ m, asymRightOutsideProb_map_add_mul _ m hσ hp,
    asymRightOutsideProb_eq_one_sub_cdf,
    cdf_expFrechetMeasure_of_gt hα hlam one_pos
      (asymRightFence_expFrechetMeasure_zero_one_pos hα hlam hp),
    sub_zero, div_one, sub_sub_cancel, asymRightFence_expFrechetMeasure_zero_one hα hlam hp]

/-- For `0 < α`, `0 < lam`, and `0 < σ`, `asymRightOutsideProb (expFrechetMeasure α lam m σ) p` is
strictly positive for every `p : ℝ`. -/
theorem asymRightOutsideProb_expFrechetMeasure_pos {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m p : ℝ) :
    0 < asymRightOutsideProb (expFrechetMeasure α lam m σ) p := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  rw [asymRightOutsideProb_eq_one_sub_cdf]
  exact (hasInfiniteRightEndpoint_cdf_expFrechetMeasure hα hlam hσ m).one_sub_pos _

/-- For `0 < α`, `0 < lam`, and `0 < σ`, `asymRightOutsideProb (expFrechetMeasure α lam m σ)` is
strictly increasing in `p` on `(0, 1 / 2]`. -/
theorem strictMonoOn_asymRightOutsideProb_expFrechetMeasure {α lam σ : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) :
    StrictMonoOn (asymRightOutsideProb (expFrechetMeasure α lam m σ)) (Set.Ioc 0 (1 / 2)) := by
  let μ : Measure ℝ := expFrechetMeasure α lam m σ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  let _ : NullSingletonClass μ := nullSingletonClass_expFrechetMeasure α lam m σ
  intro p₁ hp₁ p₂ hp₂ hp
  rw [asymRightOutsideProb_eq_one_sub_cdf, asymRightOutsideProb_eq_one_sub_cdf]
  exact sub_lt_sub_left (strictMonoOn_cdf_expFrechetMeasure hα hlam hσ m
    (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₂)
    (lt_asymRightFence_expFrechetMeasure hα hlam hσ m hp₁)
    (strictAntiOn_asymRightFence μ hp₁ hp₂ hp)) 1

/-- For `0 < α`, `0 < lam`, `0 < σ`, and `p ∈ (0, 1 / 2)`,
`asymRightOutsideProb (expFrechetMeasure α lam m σ) p < 1 / 2`. -/
theorem asymRightOutsideProb_expFrechetMeasure_lt_one_half {α lam σ p : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    asymRightOutsideProb (expFrechetMeasure α lam m σ) p < 1 / 2 := by
  let _ := isProbabilityMeasure_expFrechetMeasure hα hlam hσ m
  calc
    asymRightOutsideProb (expFrechetMeasure α lam m σ) p
        < asymRightOutsideProb (expFrechetMeasure α lam m σ) (1 / 2) :=
      strictMonoOn_asymRightOutsideProb_expFrechetMeasure hα hlam hσ m
        ⟨hp.1, hp.2.le⟩ ⟨by norm_num, le_rfl⟩ hp.2
    _ = 1 / 2 := asymRightOutsideProb_one_half _ (continuous_cdf_expFrechetMeasure hα hlam hσ m)

private lemma strictAntiOn_div_of_strictAntiOn_deriv {φ φ' : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hderiv : ∀ s ≥ 0, HasDerivAt φ (φ' s) s)
    (hanti : StrictAntiOn φ' (Set.Ici 0)) :
    StrictAntiOn (fun s ↦ φ s / s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' hs₁
    (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x hx.1.le)
  rw [hφ0, sub_zero, sub_zero] at hslope₁
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' hs₁₂
    (fun x hx ↦ (hderiv x (hs₁.le.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hderiv x (hs₁.trans hx.1).le)
  have hlt_d : φ' ξ₂ < φ' ξ₁ :=
    hanti hξ₁.1.le (hs₁.trans hξ₂.1).le (hξ₁.2.trans hξ₂.1)
  rw [hslope₁, hslope₂] at hlt_d
  have hcross : (φ s₂ - φ s₁) * s₁ < φ s₁ * (s₂ - s₁) :=
    (div_lt_div_iff₀ (sub_pos.mpr hs₁₂) hs₁).mp hlt_d
  exact (div_lt_div_iff₀ hs₂ hs₁).mpr (by linarith)

/-- For fixed `0 < α`, `0 < σ`, `m : ℝ`, and `p ∈ (0, 1 / 2)`, the probability for asymmetric
right `p`-outside values `lam ↦ asymRightOutsideProb (expFrechetMeasure α lam m σ) p` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_lam_asymRightOutsideProb_expFrechetMeasure {α σ p : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) (hp : p ∈ Set.Ioo 0 (1 / 2)) :
    StrictAntiOn (fun lam ↦ asymRightOutsideProb (expFrechetMeasure α lam m σ) p)
      (Set.Ioi 0) := by
  have hp_Ioc : p ∈ Set.Ioc 0 (1 / 2) := ⟨hp.1, hp.2.le⟩
  let up : ℝ := -Real.log (1 - p ^ (1 / α))
  let uh : ℝ := -Real.log (1 - (2 : ℝ) ^ (-1 / α))
  let b : ℝ := 2 * ((1 - p) / p)
  have hup_pos : 0 < up := neg_log_one_sub_rpow_pos hα ⟨hp.1, hp.2.trans (by norm_num)⟩
  have huh_pos : 0 < uh := neg_log_one_sub_two_rpow_pos hα
  have hb_pos : 0 < b := mul_pos two_pos (div_pos (by linarith [hp.2]) hp.1)
  have hcoef : (2 - p) / p = 1 + b := by dsimp only [b]; field_simp [hp.1.ne']; ring
  have hup_lt_uh : up < uh := by
    have hpow_lt : p ^ (1 / α) < (2 : ℝ) ^ (-1 / α) := by
      rw [← two_rpow_neg_inv_eq]
      exact Real.rpow_lt_rpow hp.1.le (by linarith [hp.2] : p < 1 - 1 / 2) (one_div_pos.mpr hα)
    have h1uh_pos : 0 < 1 - (2 : ℝ) ^ (-1 / α) := by
      rw [← two_rpow_neg_inv_eq]
      exact (one_sub_rpow_inv_mem_Ioo hα ⟨by norm_num, by norm_num⟩).1
    exact neg_lt_neg (Real.log_lt_log h1uh_pos (sub_lt_sub_left hpow_lt 1))
  let c : ℝ := -Real.log (up / uh)
  have hc_pos : 0 < c :=
    neg_pos.mpr (Real.log_neg (div_pos hup_pos huh_pos) ((div_lt_one huh_pos).mpr hup_lt_uh))
  have hexp_c : Real.exp (-c) = up / uh := by
    dsimp only [c]; rw [neg_neg, Real.exp_log (div_pos hup_pos huh_pos)]
  let φ : ℝ → ℝ := fun s ↦ Real.log (1 + b - b * Real.exp (-s))
  let φ' : ℝ → ℝ := fun s ↦ b / ((1 + b) * Real.exp s - b)
  have hw_pos : ∀ s ≥ (0 : ℝ), 0 < 1 + b - b * Real.exp (-s) := fun s hs ↦ by
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
  have hden_pos : ∀ s ≥ (0 : ℝ), 0 < (1 + b) * Real.exp s - b := fun s hs ↦ by
    nlinarith [Real.one_le_exp hs]
  have hφ_deriv : ∀ s ≥ (0 : ℝ), HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 + b - b * Real.exp (-x)) (b * Real.exp (-s)) s :=
      ((hasDerivAt_const s (1 + b)).sub (((hasDerivAt_id s).neg.exp).const_mul b)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)
    refine (hd_inner.log (hw_pos s hs).ne').congr_deriv ?_
    dsimp only [φ']
    rw [div_eq_div_iff (hw_pos s hs).ne' (hden_pos s hs).ne']
    have hexp_mul : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      b * Real.exp (-s) * ((1 + b) * Real.exp s - b)
          = b * ((1 + b) * (Real.exp (-s) * Real.exp s) - b * Real.exp (-s)) := by ring
      _ = b * (1 + b - b * Real.exp (-s)) := by rw [hexp_mul, mul_one]
  have hφ'_anti : StrictAntiOn φ' (Set.Ici 0) := fun s₁ hs₁ _ _ hs₁₂ ↦
    div_lt_div_of_pos_left hb_pos (hden_pos s₁ hs₁)
      (sub_lt_sub_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hs₁₂) (by linarith)) b)
  have hslope_anti : StrictAntiOn (fun s ↦ φ s / s) (Set.Ioi 0) :=
    strictAntiOn_div_of_strictAntiOn_deriv (by simp [φ]) hφ_deriv hφ'_anti
  have hR_pow : ∀ {lam : ℝ}, 0 < lam →
      (((2 - p) / p) * up ^ (-1 / lam) - b * uh ^ (-1 / lam)) ^ (-lam) =
        up * Real.exp (-c * (φ (c / lam) / (c / lam))) := by
    intro lam hlam
    have hs_pos : 0 < c / lam := div_pos hc_pos hlam
    have huh_eq : uh ^ (-1 / lam) = up ^ (-1 / lam) * Real.exp (-(c / lam)) := by
      have hdiv_rpow : (up / uh) ^ (1 / lam) = Real.exp (-(c / lam)) := by
        rw [← hexp_c, ← Real.exp_mul, show -c * (1 / lam) = -(c / lam) by ring]
      rw [← hdiv_rpow, Real.div_rpow hup_pos.le huh_pos.le, mul_div_assoc',
        ← Real.rpow_add hup_pos, show -1 / lam + 1 / lam = 0 by ring, Real.rpow_zero, one_div,
        ← Real.rpow_neg huh_pos.le, neg_div]
    have hbase : ((2 - p) / p) * up ^ (-1 / lam) - b * uh ^ (-1 / lam) =
        up ^ (-1 / lam) * (1 + b - b * Real.exp (-(c / lam))) := by
      rw [hcoef, huh_eq]; ring
    have hw_c : 0 < 1 + b - b * Real.exp (-(c / lam)) := hw_pos (c / lam) hs_pos.le
    rw [hbase, Real.mul_rpow (Real.rpow_nonneg hup_pos.le _) hw_c.le,
      ← Real.rpow_mul hup_pos.le, show (-1 / lam) * (-lam) = 1 by field_simp [hlam.ne'],
      Real.rpow_one, Real.rpow_def_of_pos hw_c]
    congr 2; dsimp only [φ]; field_simp [hlam.ne', hc_pos.ne']
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  dsimp only
  rw [asymRightOutsideProb_expFrechetMeasure hα hlam₁ hσ m hp_Ioc,
    asymRightOutsideProb_expFrechetMeasure hα hlam₂ hσ m hp_Ioc]
  change (1 - Real.exp (-((((2 - p) / p) * up ^ (-1 / lam₂) - b * uh ^ (-1 / lam₂)) ^ (-lam₂)))) ^
      α <
    (1 - Real.exp (-((((2 - p) / p) * up ^ (-1 / lam₁) - b * uh ^ (-1 / lam₁)) ^ (-lam₁)))) ^ α
  rw [hR_pow hlam₁, hR_pow hlam₂]
  have hsl_lt : φ (c / lam₁) / (c / lam₁) < φ (c / lam₂) / (c / lam₂) :=
    hslope_anti (div_pos hc_pos hlam₂) (div_pos hc_pos hlam₁)
      (div_lt_div_of_pos_left hc_pos hlam₁ hlt)
  have hw_lt : up * Real.exp (-c * (φ (c / lam₂) / (c / lam₂))) <
      up * Real.exp (-c * (φ (c / lam₁) / (c / lam₁))) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hup_pos
  have hw₂_pos : 0 < up * Real.exp (-c * (φ (c / lam₂) / (c / lam₂))) :=
    mul_pos hup_pos (Real.exp_pos _)
  have hexp_outer : Real.exp (-(up * Real.exp (-c * (φ (c / lam₁) / (c / lam₁))))) <
      Real.exp (-(up * Real.exp (-c * (φ (c / lam₂) / (c / lam₂))))) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hw_lt)
  have h1_pos : 0 < 1 - Real.exp (-(up * Real.exp (-c * (φ (c / lam₂) / (c / lam₂))))) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw₂_pos))
  exact Real.rpow_lt_rpow h1_pos.le (sub_lt_sub_left hexp_outer 1) hα

end RightOutsideProbAndDependence

end Papers.arxiv_2506_12743
