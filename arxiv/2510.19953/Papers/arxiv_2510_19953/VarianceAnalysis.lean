module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Calculus.Gradient

/-!
# Variance Analysis of Unbiased Zeroth-Order Gradient Estimators

This module formalizes the variance analysis of the random directional-derivative gradient
estimator, the smoothness remainder-difference inequality, the conditional variance decomposition
relative to `estimatorP4`, and the variance upper bounds for `estimatorP4` from Shaocong Ma and
Heng Huang, "On the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order
Optimization", `arXiv:2510.19953v1`, verified under standard Lean axioms. (The variance analyses of
`estimatorP1`, `estimatorP2`, and `estimatorP3` are developed in a separate downstream module.)

## Main declarations

* `Papers.arxiv_2510_19953.directionalGradEstimator`,
  `Papers.arxiv_2510_19953.integral_directionalGradEstimator`,
  `Papers.arxiv_2510_19953.integral_norm_sq_directionalGradEstimator`,
  `Papers.arxiv_2510_19953.variance_directionalGradEstimator`: expectation, second moment, and
  variance of the random directional-derivative gradient estimator on the scaled sphere.
* `Papers.arxiv_2510_19953.abs_diffRemainder_sub_le_of_ne_zero`,
  `Papers.arxiv_2510_19953.abs_diffRemainder_sub_le`,
  `Papers.arxiv_2510_19953.ae_abs_diffRemainder_le_scaledSphereMeasure`,
  `Papers.arxiv_2510_19953.ae_abs_diffRemainder_sub_le_scaledSphereMeasure`: smoothness bounds for
  the first-order Taylor remainder and remainder difference.
* `Papers.arxiv_2510_19953.measurable_joint_of_measurable`,
  `Papers.arxiv_2510_19953.integrable_pmf_of_summable`,
  `Papers.arxiv_2510_19953.ae_norm_sq_estimatorJointMeasure`,
  `Papers.arxiv_2510_19953.estimatorVariance_eq_mul_integral_sq_sub`,
  `Papers.arxiv_2510_19953.estimatorVariance_eq_add_estimatorP4`: joint-measure integrability
  helpers, the general `Var[P v] = d * 𝔼[P^2] - ‖∇ f x‖^2` identity, and the conditional-variance
  decomposition relative to `estimatorP4`.
* `Papers.arxiv_2510_19953.memLp_two_estimatorP4_of_hasLipschitzGrad`,
  `Papers.arxiv_2510_19953.memLp_two_estimatorP4`,
  `Papers.arxiv_2510_19953.integral_joint_estimatorP4_of_hasLipschitzGrad`,
  `Papers.arxiv_2510_19953.integral_joint_estimatorP4`,
  `Papers.arxiv_2510_19953.lemma_variance_p4_sharp`,
  `Papers.arxiv_2510_19953.lemma_variance_p4_of_hasLipschitzGrad`,
  `Papers.arxiv_2510_19953.lemma_variance_p4`,
  `Papers.arxiv_2510_19953.thm_variance_p4`: square-integrability, joint unbiasedness, and
  variance upper bounds for `estimatorP4`.

## Source correspondence

* `tex/appendix.tex`, Subsection "Discussions: Variance of Random Directional Derivative"
  (`tex/appendix.tex:598-615`): `directionalGradEstimator`, `integral_directionalGradEstimator`,
  `integral_norm_sq_directionalGradEstimator`, `variance_directionalGradEstimator`.
* `tex/main.tex` and `tex/appendix.tex` (`\label{thm:variance-appendix}`,
  conditional-variance decomposition): `estimatorVariance_eq_mul_integral_sq_sub`,
  `estimatorVariance_eq_add_estimatorP4`.
* `tex/appendix.tex` and `tex/main.tex` / `tex/appendix.tex`
  (`\label{thm:variance}`, `\label{thm:variance-appendix}` part (d)):
  `abs_diffRemainder_sub_le_of_ne_zero`, `abs_diffRemainder_sub_le`,
  `ae_abs_diffRemainder_le_scaledSphereMeasure`, `ae_abs_diffRemainder_sub_le_scaledSphereMeasure`,
  `memLp_two_estimatorP4_of_hasLipschitzGrad`, `memLp_two_estimatorP4`,
  `integral_joint_estimatorP4_of_hasLipschitzGrad`, `integral_joint_estimatorP4`,
  `lemma_variance_p4_sharp`, `lemma_variance_p4_of_hasLipschitzGrad`, `lemma_variance_p4`,
  `thm_variance_p4`.

## Formalization Notes

None for the random directional-derivative estimator and `estimatorP4` variance bounds analyzed
here in `arXiv:2510.19953v1` (the `estimatorP1`--`estimatorP3` variance bounds are analyzed in
`SpecificVariances.lean`). Note that for `estimatorP4` the smoothness bound
`abs_diffRemainder_sub_le_of_ne_zero` uses only `HasLipschitzGrad` via integral representation of
difference quotients, without requiring `ContDiff ℝ 2 f` (`lemma_variance_p4_sharp`,
`lemma_variance_p4_of_hasLipschitzGrad`).
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 1. Variance of Random Directional Derivative -/

/-- Oracle directional-derivative gradient estimator `⟪∇ f x, v⟫_ℝ • v` along direction `v`. -/
noncomputable def directionalGradEstimator {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ⟪∇ f x, v⟫_ℝ • v

theorem directionalGradEstimator_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    directionalGradEstimator f x = fun v ↦ ⟪∇ f x, v⟫_ℝ • v := by rfl

@[simp, grind =]
theorem directionalGradEstimator_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    directionalGradEstimator f x v = ⟪∇ f x, v⟫_ℝ • v := by rfl

/-- Unbiasedness of the random directional-derivative estimator on the sphere of radius `√d`. -/
theorem integral_directionalGradEstimator {d : ℕ} [NeZero d]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, directionalGradEstimator f x v ∂scaledSphereMeasure d = ∇ f x :=
  hasIsotropicSecondMoment_scaledSphereMeasure.integral_inner_smul (∇ f x)

private theorem integrable_norm_sq_directionalGradEstimator {d : ℕ} [NeZero d]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ ‖directionalGradEstimator f x v‖ ^ 2) (scaledSphereMeasure d) := by
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * (⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ)) :=
    continuous_const.mul (((innerSL ℝ (∇ f x)).continuous).mul ((innerSL ℝ (∇ f x)).continuous))
  have hint_rhs : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) * (⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ)) (scaledSphereMeasure d) := by
    refine (hasIsotropicSecondMoment_scaledSphereMeasure.integrable_norm_sq.const_mul
        ((d : ℝ) * ‖∇ f x‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_mul, ← sq]
    calc (d : ℝ) * |⟪∇ f x, v⟫_ℝ| ^ 2
        ≤ (d : ℝ) * (‖∇ f x‖ * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (∇ f x) v) 2)
            (Nat.cast_nonneg d)
      _ = (d : ℝ) * ‖∇ f x‖ ^ 2 * ‖v‖ ^ 2 := by ring
  refine hint_rhs.congr ?_
  filter_upwards [ae_norm_sq_scaledSphereMeasure] with v hv
  rw [directionalGradEstimator_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv]
  ring

/-- Second moment `𝔼[‖⟪∇ f x, v⟫_ℝ • v‖^2] = d * ‖∇ f x‖^2` on the sphere of radius `√d`. -/
theorem integral_norm_sq_directionalGradEstimator {d : ℕ} [NeZero d]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, ‖directionalGradEstimator f x v‖ ^ 2 ∂scaledSphereMeasure d =
      (d : ℝ) * ‖∇ f x‖ ^ 2 := by
  have hae : (fun v ↦ ‖directionalGradEstimator f x v‖ ^ 2) =ᵐ[scaledSphereMeasure d]
      fun v ↦ (d : ℝ) * (⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ) := by
    filter_upwards [ae_norm_sq_scaledSphereMeasure] with v hv
    rw [directionalGradEstimator_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv]
    ring
  have hiso := (hasIsotropicSecondMoment_iff.mp
    (hasIsotropicSecondMoment_scaledSphereMeasure (d := d))).2.2
  rw [integral_congr_ae hae, integral_const_mul, hiso (∇ f x) (∇ f x),
    real_inner_self_eq_norm_sq]

/-- Exact variance `(d - 1) * ‖∇ f x‖^2` of the random directional-derivative estimator on the
sphere of radius `√d`. -/
theorem variance_directionalGradEstimator {d : ℕ} [NeZero d]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ v, ‖directionalGradEstimator f x v - ∇ f x‖ ^ 2 ∂scaledSphereMeasure d =
      ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 := by
  have hint1 : Integrable (fun v ↦ ‖directionalGradEstimator f x v‖ ^ 2)
      (scaledSphereMeasure d) :=
    integrable_norm_sq_directionalGradEstimator f x
  have hint_dir : Integrable (directionalGradEstimator f x) (scaledSphereMeasure d) :=
    hasIsotropicSecondMoment_scaledSphereMeasure.integrable_inner_smul (∇ f x)
  have hint2 : Integrable (fun v ↦ 2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ)
      (scaledSphereMeasure d) := by
    have hinner : Integrable (fun v ↦ ⟪∇ f x, directionalGradEstimator f x v⟫_ℝ)
        (scaledSphereMeasure d) :=
      (innerSL ℝ (∇ f x)).integrable_comp hint_dir
    have hsymm : (fun v ↦ 2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ) =
        fun v ↦ 2 * ⟪∇ f x, directionalGradEstimator f x v⟫_ℝ := by
      ext v; rw [real_inner_comm]
    rw [hsymm]
    exact hinner.const_mul 2
  have hint3 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖∇ f x‖ ^ 2)
      (scaledSphereMeasure d) := integrable_const _
  have hexpand : (fun v ↦ ‖directionalGradEstimator f x v - ∇ f x‖ ^ 2) =
      fun v ↦ (‖directionalGradEstimator f x v‖ ^ 2 -
        2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ) + ‖∇ f x‖ ^ 2 := by
    ext v; exact norm_sub_sq_real _ _
  have hsplit1 :
      ∫ v, (‖directionalGradEstimator f x v‖ ^ 2 -
          2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ) + ‖∇ f x‖ ^ 2
        ∂scaledSphereMeasure d =
      (∫ v, ‖directionalGradEstimator f x v‖ ^ 2 -
          2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ ∂scaledSphereMeasure d) +
        ∫ v, ‖∇ f x‖ ^ 2 ∂scaledSphereMeasure d :=
    integral_add (hint1.sub hint2) hint3
  have hsplit2 :
      ∫ v, ‖directionalGradEstimator f x v‖ ^ 2 -
          2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ ∂scaledSphereMeasure d =
      (∫ v, ‖directionalGradEstimator f x v‖ ^ 2 ∂scaledSphereMeasure d) -
        ∫ v, 2 * ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ ∂scaledSphereMeasure d :=
    integral_sub hint1 hint2
  rw [hexpand, hsplit1, hsplit2, integral_norm_sq_directionalGradEstimator, integral_const_mul,
    integral_const]
  have hinner_int : ∫ v, ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ ∂scaledSphereMeasure d =
      ‖∇ f x‖ ^ 2 := by
    have hcomm := (innerSL ℝ (∇ f x)).integral_comp_comm hint_dir
    dsimp only [innerSL_apply_apply] at hcomm
    have hsymm : (fun v ↦ ⟪directionalGradEstimator f x v, ∇ f x⟫_ℝ) =
        fun v ↦ ⟪∇ f x, directionalGradEstimator f x v⟫_ℝ := by
      ext v; rw [real_inner_comm]
    rw [hsymm, hcomm, integral_directionalGradEstimator, real_inner_self_eq_norm_sq]
  rw [hinner_int, probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ### 2. Smoothness Remainder Difference & General Variance Decomposition -/

private theorem diffQuotient_eq_intervalIntegral {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (x v : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : μ ≠ 0) :
    diffQuotient f x v μ = ∫ t in (0 : ℝ)..1, ⟪∇ f (x + (t * μ) • v), v⟫_ℝ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (x + (s * μ) • v))
        (μ * ⟪∇ f (x + (t * μ) • v), v⟫_ℝ) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ s * μ) μ t := by
      simpa using (hasDerivAt_id t).mul_const μ
    have hpath : HasDerivAt (fun s : ℝ ↦ x + (s * μ) • v) (μ • v) t := by
      simpa using (ht.smul_const v).const_add x
    have hcomp := (hsmooth.hasFDerivAt (x + (t * μ) • v)).comp_hasDerivAt t hpath
    have hcomp' : HasDerivAt (fun s : ℝ ↦ f (x + (s * μ) • v))
        (innerSL ℝ (∇ f (x + (t * μ) • v)) (μ • v)) t := hcomp
    simpa [innerSL_apply_apply, real_inner_smul_right] using hcomp'
  have hcont_integrand : Continuous (fun t : ℝ ↦ ⟪∇ f (x + (t * μ) • v), v⟫_ℝ) := by
    have hpath_cont : Continuous (fun t : ℝ ↦ x + (t * μ) • v) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact continuous_inner.comp ((hsmooth.continuous_grad.comp hpath_cont).prodMk continuous_const)
  have hint : IntervalIntegrable (fun t : ℝ ↦ μ * ⟪∇ f (x + (t * μ) • v), v⟫_ℝ)
      volume (0 : ℝ) 1 :=
    (hcont_integrand.const_mul μ).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [diffQuotient_apply, ← hftc, mul_div_cancel_left₀ _ hμ]

/-- Remainder difference bound for nonzero perturbation stepsizes under `L`-smoothness. -/
theorem abs_diffRemainder_sub_le_of_ne_zero {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (x v : EuclideanSpace ℝ (Fin d)) {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) :
    |diffRemainder f x v μ₁ - diffRemainder f x v μ₂| ≤
      L / 2 * |μ₁ - μ₂| * ‖v‖ ^ 2 := by
  rw [← diffQuotient_sub_diffQuotient f x v hμ₁ hμ₂,
    diffQuotient_eq_intervalIntegral hsmooth x v hμ₁,
    diffQuotient_eq_intervalIntegral hsmooth x v hμ₂]
  have hcont1 : Continuous (fun t : ℝ ↦ ⟪∇ f (x + (t * μ₁) • v), v⟫_ℝ) :=
    continuous_inner.comp
      ((hsmooth.continuous_grad.comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).prodMk
        continuous_const)
  have hcont2 : Continuous (fun t : ℝ ↦ ⟪∇ f (x + (t * μ₂) • v), v⟫_ℝ) :=
    continuous_inner.comp
      ((hsmooth.continuous_grad.comp
        (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))).prodMk
        continuous_const)
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
    (hcont2.intervalIntegrable 0 1)]
  have habs_int : IntervalIntegrable
      (fun t : ℝ ↦ |⟪∇ f (x + (t * μ₁) • v), v⟫_ℝ - ⟪∇ f (x + (t * μ₂) • v), v⟫_ℝ|)
      volume (0 : ℝ) 1 :=
    (hcont1.sub hcont2).abs.intervalIntegrable 0 1
  have hlin_int : IntervalIntegrable
      (fun t : ℝ ↦ L * |μ₁ - μ₂| * ‖v‖ ^ 2 * t) volume (0 : ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |⟪∇ f (x + (t * μ₁) • v), v⟫_ℝ - ⟪∇ f (x + (t * μ₂) • v), v⟫_ℝ| ≤
        L * |μ₁ - μ₂| * ‖v‖ ^ 2 * t := by
    intro t ht
    rw [← inner_sub_left]
    calc |⟪∇ f (x + (t * μ₁) • v) - ∇ f (x + (t * μ₂) • v), v⟫_ℝ|
        ≤ ‖∇ f (x + (t * μ₁) • v) - ∇ f (x + (t * μ₂) • v)‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (L * ‖(x + (t * μ₁) • v) - (x + (t * μ₂) • v)‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hsmooth.lipschitz _ _) (norm_nonneg v)
      _ = L * |μ₁ - μ₂| * ‖v‖ ^ 2 * t := by
          have hsub : (x + (t * μ₁) • v) - (x + (t * μ₂) • v) = (t * (μ₁ - μ₂)) • v := by
            rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
          ring
  have hint_t : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      intro t _
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  calc |∫ t in (0 : ℝ)..1, (⟪∇ f (x + (t * μ₁) • v), v⟫_ℝ - ⟪∇ f (x + (t * μ₂) • v), v⟫_ℝ)|
      ≤ ∫ t in (0 : ℝ)..1, |⟪∇ f (x + (t * μ₁) • v), v⟫_ℝ - ⟪∇ f (x + (t * μ₂) • v), v⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, L * |μ₁ - μ₂| * ‖v‖ ^ 2 * t :=
        intervalIntegral.integral_mono_on zero_le_one habs_int hlin_int hmono
    _ = L * |μ₁ - μ₂| * ‖v‖ ^ 2 * (∫ t in (0 : ℝ)..1, t) :=
        intervalIntegral.integral_const_mul _ _
    _ = L / 2 * |μ₁ - μ₂| * ‖v‖ ^ 2 := by rw [hint_t]; ring

/-- Smoothness bound on the remainder difference `|δ(μ₁) - δ(μ₂)| ≤ (L / 2) * |μ₁ - μ₂| * ‖v‖^2`
for positive perturbation stepsizes `0 < μ₁` and `0 < μ₂`. -/
theorem abs_diffRemainder_sub_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) (x v : EuclideanSpace ℝ (Fin d))
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    |diffRemainder f x v μ₁ - diffRemainder f x v μ₂| ≤
      L / 2 * |μ₁ - μ₂| * ‖v‖ ^ 2 :=
  abs_diffRemainder_sub_le_of_ne_zero hsmooth x v hμ₁.ne' hμ₂.ne'

/-- Almost-everywhere bound `|diffRemainder f x v μ| ≤ L * d / 2 * |μ|` under
`scaledSphereMeasure d`. -/
theorem ae_abs_diffRemainder_le_scaledSphereMeasure {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (x : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : μ ≠ 0) :
    ∀ᵐ v ∂scaledSphereMeasure d, |diffRemainder f x v μ| ≤ L * (d : ℝ) / 2 * |μ| := by
  filter_upwards [ae_norm_sq_scaledSphereMeasure] with v hv
  calc |diffRemainder f x v μ|
      ≤ L / 2 * |μ| * ‖v‖ ^ 2 := abs_diffRemainder_le hsmooth x v hμ
    _ = L * (d : ℝ) / 2 * |μ| := by rw [hv]; ring

/-- Almost-everywhere remainder-difference bound
`|diffRemainder f x v μ₁ - diffRemainder f x v μ₂| ≤ L * d / 2 * |μ₁ - μ₂|` under
`scaledSphereMeasure d`. -/
theorem ae_abs_diffRemainder_sub_le_scaledSphereMeasure {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (x : EuclideanSpace ℝ (Fin d)) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ᵐ v ∂scaledSphereMeasure d,
      |diffRemainder f x v μ₁ - diffRemainder f x v μ₂| ≤
        L * (d : ℝ) / 2 * |μ₁ - μ₂| := by
  filter_upwards [ae_norm_sq_scaledSphereMeasure] with v hv
  calc |diffRemainder f x v μ₁ - diffRemainder f x v μ₂|
      ≤ L / 2 * |μ₁ - μ₂| * ‖v‖ ^ 2 := abs_diffRemainder_sub_le hsmooth x v hμ₁ hμ₂
    _ = L * (d : ℝ) / 2 * |μ₁ - μ₂| := by rw [hv]; ring

/-- Measurability of a function on `α × β × γ` when `α` and `γ` carry discrete measurable spaces
and each `(a, c)`-slice in `β` is measurable. -/
theorem measurable_joint_of_measurable {α β γ δ : Type*}
    [MeasurableSpace α] [Countable α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [DiscreteMeasurableSpace γ]
    [MeasurableSpace δ]
    {h : α × β × γ → δ} (hh : ∀ a c, Measurable (fun b ↦ h (a, b, c))) :
    Measurable h := by
  intro s hs
  have hpre : h ⁻¹' s =
      ⋃ (a : α) (c : γ), ({a} : Set α) ×ˢ (((fun b ↦ h (a, b, c)) ⁻¹' s) ×ˢ ({c} : Set γ)) := by
    ext ⟨a, b, c⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun c ↦
    MeasurableSet.of_discrete.prod ((hh a c hs).prod MeasurableSet.of_discrete)

/-- Integrability under `p.toMeasure` (`p : PMF ℕ+`) from summability of the probability-weighted
norms `(p n).toReal * ‖g n‖`. -/
theorem integrable_pmf_of_summable {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {p : PMF ℕ+} {g : ℕ+ → E}
    (hsum : Summable (fun n : ℕ+ ↦ (p n).toReal * ‖g n‖)) :
    Integrable g p.toMeasure := by
  refine ⟨Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have hterm : ∀ n : ℕ+, ENNReal.ofReal ‖g n‖ * p.toMeasure {n} =
      ENNReal.ofReal ((p n).toReal * ‖g n‖) := by
    intro n
    rw [p.toMeasure_apply_singleton n MeasurableSet.of_discrete,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top n),
      mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) hsum]
  exact ENNReal.ofReal_lt_top

/-- Almost everywhere under `estimatorJointMeasure p (scaledSphereMeasure d) Q`, the direction
vector `q.2.1` has squared norm `‖q.2.1‖^2 = d`. -/
theorem ae_norm_sq_estimatorJointMeasure {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (p : PMF ℕ+) (Q : Measure Ω) :
    ∀ᵐ q ∂estimatorJointMeasure p (scaledSphereMeasure d) Q,
      ‖q.2.1‖ ^ 2 = (d : ℝ) := by
  rw [estimatorJointMeasure_def]
  have hqp1 : QuasiMeasurePreserving Prod.fst
      ((scaledSphereMeasure d).prod Q) (scaledSphereMeasure d) :=
    Measure.quasiMeasurePreserving_fst
  have hqp2 : QuasiMeasurePreserving Prod.snd
      (p.toMeasure.prod ((scaledSphereMeasure d).prod Q))
      ((scaledSphereMeasure d).prod Q) :=
    Measure.quasiMeasurePreserving_snd
  exact (hqp1.comp hqp2).ae ae_norm_sq_scaledSphereMeasure

private theorem memLp_two_scalar_of_smul {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {p : PMF ℕ+} {Q : Measure Ω}
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q)) :
    MemLp (fun q ↦ P q.1 q.2.1 q.2.2) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hmeas_v : Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have haesm_rec : AEStronglyMeasurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ⟪P q.1 q.2.1 q.2.2 • q.2.1, q.2.1⟫_ℝ / (d : ℝ))
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) :=
    (continuous_id.div_const (d : ℝ)).comp_aestronglyMeasurable
      (continuous_inner.comp_aestronglyMeasurable
        (hP_L2.aestronglyMeasurable.prodMk hmeas_v.aestronglyMeasurable))
  have hae_eq : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ⟪P q.1 q.2.1 q.2.2 • q.2.1, q.2.1⟫_ℝ / (d : ℝ)) =ᵐ[
        estimatorJointMeasure p (scaledSphereMeasure d) Q]
      fun q ↦ P q.1 q.2.1 q.2.2 := by
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q] with q hq
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hq, mul_div_cancel_right₀ _ hd]
  have haesm : AEStronglyMeasurable (fun q ↦ P q.1 q.2.1 q.2.2)
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) :=
    haesm_rec.congr hae_eq
  rw [memLp_two_iff_integrable_sq haesm]
  have hint_vec : Integrable (fun q ↦ ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 / (d : ℝ))
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) := by
    have hpow : Integrable (fun q ↦ ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2)
        (estimatorJointMeasure p (scaledSphereMeasure d) Q) := by
      simpa using hP_L2.integrable_norm_pow two_ne_zero
    exact hpow.div_const (d : ℝ)
  refine hint_vec.congr ?_
  filter_upwards [ae_norm_sq_estimatorJointMeasure p Q] with q hq
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, mul_div_cancel_right₀ _ hd]

/-- Exact second-moment identity `Var[P v] = d * 𝔼[P^2] - ‖∇ f x‖^2` for any square-integrable
unbiased scalar estimator `P` paired with direction `v ~ scaledSphereMeasure d`. -/
theorem estimatorVariance_eq_mul_integral_sq_sub {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : PMF ℕ+} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {x : EuclideanSpace ℝ (Fin d)}
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q))
    (hP_mean : ∫ q, P q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) Q = ∇ f x) :
    estimatorVariance f p (scaledSphereMeasure d) Q x P =
      (d : ℝ) * (∫ q, (P q.1 q.2.1 q.2.2) ^ 2
        ∂estimatorJointMeasure p (scaledSphereMeasure d) Q) - ‖∇ f x‖ ^ 2 := by
  let μJ := estimatorJointMeasure p (scaledSphereMeasure d) Q
  have hscal_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2) 2 μJ := memLp_two_scalar_of_smul hP_L2
  have hint_norm_sq : Integrable (fun q ↦ ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2) μJ := by
    simpa using hP_L2.integrable_norm_pow two_ne_zero
  have hint_vec : Integrable (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) μJ :=
    hP_L2.integrable one_le_two
  have hint_inner : Integrable (fun q ↦ 2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ) μJ := by
    have h1 : Integrable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ⟪∇ f x, P q.1 q.2.1 q.2.2 • q.2.1⟫_ℝ) μJ :=
      (innerSL ℝ (∇ f x)).integrable_comp hint_vec
    have hsymm : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
          2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ) =
        fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
          2 * ⟪∇ f x, P q.1 q.2.1 q.2.2 • q.2.1⟫_ℝ := by
      ext q; rw [real_inner_comm]
    rw [hsymm]
    exact h1.const_mul 2
  have hint_const : Integrable (fun _ : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ ‖∇ f x‖ ^ 2) μJ :=
    integrable_const _
  rw [estimatorVariance_def]
  have hexpand : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖ ^ 2) =
      fun q ↦ (‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 -
        2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ) + ‖∇ f x‖ ^ 2 := by
    ext q; exact norm_sub_sq_real _ _
  have hsplit1 :
      ∫ q, (‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 -
          2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ) + ‖∇ f x‖ ^ 2 ∂μJ =
      (∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 -
          2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ ∂μJ) +
        ∫ q, ‖∇ f x‖ ^ 2 ∂μJ :=
    integral_add (hint_norm_sq.sub hint_inner) hint_const
  have hsplit2 :
      ∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 -
          2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ ∂μJ =
      (∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 ∂μJ) -
        ∫ q, 2 * ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ ∂μJ :=
    integral_sub hint_norm_sq hint_inner
  change ∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1 - ∇ f x‖ ^ 2 ∂μJ =
    (d : ℝ) * (∫ q, (P q.1 q.2.1 q.2.2) ^ 2 ∂μJ) - ‖∇ f x‖ ^ 2
  rw [hexpand, hsplit1, hsplit2, integral_const_mul, integral_const]
  have hnorm_eq : ∫ q, ‖P q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 ∂μJ =
      (d : ℝ) * ∫ q, (P q.1 q.2.1 q.2.2) ^ 2 ∂μJ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q] with q hq
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq, mul_comm]
  have hinner_eq : ∫ q, ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ ∂μJ = ‖∇ f x‖ ^ 2 := by
    have hcomm := (innerSL ℝ (∇ f x)).integral_comp_comm hint_vec
    dsimp only [innerSL_apply_apply] at hcomm
    have hsymm : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
          ⟪P q.1 q.2.1 q.2.2 • q.2.1, ∇ f x⟫_ℝ) =
        fun q ↦ ⟪∇ f x, P q.1 q.2.1 q.2.2 • q.2.1⟫_ℝ := by
      ext q; rw [real_inner_comm]
    rw [hsymm, hcomm, hP_mean, real_inner_self_eq_norm_sq]
  rw [hnorm_eq, hinner_eq, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Conditional-variance decomposition for any square-integrable unbiased estimator `P` in
`InUnbiasedFamily` on `scaledSphereMeasure d`:
`Var[P v] = d * 𝔼[(P - P_4)^2] + Var[P_4 v]`. -/
theorem estimatorVariance_eq_add_estimatorP4 {d : ℕ} [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    {Q : Measure Ω} {x : EuclideanSpace ℝ (Fin d)}
    {P : ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hP : InUnbiasedFamily f μ p (scaledSphereMeasure d) Q x P)
    (hP_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q))
    (hP4_L2 : MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)))
    (hP_mean : ∫ q, P q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) Q = ∇ f x)
    (hP4_mean : ∫ q, estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1) = ∇ f x) :
    estimatorVariance f p (scaledSphereMeasure d) Q x P =
      (d : ℝ) * (∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2
        ∂estimatorJointMeasure p (scaledSphereMeasure d) Q) +
      estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
        (estimatorP4 f μ p x) := by
  rcases inUnbiasedFamily_iff.mp hP with ⟨hfC1, _, _, _, hQ_prob, _, hP_cond⟩
  let V := scaledSphereMeasure d
  let μPQ := estimatorJointMeasure p V Q
  let μP4 := estimatorJointMeasure p V (uniformFinMeasure 1)
  have hvarP := estimatorVariance_eq_mul_integral_sq_sub hP_L2 hP_mean
  have hvarP4 := estimatorVariance_eq_mul_integral_sq_sub hP4_L2 hP4_mean
  have hscalP : MemLp (fun q ↦ P q.1 q.2.1 q.2.2) 2 μPQ := memLp_two_scalar_of_smul hP_L2
  have hscalP4 : MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2) 2 μP4 :=
    memLp_two_scalar_of_smul hP4_L2
  have hmeas_tel_nv : Measurable (fun nv : ℕ+ × EuclideanSpace ℝ (Fin d) ↦
      telescopingTerm f μ p x nv.1 nv.2) := by
    have hf_cont : Continuous f := hfC1.continuous
    have hcont_dq : ∀ m : ℝ, Continuous (fun v ↦ diffQuotient f x v m) := fun m ↦ by
      simp_rw [diffQuotient_apply]
      have hpath : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ x + m • v) :=
        continuous_const.add ((continuous_const (y := m)).smul continuous_id)
      exact ((hf_cont.comp hpath).sub continuous_const).div_const m
    have hmeas_q1 : Measurable (fun nv : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
        telescopingTerm f μ p x nv.1 nv.2.1) := by
      refine measurable_joint_of_measurable fun n _ ↦ ?_
      simp_rw [telescopingTerm_apply]
      exact ((hcont_dq (μ 1)).add
        (((hcont_dq (μ (n + 1))).sub (hcont_dq (μ n))).div_const (p n).toReal)).measurable
    exact hmeas_q1.comp
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (0 : Fin 1)))))
  have hmeas_proj_PQ : Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmeas_proj_P4 : Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmap_PQ : μPQ.map (fun q ↦ (q.1, q.2.1)) = p.toMeasure.prod V := by
    rw [show μPQ = p.toMeasure.prod (V.prod Q) from estimatorJointMeasure_def p V Q]
    have hcomp : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ (q.1, q.2.1)) =
        Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_prod_map p.toMeasure (V.prod Q) measurable_id measurable_fst,
      Measure.map_id, show (V.prod Q).map Prod.fst = V from Measure.fst_prod]
  have hmap_P4 : μP4.map (fun q ↦ (q.1, q.2.1)) = p.toMeasure.prod V := by
    rw [show μP4 = p.toMeasure.prod (V.prod (uniformFinMeasure 1)) from
      estimatorJointMeasure_def p V (uniformFinMeasure 1)]
    have hcomp : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦ (q.1, q.2.1)) =
        Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_prod_map p.toMeasure (V.prod (uniformFinMeasure 1))
      measurable_id measurable_fst, Measure.map_id,
      show (V.prod (uniformFinMeasure 1)).map Prod.fst = V from Measure.fst_prod]
  have htel_L2_nv : MemLp (fun nv ↦ telescopingTerm f μ p x nv.1 nv.2) 2
      (p.toMeasure.prod V) := by
    rw [← hmap_P4, memLp_map_measure_iff hmeas_tel_nv.aestronglyMeasurable
      hmeas_proj_P4.aemeasurable]
    have hcongr : (fun nv ↦ telescopingTerm f μ p x nv.1 nv.2) ∘ (fun q ↦ (q.1, q.2.1)) =
        fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 := by
      ext q; simp [estimatorP4_apply]
    simpa only [hcongr] using hscalP4
  have htel_L2_PQ : MemLp (fun q ↦ telescopingTerm f μ p x q.1 q.2.1) 2 μPQ := by
    have h := htel_L2_nv
    rw [← hmap_PQ, memLp_map_measure_iff hmeas_tel_nv.aestronglyMeasurable
      hmeas_proj_PQ.aemeasurable] at h
    exact h
  have hint_tel_sq_eq : ∫ q, (telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ =
      ∫ q, (estimatorP4 f μ p x q.1 q.2.1 q.2.2) ^ 2 ∂μP4 := by
    have hmeas_sq : Measurable (fun nv : ℕ+ × EuclideanSpace ℝ (Fin d) ↦
        (telescopingTerm f μ p x nv.1 nv.2) ^ 2) := hmeas_tel_nv.pow_const 2
    have h1 := integral_map hmeas_proj_PQ.aemeasurable hmeas_sq.aestronglyMeasurable
      (μ := μPQ)
    have h2 := integral_map hmeas_proj_P4.aemeasurable hmeas_sq.aestronglyMeasurable
      (μ := μP4)
    rw [hmap_PQ] at h1
    rw [hmap_P4] at h2
    simp only [estimatorP4_apply]
    exact h1.symm.trans h2
  have hdiff_L2 : MemLp (fun q ↦ P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) 2 μPQ :=
    hscalP.sub htel_L2_PQ
  have hint_diff_sq : Integrable
      (fun q ↦ (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2) μPQ :=
    (memLp_two_iff_integrable_sq hdiff_L2.aestronglyMeasurable).mp hdiff_L2
  have hint_tel_sq : Integrable (fun q ↦ (telescopingTerm f μ p x q.1 q.2.1) ^ 2) μPQ :=
    (memLp_two_iff_integrable_sq htel_L2_PQ.aestronglyMeasurable).mp htel_L2_PQ
  have hint_cross : Integrable
      (fun q ↦ 2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
        telescopingTerm f μ p x q.1 q.2.1)) μPQ :=
    (hdiff_L2.integrable_mul htel_L2_PQ).const_mul 2
  have hcross_zero : ∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
      telescopingTerm f μ p x q.1 q.2.1 ∂μPQ = 0 := by
    have hint_prod : Integrable
        (fun q ↦ (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
          telescopingTerm f μ p x q.1 q.2.1) (p.toMeasure.prod (V.prod Q)) := by
      have hmul := hdiff_L2.integrable_mul htel_L2_PQ
      change Integrable
        (fun q ↦ (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
          telescopingTerm f μ p x q.1 q.2.1) μPQ at hmul
      rwa [show μPQ = p.toMeasure.prod (V.prod Q) from estimatorJointMeasure_def p V Q] at hmul
    rw [show μPQ = p.toMeasure.prod (V.prod Q) from estimatorJointMeasure_def p V Q,
      integral_prod _ hint_prod]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun n ↦ ?_)
    by_cases hslice : Integrable
        (fun vw : EuclideanSpace ℝ (Fin d) × Ω ↦
          (P n vw.1 vw.2 - telescopingTerm f μ p x n vw.1) * telescopingTerm f μ p x n vw.1)
        (V.prod Q)
    · have hslice_rw :
          ∫ vw : EuclideanSpace ℝ (Fin d) × Ω,
            (P n vw.1 vw.2 - telescopingTerm f μ p x n vw.1) *
              telescopingTerm f μ p x n vw.1 ∂V.prod Q =
          ∫ v, ∫ ω, (P n v ω - telescopingTerm f μ p x n v) *
            telescopingTerm f μ p x n v ∂Q ∂V :=
        integral_prod _ hslice
      change (∫ vw : EuclideanSpace ℝ (Fin d) × Ω,
            (P n vw.1 vw.2 - telescopingTerm f μ p x n vw.1) *
              telescopingTerm f μ p x n vw.1 ∂V.prod Q) = 0
      rw [hslice_rw]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hP_cond n] with v hv
      change (∫ ω, (P n v ω - telescopingTerm f μ p x n v) *
        telescopingTerm f μ p x n v ∂Q) = 0
      rw [integral_mul_const, integral_sub hv.1 (integrable_const _), hv.2, integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self, zero_mul]
    · exact integral_undef hslice
  have hexpand : (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦ (P q.1 q.2.1 q.2.2) ^ 2) =
      fun q ↦ ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 +
        2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
          telescopingTerm f μ p x q.1 q.2.1)) +
        (telescopingTerm f μ p x q.1 q.2.1) ^ 2 := by
    ext q; ring
  have hsplit1 :
      ∫ q, ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 +
          2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
            telescopingTerm f μ p x q.1 q.2.1)) +
          (telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ =
      (∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 +
          2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
            telescopingTerm f μ p x q.1 q.2.1) ∂μPQ) +
        ∫ q, (telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ :=
    integral_add (hint_diff_sq.add hint_cross) hint_tel_sq
  have hsplit2 :
      ∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 +
          2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
            telescopingTerm f μ p x q.1 q.2.1) ∂μPQ =
      (∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ) +
        ∫ q, 2 * ((P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) *
          telescopingTerm f μ p x q.1 q.2.1) ∂μPQ :=
    integral_add hint_diff_sq hint_cross
  have hP_sq_eq : ∫ q, (P q.1 q.2.1 q.2.2) ^ 2 ∂μPQ =
      (∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ) +
        (∫ q, (estimatorP4 f μ p x q.1 q.2.1 q.2.2) ^ 2 ∂μP4) := by
    rw [hexpand, hsplit1, hsplit2, integral_const_mul, hcross_zero, mul_zero,
      add_zero, hint_tel_sq_eq]
  change estimatorVariance f p V Q x P =
    (d : ℝ) * (∫ q, (P q.1 q.2.1 q.2.2 - telescopingTerm f μ p x q.1 q.2.1) ^ 2 ∂μPQ) +
      estimatorVariance f p V (uniformFinMeasure 1) x (estimatorP4 f μ p x)
  rw [hvarP, hvarP4, hP_sq_eq]
  ring

/-! ### 3. Variance Analysis of `estimatorP4` -/

private noncomputable def remainderTelescoping {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ+)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffRemainder f x v (μ 1) +
    (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal

private theorem summable_shift_pnat {g : ℕ+ → ℝ} (hg : Summable g) :
    Summable (fun n : ℕ+ ↦ g (n + 1)) :=
  hg.comp_injective fun _ _ h ↦ by simpa using h

/-- Telescoping sum identity `∑' n, (δ(μ_{n+1}) - δ(μ_n)) = -δ(μ_1)` under `HasLipschitzGrad`
and positive summable stepsizes. -/
theorem hasSum_diffRemainder_sub {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun n : ℕ+ ↦ diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n))
      (-diffRemainder f x v (μ 1)) := by
  have hseq : IsStepsizeSeq μ := isStepsizeSeq_of_summable hμ_pos hμ_sum
  have hsum_abs : Summable (fun n : ℕ+ ↦
      |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (((summable_shift_pnat hμ_sum).add hμ_sum).mul_left (L / 2 * ‖v‖ ^ 2))
    calc |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)|
        ≤ L / 2 * |μ (n + 1) - μ n| * ‖v‖ ^ 2 :=
          abs_diffRemainder_sub_le hfL x v (hμ_pos (n + 1)) (hμ_pos n)
      _ ≤ L / 2 * (|μ (n + 1)| + |μ n|) * ‖v‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sub _ _) (div_nonneg hfL.nonneg zero_le_two))
            (sq_nonneg _)
      _ = L / 2 * ‖v‖ ^ 2 * (μ (n + 1) + μ n) := by
          rw [abs_of_pos (hμ_pos (n + 1)), abs_of_pos (hμ_pos n)]; ring
  let g : ℕ → ℝ := fun k ↦ diffRemainder f x v (μ (Nat.succPNat k))
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have hμ_nat : Tendsto (fun k : ℕ ↦ μ (Nat.succPNat k)) atTop (𝓝 0) :=
      hseq.tendsto_zero.comp OrderIso.pnatIsoNat.symm.tendsto_atTop
    have hdom : Tendsto (fun k : ℕ ↦ L / 2 * ‖μ (Nat.succPNat k)‖ * ‖v‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hμ_nat.norm.const_mul (L / 2)).mul_const (‖v‖ ^ 2)
    refine squeeze_zero_norm (fun k ↦ ?_) hdom
    have hk := abs_diffRemainder_le hfL x v (hμ_pos (Nat.succPNat k)).ne'
    simpa only [g, Real.norm_eq_abs] using hk
  have hg0 : g 0 = diffRemainder f x v (μ 1) := rfl
  have htel_nat : HasSum (fun k : ℕ ↦ g (k + 1) - g k) (-diffRemainder f x v (μ 1)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have ht : Tendsto (fun k : ℕ ↦ g k - g 0) atTop (𝓝 (-diffRemainder f x v (μ 1))) := by
        simpa [hg0] using hg_zero.sub_const (g 0)
      refine ht.congr fun N ↦ ?_
      rw [Finset.sum_range_sub g N]
    · have heq : (fun k : ℕ ↦ ‖g (k + 1) - g k‖) =
          (fun n : ℕ+ ↦ |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)|) ∘
            OrderIso.pnatIsoNat.symm := by
        ext k
        have hsucc : Nat.succPNat (k + 1) = Nat.succPNat k + 1 := Subtype.ext rfl
        simp [g, Real.norm_eq_abs, OrderIso.pnatIsoNat_symm_apply, hsucc]
      rw [heq]
      exact OrderIso.pnatIsoNat.symm.toEquiv.summable_iff.mpr hsum_abs
  have heq_pnat : (fun n : ℕ+ ↦ diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) =
      (fun k : ℕ ↦ g (k + 1) - g k) ∘ OrderIso.pnatIsoNat := by
    ext n
    have hn : Nat.succPNat (OrderIso.pnatIsoNat n) = n := by
      rw [← OrderIso.pnatIsoNat_symm_apply, OrderIso.symm_apply_apply]
    have hsucc : Nat.succPNat (OrderIso.pnatIsoNat n + 1) = n + 1 := by
      rw [show Nat.succPNat (OrderIso.pnatIsoNat n + 1) =
        Nat.succPNat (OrderIso.pnatIsoNat n) + 1 from Subtype.ext rfl, hn]
    dsimp only [Function.comp_apply, g]
    rw [hsucc, hn]
  rw [heq_pnat]
  exact OrderIso.pnatIsoNat.toEquiv.hasSum_iff.mpr htel_nat

private theorem integrable_and_integral_remainderTelescoping {d : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun n ↦ remainderTelescoping f μ p x n v) p.toMeasure ∧
      ∫ n, remainderTelescoping f μ p x n v ∂p.toMeasure = 0 := by
  have htel := hasSum_diffRemainder_sub hfL hμ_pos hμ_sum x v
  have hsum_norm : Summable (fun n : ℕ+ ↦
      (p n).toReal * ‖remainderTelescoping f μ p x n v‖) := by
    have hsum_diff : Summable (fun n : ℕ+ ↦
        |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)|) :=
      htel.summable.norm
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (fun n ↦ ?_)
      (((summable_pmf_toReal p).mul_right |diffRemainder f x v (μ 1)|).add hsum_diff)
    rw [Real.norm_eq_abs, remainderTelescoping]
    have hp_pos : 0 < (p n).toReal := hp.toReal_pos n
    calc (p n).toReal * |diffRemainder f x v (μ 1) +
            (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal|
        ≤ (p n).toReal * (|diffRemainder f x v (μ 1)| +
            |(diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hp_pos.le
      _ = (p n).toReal * |diffRemainder f x v (μ 1)| +
            |diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)| := by
          rw [abs_div, abs_of_pos hp_pos, mul_add, mul_div_cancel₀ _ hp_pos.ne']
  have hint : Integrable (fun n ↦ remainderTelescoping f μ p x n v) p.toMeasure :=
    integrable_pmf_of_summable hsum_norm
  refine ⟨hint, ?_⟩
  rw [PMF.integral_eq_tsum p _ hint]
  have hhasSum : HasSum (fun n : ℕ+ ↦ (p n).toReal • remainderTelescoping f μ p x n v) 0 := by
    have h1 : HasSum (fun n : ℕ+ ↦ (p n).toReal * diffRemainder f x v (μ 1))
        (diffRemainder f x v (μ 1)) := by
      simpa [one_mul] using (hasSum_pmf_toReal p).mul_right (diffRemainder f x v (μ 1))
    simpa [add_neg_cancel] using (h1.add htel).congr_fun fun n ↦ by
      simp only [remainderTelescoping, mul_add, mul_div_cancel₀ _ (hp.toReal_ne_zero n)]
  exact hhasSum.tsum_eq

private theorem memLp_two_estimatorP4_aux {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)) := by
  let V := scaledSphereMeasure d
  let Q₁ := uniformFinMeasure 1
  let μJ := estimatorJointMeasure p V Q₁
  have hcont_dq : ∀ m : ℝ, Continuous (fun v ↦ diffQuotient f x v m) := fun m ↦ by
    simp_rw [diffQuotient_apply]
    have hpath : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ x + m • v) :=
      continuous_const.add ((continuous_const (y := m)).smul continuous_id)
    exact ((hf_cont.comp hpath).sub continuous_const).div_const m
  have hmeas : Measurable
      (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
        estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) := by
    refine measurable_joint_of_measurable fun n _ ↦ ?_
    simp_rw [estimatorP4_apply, telescopingTerm_apply]
    exact (((hcont_dq (μ 1)).add
      (((hcont_dq (μ (n + 1))).sub (hcont_dq (μ n))).div_const (p n).toReal)).smul
      continuous_id).measurable
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ⟨(hmeas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let B : ℕ+ → ℝ := fun n ↦
    3 * (d : ℝ) * (‖∇ f x‖ ^ 2 * (d : ℝ) + L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
      L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2))
  have hae_le : ∀ᵐ q ∂μJ,
      ENNReal.ofReal ‖‖estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2‖ ≤
        ENNReal.ofReal (B q.1) := by
    filter_upwards [ae_norm_sq_estimatorJointMeasure p Q₁] with q hq
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases q with ⟨n, v, u⟩
    dsimp only at hq ⊢
    rw [estimatorP4_apply,
      telescopingTerm_eq_inner_add_diffRemainder f μ p x n v
        (hμ_pos 1).ne' (hμ_pos n).ne' (hμ_pos (n + 1)).ne',
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hq]
    have ha : ⟪∇ f x, v⟫_ℝ ^ 2 ≤ ‖∇ f x‖ ^ 2 * (d : ℝ) := by
      calc ⟪∇ f x, v⟫_ℝ ^ 2 = |⟪∇ f x, v⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖∇ f x‖ * ‖v‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖∇ f x‖ ^ 2 * (d : ℝ) := by rw [mul_pow, hq]
    have hb : (diffRemainder f x v (μ 1)) ^ 2 ≤ L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 := by
      have h1 := abs_diffRemainder_le hfL x v (hμ_pos 1).ne'
      rw [hq, abs_of_pos (hμ_pos 1)] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      linarith [show (L / 2 * μ 1 * (d : ℝ)) ^ 2 = L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 by ring]
    have hc : ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) /
          (p n).toReal) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) := by
      rw [div_pow, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg (p n).toReal)
      have h1 := abs_diffRemainder_sub_le hfL x v (hμ_pos (n + 1)) (hμ_pos n)
      rw [hq] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      linarith [show (L / 2 * |μ (n + 1) - μ n| * (d : ℝ)) ^ 2 =
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
    have h3 : ∀ r₁ r₂ r₃ : ℝ, (r₁ + r₂ + r₃) ^ 2 ≤ 3 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) := by
      intro r₁ r₂ r₃
      nlinarith [sq_nonneg (r₁ - r₂), sq_nonneg (r₁ - r₃), sq_nonneg (r₂ - r₃)]
    have hsum_le : (⟪∇ f x, v⟫_ℝ + diffRemainder f x v (μ 1) +
        (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal) ^ 2 ≤
        3 * (‖∇ f x‖ ^ 2 * (d : ℝ) + L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
          L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)) :=
      (h3 _ _ _).trans (by linarith)
    calc (⟪∇ f x, v⟫_ℝ + diffRemainder f x v (μ 1) +
          (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal) ^ 2 *
            (d : ℝ)
        ≤ 3 * (‖∇ f x‖ ^ 2 * (d : ℝ) + L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 +
            L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right hsum_le (Nat.cast_nonneg d)
      _ = B n := by dsimp [B]; ring
  refine lt_of_le_of_lt (lintegral_mono_ae hae_le) ?_
  have hmeasB : Measurable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
      ENNReal.ofReal (B q.1)) :=
    (Measurable.of_discrete (f := fun n ↦ ENNReal.ofReal (B n))).comp measurable_fst
  change ∫⁻ q, ENNReal.ofReal (B q.1) ∂μJ < ∞
  rw [show μJ = p.toMeasure.prod (V.prod Q₁) from estimatorJointMeasure_def p V Q₁,
    lintegral_prod _ hmeasB.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lintegral_countable']
  have hB_nn : ∀ n : ℕ+, 0 ≤ B n := fun n ↦ by
    dsimp [B]
    positivity
  have hterm : ∀ n : ℕ+, ENNReal.ofReal (B n) * p.toMeasure {n} =
      ENNReal.ofReal ((p n).toReal * B n) := by
    intro n
    rw [p.toMeasure_apply_singleton n MeasurableSet.of_discrete,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top n),
      mul_comm]
  simp_rw [hterm]
  have hsumB : Summable (fun n : ℕ+ ↦ (p n).toReal * B n) := by
    have heq : (fun n : ℕ+ ↦ (p n).toReal * B n) = fun n ↦
        (p n).toReal * (3 * (d : ℝ) *
          (‖∇ f x‖ ^ 2 * (d : ℝ) + L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2)) +
        (3 * (d : ℝ) * (L ^ 2 * (d : ℝ) ^ 2 / 4)) *
          ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) := by
      ext n
      have hp_ne : (p n).toReal ≠ 0 := hp.toReal_ne_zero n
      dsimp [B]
      field_simp [hp_ne]
    rw [heq]
    exact ((summable_pmf_toReal p).mul_right _).add (hvarrho.mul_left _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg ENNReal.toReal_nonneg (hB_nn n)) hsumB]
  exact ENNReal.ofReal_lt_top

/-- Square-integrability of `estimatorP4` under `HasLipschitzGrad` without `ContDiff ℝ 2`. -/
theorem memLp_two_estimatorP4_of_hasLipschitzGrad {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)) :=
  memLp_two_estimatorP4_aux hfL.continuous hfL hμ_pos hp hvarrho x

/-- Square-integrability of `estimatorP4` under second-order continuous differentiability,
`L`-Lipschitz gradient, positive stepsizes, a positive PMF, and finite `varrho`. -/
theorem memLp_two_estimatorP4 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)) :=
  memLp_two_estimatorP4_aux hfC2.continuous hfL hμ_pos hp hvarrho x

private theorem integral_joint_estimatorP4_aux {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ q, estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1) = ∇ f x := by
  have hL2 := memLp_two_estimatorP4_aux hf_cont hfL hμ_pos hp hvarrho x
  have hint : Integrable (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1)
      (p.toMeasure.prod ((scaledSphereMeasure d).prod (uniformFinMeasure 1))) := by
    simpa [estimatorJointMeasure_def] using hL2.integrable one_le_two
  rw [estimatorJointMeasure_def, integral_prod_symm _ hint]
  have hinner : ∀ vu : EuclideanSpace ℝ (Fin d) × Fin 1,
      ∫ n, estimatorP4 f μ p x n vu.1 vu.2 • vu.1 ∂p.toMeasure = ⟪∇ f x, vu.1⟫_ℝ • vu.1 := by
    intro ⟨v, u⟩
    have hrem := integrable_and_integral_remainderTelescoping hfL hμ_pos hμ_sum hp x v
    have heq : (fun n : ℕ+ ↦ estimatorP4 f μ p x n v u • v) =
        fun n ↦ ⟪∇ f x, v⟫_ℝ • v + remainderTelescoping f μ p x n v • v := by
      ext n
      rw [estimatorP4_apply,
        telescopingTerm_eq_inner_add_diffRemainder f μ p x n v
          (hμ_pos 1).ne' (hμ_pos n).ne' (hμ_pos (n + 1)).ne',
        remainderTelescoping, add_assoc, add_smul]
    rw [heq, integral_add (integrable_const _) (hrem.1.smul_const v), integral_const,
      probReal_univ, one_smul, integral_smul_const, hrem.2, zero_smul, add_zero]
  simp_rw [hinner]
  have hint_vu : Integrable
      (fun vu : EuclideanSpace ℝ (Fin d) × Fin 1 ↦ ⟪∇ f x, vu.1⟫_ℝ • vu.1)
      ((scaledSphereMeasure d).prod (uniformFinMeasure 1)) :=
    (hasIsotropicSecondMoment_scaledSphereMeasure.integrable_inner_smul (∇ f x)).comp_fst
      (ν := uniformFinMeasure 1)
  rw [integral_prod _ hint_vu]
  simp only [integral_const, probReal_univ, one_smul]
  exact hasIsotropicSecondMoment_scaledSphereMeasure.integral_inner_smul (∇ f x)

/-- Joint unbiasedness of `estimatorP4` under `HasLipschitzGrad` without `ContDiff ℝ 2`. -/
theorem integral_joint_estimatorP4_of_hasLipschitzGrad {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ q, estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1) = ∇ f x :=
  integral_joint_estimatorP4_aux hfL.continuous hfL hμ_pos hμ_sum hp hvarrho x

/-- Joint unbiasedness of `estimatorP4` under second-order continuous differentiability,
`L`-Lipschitz gradient, positive summable stepsizes, a positive PMF, and finite `varrho`. -/
theorem integral_joint_estimatorP4 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ q, estimatorP4 f μ p x q.1 q.2.1 q.2.2 • q.2.1
      ∂estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1) = ∇ f x :=
  integral_joint_estimatorP4_aux hfC2.continuous hfL hμ_pos hμ_sum hp hvarrho x

private theorem lemma_variance_p4_sharp_aux {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) ≤
        ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 3 / 4 * varrho μ p := by
  let V := scaledSphereMeasure d
  let Q₁ := uniformFinMeasure 1
  let μJ := estimatorJointMeasure p V Q₁
  have hL2 := memLp_two_estimatorP4_aux hf_cont hfL hμ_pos hp hvarrho x
  have hmean := integral_joint_estimatorP4_aux hf_cont hfL hμ_pos hμ_sum hp hvarrho x
  rw [estimatorVariance_eq_mul_integral_sq_sub hL2 hmean]
  have hscal_L2 : MemLp (fun q ↦ estimatorP4 f μ p x q.1 q.2.1 q.2.2) 2 μJ :=
    memLp_two_scalar_of_smul hL2
  have hint_sq : Integrable (fun q ↦ (estimatorP4 f μ p x q.1 q.2.1 q.2.2) ^ 2)
      (p.toMeasure.prod (V.prod Q₁)) := by
    simpa [μJ, estimatorJointMeasure_def] using
      (memLp_two_iff_integrable_sq hscal_L2.aestronglyMeasurable).mp hscal_L2
  have hsecond_moment_v : ∀ (v : EuclideanSpace ℝ (Fin d)) (u : Fin 1),
      ‖v‖ ^ 2 = (d : ℝ) →
      ∫ n, (estimatorP4 f μ p x n v u) ^ 2 ∂p.toMeasure ≤
        ⟪∇ f x, v⟫_ℝ ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
    intro v u hv
    let a := ⟪∇ f x, v⟫_ℝ
    let b := diffRemainder f x v (μ 1)
    let c : ℕ+ → ℝ := fun n ↦
      (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal
    have hrem := integrable_and_integral_remainderTelescoping hfL hμ_pos hμ_sum hp x v
    have hc_int : Integrable c p.toMeasure := by
      have heq : c = fun n ↦ remainderTelescoping f μ p x n v - b := by
        ext n; simp [c, b, remainderTelescoping]
      rw [heq]
      exact hrem.1.sub (integrable_const b)
    have hc_int_eq : ∫ n, c n ∂p.toMeasure = -b := by
      have heq : c = fun n ↦ remainderTelescoping f μ p x n v - b := by
        ext n; simp [c, b, remainderTelescoping]
      rw [heq, integral_sub hrem.1 (integrable_const b), hrem.2, integral_const,
        probReal_univ, smul_eq_mul, one_mul, zero_sub]
    have hc2_sum : Summable (fun n : ℕ+ ↦ (p n).toReal * ‖(c n) ^ 2‖) := by
      refine Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) (fun n ↦ ?_)
        (hvarrho.mul_left (L ^ 2 * (d : ℝ) ^ 2 / 4))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := abs_diffRemainder_sub_le hfL x v (hμ_pos (n + 1)) (hμ_pos n)
      rw [hv] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      have hp_pos : 0 < (p n).toReal := hp.toReal_pos n
      dsimp [c]
      rw [div_pow, show (p n).toReal * ((diffRemainder f x v (μ (n + 1)) -
            diffRemainder f x v (μ n)) ^ 2 / (p n).toReal ^ 2) =
          (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) ^ 2 / (p n).toReal by
        field_simp [hp_pos.ne']]
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      linarith [show (L / 2 * |μ (n + 1) - μ n| * (d : ℝ)) ^ 2 =
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
    have hc2_int : Integrable (fun n ↦ (c n) ^ 2) p.toMeasure :=
      integrable_pmf_of_summable hc2_sum
    have hexpand : (fun n : ℕ+ ↦ (estimatorP4 f μ p x n v u) ^ 2) =
        fun n ↦ ((a ^ 2 + b ^ 2) + 2 * a * remainderTelescoping f μ p x n v +
          2 * b * c n) + (c n) ^ 2 := by
      ext n
      rw [estimatorP4_apply,
        telescopingTerm_eq_inner_add_diffRemainder f μ p x n v
          (hμ_pos 1).ne' (hμ_pos n).ne' (hμ_pos (n + 1)).ne']
      dsimp [a, b, c, remainderTelescoping]
      ring
    have hint1 : Integrable (fun _ : ℕ+ ↦ a ^ 2 + b ^ 2) p.toMeasure := integrable_const _
    have hint2 : Integrable (fun n ↦ 2 * a * remainderTelescoping f μ p x n v) p.toMeasure :=
      hrem.1.const_mul (2 * a)
    have hint3 : Integrable (fun n ↦ 2 * b * c n) p.toMeasure := hc_int.const_mul (2 * b)
    have hsplit1 :
        ∫ n, ((a ^ 2 + b ^ 2 + 2 * a * remainderTelescoping f μ p x n v + 2 * b * c n) +
            (c n) ^ 2) ∂p.toMeasure =
        (∫ n, a ^ 2 + b ^ 2 + 2 * a * remainderTelescoping f μ p x n v + 2 * b * c n ∂p.toMeasure) +
          ∫ n, (c n) ^ 2 ∂p.toMeasure :=
      integral_add ((hint1.add hint2).add hint3) hc2_int
    have hsplit2 :
        ∫ n, a ^ 2 + b ^ 2 + 2 * a * remainderTelescoping f μ p x n v + 2 * b * c n ∂p.toMeasure =
        (∫ n, a ^ 2 + b ^ 2 + 2 * a * remainderTelescoping f μ p x n v ∂p.toMeasure) +
          ∫ n, 2 * b * c n ∂p.toMeasure :=
      integral_add (hint1.add hint2) hint3
    have hsplit3 :
        ∫ n, a ^ 2 + b ^ 2 + 2 * a * remainderTelescoping f μ p x n v ∂p.toMeasure =
        (∫ _ : ℕ+, a ^ 2 + b ^ 2 ∂p.toMeasure) +
          ∫ n, 2 * a * remainderTelescoping f μ p x n v ∂p.toMeasure :=
      integral_add hint1 hint2
    rw [hexpand, hsplit1, hsplit2, hsplit3,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, hrem.2, mul_zero, add_zero,
      integral_const_mul, hc_int_eq, PMF.integral_eq_tsum p _ hc2_int]
    have hc2_bound : ∑' n : ℕ+, (p n).toReal • (c n) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
      rw [varrho_def, ← tsum_mul_left]
      have hsummable_lhs : Summable (fun n : ℕ+ ↦ (p n).toReal • (c n) ^ 2) := by
        refine hc2_sum.congr fun n ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), smul_eq_mul]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hsummable_lhs
        (hvarrho.mul_left (L ^ 2 * (d : ℝ) ^ 2 / 4))
      have h1 := abs_diffRemainder_sub_le hfL x v (hμ_pos (n + 1)) (hμ_pos n)
      rw [hv] at h1
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at hsq
      have hp_pos : 0 < (p n).toReal := hp.toReal_pos n
      change (p n).toReal * (c n) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal)
      dsimp [c]
      rw [div_pow, show (p n).toReal * ((diffRemainder f x v (μ (n + 1)) -
            diffRemainder f x v (μ n)) ^ 2 / (p n).toReal ^ 2) =
          (diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) ^ 2 / (p n).toReal by
        field_simp [hp_pos.ne'], ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      linarith [show (L / 2 * |μ (n + 1) - μ n| * (d : ℝ)) ^ 2 =
        L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]
    linarith [sq_nonneg b]
  have hint_outer : Integrable
      (fun vu : EuclideanSpace ℝ (Fin d) × Fin 1 ↦
        ∫ n, (estimatorP4 f μ p x n vu.1 vu.2) ^ 2 ∂p.toMeasure) (V.prod Q₁) :=
    hint_sq.integral_prod_right
  have hint_inner_sq : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ) V := by
    have hcont : Continuous
        (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ) :=
      ((innerSL ℝ (∇ f x)).continuous).mul ((innerSL ℝ (∇ f x)).continuous)
    refine (hasIsotropicSecondMoment_scaledSphereMeasure.integrable_norm_sq.const_mul
        (‖∇ f x‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← sq]
    calc |⟪∇ f x, v⟫_ℝ| ^ 2
        ≤ (‖∇ f x‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖∇ f x‖ ^ 2 * ‖v‖ ^ 2 := by ring
  have hint_dom_vu : Integrable
      (fun vu : EuclideanSpace ℝ (Fin d) × Fin 1 ↦
        ⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p)
      (V.prod Q₁) :=
    (hint_inner_sq.comp_fst (ν := Q₁)).add (integrable_const _)
  have hae_vu : ∀ᵐ vu ∂(V.prod Q₁),
      (∫ n, (estimatorP4 f μ p x n vu.1 vu.2) ^ 2 ∂p.toMeasure) ≤
        ⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
    have hqp : QuasiMeasurePreserving Prod.fst (V.prod Q₁) V :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hqp.ae ae_norm_sq_scaledSphereMeasure] with ⟨v, u⟩ hv
    simpa [sq] using hsecond_moment_v v u hv
  have hsm_le : ∫ q, (estimatorP4 f μ p x q.1 q.2.1 q.2.2) ^ 2 ∂μJ ≤
      ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
    rw [show μJ = p.toMeasure.prod (V.prod Q₁) from estimatorJointMeasure_def p V Q₁,
      integral_prod_symm _ hint_sq]
    calc ∫ vu, (∫ n, (estimatorP4 f μ p x n vu.1 vu.2) ^ 2 ∂p.toMeasure) ∂(V.prod Q₁)
        ≤ ∫ vu, (⟪∇ f x, vu.1⟫_ℝ * ⟪∇ f x, vu.1⟫_ℝ +
            L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p) ∂(V.prod Q₁) :=
          integral_mono_ae hint_outer hint_dom_vu hae_vu
      _ = ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p := by
          rw [integral_prod _ hint_dom_vu]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          have hiso := (hasIsotropicSecondMoment_iff.mp
            (hasIsotropicSecondMoment_scaledSphereMeasure (d := d))).2.2
          have hsplit_v :
              ∫ v, ⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p ∂V =
              (∫ v, ⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ ∂V) +
                ∫ _ : EuclideanSpace ℝ (Fin d), L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p ∂V :=
            integral_add hint_inner_sq (integrable_const _)
          change (∫ v, ⟪∇ f x, v⟫_ℝ * ⟪∇ f x, v⟫_ℝ +
              L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p ∂V) =
            ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p
          rw [hsplit_v, hiso (∇ f x) (∇ f x), real_inner_self_eq_norm_sq,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  calc (d : ℝ) * (∫ q, (estimatorP4 f μ p x q.1 q.2.1 q.2.2) ^ 2 ∂μJ) - ‖∇ f x‖ ^ 2
      ≤ (d : ℝ) * (‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 2 / 4 * varrho μ p) - ‖∇ f x‖ ^ 2 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hsm_le hd_nn) _
    _ = ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 3 / 4 * varrho μ p := by ring

/-- Sharp variance upper bound `((d - 1) * ‖∇ f x‖^2 + L^2 * d^3 / 4 * varrho μ p)` for
`estimatorP4` requiring only `HasLipschitzGrad` without `ContDiff ℝ 2`. -/
theorem lemma_variance_p4_sharp {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) ≤
        ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + L ^ 2 * (d : ℝ) ^ 3 / 4 * varrho μ p :=
  lemma_variance_p4_sharp_aux hfL.continuous hfL hμ_pos hμ_sum hp hvarrho x

/-- Variance upper bound for `estimatorP4` matching the display constant in the source paper,
requiring only `HasLipschitzGrad` without `ContDiff ℝ 2`. -/
theorem lemma_variance_p4_of_hasLipschitzGrad {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) ≤
        ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
          L ^ 2 * (d : ℝ) ^ 3 / 2 * varrho μ p := by
  have hsharp := lemma_variance_p4_sharp hfL hμ_pos hμ_sum hp hvarrho x
  have h1 : 0 ≤ 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 := by positivity
  have h2 : 0 ≤ L ^ 2 * (d : ℝ) ^ 3 / 4 * varrho μ p := by
    have := varrho_nonneg μ p
    positivity
  linarith

/-- Variance upper bound for `estimatorP4` under second-order continuous differentiability,
`L`-Lipschitz gradient, positive summable stepsizes, a positive PMF, and finite `varrho`. -/
theorem lemma_variance_p4 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) ≤
        ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
          L ^ 2 * (d : ℝ) ^ 3 / 2 * varrho μ p := by
  have hsharp := lemma_variance_p4_sharp_aux hfC2.continuous hfL hμ_pos hμ_sum hp hvarrho x
  have h1 : 0 ≤ 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 := by positivity
  have h2 : 0 ≤ L ^ 2 * (d : ℝ) ^ 3 / 4 * varrho μ p := by
    have := varrho_nonneg μ p
    positivity
  linarith

/-- Variance upper bound for the four-point unbiased estimator `estimatorP4` over
`scaledSphereMeasure d` and `uniformFinMeasure 1`. -/
theorem thm_variance_p4 {d : ℕ} [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfC2 : ContDiff ℝ 2 f)
    (hfL : TauCeti.HasLipschitzGrad L f (∇ f))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) (hμ_sum : Summable μ)
    {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    (x : EuclideanSpace ℝ (Fin d)) :
    estimatorVariance f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
      (estimatorP4 f μ p x) ≤
        ((d : ℝ) - 1) * ‖∇ f x‖ ^ 2 + 3 * L ^ 2 / 4 * (d : ℝ) ^ 3 * (μ 1) ^ 2 +
          L ^ 2 * (d : ℝ) ^ 3 / 2 * varrho μ p :=
  lemma_variance_p4 hfC2 hfL hμ_pos hμ_sum hp hvarrho x

end Papers.arxiv_2510_19953
