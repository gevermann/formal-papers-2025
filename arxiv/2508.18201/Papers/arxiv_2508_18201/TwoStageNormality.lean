module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2508_18201.FirstStageQuantileClt

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Limiting Two-Stage Asymptotic Normality and Intended-Domain Witnesses

This module completes Section 3.3 (`Asymptotic Normality of the TS estimator`, lines 1199–1213) and
Appendix A.4 (`Proof of Theorem 3`, lines 1641–1659) of Braghadeesh Lakshminarayanan and Cristian
R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Asymptotic Normality on `tsLimitBeta` and `tsMultivariateLimitBeta`**:
   `tendstoInDistribution_limitingTwoStageEstimator`,
   `isTSAsymptoticallyNormal_limitingTwoStageEstimator`,
   `tendstoInDistribution_limitingTwoStageEstimator_singleQuantile`,
   `isTSAsymptoticallyNormal_limitingTwoStageEstimator_singleQuantile`,
   `tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator`,
   `tendstoInDistribution_multivariateLimitingTwoStageEstimator`, and
   `isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator`.
2. **Intended-Domain Joint Non-Vacuity Witnesses**:
   `hasDerivAt_cdf_gaussianReal_at_median` ($n = 1$) and
   `exists_intended_domain_ts_multivariate_normality_witness` ($n = 2, p = 2, d = 2$ Gaussian
   location-scale model $\mathcal{N}(\mu, \sigma^2)$ with continuous prior on
   $\mathbb{R} \times [1, 2]$, simultaneously inhabiting all consistency and multivariate
   asymptotic normality hypotheses with strictly positive definite $2 \times 2$ asymptotic
   covariance and `tsFullQuantileCov 2 f_q ≠ tsDiagonalQuantileCov 2 f_q`).

## Main declarations

- `Papers.«arxiv-2508.18201».tendstoInDistribution_limitingTwoStageEstimator`
- `Papers.«arxiv-2508.18201».isTSAsymptoticallyNormal_limitingTwoStageEstimator`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_limitingTwoStageEstimator_singleQuantile`
- `Papers.«arxiv-2508.18201».isTSAsymptoticallyNormal_limitingTwoStageEstimator_singleQuantile`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator`
- `Papers.«arxiv-2508.18201».tendstoInDistribution_multivariateLimitingTwoStageEstimator`
- `isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator`
- `Papers.«arxiv-2508.18201».hasDerivAt_cdf_gaussianReal_at_median`
- `Papers.«arxiv-2508.18201».gaussianLocScaleModel`
- `Papers.«arxiv-2508.18201».exists_intended_domain_ts_multivariate_normality_witness`

## Source correspondence

- Section 3.3 (`\label{thm: Asymptotic normality}`, `\label{rem: Asymptotic normality}`,
  `main_rough.tex` lines 1199–1213) and Appendix A.4 (`\label{appendix: proof_thm_3}`,
  `\label{eq: asdist test sample quantiles}`, `main_rough.tex` lines 1641–1659).

## Formalization notes

See `README.md#formalization-notes` (Item 2): on a single shared i.i.d. sample, the joint
asymptotic covariance of `firstStageCompression n` is `tsFullQuantileCov n f_q`
(`tendstoInDistribution_limitingTwoStageEstimator`), which coincides with
`tsDiagonalQuantileCov n f_q` for $n = 1$
(`tendstoInDistribution_limitingTwoStageEstimator_singleQuantile`) or on $n$ independent subsamples
(`tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator`). Also, lines 1204 and 1658 write
$\nabla \boldsymbol{J}(\boldsymbol{h}^{(0)}) \in \mathbb{R}^{m \times n}$ where the feature
dimension is $p$ (`Matrix (Fin p) (Fin n) ℝ`, matching $\bar{\boldsymbol{\beta}} \in \mathbb{R}^p$
and $\bar{\boldsymbol{\beta}} \in \mathbb{R}^{p \times d}$ in Remark 5).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### 1. Limiting Two-Stage Asymptotic Normality on `tsLimitBeta` and `tsMultivariateLimitBeta` -/

section UnconditionalTwoStageNormality

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Scalar Two-Stage Estimator Asymptotic Normality on `tsLimitBeta`**
(`\label{thm: Asymptotic normality}`): under the standing regularity conditions on a shared i.i.d.
test sample `Y₀` from `P_model θ₀`, the limiting Two-Stage estimator
`twoStageEstimator J (tsLimitBeta π P_model J)` satisfies
$\sqrt{N}(\hat{\theta}_0 - \theta_0) \xrightarrow{d}
\mathcal{N}(0, \Sigma_{\mathrm{TS}}(\bar{\boldsymbol{\beta}}, D_J,
\boldsymbol{\Sigma}_{\mathrm{full}}))$. -/
theorem tendstoInDistribution_limitingTwoStageEstimator (P : Measure Ω) [IsProbabilityMeasure P]
    {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    {D_J : Matrix (Fin p) (Fin n) ℝ} {f_q : Fin n → ℝ} {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_law : P.map (Y₀ 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : ∀ k : Fin n, 0 < f_q k)
    (hderiv_cdf : ∀ k : Fin n, HasDerivAt (cdf (P_model θ₀)) (f_q k)
      (populationQuantile (P_model θ₀) (quantileLevel n k)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P_model θ₀)))
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (twoStageEstimator J (tsLimitBeta π P_model J) (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0
        (tsAsymptoticNNVariance (tsLimitBeta π P_model J) D_J (tsFullQuantileCov n f_q))) := by
  have h_beta : tsLimitBeta π P_model J = β_star :=
    tsLimitBeta_eq_betaStar π P_model J β_star h_id h_supp h_int h_gram
  have h_ident_θ : secondStageModel J (tsLimitBeta π P_model J)
      (targetQuantileVec n (P.map (Y₀ 0))) = θ₀ := by
    rw [h_beta, h_law, secondStageModel_apply]; exact h_id θ₀ hθ₀
  have h_first : TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (firstStageCompression n (fun j : Fin N ↦ Y₀ j ω) - targetQuantileVec n (P.map (Y₀ 0))))
      atTop id (fun _ ↦ P) (multivariateGaussian 0 (tsFullQuantileCov n f_q)) :=
    tendstoInDistribution_firstStageCompression_of_continuous_cdf P n h_indep h_ident
      (h_law.symm ▸ h_cont_cdf) hf_q (fun k ↦ by rw [h_law]; exact hderiv_cdf k)
  exact tendstoInDistribution_twoStageEstimator_fullCov P
    (fun j ↦ (h_ident j).aemeasurable_fst) f_q h_first hJ_meas (h_law.symm ▸ hJ_deriv) h_ident_θ

/-- **`IsTSAsymptoticallyNormal` form of Scalar Two-Stage Asymptotic Normality** on
`tsLimitBeta π P_model J`. -/
theorem isTSAsymptoticallyNormal_limitingTwoStageEstimator (P : Measure Ω) [IsProbabilityMeasure P]
    {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    {D_J : Matrix (Fin p) (Fin n) ℝ} {f_q : Fin n → ℝ} {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_law : P.map (Y₀ 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : ∀ k : Fin n, 0 < f_q k)
    (hderiv_cdf : ∀ k : Fin n, HasDerivAt (cdf (P_model θ₀)) (f_q k)
      (populationQuantile (P_model θ₀) (quantileLevel n k)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P_model θ₀)))
    (hgrad : D_Jᵀ *ᵥ β_star.ofLp ≠ 0)
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSAsymptoticallyNormal P
      (fun N y ↦ twoStageEstimator (N := N) J (tsLimitBeta π P_model J) y) Y₀ θ₀
      (tsAsymptoticNNVariance (tsLimitBeta π P_model J) D_J (tsFullQuantileCov n f_q)) := by
  have h_beta : tsLimitBeta π P_model J = β_star :=
    tsLimitBeta_eq_betaStar π P_model J β_star h_id h_supp h_int h_gram
  exact ⟨tsAsymptoticNNVariance_pos (tsLimitBeta π P_model J) D_J
    (posDef_tsFullQuantileCov n fun k ↦ (hf_q k).ne') (h_beta.symm ▸ hgrad),
    tendstoInDistribution_limitingTwoStageEstimator P π P_model J β_star h_indep h_ident h_law hθ₀
      h_cont_cdf hf_q hderiv_cdf hJ_meas hJ_deriv h_id h_supp h_int h_gram⟩

/-- **Single-Quantile ($n = 1$) Scalar Two-Stage Asymptotic Normality** on `tsLimitBeta` with
`tsDiagonalQuantileCov 1 f_q`. -/
theorem tendstoInDistribution_limitingTwoStageEstimator_singleQuantile
    (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ} {Θ : Set ℝ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) {D_J : Matrix (Fin p) (Fin 1) ℝ} {f_q : Fin 1 → ℝ}
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : 0 < f_q 0)
    (hderiv_cdf : HasDerivAt (cdf (P_model θ₀)) (f_q 0)
      (populationQuantile (P_model θ₀) (quantileLevel 1 0)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec 1 (P_model θ₀)))
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec 1 (P_model θ)) r * J (targetQuantileVec 1 (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (twoStageEstimator J (tsLimitBeta π P_model J) (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0
        (tsAsymptoticNNVariance (tsLimitBeta π P_model J) D_J (tsDiagonalQuantileCov 1 f_q))) := by
  rw [← tsFullQuantileCov_fin_one_eq_tsDiagonalQuantileCov f_q]
  exact tendstoInDistribution_limitingTwoStageEstimator P π P_model J β_star h_indep h_ident h_law
    hθ₀ h_cont_cdf (fun k ↦ Subsingleton.elim k 0 ▸ hf_q)
    (fun k ↦ Subsingleton.elim k 0 ▸ hderiv_cdf) hJ_meas hJ_deriv h_id h_supp h_int h_gram

/-- **`IsTSAsymptoticallyNormal` form of Single-Quantile ($n = 1$) Two-Stage Asymptotic Normality**
on `tsLimitBeta` with `tsDiagonalQuantileCov 1 f_q`. -/
theorem isTSAsymptoticallyNormal_limitingTwoStageEstimator_singleQuantile
    (P : Measure Ω) [IsProbabilityMeasure P] {p : ℕ} {Θ : Set ℝ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) {D_J : Matrix (Fin p) (Fin 1) ℝ} {f_q : Fin 1 → ℝ}
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : 0 < f_q 0)
    (hderiv_cdf : HasDerivAt (cdf (P_model θ₀)) (f_q 0)
      (populationQuantile (P_model θ₀) (quantileLevel 1 0)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec 1 (P_model θ₀)))
    (hgrad : D_Jᵀ *ᵥ β_star.ofLp ≠ 0)
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec 1 (P_model θ)) r * J (targetQuantileVec 1 (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSAsymptoticallyNormal P
      (fun N y ↦ twoStageEstimator (N := N) J (tsLimitBeta π P_model J) y) Y₀ θ₀
      (tsAsymptoticNNVariance (tsLimitBeta π P_model J) D_J (tsDiagonalQuantileCov 1 f_q)) := by
  rw [← tsFullQuantileCov_fin_one_eq_tsDiagonalQuantileCov f_q]
  exact isTSAsymptoticallyNormal_limitingTwoStageEstimator P π P_model J β_star h_indep h_ident
    h_law hθ₀ h_cont_cdf (fun k ↦ Subsingleton.elim k 0 ▸ hf_q)
    (fun k ↦ Subsingleton.elim k 0 ▸ hderiv_cdf) hJ_meas hJ_deriv hgrad h_id h_supp h_int h_gram

/-- **Independent-Subsamples Scalar Two-Stage Asymptotic Normality** on `tsLimitBeta` with
`tsDiagonalQuantileCov n f_q` for arbitrary $n \in \mathbb{N}$. -/
theorem tendstoInDistribution_indepSubsampleLimitingTwoStageEstimator
    (P : Measure Ω) [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) {D_J : Matrix (Fin p) (Fin n) ℝ} {f_q : Fin n → ℝ}
    {Y_sub : Fin n → ℕ → Ω → ℝ} {θ₀ : ℝ}
    (h_step_indep : iIndepFun (fun (i : ℕ) ω (k : Fin n) ↦ Y_sub k i ω) P)
    (h_coord_indep : iIndepFun (fun k : Fin n ↦ Y_sub k 0) P)
    (h_step_ident : ∀ i, IdentDistrib (fun ω (k : Fin n) ↦ Y_sub k i ω)
      (fun ω (k : Fin n) ↦ Y_sub k 0 ω) P P)
    (h_law : ∀ k : Fin n, P.map (Y_sub k 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : ∀ k : Fin n, 0 < f_q k)
    (hderiv_cdf : ∀ k : Fin n, HasDerivAt (cdf (P_model θ₀)) (f_q k)
      (populationQuantile (P_model θ₀) (quantileLevel n k)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P_model θ₀)))
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (secondStageModel J (tsLimitBeta π P_model J)
        (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω)) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0
        (tsAsymptoticNNVariance (tsLimitBeta π P_model J) D_J (tsDiagonalQuantileCov n f_q))) := by
  let β_bar := tsLimitBeta π P_model J
  have h_beta : β_bar = β_star :=
    tsLimitBeta_eq_betaStar π P_model J β_star h_id h_supp h_int h_gram
  have h_ident_θ : secondStageModel J β_bar (targetQuantileVec n (P_model θ₀)) = θ₀ := by
    rw [h_beta, secondStageModel_apply]; exact h_id θ₀ hθ₀
  rcases eq_or_ne n 0 with rfl | hn
  · have h_zero (N : ℕ) (ω : Ω) :
        Real.sqrt (N : ℝ) * (secondStageModel J β_bar
          (indepSubsampleFirstStageCompression 0 (fun k (j : Fin N) ↦ Y_sub k j ω)) - θ₀) = 0 := by
      rw [← h_ident_θ, Subsingleton.elim (indepSubsampleFirstStageCompression 0 _)
        (targetQuantileVec 0 (P_model θ₀)), sub_self, mul_zero]
    have hv0 : tsAsymptoticNNVariance β_bar D_J (tsDiagonalQuantileCov 0 f_q) = 0 := by
      apply NNReal.coe_injective
      rw [coe_tsAsymptoticNNVariance_of_posSemidef β_bar D_J (posSemidef_tsDiagonalQuantileCov 0 _),
        tsAsymptoticVariance_eq_dotProduct_mulVec]
      simp
    change TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
      (secondStageModel J β_bar
        (indepSubsampleFirstStageCompression 0 (fun k (j : Fin N) ↦ Y_sub k j ω)) - θ₀))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (tsAsymptoticNNVariance β_bar D_J (tsDiagonalQuantileCov 0 f_q)))
    simp_rw [h_zero, hv0]
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, tendsto_const_nhds.congr fun _ ↦ ?_⟩
    ext; simp [gaussianReal_zero_var]
  · have k0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hY0_aem : AEMeasurable (Y_sub k0 0) P :=
      (measurable_pi_apply k0).comp_aemeasurable (h_step_ident 0).aemeasurable_fst
    have : IsProbabilityMeasure (P_model θ₀) := h_law k0 ▸
      ⟨by simp [Measure.map_apply_of_aemeasurable hY0_aem MeasurableSet.univ]⟩
    have h_first := tendstoInDistribution_indepSubsampleFirstStageCompression P n h_step_indep
      h_coord_indep h_step_ident h_law hf_q
      (fun k ↦ cdf_populationQuantile (P_model θ₀) h_cont_cdf
        (quantileLevel_pos n k) (quantileLevel_lt_one n k)) hderiv_cdf
    let grad : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (D_Jᵀ *ᵥ β_bar.ofLp)
    have hS := posSemidef_tsDiagonalQuantileCov n f_q
    have hg_meas : Measurable (secondStageModel J β_bar) :=
      (continuous_const.inner continuous_id).measurable.comp hJ_meas
    have hgY (N : ℕ) : AEMeasurable (fun ω ↦ secondStageModel J β_bar
        (indepSubsampleFirstStageCompression n (fun k (j : Fin N) ↦ Y_sub k j ω))) P :=
      (hg_meas.comp (measurable_indepSubsampleFirstStageCompression n)).comp_aemeasurable
        (AEMeasurable.of_eval fun k ↦ AEMeasurable.of_eval fun j ↦
          (measurable_pi_apply k).comp_aemeasurable (h_step_ident j).aemeasurable_fst)
    have hv_eq : (⟨grad.ofLp ⬝ᵥ (tsDiagonalQuantileCov n f_q).mulVec grad.ofLp,
        hS.dotProduct_mulVec_nonneg grad.ofLp⟩ : ℝ≥0) =
        tsAsymptoticNNVariance β_bar D_J (tsDiagonalQuantileCov n f_q) := by
      apply NNReal.coe_injective
      rw [coe_tsAsymptoticNNVariance_of_posSemidef β_bar D_J hS,
        tsAsymptoticVariance_eq_dotProduct_mulVec]; rfl
    have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    rw [← h_ident_θ]
    exact tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
      hS hsqrt_top h_first HasLaw.id hgY
      (hasFDerivAt_secondStageModel β_bar hJ_deriv) (hv_eq ▸ HasLaw.id)

/-- **Multivariate Two-Stage Estimator Asymptotic Normality on `tsMultivariateLimitBeta`**
(`\label{rem: Asymptotic normality}`): under the standing regularity conditions in parameter
dimension $d$, $\sqrt{N}(\hat{\boldsymbol{\theta}}_{\mathrm{TS}}(\boldsymbol{y}_N^{(0)}) -
\boldsymbol{\theta}_0) \xrightarrow{d} \mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_{\mathrm{TS}}(\bar{\boldsymbol{B}}, D_J,
\boldsymbol{\Sigma}_{\mathrm{full}}))$. -/
theorem tendstoInDistribution_multivariateLimitingTwoStageEstimator
    (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {D_J : Matrix (Fin p) (Fin n) ℝ} {f_q : Fin n → ℝ} {Y₀ : ℕ → Ω → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_law : P.map (Y₀ 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : ∀ k : Fin n, 0 < f_q k)
    (hderiv_cdf : ∀ k : Fin n, HasDerivAt (cdf (P_model θ₀)) (f_q k)
      (populationQuantile (P_model θ₀) (quantileLevel n k)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P_model θ₀)))
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) •
      (multivariateTwoStageEstimator J (tsMultivariateLimitBeta π P_model J)
        (fun j : Fin N ↦ Y₀ j ω) - θ₀))
      atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (tsMultivariateAsymptoticCov
        (tsMultivariateLimitBeta π P_model J) D_J (tsFullQuantileCov n f_q))) := by
  have h_beta : tsMultivariateLimitBeta π P_model J = B_star :=
    tsMultivariateLimitBeta_eq_betaStar π P_model J B_star h_id h_supp h_int h_gram
  have h_ident_θ : multivariateSecondStageModel J (tsMultivariateLimitBeta π P_model J)
      (targetQuantileVec n (P.map (Y₀ 0))) = θ₀ := by
    rw [h_beta, h_law]; exact h_id θ₀ hθ₀
  have h_first := tendstoInDistribution_firstStageCompression_of_continuous_cdf P n h_indep h_ident
    (h_law.symm ▸ h_cont_cdf) hf_q (fun k ↦ by rw [h_law]; exact hderiv_cdf k)
  exact tendstoInDistribution_multivariateTwoStageEstimator_of_firstStage P
    (fun j ↦ (h_ident j).aemeasurable_fst) (posSemidef_tsFullQuantileCov n f_q) h_first hJ_meas
    (h_law.symm ▸ hJ_deriv) h_ident_θ

/-- **`IsTSMultivariateAsymptoticallyNormal` form of Multivariate Two-Stage Asymptotic Normality**
on `tsMultivariateLimitBeta`. -/
theorem isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator
    (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {D_J : Matrix (Fin p) (Fin n) ℝ} {f_q : Fin n → ℝ} {Y₀ : ℕ → Ω → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_law : P.map (Y₀ 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_cont_cdf : Continuous (cdf (P_model θ₀))) (hf_q : ∀ k : Fin n, 0 < f_q k)
    (hderiv_cdf : ∀ k : Fin n, HasDerivAt (cdf (P_model θ₀)) (f_q k)
      (populationQuantile (P_model θ₀) (quantileLevel n k)))
    (hJ_meas : Measurable J) (hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap D_J.toEuclideanLin) (targetQuantileVec n (P_model θ₀)))
    (hinj : Function.Injective (D_Jᵀ * B_star).mulVec)
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSMultivariateAsymptoticallyNormal P
      (fun N y ↦ multivariateTwoStageEstimator (N := N) J
        (tsMultivariateLimitBeta π P_model J) y) Y₀ θ₀
      (tsMultivariateAsymptoticCov (tsMultivariateLimitBeta π P_model J) D_J
        (tsFullQuantileCov n f_q)) := by
  have h_beta : tsMultivariateLimitBeta π P_model J = B_star :=
    tsMultivariateLimitBeta_eq_betaStar π P_model J B_star h_id h_supp h_int h_gram
  exact ⟨posDef_tsMultivariateAsymptoticCov (posDef_tsFullQuantileCov n fun k ↦ (hf_q k).ne')
    (h_beta.symm ▸ hinj),
    tendstoInDistribution_multivariateLimitingTwoStageEstimator P π P_model J B_star h_indep
      h_ident h_law hθ₀ h_cont_cdf hf_q hderiv_cdf hJ_meas hJ_deriv h_id h_supp h_int h_gram⟩

end UnconditionalTwoStageNormality

/-! ### 2. Intended-Domain Joint Witnesses ($n = 1$ Median & $n = 2, p = 2, d = 2$ Gaussian) -/

/-- **Standard normal quantile density witness at the median ($\gamma_1 = 1 / 2$)**. -/
theorem hasDerivAt_cdf_gaussianReal_at_median :
    populationQuantile (gaussianReal 0 1) (quantileLevel 1 0) = 0 ∧
    cdf (gaussianReal 0 1) (populationQuantile (gaussianReal 0 1) (quantileLevel 1 0)) =
      quantileLevel 1 0 ∧ 0 < gaussianPDFReal 0 1 0 ∧
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 0)
      (populationQuantile (gaussianReal 0 1) (quantileLevel 1 0)) := by
  have hγ_eq : quantileLevel 1 0 = 1 / 2 := by rw [quantileLevel_apply]; norm_num
  have hq0 : populationQuantile (gaussianReal 0 1) (quantileLevel 1 0) = 0 := by
    rw [hγ_eq, populationQuantile_gaussianReal_one_half]
  have hcdf0 : cdf (gaussianReal 0 1) (populationQuantile (gaussianReal 0 1) (quantileLevel 1 0)) =
      quantileLevel 1 0 := by
    rw [hq0, hγ_eq, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  refine ⟨hq0, hcdf0, gaussianPDFReal_pos 0 1 0 one_ne_zero, ?_⟩
  rw [hq0]; exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0

/-- Parametric 2D Gaussian location-scale model
$P_{\mathrm{model}}(\mu, \sigma) = \mathcal{N}(\mu, \sigma^2)$ for
$\boldsymbol{\theta} = (\mu, \sigma) \in \mathbb{R}^2$. -/
def gaussianLocScaleModel (θ : EuclideanSpace ℝ (Fin 2)) : Measure ℝ :=
  gaussianReal (θ 0) ⟨(θ 1) ^ 2, sq_nonneg (θ 1)⟩

/-- Unfolding of `gaussianLocScaleModel`. -/
theorem gaussianLocScaleModel_def (θ : EuclideanSpace ℝ (Fin 2)) :
    gaussianLocScaleModel θ = gaussianReal (θ 0) ⟨(θ 1) ^ 2, sq_nonneg (θ 1)⟩ := by rfl

/-- `gaussianLocScaleModel θ` is a probability measure on `ℝ` for every `θ`. -/
instance instIsProbabilityMeasureGaussianLocScaleModel (θ : EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (gaussianLocScaleModel θ) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal (θ 0) ⟨(θ 1) ^ 2, sq_nonneg (θ 1)⟩

private theorem targetQuantileVec_gaussianLocScaleModel_apply {θ : EuclideanSpace ℝ (Fin 2)}
    (hσ : 0 < θ 1) (k : Fin 2) :
    targetQuantileVec 2 (gaussianLocScaleModel θ) k =
      θ 0 + θ 1 * populationQuantile (gaussianReal 0 1) (quantileLevel 2 k) := by
  rw [targetQuantileVec_apply, populationQuantile_def, populationQuantile_def,
    gaussianLocScaleModel_def,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul (θ 0) ⟨(θ 1) ^ 2, sq_nonneg (θ 1)⟩
      (quantileLevel_mem_Ioo 2 k)]
  change θ 0 + Real.sqrt ((θ 1) ^ 2) * (gaussianReal 0 1).quantile (quantileLevel 2 k) = _
  rw [Real.sqrt_sq hσ.le]

/-- **Genuine Multi-Quantile Multivariate ($n = 2, p = 2, d = 2$) Intended-Domain Witness**: on the
2-parameter Gaussian location-scale family $P_{\mathrm{model}}(\mu, \sigma) =
\mathcal{N}(\mu, \sigma^2)$ over $\Theta = \{(\mu, \sigma) \in \mathbb{R}^2 : \sigma > 0\}$ with
continuous prior $\pi = \mathcal{N}(0, 1) \otimes \mathrm{Unif}[1, 2]$, $n = 2$ quantiles
($\gamma_1 = 1/3$, $\gamma_2 = 2/3$), linear features $J = \mathrm{id}$ ($p = 2$), and true
parameter $\boldsymbol{\theta}_0 \in \Theta$ on the canonical i.i.d. product space
$\Omega = \mathbb{N} \to \mathbb{R}$, all consistency and asymptotic normality hypotheses hold
simultaneously: `tsMultivariateLimitBeta π gaussianLocScaleModel id = B_star`, both `IsTSConsistent`
and `IsTSMultivariateAsymptoticallyNormal` hold at $\boldsymbol{\theta}_0$, and
`tsFullQuantileCov 2 f_q ≠ tsDiagonalQuantileCov 2 f_q`. -/
theorem exists_intended_domain_ts_multivariate_normality_witness :
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := {θ | 0 < θ 1}
    let ν₂ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
    let φ_prior : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![p.1, p.2]
    let π : Measure (EuclideanSpace ℝ (Fin 2)) := ((gaussianReal 0 1).prod ν₂).map φ_prior
    let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let z : Fin 2 → ℝ := fun k ↦ populationQuantile (gaussianReal 0 1) (quantileLevel 2 k)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if j = 0 then 1 else z i
    let B_star : Matrix (Fin 2) (Fin 2) ℝ := (A⁻¹)ᵀ
    ∃ (θ₀ : EuclideanSpace ℝ (Fin 2)) (f_q : Fin 2 → ℝ),
      θ₀ ∈ Θ ∧ IsProbabilityMeasure π ∧ π Θᶜ = 0 ∧
      IsConnected (Measure.support (gaussianLocScaleModel θ₀)) ∧
      IsMultivariateLinearlyIdentifiable Θ gaussianLocScaleModel J B_star ∧
      HasInvertibleFeatureGram π gaussianLocScaleModel J ∧
      tsMultivariateLimitBeta π gaussianLocScaleModel J = B_star ∧
      tsFullQuantileCov 2 f_q ≠ tsDiagonalQuantileCov 2 f_q ∧
      let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianLocScaleModel θ₀)
      let Y₀ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
      IsTSConsistent P
        (fun N y ↦ multivariateTwoStageEstimator (N := N) J
          (tsMultivariateLimitBeta π gaussianLocScaleModel J) y) Y₀ θ₀ ∧
      IsTSMultivariateAsymptoticallyNormal P
        (fun N y ↦ multivariateTwoStageEstimator (N := N) J
          (tsMultivariateLimitBeta π gaussianLocScaleModel J) y) Y₀ θ₀
        (tsMultivariateAsymptoticCov (tsMultivariateLimitBeta π gaussianLocScaleModel J)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (tsFullQuantileCov 2 f_q)) := by
  intro Θ ν₂ φ_prior π J z A B_star
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hθ₀ : θ₀ ∈ Θ := by change (0 : ℝ) < (![0, 1] : Fin 2 → ℝ) 1; norm_num
  have hv₀_ne : (⟨(θ₀ 1) ^ 2, sq_nonneg (θ₀ 1)⟩ : ℝ≥0) ≠ 0 := by
    intro h; have hc := congrArg NNReal.toReal h
    change (1 : ℝ) ^ 2 = 0 at hc; norm_num at hc
  let f_q : Fin 2 → ℝ := fun k ↦
    gaussianPDFReal (θ₀ 0) ⟨(θ₀ 1) ^ 2, sq_nonneg (θ₀ 1)⟩
      (populationQuantile (gaussianLocScaleModel θ₀) (quantileLevel 2 k))
  have hf_q (k : Fin 2) : 0 < f_q k :=
    gaussianPDFReal_pos (θ₀ 0) _ _ hv₀_ne
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hφ_meas : Measurable φ_prior :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hΘ_meas : MeasurableSet Θ :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurableSet
  have h_supp : π Θᶜ = 0 := by
    dsimp only [π]
    rw [Measure.map_apply hφ_meas hΘ_meas.compl]
    have hsub : φ_prior ⁻¹' Θᶜ ⊆ Set.univ ×ˢ (Set.Icc (1 : ℝ) 2)ᶜ := fun p hp ↦ by
      refine ⟨trivial, fun hp2 ↦ hp ?_⟩
      change 0 < p.2; linarith [hp2.1]
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have hz_cdf (k : Fin 2) : cdf (gaussianReal 0 1) (z k) = quantileLevel 2 k := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact (gaussianReal 0 1).cdf_quantile_of_noAtoms (quantileLevel_pos 2 k)
      (quantileLevel_lt_one 2 k)
  have hz_lt : z 0 < z 1 :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
      (by rw [hz_cdf 0, hz_cdf 1]; exact strictMono_quantileLevel 2 (by decide))
  have hA_det : A.det = z 1 - z 0 := by simp [A, Matrix.det_fin_two]
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [hA_det]; linarith)
  have hB_unit : IsUnit B_star.det := by
    dsimp only [B_star]; rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det A hA_unit
  have hq_vec {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ Θ) :
      (targetQuantileVec 2 (gaussianLocScaleModel θ)).ofLp = A *ᵥ θ.ofLp := by
    ext k; rw [targetQuantileVec_gaussianLocScaleModel_apply hθ k]
    simp [A, z, quantileLevel_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have h_id : IsMultivariateLinearlyIdentifiable Θ gaussianLocScaleModel J B_star :=
    fun θ hθ ↦ by
      ext l
      have hmul : B_starᵀ *ᵥ (targetQuantileVec 2 (gaussianLocScaleModel θ)).ofLp = θ.ofLp := by
        dsimp only [B_star]
        rw [Matrix.transpose_transpose, hq_vec hθ, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
      dsimp only [J]
      simpa [multivariateSecondStageModel_def] using congr_fun hmul l
  have h_ae_Θ : ∀ᵐ θ ∂π, θ ∈ Θ := ae_iff.mpr h_supp
  have hν₁_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ∧
      (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1)) = 1 := by
    have h_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow two_ne_zero
    have h_var : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) :=
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h_var
    exact ⟨h_int, by simpa [sub_zero] using h_var⟩
  have hν₁_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two
  have hν₂_id : Integrable (fun y : ℝ ↦ y) ν₂ :=
    continuous_id.integrableOn_Icc
  have hν₂_sq : Integrable (fun y : ℝ ↦ y ^ 2) ν₂ :=
    (continuous_pow 2).integrableOn_Icc
  let m₂ : ℝ := ∫ y : ℝ, y ^ 2 ∂ν₂
  have hm₂_pos : 0 < m₂ := by
    have h_ge : (∫ _ : ℝ, (1 : ℝ) ∂ν₂) ≤ m₂ :=
      integral_mono_ae (integrable_const 1) hν₂_sq
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ by nlinarith [hy.1])
    rw [integral_const, probReal_univ, one_smul] at h_ge
    linarith
  have hθ_int (i j : Fin 2) : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i * θ j) π := by
    have h_meas : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i * θ j) π :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable).aestronglyMeasurable
    rw [integrable_map_measure h_meas hφ_meas.aemeasurable]
    fin_cases i <;> fin_cases j
    · simpa [Function.comp_def, φ_prior, sq] using hν₁_sq.1.comp_fst ν₂
    · exact hν₁_id.mul_prod hν₂_id
    · simpa [Function.comp_def, φ_prior, mul_comm] using hν₁_id.mul_prod hν₂_id
    · simpa [Function.comp_def, φ_prior, sq] using hν₂_sq.comp_snd (gaussianReal 0 1)
  have hA_mul (r : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
      (A *ᵥ θ.ofLp) r = θ 0 + z r * θ 1 := by
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_int : ∀ r s : Fin 2, Integrable
      (fun θ ↦ J (targetQuantileVec 2 (gaussianLocScaleModel θ)) r *
        J (targetQuantileVec 2 (gaussianLocScaleModel θ)) s) π := fun r s ↦ by
    have hlin : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (A *ᵥ θ.ofLp) r * (A *ᵥ θ.ofLp) s) π := by
      simp_rw [hA_mul]
      have hcomb : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
          (θ 0 * θ 0 + z s * (θ 0 * θ 1)) +
            (z r * (θ 1 * θ 0) + (z r * z s) * (θ 1 * θ 1))) π :=
        ((hθ_int 0 0).add ((hθ_int 0 1).const_mul (z s))).add
          (((hθ_int 1 0).const_mul (z r)).add ((hθ_int 1 1).const_mul (z r * z s)))
      exact hcomb.congr (ae_of_all _ fun θ ↦ by ring)
    refine hlin.congr (h_ae_Θ.mono fun θ hθ ↦ ?_)
    dsimp only [J, id]
    have hq := hq_vec hθ
    rw [congr_fun hq r, congr_fun hq s]
  have hθ_moment : Matrix.of (fun i j : Fin 2 ↦ ∫ θ, θ i * θ j ∂π) = Matrix.diagonal ![1, m₂] := by
    ext i j
    have h_meas : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i * θ j) π :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable).aestronglyMeasurable
    rw [Matrix.of_apply, integral_map hφ_meas.aemeasurable h_meas]
    fin_cases i <;> fin_cases j <;> simp only [φ_prior, Matrix.diagonal_apply]
    · simp only [↓reduceIte]
      have h1 := integral_prod_mul (μ := gaussianReal 0 1) (ν := ν₂)
        (f := fun x : ℝ ↦ x * x) (g := fun _ : ℝ ↦ (1 : ℝ))
      simpa using h1.trans (by
        simp_rw [← sq]
        rw [hν₁_sq.2, integral_const, probReal_univ, one_smul, mul_one])
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.zero_eq_one_iff, Nat.reduceAdd]
      have h1 := integral_prod_mul (μ := gaussianReal 0 1) (ν := ν₂)
        (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
      simpa using h1.trans (by rw [integral_id_gaussianReal, zero_mul])
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.one_eq_zero_iff, Nat.reduceAdd]
      have h1 := integral_prod_mul (μ := gaussianReal 0 1) (ν := ν₂)
        (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
      simpa [mul_comm] using h1.trans (by rw [integral_id_gaussianReal, zero_mul])
    · simp only [↓reduceIte]
      have h1 := integral_prod_mul (μ := gaussianReal 0 1) (ν := ν₂)
        (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y * y)
      simpa [sq, m₂] using h1
  have h_gram_eq : tsPopulationGramMatrix π gaussianLocScaleModel J =
      A * Matrix.diagonal ![1, m₂] * Aᵀ := by
    ext r s
    dsimp only [J]
    rw [tsPopulationGramMatrix_apply]
    have hcongr : (∫ θ, id (targetQuantileVec 2 (gaussianLocScaleModel θ)) r *
          id (targetQuantileVec 2 (gaussianLocScaleModel θ)) s ∂π) =
        ∫ θ, (A *ᵥ θ.ofLp) r * (A *ᵥ θ.ofLp) s ∂π :=
      integral_congr_ae (h_ae_Θ.mono fun θ hθ ↦ by
        have hq := hq_vec hθ; dsimp only [id]; rw [congr_fun hq r, congr_fun hq s])
    rw [hcongr, ← hθ_moment]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
    simp_rw [hA_mul]
    have h00 := hθ_int 0 0; have h01 := hθ_int 0 1
    have h10 := hθ_int 1 0; have h11 := hθ_int 1 1
    have hexp (θ : EuclideanSpace ℝ (Fin 2)) :
        (θ 0 + z r * θ 1) * (θ 0 + z s * θ 1) =
          (θ 0 * θ 0 + z s * (θ 0 * θ 1)) +
            (z r * (θ 1 * θ 0) + (z r * z s) * (θ 1 * θ 1)) := by ring
    simp_rw [hexp]
    have h_int_left : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        θ 0 * θ 0 + z s * (θ 0 * θ 1)) π := h00.add (h01.const_mul (z s))
    have h_int_right : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        z r * (θ 1 * θ 0) + (z r * z s) * (θ 1 * θ 1)) π :=
      (h10.const_mul (z r)).add (h11.const_mul (z r * z s))
    rw [integral_add h_int_left h_int_right, integral_add h00 (h01.const_mul (z s)),
      integral_add (h10.const_mul (z r)) (h11.const_mul (z r * z s)),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hAr0 : A r 0 = 1 := by simp [A]
    have hAr1 : A r 1 = z r := by simp [A]
    have hAs0 : A s 0 = 1 := by simp [A]
    have hAs1 : A s 1 = z s := by simp [A]
    rw [hAr0, hAr1, hAs0, hAs1]
    ring
  have h_gram : HasInvertibleFeatureGram π gaussianLocScaleModel J := by
    rw [hasInvertibleFeatureGram_iff_isUnit_det, h_gram_eq, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_two, hA_det]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, isUnit_iff_ne_zero]
    have hz_ne : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr hz_lt.ne'
    positivity
  have h_beta : tsMultivariateLimitBeta π gaussianLocScaleModel J = B_star :=
    tsMultivariateLimitBeta_eq_betaStar π gaussianLocScaleModel J B_star h_id h_supp h_int h_gram
  have h_conn : IsConnected (Measure.support (gaussianLocScaleModel θ₀)) := by
    rw [gaussianLocScaleModel_def]
    exact @Measure.support_eq_univ_of_strictMono_cdf
      (gaussianReal (θ₀ 0) ⟨(θ₀ 1) ^ 2, sq_nonneg (θ₀ 1)⟩)
      (ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _)
      (TauCeti.Probability.strictMono_cdf_gaussianReal (θ₀ 0) hv₀_ne) ▸ isConnected_univ
  have h_cov_ne : tsFullQuantileCov 2 f_q ≠ tsDiagonalQuantileCov 2 f_q :=
    tsFullQuantileCov_ne_tsDiagonalQuantileCov_of_two_le le_rfl hf_q
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianLocScaleModel θ₀)
  let Y₀ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have h_indep : iIndepFun Y₀ P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianLocScaleModel θ₀) (fun _ ↦ measurable_id)
  have h_map (j : ℕ) : P.map (Y₀ j) = gaussianLocScaleModel θ₀ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianLocScaleModel θ₀) j
  have h_ident (j : ℕ) : IdentDistrib (Y₀ j) (Y₀ 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (h_map j).trans (h_map 0).symm⟩
  have h_deriv_cdf (k : Fin 2) : HasDerivAt (cdf (gaussianLocScaleModel θ₀)) (f_q k)
      (populationQuantile (gaussianLocScaleModel θ₀) (quantileLevel 2 k)) := by
    rw [gaussianLocScaleModel_def]
    exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal (θ₀ 0) hv₀_ne _
  have h_cont_cdf : Continuous (cdf (gaussianLocScaleModel θ₀)) :=
    continuous_iff_continuousAt.mpr fun x ↦ by
      rw [gaussianLocScaleModel_def]
      exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal (θ₀ 0) hv₀_ne x).continuousAt
  have hJ_deriv : HasFDerivAt J
      (LinearMap.toContinuousLinearMap (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin)
      (targetQuantileVec 2 (gaussianLocScaleModel θ₀)) := by
    dsimp only [J]
    refine (hasFDerivAt_id _).congr_fderiv ?_
    ext v k; simp
  have hinj : Function.Injective ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B_star).mulVec := by
    rw [Matrix.transpose_one, Matrix.one_mul]
    intro x y hxy
    have hmul := congr_arg Aᵀ.mulVec hxy
    simpa [B_star, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A hA_unit] using hmul
  refine ⟨θ₀, f_q, hθ₀, hπ_prob, h_supp, h_conn, h_id, h_gram, h_beta, h_cov_ne, ?_, ?_⟩
  · exact isTSConsistent_multivariateLimitingTwoStageEstimator_of_isConnected_support
      P π gaussianLocScaleModel J B_star h_indep h_ident (h_map 0) hθ₀ h_conn continuous_id
      h_id h_supp h_int h_gram
  · exact isTSMultivariateAsymptoticallyNormal_multivariateLimitingTwoStageEstimator
      P π gaussianLocScaleModel J B_star h_indep h_ident (h_map 0) hθ₀ h_cont_cdf hf_q
      h_deriv_cdf measurable_id hJ_deriv hinj h_id h_supp h_int h_gram

end Papers.arxiv_2508_18201

end
