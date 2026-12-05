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

public import Papers.arxiv_2508_18201.TrainingConvergence

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Population Coefficient Recovery, Strong Consistency, and Gaussian Consistency Witness

This module formalizes exact population coefficient recovery $\bar{\boldsymbol{\beta}} =
\boldsymbol{\beta}^*$, Strong Consistency (`\label{thm: strong consistency of TS}`, Appendix A.3),
and a joint Gaussian location consistency witness from Braghadeesh Lakshminarayanan and
Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven
Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Exact Population Coefficient Recovery**: `tsLimitBeta_eq_betaStar` and
   `tsMultivariateLimitBeta_eq_betaStar`.
2. **Strong Consistency of Scalar and Multivariate Limiting Two-Stage Estimators**:
   `tendsto_limitingTwoStageEstimator_ae`,
   `tendsto_limitingTwoStageEstimator_ae_of_isConnected_support`,
   `isTSConsistent_limitingTwoStageEstimator`,
   `isTSConsistent_limitingTwoStageEstimator_of_isConnected_support`,
   `tendsto_multivariateLimitingTwoStageEstimator_ae`, and
   `isTSConsistent_multivariateLimitingTwoStageEstimator_of_isConnected_support`.
3. **Intended-Domain Gaussian Location Consistency Witness**:
   `populationQuantile_gaussianReal_one_half`, `isConnected_support_gaussianReal`,
   `hasStrictQuantileAt_gaussianReal`, and `exists_intended_domain_ts_consistency_witness`.

## Main declarations

- `Papers.«arxiv-2508.18201».tsLimitBeta_eq_betaStar`,
  `Papers.«arxiv-2508.18201».tsMultivariateLimitBeta_eq_betaStar`
- `Papers.«arxiv-2508.18201».tendsto_limitingTwoStageEstimator_ae`,
  `Papers.«arxiv-2508.18201».tendsto_limitingTwoStageEstimator_ae_of_isConnected_support`,
  `Papers.«arxiv-2508.18201».isTSConsistent_limitingTwoStageEstimator`,
  `Papers.«arxiv-2508.18201».isTSConsistent_limitingTwoStageEstimator_of_isConnected_support`,
  `Papers.«arxiv-2508.18201».tendsto_multivariateLimitingTwoStageEstimator_ae`,
  `Papers.«arxiv-2508.18201».isTSConsistent_multivariateLimitingTwoStageEstimator`
- `Papers.«arxiv-2508.18201».populationQuantile_gaussianReal_one_half`,
  `Papers.«arxiv-2508.18201».isConnected_support_gaussianReal`,
  `Papers.«arxiv-2508.18201».exists_intended_domain_ts_consistency_witness`

## Source correspondence

- Section 3.2.2 (`\label{thm: strong consistency of TS}`) and Appendix A.3
  (`\label{appendix: proof_thm2}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Matrix
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_18201

/-! ### Section 3.2.2 & Appendix A.3: Exact Population Recovery $\bar{\boldsymbol{\beta}} =
\boldsymbol{\beta}^*$ and Theorem 2 (`\label{thm: strong consistency of TS}`,
`\label{appendix: proof_thm2}`) -/

/-- If `IsLinearlyIdentifiable Θ P_model J β_star` holds and `π Θᶜ = 0`, then
`⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ` holds almost everywhere under `π`. -/
theorem ae_inner_eq_of_isLinearlyIdentifiable {n p : ℕ} {Θ : Set ℝ} {π : Measure ℝ}
    {P_model : ℝ → Measure ℝ} {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {β_star : EuclideanSpace ℝ (Fin p)}
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0) :
    ∀ᵐ θ ∂π, ⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ := by
  filter_upwards [ae_iff.mpr h_supp] with θ hθ using h_id θ hθ

/-- If `IsMultivariateLinearlyIdentifiable Θ P_model J B_star` holds and `π Θᶜ = 0`, then
`multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ` holds `π`-a.e. -/
theorem ae_eq_of_isMultivariateLinearlyIdentifiable {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {π : Measure (EuclideanSpace ℝ (Fin d))}
    {P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ}
    {J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} {B_star : Matrix (Fin p) (Fin d) ℝ}
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0) :
    ∀ᵐ θ ∂π, multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ := by
  filter_upwards [ae_iff.mpr h_supp] with θ hθ using h_id θ hθ

/-- **Population normal system from almost-everywhere linear identifiability.** If
`⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ` holds `π`-almost everywhere and feature
products are `π`-integrable, `tsPopulationCrossVec = tsPopulationGramMatrix *ᵥ β_star.ofLp`. -/
theorem tsPopulationCrossVec_eq_gram_mulVec_betaStar_of_ae {n p : ℕ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p))
    (h_id : ∀ᵐ θ ∂π, ⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π) :
    tsPopulationCrossVec π P_model J = tsPopulationGramMatrix π P_model J *ᵥ β_star.ofLp := by
  ext r; rw [tsPopulationCrossVec_apply, mulVec, dotProduct]
  have h_ae : ∀ᵐ θ ∂π, θ * J (targetQuantileVec n (P_model θ)) r = ∑ s : Fin p, β_star s *
      (J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) := by
    filter_upwards [h_id] with θ hθ
    conv_lhs => arg 1; rw [← hθ]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [integral_congr_ae h_ae, integral_finsetSum _ fun s _ ↦ (h_int r s).const_mul (β_star s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, tsPopulationGramMatrix_apply, mul_comm]

/-- **Population normal system under linear identifiability on `Θ`.** Under
`IsLinearlyIdentifiable Θ P_model J β_star`, `π Θᶜ = 0`, and integrable feature products,
`tsPopulationCrossVec π P_model J = tsPopulationGramMatrix π P_model J *ᵥ β_star.ofLp`. -/
theorem tsPopulationCrossVec_eq_gram_mulVec_betaStar {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p))
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π) :
    tsPopulationCrossVec π P_model J = tsPopulationGramMatrix π P_model J *ᵥ β_star.ofLp :=
  tsPopulationCrossVec_eq_gram_mulVec_betaStar_of_ae π P_model J β_star
    (ae_inner_eq_of_isLinearlyIdentifiable h_id h_supp) h_int

/-- **Exact population coefficient recovery from almost-everywhere identifiability.** Under
`π`-a.e. linear identifiability, integrable feature products, and `HasInvertibleFeatureGram`,
`tsLimitBeta π P_model J = β_star`. -/
theorem tsLimitBeta_eq_betaStar_of_ae {n p : ℕ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    (h_id : ∀ᵐ θ ∂π, ⟪β_star, J (targetQuantileVec n (P_model θ))⟫ = θ)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) : tsLimitBeta π P_model J = β_star := by
  have h_det : IsUnit (tsPopulationGramMatrix π P_model J).det :=
    (hasInvertibleFeatureGram_iff_isUnit_det π P_model J).mp h_gram
  rw [tsLimitBeta_def, tsPopulationCrossVec_eq_gram_mulVec_betaStar_of_ae π P_model J β_star h_id
    h_int, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h_det, Matrix.one_mulVec]

/-- **Exact population coefficient recovery $\bar{\boldsymbol{\beta}} = \boldsymbol{\beta}^*$.**
Under `IsLinearlyIdentifiable Θ P_model J β_star`, `π Θᶜ = 0`, integrable feature products, and
`HasInvertibleFeatureGram π P_model J`, `tsLimitBeta π P_model J = β_star`. -/
theorem tsLimitBeta_eq_betaStar {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) : tsLimitBeta π P_model J = β_star :=
  tsLimitBeta_eq_betaStar_of_ae π P_model J β_star
    (ae_inner_eq_of_isLinearlyIdentifiable h_id h_supp) h_int h_gram

/-- **Multivariate population normal system from almost-everywhere identifiability.** Under
`π`-a.e. multivariate linear identifiability by `B_star` and integrable feature products,
`tsMultivariatePopulationCrossMatrix π P_model J = tsPopulationGramMatrix π P_model J * B_star`. -/
theorem tsMultivariatePopulationCrossMatrix_eq_gram_mul_betaStar_of_ae {n p d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    (h_id : ∀ᵐ θ ∂π,
      multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π) :
    tsMultivariatePopulationCrossMatrix π P_model J =
      tsPopulationGramMatrix π P_model J * B_star := by
  ext r l; rw [tsMultivariatePopulationCrossMatrix_apply, Matrix.mul_apply]
  have h_ae : ∀ᵐ θ ∂π, θ l * J (targetQuantileVec n (P_model θ)) r = ∑ s : Fin p, B_star s l *
      (J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) := by
    filter_upwards [h_id] with θ hθ
    have hθl : θ l = ∑ s : Fin p, B_star s l * J (targetQuantileVec n (P_model θ)) s := by
      rw [← congrFun (congrArg WithLp.ofLp hθ) l]
      exact multivariateSecondStageModel_apply J B_star _ l
    rw [hθl, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [integral_congr_ae h_ae, integral_finsetSum _ fun s _ ↦ (h_int r s).const_mul (B_star s l)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul, tsPopulationGramMatrix_apply, mul_comm]

/-- **Multivariate exact population coefficient recovery from `π`-a.e. identifiability.** Under
`π`-a.e. multivariate linear identifiability, integrable feature products, and
`HasInvertibleFeatureGram`, `tsMultivariateLimitBeta π P_model J = B_star`. -/
theorem tsMultivariateLimitBeta_eq_betaStar_of_ae {n p d : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin d))) (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    (h_id : ∀ᵐ θ ∂π,
      multivariateSecondStageModel J B_star (targetQuantileVec n (P_model θ)) = θ)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    tsMultivariateLimitBeta π P_model J = B_star := by
  have h_det : IsUnit (tsPopulationGramMatrix π P_model J).det :=
    (hasInvertibleFeatureGram_iff_isUnit_det π P_model J).mp h_gram
  rw [tsMultivariateLimitBeta_def,
    tsMultivariatePopulationCrossMatrix_eq_gram_mul_betaStar_of_ae π P_model J B_star h_id h_int,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h_det, Matrix.one_mul]

/-- **Multivariate exact population recovery $\bar{\boldsymbol{B}} = \boldsymbol{B}^*$.** Under
`IsMultivariateLinearlyIdentifiable Θ P_model J B_star`, `π Θᶜ = 0`, integrable feature products,
and `HasInvertibleFeatureGram`, `tsMultivariateLimitBeta π P_model J = B_star`. -/
theorem tsMultivariateLimitBeta_eq_betaStar {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    tsMultivariateLimitBeta π P_model J = B_star :=
  tsMultivariateLimitBeta_eq_betaStar_of_ae π P_model J B_star
    (ae_eq_of_isMultivariateLinearlyIdentifiable h_id h_supp) h_int h_gram

/-- **Almost-sure strong consistency of the limiting scalar Two-Stage estimator.** For i.i.d. test
observations `Y₀` from `P_model θ₀` (`θ₀ ∈ Θ`) with `HasStrictQuantileAt`, continuous `J`, linear
identifiability, `π Θᶜ = 0`, integrable feature products, and `HasInvertibleFeatureGram`,
`twoStageEstimator J (tsLimitBeta π P_model J)` converges almost surely to `θ₀` as `N → ∞`. -/
theorem tendsto_limitingTwoStageEstimator_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P_model θ₀) (quantileLevel n k))
    (hJ : Continuous J) (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ twoStageEstimator J (tsLimitBeta π P_model J)
      (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀) := by
  have h_beta : tsLimitBeta π P_model J = β_star :=
    tsLimitBeta_eq_betaStar π P_model J β_star h_id h_supp h_int h_gram
  have h_target : ⟪β_star, J (targetQuantileVec n (P.map (Y₀ 0)))⟫ = θ₀ := h_law ▸ h_id θ₀ hθ₀
  rw [h_beta, ← h_target]
  exact tendsto_twoStageEstimator_ae P J β_star h_indep h_ident (by rwa [h_law]) hJ

/-- **Almost-sure strong consistency of the limiting scalar Two-Stage estimator under connected
support.** For i.i.d. test observations `Y₀` from `P_model θ₀` (`θ₀ ∈ Θ`) with connected support,
continuous `J`, linear identifiability, `π Θᶜ = 0`, integrable feature products, and
`HasInvertibleFeatureGram`, the limiting scalar estimator converges almost surely to `θ₀`. -/
theorem tendsto_limitingTwoStageEstimator_ae_of_isConnected_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ)
    (P_model : ℝ → Measure ℝ) (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (β_star : EuclideanSpace ℝ (Fin p)) {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ}
    (h_indep : iIndepFun Y₀ P) (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P)
    (h_law : P.map (Y₀ 0) = P_model θ₀) (hθ₀ : θ₀ ∈ Θ)
    (h_conn : IsConnected (Measure.support (P_model θ₀))) (hJ : Continuous J)
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ twoStageEstimator J (tsLimitBeta π P_model J)
      (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀) := by
  have : IsProbabilityMeasure (P_model θ₀) := h_law ▸
    ⟨by simp [Measure.map_apply_of_aemeasurable (h_ident 0).aemeasurable_fst .univ]⟩
  exact tendsto_limitingTwoStageEstimator_ae P π P_model J β_star h_indep h_ident h_law hθ₀
    (fun k ↦ hasStrictQuantileAt_of_isConnected_support (P_model θ₀) h_conn
      (quantileLevel_mem_Ioo n k)) hJ h_id h_supp h_int h_gram

/-- **Strong consistency (`IsTSConsistent`) of the limiting scalar Two-Stage estimator.** Under the
hypotheses of `tendsto_limitingTwoStageEstimator_ae`, the limiting scalar estimator satisfies
`IsTSConsistent` at `θ₀`. -/
theorem isTSConsistent_limitingTwoStageEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ} (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P_model θ₀) (quantileLevel n k))
    (hJ : Continuous J) (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSConsistent P (fun N y ↦ twoStageEstimator (N := N) J (tsLimitBeta π P_model J) y) Y₀ θ₀ :=
  tendsto_limitingTwoStageEstimator_ae P π P_model J β_star
    h_indep h_ident h_law hθ₀ h_strict hJ h_id h_supp h_int h_gram

/-- **Strong consistency (`IsTSConsistent`) of the limiting scalar Two-Stage estimator under
connected support.** When `Measure.support (P_model θ₀)` is connected, continuous `J`, linear
identifiability, `π Θᶜ = 0`, integrable feature products, and `HasInvertibleFeatureGram` imply
`IsTSConsistent` at `θ₀`. -/
theorem isTSConsistent_limitingTwoStageEstimator_of_isConnected_support
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n p : ℕ} {Θ : Set ℝ}
    (π : Measure ℝ) (P_model : ℝ → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (β_star : EuclideanSpace ℝ (Fin p))
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : ℝ} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_conn : IsConnected (Measure.support (P_model θ₀))) (hJ : Continuous J)
    (h_id : IsLinearlyIdentifiable Θ P_model J β_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSConsistent P (fun N y ↦ twoStageEstimator (N := N) J (tsLimitBeta π P_model J) y) Y₀ θ₀ :=
  tendsto_limitingTwoStageEstimator_ae_of_isConnected_support P π P_model J β_star
    h_indep h_ident h_law hθ₀ h_conn hJ h_id h_supp h_int h_gram

/-- **Almost-sure strong consistency of the limiting multivariate Two-Stage estimator.** For i.i.d.
test observations `Y₀` from `P_model θ₀` (`θ₀ ∈ Θ`) with `HasStrictQuantileAt`, continuous `J`,
multivariate linear identifiability, `π Θᶜ = 0`, integrable feature products, and
`HasInvertibleFeatureGram`, the limiting multivariate estimator converges almost surely to `θ₀`. -/
theorem tendsto_multivariateLimitingTwoStageEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P_model θ₀) (quantileLevel n k))
    (hJ : Continuous J) (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star)
    (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ multivariateTwoStageEstimator J
      (tsMultivariateLimitBeta π P_model J) (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀) := by
  have h_beta : tsMultivariateLimitBeta π P_model J = B_star :=
    tsMultivariateLimitBeta_eq_betaStar π P_model J B_star h_id h_supp h_int h_gram
  have h_target : multivariateSecondStageModel J B_star (targetQuantileVec n (P.map (Y₀ 0))) = θ₀ :=
    h_law ▸ h_id θ₀ hθ₀
  rw [h_beta, ← h_target]
  exact tendsto_multivariateTwoStageEstimator_ae P J B_star h_indep h_ident (by rwa [h_law]) hJ

/-- **Almost-sure strong consistency of the limiting multivariate Two-Stage estimator under
connected support.** When `Measure.support (P_model θ₀)` is connected, continuous `J`, multivariate
linear identifiability, `π Θᶜ = 0`, integrable feature products, and `HasInvertibleFeatureGram`
imply almost-sure convergence to `θ₀` as `N → ∞`. -/
theorem tendsto_multivariateLimitingTwoStageEstimator_ae_of_isConnected_support
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_conn : IsConnected (Measure.support (P_model θ₀))) (hJ : Continuous J)
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ multivariateTwoStageEstimator J
      (tsMultivariateLimitBeta π P_model J) (fun j : Fin N ↦ Y₀ j ω)) atTop (𝓝 θ₀) := by
  have : IsProbabilityMeasure (P_model θ₀) := h_law ▸
    ⟨by simp [Measure.map_apply_of_aemeasurable (h_ident 0).aemeasurable_fst .univ]⟩
  exact tendsto_multivariateLimitingTwoStageEstimator_ae P π P_model J B_star h_indep h_ident
    h_law hθ₀ (fun k ↦ hasStrictQuantileAt_of_isConnected_support (P_model θ₀) h_conn
      (quantileLevel_mem_Ioo n k)) hJ h_id h_supp h_int h_gram

/-- **Strong consistency (`IsTSConsistent`) of the limiting multivariate Two-Stage estimator.**
Under the hypotheses of `tendsto_multivariateLimitingTwoStageEstimator_ae`, the limiting
multivariate estimator satisfies `IsTSConsistent` at `θ₀`. -/
theorem isTSConsistent_multivariateLimitingTwoStageEstimator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_strict : ∀ k : Fin n, HasStrictQuantileAt (P_model θ₀) (quantileLevel n k))
    (hJ : Continuous J) (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star)
    (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSConsistent P (fun N y ↦ multivariateTwoStageEstimator (N := N) J
      (tsMultivariateLimitBeta π P_model J) y) Y₀ θ₀ :=
  tendsto_multivariateLimitingTwoStageEstimator_ae P π P_model J B_star
    h_indep h_ident h_law hθ₀ h_strict hJ h_id h_supp h_int h_gram

/-- **Strong consistency (`IsTSConsistent`) of the limiting multivariate Two-Stage estimator under
connected support.** When `Measure.support (P_model θ₀)` is connected, continuous `J`, multivariate
linear identifiability, `π Θᶜ = 0`, integrable feature products, and `HasInvertibleFeatureGram`
imply `IsTSConsistent` at `θ₀`. -/
theorem isTSConsistent_multivariateLimitingTwoStageEstimator_of_isConnected_support
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n p d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (π : Measure (EuclideanSpace ℝ (Fin d)))
    (P_model : EuclideanSpace ℝ (Fin d) → Measure ℝ)
    (J : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (B_star : Matrix (Fin p) (Fin d) ℝ)
    {Y₀ : ℕ → Ω → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun Y₀ P)
    (h_ident : ∀ j, IdentDistrib (Y₀ j) (Y₀ 0) P P) (h_law : P.map (Y₀ 0) = P_model θ₀)
    (hθ₀ : θ₀ ∈ Θ) (h_conn : IsConnected (Measure.support (P_model θ₀))) (hJ : Continuous J)
    (h_id : IsMultivariateLinearlyIdentifiable Θ P_model J B_star) (h_supp : π Θᶜ = 0)
    (h_int : ∀ r s : Fin p, Integrable
      (fun θ ↦ J (targetQuantileVec n (P_model θ)) r * J (targetQuantileVec n (P_model θ)) s) π)
    (h_gram : HasInvertibleFeatureGram π P_model J) :
    IsTSConsistent P (fun N y ↦ multivariateTwoStageEstimator (N := N) J
      (tsMultivariateLimitBeta π P_model J) y) Y₀ θ₀ :=
  tendsto_multivariateLimitingTwoStageEstimator_ae_of_isConnected_support P π P_model J B_star
    h_indep h_ident h_law hθ₀ h_conn hJ h_id h_supp h_int h_gram

/-! ### Section 3.2.2: Intended-Domain Joint Consistency Witness (Gaussian Location Family) -/

/-- For the Gaussian location model $P_{\mathrm{model}}(\theta) = \mathcal{N}(\theta, 1)$, the
median ($1/2$-quantile) equals $\theta$. -/
theorem populationQuantile_gaussianReal_one_half (θ : ℝ) :
    populationQuantile (gaussianReal θ 1) (1 / 2) = θ :=
  populationQuantile_eq_of_hasDerivAt_pos (gaussianReal θ 1) ⟨by norm_num, by norm_num⟩
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal θ one_ne_zero θ)
    (gaussianPDFReal_pos θ 1 θ one_ne_zero)
    (TauCeti.Probability.cdf_gaussianReal_self θ one_ne_zero)

/-- For $P_{\mathrm{model}}(\theta) = \mathcal{N}(\theta, 1)$ with $n = 1$ ($\gamma_1 = 1/2$), the
single coordinate of `targetQuantileVec 1 (gaussianReal θ 1)` equals $\theta$. -/
theorem targetQuantileVec_gaussianReal_one_apply (θ : ℝ) (k : Fin 1) :
    targetQuantileVec 1 (gaussianReal θ 1) k = θ := by
  have hk : k = 0 := Subsingleton.elim k 0; subst hk
  have h_lvl : quantileLevel 1 (0 : Fin 1) = 1 / 2 := by rw [quantileLevel_apply]; norm_num
  rw [targetQuantileVec_apply, h_lvl, populationQuantile_gaussianReal_one_half]

/-- For $P_{\mathrm{model}}(\theta) = \mathcal{N}(\theta, 1)$, the topological support is
`Set.univ` and is therefore connected. -/
theorem isConnected_support_gaussianReal (θ : ℝ) :
    IsConnected (Measure.support (gaussianReal θ 1)) :=
  (gaussianReal θ 1).support_eq_univ_of_strictMono_cdf
    (TauCeti.Probability.strictMono_cdf_gaussianReal θ one_ne_zero) ▸ isConnected_univ

/-- For $P_{\mathrm{model}}(\theta) = \mathcal{N}(\theta, 1)$, every quantile level
`quantileLevel n k` satisfies `HasStrictQuantileAt`. -/
theorem hasStrictQuantileAt_gaussianReal (θ : ℝ) (n : ℕ) (k : Fin n) :
    HasStrictQuantileAt (gaussianReal θ 1) (quantileLevel n k) :=
  hasStrictQuantileAt_of_isConnected_support (gaussianReal θ 1)
    (isConnected_support_gaussianReal θ) (quantileLevel_mem_Ioo n k)

private theorem integrable_and_integral_sq_gaussianReal_zero_one :
    Integrable (fun θ : ℝ ↦ θ * θ) (gaussianReal 0 1) ∧
      (∫ θ : ℝ, θ * θ ∂(gaussianReal 0 1)) = 1 := by
  have h_int_sq : Integrable (fun θ : ℝ ↦ θ ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow two_ne_zero
  have h_int : Integrable (fun θ ↦ θ * θ) (gaussianReal 0 1) := by simpa only [sq] using h_int_sq
  have h_var : Var[fun θ : ℝ ↦ θ; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) :=
    variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h_var
  exact ⟨h_int, by simpa [sub_zero, sq] using h_var⟩

/-- **Joint intended-domain consistency witness on the Gaussian location family.** Verifies on
$P_{\mathrm{model}}(\theta) = \mathcal{N}(\theta, 1)$ with prior $\pi = \mathcal{N}(0, 1)$, median
compression ($n = 1$), and identity feature map ($p = 1$) that all regularity, connected-support,
strict-quantile, measurability, identifiability, moment-integrability, and Gram-invertibility
conditions hold jointly, with `tsLimitBeta π P_model J = β_star`. -/
theorem exists_intended_domain_ts_consistency_witness :
    let Θ : Set ℝ := Set.univ
    let π : Measure ℝ := gaussianReal 0 1
    let P_model : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ 1
    let J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let β_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    IsProbabilityMeasure π ∧ (∀ θ : ℝ, IsProbabilityMeasure (P_model θ)) ∧
      (∀ θ : ℝ, IsConnected (Measure.support (P_model θ))) ∧
      (∀ θ : ℝ, ∀ k : Fin 1, HasStrictQuantileAt (P_model θ) (quantileLevel 1 k)) ∧
      Measurable (fun θ : ℝ ↦ targetQuantileVec 1 (P_model θ)) ∧ Continuous J ∧
      IsLinearlyIdentifiable Θ P_model J β_star ∧ π Θᶜ = 0 ∧
      (∀ r s : Fin 1, Integrable
        (fun θ ↦ J (targetQuantileVec 1 (P_model θ)) r * J (targetQuantileVec 1 (P_model θ)) s) π) ∧
      (∀ r : Fin 1, Integrable (fun θ ↦ θ * J (targetQuantileVec 1 (P_model θ)) r) π) ∧
      HasInvertibleFeatureGram π P_model J ∧ tsLimitBeta π P_model J = β_star := by
  intro Θ π P_model J β_star
  obtain ⟨h_int_sq, h_val_sq⟩ := integrable_and_integral_sq_gaussianReal_zero_one
  have h_q_meas : Measurable (fun θ : ℝ ↦ targetQuantileVec 1 (P_model θ)) := by
    have h_eq : (fun θ : ℝ ↦ targetQuantileVec 1 (P_model θ)) =
        fun θ : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ θ) := by
      ext θ k; exact targetQuantileVec_gaussianReal_one_apply θ k
    rw [h_eq]; exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have h_id : IsLinearlyIdentifiable Θ P_model J β_star := fun θ _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp only [J, P_model, β_star, id_eq, targetQuantileVec_gaussianReal_one_apply]
    change θ * 1 = θ; ring
  have h_supp : π Θᶜ = 0 := by simp [Θ]
  have h_int_gram : ∀ r s : Fin 1, Integrable (fun θ ↦
      J (targetQuantileVec 1 (P_model θ)) r * J (targetQuantileVec 1 (P_model θ)) s) π := fun _ _ ↦
    by simpa only [J, P_model, id_eq, targetQuantileVec_gaussianReal_one_apply] using h_int_sq
  have h_int_cross : ∀ r : Fin 1, Integrable
      (fun θ ↦ θ * J (targetQuantileVec 1 (P_model θ)) r) π := fun _ ↦
    by simpa only [J, P_model, id_eq, targetQuantileVec_gaussianReal_one_apply] using h_int_sq
  have h_gram_entry : tsPopulationGramMatrix π P_model J 0 0 = 1 := by
    rw [tsPopulationGramMatrix_apply]
    simpa only [J, P_model, id_eq, targetQuantileVec_gaussianReal_one_apply] using h_val_sq
  have h_gram : HasInvertibleFeatureGram π P_model J := by
    rw [hasInvertibleFeatureGram_iff_isUnit_det, Matrix.det_fin_one, h_gram_entry]; exact isUnit_one
  have h_limit : tsLimitBeta π P_model J = β_star :=
    tsLimitBeta_eq_betaStar π P_model J β_star h_id h_supp h_int_gram h_gram
  exact ⟨inferInstance, fun _ ↦ inferInstance, isConnected_support_gaussianReal,
    fun θ k ↦ hasStrictQuantileAt_gaussianReal θ 1 k, h_q_meas, continuous_id, h_id, h_supp,
    h_int_gram, h_int_cross, h_gram, h_limit⟩

end Papers.arxiv_2508_18201

end
