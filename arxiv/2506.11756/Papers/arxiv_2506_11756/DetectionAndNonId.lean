module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11756.AlphaShift
public import Papers.arxiv_2506_11756.EpsilonShifts
public import Papers.arxiv_2506_11756.GammaShift

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Source-of-Change Detection, Non-Identifiability, and Observed Covariates

This module completes the theoretical pipeline of Kivva, Akbari, Salehkaleybar, and Kiyavash,
*Causal Effect Identification in Heterogeneous Environments from Higher-Order Moments*
(`arXiv:2506.11756v1`), formalizing:

1. **Source-of-change detection and unknown-factor disparity** (`sec:source_of_change`,
   `th:unknown factor disparity`): the marginal treatment test, the cleared-denominator
   second-moment determinant defect `detCovDiff`, the classifier `detectFactorClass`, the
   candidate-set estimator `detectAndEstimate`, and `thm_unknown_factor_disparity`.
2. **Non-identifiability results** (`sec:non-ID-result`, `th:non-identifiable beta`,
   `eq:non-id:new SCMs`, Figure 3, `prop:non-id eps_y`): the dual latent-treatment-swap model
   `swapLatentTreatment` proving non-identifiability when `F = {.epsU, .epsT}`, `F = {.epsY}`,
   or when `F ∈ {{.epsU}, {.epsT}}` is unknown.
3. **Observed covariates reduction** (Figure 2, Section 3 lines 352–353): the linear
   residualization map `CovariateLinearSCM.residualizeProj`, pushforward equivalence
   `CovariateLinearSCM.residualizedLaw_eq_obsDist`, uniqueness of orthogonal projection weights
   `CovariateLinearSCM.residual_weights_unique`, and end-to-end corollaries for Algorithms 1–4.

## Main declarations

- `Papers.arxiv_2506_11756.DetectedFactorClass`, `Papers.arxiv_2506_11756.detCovDiff`,
  `Papers.arxiv_2506_11756.detectFactorClass`, `Papers.arxiv_2506_11756.detectAndEstimate`:
  observational source classifier and candidate estimator.
- `Papers.arxiv_2506_11756.algCase3_eq_beta_of_alpha_neg` and
  `Papers.arxiv_2506_11756.thm_unknown_factor_disparity`: recovery of `β` (uniquely for
  `{α}`/`{γ}`, up to two candidates for `{εt}`/`{εu}`) and cross-class identifiability dichotomy.
- `Papers.arxiv_2506_11756.hasAnalyticMomentSeries_const_mul`,
  `Papers.arxiv_2506_11756.swapLatentTreatment`,
  `Papers.arxiv_2506_11756.thm_non_identifiable_epsU_epsT`,
  `Papers.arxiv_2506_11756.prop_non_identifiable_epsY`,
  `Papers.arxiv_2506_11756.thm_non_identifiable_epsU_or_epsT`: counterexample construction and
  non-identifiability proofs.
- `Papers.arxiv_2506_11756.CovariateLinearSCM.residualizeProj`,
  `Papers.arxiv_2506_11756.CovariateLinearSCM.residualizedLaw_eq_obsDist`,
  `Papers.arxiv_2506_11756.CovariateLinearSCM.residual_weights_unique`, and
  `Papers.arxiv_2506_11756.covariate_algCase1_eq_beta`–`covariate_algCase4_eq_beta`: covariate
  residualization and downstream identification corollaries.

## Source correspondence

- `uai2025.tex`: Section 3 (`th:unknown factor disparity`,
  Figure 2, lines 352–353), Section 3.5 (`sec:source_of_change`), Section 3.6
  (`sec:non-ID-result`, `th:non-identifiable beta`, `eq:non-id:new SCMs`, Figure 3), and
  Appendix A (`prop:non-id eps_y`, proof of `th:unknown factor disparity`).

## Formalization Notes

- In `sec:source_of_change`, writing the second-moment proportionality check as a ratio equality
  `B / A = C / B` leaves `A = 0` or `B = 0` undefined and misses the sign-flip case
  `α₁ + α₂ = 0` with symmetric `εu` where `T₁ =ᵈ T₂`; here `detCovDiff` clears denominators as
  `A * C - B^2` and `algCase3` handles `α₁ + α₂ = 0` via its `γ̃ = 0` (`b̃ = 0`) early exit.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace Papers.arxiv_2506_11756

universe u v w₁ w₂

/-! ### Source-of-change detection (`sec:source_of_change`) -/

section SourceDetection

/-- Classification of the varying mechanism class returned by the two-environment observational
detection procedure: `.gamma` when the treatment marginal distribution is invariant, `.alpha` when
the treatment marginal shifts and the second-moment determinant defect is nonzero, and `.noise`
otherwise (covering `εt` and `εu` noise-distribution shifts). -/
inductive DetectedFactorClass : Type
  | gamma
  | alpha
  | noise
  deriving DecidableEq, Repr

/-- Cleared-denominator second-moment proportionality defect `A * C - B^2` for two observational
`(T, Y)` distributions `(μ₁, μ₂)`, where `A = case4QuadA μ₁ μ₂`, `B = case4QuadB μ₁ μ₂`, and
`C = case4QuadC μ₁ μ₂`. -/
noncomputable def detCovDiff (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ :=
  case4QuadA μ₁ μ₂ * case4QuadC μ₁ μ₂ - case4QuadB μ₁ μ₂ ^ 2

/-- Definitional expansion of `detCovDiff`. -/
theorem detCovDiff_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    detCovDiff μ₁ μ₂ = case4QuadA μ₁ μ₂ * case4QuadC μ₁ μ₂ - case4QuadB μ₁ μ₂ ^ 2 := by rfl

/-- Observational source-of-change classifier: selects `.gamma` if `μ₁.map Prod.fst =
μ₂.map Prod.fst`, `.alpha` if the treatment marginals differ and `detCovDiff μ₁ μ₂ ≠ 0`, and
`.noise` otherwise. -/
noncomputable def detectFactorClass (μ₁ μ₂ : Measure (ℝ × ℝ)) : DetectedFactorClass := by
  classical
  exact if μ₁.map Prod.fst = μ₂.map Prod.fst then .gamma
    else if detCovDiff μ₁ μ₂ ≠ 0 then .alpha else .noise

/-- Characterization of `detectFactorClass` returning `.gamma`. -/
theorem detectFactorClass_of_fst_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (hfst : μ₁.map Prod.fst = μ₂.map Prod.fst) :
    detectFactorClass μ₁ μ₂ = .gamma := by
  classical
  rw [detectFactorClass]
  exact ite_eq_left hfst

/-- Characterization of `detectFactorClass` returning `.alpha`. -/
theorem detectFactorClass_of_detCovDiff_ne {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (hfst : μ₁.map Prod.fst ≠ μ₂.map Prod.fst) (hdet : detCovDiff μ₁ μ₂ ≠ 0) :
    detectFactorClass μ₁ μ₂ = .alpha := by
  classical
  rw [detectFactorClass, ite_eq_right hfst, ite_eq_left hdet]

/-- Characterization of `detectFactorClass` returning `.noise`. -/
theorem detectFactorClass_of_detCovDiff_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (hfst : μ₁.map Prod.fst ≠ μ₂.map Prod.fst) (hdet : detCovDiff μ₁ μ₂ = 0) :
    detectFactorClass μ₁ μ₂ = .noise := by
  classical
  rw [detectFactorClass, ite_eq_right hfst, ite_eq_right (not_not.mpr hdet)]

/-- Observational candidate-set estimator for unknown single-factor disparities: runs `algCase3`
when `.gamma` is detected, `algCase4` when `.alpha` is detected, and `{algCase1, algCase2}` when
`.noise` is detected. -/
noncomputable def detectAndEstimate (μ₁ μ₂ : Measure (ℝ × ℝ)) : Finset ℝ :=
  match detectFactorClass μ₁ μ₂ with
  | .gamma => {algCase3 μ₁ μ₂}
  | .alpha => {algCase4 μ₁ μ₂}
  | .noise => {algCase1 μ₁ μ₂, algCase2 μ₁ μ₂}

/-- Definitional expansion of `detectAndEstimate`. -/
theorem detectAndEstimate_def (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    detectAndEstimate μ₁ μ₂ =
      match detectFactorClass μ₁ μ₂ with
      | .gamma => {algCase3 μ₁ μ₂}
      | .alpha => {algCase4 μ₁ μ₂}
      | .noise => {algCase1 μ₁ μ₂, algCase2 μ₁ μ₂} := by rfl

/-- The candidate set returned by `detectAndEstimate` always has cardinality at most `2`. -/
theorem detectAndEstimate_card_le_two (μ₁ μ₂ : Measure (ℝ × ℝ)) :
    (detectAndEstimate μ₁ μ₂).card ≤ 2 := by
  rw [detectAndEstimate_def]
  cases detectFactorClass μ₁ μ₂ with
  | gamma => simp
  | alpha => simp
  | noise => exact Finset.card_le_two

private lemma integral_sq_eq_of_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    {P : Measure Ω₁} {Q : Measure Ω₂} (hXY : IdentDistrib X Y P Q) :
    ∫ ω, X ω ^ 2 ∂P = ∫ ω', Y ω' ^ 2 ∂Q :=
  (hXY.comp (measurable_id.pow_const 2)).integral_eq

private lemma obsDist_fst_pow_integral_eq {M₁ : ConfLinearSCM.{u}} {M₂ : ConfLinearSCM.{v}}
    (hfst : M₁.obsDist.map Prod.fst = M₂.obsDist.map Prod.fst) (k : ℕ) :
    ∫ ω, M₁.T ω ^ k ∂M₁.P = ∫ ω, M₂.T ω ^ k ∂M₂.P := by
  have h1 : ∫ x : ℝ, x ^ k ∂(M₁.obsDist.map Prod.fst) = ∫ p : ℝ × ℝ, p.1 ^ k ∂M₁.obsDist :=
    integral_map measurable_fst.aemeasurable (continuous_pow k).aestronglyMeasurable
  have h2 : ∫ x : ℝ, x ^ k ∂(M₂.obsDist.map Prod.fst) = ∫ p : ℝ × ℝ, p.1 ^ k ∂M₂.obsDist :=
    integral_map measurable_fst.aemeasurable (continuous_pow k).aestronglyMeasurable
  rw [← M₁.moment_T_eq_obsDist k, ← M₂.moment_T_eq_obsDist k, ← h1, ← h2, hfst]

private lemma obsDist_quad_coeffs (M : ConfLinearSCM.{u}) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 ∂M.obsDist =
        M.α ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) + ∫ ω, M.εt ω ^ 2 ∂M.P ∧
      ∫ p : ℝ × ℝ, p.1 * p.2 ∂M.obsDist =
        M.α * (M.α * M.β + M.γ) * (∫ ω, M.εu ω ^ 2 ∂M.P) + M.β * (∫ ω, M.εt ω ^ 2 ∂M.P) ∧
      ∫ p : ℝ × ℝ, p.2 ^ 2 ∂M.obsDist =
        (M.α * M.β + M.γ) ^ 2 * (∫ ω, M.εu ω ^ 2 ∂M.P) +
          M.β ^ 2 * (∫ ω, M.εt ω ^ 2 ∂M.P) + ∫ ω, M.εy ω ^ 2 ∂M.P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [M.moment_T_eq_obsDist 2, M.moment_sq_T]
  · have h11 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂M.obsDist =
        ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M.obsDist := by simp
    rw [h11, M.integral_mul_pow_eq_obsDist 1 1]
    simpa only [pow_one] using M.moment_mul_T_Y
  · rw [M.moment_Y_eq_obsDist 2, M.moment_sq_Y]

private lemma detCovDiff_of_identDistrib_y {M₁ : ConfLinearSCM.{u}} {M₂ : ConfLinearSCM.{v}}
    (hY : IdentDistrib M₁.εy M₂.εy M₁.P M₂.P) :
    detCovDiff M₁.obsDist M₂.obsDist =
      (M₁.α ^ 2 * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P + ∫ ω, M₁.εt ω ^ 2 ∂M₁.P -
          (M₂.α ^ 2 * ∫ ω, M₂.εu ω ^ 2 ∂M₂.P + ∫ ω, M₂.εt ω ^ 2 ∂M₂.P)) *
        ((M₁.α * M₁.β + M₁.γ) ^ 2 * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
            M₁.β ^ 2 * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P -
          ((M₂.α * M₂.β + M₂.γ) ^ 2 * ∫ ω, M₂.εu ω ^ 2 ∂M₂.P +
            M₂.β ^ 2 * ∫ ω, M₂.εt ω ^ 2 ∂M₂.P)) -
        (M₁.α * (M₁.α * M₁.β + M₁.γ) * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
            M₁.β * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P -
          (M₂.α * (M₂.α * M₂.β + M₂.γ) * ∫ ω, M₂.εu ω ^ 2 ∂M₂.P +
            M₂.β * ∫ ω, M₂.εt ω ^ 2 ∂M₂.P)) ^ 2 := by
  obtain ⟨hA₁, hB₁, hC₁⟩ := obsDist_quad_coeffs M₁
  obtain ⟨hA₂, hB₂, hC₂⟩ := obsDist_quad_coeffs M₂
  have hy2 : ∫ ω, M₂.εy ω ^ 2 ∂M₂.P = ∫ ω, M₁.εy ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hY).symm
  rw [detCovDiff_def, case4QuadA_def, case4QuadB_def, case4QuadC_def,
    hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hy2]
  ring

/-- When only `γ` varies across environments, the observational treatment marginals coincide. -/
theorem obsDist_fst_eq_of_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) :
    M₁.obsDist.map Prod.fst = M₂.obsDist.map Prod.fst := by
  obtain ⟨hα, _, hU, hT, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [M₁.obsDist_map_fst, M₂.obsDist_map_fst, (M₁.identDistrib_T_of_invariant M₂ hα hU hT).map_eq]

/-- When only `εt` varies across environments, the observational treatment marginals differ. -/
theorem obsDist_fst_ne_of_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) :
    M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst := by
  intro hfst
  obtain ⟨k, _, hk_min, hk_ne⟩ := exists_minimal_moment_diff_epsT M₁ M₂ hF
  have hT := (moment_diff_T_epsT M₁ M₂ hF k hk_min).1
  rw [obsDist_fst_pow_integral_eq hfst k, sub_self] at hT
  exact hk_ne (sub_eq_zero.mp hT.symm)

/-- When only `εu` varies across environments and `M₁.α ≠ 0`, the observational treatment
marginals differ. -/
theorem obsDist_fst_ne_of_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hα : M₁.α ≠ 0) :
    M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst := by
  intro hfst
  obtain ⟨k, _, hk_min, hk_ne⟩ := exists_minimal_moment_diff_epsU M₁ M₂ hF
  have hT := (moment_diff_T_epsU M₁ M₂ hF k hk_min).1
  rw [obsDist_fst_pow_integral_eq hfst k, sub_self] at hT
  rcases mul_eq_zero.mp hT.symm with hpow | hdiff
  · exact pow_ne_zero k hα hpow
  · exact hk_ne (sub_eq_zero.mp hdiff)

/-- When only `εt` varies across environments and `M₁.β = M₂.β`, `detCovDiff` vanishes. -/
theorem detCovDiff_eq_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) :
    detCovDiff M₁.obsDist M₂.obsDist = 0 := by
  obtain ⟨hα, hγ, hU, _, hY⟩ := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hF
  rw [detCovDiff_of_identDistrib_y hY, ← integral_sq_eq_of_identDistrib hU, hα, hγ, hβ]
  ring

/-- When only `εu` varies across environments and `M₁.β = M₂.β`, `detCovDiff` vanishes. -/
theorem detCovDiff_eq_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β) :
    detCovDiff M₁.obsDist M₂.obsDist = 0 := by
  obtain ⟨hα, hγ, _, hT, hY⟩ := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
  rw [detCovDiff_of_identDistrib_y hY, ← integral_sq_eq_of_identDistrib hT, hα, hγ, hβ]
  ring

/-- Closed-form value of `detCovDiff` when only `α` varies and `M₁.β = M₂.β`. -/
theorem detCovDiff_eq_alpha (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) :
    detCovDiff M₁.obsDist M₂.obsDist =
      -M₁.γ ^ 2 * (M₁.α - M₂.α) ^ 2 * (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) ^ 2 := by
  obtain ⟨_, hγ, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  rw [detCovDiff_of_identDistrib_y hY, ← integral_sq_eq_of_identDistrib hU,
    ← integral_sq_eq_of_identDistrib hT, hγ, hβ]
  ring

/-- When only `α` varies, `M₁.β = M₂.β`, and `M₁.γ ≠ 0`, `detCovDiff` is strictly negative. -/
theorem detCovDiff_neg_of_alpha (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) (hγ : M₁.γ ≠ 0) :
    detCovDiff M₁.obsDist M₂.obsDist < 0 := by
  obtain ⟨hα_ne, _, _, _, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  rw [detCovDiff_eq_alpha M₁ M₂ hF hβ]
  have hpos : 0 < M₁.γ ^ 2 * (M₁.α - M₂.α) ^ 2 * (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hγ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα_ne)))
      (sq_pos_of_ne_zero M₁.var_pos_εu.ne')
  linarith

/-- Closed-form value of `detCovDiff` when only `γ` varies and `M₁.β = M₂.β`. -/
theorem detCovDiff_eq_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hβ : M₁.β = M₂.β) :
    detCovDiff M₁.obsDist M₂.obsDist =
      -M₁.α ^ 2 * (M₁.γ - M₂.γ) ^ 2 * (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) ^ 2 := by
  obtain ⟨hα, _, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [detCovDiff_of_identDistrib_y hY, ← integral_sq_eq_of_identDistrib hU,
    ← integral_sq_eq_of_identDistrib hT, hα, hβ]
  ring

/-- When only `γ` varies, `M₁.β = M₂.β`, and `M₁.α ≠ 0`, `detCovDiff` is strictly negative. -/
theorem detCovDiff_neg_of_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hβ : M₁.β = M₂.β) (hα : M₁.α ≠ 0) :
    detCovDiff M₁.obsDist M₂.obsDist < 0 := by
  obtain ⟨_, hγ_ne, _, _, _⟩ := (nonInvariantFactors_eq_singleton_gamma_iff M₁ M₂).mp hF
  rw [detCovDiff_eq_gamma M₁ M₂ hF hβ]
  have hpos : 0 < M₁.α ^ 2 * (M₁.γ - M₂.γ) ^ 2 * (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hα) (sq_pos_of_ne_zero (sub_ne_zero.mpr hγ_ne)))
      (sq_pos_of_ne_zero M₁.var_pos_εu.ne')
  linarith

/-- If only `α` varies and the observational treatment marginals coincide, then
`M₁.α + M₂.α = 0` and `M₁.α ≠ 0`. -/
theorem alpha_add_eq_zero_of_obsDist_fst_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha})
    (hfst : M₁.obsDist.map Prod.fst = M₂.obsDist.map Prod.fst) :
    M₁.α + M₂.α = 0 ∧ M₁.α ≠ 0 := by
  obtain ⟨hα_ne, _, hU, hT, _⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  have h2 := obsDist_fst_pow_integral_eq hfst 2
  rw [M₁.moment_sq_T, M₂.moment_sq_T, ← integral_sq_eq_of_identDistrib hU,
    ← integral_sq_eq_of_identDistrib hT] at h2
  have hprod : (M₁.α - M₂.α) * (M₁.α + M₂.α) * (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) = 0 := by linarith
  have hsum : M₁.α + M₂.α = 0 := by
    rcases mul_eq_zero.mp hprod with h1 | hvar
    · exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hα_ne)
    · exact absurd hvar M₁.var_pos_εu.ne'
  refine ⟨hsum, fun h0 ↦ hα_ne ?_⟩
  linarith

private lemma gammaTX_eq_of_alpha_neg_aux (M : ConfLinearSCM.{u}) (β : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * ((2 * β) * p.1 - 2 * p.2) ∂M.obsDist =
      M.α * (2 * M.α * (β - M.β) - 2 * M.γ) * (∫ ω, M.εu ω ^ 2 ∂M.P) +
        2 * (β - M.β) * (∫ ω, M.εt ω ^ 2 ∂M.P) := by
  have hobs : ∫ p : ℝ × ℝ, p.1 * ((2 * β) * p.1 - 2 * p.2) ∂M.obsDist =
      ∫ ω, M.T ω * ((2 * β) * M.T ω - 2 * M.Y ω) ∂M.P := by
    have heq : ∫ p : ℝ × ℝ, p.1 * ((2 * β) * p.1 - 2 * p.2) ∂M.obsDist =
        ∫ p : ℝ × ℝ, (1 * p.1 + 0 * p.2) ^ 1 * ((2 * β) * p.1 + (-2) * p.2) ^ 1 ∂M.obsDist := by
      congr 1 with p; ring
    rw [heq, M.integral_linear_pow_mul_obsDist 1 0 (2 * β) (-2) 1 1]
    congr 1 with ω; ring
  have hlin : ∫ ω, M.T ω * ((2 * β) * M.T ω - 2 * M.Y ω) ∂M.P =
      ∫ ω, (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) *
        ((2 * M.α * (β - M.β) - 2 * M.γ) * M.εu ω + (2 * (β - M.β)) * M.εt ω +
          (-2) * M.εy ω) ∂M.P := by
    congr 1 with ω
    rw [ConfLinearSCM.T_apply, M.Y_eq_noise]
    ring
  rw [hobs, hlin, M.integral_mul_linear3]
  ring

/-- When only `α` varies with invariant `β`, `M₁.γ ≠ 0`, and equal treatment marginals,
`algCase3 M₁.obsDist M₂.obsDist` still recovers `M₁.β` via `gammaStep1Ratio = 2 * M₁.β` and
`gammaBTilde = 0` (regardless of Gaussianity). -/
theorem algCase3_eq_beta_of_alpha_neg (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) (hγ : M₁.γ ≠ 0)
    (hfst : M₁.obsDist.map Prod.fst = M₂.obsDist.map Prod.fst) :
    algCase3 M₁.obsDist M₂.obsDist = M₁.β := by
  obtain ⟨hsum, hα1⟩ := alpha_add_eq_zero_of_obsDist_fst_eq M₁ M₂ hF hfst
  have hα2 : M₂.α = -M₁.α := eq_neg_of_add_eq_zero_right hsum
  obtain ⟨_, hγ_eq, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_alpha_iff M₁ M₂).mp hF
  obtain ⟨_, hB₁, hC₁⟩ := obsDist_quad_coeffs M₁
  obtain ⟨_, hB₂, hC₂⟩ := obsDist_quad_coeffs M₂
  have hu2 : ∫ ω, M₂.εu ω ^ 2 ∂M₂.P = ∫ ω, M₁.εu ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hU).symm
  have ht2 : ∫ ω, M₂.εt ω ^ 2 ∂M₂.P = ∫ ω, M₁.εt ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hT).symm
  have hy2 : ∫ ω, M₂.εy ω ^ 2 ∂M₂.P = ∫ ω, M₁.εy ω ^ 2 ∂M₁.P :=
    (integral_sq_eq_of_identDistrib hY).symm
  have hmul₁ : ∫ p : ℝ × ℝ, p.2 * p.1 ∂M₁.obsDist = ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist := by
    congr 1 with p; ring
  have hmul₂ : ∫ p : ℝ × ℝ, p.2 * p.1 ∂M₂.obsDist = ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₂.obsDist := by
    congr 1 with p; ring
  have hr : gammaStep1Ratio M₁.obsDist M₂.obsDist = 2 * M₁.β := by
    rw [gammaStep1Ratio_def, hmul₁, hmul₂, hB₁, hB₂, hC₁, hC₂, hu2, ht2, hy2, hα2, hβ, hγ_eq]
    have hden : -2 * M₁.α * M₂.γ * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P ≠ 0 := by
      rw [← hγ_eq]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα1) hγ) M₁.var_pos_εu.ne'
    have hnum_eq : ((-M₁.α * M₂.β + M₂.γ) ^ 2 * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
          M₂.β ^ 2 * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P + ∫ ω, M₁.εy ω ^ 2 ∂M₁.P -
        ((M₁.α * M₂.β + M₂.γ) ^ 2 * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
          M₂.β ^ 2 * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P + ∫ ω, M₁.εy ω ^ 2 ∂M₁.P)) =
        2 * M₂.β * (-2 * M₁.α * M₂.γ * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P) := by ring
    have hden_eq : (-M₁.α * (-M₁.α * M₂.β + M₂.γ) * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
          M₂.β * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P -
        (M₁.α * (M₁.α * M₂.β + M₂.γ) * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P +
          M₂.β * ∫ ω, M₁.εt ω ^ 2 ∂M₁.P)) =
        -2 * M₁.α * M₂.γ * ∫ ω, M₁.εu ω ^ 2 ∂M₁.P := by ring
    rw [hnum_eq, hden_eq, mul_div_cancel_right₀ _ hden, ← hβ]
  have hbT : gammaBTilde M₁.obsDist M₂.obsDist = 0 := by
    rw [gammaBTilde_def, gammaTX1_def, gammaTX2_def, hr,
      gammaTX_eq_of_alpha_neg_aux M₁ M₁.β, gammaTX_eq_of_alpha_neg_aux M₂ M₁.β,
      hα2, hβ, hγ_eq, hu2]
    ring
  rw [algCase3_eq_of_gammaBTilde_eq_zero hbT, hr]
  ring

/-- `detectFactorClass` returns `.noise` when only `εt` varies and `M₁.β = M₂.β`. -/
theorem detectFactorClass_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) :
    detectFactorClass M₁.obsDist M₂.obsDist = .noise :=
  detectFactorClass_of_detCovDiff_eq (obsDist_fst_ne_of_epsT M₁ M₂ hF)
    (detCovDiff_eq_epsT M₁ M₂ hF hβ)

/-- `detectFactorClass` returns `.noise` when only `εu` varies, `M₁.β = M₂.β`, and `M₁.α ≠ 0`. -/
theorem detectFactorClass_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β) (hα : M₁.α ≠ 0) :
    detectFactorClass M₁.obsDist M₂.obsDist = .noise :=
  detectFactorClass_of_detCovDiff_eq (obsDist_fst_ne_of_epsU M₁ M₂ hF hα)
    (detCovDiff_eq_epsU M₁ M₂ hF hβ)

/-- `detectFactorClass` returns `.gamma` when only `γ` varies. -/
theorem detectFactorClass_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) :
    detectFactorClass M₁.obsDist M₂.obsDist = .gamma :=
  detectFactorClass_of_fst_eq (obsDist_fst_eq_of_gamma M₁ M₂ hF)

/-- `detectFactorClass` returns `.alpha` when only `α` varies, `M₁.β = M₂.β`, `M₁.γ ≠ 0`, and
the treatment marginals differ. -/
theorem detectFactorClass_alpha_of_fst_ne (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β) (hγ : M₁.γ ≠ 0)
    (hfst : M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst) :
    detectFactorClass M₁.obsDist M₂.obsDist = .alpha :=
  detectFactorClass_of_detCovDiff_ne hfst (detCovDiff_neg_of_alpha M₁ M₂ hF hβ hγ).ne

/-- When only `γ` varies with `M₁.α ≠ 0`, invariant `β`, and non-Gaussian `εt`,
`detectAndEstimate` returns `{M₁.β}`. -/
theorem detectAndEstimate_eq_singleton_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hα : M₁.α ≠ 0) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} := by
  rw [detectAndEstimate_def, detectFactorClass_gamma M₁ M₂ hF,
    algCase3_eq_beta M₁ M₂ hF hα hβ hng]

private lemma case4_good_params_aux (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    M₁.α + M₂.α ≠ 0 ∧ M₁.γ ≠ 0 := by
  dsimp only at hgood
  obtain ⟨n₀, hn₀, hne⟩ := (hasNonGaussianMoment_iff_exists_cumulant_ne_zero
    M₁.zero_mem_interior_integrableExpSet_εu M₁.mean_εu).mp hng
  have hm0 : 3 ≤ minimalNonGaussOrder M₁.εu M₁.P :=
    (minimalNonGaussOrder_spec_of_exists ⟨n₀, hn₀, hne⟩).1
  refine ⟨fun h0 ↦ hgood ?_, fun h0 ↦ hgood ?_⟩
  · simp [case4BadPoly_def, h0]
  · have hpow0 : (0 : ℝ) ^ minimalNonGaussOrder M₁.εu M₁.P = 0 := zero_pow (by omega)
    simp [case4BadPoly_def, h0, hpow0]

/-- When only `α` varies with invariant `β`, non-Gaussian `εu`, and `(M₁.α, M₂.α, M₁.γ)` off the
exceptional locus of `case4BadPoly`, `detectAndEstimate` returns `{M₁.β}`. -/
theorem detectAndEstimate_eq_singleton_alpha (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} := by
  obtain ⟨hsum_ne, hγ_ne⟩ := case4_good_params_aux M₁ M₂ hng hgood
  have hfst : M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst :=
    fun h ↦ hsum_ne (alpha_add_eq_zero_of_obsDist_fst_eq M₁ M₂ hF h).1
  rw [detectAndEstimate_def, detectFactorClass_alpha_of_fst_ne M₁ M₂ hF hβ hγ_ne hfst,
    algCase4_eq_beta M₁ M₂ hF hβ hng hgood]

/-- When only `εt` varies and `M₁.β = M₂.β`, `M₁.β` belongs to `detectAndEstimate`. -/
theorem mem_detectAndEstimate_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) :
    M₁.β ∈ detectAndEstimate M₁.obsDist M₂.obsDist := by
  rw [detectAndEstimate_def, detectFactorClass_epsT M₁ M₂ hF hβ,
    algCase1_eq_beta M₁ M₂ hF hβ]
  simp

/-- When only `εu` varies with `M₁.β = M₂.β`, `M₁.α ≠ 0`, and non-Gaussian `εt`, `M₁.β` belongs
to `detectAndEstimate`. -/
theorem mem_detectAndEstimate_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) (hα : M₁.α ≠ 0) :
    M₁.β ∈ detectAndEstimate M₁.obsDist M₂.obsDist := by
  rw [detectAndEstimate_def, detectFactorClass_epsU M₁ M₂ hF hβ hα,
    algCase2_eq_beta M₁ M₂ hF hβ hng]
  simp

end SourceDetection

/-! ### Latent-treatment swap and non-identifiability (`sec:non-ID-result`, Figure 3) -/

section NonIdentifiability

/-- Rescaling a random variable preserves `HasAnalyticMomentSeries`. -/
theorem hasAnalyticMomentSeries_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (hfin : HasFiniteMoments X P)
    (hana : HasAnalyticMomentSeries X P) (c : ℝ) :
    HasAnalyticMomentSeries (fun ω ↦ c * X ω) P := by
  rw [hasAnalyticMomentSeries_iff]
  by_cases hc : c = 0
  · refine ⟨1, zero_lt_one, fun r _ _ ↦ ?_⟩
    subst hc
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [zero_pow hk0]
  · obtain ⟨a, ha_pos, hint⟩ :=
      exists_integrable_exp_abs_of_analyticMomentSeries hXm hfin hana
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine ⟨a / |c|, div_pos ha_pos hc_pos, fun r hr_pos hr_lt ↦ ?_⟩
    set t : ℝ := r * |c|
    have ht_pos : 0 < t := mul_pos hr_pos hc_pos
    have ht_lt : t < a := (lt_div_iff₀ hc_pos).mp hr_lt
    have hfin' : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P := (hasFiniteMoments_iff _ _).mp hfin
    have hXm_abs : Measurable (fun ω ↦ |X ω|) := continuous_abs.measurable.comp hXm
    have hint_term : ∀ k : ℕ,
        Integrable (fun ω ↦ (t * |X ω|) ^ k / (k.factorial : ℝ)) P := fun k ↦ by
      have heq : (fun ω ↦ (t * |X ω|) ^ k / (k.factorial : ℝ)) =
          fun ω ↦ (t ^ k / (k.factorial : ℝ)) * |X ω ^ k| := by
        ext ω
        rw [mul_pow, abs_pow]
        ring
      rw [heq]
      exact (hfin' k).abs.const_mul _
    set g : ℕ → ℝ := fun k ↦ ∫ ω, (t * |X ω|) ^ k / (k.factorial : ℝ) ∂P
    have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
      integral_nonneg fun ω ↦ div_nonneg (pow_nonneg (mul_nonneg ht_pos.le (abs_nonneg _)) k)
        (Nat.cast_nonneg _)
    have htsum_top : ∑' k : ℕ, ENNReal.ofReal (g k) < ⊤ := by
      have hof : ∀ k : ℕ, ENNReal.ofReal (g k) =
          ∫⁻ ω, ENNReal.ofReal ((t * |X ω|) ^ k / (k.factorial : ℝ)) ∂P := fun k ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal (hint_term k)
          (ae_of_all P fun ω ↦ div_nonneg (pow_nonneg (mul_nonneg ht_pos.le (abs_nonneg _)) k)
            (Nat.cast_nonneg _))]
      have haemeas : ∀ k : ℕ,
          AEMeasurable (fun ω ↦ ENNReal.ofReal ((t * |X ω|) ^ k / (k.factorial : ℝ))) P :=
        fun k ↦
          (((measurable_const.mul hXm_abs).pow_const k).div_const _).ennreal_ofReal.aemeasurable
      simp_rw [hof]
      rw [← lintegral_tsum haemeas]
      have hpt : ∀ ω : Ω,
          ∑' k : ℕ, ENNReal.ofReal ((t * |X ω|) ^ k / (k.factorial : ℝ)) ≤
            ENNReal.ofReal (Real.exp (a * |X ω|)) := fun ω ↦ by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ div_nonneg (pow_nonneg (mul_nonneg ht_pos.le (abs_nonneg _)) k)
            (Nat.cast_nonneg _))
          (Real.summable_pow_div_factorial (t * |X ω|))]
        apply ENNReal.ofReal_le_ofReal
        have hexp : ∑' k : ℕ, (t * |X ω|) ^ k / (k.factorial : ℝ) = Real.exp (t * |X ω|) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
          refine tsum_congr fun k ↦ ?_
          rw [smul_eq_mul, div_eq_inv_mul, mul_comm]
        rw [hexp]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_lt.le (abs_nonneg _))
      refine (lintegral_mono hpt).trans_lt ?_
      rw [← hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ (Real.exp_pos _).le)]
      exact hint.hasFiniteIntegral
    have hg_sum : Summable g := by
      have h := ENNReal.summable_toReal htsum_top.ne
      refine h.congr fun k ↦ ?_
      exact ENNReal.toReal_ofReal (hg_nonneg k)
    refine hg_sum.of_norm_bounded fun k ↦ ?_
    have hint_eq : (∫ ω, (c * X ω) ^ k ∂P) * r ^ k / (k.factorial : ℝ) =
        ∫ ω, (c * X ω) ^ k * r ^ k / (k.factorial : ℝ) ∂P := by
      rw [integral_div, integral_mul_const]
    rw [hint_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with ω
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg hr_pos.le, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ))]
    dsimp only [t]
    rw [← mul_pow, mul_comm r |c|, mul_assoc |c| (|X ω|) r, mul_comm (|X ω|) r, ← mul_assoc]

/-- Dual latent-treatment-swap model `M̃` (Figure 3, `eq:non-id:new SCMs`) preserving the
observational distribution `obsDist` while shifting `β ↦ β + γ / α` when `α ≠ 0`. -/
noncomputable def swapLatentTreatment (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    ConfLinearSCM.{u} where
  Ω := M.Ω
  measΩ := M.measΩ
  P := M.P
  probP := M.probP
  εu := M.εt
  εt := fun ω ↦ M.α * M.εu ω
  εy := M.εy
  meas_εu := M.meas_εt
  meas_εt := measurable_const.mul M.meas_εu
  meas_εy := M.meas_εy
  indep := by
    have hperm := M.indep.precomp (g := ![1, 0, 2]) (by decide)
    have hcomp := hperm.comp (fun (i : Fin 3) x ↦ ![1, M.α, 1] i * x)
      (fun _ ↦ measurable_const.mul measurable_id)
    convert hcomp using 1
    ext i ω
    fin_cases i <;> simp
  mean_εu := M.mean_εt
  mean_εt := by rw [integral_const_mul, M.mean_εu, mul_zero]
  mean_εy := M.mean_εy
  var_pos_εu := M.var_pos_εt
  var_pos_εt := by
    have hsq : ∫ ω, (M.α * M.εu ω) ^ 2 ∂M.P = M.α ^ 2 * ∫ ω, M.εu ω ^ 2 ∂M.P := by
      simp_rw [mul_pow, integral_const_mul]
    rw [hsq]
    exact mul_pos (sq_pos_of_ne_zero hα) M.var_pos_εu
  finiteMoments_εu := M.finiteMoments_εt
  finiteMoments_εt := by
    rw [hasFiniteMoments_iff]
    intro n
    simp_rw [mul_pow]
    exact ((hasFiniteMoments_iff _ _).mp M.finiteMoments_εu n).const_mul (M.α ^ n)
  finiteMoments_εy := M.finiteMoments_εy
  analytic_εu := M.analytic_εt
  analytic_εt :=
    hasAnalyticMomentSeries_const_mul M.meas_εu M.finiteMoments_εu M.analytic_εu M.α
  analytic_εy := M.analytic_εy
  α := 1
  β := M.β + M.γ / M.α
  γ := -M.γ / M.α

private lemma swapLatentTreatment_εu (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).εu = M.εt := by rfl

private lemma swapLatentTreatment_εt (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).εt = fun ω ↦ M.α * M.εu ω := by rfl

private lemma swapLatentTreatment_εy (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).εy = M.εy := by rfl

private lemma swapLatentTreatment_P (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).P = M.P := by rfl

/-- Value of `α` in `swapLatentTreatment`. -/
@[simp] theorem swapLatentTreatment_α (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).α = 1 := by rfl

/-- Value of `β` in `swapLatentTreatment`. -/
@[simp] theorem swapLatentTreatment_β (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).β = M.β + M.γ / M.α := by rfl

/-- Value of `γ` in `swapLatentTreatment`. -/
@[simp] theorem swapLatentTreatment_γ (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).γ = -M.γ / M.α := by rfl

/-- `swapLatentTreatment` preserves the joint observational distribution `obsDist`. -/
@[simp] theorem swapLatentTreatment_obsDist (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).obsDist = M.obsDist := by
  rw [ConfLinearSCM.obsDist_def, ConfLinearSCM.obsDist_def]
  change M.P.map (fun ω : M.Ω ↦
      ((swapLatentTreatment M hα).T ω, (swapLatentTreatment M hα).Y ω)) =
    M.P.map (fun ω : M.Ω ↦ (M.T ω, M.Y ω))
  refine congrArg M.P.map (funext fun ω ↦ Prod.ext ?_ ?_)
  · have hTS : (swapLatentTreatment M hα).T ω =
        (1 : ℝ) * M.εt ω + M.α * M.εu ω :=
      ConfLinearSCM.T_apply (swapLatentTreatment M hα) ω
    have hTM : M.T ω = M.α * M.εu ω + M.εt ω := ConfLinearSCM.T_apply M ω
    calc ((swapLatentTreatment M hα).T ω, (swapLatentTreatment M hα).Y ω).1
        = (1 : ℝ) * M.εt ω + M.α * M.εu ω := hTS
      _ = M.α * M.εu ω + M.εt ω := by ring
      _ = (M.T ω, M.Y ω).1 := hTM.symm
  · have hYS : (swapLatentTreatment M hα).Y ω =
        ((1 : ℝ) * (M.β + M.γ / M.α) + (-M.γ / M.α)) * M.εt ω +
          (M.β + M.γ / M.α) * (M.α * M.εu ω) + M.εy ω :=
      ConfLinearSCM.Y_eq_noise (swapLatentTreatment M hα) ω
    have hYM : M.Y ω = (M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + M.εy ω :=
      ConfLinearSCM.Y_eq_noise M ω
    calc ((swapLatentTreatment M hα).T ω, (swapLatentTreatment M hα).Y ω).2
        = ((1 : ℝ) * (M.β + M.γ / M.α) + (-M.γ / M.α)) * M.εt ω +
            (M.β + M.γ / M.α) * (M.α * M.εu ω) + M.εy ω := hYS
      _ = (M.α * M.β + M.γ) * M.εu ω + M.β * M.εt ω + M.εy ω := by
            field_simp [hα]; ring
      _ = (M.T ω, M.Y ω).2 := hYM.symm

/-- `swapLatentTreatment M hα` has active confounding edges iff `M.γ ≠ 0`. -/
theorem swapLatentTreatment_hasActiveEdges (M : ConfLinearSCM.{u}) (hα : M.α ≠ 0) :
    (swapLatentTreatment M hα).HasActiveEdges ↔ M.γ ≠ 0 := by
  rw [ConfLinearSCM.hasActiveEdges_iff, swapLatentTreatment_α, swapLatentTreatment_γ]
  constructor
  · rintro ⟨_, hγ⟩ h0
    apply hγ
    simp [h0]
  · intro hγ
    exact ⟨one_ne_zero, div_ne_zero (neg_ne_zero.mpr hγ) hα⟩

private lemma identDistrib_const_mul_iff {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    IdentDistrib (fun ω ↦ c * X₁ ω) (fun ω ↦ c * X₂ ω) P₁ P₂ ↔ IdentDistrib X₁ X₂ P₁ P₂ := by
  constructor
  · intro hID
    let f : ℝ → ℝ := fun x ↦ c⁻¹ * x
    have hf : Measurable f := measurable_const.mul measurable_id
    have hcomp := hID.comp hf
    have h1 : f ∘ (fun ω ↦ c * X₁ ω) = X₁ := by
      ext ω; simp [f, inv_mul_cancel_left₀ hc]
    have h2 : f ∘ (fun ω ↦ c * X₂ ω) = X₂ := by
      ext ω; simp [f, inv_mul_cancel_left₀ hc]
    rwa [h1, h2] at hcomp
  · intro hID
    exact hID.comp (measurable_const.mul measurable_id : Measurable fun x : ℝ ↦ c * x)

/-- Non-invariant factor correspondence under `swapLatentTreatment` when `M₁.α = M₂.α` and
`M₁.γ = M₂.γ`: `.epsU` and `.epsT` swap roles while `.alpha`, `.gamma`, and `.epsY` agree. -/
theorem nonInvariantFactors_swapLatentTreatment_eq (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0)
    (hα_eq : M₁.α = M₂.α) (hγ_eq : M₁.γ = M₂.γ) :
    nonInvariantFactors (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂) =
      {f | match f with
        | .alpha => False
        | .gamma => False
        | .epsU => ModelFactor.epsT ∈ nonInvariantFactors M₁ M₂
        | .epsT => ModelFactor.epsU ∈ nonInvariantFactors M₁ M₂
        | .epsY => ModelFactor.epsY ∈ nonInvariantFactors M₁ M₂} := by
  ext f
  cases f with
  | alpha => simp [swapLatentTreatment_α]
  | gamma => simp [swapLatentTreatment_γ, hα_eq, hγ_eq]
  | epsU =>
    rw [mem_nonInvariantFactors_epsU, mem_nonInvariantFactors_epsT]
    rfl
  | epsT =>
    rw [mem_nonInvariantFactors_epsT, mem_nonInvariantFactors_epsU]
    change (¬ IdentDistrib (fun ω ↦ M₁.α * M₁.εu ω) (fun ω ↦ M₂.α * M₂.εu ω) M₁.P M₂.P) ↔
      ¬ IdentDistrib M₁.εu M₂.εu M₁.P M₂.P
    rw [← hα_eq, identDistrib_const_mul_iff hα₁]
  | epsY =>
    rw [mem_nonInvariantFactors_epsY, mem_nonInvariantFactors_epsY]
    rfl

/-- Under `nonInvariantFactors M₁ M₂ = {.epsU, .epsT}`, swapping latent and treatment noise
preserves `nonInvariantFactors = {.epsU, .epsT}`. -/
theorem nonInvariantFactors_swapLatentTreatment_pair_epsU_epsT (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0)
    (hF : nonInvariantFactors M₁ M₂ = {.epsU, .epsT}) :
    nonInvariantFactors (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂) =
      {.epsU, .epsT} := by
  obtain ⟨hα_eq, hγ_eq, hU, hT, hY⟩ := (nonInvariantFactors_eq_pair_epsU_epsT_iff M₁ M₂).mp hF
  rw [nonInvariantFactors_swapLatentTreatment_eq M₁ M₂ hα₁ hα₂ hα_eq hγ_eq, Set.ext_iff]
  intro f
  cases f <;> simp [hU, hT, hY]

/-- Under `nonInvariantFactors M₁ M₂ = {.epsY}`, swapping latent and treatment noise preserves
`nonInvariantFactors = {.epsY}`. -/
theorem nonInvariantFactors_swapLatentTreatment_epsY (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0)
    (hF : nonInvariantFactors M₁ M₂ = {.epsY}) :
    nonInvariantFactors (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂) = {.epsY} := by
  obtain ⟨hα_eq, hγ_eq, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_epsY_iff M₁ M₂).mp hF
  rw [nonInvariantFactors_swapLatentTreatment_eq M₁ M₂ hα₁ hα₂ hα_eq hγ_eq, Set.ext_iff]
  intro f
  cases f <;> simp [hU, hT, hY]

/-- Under `nonInvariantFactors M₁ M₂ = {.epsU}`, swapping latent and treatment noise yields
`nonInvariantFactors = {.epsT}`. -/
theorem nonInvariantFactors_swapLatentTreatment_epsU (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0)
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) :
    nonInvariantFactors (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂) = {.epsT} := by
  obtain ⟨hα_eq, hγ_eq, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
  rw [nonInvariantFactors_swapLatentTreatment_eq M₁ M₂ hα₁ hα₂ hα_eq hγ_eq, Set.ext_iff]
  intro f
  cases f <;> simp [hU, hT, hY]

/-- Under `nonInvariantFactors M₁ M₂ = {.epsT}`, swapping latent and treatment noise yields
`nonInvariantFactors = {.epsU}`. -/
theorem nonInvariantFactors_swapLatentTreatment_epsT (M₁ : ConfLinearSCM.{u})
    (M₂ : ConfLinearSCM.{v}) (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0)
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) :
    nonInvariantFactors (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂) = {.epsU} := by
  obtain ⟨hα_eq, hγ_eq, hU, hT, hY⟩ := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hF
  rw [nonInvariantFactors_swapLatentTreatment_eq M₁ M₂ hα₁ hα₂ hα_eq hγ_eq, Set.ext_iff]
  intro f
  cases f <;> simp [hU, hT, hY]

private lemma not_identifiableInClass_via_swap {C : ConfLinearSCM.{u} → ConfLinearSCM.{v} → Prop}
    (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hact : M₁.HasActiveEdges) (hα_eq : M₁.α = M₂.α) (hγ_eq : M₁.γ = M₂.γ) (hβ : M₁.β = M₂.β)
    (hC : ∀ (hα₁ : M₁.α ≠ 0) (hα₂ : M₂.α ≠ 0),
      C (swapLatentTreatment M₁ hα₁) (swapLatentTreatment M₂ hα₂)) :
    ¬ IdentifiableInClass C M₁ M₂ := by
  obtain ⟨hα₁, hγ₁⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  have hα₂ : M₂.α ≠ 0 := hα_eq ▸ hα₁
  intro hid
  rw [identifiableInClass_iff] at hid
  let S₁ := swapLatentTreatment M₁ hα₁
  let S₂ := swapLatentTreatment M₂ hα₂
  have hβS : S₁.β = S₂.β := by
    dsimp only [S₁, S₂]
    rw [swapLatentTreatment_β, swapLatentTreatment_β, hα_eq, hγ_eq, hβ]
  have hEq := hid S₁ S₂ (hC hα₁ hα₂) hβS (swapLatentTreatment_obsDist M₁ hα₁)
    (swapLatentTreatment_obsDist M₂ hα₂)
  dsimp only [S₁] at hEq
  rw [swapLatentTreatment_β] at hEq
  have hdiv : M₁.γ / M₁.α = 0 := by linarith
  exact div_ne_zero hγ₁ hα₁ hdiv

/-- Non-identifiability of `β` when `F = {.epsU, .epsT}` within the active-edges subclass
(`th:non-identifiable beta`). -/
theorem thm_non_identifiable_epsU_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU, .epsT}) (hβ : M₁.β = M₂.β)
    (hact : M₁.HasActiveEdges) :
    ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
      nonInvariantFactors A B = {.epsU, .epsT} ∧ A.HasActiveEdges ∧ B.HasActiveEdges)
      M₁ M₂ := by
  obtain ⟨hα_eq, hγ_eq, _, _, _⟩ := (nonInvariantFactors_eq_pair_epsU_epsT_iff M₁ M₂).mp hF
  obtain ⟨_, hγ₁⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  have hγ₂ : M₂.γ ≠ 0 := hγ_eq ▸ hγ₁
  exact not_identifiableInClass_via_swap M₁ M₂ hact hα_eq hγ_eq hβ fun hα₁ hα₂ ↦
    ⟨nonInvariantFactors_swapLatentTreatment_pair_epsU_epsT M₁ M₂ hα₁ hα₂ hF,
      (swapLatentTreatment_hasActiveEdges M₁ hα₁).mpr hγ₁,
      (swapLatentTreatment_hasActiveEdges M₂ hα₂).mpr hγ₂⟩

/-- Non-identifiability of `β` when `F = {.epsU, .epsT}` over all `ConfLinearSCM` pairs. -/
theorem thm_non_identifiable_epsU_epsT_plain (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU, .epsT}) (hβ : M₁.β = M₂.β)
    (hact : M₁.HasActiveEdges) :
    ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
      nonInvariantFactors A B = {.epsU, .epsT}) M₁ M₂ := by
  intro hid
  apply thm_non_identifiable_epsU_epsT M₁ M₂ hF hβ hact
  rw [identifiableInClass_iff] at hid ⊢
  intro A B hAB
  exact hid A B hAB.1

/-- Non-identifiability of `β` when `F = {.epsY}` within the active-edges subclass
(`prop:non-id eps_y`). -/
theorem prop_non_identifiable_epsY (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsY}) (hβ : M₁.β = M₂.β)
    (hact : M₁.HasActiveEdges) :
    ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
      nonInvariantFactors A B = {.epsY} ∧ A.HasActiveEdges ∧ B.HasActiveEdges) M₁ M₂ := by
  obtain ⟨hα_eq, hγ_eq, _, _, _⟩ := (nonInvariantFactors_eq_singleton_epsY_iff M₁ M₂).mp hF
  obtain ⟨_, hγ₁⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  have hγ₂ : M₂.γ ≠ 0 := hγ_eq ▸ hγ₁
  exact not_identifiableInClass_via_swap M₁ M₂ hact hα_eq hγ_eq hβ fun hα₁ hα₂ ↦
    ⟨nonInvariantFactors_swapLatentTreatment_epsY M₁ M₂ hα₁ hα₂ hF,
      (swapLatentTreatment_hasActiveEdges M₁ hα₁).mpr hγ₁,
      (swapLatentTreatment_hasActiveEdges M₂ hα₂).mpr hγ₂⟩

/-- Non-identifiability of `β` when `F = {.epsY}` over all `ConfLinearSCM` pairs. -/
theorem prop_non_identifiable_epsY_plain (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsY}) (hβ : M₁.β = M₂.β)
    (hact : M₁.HasActiveEdges) :
    ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
      nonInvariantFactors A B = {.epsY}) M₁ M₂ := by
  intro hid
  apply prop_non_identifiable_epsY M₁ M₂ hF hβ hact
  rw [identifiableInClass_iff] at hid ⊢
  intro A B hAB
  exact hid A B hAB.1

/-- Non-identifiability of `β` when the single non-invariant noise is unknown to lie in
`{.epsU}` or `{.epsT}`. -/
theorem thm_non_identifiable_epsU_or_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU} ∨ nonInvariantFactors M₁ M₂ = {.epsT})
    (hβ : M₁.β = M₂.β) (hact : M₁.HasActiveEdges) :
    ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
      (nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
        A.HasActiveEdges ∧ B.HasActiveEdges) M₁ M₂ := by
  obtain ⟨_, hγ₁⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  have hparams : M₁.α = M₂.α ∧ M₁.γ = M₂.γ := by
    rcases hF with hFu | hFt
    · obtain ⟨hα_eq, hγ_eq, _, _, _⟩ := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hFu
      exact ⟨hα_eq, hγ_eq⟩
    · obtain ⟨hα_eq, hγ_eq, _, _, _⟩ := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hFt
      exact ⟨hα_eq, hγ_eq⟩
  have hγ₂ : M₂.γ ≠ 0 := hparams.2 ▸ hγ₁
  refine not_identifiableInClass_via_swap M₁ M₂ hact hparams.1 hparams.2 hβ fun hα₁ hα₂ ↦
    ⟨?_, (swapLatentTreatment_hasActiveEdges M₁ hα₁).mpr hγ₁,
      (swapLatentTreatment_hasActiveEdges M₂ hα₂).mpr hγ₂⟩
  rcases hF with hFu | hFt
  · exact Or.inr (nonInvariantFactors_swapLatentTreatment_epsU M₁ M₂ hα₁ hα₂ hFu)
  · exact Or.inl (nonInvariantFactors_swapLatentTreatment_epsT M₁ M₂ hα₁ hα₂ hFt)

/-- Cross-class identifiability when `F(M₁, M₂) = {.gamma}`, `M₁.HasActiveEdges`, invariant `β`,
and non-Gaussian `εt`, across all single-factor classes `{α}, {γ}, {εu}, {εt}` with active
edges. -/
theorem thm_unknown_factor_disparity_gamma (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.gamma}) (hβ : M₁.β = M₂.β)
    (hact : M₁.HasActiveEdges) (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} ∧
      IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
        (nonInvariantFactors A B = {.alpha} ∨ nonInvariantFactors A B = {.gamma} ∨
          nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
        A.HasActiveEdges ∧ B.HasActiveEdges ∧
        (nonInvariantFactors A B = {.gamma} → HasNonGaussianMoment A.εt A.P)) M₁ M₂ := by
  obtain ⟨hα₁, _⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  refine ⟨detectAndEstimate_eq_singleton_gamma M₁ M₂ hF hα₁ hβ hng, ?_⟩
  rw [identifiableInClass_iff]
  rintro A B ⟨hFAB, hAact, _, hAng⟩ hβAB hobsA hobsB
  obtain ⟨hAα, hAγ⟩ := (ConfLinearSCM.hasActiveEdges_iff A).mp hAact
  have hfst_eq : A.obsDist.map Prod.fst = B.obsDist.map Prod.fst := by
    rw [hobsA, hobsB]
    exact obsDist_fst_eq_of_gamma M₁ M₂ hF
  rcases hFAB with hFa | hFg | hFu | hFt
  · have hA_alg := algCase3_eq_beta_of_alpha_neg A B hFa hβAB hAγ hfst_eq
    rw [hobsA, hobsB, algCase3_eq_beta M₁ M₂ hF hα₁ hβ hng] at hA_alg
    exact hA_alg.symm
  · have hA_alg := algCase3_eq_beta A B hFg hAα hβAB (hAng hFg)
    rw [hobsA, hobsB, algCase3_eq_beta M₁ M₂ hF hα₁ hβ hng] at hA_alg
    exact hA_alg.symm
  · exact absurd hfst_eq (obsDist_fst_ne_of_epsU A B hFu hAα)
  · exact absurd hfst_eq (obsDist_fst_ne_of_epsT A B hFt)

/-- Cross-class identifiability when `F(M₁, M₂) = {.alpha}`, invariant `β`, non-Gaussian `εu`,
and `(M₁.α, M₂.α, M₁.γ)` off the zero locus of `case4BadPoly`, across all single-factor classes
`{α}, {γ}, {εu}, {εt}` with active edges. -/
theorem thm_unknown_factor_disparity_alpha (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εu M₁.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.εu M₁.P
      MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
        (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
          (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) :
    detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} ∧
      IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
        (nonInvariantFactors A B = {.alpha} ∨ nonInvariantFactors A B = {.gamma} ∨
          nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
        A.HasActiveEdges ∧ B.HasActiveEdges ∧
        (nonInvariantFactors A B = {.gamma} → HasNonGaussianMoment A.εt A.P)) M₁ M₂ := by
  refine ⟨detectAndEstimate_eq_singleton_alpha M₁ M₂ hF hβ hng hgood, ?_⟩
  obtain ⟨hsum_ne, hγ_ne⟩ := case4_good_params_aux M₁ M₂ hng hgood
  have hfst_ne : M₁.obsDist.map Prod.fst ≠ M₂.obsDist.map Prod.fst :=
    fun h ↦ hsum_ne (alpha_add_eq_zero_of_obsDist_fst_eq M₁ M₂ hF h).1
  have hdet_ne : detCovDiff M₁.obsDist M₂.obsDist ≠ 0 :=
    (detCovDiff_neg_of_alpha M₁ M₂ hF hβ hγ_ne).ne
  have hcase4 := (identifiableInClass_iff _ M₁ M₂).mp
    (thm_case4_ae_identifiable M₁ M₂ hF hβ hng hgood)
  rw [identifiableInClass_iff]
  rintro A B ⟨hFAB, _, _, _⟩ hβAB hobsA hobsB
  rcases hFAB with hFa | hFg | hFu | hFt
  · exact hcase4 A B hFa hβAB hobsA hobsB
  · exfalso
    apply hfst_ne
    rw [← hobsA, ← hobsB]
    exact obsDist_fst_eq_of_gamma A B hFg
  · exfalso
    apply hdet_ne
    rw [← hobsA, ← hobsB]
    exact detCovDiff_eq_epsU A B hFu hβAB
  · exfalso
    apply hdet_ne
    rw [← hobsA, ← hobsB]
    exact detCovDiff_eq_epsT A B hFt hβAB

/-- Unknown single-factor disparity (`th:unknown factor disparity`): when `|F(M₁, M₂)| = 1` with
`εy ∉ F(M₁, M₂)`, invariant `β`, and active confounding edges:
1. Under the case-specific mild assumptions, `M₁.β ∈ detectAndEstimate M₁.obsDist M₂.obsDist`
   and `(detectAndEstimate M₁.obsDist M₂.obsDist).card ≤ 2`.
2. When `F = {.alpha}` (off the zero locus of `case4BadPoly` with non-Gaussian `εu`) or
   `F = {.gamma}` (with non-Gaussian `εt`), `detectAndEstimate` equals `{M₁.β}` and `β` is
   uniquely identifiable across all four single-factor classes.
3. When `F = {.epsU}` or `F = {.epsT}`, `β` is not uniquely identifiable across the single-factor
   classes. -/
theorem thm_unknown_factor_disparity (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.alpha} ∨ nonInvariantFactors M₁ M₂ = {.gamma} ∨
      nonInvariantFactors M₁ M₂ = {.epsU} ∨ nonInvariantFactors M₁ M₂ = {.epsT})
    (hβ : M₁.β = M₂.β) (hact : M₁.HasActiveEdges) :
    (((nonInvariantFactors M₁ M₂ = {.alpha} →
        HasNonGaussianMoment M₁.εu M₁.P ∧
          let n₀ := minimalNonGaussOrder M₁.εu M₁.P
          MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
            (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
              (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) →
      (nonInvariantFactors M₁ M₂ = {.gamma} ∨ nonInvariantFactors M₁ M₂ = {.epsU} →
        HasNonGaussianMoment M₁.εt M₁.P) →
      M₁.β ∈ detectAndEstimate M₁.obsDist M₂.obsDist ∧
        (detectAndEstimate M₁.obsDist M₂.obsDist).card ≤ 2) ∧
    (nonInvariantFactors M₁ M₂ = {.alpha} →
      HasNonGaussianMoment M₁.εu M₁.P →
      (let n₀ := minimalNonGaussOrder M₁.εu M₁.P
       MvPolynomial.eval ![M₁.α, M₂.α, M₁.γ]
         (case4BadPoly (∫ ω, M₁.εu ω ^ 2 ∂M₁.P) (∫ ω, M₁.εt ω ^ 2 ∂M₁.P)
           (cumulant M₁.εu n₀ M₁.P) (cumulant M₁.εt n₀ M₁.P) n₀) ≠ 0) →
      detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} ∧
        IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
          (nonInvariantFactors A B = {.alpha} ∨ nonInvariantFactors A B = {.gamma} ∨
            nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
          A.HasActiveEdges ∧ B.HasActiveEdges ∧
          (nonInvariantFactors A B = {.gamma} → HasNonGaussianMoment A.εt A.P)) M₁ M₂) ∧
    (nonInvariantFactors M₁ M₂ = {.gamma} →
      HasNonGaussianMoment M₁.εt M₁.P →
      detectAndEstimate M₁.obsDist M₂.obsDist = {M₁.β} ∧
        IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
          (nonInvariantFactors A B = {.alpha} ∨ nonInvariantFactors A B = {.gamma} ∨
            nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
          A.HasActiveEdges ∧ B.HasActiveEdges ∧
          (nonInvariantFactors A B = {.gamma} → HasNonGaussianMoment A.εt A.P)) M₁ M₂) ∧
    (nonInvariantFactors M₁ M₂ = {.epsU} ∨ nonInvariantFactors M₁ M₂ = {.epsT} →
      ¬ IdentifiableInClass (fun (A : ConfLinearSCM.{u}) (B : ConfLinearSCM.{v}) ↦
        (nonInvariantFactors A B = {.alpha} ∨ nonInvariantFactors A B = {.gamma} ∨
          nonInvariantFactors A B = {.epsU} ∨ nonInvariantFactors A B = {.epsT}) ∧
        A.HasActiveEdges ∧ B.HasActiveEdges ∧
        (nonInvariantFactors A B = {.gamma} → HasNonGaussianMoment A.εt A.P)) M₁ M₂)) := by
  obtain ⟨hα₁, _⟩ := (ConfLinearSCM.hasActiveEdges_iff M₁).mp hact
  refine ⟨fun hA hgt ↦ ?_, fun hFa hng hgood ↦ ?_, fun hFg hng ↦ ?_, fun hFn hid ↦ ?_⟩
  · refine ⟨?_, detectAndEstimate_card_le_two M₁.obsDist M₂.obsDist⟩
    rcases hF with hFa | hFg | hFu | hFt
    · obtain ⟨hng, hgood⟩ := hA hFa
      rw [detectAndEstimate_eq_singleton_alpha M₁ M₂ hFa hβ hng hgood]
      simp
    · rw [detectAndEstimate_eq_singleton_gamma M₁ M₂ hFg hα₁ hβ (hgt (Or.inl hFg))]
      simp
    · exact mem_detectAndEstimate_epsU M₁ M₂ hFu hβ (hgt (Or.inr hFu)) hα₁
    · exact mem_detectAndEstimate_epsT M₁ M₂ hFt hβ
  · exact thm_unknown_factor_disparity_alpha M₁ M₂ hFa hβ hng hgood
  · exact thm_unknown_factor_disparity_gamma M₁ M₂ hFg hβ hact hng
  · apply thm_non_identifiable_epsU_or_epsT M₁ M₂ hFn hβ hact
    rw [identifiableInClass_iff] at hid ⊢
    rintro A B ⟨hFAB, hAact, hBact⟩
    refine hid A B ⟨?_, hAact, hBact, fun hFg ↦ ?_⟩
    · rcases hFAB with hFu | hFt
      · exact Or.inr (Or.inr (Or.inl hFu))
      · exact Or.inr (Or.inr (Or.inr hFt))
    · exfalso
      rcases hFAB with hFu | hFt
      · have h1 : ModelFactor.gamma ∈ ({.gamma} : Set ModelFactor) := rfl
        rw [← hFg, hFu] at h1
        simp at h1
      · have h1 : ModelFactor.gamma ∈ ({.gamma} : Set ModelFactor) := rfl
        rw [← hFg, hFt] at h1
        simp at h1

end NonIdentifiability

/-! ### Observed covariates residualization and end-to-end reduction (Figure 2) -/

section CovariateReduction

namespace CovariateLinearSCM

/-- Linear residualization map sending `(t, y, x)` to
`(t - ∑ j, wT j * x j, y - ∑ j, cY j * x j)` (Figure 2, Section 3). -/
def residualizeProj {m : ℕ} (wT cY : Fin m → ℝ) :
    (ℝ × ℝ × (Fin m → ℝ)) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - ∑ j : Fin m, wT j * p.2.2 j, p.2.1 - ∑ j : Fin m, cY j * p.2.2 j)
  map_add' p q := by
    ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] <;>
      ring
  map_smul' r p := by
    ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, RingHom.id_apply] <;>
      simp_rw [mul_left_comm _ r, ← Finset.mul_sum, ← mul_sub]

/-- Definitional equation for `residualizeProj`. -/
theorem residualizeProj_def {m : ℕ} (wT cY : Fin m → ℝ) (p : ℝ × ℝ × (Fin m → ℝ)) :
    residualizeProj wT cY p =
      (p.1 - ∑ j : Fin m, wT j * p.2.2 j, p.2.1 - ∑ j : Fin m, cY j * p.2.2 j) := by rfl

/-- Pointwise evaluation of `residualizeProj`. -/
@[simp] theorem residualizeProj_apply {m : ℕ} (wT cY : Fin m → ℝ) (p : ℝ × ℝ × (Fin m → ℝ)) :
    residualizeProj wT cY p =
      (p.1 - ∑ j : Fin m, wT j * p.2.2 j, p.2.1 - ∑ j : Fin m, cY j * p.2.2 j) := by rfl

/-- Continuity of `residualizeProj`. -/
theorem continuous_residualizeProj {m : ℕ} (wT cY : Fin m → ℝ) :
    Continuous (residualizeProj wT cY) := by
  have hfun : (residualizeProj wT cY : ℝ × ℝ × (Fin m → ℝ) → ℝ × ℝ) =
      fun p ↦ (p.1 - ∑ j : Fin m, wT j * p.2.2 j, p.2.1 - ∑ j : Fin m, cY j * p.2.2 j) := by
    ext p <;> simp
  rw [hfun]
  fun_prop

/-- Measurability of `residualizeProj`. -/
theorem measurable_residualizeProj {m : ℕ} (wT cY : Fin m → ℝ) :
    Measurable (residualizeProj wT cY) :=
  (continuous_residualizeProj wT cY).measurable

/-- Measurability of `Tobs`. -/
theorem measurable_Tobs {m : ℕ} (M : CovariateLinearSCM.{u} m) : Measurable M.Tobs := by
  rw [Tobs_def]
  exact (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (M.meas_X j)).add
    M.core.measurable_T

/-- Measurability of `Yobs`. -/
theorem measurable_Yobs {m : ℕ} (M : CovariateLinearSCM.{u} m) : Measurable M.Yobs := by
  rw [Yobs_def]
  exact (((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (M.meas_X j)).add
    (measurable_const.mul M.measurable_Tobs)).add
      (measurable_const.mul M.core.meas_εu)).add M.core.meas_εy

/-- Pushing forward the observed joint law of `(Tobs, Yobs, X)` through `residualizeProj` with
the true linear weights recovers the covariate-free core observational law `M.core.obsDist`. -/
theorem residualizedLaw_eq_obsDist {m : ℕ} (M : CovariateLinearSCM.{u} m) :
    (M.core.P.map fun ω ↦ (M.Tobs ω, M.Yobs ω, M.X ω)).map
        (residualizeProj M.wT fun j ↦ M.wY j + M.core.β * M.wT j) =
      M.core.obsDist := by
  have hm_obs : Measurable (fun ω ↦ (M.Tobs ω, M.Yobs ω, M.X ω)) :=
    M.measurable_Tobs.prodMk (M.measurable_Yobs.prodMk (measurable_pi_iff.mpr M.meas_X))
  rw [Measure.map_map (measurable_residualizeProj _ _) hm_obs, ConfLinearSCM.obsDist_def]
  have hcomp :
      (residualizeProj M.wT fun j ↦ M.wY j + M.core.β * M.wT j) ∘
        (fun ω ↦ (M.Tobs ω, M.Yobs ω, M.X ω)) =
      fun ω ↦ (M.core.T ω, M.core.Y ω) := by
    ext ω
    · simp only [Function.comp_apply, residualizeProj_apply]
      exact (M.residualize_eq_core ω).1
    · simp only [Function.comp_apply, residualizeProj_apply]
      exact (M.residualize_eq_core ω).2
  rw [hcomp]

private lemma memLp_sum_mul_X {m : ℕ} (M : CovariateLinearSCM.{u} m) (w : Fin m → ℝ) :
    MemLp (fun ω ↦ ∑ j : Fin m, w j * M.X ω j) 2 M.core.P := by
  have hsum : (fun ω ↦ ∑ j : Fin m, w j * M.X ω j) = ∑ j : Fin m, fun ω ↦ w j * M.X ω j := by
    ext ω; simp
  rw [hsum]
  exact memLp_finsetSum' Finset.univ fun j _ ↦ (M.memLp_X j).const_mul (w j)

private lemma integral_X_mul_core_eq_zero {m : ℕ} (M : CovariateLinearSCM.{u} m) (j : Fin m) :
    ∫ ω, M.X ω j * ConfLinearSCM.T M.core ω ∂M.core.P = 0 ∧
      ∫ ω, M.X ω j * ConfLinearSCM.Y M.core ω ∂M.core.P = 0 := by
  obtain ⟨hT, hY⟩ := M.cov_X_core_eq_zero j
  rw [covariance_eq_sub (M.memLp_X j) M.core.memLp_T, M.mean_X j, zero_mul, sub_zero] at hT
  rw [covariance_eq_sub (M.memLp_X j) M.core.memLp_Y, M.mean_X j, zero_mul, sub_zero] at hY
  exact ⟨hT, hY⟩

/-- Under zero-mean covariates `X` independent of `(εu, εt, εy)`, the true residuals
`Tobs - ⟨wT, X⟩` and `Yobs - ⟨wY + β * wT, X⟩` are orthogonal to every coordinate `X j`. -/
theorem integral_X_mul_residual_eq_zero {m : ℕ} (M : CovariateLinearSCM.{u} m) (j : Fin m) :
    ∫ ω, M.X ω j * (M.Tobs ω - ∑ i : Fin m, M.wT i * M.X ω i) ∂M.core.P = 0 ∧
      ∫ ω, M.X ω j *
          (M.Yobs ω - ∑ i : Fin m, (M.wY i + M.core.β * M.wT i) * M.X ω i) ∂M.core.P = 0 := by
  have hres : ∀ ω, M.Tobs ω - ∑ i : Fin m, M.wT i * M.X ω i = ConfLinearSCM.T M.core ω ∧
      M.Yobs ω - ∑ i : Fin m, (M.wY i + M.core.β * M.wT i) * M.X ω i =
        ConfLinearSCM.Y M.core ω := fun ω ↦ M.residualize_eq_core ω
  simp_rw [fun ω ↦ (hres ω).1, fun ω ↦ (hres ω).2]
  exact integral_X_mul_core_eq_zero M j

private lemma eq_of_integral_X_mul_eq_zero {m : ℕ} (M : CovariateLinearSCM.{u} m)
    (hnd : ∀ u : Fin m → ℝ, u ≠ 0 → 0 < ∫ ω, (∑ j : Fin m, u j * M.X ω j) ^ 2 ∂M.core.P)
    {Z : M.core.Ω → ℝ} (hZm : MemLp Z 2 M.core.P)
    (hZX : ∀ j : Fin m, ∫ ω, M.X ω j * Z ω ∂M.core.P = 0)
    {w w' : Fin m → ℝ}
    (hw' : ∀ j : Fin m,
      ∫ ω, M.X ω j * (Z ω + ∑ i : Fin m, (w i - w' i) * M.X ω i) ∂M.core.P = 0) :
    w' = w := by
  let u : Fin m → ℝ := fun i ↦ w i - w' i
  have hUX : ∀ j : Fin m, ∫ ω, M.X ω j * (∑ i : Fin m, u i * M.X ω i) ∂M.core.P = 0 := by
    intro j
    have hsplit : (fun ω ↦ M.X ω j * (Z ω + ∑ i : Fin m, u i * M.X ω i)) =
        fun ω ↦ M.X ω j * Z ω + M.X ω j * (∑ i : Fin m, u i * M.X ω i) := by
      ext ω; ring
    have hj := hw' j
    change ∫ ω, M.X ω j * (Z ω + ∑ i : Fin m, u i * M.X ω i) ∂M.core.P = 0 at hj
    rw [hsplit, integral_add (f := fun ω ↦ M.X ω j * Z ω)
      (g := fun ω ↦ M.X ω j * (∑ i : Fin m, u i * M.X ω i))
      ((M.memLp_X j).integrable_mul hZm)
      ((M.memLp_X j).integrable_mul (memLp_sum_mul_X M u)), hZX j, zero_add] at hj
    exact hj
  have hsq : ∫ ω, (∑ j : Fin m, u j * M.X ω j) ^ 2 ∂M.core.P = 0 := by
    have hsum0 : ∑ j : Fin m, u j * ∫ ω, M.X ω j * (∑ i : Fin m, u i * M.X ω i) ∂M.core.P = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hUX j, mul_zero]
    simp_rw [← integral_const_mul, ← mul_assoc] at hsum0
    have hint_sum : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun ω ↦ (u j * M.X ω j) * ∑ i : Fin m, u i * M.X ω i) M.core.P :=
      fun j _ ↦ ((M.memLp_X j).const_mul (u j)).integrable_mul (memLp_sum_mul_X M u)
    rw [← integral_finsetSum Finset.univ hint_sum] at hsum0
    have heq : (fun ω ↦ ∑ j : Fin m, (u j * M.X ω j) * ∑ i : Fin m, u i * M.X ω i) =
        fun ω ↦ (∑ j : Fin m, u j * M.X ω j) ^ 2 := by
      ext ω
      rw [sq, Finset.sum_mul]
    rwa [heq] at hsum0
  have hu0 : u = 0 := by
    by_contra hne
    exact (hnd u hne).ne' hsq
  ext i
  have hi : w i - w' i = 0 := congr_fun hu0 i
  linarith

/-- If the observed covariates are linearly non-degenerate under `M.core.P`, then `M.wT` and
`fun j ↦ M.wY j + M.core.β * M.wT j` are uniquely determined as the linear projection weights
rendering the residuals orthogonal to every coordinate `M.X · j`. -/
theorem residual_weights_unique {m : ℕ} (M : CovariateLinearSCM.{u} m)
    (hnd : ∀ u : Fin m → ℝ, u ≠ 0 → 0 < ∫ ω, (∑ j : Fin m, u j * M.X ω j) ^ 2 ∂M.core.P)
    {wT' cY' : Fin m → ℝ}
    (hwT' : ∀ j : Fin m,
      ∫ ω, M.X ω j * (M.Tobs ω - ∑ i : Fin m, wT' i * M.X ω i) ∂M.core.P = 0)
    (hcY' : ∀ j : Fin m,
      ∫ ω, M.X ω j * (M.Yobs ω - ∑ i : Fin m, cY' i * M.X ω i) ∂M.core.P = 0) :
    wT' = M.wT ∧ cY' = fun j ↦ M.wY j + M.core.β * M.wT j := by
  have hXT : ∀ j : Fin m, ∫ ω, M.X ω j * ConfLinearSCM.T M.core ω ∂M.core.P = 0 :=
    fun j ↦ (integral_X_mul_core_eq_zero M j).1
  have hXY : ∀ j : Fin m, ∫ ω, M.X ω j * ConfLinearSCM.Y M.core ω ∂M.core.P = 0 :=
    fun j ↦ (integral_X_mul_core_eq_zero M j).2
  constructor
  · refine eq_of_integral_X_mul_eq_zero M hnd M.core.memLp_T hXT (fun j ↦ ?_)
    have heq : (fun ω ↦ M.X ω j *
        (ConfLinearSCM.T M.core ω + ∑ i : Fin m, (M.wT i - wT' i) * M.X ω i)) =
        fun ω ↦ M.X ω j * (M.Tobs ω - ∑ i : Fin m, wT' i * M.X ω i) := by
      ext ω
      have hres := (M.residualize_eq_core ω).1
      have hsub : (∑ i : Fin m, (M.wT i - wT' i) * M.X ω i) =
          (∑ i : Fin m, M.wT i * M.X ω i) - ∑ i : Fin m, wT' i * M.X ω i := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← hres, hsub]
      ring
    rw [heq]
    exact hwT' j
  · refine eq_of_integral_X_mul_eq_zero M hnd M.core.memLp_Y hXY (fun j ↦ ?_)
    have heq : (fun ω ↦ M.X ω j *
        (ConfLinearSCM.Y M.core ω +
          ∑ i : Fin m, ((M.wY i + M.core.β * M.wT i) - cY' i) * M.X ω i)) =
        fun ω ↦ M.X ω j * (M.Yobs ω - ∑ i : Fin m, cY' i * M.X ω i) := by
      ext ω
      have hres := (M.residualize_eq_core ω).2
      have hsub : (∑ i : Fin m, ((M.wY i + M.core.β * M.wT i) - cY' i) * M.X ω i) =
          (∑ i : Fin m, (M.wY i + M.core.β * M.wT i) * M.X ω i) -
            ∑ i : Fin m, cY' i * M.X ω i := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [← hres, hsub]
      ring
    rw [heq]
    exact hcY' j

end CovariateLinearSCM

/-- End-to-end Case 1 identification with observed covariates: applying `algCase1` to the
residualized joint observational laws recovers `M₁.core.β`. -/
theorem covariate_algCase1_eq_beta {m₁ m₂ : ℕ}
    (M₁ : CovariateLinearSCM.{u} m₁) (M₂ : CovariateLinearSCM.{v} m₂)
    (hF : nonInvariantFactors M₁.core M₂.core = {.epsT}) (hβ : M₁.core.β = M₂.core.β) :
    algCase1
        ((M₁.core.P.map fun ω ↦ (M₁.Tobs ω, M₁.Yobs ω, M₁.X ω)).map
          (CovariateLinearSCM.residualizeProj M₁.wT fun j ↦ M₁.wY j + M₁.core.β * M₁.wT j))
        ((M₂.core.P.map fun ω ↦ (M₂.Tobs ω, M₂.Yobs ω, M₂.X ω)).map
          (CovariateLinearSCM.residualizeProj M₂.wT fun j ↦ M₂.wY j + M₂.core.β * M₂.wT j)) =
      M₁.core.β := by
  rw [M₁.residualizedLaw_eq_obsDist, M₂.residualizedLaw_eq_obsDist]
  exact algCase1_eq_beta M₁.core M₂.core hF hβ

/-- End-to-end Case 2 identification with observed covariates: applying `algCase2` to the
residualized joint observational laws recovers `M₁.core.β`. -/
theorem covariate_algCase2_eq_beta {m₁ m₂ : ℕ}
    (M₁ : CovariateLinearSCM.{u} m₁) (M₂ : CovariateLinearSCM.{v} m₂)
    (hF : nonInvariantFactors M₁.core M₂.core = {.epsU}) (hβ : M₁.core.β = M₂.core.β)
    (hng : HasNonGaussianMoment M₁.core.εt M₁.core.P) :
    algCase2
        ((M₁.core.P.map fun ω ↦ (M₁.Tobs ω, M₁.Yobs ω, M₁.X ω)).map
          (CovariateLinearSCM.residualizeProj M₁.wT fun j ↦ M₁.wY j + M₁.core.β * M₁.wT j))
        ((M₂.core.P.map fun ω ↦ (M₂.Tobs ω, M₂.Yobs ω, M₂.X ω)).map
          (CovariateLinearSCM.residualizeProj M₂.wT fun j ↦ M₂.wY j + M₂.core.β * M₂.wT j)) =
      M₁.core.β := by
  rw [M₁.residualizedLaw_eq_obsDist, M₂.residualizedLaw_eq_obsDist]
  exact algCase2_eq_beta M₁.core M₂.core hF hβ hng

/-- End-to-end Case 3 identification with observed covariates: applying `algCase3` to the
residualized joint observational laws recovers `M₁.core.β`. -/
theorem covariate_algCase3_eq_beta {m₁ m₂ : ℕ}
    (M₁ : CovariateLinearSCM.{u} m₁) (M₂ : CovariateLinearSCM.{v} m₂)
    (hF : nonInvariantFactors M₁.core M₂.core = {.gamma}) (hα : M₁.core.α ≠ 0)
    (hβ : M₁.core.β = M₂.core.β) (hng : HasNonGaussianMoment M₁.core.εt M₁.core.P) :
    algCase3
        ((M₁.core.P.map fun ω ↦ (M₁.Tobs ω, M₁.Yobs ω, M₁.X ω)).map
          (CovariateLinearSCM.residualizeProj M₁.wT fun j ↦ M₁.wY j + M₁.core.β * M₁.wT j))
        ((M₂.core.P.map fun ω ↦ (M₂.Tobs ω, M₂.Yobs ω, M₂.X ω)).map
          (CovariateLinearSCM.residualizeProj M₂.wT fun j ↦ M₂.wY j + M₂.core.β * M₂.wT j)) =
      M₁.core.β := by
  rw [M₁.residualizedLaw_eq_obsDist, M₂.residualizedLaw_eq_obsDist]
  exact algCase3_eq_beta M₁.core M₂.core hF hα hβ hng

/-- End-to-end Case 4 identification with observed covariates: applying `algCase4` to the
residualized joint observational laws recovers `M₁.core.β` off the zero locus of
`case4BadPoly`. -/
theorem covariate_algCase4_eq_beta {m₁ m₂ : ℕ}
    (M₁ : CovariateLinearSCM.{u} m₁) (M₂ : CovariateLinearSCM.{v} m₂)
    (hF : nonInvariantFactors M₁.core M₂.core = {.alpha}) (hβ : M₁.core.β = M₂.core.β)
    (hng : HasNonGaussianMoment M₁.core.εu M₁.core.P)
    (hgood :
      let n₀ := minimalNonGaussOrder M₁.core.εu M₁.core.P
      MvPolynomial.eval ![M₁.core.α, M₂.core.α, M₁.core.γ]
        (case4BadPoly (∫ ω, M₁.core.εu ω ^ 2 ∂M₁.core.P) (∫ ω, M₁.core.εt ω ^ 2 ∂M₁.core.P)
          (cumulant M₁.core.εu n₀ M₁.core.P) (cumulant M₁.core.εt n₀ M₁.core.P) n₀) ≠ 0) :
    algCase4
        ((M₁.core.P.map fun ω ↦ (M₁.Tobs ω, M₁.Yobs ω, M₁.X ω)).map
          (CovariateLinearSCM.residualizeProj M₁.wT fun j ↦ M₁.wY j + M₁.core.β * M₁.wT j))
        ((M₂.core.P.map fun ω ↦ (M₂.Tobs ω, M₂.Yobs ω, M₂.X ω)).map
          (CovariateLinearSCM.residualizeProj M₂.wT fun j ↦ M₂.wY j + M₂.core.β * M₂.wT j)) =
      M₁.core.β := by
  rw [M₁.residualizedLaw_eq_obsDist, M₂.residualizedLaw_eq_obsDist]
  exact algCase4_eq_beta M₁.core M₂.core hF hβ hng hgood

end CovariateReduction

end Papers.arxiv_2506_11756
