module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20467.ParametricAsymptotics

/-!
# Asymptotic Normality of Log-Logistic WMDPDE and MLE

This module specializes the general parametric asymptotic theory from `ParametricAsymptotics.lean`
and `SamplingConsistency.lean` to the log-logistic accelerated life-test (ALT) model for one-shot
devices in Section 3 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Measurable existence**: `exists_measurable_wmdpMinimizer`,
   `exists_measurable_weightedKLMinimizer`, and `exists_measurable_logLogisticMLE` on any
   compact nonempty parameter set `Θ ⊆ ParamSpace J`.
2. **Consistency and asymptotic normality (Theorem 3, `\label{th:asim_distr}` and
   Corollary 4)**: consistency in probability
   (`tendsto_measureReal_dist_ge_wmdpMinimizer`), asymptotic normality of the WMDPDE to
   `N(0, sandwichCovMatrix x τ w γ θ₀)` for `γ > 0` (`tendstoInDistribution_wmdpMinimizer`),
   and asymptotic normality of the KL minimizer and MLE to
   `N(0, (logLogisticFisherMatrix x τ w θ₀)⁻¹)` (`tendstoInDistribution_weightedKLMinimizer`,
   `tendstoInDistribution_logLogisticMLE`).

## Main declarations

* `Papers.arxiv_2502_20467.continuous_modelFailureGrad`,
  `exists_measurable_wmdpMinimizer`, `exists_measurable_weightedKLMinimizer`,
  `exists_measurable_logLogisticMLE`, `tendsto_measureReal_dist_ge_wmdpMinimizer`,
  `tendstoInDistribution_wmdpMinimizer`, `tendstoInDistribution_weightedKLMinimizer`,
  `tendstoInDistribution_logLogisticMLE`.

## Source correspondence

* Section 3: Theorem 3 and Corollary 4.

## Formalization Notes

* Uses the per-observation normalization `logLogisticFisherMatrix` from `WmdpEstimators.lean` in
  Corollary 4.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20467

/-! ### 3. Specialization to the Log-Logistic ALT Model -/

section LogLogisticAsymptotic

private lemma continuous_finset_prod' {X ι M : Type*} [TopologicalSpace X] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
      simp only [Finset.prod_insert his]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma logLogistic_prob01 {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (θ : ParamSpace J) (i : Fin I) :
    0 < modelFailureProb x τ θ i ∧ modelFailureProb x τ θ i < 1 :=
  ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩

/-- Continuity of `θ ↦ modelFailureGrad x τ θ i` on `ParamSpace J` when `0 < τ i`. -/
theorem continuous_modelFailureGrad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (i : Fin I) :
    Continuous (fun θ : ParamSpace J ↦ modelFailureGrad x τ θ i) := by
  have hF : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt
  have hR : Continuous (fun θ : ParamSpace J ↦ modelSurvivalProb x τ θ i) := by
    simp_rw [modelSurvivalProb_def]
    exact continuous_const.sub hF
  have hα : Continuous (fun θ : ParamSpace J ↦ logLinearAlpha (x i) θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_logLinearAlpha (x i) θ).continuousAt
  have hβ : Continuous (fun θ : ParamSpace J ↦ logLinearBeta (x i) θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_logLinearBeta (x i) θ).continuousAt
  have hlog : Continuous (fun θ : ParamSpace J ↦ Real.log (τ i / logLinearAlpha (x i) θ)) :=
    (continuous_const.div hα fun θ ↦ (logLinearAlpha_pos (x i) θ).ne').log
      fun θ ↦ div_ne_zero (hτ i).ne' (logLinearAlpha_pos (x i) θ).ne'
  have heq : (fun θ : ParamSpace J ↦ modelFailureGrad x τ θ i) =
      fun θ ↦ WithLp.toLp 2 (Sum.elim
        (fun j ↦ -(modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
          logLinearBeta (x i) θ * x i j))
        (fun j ↦ modelFailureProb x τ θ i * modelSurvivalProb x τ θ i *
          Real.log (τ i / logLinearAlpha (x i) θ) * logLinearBeta (x i) θ * x i j)) := by
    ext θ s; rcases s with j | j <;> simp [modelFailureGrad_def, mkParam_def]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
  rcases s with j | j
  · exact (((hF.mul hR).mul hβ).mul continuous_const).neg
  · exact (((((hF.mul hR).mul hlog).mul hβ).mul continuous_const))

private lemma continuous_weightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K n : Fin I → ℕ) (γ : ℝ) :
    Continuous (weightedDPDCore x τ K n γ) := by
  have heq : weightedDPDCore x τ K n γ = paramWeightedDPDCore (modelFailureProb x τ) K n γ := by
    ext θ; rw [weightedDPDCore_def, paramWeightedDPDCore_def]
  rw [heq]
  exact continuous_paramWeightedDPDCore
    (fun i ↦ continuous_iff_continuousAt.mpr fun θ ↦
      (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt)
    (logLogistic_prob01 x hτ) K n γ

private lemma continuous_weightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K n : Fin I → ℕ) :
    Continuous (weightedKL x τ K n) := by
  have heq : weightedKL x τ K n = paramWeightedKL (modelFailureProb x τ) K n := by
    ext θ; rw [weightedKL_def, paramWeightedKL_def]
  rw [heq]
  exact continuous_paramWeightedKL
    (fun i ↦ continuous_iff_continuousAt.mpr fun θ ↦
      (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt)
    (logLogistic_prob01 x hτ) K n

/-- Existence of a measurable global minimizer of `weightedDPDCore x τ K · γ` (and hence of
`weightedDPD x τ K · γ`) on any compact nonempty `Θ ⊆ ParamSpace J`. -/
theorem exists_measurable_wmdpMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) (K : Fin I → ℕ) (γ : ℝ) :
    ∃ θ_hat : DeviceSample K → ParamSpace J,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        (∀ ω, IsMinOn (weightedDPDCore x τ K (failureCount K ω) γ) Θ (θ_hat ω)) ∧
        (∀ ω, IsMinOn (weightedDPD x τ K (failureCount K ω) γ) Θ (θ_hat ω)) := by
  have hp_cont (i : Fin I) : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt
  obtain ⟨θ_hat, hmeas, hmem, hmin⟩ := exists_measurable_dpdMinimizer hp_cont
    (logLogistic_prob01 x hτ) hΘ_compact hΘ_ne K γ
  refine ⟨θ_hat, hmeas, hmem, fun ω ↦ ?_, fun ω ↦ ?_⟩
  · change IsMinOn (paramWeightedDPDCore (modelFailureProb x τ) K (failureCount K ω) γ) Θ
      (θ_hat ω)
    exact hmin ω
  · rw [isMinOn_weightedDPD_iff_isMinOn_weightedDPDCore]
    change IsMinOn (paramWeightedDPDCore (modelFailureProb x τ) K (failureCount K ω) γ) Θ
      (θ_hat ω)
    exact hmin ω

/-- Existence of a measurable global minimizer of `weightedKL x τ K ·` on any compact nonempty
`Θ ⊆ ParamSpace J`. -/
theorem exists_measurable_weightedKLMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) (K : Fin I → ℕ) :
    ∃ θ_hat : DeviceSample K → ParamSpace J,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        ∀ ω, IsMinOn (weightedKL x τ K (failureCount K ω)) Θ (θ_hat ω) := by
  have hp_cont (i : Fin I) : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt
  obtain ⟨θ_hat, hmeas, hmem, hmin⟩ := exists_measurable_klMinimizer hp_cont
    (logLogistic_prob01 x hτ) hΘ_compact hΘ_ne K
  refine ⟨θ_hat, hmeas, hmem, fun ω ↦ ?_⟩
  change IsMinOn (paramWeightedKL (modelFailureProb x τ) K (failureCount K ω)) Θ (θ_hat ω)
  exact hmin ω

/-- Existence of a measurable maximum likelihood estimator maximizing `Real.log (altLikelihood ...)`
on any compact nonempty `Θ ⊆ ParamSpace J`. -/
theorem exists_measurable_logLogisticMLE {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) (K : Fin I → ℕ) :
    ∃ θ_hat : DeviceSample K → ParamSpace J,
      Measurable θ_hat ∧ (∀ ω, θ_hat ω ∈ Θ) ∧
        ∀ ω, IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ K (failureCount K ω) θ)) Θ (θ_hat ω) := by
  have hcont (n : Fin I → ℕ) :
      Continuous (fun θ : ParamSpace J ↦ -Real.log (altLikelihood x τ K n θ)) := by
    have hp_cont (i : Fin I) : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
      continuous_iff_continuousAt.mpr fun θ ↦
        (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt
    have hlik_cont : Continuous (fun θ : ParamSpace J ↦ altLikelihood x τ K n θ) := by
      simp_rw [altLikelihood_def]
      refine continuous_finset_prod' Finset.univ _ fun i _ ↦ ?_
      exact ((hp_cont i).pow _).mul ((continuous_const.sub (hp_cont i)).pow _)
    exact (hlik_cont.log fun θ ↦ (altLikelihood_pos K n θ hτ).ne').neg
  obtain ⟨θ_hat, hmeas, hmem, hmin⟩ :=
    exists_measurable_minimizer_of_continuous hΘ_compact hΘ_ne K
      (fun n θ ↦ -Real.log (altLikelihood x τ K n θ)) hcont
  refine ⟨θ_hat, hmeas, hmem, fun ω θ hθ ↦ ?_⟩
  have hle := hmin ω hθ
  change -Real.log (altLikelihood x τ K (failureCount K ω) (θ_hat ω)) ≤
    -Real.log (altLikelihood x τ K (failureCount K ω) θ) at hle
  change Real.log (altLikelihood x τ K (failureCount K ω) θ) ≤
    Real.log (altLikelihood x τ K (failureCount K ω) (θ_hat ω))
  linarith

/-- Consistency in probability of the log-logistic WMDPDE (`0 < γ`). -/
theorem tendsto_measureReal_dist_ge_wmdpMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (weightedDPDCore x τ (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m)).real
      {ω | ε ≤ dist (θ_hat m ω) θ₀}) atTop (𝓝 0) := by
  have hp_cont (i : Fin I) : Continuous (fun θ : ParamSpace J ↦ modelFailureProb x τ θ i) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasFDerivAt_modelFailureProb x τ (hτ i) θ).continuousAt
  have hmin' (m : ℕ) (ω : DeviceSample (K m)) :
      IsMinOn (paramWeightedDPDCore (modelFailureProb x τ) (K m) (failureCount (K m) ω) γ)
        Θ (θ_hat m ω) := by
    change IsMinOn (weightedDPDCore x τ (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω)
    exact hθ_min m ω
  exact tendsto_measureReal_dist_ge_dpdMinimizer hp_cont (logLogistic_prob01 x hτ) hΘ_compact
    hθ₀_mem hident hγ K hK_pos hKtot hw hθ_mem hmin' hε

/-- **Asymptotic normality of the log-logistic WMDPDE** (`0 < γ`): any measurable sequence of global
minimizers of `weightedDPDCore` (or `weightedDPD`) on compact `Θ` converges in distribution under
`√(totalDevices (K m)) • (θ_hat m ω - θ₀)` to `N(0, sandwichCovMatrix x τ w γ θ₀)`. -/
theorem tendstoInDistribution_wmdpMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (weightedDPDCore x τ (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω)) :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop
      (id : ParamSpace J → ParamSpace J)
      (fun m ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m))
      (multivariateGaussian 0 (sandwichCovMatrix x τ w γ θ₀)) := by
  have hJ' : IsUnit (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) γ).det := by
    rwa [← logLogisticJMatrix_eq_dpdJMatrix]
  have hmin' (m : ℕ) (ω : DeviceSample (K m)) :
      IsMinOn (paramWeightedDPDCore (modelFailureProb x τ) (K m) (failureCount (K m) ω) γ)
        Θ (θ_hat m ω) := by
    change IsMinOn (weightedDPDCore x τ (K m) (failureCount (K m) ω) γ) Θ (θ_hat m ω)
    exact hθ_min m ω
  have hcov_eq : (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) γ)⁻¹ *
      dpdKMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) γ *
      (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) γ)⁻¹ =
      sandwichCovMatrix x τ w γ θ₀ := by
    rw [← logLogisticJMatrix_eq_dpdJMatrix, ← logLogisticKMatrix_eq_dpdKMatrix,
      sandwichCovMatrix_def]
  have hres := tendstoInDistribution_dpdMinimizer (logLogistic_prob01 x hτ)
    (fun θ i ↦ hasFDerivAt_modelFailureProb x τ (hτ i) θ)
    (continuous_modelFailureGrad x hτ) hΘ_compact hθ₀_int hident hγ hJ' K hK_pos hKtot hw
    hθ_meas hθ_mem hmin'
  rwa [hcov_eq] at hres

/-- **Asymptotic normality of the log-logistic KL minimizer (`γ = 0`)**: converges in distribution
to `N(0, (logLogisticFisherMatrix x τ w θ₀)⁻¹)`. -/
theorem tendstoInDistribution_weightedKLMinimizer {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_min : ∀ m ω,
      IsMinOn (weightedKL x τ (K m) (failureCount (K m) ω)) Θ (θ_hat m ω)) :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop
      (id : ParamSpace J → ParamSpace J)
      (fun m ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m))
      (multivariateGaussian 0 (logLogisticFisherMatrix x τ w θ₀)⁻¹) := by
  have hJ' : IsUnit (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) 0).det := by
    rwa [← logLogisticJMatrix_eq_dpdJMatrix, logLogisticJMatrix_zero_eq_fisher]
  have hmin' (m : ℕ) (ω : DeviceSample (K m)) :
      IsMinOn (paramWeightedKL (modelFailureProb x τ) (K m) (failureCount (K m) ω))
        Θ (θ_hat m ω) := by
    change IsMinOn (weightedKL x τ (K m) (failureCount (K m) ω)) Θ (θ_hat m ω)
    exact hθ_min m ω
  have hcov_eq : (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) 0)⁻¹ *
      dpdKMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) 0 *
      (dpdJMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) 0)⁻¹ =
      (logLogisticFisherMatrix x τ w θ₀)⁻¹ := by
    rw [← logLogisticJMatrix_eq_dpdJMatrix, ← logLogisticKMatrix_eq_dpdKMatrix,
      ← sandwichCovMatrix_def, sandwichCovMatrix_zero_eq_inv_fisher x τ w θ₀ hτ hI_unit]
  have hres := tendstoInDistribution_klMinimizer (logLogistic_prob01 x hτ)
    (fun θ i ↦ hasFDerivAt_modelFailureProb x τ (hτ i) θ)
    (continuous_modelFailureGrad x hτ) hΘ_compact hθ₀_int hident hJ' K hK_pos hKtot hw
    hθ_meas hθ_mem hmin'
  rwa [hcov_eq] at hres

/-- **Asymptotic normality of the log-logistic MLE**: any measurable sequence of global maximizers
of `Real.log (altLikelihood ...)` on compact `Θ` converges in distribution to
`N(0, (logLogisticFisherMatrix x τ w θ₀)⁻¹)`. -/
theorem tendstoInDistribution_logLogisticMLE {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_meas : ∀ m, Measurable (θ_hat m)) (hθ_mem : ∀ m ω, θ_hat m ω ∈ Θ)
    (hθ_max : ∀ m ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m) (failureCount (K m) ω) θ))
        Θ (θ_hat m ω)) :
    TendstoInDistribution (fun m ω ↦ √(totalDevices (K m) : ℝ) • (θ_hat m ω - θ₀)) atTop
      (id : ParamSpace J → ParamSpace J)
      (fun m ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m))
      (multivariateGaussian 0 (logLogisticFisherMatrix x τ w θ₀)⁻¹) := by
  classical
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  have hΘ_ne : Θ.Nonempty := ⟨θ₀, interior_subset hθ₀_int⟩
  have hex_kl (m : ℕ) :=
    exists_measurable_weightedKLMinimizer x hτ hΘ_compact hΘ_ne (K m)
  let θ_kl : (m : ℕ) → DeviceSample (K m) → ParamSpace J := fun m ↦ Classical.choose (hex_kl m)
  have hkl_spec (m : ℕ) := Classical.choose_spec (hex_kl m)
  let θ_hat' : (m : ℕ) → DeviceSample (K m) → ParamSpace J := fun m ω ↦
    if ∀ i, failureCount (K m) ω i ≤ K m i then θ_hat m ω else θ_kl m ω
  have hgood_meas (m : ℕ) :
      MeasurableSet {ω : DeviceSample (K m) | ∀ i, failureCount (K m) ω i ≤ K m i} := by
    have heq : {ω : DeviceSample (K m) | ∀ i, failureCount (K m) ω i ≤ K m i} =
        ⋂ i : Fin I, (fun ω ↦ failureCount (K m) ω i) ⁻¹' Set.Iic (K m i) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_failureCount_apply (K m) i) measurableSet_Iic
  have hθ'_meas (m : ℕ) : Measurable (θ_hat' m) :=
    Measurable.ite (hgood_meas m) (hθ_meas m) (hkl_spec m).1
  have hθ'_mem (m : ℕ) (ω : DeviceSample (K m)) : θ_hat' m ω ∈ Θ := by
    dsimp only [θ_hat']
    split_ifs
    · exact hθ_mem m ω
    · exact (hkl_spec m).2.1 ω
  have hθ'_min (m : ℕ) (ω : DeviceSample (K m)) :
      IsMinOn (weightedKL x τ (K m) (failureCount (K m) ω)) Θ (θ_hat' m ω) := by
    dsimp only [θ_hat']
    split_ifs with hle
    · exact (isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL x τ (K m) (failureCount (K m) ω)
        hτ (hK_pos m) hle (hKtot_pos m) Θ (θ_hat m ω)).mp (hθ_max m ω)
    · exact (hkl_spec m).2.2 ω
  have hdist' := tendstoInDistribution_weightedKLMinimizer x hτ hΘ_compact hθ₀_int hident hI_unit
    K hK_pos hKtot hw hθ'_meas hθ'_mem hθ'_min
  refine hdist'.congr (fun m ↦ ?_) EventuallyEq.rfl
  filter_upwards [ae_failureCount_le p_unit (K m)] with ω hω
  simp only [θ_hat', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)]

end LogLogisticAsymptotic

end Papers.arxiv_2502_20467

end
