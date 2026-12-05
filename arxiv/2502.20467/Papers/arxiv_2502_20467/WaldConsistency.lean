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

public import Papers.arxiv_2502_20467.WaldTests

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Fraser Consistency and Stress-Factor Significance Example for Wald Tests

This module completes the formalization of Section 5.1 of González-Calderón, Jaenada, and Pardo
(`arXiv:2502.20467`):

1. **Fraser consistency under fixed alternatives (`m(θ₀) ≠ 0`)**: divergence to `1` of the
   rejection probability for any fixed threshold `C` and chi-squared quantile `χ²_{r, α}`, for both
   WMDPDE (`γ > 0`) and MLE (`γ = 0`) Wald statistics.
2. **Stress-factor subset significance example**: full formalization of testing
   `H₀ : a_l = a_r = b_l = b_r = 0` (`l ≠ r`), including `stressFactorConstraint`, its Fréchet
   derivative `stressFactorJacobianT`, full column rank `4`, and the `chiSquaredMeasure 4` null
   limit and level-`α` calibration.

## Main declarations

* `Papers.arxiv_2502_20467.tendsto_measureReal_gt_wmdpWaldStat_of_ne`,
  `tendsto_measureReal_gt_chiSquaredQuantile_wmdpWaldStat_of_ne`,
  `tendsto_measureReal_gt_mleWaldStat_of_klMinimizer_of_ne`,
  `tendsto_measureReal_gt_mleWaldStat_of_ne`,
  `tendsto_measureReal_gt_chiSquaredQuantile_mleWaldStat_of_ne`.
* `Papers.arxiv_2502_20467.stressFactorConstraint`, `stressFactorJacobianT`,
  `hasFDerivAt_stressFactorConstraint`, `rank_stressFactorJacobianT`,
  `tendstoInDistribution_stressFactorWaldStat`,
  `tendsto_measureReal_gt_chiSquaredQuantile_stressFactorWaldStat`.

## Source correspondence

* Section 5.1: Fraser consistency and the stress-factor subset significance example.

## Formalization Notes

* The paper omits the fixed-alternative condition `m(θ₀) ≠ 0` when stating Fraser consistency;
  under `H₀ : m(θ₀) = 0`, the rejection probability converges to `α < 1`.
* The stress-factor example prints a `2 × 2(J+1)` matrix with swapped `(J+1+r)` and `(J+1+l)`
  columns instead of the full-rank `2(J+1) × 4` transposed Jacobian `stressFactorJacobianT`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Fraser Consistency under Fixed Alternatives -/

section WaldFraserConsistency

/-- **Fraser consistency of the WMDPDE Wald test (`γ > 0`)**: under a fixed alternative
`m θ₀ ≠ 0`, `P(wmdpWaldStat > C) → 1` for every rejection threshold `C : ℝ`. -/
theorem tendsto_measureReal_gt_wmdpWaldStat_of_ne {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ) (hm_ne : m θ₀ ≠ 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω))
    (C : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | C < wmdpWaldStat x τ (K m_idx) γ m M (θ_hat m_idx ω)}) atTop (𝓝 1) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hV_pos : (waldVarianceMatrix x τ w γ M θ₀).PosDef :=
    posDef_transpose_mul_mul (posDef_sandwichCovMatrix x τ hw_nn hτ γ θ₀ hJ_unit) hM_inj
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_wmdpMinimizer x hτ hΘ_compact hθ₀_mem hident hγ
      K hK_pos hKtot hw hθ_mem hθ_min hε
  have hQ_meas (m_idx : ℕ) : Measurable (fun ω ↦ mahalanobisForm
      (waldVarianceMatrix x τ (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ))
        γ M (θ_hat m_idx ω)) (m (θ_hat m_idx ω))) :=
    measurable_mahalanobisForm_comp
      (measurable_waldVarianceMatrix x hτ _ γ hΘ_compact hM_cont (hθ_meas m_idx) (hθ_mem m_idx))
      (measurable_comp_of_continuousOn_compact hΘ_compact hm_cont (hθ_meas m_idx) (hθ_mem m_idx))
  exact tendsto_measureReal_gt_scaled_mahalanobis_of_consistent K hKtot hθ₀_mem hw hθ_mem hθ_cons
    hm_cont hm_ne (continuousWithinAt_waldVarianceMatrix_prod x hτ w γ θ₀ hJ_unit hM_cont hθ₀_mem)
    hV_pos hQ_meas C

/-- **Fraser consistency of the WMDPDE Wald test (`γ > 0`) at the chi-squared quantile**:
under `m θ₀ ≠ 0`, `P(wmdpWaldStat > χ²_{r, α}) → 1`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_wmdpWaldStat_of_ne {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ) (hm_ne : m θ₀ ≠ 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω))
    (α : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        wmdpWaldStat x τ (K m_idx) γ m M (θ_hat m_idx ω)}) atTop (𝓝 1) :=
  tendsto_measureReal_gt_wmdpWaldStat_of_ne x hτ hΘ_compact hθ₀_mem hident hγ hJ_unit
    hm_cont hM_cont hm_ne hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_min _

/-- **Fraser consistency of the repaired MLE Wald test (`γ = 0`)** for `weightedKL` minimizers
under a fixed alternative `m θ₀ ≠ 0`. -/
theorem tendsto_measureReal_gt_mleWaldStat_of_klMinimizer_of_ne {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ) (hm_ne : m θ₀ ≠ 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat m_idx ω))
    (C : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | C < mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)}) atTop (𝓝 1) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_unit : IsUnit (logLogisticJMatrix x τ w 0 θ₀).det := by
    rwa [logLogisticJMatrix_zero_eq_fisher]
  have hF_pos : (logLogisticFisherMatrix x τ w θ₀).PosDef := by
    rw [← logLogisticJMatrix_zero_eq_fisher]
    exact (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ 0 θ₀).mpr hJ_unit
  have hV_pos : (mleWaldVarianceMatrix x τ w M θ₀).PosDef := by
    rw [mleWaldVarianceMatrix_def]
    exact posDef_transpose_mul_mul hF_pos.inv hM_inj
  have hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_hat m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_weightedKLMinimizer x hτ hΘ_compact hθ₀_mem hident
      K hK_pos hKtot hw hθ_mem hθ_min hε
  have hQ_meas (m_idx : ℕ) : Measurable (fun ω ↦ mahalanobisForm
      (mleWaldVarianceMatrix x τ (fun i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ))
        M (θ_hat m_idx ω)) (m (θ_hat m_idx ω))) :=
    measurable_mahalanobisForm_comp
      (measurable_mleWaldVarianceMatrix x hτ _ hΘ_compact hM_cont (hθ_meas m_idx) (hθ_mem m_idx))
      (measurable_comp_of_continuousOn_compact hΘ_compact hm_cont (hθ_meas m_idx) (hθ_mem m_idx))
  exact tendsto_measureReal_gt_scaled_mahalanobis_of_consistent K hKtot hθ₀_mem hw hθ_mem hθ_cons
    hm_cont hm_ne
    (continuousWithinAt_mleWaldVarianceMatrix_prod x hτ w θ₀ hI_unit hM_cont hθ₀_mem)
    hV_pos hQ_meas C

/-- **Fraser consistency of the repaired MLE Wald test (`γ = 0`)** for maximum likelihood
estimators maximizing `Real.log (altLikelihood ...)` under a fixed alternative `m θ₀ ≠ 0`. -/
theorem tendsto_measureReal_gt_mleWaldStat_of_ne {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ) (hm_ne : m θ₀ ≠ 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        Θ (θ_hat m_idx ω))
    (C : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | C < mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)}) atTop (𝓝 1) := by
  classical
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  have hΘ_ne : Θ.Nonempty := ⟨θ₀, hθ₀_mem⟩
  have hex_kl (m_idx : ℕ) :=
    exists_measurable_weightedKLMinimizer x hτ hΘ_compact hΘ_ne (K m_idx)
  let θ_kl : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J :=
    fun m_idx ↦ Classical.choose (hex_kl m_idx)
  have hkl_spec (m_idx : ℕ) := Classical.choose_spec (hex_kl m_idx)
  let θ_hat' : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J := fun m_idx ω ↦
    if ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i then θ_hat m_idx ω else θ_kl m_idx ω
  have hgood_meas (m_idx : ℕ) :
      MeasurableSet {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} := by
    have heq : {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} =
        ⋂ i : Fin I, (fun ω ↦ failureCount (K m_idx) ω i) ⁻¹' Set.Iic (K m_idx i) := by
      ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_failureCount_apply (K m_idx) i) measurableSet_Iic
  have hθ'_meas (m_idx : ℕ) : Measurable (θ_hat' m_idx) :=
    Measurable.ite (hgood_meas m_idx) (hθ_meas m_idx) (hkl_spec m_idx).1
  have hθ'_mem (m_idx : ℕ) (ω : DeviceSample (K m_idx)) : θ_hat' m_idx ω ∈ Θ := by
    dsimp only [θ_hat']
    split_ifs
    · exact hθ_mem m_idx ω
    · exact (hkl_spec m_idx).2.1 ω
  have hθ'_min (m_idx : ℕ) (ω : DeviceSample (K m_idx)) :
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω)) Θ (θ_hat' m_idx ω) := by
    dsimp only [θ_hat']
    split_ifs with hle
    · exact (isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL x τ (K m_idx)
        (failureCount (K m_idx) ω) hτ (hK_pos m_idx) hle (hKtot_pos m_idx) Θ
        (θ_hat m_idx ω)).mp (hθ_max m_idx ω)
    · exact (hkl_spec m_idx).2.2 ω
  have hlim' := tendsto_measureReal_gt_mleWaldStat_of_klMinimizer_of_ne x hτ hΘ_compact hθ₀_mem
    hident hI_unit hm_cont hM_cont hm_ne hM_inj K hK_pos hKtot hw hθ'_meas hθ'_mem hθ'_min C
  refine hlim'.congr fun m_idx ↦ ?_
  refine measureReal_congr ?_
  filter_upwards [ae_failureCount_le p_unit (K m_idx)] with ω hω
  simp only [θ_hat', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)]

/-- **Fraser consistency of the repaired MLE Wald test (`γ = 0`) at the chi-squared quantile**:
under `m θ₀ ≠ 0`, `P(mleWaldStat > χ²_{r, α}) → 1`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_mleWaldStat_of_ne {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_mem : θ₀ ∈ Θ) {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ) (hm_ne : m θ₀ ≠ 0)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        Θ (θ_hat m_idx ω))
    (α : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        mleWaldStat x τ (K m_idx) m M (θ_hat m_idx ω)}) atTop (𝓝 1) :=
  tendsto_measureReal_gt_mleWaldStat_of_ne x hτ hΘ_compact hθ₀_mem hident hI_unit
    hm_cont hM_cont hm_ne hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_max _

end WaldFraserConsistency

/-! ### 2. Stress-Factor Subset Significance Example -/

section StressFactorExample

/-- Smooth constraint map `m(θ) = (a_l, a_r, b_l, b_r)ᵀ` in `EuclideanSpace ℝ (Fin 4)` testing
whether stress factors `l` and `r` have zero effect on both scale and shape. -/
def stressFactorConstraint {J : ℕ} (l r : Fin (J + 1)) (θ : ParamSpace J) :
    EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![aParam θ l, aParam θ r, bParam θ l, bParam θ r]

/-- Unfolding lemma for `stressFactorConstraint`. -/
theorem stressFactorConstraint_def {J : ℕ} (l r : Fin (J + 1)) (θ : ParamSpace J) :
    stressFactorConstraint l r θ = toLp 2 ![aParam θ l, aParam θ r, bParam θ l, bParam θ r] :=
  rfl

/-- Equivalence `stressFactorConstraint l r θ = 0 ↔ a_l = 0 ∧ a_r = 0 ∧ b_l = 0 ∧ b_r = 0`. -/
@[simp]
theorem stressFactorConstraint_eq_zero_iff {J : ℕ} (l r : Fin (J + 1)) (θ : ParamSpace J) :
    stressFactorConstraint l r θ = 0 ↔
      aParam θ l = 0 ∧ aParam θ r = 0 ∧ bParam θ l = 0 ∧ bParam θ r = 0 := by
  simp only [stressFactorConstraint_def, PiLp.ext_iff, PiLp.zero_apply, Fin.forall_fin_succ,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

/-- Transposed Jacobian matrix `M(θ)` of size `2(J + 1) × 4` for `stressFactorConstraint l r`,
repairing the `2 × 2(J + 1)` shape and swapped column indices in the source example. -/
def stressFactorJacobianT {J : ℕ} (l r : Fin (J + 1)) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin 4) ℝ :=
  Matrix.of fun s k ↦ match k with
    | 0 => if s = Sum.inl l then 1 else 0
    | 1 => if s = Sum.inl r then 1 else 0
    | 2 => if s = Sum.inr l then 1 else 0
    | 3 => if s = Sum.inr r then 1 else 0

/-- Unfolding lemma for `stressFactorJacobianT`. -/
theorem stressFactorJacobianT_def {J : ℕ} (l r : Fin (J + 1)) :
    stressFactorJacobianT l r = Matrix.of fun s k ↦ match k with
      | 0 => if s = Sum.inl l then 1 else 0
      | 1 => if s = Sum.inl r then 1 else 0
      | 2 => if s = Sum.inr l then 1 else 0
      | 3 => if s = Sum.inr r then 1 else 0 := rfl

private lemma stressFactorConstraint_eq_lin {J : ℕ} (l r : Fin (J + 1)) :
    stressFactorConstraint l r =
      LinearMap.toContinuousLinearMap (stressFactorJacobianT l r).transpose.toEuclideanLin := by
  ext θ k
  simp only [stressFactorConstraint_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
    stressFactorJacobianT_def, Matrix.of_apply, Fintype.sum_sum_type, aParam_def, bParam_def]
  fin_cases k <;> simp

/-- Exact Fréchet derivative of `stressFactorConstraint l r` everywhere on `ParamSpace J`. -/
theorem hasFDerivAt_stressFactorConstraint {J : ℕ} (l r : Fin (J + 1)) (θ : ParamSpace J) :
    HasFDerivAt (stressFactorConstraint l r)
      (LinearMap.toContinuousLinearMap (stressFactorJacobianT l r).transpose.toEuclideanLin) θ := by
  rw [stressFactorConstraint_eq_lin l r]
  exact ContinuousLinearMap.hasFDerivAt _

/-- Continuity of `stressFactorConstraint l r` on `ParamSpace J`. -/
theorem continuous_stressFactorConstraint {J : ℕ} (l r : Fin (J + 1)) :
    Continuous (stressFactorConstraint l r) := by
  rw [stressFactorConstraint_eq_lin l r]
  exact ContinuousLinearMap.continuous _

/-- Column injectivity of `stressFactorJacobianT l r` whenever `l ≠ r`. -/
theorem mulVec_stressFactorJacobianT_eq_zero {J : ℕ} {l r : Fin (J + 1)} (hlr : l ≠ r)
    (v : Fin 4 → ℝ) (hv : (stressFactorJacobianT l r) *ᵥ v = 0) : v = 0 := by
  have heval (s : Fin (J + 1) ⊕ Fin (J + 1)) :
      ((stressFactorJacobianT l r) *ᵥ v) s = 0 := congrFun hv s
  have h0 : v 0 = 0 := by
    have hs := heval (Sum.inl l)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressFactorJacobianT_def, hlr] using hs
  have h1 : v 1 = 0 := by
    have hs := heval (Sum.inl r)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressFactorJacobianT_def, hlr.symm] using
      hs
  have h2 : v 2 = 0 := by
    have hs := heval (Sum.inr l)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressFactorJacobianT_def, hlr] using hs
  have h3 : v 3 = 0 := by
    have hs := heval (Sum.inr r)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, stressFactorJacobianT_def, hlr.symm] using
      hs
  ext k
  fin_cases k <;> assumption

/-- For `l ≠ r`, the transposed Jacobian `stressFactorJacobianT l r` has full column rank `4`. -/
theorem rank_stressFactorJacobianT {J : ℕ} {l r : Fin (J + 1)} (hlr : l ≠ r) :
    (stressFactorJacobianT l r).rank = 4 := by
  have hinj : Function.Injective (stressFactorJacobianT l r).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact mulVec_stressFactorJacobianT_eq_zero hlr v hv
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 4)), Fintype.card_fin]

/-- **Stress-factor subset significance example (`γ > 0`)**: under `H₀ : a_l = a_r = b_l = b_r = 0`
(`l ≠ r`), `wmdpWaldStat` converges in distribution to `chiSquaredMeasure 4`. -/
theorem tendstoInDistribution_stressFactorWaldStat {I J : ℕ} {l r : Fin (J + 1)} (hlr : l ≠ r)
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ)
    (hm0 : aParam θ₀ l = 0 ∧ aParam θ₀ r = 0 ∧ bParam θ₀ l = 0 ∧ bParam θ₀ r = 0)
    {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω)) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure 4) :=
      isProbabilityMeasure_chiSquaredMeasure (by norm_num)
    TendstoInDistribution (fun m_idx ω ↦ wmdpWaldStat x τ (K m_idx) γ
        (stressFactorConstraint l r) (fun _ ↦ stressFactorJacobianT l r) (θ_hat m_idx ω))
      atTop (id : ℝ → ℝ)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (chiSquaredMeasure 4) := by
  have h := tendstoInDistribution_wmdpWaldStat x hτ hΘ_compact hθ₀_int hident hγ hJ_unit
    ((stressFactorConstraint_eq_zero_iff l r θ₀).mpr hm0)
    (continuous_stressFactorConstraint l r).continuousOn continuousOn_const
    (hasFDerivAt_stressFactorConstraint l r θ₀) (mulVec_stressFactorJacobianT_eq_zero hlr)
    K hK_pos hKtot hw hθ_meas hθ_mem hθ_min
  change WaldChiSqLimit (Fin 4) x τ hτ θ₀ K _
  exact h

/-- **Level-`α` calibration for the stress-factor subset test (`γ > 0`)**: under
`H₀ : a_l = a_r = b_l = b_r = 0`, `P(wmdpWaldStat > χ²_{4, α}) → α`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_stressFactorWaldStat {I J : ℕ}
    {l r : Fin (J + 1)} (hlr : l ≠ r) (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ)
    (hm0 : aParam θ₀ l = 0 ∧ aParam θ₀ r = 0 ∧ bParam θ₀ l = 0 ∧ bParam θ₀ r = 0)
    {w : Fin I → ℝ}
    (hident : ∀ θ ∈ Θ, (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) →
      θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_hat m_idx)) (hθ_mem : ∀ m_idx ω, θ_hat m_idx ω ∈ Θ)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ) Θ (θ_hat m_idx ω))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure 4).quantile (1 - α) <
        wmdpWaldStat x τ (K m_idx) γ (stressFactorConstraint l r)
          (fun _ ↦ stressFactorJacobianT l r) (θ_hat m_idx ω)}) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 4) :=
    isProbabilityMeasure_chiSquaredMeasure (by norm_num)
  exact tendsto_measureReal_gt_chiSquaredQuantile (by norm_num : (0 : ℝ) < 4) hα₀ hα₁
    (tendstoInDistribution_stressFactorWaldStat hlr x hτ hΘ_compact hθ₀_int hm0 hident hγ
      hJ_unit K hK_pos hKtot hw hθ_meas hθ_mem hθ_min)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure 4) (chiSquaredMeasure 4))

end StressFactorExample

end Papers.arxiv_2502_20467

end
