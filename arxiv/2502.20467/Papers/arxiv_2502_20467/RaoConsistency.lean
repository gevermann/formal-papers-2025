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

public import Papers.arxiv_2502_20467.InfluenceFunctions
public import Papers.arxiv_2502_20467.RaoTests

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Simple-Null Specialization and Fraser Consistency of Rao-Type Score Tests

This module completes the formalization of Section 5.2 of González-Calderón, Jaenada, and Pardo
(`arXiv:2502.20467`) on Rao-type score tests:

1. **Simple null hypothesis remark (`H₀ : θ = θ₀`)**: `simpleNullConstraint`,
   `simpleNullJacobianT`, `restrictedParamSet_simpleNullConstraint` (`Θ₀ = {θ₀}` with no
   numerical optimization required), `raoProjectionQ_one`, exact simplification
   `wmdpRaoStat_simpleNull`, unconditional null `chiSquaredMeasure (2 * (J + 1))` convergence
   `tendstoInDistribution_simpleNull_wmdpRaoStat`, and level-`α` calibration.
2. **Fraser consistency under fixed alternatives**: general pseudo-true composite-null Rao test
   consistency (`tendsto_measureReal_gt_wmdpRaoStat_of_pseudoTrue`,
   `tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_pseudoTrue`), misspecified RWMDPDE
   consistency to a unique pseudo-true restricted minimizer
   (`tendsto_measureReal_dist_ge_rwmdpMinimizer_misspecified`) with composite-null power limit
   (`tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_uniqueMin`), and unconditional
   simple-null consistency (`tendsto_measureReal_gt_chiSquaredQuantile_simpleNull_wmdpRaoStat`).

## Main declarations

* `Papers.arxiv_2502_20467.simpleNullConstraint`, `simpleNullJacobianT`,
  `hasFDerivAt_simpleNullConstraint`, `restrictedParamSet_simpleNullConstraint`,
  `raoProjectionQ_one`, `wmdpRaoStat_simpleNull`,
  `tendstoInDistribution_simpleNull_wmdpRaoStat`,
  `tendsto_measureReal_gt_chiSquaredQuantile_simpleNull_null`.
* `Papers.arxiv_2502_20467.tendsto_measureReal_gt_wmdpRaoStat_of_pseudoTrue`,
  `tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_pseudoTrue`,
  `tendsto_measureReal_dist_ge_rwmdpMinimizer_misspecified`,
  `tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_uniqueMin`,
  `tendsto_measureReal_gt_chiSquaredQuantile_simpleNull_wmdpRaoStat`.

## Source correspondence

* Section 5.2: Simple-null remark following Definition `\label{def:Rao}`, and Fraser consistency
  following Theorem `\label{distrRao}`.

## Formalization Notes

* When stating consistency of the Rao test (`lim_{K → ∞} P(R_K(θ̃_γ) > χ²_{r, α}) = 1`), the
  source omits the fixed-alternative condition that the projected population score at the
  pseudo-true restricted parameter is nonzero; under `H₀ : m(θ₀) = 0`, the rejection probability
  converges to `α < 1`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Simple Null Hypothesis Specialization (`H₀ : θ = θ₀`) -/

section SimpleNullRao

/-- Smooth affine constraint `m(θ) = θ - θ₀` representing the simple null hypothesis `θ = θ₀`. -/
def simpleNullConstraint {J : ℕ} (θ₀ θ : ParamSpace J) : ParamSpace J :=
  θ - θ₀

/-- Unfolding lemma for `simpleNullConstraint`. -/
theorem simpleNullConstraint_def {J : ℕ} (θ₀ θ : ParamSpace J) :
    simpleNullConstraint θ₀ θ = θ - θ₀ := rfl

@[simp, grind =]
theorem simpleNullConstraint_apply {J : ℕ} (θ₀ θ : ParamSpace J)
    (s : Fin (J + 1) ⊕ Fin (J + 1)) :
    simpleNullConstraint θ₀ θ s = θ s - θ₀ s := rfl

@[simp, grind =]
theorem simpleNullConstraint_eq_zero_iff {J : ℕ} (θ₀ θ : ParamSpace J) :
    simpleNullConstraint θ₀ θ = 0 ↔ θ = θ₀ :=
  sub_eq_zero

/-- Constant identity transposed Jacobian `M(θ) = 1` of `simpleNullConstraint θ₀`. -/
def simpleNullJacobianT {J : ℕ} (_θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  1

/-- Unfolding lemma for `simpleNullJacobianT`. -/
theorem simpleNullJacobianT_def {J : ℕ} (θ : ParamSpace J) :
    simpleNullJacobianT θ = 1 := rfl

@[simp, grind =]
theorem simpleNullJacobianT_eq_one {J : ℕ} (θ : ParamSpace J) :
    simpleNullJacobianT θ = 1 := rfl

/-- Exact Fréchet derivative of `simpleNullConstraint θ₀` everywhere on `ParamSpace J`. -/
theorem hasFDerivAt_simpleNullConstraint {J : ℕ} (θ₀ θ : ParamSpace J) :
    HasFDerivAt (simpleNullConstraint θ₀)
      (LinearMap.toContinuousLinearMap (simpleNullJacobianT θ).transpose.toEuclideanLin) θ := by
  refine ((hasFDerivAt_id θ).sub_const θ₀).congr_fderiv ?_
  ext v s
  simp

/-- When `θ₀ ∈ Θ`, the restricted parameter space under `simpleNullConstraint θ₀` collapses to
the singleton `{θ₀}`, eliminating numerical estimation under the null. -/
theorem restrictedParamSet_simpleNullConstraint {J : ℕ} {Θ : Set (ParamSpace J)}
    {θ₀ : ParamSpace J} (hθ₀ : θ₀ ∈ Θ) :
    restrictedParamSet Θ (simpleNullConstraint θ₀) = {θ₀} := by
  ext θ
  simp only [mem_restrictedParamSet_iff, simpleNullConstraint_eq_zero_iff, Set.mem_singleton_iff,
    and_iff_right_iff_imp]
  rintro rfl
  exact hθ₀

/-- For the identity Jacobian `M = 1` and nonsingular `J₀`, the oblique projection matrix
`raoProjectionQ J₀ 1` equals the identity matrix `1`. -/
theorem raoProjectionQ_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {J₀ : Matrix κ κ ℝ} (hJ : IsUnit J₀.det) :
    raoProjectionQ J₀ (1 : Matrix κ κ ℝ) = 1 := by
  rw [raoProjectionQ_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.nonsing_inv_nonsing_inv J₀ hJ, Matrix.nonsing_inv_mul J₀ hJ]

/-- Under `M = simpleNullJacobianT` and nonsingular `J_γ(θ₀)`, `raoVarianceMatrix` reduces to
`logLogisticKMatrix`. -/
theorem raoVarianceMatrix_simpleNull {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J)
    (hJ : IsUnit (logLogisticJMatrix x τ w γ θ₀).det) :
    raoVarianceMatrix x τ w γ simpleNullJacobianT θ₀ = logLogisticKMatrix x τ w γ θ₀ := by
  rw [raoVarianceMatrix_def, simpleNullJacobianT_eq_one, raoProjectionQ_one hJ,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Exact closed-form simplification of `wmdpRaoStat` for a simple null hypothesis `θ = θ₀` when
`J_γ(θ₀)` has unit determinant: no numerical optimization is needed and the statistic reduces to
the direct score quadratic form against `K_γ(θ₀)⁻¹`. -/
theorem wmdpRaoStat_simpleNull {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J)
    (hJ : IsUnit (logLogisticJMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ₀).det) :
    wmdpRaoStat x τ K n γ simpleNullJacobianT θ₀ =
      (totalDevices K : ℝ) *
        mahalanobisForm
          (logLogisticKMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ₀)
          (normalizedScoreVec x τ K n γ θ₀) := by
  rw [wmdpRaoStat_def, raoVarianceMatrix_simpleNull x τ _ γ θ₀ hJ, simpleNullJacobianT_eq_one,
    raoProjectionQ_one hJ, Matrix.transpose_one, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Unconditional null chi-squared limit for the simple-null Rao test (`θ = θ₀`): without any
compactness or identifiability assumption, `wmdpRaoStat x τ (K m) (failureCount (K m) ω) γ
simpleNullJacobianT θ₀` converges in distribution under `θ₀` to `chiSquaredMeasure (2 * (J + 1))`.
-/
theorem tendstoInDistribution_simpleNull_wmdpRaoStat {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (θ₀ : ParamSpace J) {w : Fin I → ℝ} (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i))) :
    let _ : IsProbabilityMeasure (chiSquaredMeasure (2 * (J + 1))) :=
      isProbabilityMeasure_chiSquaredMeasure (by positivity)
    TendstoInDistribution
      (fun m_idx ω ↦
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ simpleNullJacobianT θ₀)
      atTop (id : ℝ → ℝ)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (chiSquaredMeasure (2 * (J + 1))) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (2 * (J + 1))) :=
    isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let w_m : ℕ → Fin I → ℝ := fun m_idx i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)
  let K₀ := logLogisticKMatrix x τ w γ θ₀
  have hJ₀_pos : (logLogisticJMatrix x τ w γ θ₀).PosDef :=
    (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ₀).mpr hJ_unit
  have hK₀_pos : K₀.PosDef :=
    (posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix x τ hw_nn hτ γ θ₀).mpr hJ₀_pos
  have hJ_ev : ∀ᶠ m_idx in atTop, IsUnit (logLogisticJMatrix x τ (w_m m_idx) γ θ₀).det := by
    have hcont : Continuous (fun w' : Fin I → ℝ ↦ (logLogisticJMatrix x τ w' γ θ₀).det) :=
      ((continuous_logLogisticJMatrix x hτ γ).comp
        (continuous_id.prodMk continuous_const)).matrix_det
    have hopen : IsOpen {w' : Fin I → ℝ | IsUnit (logLogisticJMatrix x τ w' γ θ₀).det} := by
      simp_rw [isUnit_iff_ne_zero]
      exact isClosed_singleton.isOpen_compl.preimage hcont
    exact (tendsto_pi_nhds.mpr hw).eventually (hopen.mem_nhds hJ_unit)
  let S₀ := fun m_idx (ω : DeviceSample (K m_idx)) ↦
    √(totalDevices (K m_idx) : ℝ) •
      normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀
  have hS₀ := tendstoInDistribution_normalizedScoreVec x hτ γ θ₀ K hK_pos hKtot hw
  let Δ_m : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J := fun m_idx ω ↦
    toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ θ₀)
      (simpleNullJacobianT θ₀)).transpose *ᵥ (S₀ m_idx ω).ofLp)
  have hΔ_meas (m_idx : ℕ) : AEMeasurable (Δ_m m_idx) (P m_idx) := by
    let L_m : ParamSpace J →L[ℝ] ParamSpace J := Matrix.toEuclideanCLM (𝕜 := ℝ)
      (raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ θ₀) (simpleNullJacobianT θ₀)).transpose
    have heq : Δ_m m_idx = fun ω ↦ L_m (S₀ m_idx ω) := rfl
    rw [heq]
    exact L_m.measurable.comp_aemeasurable (hS₀.forall_aemeasurable m_idx)
  have hΔ : TendstoInDistribution Δ_m atTop (id : ParamSpace J → ParamSpace J) P
      (multivariateGaussian 0 K₀) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hS₀ hΔ_meas fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' (hJ_ev.mono fun m_idx hm ↦ ?_)
    dsimp only
    have hemp : {ω : DeviceSample (K m_idx) | ε ≤ dist (Δ_m m_idx ω) (S₀ m_idx ω)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω (hω : ε ≤ dist (Δ_m m_idx ω) (S₀ m_idx ω)) ↦ ?_
      have heq : Δ_m m_idx ω = S₀ m_idx ω := by
        dsimp only [Δ_m]
        rw [simpleNullJacobianT_eq_one, raoProjectionQ_one hm, Matrix.transpose_one,
          Matrix.one_mulVec, WithLp.toLp_ofLp]
      exact not_le_of_gt (by simpa [heq] using hε) hω
    rw [hemp, measureReal_empty]
  let I_hat : (m_idx : ℕ) → DeviceSample (K m_idx) →
      Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
    fun m_idx _ ↦ raoVarianceMatrix x τ (w_m m_idx) γ simpleNullJacobianT θ₀
  have hI_conv (a b : Fin (J + 1) ⊕ Fin (J + 1)) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m_idx ↦ (P m_idx).real {ω | ε ≤ |I_hat m_idx ω a b - K₀ a b|})
        atTop (𝓝 0) := by
    have hK_lim : Tendsto (fun m_idx ↦ logLogisticKMatrix x τ (w_m m_idx) γ θ₀ a b)
        atTop (𝓝 (K₀ a b)) := by
      have hc : Continuous (fun w' : Fin I → ℝ ↦ logLogisticKMatrix x τ w' γ θ₀ a b) :=
        ((continuous_logLogisticKMatrix x hτ γ).comp
          (continuous_id.prodMk continuous_const)).matrix_elem a b
      exact hc.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hw)
    have hclose := (Metric.tendsto_nhds.mp hK_lim ε hε).and hJ_ev
    refine tendsto_const_nhds.congr' (hclose.mono fun m_idx ⟨hdist, hm⟩ ↦ ?_)
    dsimp only
    have hemp : {ω : DeviceSample (K m_idx) | ε ≤ |I_hat m_idx ω a b - K₀ a b|} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω₀ (hge : ε ≤ |I_hat m_idx ω₀ a b - K₀ a b|) ↦
        not_le_of_gt ?_ hge
      simpa only [I_hat, raoVarianceMatrix_simpleNull x τ (w_m m_idx) γ θ₀ hm, Real.dist_eq]
        using hdist
    rw [hemp, measureReal_empty]
  have hcard : (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) = 2 * ((J : ℝ) + 1) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hW : HasLaw (id : ℝ → ℝ)
      (chiSquaredMeasure (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1))))
      (chiSquaredMeasure (2 * (J + 1))) := by
    rw [hcard]
    exact HasLaw.id
  have hrao := tendstoInDistribution_raoScoreStat_chiSquared hK₀_pos hΔ
    (HasLaw.id : HasLaw (id : ParamSpace J → ParamSpace J)
      (multivariateGaussian 0 K₀) (multivariateGaussian 0 K₀))
    (I_hat := I_hat) (fun _ _ _ ↦ aemeasurable_const) hI_conv hW
  refine hrao.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [raoScoreStat_eq_mahalanobisForm, wmdpRaoStat_def]
  have hsmul : Δ_m m_idx ω = √(totalDevices (K m_idx) : ℝ) • toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ θ₀)
        (simpleNullJacobianT θ₀)).transpose *ᵥ
        (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀).ofLp) := by
    ext s; simp [Δ_m, S₀, Matrix.mulVec_smul]
  rw [hsmul, mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Asymptotic level-`α` calibration for the simple-null Rao test (`0 < α < 1`) under `θ₀`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_simpleNull_null {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (θ₀ : ParamSpace J) {w : Fin I → ℝ} (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (2 * (J + 1))).quantile (1 - α) <
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ simpleNullJacobianT θ₀})
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (2 * (J + 1))) :=
    isProbabilityMeasure_chiSquaredMeasure (by positivity)
  have hk : (0 : ℝ) < 2 * ((J : ℝ) + 1) := by positivity
  exact tendsto_measureReal_gt_chiSquaredQuantile hk hα₀ hα₁
    (tendstoInDistribution_simpleNull_wmdpRaoStat x hτ θ₀ γ hJ_unit K hK_pos hKtot hw)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (2 * (J + 1)))
      (chiSquaredMeasure (2 * (J + 1))))

end SimpleNullRao

/-! ### 2. Fraser Consistency of Rao-Type Tests under Fixed Alternatives -/

section RaoFraserConsistency

private lemma tendsto_measureReal_projScore_sub_ge {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₁ θ_star : ParamSpace J} (hθ_star_mem : θ_star ∈ Θ)
    {w : Fin I → ℝ} (γ : ℝ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ_star).det)
    (hMJM_unit : IsUnit ((M θ_star).transpose * (logLogisticJMatrix x τ w γ θ_star)⁻¹ *
      M θ_star).det)
    (hM_cont : ContinuousOn M Θ)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_tilde m_idx ω) θ_star}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    let w_m : ℕ → Fin I → ℝ := fun m_idx i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)
    let v₀ : EuclideanSpace ℝ ρ := toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp)
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (toLp 2 ((raoProjectionQ
          (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
          (M (θ_tilde m_idx ω))).transpose *ᵥ
          (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
            (θ_tilde m_idx ω)).ofLp)) v₀}) atTop (𝓝 0) := by
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
      (modelFailureProb_lt_one θ₁ (hτ i)).le⟩
  let P₁ : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let w_m : ℕ → Fin I → ℝ := fun m_idx i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)
  let z₀ : Fin I → ℝ := fun i ↦ w i * modelFailureProb x τ θ₁ i
  let S_dom : Set ((Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J) :=
    Set.univ ×ˢ (Set.univ ×ˢ Θ)
  let scoreFn : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J → ParamSpace J := fun q ↦
    ∑ i : Fin I, ((q.1 i * modelFailureProb x τ q.2.2 i - q.2.1 i) *
      ((modelFailureProb x τ q.2.2 i) ^ (γ - 1) +
        (modelSurvivalProb x τ q.2.2 i) ^ (γ - 1))) • modelFailureGrad x τ q.2.2 i
  let Φ : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J → EuclideanSpace ℝ ρ := fun q ↦
    toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ q.1 γ q.2.2) (M q.2.2)).transpose *ᵥ
      (scoreFn q).ofLp)
  have hscore_cont : Continuous scoreFn := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hθ_c : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦ q.2.2) :=
      continuous_snd.comp continuous_snd
    have hF : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦
        modelFailureProb x τ q.2.2 i) := (continuous_modelFailureProb x hτ i).comp hθ_c
    have hR : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦
        modelSurvivalProb x τ q.2.2 i) := by
      simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
    have hFg : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦
        (modelFailureProb x τ q.2.2 i) ^ (γ - 1)) :=
      hF.rpow_const fun q ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) q.2.2 (hτ i)).ne'
    have hRg : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦
        (modelSurvivalProb x τ q.2.2 i) ^ (γ - 1)) :=
      hR.rpow_const fun q ↦ Or.inl (modelSurvivalProb_pos (x := x) (τ := τ) q.2.2 (hτ i)).ne'
    have hw_i : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦ q.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hz_i : Continuous (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦ q.2.1 i) :=
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)
    exact (((hw_i.mul hF).sub hz_i).mul (hFg.add hRg)).smul
      ((continuous_modelFailureGrad x hτ i).comp hθ_c)
  have hQT_within : ContinuousWithinAt
      (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦
        (raoProjectionQ (logLogisticJMatrix x τ q.1 γ q.2.2) (M q.2.2)).transpose)
      S_dom (w, (z₀, θ_star)) := by
    have hproj : ContinuousWithinAt
        (fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦ (q.1, q.2.2))
        S_dom (w, (z₀, θ_star)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousWithinAt
    have hQ := ContinuousWithinAt.comp
      (f := fun q : (Fin I → ℝ) × (Fin I → ℝ) × ParamSpace J ↦ (q.1, q.2.2))
      (g := fun p : (Fin I → ℝ) × ParamSpace J ↦
        raoProjectionQ (logLogisticJMatrix x τ p.1 γ p.2) (M p.2))
      (x := (w, (z₀, θ_star)))
      (continuousWithinAt_raoProjectionQ_prod x hτ w γ θ_star hJ_unit hMJM_unit hM_cont
        hθ_star_mem)
      hproj fun _ hq ↦ ⟨Set.mem_univ _, hq.2.2⟩
    exact continuous_matrix_transpose.continuousAt.comp_continuousWithinAt hQ
  have hΦ_within : ContinuousWithinAt Φ S_dom (w, (z₀, θ_star)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : ρ ↦ ℝ)).continuousAt.comp_continuousWithinAt ?_
    rw [continuousWithinAt_pi]; intro j
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum Finset.univ fun s _ ↦ ?_
    have h1 := (continuous_id.matrix_elem j s).continuousAt.comp_continuousWithinAt hQT_within
    have h2 := ((PiLp.continuous_apply 2 _ s).comp hscore_cont).continuousWithinAt
      (s := S_dom) (x := (w, (z₀, θ_star)))
    exact h1.mul h2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hΦ_within ε hε
  have hw_ev : ∀ᶠ m_idx in atTop, dist (w_m m_idx) w < δ :=
    (tendsto_pi_nhds.mpr hw).eventually (Metric.ball_mem_nhds w hδ_pos)
  let z_m : (m_idx : ℕ) → DeviceSample (K m_idx) → Fin I → ℝ := fun m_idx ω i ↦
    (failureCount (K m_idx) ω i : ℝ) / (totalDevices (K m_idx) : ℝ)
  have hdom : Tendsto (fun m_idx ↦ (P₁ m_idx).real {ω | δ ≤ dist (θ_tilde m_idx ω) θ_star} +
      ∑ i : Fin I, (P₁ m_idx).real {ω | δ ≤ |z_m m_idx ω i - z₀ i|}) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = 0 + ∑ _i : Fin I, 0 := by simp
    rw [hzero]
    refine (hθ_cons δ hδ_pos).add (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
    exact tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge p_unit K w i hK_pos
      hKtot (hw i) hδ_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hdom
  filter_upwards [hw_ev] with m_idx hm_w
  have hN_ne : (totalDevices (K m_idx) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m_idx)).ne'
  have hΦ_emp (ω : DeviceSample (K m_idx)) :
      Φ (w_m m_idx, (z_m m_idx ω, θ_tilde m_idx ω)) =
        toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
          (M (θ_tilde m_idx ω))).transpose *ᵥ
          (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
            (θ_tilde m_idx ω)).ofLp) := by
    dsimp only [Φ, scoreFn]
    congr 2
    rw [normalizedScoreVec_def, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ, Finset.smul_sum]
    refine congrArg WithLp.ofLp (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [smul_smul]
    congr 1
    dsimp only [w_m, z_m]
    field_simp [hN_ne]
  have hΦ_lim : Φ (w, (z₀, θ_star)) =
      toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp) := by
    dsimp only [Φ, scoreFn, z₀]
    congr 2
    rw [logLogisticPopScoreVec_def]
    refine congrArg WithLp.ofLp (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    change (w i * modelFailureProb x τ θ_star i - w i * modelFailureProb x τ θ₁ i) * _ =
      w i * (modelFailureProb x τ θ_star i - modelFailureProb x τ θ₁ i) * _
    ring
  have hsub : {ω : DeviceSample (K m_idx) |
      ε ≤ dist (Φ (w_m m_idx, (z_m m_idx ω, θ_tilde m_idx ω))) (Φ (w, (z₀, θ_star)))} ⊆
      {ω | δ ≤ dist (θ_tilde m_idx ω) θ_star} ∪
        ⋃ i : Fin I, {ω | δ ≤ |z_m m_idx ω i - z₀ i|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hnot
    have hz_dist : dist (z_m m_idx ω) z₀ < δ :=
      (dist_pi_lt_iff hδ_pos).mpr fun i ↦ by simpa only [Real.dist_eq] using hnot.2 i
    have hprod_dist : dist (w_m m_idx, (z_m m_idx ω, θ_tilde m_idx ω)) (w, (z₀, θ_star)) < δ :=
      max_lt hm_w (max_lt hz_dist hnot.1)
    have hmem : (w_m m_idx, (z_m m_idx ω, θ_tilde m_idx ω)) ∈ S_dom :=
      ⟨Set.mem_univ _, Set.mem_univ _, hθ_mem m_idx ω⟩
    exact not_le_of_gt (hδ hmem hprod_dist) hω
  have hset_eq : {ω : DeviceSample (K m_idx) | ε ≤ dist (toLp 2 ((raoProjectionQ
      (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
      (M (θ_tilde m_idx ω))).transpose *ᵥ
      (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
        (θ_tilde m_idx ω)).ofLp))
      (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp))} =
      {ω | ε ≤ dist (Φ (w_m m_idx, (z_m m_idx ω, θ_tilde m_idx ω))) (Φ (w, (z₀, θ_star)))} := by
    ext ω; simp only [Set.mem_ofPred_eq, hΦ_emp ω, hΦ_lim]
  change (P₁ m_idx).real _ ≤ _
  rw [hset_eq]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))

/-- General composite-null Fraser consistency of the Rao-type score test (`γ : ℝ`): under a fixed
true parameter `θ₁`, if `θ_tilde m` converges in `P_{θ₁}`-probability to a pseudo-true parameter
`θ_star ∈ Θ` with nonsingular `J_γ(θ_star)`, full-column-rank `M(θ_star)`, and nonzero projected
population score `Q_γ(θ_star)ᵀ Φ_γ(θ_star, F(θ₁)) ≠ 0`, then `P_{θ₁}(wmdpRaoStat > C) → 1` for
every threshold `C : ℝ`. -/
theorem tendsto_measureReal_gt_wmdpRaoStat_of_pseudoTrue {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₁ θ_star : ParamSpace J} (hθ_star_mem : θ_star ∈ Θ) {w : Fin I → ℝ} (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ_star).det)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ_star) *ᵥ v = 0 → v = 0)
    (hscore_ne : toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp) ≠ 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_tilde m_idx)) (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_tilde m_idx ω) θ_star}) atTop (𝓝 0))
    (C : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | C < wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)})
      atTop (𝓝 1) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_pos : (logLogisticJMatrix x τ w γ θ_star).PosDef :=
    (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ_star).mpr hJ_unit
  have hK_pos_def : (logLogisticKMatrix x τ w γ θ_star).PosDef :=
    (posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix x τ hw_nn hτ γ θ_star).mpr hJ_pos
  have hMJM_unit : IsUnit ((M θ_star).transpose *
      (logLogisticJMatrix x τ w γ θ_star)⁻¹ * M θ_star).det :=
    isUnit_iff_ne_zero.mpr (posDef_transpose_mul_inv_mul hJ_pos hM_inj).det_pos.ne'
  have hV_pos : (raoVarianceMatrix x τ w γ M θ_star).PosDef := by
    rw [raoVarianceMatrix_def]
    exact posDef_transpose_raoProjectionQ_mul_mul hK_pos_def hMJM_unit
  let w_m : ℕ → Fin I → ℝ := fun m_idx i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)
  have hV_conv (j k : ρ) (ε : ℝ) (hε : 0 < ε) :=
    tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod K hw hθ_mem hθ_cons
      (continuousWithinAt_raoVarianceMatrix_prod x hτ w γ θ_star hJ_unit hMJM_unit hM_cont
        hθ_star_mem) j k hε
  have hv_conv (ε : ℝ) (hε : 0 < ε) :=
    tendsto_measureReal_projScore_sub_ge x hτ hθ_star_mem γ hJ_unit hMJM_unit hM_cont
      K hK_pos hKtot hw hθ_mem hθ_cons hε
  have hQ_meas (m_idx : ℕ) : Measurable (fun ω : DeviceSample (K m_idx) ↦
      mahalanobisForm (raoVarianceMatrix x τ (w_m m_idx) γ M (θ_tilde m_idx ω))
        (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
          (M (θ_tilde m_idx ω))).transpose *ᵥ
          (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
            (θ_tilde m_idx ω)).ofLp))) := by
    have hV_m := measurable_raoVarianceMatrix x hτ (w_m m_idx) γ hΘ_compact hM_cont
      (hθ_meas m_idx) (hθ_mem m_idx)
    have hQT_m := measurable_matrix_transpose
      (measurable_raoProjectionQ_comp x hτ (w_m m_idx) γ hΘ_compact hM_cont
        (hθ_meas m_idx) (hθ_mem m_idx))
    have hU_m := measurable_normalizedScoreVec x hτ (K m_idx) γ (hθ_meas m_idx)
    have hv_m : Measurable fun ω : DeviceSample (K m_idx) ↦
        (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
          (M (θ_tilde m_idx ω))).transpose *ᵥ
          (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
            (θ_tilde m_idx ω)).ofLp) : EuclideanSpace ℝ ρ) := by
      refine (PiLp.continuous_toLp 2 (fun _ : ρ ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun s _ ↦
        (measurable_matrix_elem hQT_m j s).mul
          ((PiLp.continuous_apply 2 _ s).measurable.comp hU_m)
    exact measurable_mahalanobisForm_comp hV_m hv_m
  simpa only [wmdpRaoStat_def] using
    tendsto_measureReal_gt_scaled_mahalanobis_of_tendsto_prob hKtot hV_pos hV_conv hscore_ne
      hv_conv hQ_meas C

/-- Composite-null Fraser consistency of `wmdpRaoStat` at the `chiSquaredMeasure (Fintype.card ρ)`
upper-`α` quantile for estimators converging in probability to a pseudo-true parameter `θ_star`. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_pseudoTrue {I J : ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {θ₁ θ_star : ParamSpace J} (hθ_star_mem : θ_star ∈ Θ) {w : Fin I → ℝ} (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ_star).det)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ_star) *ᵥ v = 0 → v = 0)
    (hscore_ne : toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp) ≠ 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_tilde m_idx)) (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ Θ)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_tilde m_idx ω) θ_star}) atTop (𝓝 0))
    (α : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)})
      atTop (𝓝 1) :=
  tendsto_measureReal_gt_wmdpRaoStat_of_pseudoTrue x hτ hΘ_compact hθ_star_mem γ hJ_unit hM_cont
    hM_inj hscore_ne K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons _

/-- Consistency in probability under a misspecified alternative `θ₁` (`0 < γ`): if `θ_star`
uniquely minimizes `popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁))` over
`restrictedParamSet Θ m`, then every sequence of global minimizers of `weightedDPDCore` on
`restrictedParamSet Θ m` converges in `P_{θ₁}`-probability to `θ_star`. -/
theorem tendsto_measureReal_dist_ge_rwmdpMinimizer_misspecified {I J : ℕ} {ρ : Type*}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {θ₁ θ_star : ParamSpace J} (hθ_star : θ_star ∈ restrictedParamSet Θ m) {w : Fin I → ℝ}
    {γ : ℝ} (hγ : 0 < γ)
    (huniq : ∀ θ ∈ restrictedParamSet Θ m, θ ≠ θ_star →
      popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star <
        popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ_star}) atTop (𝓝 0) := by
  let Θ₀ := restrictedParamSet Θ m
  have hΘ₀_compact : IsCompact Θ₀ := isCompact_restrictedParamSet hΘ_compact hm_cont
  have : CompactSpace ↥Θ₀ := isCompact_iff_compactSpace.mp hΘ₀_compact
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
      (modelFailureProb_lt_one θ₁ (hτ i)).le⟩
  let P₁ : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let θ_star_sub : ↥Θ₀ := ⟨θ_star, hθ_star⟩
  let θ_tilde_sub : (m_idx : ℕ) → DeviceSample (K m_idx) → ↥Θ₀ :=
    fun m_idx ω ↦ ⟨θ_tilde m_idx ω, hθ_mem m_idx ω⟩
  let M_obj : ↥Θ₀ → ℝ := fun θ ↦
    -popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ.1
  have hM_cont : Continuous M_obj := by
    refine Continuous.neg ?_
    have heq : (fun θ : ↥Θ₀ ↦ popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ.1) =
        fun θ ↦ ∑ i : Fin I, w i *
          dpdBernoulliCore γ (modelFailureProb x τ θ₁ i) (modelFailureProb x τ θ.1 i) := by
      ext θ; rw [popWeightedDPDCore_def]
    rw [heq]; simp_rw [dpdBernoulliCore_def]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hp_sub : Continuous (fun θ : ↥Θ₀ ↦ modelFailureProb x τ θ.1 i) :=
      (continuous_modelFailureProb x hτ i).comp continuous_subtype_val
    have hp0 (θ : ↥Θ₀) : modelFailureProb x τ θ.1 i ≠ 0 :=
      (modelFailureProb_pos (x := x) (τ := τ) θ.1 (hτ i)).ne'
    have hr0 (θ : ↥Θ₀) : 1 - modelFailureProb x τ θ.1 i ≠ 0 :=
      (sub_pos.mpr (modelFailureProb_lt_one (x := x) (τ := τ) θ.1 (hτ i))).ne'
    exact continuous_const.mul (((hp_sub.rpow_const fun θ ↦ Or.inl (hp0 θ)).add
      ((continuous_const.sub hp_sub).rpow_const fun θ ↦ Or.inl (hr0 θ))).sub
      (continuous_const.mul ((continuous_const.mul (hp_sub.rpow_const fun θ ↦ Or.inl (hp0 θ))).add
        (continuous_const.mul ((continuous_const.sub hp_sub).rpow_const
          fun θ ↦ Or.inl (hr0 θ))))))
  have hsep : IsWellSeparatedMaximizer M_obj θ_star_sub :=
    isWellSeparatedMaximizer_of_compact hM_cont.upperSemicontinuous fun θ hne ↦ by
      have hlt := huniq θ.1 θ.2 fun h ↦ hne (Subtype.ext h)
      dsimp only [M_obj, θ_star_sub]
      linarith
  let M_crit : (m_idx : ℕ) → DeviceSample (K m_idx) → ↥Θ₀ → ℝ := fun m_idx ω θ ↦
    -weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ θ.1
  have hmax : IsApproxMaximizer atTop P₁ M_crit θ_star_sub θ_tilde_sub := by
    rw [isApproxMaximizer_iff]
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ le_rfl,
      fun c hc ↦ by simp [not_le.mpr hc], fun m_idx ω ↦ ?_⟩
    have hle : weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω) ≤
        weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ θ_star :=
      hθ_min m_idx ω hθ_star
    dsimp only [M_crit, θ_star_sub, θ_tilde_sub]
    linarith
  let a : ℝ := 2 + (γ + 1) / γ
  let b : ℝ := 2 * ((γ + 1) / γ)
  let U : (m_idx : ℕ) → DeviceSample (K m_idx) → ℝ := fun m_idx ω ↦ ∑ i : Fin I,
    (a * |(K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ) - w i| +
      b * |(failureCount (K m_idx) ω i : ℝ) / (totalDevices (K m_idx) : ℝ) -
        w i * modelFailureProb x τ θ₁ i|)
  have hU_meas (m_idx : ℕ) : Measurable (U m_idx) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.add ?_
    exact (continuous_abs.measurable.comp
      (((Measurable.of_discrete.comp (measurable_failureCount_apply (K m_idx) i)).div_const
        _).sub measurable_const)).const_mul b
  have hU_bound (m_idx : ℕ) (ω : DeviceSample (K m_idx)) (θ : ↥Θ₀) :
      |M_crit m_idx ω θ - M_obj θ| ≤ U m_idx ω := by
    dsimp only [M_crit, M_obj]
    rw [weightedDPDCore_def, popWeightedDPDCore_def, sub_neg_eq_add, neg_add_eq_sub,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hKi_ne : (K m_idx i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos m_idx i)).ne'
    have hKtot_ne : (totalDevices (K m_idx) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m_idx)).ne'
    let q := modelFailureProb x τ θ.1 i
    let r := 1 - q
    have hq0 : 0 < q := modelFailureProb_pos θ.1 (hτ i)
    have hq1 : q < 1 := modelFailureProb_lt_one θ.1 (hτ i)
    have hr0 : 0 < r := sub_pos.mpr hq1
    have hr1 : r < 1 := by linarith
    have hq_p1 : q ^ (γ + 1) ≤ 1 := Real.rpow_le_one hq0.le hq1.le (by positivity)
    have hr_p1 : r ^ (γ + 1) ≤ 1 := Real.rpow_le_one hr0.le hr1.le (by positivity)
    have hq_p : q ^ γ ≤ 1 := Real.rpow_le_one hq0.le hq1.le hγ.le
    have hr_p : r ^ γ ≤ 1 := Real.rpow_le_one hr0.le hr1.le hγ.le
    let A := q ^ (γ + 1) + r ^ (γ + 1) - ((γ + 1) / γ) * r ^ γ
    let B := ((γ + 1) / γ) * (q ^ γ - r ^ γ)
    have hA_le : |A| ≤ a := by
      have h1 : |q ^ (γ + 1) + r ^ (γ + 1)| ≤ 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have h2 : |((γ + 1) / γ) * r ^ γ| ≤ (γ + 1) / γ := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hr_p
      dsimp only [A, a]
      linarith [abs_sub (q ^ (γ + 1) + r ^ (γ + 1)) (((γ + 1) / γ) * r ^ γ)]
    have hB_le : |B| ≤ b := by
      dsimp only [B, b]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (γ + 1) / γ)]
      have hsub : |q ^ γ - r ^ γ| ≤ 2 := by
        have hq_nn : 0 ≤ q ^ γ := Real.rpow_nonneg hq0.le _
        have hr_nn : 0 ≤ r ^ γ := Real.rpow_nonneg hr0.le _
        have := abs_sub (q ^ γ) (r ^ γ)
        rw [abs_of_nonneg hq_nn, abs_of_nonneg hr_nn] at this
        linarith
      nlinarith [show 0 ≤ (γ + 1) / γ by positivity]
    have halg : w i * dpdBernoulliCore γ ((toLp 2 (modelFailureProb x τ θ₁)) i) q -
        ((K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) *
          dpdBernoulliCore γ (empFailureProp (K m_idx) (failureCount (K m_idx) ω) i) q =
        (w i - (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) * A +
          ((failureCount (K m_idx) ω i : ℝ) / (totalDevices (K m_idx) : ℝ) -
            w i * modelFailureProb x τ θ₁ i) * B := by
      simp only [dpdBernoulliCore_def, empFailureProp_def, A, B, r]
      field_simp [hKi_ne, hKtot_ne]
      ring
    change |w i * dpdBernoulliCore γ ((toLp 2 (modelFailureProb x τ θ₁)) i) q -
        ((K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) *
          dpdBernoulliCore γ (empFailureProp (K m_idx) (failureCount (K m_idx) ω) i) q| ≤ _
    rw [halg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (w i)]
    exact add_le_add
      (by nlinarith [abs_nonneg ((K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ) - w i)])
      (by nlinarith [abs_nonneg ((failureCount (K m_idx) ω i : ℝ) /
        (totalDevices (K m_idx) : ℝ) - w i * modelFailureProb x τ θ₁ i)])
  have hU_tend (c : ℝ) (hc : 0 < c) :
      Tendsto (fun m_idx ↦ (P₁ m_idx).real {ω | c ≤ U m_idx ω}) atTop (𝓝 0) := by
    by_cases hI : I = 0
    · subst hI
      have hemp (m_idx : ℕ) : {ω : DeviceSample (K m_idx) | c ≤ U m_idx ω} = ∅ := by
        ext ω; simp [U, not_le.mpr hc]
      simp only [hemp, measureReal_empty, tendsto_const_nhds]
    have hI_pos : 0 < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    let δ := c / (2 * (I : ℝ))
    have hδ : 0 < δ := by positivity
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hdet : ∀ᶠ m_idx in atTop, ∀ i : Fin I,
        a * |(K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ) - w i| < δ := by
      refine eventually_all.mpr fun i ↦ ?_
      have ht : Tendsto (fun m_idx ↦
          a * |(K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ) - w i|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero, mul_zero] using ((hw i).sub_const (w i)).abs.const_mul a
      exact ht.eventually (gt_mem_nhds hδ)
    have hsum_rand : Tendsto (fun m_idx ↦ ∑ i : Fin I, (P₁ m_idx).real
        {ω | δ ≤ b * |(failureCount (K m_idx) ω i : ℝ) / (totalDevices (K m_idx) : ℝ) -
          w i * modelFailureProb x τ θ₁ i|}) atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑ _i : Fin I, 0 := by simp
      rw [hzero]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      have hlln := tendsto_measureReal_abs_failureCount_div_totalDevices_sub_ge p_unit K w i
        hK_pos hKtot (hw i) (div_pos hδ hb_pos)
      refine hlln.congr fun m_idx ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, div_le_iff₀' hb_pos]; rfl
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_rand
    filter_upwards [hdet] with m_idx hm_det
    have hsub : {ω : DeviceSample (K m_idx) | c ≤ U m_idx ω} ⊆
        ⋃ i : Fin I, {ω | δ ≤ b * |(failureCount (K m_idx) ω i : ℝ) /
          (totalDevices (K m_idx) : ℝ) - w i * modelFailureProb x τ θ₁ i|} := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hlt : U m_idx ω < ∑ _i : Fin I, (δ + δ) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.pos_of_ne_zero hI⟩, Finset.mem_univ _⟩
          fun i _ ↦ add_lt_add (hm_det i) (hnot i)
      have heq_c : ∑ _i : Fin I, (δ + δ) = c := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
        field_simp [hI_pos.ne']; ring
      change c ≤ U m_idx ω at hω
      linarith
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  exact tendsto_measureReal_dist_ge_of_isApproxMaximizer hsep hmax hU_meas hU_bound hU_tend hε

/-- Composite-null Fraser consistency for the RWMDPDE Rao-type test (`0 < γ`) when `θ_star`
uniquely minimizes `popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁))` on
`restrictedParamSet Θ m` with nonzero projected population score. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_uniqueMin {I J : ℕ}
    {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ} (hm_cont : ContinuousOn m Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ₁ θ_star : ParamSpace J} (hθ_star : θ_star ∈ restrictedParamSet Θ m) {w : Fin I → ℝ}
    {γ : ℝ} (hγ : 0 < γ)
    (huniq : ∀ θ ∈ restrictedParamSet Θ m, θ ≠ θ_star →
      popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star <
        popWeightedDPDCore x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ_star).det)
    (hM_inj : ∀ v : ρ → ℝ, (M θ_star) *ᵥ v = 0 → v = 0)
    (hscore_ne : toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_star) (M θ_star)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ_star).ofLp) ≠ 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_meas : ∀ m_idx, Measurable (θ_tilde m_idx))
    (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    (α : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)})
      atTop (𝓝 1) :=
  tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat_of_pseudoTrue x hτ hΘ_compact hθ_star.1 γ
    hJ_unit hM_cont hM_inj hscore_ne K hK_pos hKtot hw hθ_meas (fun m_idx ω ↦ (hθ_mem m_idx ω).1)
    (fun _ hε ↦ tendsto_measureReal_dist_ge_rwmdpMinimizer_misspecified x hτ hΘ_compact hm_cont
      hθ_star hγ huniq K hK_pos hKtot hw hθ_mem hθ_min hε) α

/-- Unconditional Fraser consistency of the simple-null Rao test (`θ = θ₀`): under any fixed
alternative `θ₁` whose population score at `θ₀` is nonzero
(`paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₁ θ₀ ≠ 0`), the rejection
probability `P_{θ₁}(wmdpRaoStat ... simpleNullJacobianT θ₀ > χ²_{2(J+1), α})` converges to `1`
without any compactness or optimization hypotheses. -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_simpleNull_wmdpRaoStat {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {θ₀ θ₁ : ParamSpace J} {w : Fin I → ℝ} (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hscore_ne : paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₁ θ₀ ≠ 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    (α : ℝ) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (2 * (J + 1))).quantile (1 - α) <
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ simpleNullJacobianT θ₀})
      atTop (𝓝 1) := by
  have hproj_ne : toLp 2
      ((raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (simpleNullJacobianT θ₀)).transpose *ᵥ
        (logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ₀).ofLp) ≠ 0 := by
    rw [simpleNullJacobianT_eq_one, raoProjectionQ_one hJ_unit, Matrix.transpose_one,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
    have heq : logLogisticPopScoreVec x τ w γ (toLp 2 (modelFailureProb x τ θ₁)) θ₀ =
        paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₁ θ₀ := by
      rw [logLogisticPopScoreVec_def, paramDPDPopScore_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [modelSurvivalProb_def]
    rwa [heq]
  have hinj : ∀ v : Fin (J + 1) ⊕ Fin (J + 1) → ℝ, (simpleNullJacobianT θ₀) *ᵥ v = 0 → v = 0 := by
    intro v hv; simpa only [simpleNullJacobianT_eq_one, Matrix.one_mulVec] using hv
  have hcons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₁ i, (modelFailureProb_pos θ₁ (hτ i)).le,
          (modelFailureProb_lt_one θ₁ (hτ i)).le⟩) (K m_idx)).real
        {ω : DeviceSample (K m_idx) | ε ≤ dist θ₀ θ₀}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun m_idx ↦ ?_
    have hemp : {ω : DeviceSample (K m_idx) | ε ≤ dist θ₀ θ₀} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ (hge : ε ≤ dist θ₀ θ₀) ↦
        not_lt_of_ge hge (by simpa using hε)
    rw [hemp, measureReal_empty]
  exact tendsto_measureReal_gt_wmdpRaoStat_of_pseudoTrue x hτ isCompact_singleton
    (Set.mem_singleton θ₀) γ hJ_unit continuousOn_const hinj hproj_ne K hK_pos hKtot hw
    (fun _ ↦ measurable_const) (fun _ _ ↦ Set.mem_singleton θ₀) hcons
    ((chiSquaredMeasure (2 * (J + 1))).quantile (1 - α))

end RaoFraserConsistency

end Papers.arxiv_2502_20467

end
