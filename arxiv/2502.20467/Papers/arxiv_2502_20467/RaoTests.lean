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

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
public import Papers.arxiv_2502_20467.RestrictedAsymptotics
public import Papers.arxiv_2502_20467.WaldTests

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Robust Rao-Type Score Test Statistics and Null Chi-Squared Calibration

This module formalizes Section 5.2
and Appendix A.4 of González-Calderón, Jaenada, and Pardo
(`arXiv:2502.20467`) for smooth composite null hypotheses `H₀ : m(θ) = 0`:

1. **Exact finite-sample score moments**: `normalizedScoreVec`,
   `integral_logLogisticScoreVec_eq_zero`, `integral_logLogisticScoreVec_apply_eq_zero`, and
   `covMatrix_logLogisticScoreVec` (`E[U_γ(θ₀) U_γ(θ₀)ᵀ] = K • K_γ(θ₀)`).
2. **Rao-type statistics and regularity**: `raoVarianceMatrix`,
   `mleRaoVarianceMatrix`, `wmdpRaoStat`, `wmdpRaoStat_eq_unnormalized` (repaired `K⁻¹` factor on
   unnormalized `U_γ`), `mleRaoStat`, `wmdpRaoStat_zero_eq_mleRaoStat`,
   `mleRaoStat_eq_classical_of_kkt`, continuity, and measurability.
3. **Restricted score and null chi-squared limits**:
   `tendstoInDistribution_normalizedScoreVec`,
   `tendstoInDistribution_restricted_normalizedScoreVec` (repaired covariance
   `M(θ₀) Q_γ(θ₀)ᵀ K_γ(θ₀) Q_γ(θ₀) M(θ₀)ᵀ`),
   `tendstoInDistribution_proj_restricted_normalizedScoreVec`,
   `tendstoInDistribution_oracleRaoStat`, `tendstoInDistribution_wmdpRaoStat`,
   `tendstoInDistribution_mleRaoStat_of_klMinimizer`, `tendstoInDistribution_mleRaoStat`, and
   asymptotic level-`α` quantile calibration.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Exact Finite-Sample Score Mean and Covariance -/

section FiniteSampleScoreMoments

/-- Per-device normalized score vector `K⁻¹ • U_γ(θ)` for the log-logistic model. -/
def normalizedScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) : ParamSpace J :=
  (totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ

/-- Unfolding lemma for `normalizedScoreVec`. -/
theorem normalizedScoreVec_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    normalizedScoreVec x τ K n γ θ =
      (totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ := rfl

@[simp, grind =]
theorem normalizedScoreVec_apply {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) (s : Fin (J + 1) ⊕ Fin (J + 1)) :
    normalizedScoreVec x τ K n γ θ s =
      (totalDevices K : ℝ)⁻¹ * logLogisticScoreVec x τ K n γ θ s := rfl

/-- Exact finite-sample Bochner expectation `E[U_γ(θ₀)] = 0` at `θ₀`. -/
theorem integral_logLogisticScoreVec_eq_zero {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J) :
    ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀
      ∂altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) K = 0 := by
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P := altSampleMeasure p_unit K
  change ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ ∂P = 0
  simp_rw [fun ω ↦ logLogisticScoreVec_eq_sum_grad x τ K (failureCount K ω) γ θ₀ hτ]
  have hint (i : Fin I) : Integrable (fun ω : DeviceSample K ↦ (failureCount K ω i : ℝ)) P :=
    (memLp_natCast_failureCount p_unit K i).integrable one_le_two
  have hint_term (i : Fin I) : Integrable (fun ω : DeviceSample K ↦
      (((K i : ℝ) * modelFailureProb x τ θ₀ i - (failureCount K ω i : ℝ)) *
        ((modelFailureProb x τ θ₀ i) ^ (γ - 1) + (modelSurvivalProb x τ θ₀ i) ^ (γ - 1))) •
        modelFailureGrad x τ θ₀ i) P :=
    (((integrable_const _).sub (hint i)).mul_const _).smul_const _
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_smul_const, integral_mul_const, integral_sub (integrable_const _) (hint i),
    integral_const, smul_eq_mul, probReal_univ, one_mul, integral_failureCount]
  dsimp only [p_unit]
  rw [show (K i : ℝ) * modelFailureProb x τ θ₀ i - modelFailureProb x τ θ₀ i * (K i : ℝ) = 0
    by ring, zero_mul, zero_smul]

/-- Coordinatewise finite-sample zero expectation `E[U_γ(θ₀)_s] = 0` at `θ₀`. -/
theorem integral_logLogisticScoreVec_apply_eq_zero {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) (γ : ℝ) (θ₀ : ParamSpace J)
    (s : Fin (J + 1) ⊕ Fin (J + 1)) :
    ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ s
      ∂altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) K = 0 := by
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P := altSampleMeasure p_unit K
  let L : ParamSpace J →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) s
  change ∫ ω, L (logLogisticScoreVec x τ K (failureCount K ω) γ θ₀) ∂P = 0
  have hint : Integrable (fun ω ↦ logLogisticScoreVec x τ K (failureCount K ω) γ θ₀) P := by
    simp_rw [fun ω ↦ logLogisticScoreVec_eq_sum_grad x τ K (failureCount K ω) γ θ₀ hτ]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (((integrable_const _).sub
      ((memLp_natCast_failureCount p_unit K i).integrable one_le_two)).mul_const _).smul_const _
  rw [L.integral_comp_comm hint]
  have h0 : ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ ∂P = 0 :=
    integral_logLogisticScoreVec_eq_zero x hτ K γ θ₀
  rw [h0, map_zero]

/-- Exact finite-sample second-moment identity `E[U_γ(θ₀) U_γ(θ₀)ᵀ] = K • K_γ(θ₀)`. -/
theorem covMatrix_logLogisticScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) {K : Fin I → ℕ} (hKtot : 0 < totalDevices K)
    (γ : ℝ) (θ₀ : ParamSpace J) (a b : Fin (J + 1) ⊕ Fin (J + 1)) :
    ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ a *
        logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ b
      ∂altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) K =
      (totalDevices K : ℝ) *
        logLogisticKMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ₀ a b := by
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P := altSampleMeasure p_unit K
  change ∫ ω, logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ a *
      logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ b ∂P = _
  let v_dir : Fin I → ParamSpace J := fun i ↦
    ((modelFailureProb x τ θ₀ i) ^ (γ - 1) + (modelSurvivalProb x τ θ₀ i) ^ (γ - 1)) •
      modelFailureGrad x τ θ₀ i
  let Z : ((i : Fin I) × Fin (K i)) → DeviceSample K → ℝ :=
    fun u ω ↦ modelFailureProb x τ θ₀ u.1 - (ω u : ℝ)
  have hdecomp (ω : DeviceSample K) (s : Fin (J + 1) ⊕ Fin (J + 1)) :
      logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ s =
        ∑ u : (i : Fin I) × Fin (K i), Z u ω * v_dir u.1 s := by
    rw [logLogisticScoreVec_eq_sum_grad x τ K (failureCount K ω) γ θ₀ hτ, Fintype.sum_sigma]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [failureCount_def, Nat.cast_sum, ← Finset.sum_mul,
      show (K i : ℝ) * modelFailureProb x τ θ₀ i - ∑ k : Fin (K i), (ω ⟨i, k⟩ : ℝ) =
        ∑ k : Fin (K i), (modelFailureProb x τ θ₀ i - (ω ⟨i, k⟩ : ℝ)) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]]
    simp only [Z, v_dir, PiLp.smul_apply, smul_eq_mul, mul_assoc]
  have hu_law (u : (i : Fin I) × Fin (K i)) :
      HasLaw (fun ω : DeviceSample K ↦ (ω u : ℝ)) Ber((1 : ℝ), 0, p_unit u.1) P := by
    dsimp only [P]; rw [altSampleMeasure_def]
    exact TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure
      (fun v : (i : Fin I) × Fin (K i) ↦ p_unit v.1) u
  have hZ_meas (u : (i : Fin I) × Fin (K i)) : Measurable (Z u) :=
    measurable_const.sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply u))
  have hZ_Lp (u : (i : Fin I) × Fin (K i)) : MemLp (Z u) 2 P := by
    refine MemLp.of_bound (hZ_meas u).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_zero_one_altSampleMeasure p_unit K] with ω hω
    have hp0 := modelFailureProb_pos (x := x) (τ := τ) θ₀ (hτ u.1)
    have hp1 := modelFailureProb_lt_one (x := x) (τ := τ) θ₀ (hτ u.1)
    rw [Real.norm_eq_abs]
    rcases hω u with h0 | h1
    · simp only [Z, h0, Nat.cast_zero, sub_zero, abs_of_pos hp0, hp1.le]
    · simp only [Z, h1, Nat.cast_one]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hp1)]; linarith
  have hind_Z : iIndepFun Z P := by
    have hind_all : iIndepFun (fun u (ω : DeviceSample K) ↦ ω u) P := by
      dsimp only [P]; rw [altSampleMeasure_def]
      exact iIndepFun_pi (μ := fun u : (i : Fin I) × Fin (K i) ↦ Ber((1 : ℕ), 0, p_unit u.1))
        fun _ ↦ measurable_id.aemeasurable
    exact hind_all.comp (fun u (n : ℕ) ↦ modelFailureProb x τ θ₀ u.1 - (n : ℝ))
      fun _ ↦ Measurable.of_discrete
  have hZ_mean (u : (i : Fin I) × Fin (K i)) : ∫ ω, Z u ω ∂P = 0 := by
    have hint_u := (hu_law u).integrable (integrable_bernoulliMeasure (1 : ℝ) 0 (p_unit u.1) id)
    dsimp only [Z]
    rw [integral_sub (integrable_const _) hint_u, integral_const, smul_eq_mul, probReal_univ,
      one_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hu_law u)]
    simp [p_unit]
  have hZ_sq (u : (i : Fin I) × Fin (K i)) :
      ∫ ω, Z u ω * Z u ω ∂P = modelFailureProb x τ θ₀ u.1 * modelSurvivalProb x τ θ₀ u.1 := by
    have hsq : (fun ω ↦ Z u ω * Z u ω) = fun ω ↦ ((ω u : ℝ) - modelFailureProb x τ θ₀ u.1) ^ 2 := by
      ext ω; dsimp only [Z]; ring
    have hint_u : ∫ ω, (ω u : ℝ) ∂P = modelFailureProb x τ θ₀ u.1 := by
      simpa [p_unit] using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hu_law u)
    have hvar_u : Var[fun ω ↦ (ω u : ℝ); P] =
        modelFailureProb x τ θ₀ u.1 * (1 - modelFailureProb x τ θ₀ u.1) := by
      simpa [p_unit] using TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hu_law u)
    rw [hsq, modelSurvivalProb_def, ← hvar_u, variance_eq_integral (hu_law u).aemeasurable, hint_u]
  have hprod_eq (ω : DeviceSample K) :
      logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ a *
          logLogisticScoreVec x τ K (failureCount K ω) γ θ₀ b =
        ∑ u : (i : Fin I) × Fin (K i), ∑ v : (i : Fin I) × Fin (K i),
          (v_dir u.1 a * v_dir v.1 b) * (Z u ω * Z v ω) := by
    rw [hdecomp ω a, hdecomp ω b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hprod_eq]
  have hint_prod (u v : (i : Fin I) × Fin (K i)) :
      Integrable (fun ω ↦ (v_dir u.1 a * v_dir v.1 b) * (Z u ω * Z v ω)) P :=
    ((hZ_Lp u).integrable_mul (hZ_Lp v)).const_mul _
  rw [integral_finsetSum Finset.univ fun u _ ↦ integrable_finsetSum Finset.univ fun v _ ↦
    hint_prod u v]
  have hinner (u : (i : Fin I) × Fin (K i)) :
      (∫ ω, ∑ v : (i : Fin I) × Fin (K i), (v_dir u.1 a * v_dir v.1 b) * (Z u ω * Z v ω) ∂P) =
        (v_dir u.1 a * v_dir u.1 b) *
          (modelFailureProb x τ θ₀ u.1 * modelSurvivalProb x τ θ₀ u.1) := by
    classical
    rw [integral_finsetSum Finset.univ fun v _ ↦ hint_prod u v, Finset.sum_eq_single u]
    · rw [integral_const_mul, hZ_sq u]
    · intro v _ hvu
      rw [integral_const_mul,
        ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (hind_Z.indepFun hvu.symm)
          (hZ_meas u).aestronglyMeasurable (hZ_meas v).aestronglyMeasurable,
        hZ_mean u, zero_mul, mul_zero]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  simp_rw [hinner]
  rw [Fintype.sum_sigma, logLogisticKMatrix_eq_dpdKMatrix, dpdKMatrix_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Finset.mul_sum]
  have hN_ne : (totalDevices K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKtot).ne'
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [v_dir]
  simp only [PiLp.smul_apply, smul_eq_mul, modelSurvivalProb_def]
  field_simp [hN_ne]

end FiniteSampleScoreMoments

/-! ### 2. Rao-Type Test Statistics and Regularity -/

section RaoDefinitionsAndRegularity

variable {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- Measurability of `ω ↦ normalizedScoreVec x τ K (failureCount K ω) γ (θ_hat ω)`. -/
lemma measurable_normalizedScoreVec (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) (γ : ℝ)
    {θ_hat : DeviceSample K → ParamSpace J} (hθ_meas : Measurable θ_hat) :
    Measurable fun ω : DeviceSample K ↦
      normalizedScoreVec x τ K (failureCount K ω) γ (θ_hat ω) := by
  have heq : (fun ω : DeviceSample K ↦ normalizedScoreVec x τ K (failureCount K ω) γ (θ_hat ω)) =
      fun ω ↦ ∑ i : Fin I, ((totalDevices K : ℝ)⁻¹ * (((K i : ℝ) * modelFailureProb x τ (θ_hat ω) i
        - (failureCount K ω i : ℝ)) * ((modelFailureProb x τ (θ_hat ω) i) ^ (γ - 1) +
        (modelSurvivalProb x τ (θ_hat ω) i) ^ (γ - 1)))) • modelFailureGrad x τ (θ_hat ω) i := by
    ext ω; rw [normalizedScoreVec_def, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ]
    simp only [Finset.smul_sum, smul_smul]
  rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hF := (continuous_modelFailureProb x hτ i).measurable.comp hθ_meas
  have hR : Measurable fun ω ↦ modelSurvivalProb x τ (θ_hat ω) i := by
    simp_rw [modelSurvivalProb_def]; exact measurable_const.sub hF
  have hn : Measurable fun ω : DeviceSample K ↦ (failureCount K ω i : ℝ) :=
    Measurable.of_discrete.comp (measurable_failureCount_apply K i)
  exact (measurable_const.mul (((measurable_const.mul hF).sub hn).mul
    ((hF.pow_const _).add (hR.pow_const _)))).smul
    ((continuous_modelFailureGrad x hτ i).measurable.comp hθ_meas)

/-- Asymptotic variance matrix `Q_γ(θ)ᵀ K_γ(θ) Q_γ(θ)` of the projected restricted score. -/
def raoVarianceMatrix (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix ρ ρ ℝ :=
  (raoProjectionQ (logLogisticJMatrix x τ w γ θ) (M θ)).transpose *
    logLogisticKMatrix x τ w γ θ * raoProjectionQ (logLogisticJMatrix x τ w γ θ) (M θ)

/-- Unfolding lemma for `raoVarianceMatrix`. -/
theorem raoVarianceMatrix_def (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    raoVarianceMatrix x τ w γ M θ =
      (raoProjectionQ (logLogisticJMatrix x τ w γ θ) (M θ)).transpose *
        logLogisticKMatrix x τ w γ θ * raoProjectionQ (logLogisticJMatrix x τ w γ θ) (M θ) := rfl

/-- Positive definiteness of `raoVarianceMatrix` under `0 ≤ w`, `0 < τ`, nonsingular `J_γ(θ)`,
and full column rank of `M(θ)`. -/
theorem posDef_raoVarianceMatrix (x : Fin I → Fin (J + 1) → ℝ) {τ w : Fin I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i) (γ : ℝ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} {θ : ParamSpace J}
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ).det)
    (hM_inj : ∀ v : ρ → ℝ, (M θ) *ᵥ v = 0 → v = 0) :
    (raoVarianceMatrix x τ w γ M θ).PosDef := by
  have hJ := (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw hτ γ θ).mpr hJ_unit
  have hK := (posDef_logLogisticKMatrix_iff_posDef_logLogisticJMatrix x τ hw hτ γ θ).mpr hJ
  have hMJM := isUnit_iff_ne_zero.mpr (posDef_transpose_mul_inv_mul hJ hM_inj).det_pos.ne'
  rw [raoVarianceMatrix_def]
  exact posDef_transpose_raoProjectionQ_mul_mul hK hMJM

/-- MLE (`γ = 0`) projected score variance matrix `(M(θ)ᵀ I_F(θ)⁻¹ M(θ))⁻¹`. -/
def mleRaoVarianceMatrix (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    Matrix ρ ρ ℝ :=
  ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹

/-- Unfolding lemma for `mleRaoVarianceMatrix`. -/
theorem mleRaoVarianceMatrix_def (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J) :
    mleRaoVarianceMatrix x τ w M θ =
      ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹ := rfl

/-- At `γ = 0`, `raoVarianceMatrix` simplifies to `mleRaoVarianceMatrix` whenever `I_F(θ)` and
`M(θ)ᵀ I_F(θ)⁻¹ M(θ)` have unit determinants. -/
theorem raoVarianceMatrix_zero_eq_mle (x : Fin I → Fin (J + 1) → ℝ) (τ w : Fin I → ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ : ParamSpace J)
    (hτ : ∀ i, 0 < τ i) (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ).det)
    (hMIM_unit : IsUnit ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ).det) :
    raoVarianceMatrix x τ w 0 M θ = mleRaoVarianceMatrix x τ w M θ := by
  have hI_symm : (logLogisticFisherMatrix x τ w θ).transpose = logLogisticFisherMatrix x τ w θ := by
    ext a b; simp only [Matrix.transpose_apply, logLogisticFisherMatrix_def, infoBlockMatrix_def,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [raoVarianceMatrix_def, mleRaoVarianceMatrix_def, logLogisticJMatrix_zero_eq_fisher,
    logLogisticKMatrix_zero_eq_fisher x τ w θ hτ, Matrix.mul_assoc,
    self_mul_raoProjectionQ _ _ hI_unit, transpose_raoProjectionQ _ _ hI_symm]
  have hmul : ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹ *
      (M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ *
      (M θ * ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹) =
      (((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹ *
        ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)) *
        ((M θ).transpose * (logLogisticFisherMatrix x τ w θ)⁻¹ * M θ)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.nonsing_inv_mul _ hMIM_unit, Matrix.one_mul]

/-- RWMDPDE Rao-type score test statistic `R_K(θ_tilde)` on `normalizedScoreVec`. -/
def wmdpRaoStat (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_tilde : ParamSpace J) : ℝ :=
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  (totalDevices K : ℝ) * mahalanobisForm (raoVarianceMatrix x τ w γ M θ_tilde)
    (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_tilde) (M θ_tilde)).transpose *ᵥ
      (normalizedScoreVec x τ K n γ θ_tilde).ofLp))

/-- Unfolding lemma for `wmdpRaoStat`. -/
theorem wmdpRaoStat_def (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_tilde : ParamSpace J) :
    wmdpRaoStat x τ K n γ M θ_tilde =
      (totalDevices K : ℝ) * mahalanobisForm
        (raoVarianceMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ M θ_tilde)
        (toLp 2 ((raoProjectionQ
          (logLogisticJMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ_tilde)
          (M θ_tilde)).transpose *ᵥ (normalizedScoreVec x τ K n γ θ_tilde).ofLp)) := rfl

/-- Representation of `wmdpRaoStat` on unnormalized `logLogisticScoreVec` with factor `K⁻¹`. -/
theorem wmdpRaoStat_eq_unnormalized (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ_tilde : ParamSpace J) (hKtot : 0 < totalDevices K) :
    let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
    wmdpRaoStat x τ K n γ M θ_tilde = (totalDevices K : ℝ)⁻¹ *
      mahalanobisForm (raoVarianceMatrix x τ w γ M θ_tilde)
        (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ w γ θ_tilde)
          (M θ_tilde)).transpose *ᵥ (logLogisticScoreVec x τ K n γ θ_tilde).ofLp)) := by
  dsimp only; rw [wmdpRaoStat_def]
  have hsmul : (toLp 2 ((raoProjectionQ
        (logLogisticJMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ_tilde)
        (M θ_tilde)).transpose *ᵥ (normalizedScoreVec x τ K n γ θ_tilde).ofLp) :
      EuclideanSpace ℝ ρ) = (totalDevices K : ℝ)⁻¹ • toLp 2 ((raoProjectionQ
        (logLogisticJMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) γ θ_tilde)
        (M θ_tilde)).transpose *ᵥ (logLogisticScoreVec x τ K n γ θ_tilde).ofLp) := by
    ext j; simp [normalizedScoreVec_def, Matrix.mulVec_smul]
  have hN_ne : (totalDevices K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKtot).ne'
  rw [hsmul, mahalanobisForm_smul]; field_simp [hN_ne]

/-- Classical MLE (`γ = 0`) Rao score test statistic based on `θ_tilde`. -/
def mleRaoStat (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_tilde : ParamSpace J) : ℝ :=
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  (totalDevices K : ℝ) * mahalanobisForm (mleRaoVarianceMatrix x τ w M θ_tilde)
    (toLp 2 ((raoProjectionQ (logLogisticFisherMatrix x τ w θ_tilde)
      (M θ_tilde)).transpose *ᵥ (normalizedScoreVec x τ K n 0 θ_tilde).ofLp))

/-- Unfolding lemma for `mleRaoStat`. -/
theorem mleRaoStat_def (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ) (θ_tilde : ParamSpace J) :
    mleRaoStat x τ K n M θ_tilde =
      (totalDevices K : ℝ) * mahalanobisForm
        (mleRaoVarianceMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) M θ_tilde)
        (toLp 2 ((raoProjectionQ
          (logLogisticFisherMatrix x τ (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_tilde)
          (M θ_tilde)).transpose *ᵥ (normalizedScoreVec x τ K n 0 θ_tilde).ofLp)) := rfl

/-- At `γ = 0`, `wmdpRaoStat` agrees with `mleRaoStat` under nonsingular Fisher blocks. -/
theorem wmdpRaoStat_zero_eq_mleRaoStat (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ_tilde : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_tilde).det)
    (hMIM_unit : IsUnit ((M θ_tilde).transpose * (logLogisticFisherMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_tilde)⁻¹ * M θ_tilde).det) :
    wmdpRaoStat x τ K n 0 M θ_tilde = mleRaoStat x τ K n M θ_tilde := by
  rw [wmdpRaoStat_def, mleRaoStat_def,
    raoVarianceMatrix_zero_eq_mle x τ _ M θ_tilde hτ hI_unit hMIM_unit,
    logLogisticJMatrix_zero_eq_fisher]

/-- Under restricted MLE stationarity `U_0(θ_tilde) + M(θ_tilde) λ = 0`, `mleRaoStat` simplifies
to the classical Rao score statistic against `I_F(θ_tilde)`. -/
theorem mleRaoStat_eq_classical_of_kkt (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    {θ_tilde : ParamSpace J}
    (hMIM_unit : IsUnit ((M θ_tilde).transpose * (logLogisticFisherMatrix x τ
      (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_tilde)⁻¹ * M θ_tilde).det)
    {lam : EuclideanSpace ℝ ρ}
    (hkkt : logLogisticScoreVec x τ K n 0 θ_tilde + toLp 2 ((M θ_tilde) *ᵥ lam.ofLp) = 0) :
    mleRaoStat x τ K n M θ_tilde = (totalDevices K : ℝ) *
      mahalanobisForm (logLogisticFisherMatrix x τ
        (fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)) θ_tilde)
        (normalizedScoreVec x τ K n 0 θ_tilde) := by
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  let I_F := logLogisticFisherMatrix x τ w θ_tilde
  let Q := raoProjectionQ I_F (M θ_tilde)
  let μ : EuclideanSpace ℝ ρ := (totalDevices K : ℝ)⁻¹ • lam
  have hu : normalizedScoreVec x τ K n 0 θ_tilde = -toLp 2 ((M θ_tilde) *ᵥ μ.ofLp) := by
    have hsmul := congrArg ((totalDevices K : ℝ)⁻¹ • ·) hkkt
    rw [smul_add, smul_zero, ← normalizedScoreVec_def] at hsmul
    refine eq_neg_of_add_eq_zero_left ?_
    convert hsmul using 2; ext s; simp [μ, Matrix.mulVec_smul]
  have hQTM : Q.transpose * M θ_tilde = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose (transpose_mul_raoProjectionQ I_F (M θ_tilde) hMIM_unit)
  have hproj : (toLp 2 (Q.transpose *ᵥ (normalizedScoreVec x τ K n 0 θ_tilde).ofLp) :
      EuclideanSpace ℝ ρ) = -μ := by
    rw [hu]; ext j; simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hQTM, Matrix.one_mulVec]
  rw [mleRaoStat_def]; congr 1
  change mahalanobisForm (mleRaoVarianceMatrix x τ w M θ_tilde)
      (toLp 2 (Q.transpose *ᵥ (normalizedScoreVec x τ K n 0 θ_tilde).ofLp)) =
    mahalanobisForm I_F (normalizedScoreVec x τ K n 0 θ_tilde)
  rw [hproj, mahalanobisForm_neg, hu, mahalanobisForm_neg, mleRaoVarianceMatrix_def,
    mahalanobisForm_def, mahalanobisForm_def, Matrix.nonsing_inv_nonsing_inv _ hMIM_unit]
  have hMμ : (toLp 2 ((M θ_tilde) *ᵥ μ.ofLp) : ParamSpace J) = (M θ_tilde).toEuclideanLin μ := rfl
  rw [hMμ, Matrix.inner_toEuclideanLin_toEuclideanLin,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma continuousWithinAt_matrix_inv_prod {X ι : Type*} [TopologicalSpace X]
    [Fintype ι] [DecidableEq ι] {f : X → Matrix ι ι ℝ} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hdet : IsUnit (f x).det) :
    ContinuousWithinAt (fun y ↦ (f y)⁻¹) s x := by
  change ContinuousWithinAt (fun y a b ↦ (f y)⁻¹ a b) s x
  rw [continuousWithinAt_pi]; intro a; rw [continuousWithinAt_pi]; intro b
  have heq : (fun y ↦ (f y)⁻¹ a b) = fun y ↦ ((f y).det)⁻¹ * (f y).adjugate a b := by
    ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact ((continuous_id.matrix_det.continuousAt.comp_continuousWithinAt hf).inv₀ hdet.ne_zero).mul
    ((continuous_id.matrix_adjugate.matrix_elem a b).continuousAt.comp_continuousWithinAt hf)

/-- Joint continuity at `(w, θ₀)` within `Set.univ ×ˢ Θ` of `raoProjectionQ`. -/
lemma continuousWithinAt_raoProjectionQ_prod (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) {Θ : Set (ParamSpace J)}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hMJM_unit : IsUnit ((M θ₀).transpose * (logLogisticJMatrix x τ w γ θ₀)⁻¹ * M θ₀).det)
    (hM_cont : ContinuousOn M Θ) (hθ₀_mem : θ₀ ∈ Θ) :
    ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦
      raoProjectionQ (logLogisticJMatrix x τ p.1 γ p.2) (M p.2)) (Set.univ ×ˢ Θ) (w, θ₀) := by
  have hM : ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    (hM_cont θ₀ hθ₀_mem).comp continuous_snd.continuousWithinAt fun _ hp ↦ hp.2
  have hMT : ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ (M p.2).transpose)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuous_matrix_transpose.continuousAt.comp_continuousWithinAt hM
  have hJinv : ContinuousWithinAt
      (fun p : (Fin I → ℝ) × ParamSpace J ↦ (logLogisticJMatrix x τ p.1 γ p.2)⁻¹)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuousWithinAt_matrix_inv_prod
      (continuous_logLogisticJMatrix x hτ γ).continuousWithinAt hJ_unit
  simp_rw [raoProjectionQ_def]
  exact continuousWithinAt_matrix_mul (continuousWithinAt_matrix_mul hJinv hM)
    (continuousWithinAt_matrix_inv_prod
      (continuousWithinAt_matrix_mul (continuousWithinAt_matrix_mul hMT hJinv) hM) hMJM_unit)

/-- Joint continuity at `(w, θ₀)` within `Set.univ ×ˢ Θ` of `raoVarianceMatrix`. -/
lemma continuousWithinAt_raoVarianceMatrix_prod (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) {Θ : Set (ParamSpace J)}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hMJM_unit : IsUnit ((M θ₀).transpose * (logLogisticJMatrix x τ w γ θ₀)⁻¹ * M θ₀).det)
    (hM_cont : ContinuousOn M Θ) (hθ₀_mem : θ₀ ∈ Θ) :
    ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ raoVarianceMatrix x τ p.1 γ M p.2)
      (Set.univ ×ˢ Θ) (w, θ₀) := by
  have hQ := continuousWithinAt_raoProjectionQ_prod x hτ w γ θ₀ hJ_unit hMJM_unit hM_cont hθ₀_mem
  have hQT : ContinuousWithinAt (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (raoProjectionQ (logLogisticJMatrix x τ p.1 γ p.2) (M p.2)).transpose)
      (Set.univ ×ˢ Θ) (w, θ₀) :=
    continuous_matrix_transpose.continuousAt.comp_continuousWithinAt hQ
  simp_rw [raoVarianceMatrix_def]
  exact continuousWithinAt_matrix_mul
    (continuousWithinAt_matrix_mul hQT (continuous_logLogisticKMatrix x hτ γ).continuousWithinAt)
    hQ

/-- Measurability of `ω ↦ raoProjectionQ (logLogisticJMatrix x τ w γ (θ_tilde ω)) (M (θ_tilde ω))`.
-/
lemma measurable_raoProjectionQ_comp {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (w : Fin I → ℝ) (γ : ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_tilde : Ω → ParamSpace J} (hθ_meas : Measurable θ_tilde) (hθ_mem : ∀ ω, θ_tilde ω ∈ Θ) :
    Measurable fun ω ↦ raoProjectionQ (logLogisticJMatrix x τ w γ (θ_tilde ω)) (M (θ_tilde ω)) := by
  have hM := measurable_comp_of_continuousOn_compact hΘ_compact hM_cont hθ_meas hθ_mem
  have hJinv : Measurable fun ω ↦ (logLogisticJMatrix x τ w γ (θ_tilde ω))⁻¹ :=
    measurable_matrix_inv.comp (((continuous_logLogisticJMatrix x hτ γ).comp
      (continuous_const.prodMk continuous_id)).measurable.comp hθ_meas)
  have hMJMinv : Measurable fun ω ↦
      ((M (θ_tilde ω)).transpose * (logLogisticJMatrix x τ w γ (θ_tilde ω))⁻¹ *
        M (θ_tilde ω))⁻¹ :=
    measurable_matrix_inv.comp (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose hM) hJinv) hM)
  simp_rw [raoProjectionQ_def]
  exact measurable_matrix_mul (measurable_matrix_mul hJinv hM) hMJMinv

/-- Measurability of `ω ↦ raoVarianceMatrix x τ w γ M (θ_tilde ω)` for compact `Θ`. -/
lemma measurable_raoVarianceMatrix {Ω : Type*} [MeasurableSpace Ω]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (w : Fin I → ℝ) (γ : ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_tilde : Ω → ParamSpace J} (hθ_meas : Measurable θ_tilde) (hθ_mem : ∀ ω, θ_tilde ω ∈ Θ) :
    Measurable fun ω ↦ raoVarianceMatrix x τ w γ M (θ_tilde ω) := by
  have hQ := measurable_raoProjectionQ_comp x hτ w γ hΘ_compact hM_cont hθ_meas hθ_mem
  have hK : Measurable fun ω ↦ logLogisticKMatrix x τ w γ (θ_tilde ω) :=
    ((continuous_logLogisticKMatrix x hτ γ).comp
      (continuous_const.prodMk continuous_id)).measurable.comp hθ_meas
  simp_rw [raoVarianceMatrix_def]
  exact measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hQ) hK) hQ

private lemma measurable_toLp_mulVec_score {σ : Type*} [Finite σ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (K : Fin I → ℕ) (γ : ℝ)
    {Q : DeviceSample K → Matrix σ (Fin (J + 1) ⊕ Fin (J + 1)) ℝ} (hQ : Measurable Q)
    {θ_tilde : DeviceSample K → ParamSpace J} (hθ : Measurable θ_tilde) :
    Measurable fun ω : DeviceSample K ↦
      (toLp 2 (Q ω *ᵥ (normalizedScoreVec x τ K (failureCount K ω) γ (θ_tilde ω)).ofLp) :
        EuclideanSpace ℝ σ) := by
  have hU := measurable_normalizedScoreVec x hτ K γ hθ
  refine (PiLp.continuous_toLp 2 (fun _ : σ ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun s _ ↦
    (measurable_matrix_elem hQ j s).mul ((PiLp.continuous_apply 2 _ s).measurable.comp hU)

/-- Measurability of `ω ↦ wmdpRaoStat x τ K (failureCount K ω) γ M (θ_tilde ω)`. -/
theorem measurable_wmdpRaoStat (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) (γ : ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_tilde : DeviceSample K → ParamSpace J} (hθ_meas : Measurable θ_tilde)
    (hθ_mem : ∀ ω, θ_tilde ω ∈ Θ) :
    Measurable fun ω : DeviceSample K ↦
      wmdpRaoStat x τ K (failureCount K ω) γ M (θ_tilde ω) := by
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  have hV := measurable_raoVarianceMatrix x hτ w γ hΘ_compact hM_cont hθ_meas hθ_mem
  have hv := measurable_toLp_mulVec_score x hτ K γ
    (measurable_matrix_transpose
      (measurable_raoProjectionQ_comp x hτ w γ hΘ_compact hM_cont hθ_meas hθ_mem)) hθ_meas
  simp_rw [wmdpRaoStat_def]
  exact (measurable_mahalanobisForm_comp hV hv).const_mul (totalDevices K : ℝ)

/-- Measurability of `ω ↦ mleRaoStat x τ K (failureCount K ω) M (θ_tilde ω)`. -/
theorem measurable_mleRaoStat (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ}
    (hτ : ∀ i, 0 < τ i) (K : Fin I → ℕ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    {θ_tilde : DeviceSample K → ParamSpace J} (hθ_meas : Measurable θ_tilde)
    (hθ_mem : ∀ ω, θ_tilde ω ∈ Θ) :
    Measurable fun ω : DeviceSample K ↦
      mleRaoStat x τ K (failureCount K ω) M (θ_tilde ω) := by
  let w : Fin I → ℝ := fun i ↦ (K i : ℝ) / (totalDevices K : ℝ)
  have hV : Measurable fun ω ↦ mleRaoVarianceMatrix x τ w M (θ_tilde ω) := by
    have heq : (fun ω ↦ mleRaoVarianceMatrix x τ w M (θ_tilde ω)) =
        fun ω ↦ (mleWaldVarianceMatrix x τ w M (θ_tilde ω))⁻¹ := by
      ext ω j k; rw [mleRaoVarianceMatrix_def, mleWaldVarianceMatrix_def]
    rw [heq]; exact measurable_matrix_inv.comp
      (measurable_mleWaldVarianceMatrix x hτ w hΘ_compact hM_cont hθ_meas hθ_mem)
  have hQ : Measurable fun ω ↦
      raoProjectionQ (logLogisticFisherMatrix x τ w (θ_tilde ω)) (M (θ_tilde ω)) := by
    simp_rw [← logLogisticJMatrix_zero_eq_fisher]
    exact measurable_raoProjectionQ_comp x hτ w 0 hΘ_compact hM_cont hθ_meas hθ_mem
  simp_rw [mleRaoStat_def]
  exact (measurable_mahalanobisForm_comp hV
    (measurable_toLp_mulVec_score x hτ K 0 (measurable_matrix_transpose hQ) hθ_meas)).const_mul _

end RaoDefinitionsAndRegularity

/-! ### 3. Restricted Score and Null Chi-Squared Limits (`\label{result:rao}` & `\label{distrRao}`)
-/

section RestrictedScoreAndNullAsymptotics

/-- Central limit theorem for `√K_m • normalizedScoreVec ... θ₀` at fixed `θ₀`. -/
theorem tendstoInDistribution_normalizedScoreVec {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {w : Fin I → ℝ} (γ : ℝ) (θ₀ : ParamSpace J)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i))) :
    TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) •
        normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀)
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (logLogisticKMatrix x τ w γ θ₀)) := by
  have hclt := tendstoInDistribution_paramDPDScoreVec
    (p := modelFailureProb x τ) (grad := modelFailureGrad x τ)
    (fun θ i ↦ ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩)
    (θ₀ := θ₀) (w := w) γ K hK_pos hKtot hw
  rw [logLogisticKMatrix_eq_dpdKMatrix]
  refine hclt.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  ext a
  simp [normalizedScoreVec_def, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ,
    paramDPDScoreVec_def, modelSurvivalProb_def]

private lemma tendstoInDistribution_matrix_gaussian {Ω : ℕ → Type*}
    [∀ m_idx, MeasurableSpace (Ω m_idx)] {P : (m_idx : ℕ) → Measure (Ω m_idx)}
    [∀ m_idx, IsProbabilityMeasure (P m_idx)] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {X : (m_idx : ℕ) → Ω m_idx → EuclideanSpace ℝ α}
    {S : Matrix α α ℝ} (hS : S.PosSemidef) (A : Matrix β α ℝ)
    {T : Matrix β β ℝ} (hT : A * S * A.transpose = T)
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ α → EuclideanSpace ℝ α) P
      (multivariateGaussian 0 S)) :
    TendstoInDistribution (fun m_idx ω ↦ toLp 2 (A *ᵥ (X m_idx ω).ofLp))
      atTop (id : EuclideanSpace ℝ β → EuclideanSpace ℝ β) P (multivariateGaussian 0 T) := by
  let L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hcomp := hX.continuous_comp (g := fun v ↦ L v) L.continuous
  have hmap : (multivariateGaussian 0 S).map (fun v ↦ L v) = multivariateGaussian 0 T := by
    have hfun : (fun v ↦ L v) = fun v ↦ A.toEuclideanLin v + 0 := by ext v b; simp [L]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hS A 0, map_zero, add_zero, hT]
  have hcomp' : TendstoInDistribution (fun m_idx ω ↦ toLp 2 (A *ᵥ (X m_idx ω).ofLp))
      atTop (fun v ↦ L v) P (multivariateGaussian 0 S) :=
    hcomp.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ by ext b; simp [L, Matrix.toLpLin_apply])
      (Eventually.of_forall fun _ ↦ rfl)
  have hpm : (⟨(multivariateGaussian 0 S).map (fun v ↦ L v), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ β)) = ⟨(multivariateGaussian 0 T).map id,
        inferInstance⟩ := by
    ext1; change (multivariateGaussian 0 S).map (fun v ↦ L v) = (multivariateGaussian 0 T).map id
    rw [Measure.map_id, hmap]
  exact ⟨hcomp'.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp'.tendsto⟩

private lemma normalizedScoreVec_eq_neg_mulVec_multiplier_of_interior_unit
    {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (K : Fin I → ℕ) (hK_pos : ∀ i, 0 < K i) (hKtot_pos : 0 < totalDevices K)
    (n : Fin I → ℕ) {Θ : Set (ParamSpace J)} {γ : ℝ} (hγ : 0 ≤ γ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    (hm_deriv : ∀ θ ∈ interior Θ,
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
    {θ_tilde : ParamSpace J} (hθ_in : θ_tilde ∈ interior Θ) (hm_eq : m θ_tilde = 0)
    (hMM_u : IsUnit ((M θ_tilde).transpose * M θ_tilde).det)
    (hθ_opt : if γ = 0 then IsMinOn (weightedKL x τ K n) (restrictedParamSet Θ m) θ_tilde
      else IsMinOn (weightedDPDCore x τ K n γ) (restrictedParamSet Θ m) θ_tilde) :
    normalizedScoreVec x τ K n γ θ_tilde =
      -toLp 2 ((M θ_tilde) *ᵥ (rwmdpMultiplierHat x τ K n γ M θ_tilde).ofLp) := by
  have hMinj_θ : ∀ v : ρ → ℝ, (M θ_tilde) *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    have h := congrArg (fun u ↦
      ((M θ_tilde).transpose * M θ_tilde)⁻¹ *ᵥ ((M θ_tilde).transpose *ᵥ u)) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hMM_u, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.mulVec_zero] at h
  obtain ⟨lam, hlam⟩ := exists_lagrangeMultiplier_of_isMinOn_restricted x hτ K n hK_pos
    hKtot_pos hγ hM_cont hm_deriv hθ_in hm_eq hMinj_θ hθ_opt
  rw [normalizedScoreVec_def]
  exact eq_neg_of_add_eq_zero_left (rwmdpMultiplierHat_eq_of_kkt x τ K n γ M hMM_u hlam).2

private lemma nhds_kkt_regular {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ)
    {w : Fin I → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (γ : ℝ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ} (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0) :
    {p : (Fin I → ℝ) × ParamSpace J | p.2 ∈ interior Θ ∧
      IsUnit (logLogisticJMatrix x τ p.1 γ p.2).det ∧
      IsUnit ((M p.2).transpose * M p.2).det ∧
      IsUnit ((M p.2).transpose * (logLogisticJMatrix x τ p.1 γ p.2)⁻¹ * M p.2).det} ∈
      𝓝 (w, θ₀) := by
  have hM_at : ContinuousAt M θ₀ :=
    ((hM_cont.mono interior_subset).continuousWithinAt hθ₀_int).continuousAt
      (isOpen_interior.mem_nhds hθ₀_int)
  have hM_p : ContinuousAt (fun p : (Fin I → ℝ) × ParamSpace J ↦ M p.2) (w, θ₀) :=
    hM_at.comp continuous_snd.continuousAt
  have hJinv_p : ContinuousAt (fun p : (Fin I → ℝ) × ParamSpace J ↦
      (logLogisticJMatrix x τ p.1 γ p.2)⁻¹) (w, θ₀) := by
    rw [← continuousWithinAt_univ]
    exact continuousWithinAt_matrix_inv_prod
      (continuous_logLogisticJMatrix x hτ γ).continuousWithinAt hJ_unit
  have hMM₀ := posDef_transpose_mul_mul
    (Matrix.PosDef.one :
      (1 : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ).PosDef) hM_inj
  rw [Matrix.mul_one] at hMM₀
  have hJ₀ := (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ₀).mpr hJ_unit
  have hMJM₀ := posDef_transpose_mul_inv_mul hJ₀ hM_inj
  have h1 : {p : (Fin I → ℝ) × ParamSpace J | p.2 ∈ interior Θ} ∈ 𝓝 (w, θ₀) :=
    (isOpen_interior.preimage continuous_snd).mem_nhds hθ₀_int
  have h2 : {p : (Fin I → ℝ) × ParamSpace J |
      (logLogisticJMatrix x τ p.1 γ p.2).det ≠ 0} ∈ 𝓝 (w, θ₀) :=
    (continuous_logLogisticJMatrix x hτ γ).matrix_det.continuousAt.preimage_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds (isUnit_iff_ne_zero.mp hJ_unit))
  have h3 : {p : (Fin I → ℝ) × ParamSpace J | ((M p.2).transpose * M p.2).det ≠ 0} ∈ 𝓝 (w, θ₀) :=
    (continuous_id.matrix_det.continuousAt.comp
      (continuousAt_matrix_mul (continuous_matrix_transpose.continuousAt.comp hM_p)
        hM_p)).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hMM₀.det_pos.ne')
  have h4 : {p : (Fin I → ℝ) × ParamSpace J |
      ((M p.2).transpose * (logLogisticJMatrix x τ p.1 γ p.2)⁻¹ * M p.2).det ≠ 0} ∈ 𝓝 (w, θ₀) :=
    (continuous_id.matrix_det.continuousAt.comp (continuousAt_matrix_mul
      (continuousAt_matrix_mul (continuous_matrix_transpose.continuousAt.comp hM_p) hJinv_p)
      hM_p)).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hMJM₀.det_pos.ne')
  filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
  exact ⟨hp1, isUnit_iff_ne_zero.mpr hp2, isUnit_iff_ne_zero.mpr hp3, isUnit_iff_ne_zero.mpr hp4⟩

section GeneralRestrictedNull

variable {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
  (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
  {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
  {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
  (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
  {m : ParamSpace J → EuclideanSpace ℝ ρ}
  {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
  (hm0 : m θ₀ = 0) (hM_cont : ContinuousOn M Θ)
  (hm_deriv : ∀ θ ∈ interior Θ,
    HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
  (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
  (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
  (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
  (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
    (𝓝 (w i)))
  {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
  (hθ_meas : ∀ m_idx, Measurable (θ_tilde m_idx))
  (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)
  (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0))
  (hθ_opt : ∀ m_idx ω, if γ = 0 then
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω)
    else
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))

include hτ hΘ_compact hθ₀_int hγ hJ_unit hm0 hM_cont hm_deriv hM_inj hK_pos hKtot hw
  hθ_meas hθ_mem hθ_cons hθ_opt

private lemma tendstoInDistribution_neg_rwmdpMultiplierHat :
    TendstoInDistribution
      (fun m_idx ω ↦ -(√(totalDevices (K m_idx) : ℝ) •
        rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)))
      atTop (id : EuclideanSpace ℝ ρ → EuclideanSpace ℝ ρ)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (raoVarianceMatrix x τ w γ M θ₀)) := by
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
  have hΔ₀ := tendstoInDistribution_matrix_gaussian
    (posSemidef_logLogisticKMatrix x τ hw_nn hτ γ θ₀) Q₀.transpose
    (by rw [Matrix.transpose_transpose, ← raoVarianceMatrix_def])
    (tendstoInDistribution_normalizedScoreVec x hτ γ θ₀ K hK_pos hKtot hw)
  have hbah := (tendsto_bahadur_rwmdp_and_multiplier x hτ hΘ_compact hθ₀_int hγ hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons hθ_opt).2
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hΔ₀
    (fun m_idx ↦ ((measurable_const_smul _).comp
      (measurable_rwmdpMultiplierHat x hτ (K m_idx) γ hΘ_compact hM_cont (hθ_meas m_idx)
        fun ω ↦ (hθ_mem m_idx ω).1)).neg.aemeasurable)
    fun ε hε ↦ (hbah ε hε).congr fun m_idx ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, dist_eq_norm]
  rw [show -(√(totalDevices (K m_idx) : ℝ) •
      rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)) -
      toLp 2 (Q₀.transpose *ᵥ (√(totalDevices (K m_idx) : ℝ) •
        normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀).ofLp) =
    -(√(totalDevices (K m_idx) : ℝ) •
      rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω) +
      toLp 2 (Q₀.transpose *ᵥ (√(totalDevices (K m_idx) : ℝ) •
        normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀).ofLp)) by abel,
    norm_neg, normalizedScoreVec_def]

/-- Repaired asymptotic Gaussian distribution of `√K_m • normalizedScoreVec ... (θ_tilde m ω)`,
with covariance `M(θ₀) Q_γ(θ₀)ᵀ K_γ(θ₀) Q_γ(θ₀) M(θ₀)ᵀ`. -/
theorem tendstoInDistribution_restricted_normalizedScoreVec :
    let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
    TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) •
        normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω))
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0
        ((M θ₀) * Q₀.transpose * logLogisticKMatrix x τ w γ θ₀ * Q₀ * (M θ₀).transpose)) := by
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let V₀ := raoVarianceMatrix x τ w γ M θ₀
  let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
  let Cov_rest := (M θ₀) * Q₀.transpose * logLogisticKMatrix x τ w γ θ₀ * Q₀ * (M θ₀).transpose
  have hY := tendstoInDistribution_neg_rwmdpMultiplierHat x hτ hΘ_compact hθ₀_int hγ hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons hθ_opt
  let W : (m_idx : ℕ) → DeviceSample (K m_idx) → ↥Θ :=
    fun m_idx ω ↦ ⟨θ_tilde m_idx ω, (hθ_mem m_idx ω).1⟩
  let θ₀_sub : ↥Θ := ⟨θ₀, interior_subset hθ₀_int⟩
  let g : EuclideanSpace ℝ ρ × ↥Θ → ParamSpace J := fun p ↦ toLp 2 ((M p.2.1) *ᵥ p.1.ofLp)
  have hg_cont : Continuous g := by
    have hM_sub : Continuous (fun p : EuclideanSpace ℝ ρ × ↥Θ ↦ M p.2.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hM_cont).comp continuous_snd
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_id.matrix_elem s j).comp hM_sub).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_fst)
  have hW_meas (m_idx : ℕ) : Measurable (W m_idx) := (hθ_meas m_idx).subtype_mk
  have hprod := hY.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := W) (c := θ₀_sub) hg_cont
    (fun m_idx ↦ (hW_meas m_idx).aemeasurable) hθ_cons
  have hV₀_psd := (posDef_raoVarianceMatrix x hw_nn hτ γ hJ_unit hM_inj).posSemidef
  have hmap : (multivariateGaussian 0 V₀).map (fun z : EuclideanSpace ℝ ρ ↦ g (z, θ₀_sub)) =
      multivariateGaussian 0 Cov_rest := by
    have hfun : (fun z : EuclideanSpace ℝ ρ ↦ g (z, θ₀_sub)) =
        fun z ↦ (M θ₀).toEuclideanLin z + 0 := by ext z s; simp [g, θ₀_sub, Matrix.toLpLin_apply]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hV₀_psd (M θ₀) 0,
      map_zero, add_zero]
    congr 1; dsimp only [V₀, Cov_rest, Q₀]; rw [raoVarianceMatrix_def]; simp only [Matrix.mul_assoc]
  have hpm : (⟨(multivariateGaussian 0 V₀).map (fun z : EuclideanSpace ℝ ρ ↦ g (id z, θ₀_sub)),
      inferInstance⟩ : ProbabilityMeasure (ParamSpace J)) =
      ⟨(multivariateGaussian 0 Cov_rest).map id, inferInstance⟩ := by
    ext1
    change (multivariateGaussian 0 V₀).map (fun z ↦ g (z, θ₀_sub)) =
      (multivariateGaussian 0 Cov_rest).map id
    rw [Measure.map_id, hmap]
  have hprod_id : TendstoInDistribution (fun m_idx ω ↦ g (-
      (√(totalDevices (K m_idx) : ℝ) • rwmdpMultiplierHat x τ (K m_idx)
        (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)), W m_idx ω))
      atTop (id : ParamSpace J → ParamSpace J) _ (multivariateGaussian 0 Cov_rest) :=
    ⟨hprod.forall_aemeasurable, aemeasurable_id, hpm ▸ hprod.tendsto⟩
  obtain ⟨U_set, hU_mem, V_set, hV_mem, hUV⟩ := mem_nhds_prod_iff.mp
    (nhds_kkt_regular x hτ hθ₀_int hw_nn γ hJ_unit hM_cont hM_inj)
  have hw_mem := mem_of_mem_nhds hU_mem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hprod_id
    (fun m_idx ↦ ((measurable_const_smul _).comp
      (measurable_normalizedScoreVec x hτ (K m_idx) γ (hθ_meas m_idx))).aemeasurable)
    fun ε _ ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun m_idx ↦ measureReal_mono fun ω hω ↦ ?_) (hθ_cons δ hδ_pos)
  change δ ≤ dist (θ_tilde m_idx ω) θ₀
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨hθ_in, _, hMM_u, _⟩ := hUV (Set.mk_mem_prod hw_mem (hball (Metric.mem_ball.mpr hlt)))
  have hkkt := normalizedScoreVec_eq_neg_mulVec_multiplier_of_interior_unit x hτ (K m_idx)
    (hK_pos m_idx) (hKtot_pos m_idx) (failureCount (K m_idx) ω) hγ hM_cont hm_deriv hθ_in
    (hθ_mem m_idx ω).2 hMM_u (hθ_opt m_idx ω)
  have heq : √(totalDevices (K m_idx) : ℝ) •
      normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω) =
      g (-(√(totalDevices (K m_idx) : ℝ) • rwmdpMultiplierHat x τ (K m_idx)
        (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)), W m_idx ω) := by
    rw [hkkt]; ext s; simp [g, W, Matrix.mulVec_neg, Matrix.mulVec_smul]
  simp only [Set.mem_ofPred_eq, heq, dist_self] at hω; linarith

/-- Asymptotic Gaussian law of the `Q_γ(θ₀)ᵀ`-projected restricted score. -/
theorem tendstoInDistribution_proj_restricted_normalizedScoreVec :
    let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
    TendstoInDistribution
      (fun m_idx ω ↦ toLp 2 (Q₀.transpose *ᵥ (√(totalDevices (K m_idx) : ℝ) •
        normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω)).ofLp))
      atTop (id : EuclideanSpace ℝ ρ → EuclideanSpace ℝ ρ)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (Q₀.transpose * logLogisticKMatrix x τ w γ θ₀ * Q₀)) := by
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  let J₀ := logLogisticJMatrix x τ w γ θ₀
  let K₀ := logLogisticKMatrix x τ w γ θ₀
  let Q₀ := raoProjectionQ J₀ (M θ₀)
  have hJ₀ := (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ₀).mpr hJ_unit
  have hMJM := isUnit_iff_ne_zero.mpr (posDef_transpose_mul_inv_mul hJ₀ hM_inj).det_pos.ne'
  have hMTQ : (M θ₀).transpose * Q₀ = 1 := transpose_mul_raoProjectionQ J₀ (M θ₀) hMJM
  have hQTM : Q₀.transpose * M θ₀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose hMTQ
  have hCov_psd : ((M θ₀) * Q₀.transpose * K₀ * Q₀ * (M θ₀).transpose).PosSemidef := by
    have h := (posSemidef_logLogisticKMatrix x τ hw_nn hτ γ θ₀).mul_mul_conjTranspose_same
      ((M θ₀) * Q₀.transpose)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose] at h
    simpa only [Matrix.mul_assoc] using h
  refine tendstoInDistribution_matrix_gaussian hCov_psd Q₀.transpose ?_
    (tendstoInDistribution_restricted_normalizedScoreVec x hτ hΘ_compact hθ₀_int hγ hJ_unit
      hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons hθ_opt)
  rw [Matrix.transpose_transpose]
  have hassoc : Q₀.transpose * ((M θ₀) * Q₀.transpose * K₀ * Q₀ * (M θ₀).transpose) * Q₀ =
      (Q₀.transpose * M θ₀) * Q₀.transpose * K₀ * Q₀ * ((M θ₀).transpose * Q₀) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hQTM, hMTQ, Matrix.one_mul, Matrix.mul_one]

/-- Oracle Rao quadratic form chi-squared convergence under fixed `(Q_γ(θ₀), K_γ(θ₀))`. -/
theorem tendstoInDistribution_oracleRaoStat :
    let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
    WaldChiSqLimit ρ x τ hτ θ₀ K (fun m_idx ω ↦ (totalDevices (K m_idx) : ℝ) *
      mahalanobisForm (Q₀.transpose * logLogisticKMatrix x τ w γ θ₀ * Q₀)
        (toLp 2 (Q₀.transpose *ᵥ (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
          (θ_tilde m_idx ω)).ofLp))) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  let V₀ := raoVarianceMatrix x τ w γ M θ₀
  have hV₀ := posDef_raoVarianceMatrix x hw_nn hτ γ hJ_unit hM_inj
  have hproj := tendstoInDistribution_proj_restricted_normalizedScoreVec x hτ hΘ_compact hθ₀_int
    hγ hJ_unit hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons hθ_opt
  have hrao := tendstoInDistribution_raoScoreStat_chiSquared hV₀ hproj HasLaw.id
    (I_hat := fun _ _ ↦ V₀) (fun _ _ _ ↦ aemeasurable_const)
    (fun j k ε hε ↦ tendsto_const_nhds.congr fun m_idx ↦ by
      have hemp : {ω : DeviceSample (K m_idx) | ε ≤ |V₀ j k - V₀ j k|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hge ↦ by
          simp only [Set.mem_ofPred_eq, sub_self, abs_zero] at hge; linarith
      rw [hemp, measureReal_empty])
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))
  refine hrao.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [V₀]; rw [raoScoreStat_eq_mahalanobisForm, raoVarianceMatrix_def]
  have hsmul : (toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)).transpose *ᵥ
        (√(totalDevices (K m_idx) : ℝ) • normalizedScoreVec x τ (K m_idx)
          (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω)).ofLp) : EuclideanSpace ℝ ρ) =
      √(totalDevices (K m_idx) : ℝ) • toLp 2
        ((raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)).transpose *ᵥ
          (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ
            (θ_tilde m_idx ω)).ofLp) := by ext j; simp [Matrix.mulVec_smul]
  rw [hsmul, mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem tendstoInDistribution_wmdpRaoStat_of_consistent :
    WaldChiSqLimit ρ x τ hτ θ₀ K (fun m_idx ω ↦
      wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let r : ℕ → ℝ := fun m_idx ↦ √(totalDevices (K m_idx) : ℝ)
  let w_m : ℕ → Fin I → ℝ := fun m_idx i ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)
  let V₀ := raoVarianceMatrix x τ w γ M θ₀
  have hJ₀ := (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ₀).mpr hJ_unit
  have hMJM_unit := isUnit_iff_ne_zero.mpr (posDef_transpose_mul_inv_mul hJ₀ hM_inj).det_pos.ne'
  have hV₀ := posDef_raoVarianceMatrix x hw_nn hτ γ hJ_unit hM_inj
  have hY := tendstoInDistribution_neg_rwmdpMultiplierHat x hτ hΘ_compact hθ₀_int hγ hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hθ_cons hθ_opt
  let Δ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → EuclideanSpace ℝ ρ := fun m_idx ω ↦
    r m_idx • toLp 2 ((raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
      (M (θ_tilde m_idx ω))).transpose *ᵥ
      (normalizedScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ (θ_tilde m_idx ω)).ofLp)
  have hΔ_meas (m_idx : ℕ) : AEMeasurable (Δ_hat m_idx) (P m_idx) :=
    ((measurable_const_smul (r m_idx)).comp (measurable_toLp_mulVec_score x hτ (K m_idx) γ
      (measurable_matrix_transpose (measurable_raoProjectionQ_comp x hτ (w_m m_idx) γ hΘ_compact
        hM_cont (hθ_meas m_idx) fun ω ↦ (hθ_mem m_idx ω).1)) (hθ_meas m_idx))).aemeasurable
  obtain ⟨U, hU_mem, V_set, hV_mem, hUV⟩ := mem_nhds_prod_iff.mp
    (nhds_kkt_regular x hτ hθ₀_int hw_nn γ hJ_unit hM_cont hM_inj)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  have hΔ_hat : TendstoInDistribution Δ_hat atTop (id : EuclideanSpace ℝ ρ → EuclideanSpace ℝ ρ) P
      (multivariateGaussian 0 V₀) := by
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hY hΔ_meas fun ε _ ↦
      squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hθ_cons δ hδ_pos)
    filter_upwards [(tendsto_pi_nhds.mpr hw).eventually hU_mem] with m_idx hm_U
    refine measureReal_mono fun ω hω ↦ ?_
    change δ ≤ dist (θ_tilde m_idx ω) θ₀
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨hθ_in, _, hMM_u, hMJM_u⟩ := hUV (Set.mk_mem_prod hm_U (hball (Metric.mem_ball.mpr hlt)))
    have hkkt := normalizedScoreVec_eq_neg_mulVec_multiplier_of_interior_unit x hτ (K m_idx)
      (hK_pos m_idx) (hKtot_pos m_idx) (failureCount (K m_idx) ω) hγ hM_cont hm_deriv hθ_in
      (hθ_mem m_idx ω).2 hMM_u (hθ_opt m_idx ω)
    have hQTM_m : (raoProjectionQ (logLogisticJMatrix x τ (w_m m_idx) γ (θ_tilde m_idx ω))
        (M (θ_tilde m_idx ω))).transpose * M (θ_tilde m_idx ω) = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
        congrArg Matrix.transpose (transpose_mul_raoProjectionQ _ _ hMJM_u)
    have hΔ_eq : Δ_hat m_idx ω = -(r m_idx • rwmdpMultiplierHat x τ (K m_idx)
        (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)) := by
      dsimp only [Δ_hat]; rw [hkkt]; ext j
      simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hQTM_m, Matrix.one_mulVec]
    simp only [Set.mem_ofPred_eq, hΔ_eq, r, dist_self] at hω; linarith
  let I_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → Matrix ρ ρ ℝ := fun m_idx ω ↦
    raoVarianceMatrix x τ (w_m m_idx) γ M (θ_tilde m_idx ω)
  have hI_meas (m_idx : ℕ) (j k : ρ) : AEMeasurable (fun ω ↦ I_hat m_idx ω j k) (P m_idx) :=
    (measurable_matrix_elem (measurable_raoVarianceMatrix x hτ (w_m m_idx) γ hΘ_compact hM_cont
      (hθ_meas m_idx) fun ω ↦ (hθ_mem m_idx ω).1) j k).aemeasurable
  have hI_conv (j k : ρ) (ε : ℝ) (hε : 0 < ε) :=
    tendsto_measureReal_matrix_entry_sub_ge_of_continuousWithinAt_prod K hw
      (fun m_idx ω ↦ (hθ_mem m_idx ω).1) hθ_cons
      (continuousWithinAt_raoVarianceMatrix_prod x hτ w γ θ₀ hJ_unit hMJM_unit hM_cont
        (interior_subset hθ₀_int)) j k hε
  have hrao := tendstoInDistribution_raoScoreStat_chiSquared hV₀ hΔ_hat HasLaw.id hI_meas
    hI_conv (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))
  refine hrao.congr (fun m_idx ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [Δ_hat, r, I_hat, w_m]
  rw [raoScoreStat_eq_mahalanobisForm, wmdpRaoStat_def, mahalanobisForm_smul,
    Real.sq_sqrt (Nat.cast_nonneg _)]

end GeneralRestrictedNull

section ParametricNullCalibration

variable {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
  (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
  {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
  (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ} {m : ParamSpace J → EuclideanSpace ℝ ρ}
  {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
  (hident : ∀ θ ∈ restrictedParamSet Θ m,
    (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
  (hm0 : m θ₀ = 0) (hm_cont : ContinuousOn m Θ) (hM_cont : ContinuousOn M Θ)
  (hm_deriv : ∀ θ ∈ interior Θ,
    HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
  (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
  (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
  (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
  (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
    (𝓝 (w i)))
  {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
  (hθ_meas : ∀ m_idx, Measurable (θ_tilde m_idx))
  (hθ_mem : ∀ m_idx ω, θ_tilde m_idx ω ∈ restrictedParamSet Θ m)

include hτ hΘ_compact hθ₀_int hident hm0 hm_cont hM_cont hm_deriv hM_inj hK_pos hKtot hw
  hθ_meas hθ_mem

/-- Null chi-squared asymptotic distribution of the RWMDPDE Rao-type test statistic (`0 < γ`). -/
theorem tendstoInDistribution_wmdpRaoStat {γ : ℝ} (hγ : 0 < γ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hθ_min : ∀ m_idx ω, IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
      (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K (fun m_idx ω ↦
      wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)) :=
  tendstoInDistribution_wmdpRaoStat_of_consistent x hτ hΘ_compact hθ₀_int hγ.le hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem
    (fun _ hε ↦ tendsto_measureReal_dist_ge_rwmdpMinimizer x hτ hΘ_compact hm_cont
      ⟨interior_subset hθ₀_int, hm0⟩ hident hγ K hK_pos hKtot hw hθ_mem hθ_min hε)
    fun m_idx ω ↦ by simp only [hγ.ne', ↓reduceIte]; exact hθ_min m_idx ω

/-- Asymptotic level-`α` calibration for the RWMDPDE Rao-type test (`0 < γ`). -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_wmdpRaoStat [Nonempty ρ] {γ : ℝ} (hγ : 0 < γ)
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hθ_min : ∀ m_idx ω, IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
      (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        wmdpRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)})
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr Fintype.card_pos) hα₀ hα₁
    (tendstoInDistribution_wmdpRaoStat x hτ hΘ_compact hθ₀_int hident hm0 hm_cont hM_cont
      hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hγ hJ_unit hθ_min)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))

/-- Null chi-squared limit for `mleRaoStat` (`γ = 0`) at restricted `weightedKL` minimizers. -/
theorem tendstoInDistribution_mleRaoStat_of_klMinimizer
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    (hθ_min : ∀ m_idx ω, IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω))
      (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K (fun m_idx ω ↦
      mleRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) M (θ_tilde m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hw_nn := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_unit : IsUnit (logLogisticJMatrix x τ w 0 θ₀).det := by
    rwa [logLogisticJMatrix_zero_eq_fisher]
  have hcons := fun ε (hε : 0 < ε) ↦ tendsto_measureReal_dist_ge_rwmdpKLMinimizer x hτ hΘ_compact
    hm_cont ⟨interior_subset hθ₀_int, hm0⟩ hident K hK_pos hKtot hw hθ_mem hθ_min hε
  have hw_dist := tendstoInDistribution_wmdpRaoStat_of_consistent x hτ hΘ_compact hθ₀_int le_rfl
    hJ_unit hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hcons
    fun m_idx ω ↦ by simp only [↓reduceIte]; exact hθ_min m_idx ω
  obtain ⟨U, hU_mem, V_set, hV_mem, hUV⟩ := mem_nhds_prod_iff.mp
    (nhds_kkt_regular x hτ hθ₀_int hw_nn 0 hJ_unit hM_cont hM_inj)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV_mem
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hw_dist
    (fun m_idx ↦ (measurable_mleRaoStat x hτ (K m_idx) hΘ_compact hM_cont (hθ_meas m_idx)
      fun ω ↦ (hθ_mem m_idx ω).1).aemeasurable)
    fun _ _ ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hcons δ hδ_pos)
  filter_upwards [(tendsto_pi_nhds.mpr hw).eventually hU_mem] with m_idx hm_U
  refine measureReal_mono fun ω hω ↦ ?_
  change δ ≤ dist (θ_tilde m_idx ω) θ₀
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨_, hJu, _, hMJMu⟩ := hUV (Set.mk_mem_prod hm_U (hball (Metric.mem_ball.mpr hlt)))
  rw [logLogisticJMatrix_zero_eq_fisher] at hJu hMJMu
  have heq := wmdpRaoStat_zero_eq_mleRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) M
    (θ_tilde m_idx ω) hτ hJu hMJMu
  simp only [Set.mem_ofPred_eq, heq, dist_self] at hω; linarith

/-- Null chi-squared limit for `mleRaoStat` (`γ = 0`) at restricted log-likelihood maximizers. -/
theorem tendstoInDistribution_mleRaoStat
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    WaldChiSqLimit ρ x τ hτ θ₀ K (fun m_idx ω ↦
      mleRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) M (θ_tilde m_idx ω)) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  classical
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  have hex_kl (m_idx : ℕ) := exists_measurable_rwmdpKLMinimizer x hτ hΘ_compact hm_cont
    ⟨interior_subset hθ₀_int, hm0⟩ (K m_idx)
  let θ_tilde' (m_idx : ℕ) (ω : DeviceSample (K m_idx)) : ParamSpace J :=
    if ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i then
      θ_tilde m_idx ω else (hex_kl m_idx).choose ω
  have hgood (m_idx : ℕ) :
      MeasurableSet {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} := by
    rw [show {ω : DeviceSample (K m_idx) | ∀ i, failureCount (K m_idx) ω i ≤ K m_idx i} =
        ⋂ i : Fin I, (fun ω ↦ failureCount (K m_idx) ω i) ⁻¹' Set.Iic (K m_idx i) by ext; simp]
    exact MeasurableSet.iInter fun i ↦ (measurable_failureCount_apply (K m_idx) i) measurableSet_Iic
  have hdist' := tendstoInDistribution_mleRaoStat_of_klMinimizer x hτ hΘ_compact hθ₀_int hident
    hm0 hm_cont hM_cont hm_deriv hM_inj K hK_pos hKtot hw (θ_tilde := θ_tilde')
    (fun m_idx ↦ Measurable.ite (hgood m_idx) (hθ_meas m_idx) (hex_kl m_idx).choose_spec.1)
    (fun m_idx ω ↦ by
      dsimp only [θ_tilde']; split_ifs
      exacts [hθ_mem m_idx ω, (hex_kl m_idx).choose_spec.2.1 ω])
    hI_unit (fun m_idx ω ↦ by
      dsimp only [θ_tilde']; split_ifs with hle
      · exact (isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL x τ (K m_idx)
          (failureCount (K m_idx) ω) hτ (hK_pos m_idx) hle (hKtot_pos m_idx)
          (restrictedParamSet Θ m) (θ_tilde m_idx ω)).mp (hθ_max m_idx ω)
      · exact (hex_kl m_idx).choose_spec.2.2 ω)
  refine hdist'.congr (fun m_idx ↦ ?_) EventuallyEq.rfl
  filter_upwards [ae_failureCount_le p_unit (K m_idx)] with ω hω
  simp only [θ_tilde', ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)]

/-- Asymptotic level-`α` calibration for the MLE Rao score test (`γ = 0`). -/
theorem tendsto_measureReal_gt_chiSquaredQuantile_mleRaoStat [Nonempty ρ]
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | (chiSquaredMeasure (Fintype.card ρ)).quantile (1 - α) <
        mleRaoStat x τ (K m_idx) (failureCount (K m_idx) ω) M (θ_tilde m_idx ω)})
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure (Fintype.card ρ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  exact tendsto_measureReal_gt_chiSquaredQuantile (Nat.cast_pos.mpr Fintype.card_pos) hα₀ hα₁
    (tendstoInDistribution_mleRaoStat x hτ hΘ_compact hθ₀_int hident hm0 hm_cont hM_cont
      hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hI_unit hθ_max)
    (HasLaw.id : HasLaw (id : ℝ → ℝ) (chiSquaredMeasure (Fintype.card ρ))
      (chiSquaredMeasure (Fintype.card ρ)))

end ParametricNullCalibration

end RestrictedScoreAndNullAsymptotics

end Papers.arxiv_2502_20467

end
