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

public import Papers.arxiv_2502_20467.RestrictedMultiplierConsistency

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Augmented Bahadur Representation and RWMDPDE Asymptotic Normality

This module formalizes the augmented Bahadur linearization and asymptotic normality results for
the restricted minimum density power divergence estimator (RWMDPDE) and its Lagrange multiplier
from Section 5.2 of González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`):

1. `tendsto_bahadur_rwmdp_and_multiplier`: joint Bahadur representation of both
   `√K_m • (θ̃_m ω - θ₀) + P_γ(θ₀) (K_m⁻¹/² • U_γ(θ₀))` and
   `√K_m • rwmdpMultiplierHat ... (θ̃_m ω) + Q_γ(θ₀)ᵀ (K_m⁻¹/² • U_γ(θ₀))`.
2. `tendstoInDistribution_rwmdpMinimizer`: RWMDPDE Theorem, Part (b) (`γ > 0`), showing
   `√K_m • (θ̃_m - θ₀) → N(0, P_γ(θ₀) K_γ(θ₀) P_γ(θ₀))`.
3. `tendstoInDistribution_rwmdpKLMinimizer` and `tendstoInDistribution_rwmdpMLE`: restricted
   weighted-KL (`γ = 0`) and restricted MLE asymptotic normality with repaired covariance
   `S(θ₀) = I_F(θ₀)⁻¹ (I_F(θ₀) - M(θ₀) (M(θ₀)ᵀ I_F(θ₀)⁻¹ M(θ₀))⁻¹ M(θ₀)ᵀ) I_F(θ₀)⁻¹`.

## Main declarations

* `Papers.arxiv_2502_20467.tendsto_bahadur_rwmdp_and_multiplier`
* `Papers.arxiv_2502_20467.tendstoInDistribution_rwmdpMinimizer`
* `Papers.arxiv_2502_20467.tendstoInDistribution_rwmdpKLMinimizer`
* `Papers.arxiv_2502_20467.tendstoInDistribution_rwmdpMLE`

## Source correspondence

* Section 5.2: RWMDPDE Theorem part (b) and Restricted MLE Corollary.

## Formalization Notes

* In the MLE Corollary (`γ = 0`), the paper omits the inner `I_F(θ₀)` factor in `S(θ₀)`;
  `tendstoInDistribution_rwmdpMLE` proves convergence to the repaired covariance
  `mleRestrictedCovMatrix x τ w M θ₀ = P₀(θ₀)`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

section RestrictedAsymptotics

private lemma hasFDerivAt_augKKTMap {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ)
    {w : Fin I → ℝ} {γ : ℝ}
    (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
    (hJ_symm : (logLogisticJMatrix x τ w γ θ₀).transpose = logLogisticJMatrix x τ w γ θ₀)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hm_deriv : ∀ θ ∈ interior Θ,
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
    (hMJM_unit : IsUnit ((M θ₀).transpose * (logLogisticJMatrix x τ w γ θ₀)⁻¹ * M θ₀).det) :
    HasFDerivAt
      (fun z : ParamSpace J × EuclideanSpace ℝ ρ ↦
        (paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ z.1 +
          toLp 2 ((M z.1) *ᵥ z.2.ofLp), m z.1))
      (augKKTEquiv (logLogisticJMatrix x τ w γ θ₀) (M θ₀) hJ_unit hJ_symm hMJM_unit :
        (ParamSpace J × EuclideanSpace ℝ ρ) →L[ℝ] (ParamSpace J × EuclideanSpace ℝ ρ))
      (θ₀, 0) := by
  have h1 : HasFDerivAt
      (fun z : ParamSpace J × EuclideanSpace ℝ ρ ↦
        paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ z.1)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)).comp
        (ContinuousLinearMap.fst ℝ (ParamSpace J) (EuclideanSpace ℝ ρ))) (θ₀, 0) :=
    HasFDerivAt.comp (θ₀, (0 : EuclideanSpace ℝ ρ))
      (g := paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀)
      (hasFDerivAt_logLogisticPopScore x hτ w γ θ₀) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 : HasFDerivAt
      (fun z : ParamSpace J × EuclideanSpace ℝ ρ ↦ toLp 2 ((M z.1) *ᵥ z.2.ofLp))
      ((LinearMap.toContinuousLinearMap (M θ₀).toEuclideanLin).comp
        (ContinuousLinearMap.snd ℝ (ParamSpace J) (EuclideanSpace ℝ ρ))) (θ₀, 0) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hM_at : ContinuousAt M θ₀ :=
      ((hM_cont.mono interior_subset).continuousWithinAt hθ₀_int).continuousAt
        (isOpen_interior.mem_nhds hθ₀_int)
    let η₀ := c / (1 + (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ))
    have hη₀_pos : 0 < η₀ := div_pos hc (by positivity)
    have hM_close : ∀ᶠ h in 𝓝 (0 : ParamSpace J × EuclideanSpace ℝ ρ),
        ∀ s j, |M (θ₀ + h.1) s j - M θ₀ s j| ≤ η₀ := by
      have h1_nhds : ∀ᶠ h₁ in 𝓝 (0 : ParamSpace J),
          ∀ s j, |M (θ₀ + h₁) s j - M θ₀ s j| ≤ η₀ := by
        refine eventually_all.mpr fun s ↦ eventually_all.mpr fun j ↦ ?_
        have hcomp : ContinuousAt (fun h₁ : ParamSpace J ↦ M (θ₀ + h₁) s j) 0 := by
          have ha : ContinuousAt (fun θ : ParamSpace J ↦ M θ s j) (θ₀ + 0) := by
            simpa only [add_zero, Function.comp_def, id_eq] using
              (continuous_id.matrix_elem s j).continuousAt.comp hM_at
          exact ha.comp (continuous_const.add continuous_id).continuousAt
        refine (Metric.tendsto_nhds.mp hcomp) η₀ hη₀_pos |>.mono fun h₁ hh ↦ ?_
        have hh' : dist (M (θ₀ + h₁) s j) (M θ₀ s j) < η₀ := by simpa only [add_zero] using hh
        rw [Real.dist_eq] at hh'; exact hh'.le
      exact (continuous_fst.continuousAt (x := (0 : ParamSpace J × EuclideanSpace ℝ ρ))).eventually
        h1_nhds
    filter_upwards [hM_close] with h hh
    simp only [Prod.fst_add, Prod.snd_add, zero_add, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    change ‖toLp 2 ((M (θ₀ + h.1)) *ᵥ h.2.ofLp) -
        toLp 2 ((M θ₀) *ᵥ (0 : EuclideanSpace ℝ ρ).ofLp) -
        (M θ₀).toEuclideanLin h.2‖ ≤ c * ‖h‖
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero]
    have hdiff : toLp 2 ((M (θ₀ + h.1)) *ᵥ h.2.ofLp) - (M θ₀).toEuclideanLin h.2 =
        toLp 2 ((M (θ₀ + h.1) - M θ₀) *ᵥ h.2.ofLp) := by
      ext s; simp [Matrix.toLpLin_apply, Matrix.sub_mulVec]
    rw [hdiff]
    have hnorm_sq : ‖toLp 2 ((M (θ₀ + h.1) - M θ₀) *ᵥ h.2.ofLp)‖ ^ 2 ≤ (c * ‖h‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcomp_le (s : Fin (J + 1) ⊕ Fin (J + 1)) :
          ‖((M (θ₀ + h.1) - M θ₀) *ᵥ h.2.ofLp) s‖ ≤ (Fintype.card ρ : ℝ) * η₀ * ‖h‖ := by
        rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
        change |∑ j : ρ, (M (θ₀ + h.1) s j - M θ₀ s j) * h.2 j| ≤
          (Fintype.card ρ : ℝ) * η₀ * ‖h‖
        calc
          |∑ j : ρ, (M (θ₀ + h.1) s j - M θ₀ s j) * h.2 j|
              ≤ ∑ j : ρ, |M (θ₀ + h.1) s j - M θ₀ s j| * |h.2 j| := by
                simpa only [abs_mul] using
                  Finset.abs_sum_le_sum_abs
                    (fun j : ρ ↦ (M (θ₀ + h.1) s j - M θ₀ s j) * h.2 j) Finset.univ
          _ ≤ ∑ _j : ρ, η₀ * ‖h‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                have hj_le : |h.2 j| ≤ ‖h‖ :=
                  (PiLp.norm_apply_le h.2 j).trans (norm_snd_le h)
                exact mul_le_mul (hh s j) hj_le (abs_nonneg _) hη₀_pos.le
          _ = (Fintype.card ρ : ℝ) * η₀ * ‖h‖ := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hprod_le : (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) *
          ((Fintype.card ρ : ℝ) * η₀) ^ 2 ≤ c ^ 2 := by
        let N : ℝ := Fintype.card (Fin (J + 1) ⊕ Fin (J + 1))
        let R : ℝ := Fintype.card ρ
        have hN1 : 1 ≤ N := by
          dsimp only [N]; simp only [Fintype.card_sum, Fintype.card_fin, Nat.one_le_cast]; omega
        have hR0 : 0 ≤ R := Nat.cast_nonneg _
        have hden_pos : 0 < (1 + N * R) ^ 2 := by positivity
        have hη_eq : N * (R * η₀) ^ 2 = c ^ 2 * (N * R ^ 2) / (1 + N * R) ^ 2 := by
          dsimp only [η₀, N, R]
          field_simp [show (1 : ℝ) + (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) *
            (Fintype.card ρ : ℝ) ≠ 0 by positivity]
        change N * (R * η₀) ^ 2 ≤ c ^ 2
        rw [hη_eq, div_le_iff₀ hden_pos]
        have hNR : N * R ^ 2 ≤ (1 + N * R) ^ 2 := by
          have : 0 ≤ N * (N - 1) * R ^ 2 :=
            mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hN1)) (sq_nonneg R)
          nlinarith
        nlinarith [sq_nonneg c]
      calc
        ∑ s : Fin (J + 1) ⊕ Fin (J + 1), ‖((M (θ₀ + h.1) - M θ₀) *ᵥ h.2.ofLp) s‖ ^ 2
            ≤ ∑ _s : Fin (J + 1) ⊕ Fin (J + 1), ((Fintype.card ρ : ℝ) * η₀ * ‖h‖) ^ 2 :=
              Finset.sum_le_sum fun s _ ↦ sq_le_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
                exact hcomp_le s)
        _ = ((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) *
              ((Fintype.card ρ : ℝ) * η₀) ^ 2) * ‖h‖ ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (c * ‖h‖) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg ‖h‖)
              linarith [show c ^ 2 * ‖h‖ ^ 2 = (c * ‖h‖) ^ 2 by ring]
    have habs := sq_le_sq.mp hnorm_sq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hc.le (norm_nonneg h))] at habs
  have h3 : HasFDerivAt (fun z : ParamSpace J × EuclideanSpace ℝ ρ ↦ m z.1)
      ((LinearMap.toContinuousLinearMap (M θ₀).transpose.toEuclideanLin).comp
        (ContinuousLinearMap.fst ℝ (ParamSpace J) (EuclideanSpace ℝ ρ))) (θ₀, 0) :=
    HasFDerivAt.comp (θ₀, (0 : EuclideanSpace ℝ ρ)) (hm_deriv θ₀ hθ₀_int)
      (hasFDerivAt_fst (𝕜 := ℝ))
  refine ((h1.add h2).prodMk h3).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z ↦
    Prod.ext (PiLp.ext fun a ↦ ?_) (PiLp.ext fun a ↦ ?_)
  · simp [augKKTEquiv_apply]
  · simp [augKKTEquiv_apply]

private lemma augKKTEst_eq_zero_of_interior_unit {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (K : Fin I → ℕ) (hK_pos : ∀ i, 0 < K i) (hKtot_pos : 0 < totalDevices K)
    (n : Fin I → ℕ) {Θ : Set (ParamSpace J)} {γ : ℝ} (hγ : 0 ≤ γ)
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hm_deriv : ∀ θ ∈ interior Θ,
      HasFDerivAt m (LinearMap.toContinuousLinearMap (M θ).transpose.toEuclideanLin) θ)
    {θ_tilde : ParamSpace J} (hθ_in : θ_tilde ∈ interior Θ) (hm_eq : m θ_tilde = 0)
    (hMM_u : IsUnit ((M θ_tilde).transpose * M θ_tilde).det)
    (hθ_opt : if γ = 0 then
        IsMinOn (weightedKL x τ K n) (restrictedParamSet Θ m) θ_tilde
      else
        IsMinOn (weightedDPDCore x τ K n γ) (restrictedParamSet Θ m) θ_tilde) :
    ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_tilde +
      toLp 2 ((M θ_tilde) *ᵥ (rwmdpMultiplierHat x τ K n γ M θ_tilde).ofLp), m θ_tilde) = 0 := by
  have hMinj_θ : ∀ v : ρ → ℝ, (M θ_tilde) *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h := congrArg (fun u : Fin (J + 1) ⊕ Fin (J + 1) → ℝ ↦
      ((M θ_tilde).transpose * M θ_tilde)⁻¹ *ᵥ ((M θ_tilde).transpose *ᵥ u)) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hMM_u, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.mulVec_zero] at h
  obtain ⟨lam, hlam⟩ := exists_lagrangeMultiplier_of_isMinOn_restricted x hτ K n hK_pos
    hKtot_pos hγ hM_cont hm_deriv hθ_in hm_eq hMinj_θ hθ_opt
  have hkkt := (rwmdpMultiplierHat_eq_of_kkt x τ K n γ M hMM_u hlam).2
  ext a
  · exact congrArg (fun v : ParamSpace J ↦ v a) hkkt
  · exact congrArg (fun v : EuclideanSpace ℝ ρ ↦ v a) hm_eq

/-- **Joint Bahadur representation of the RWMDPDE and Lagrange multiplier estimator**:
under `H₀ : m(θ₀) = 0` (`θ₀ ∈ interior Θ`), both
`√K_m • (θ_tilde m ω - θ₀) + P_γ(θ₀) (K_m⁻¹/² • U_γ(θ₀))` and
`√K_m • rwmdpMultiplierHat ... (θ_tilde m ω) + Q_γ(θ₀)ᵀ (K_m⁻¹/² • U_γ(θ₀))` converge to `0`
in probability. -/
theorem tendsto_bahadur_rwmdp_and_multiplier {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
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
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0))
    (hθ_opt : ∀ m_idx ω,
      if γ = 0 then
        IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω))
          (restrictedParamSet Θ m) (θ_tilde m_idx ω)
      else
        IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
          (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    let p_unit : Fin I → unitInterval := fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
    let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
      altSampleMeasure p_unit (K m_idx)
    let r : ℕ → ℝ := fun m_idx ↦ √(totalDevices (K m_idx) : ℝ)
    let P₀ := rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
    let Q₀ := raoProjectionQ (logLogisticJMatrix x τ w γ θ₀) (M θ₀)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖r m_idx • (θ_tilde m_idx ω - θ₀) +
        P₀.toEuclideanLin (r m_idx • ((totalDevices (K m_idx) : ℝ)⁻¹ •
          logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀))‖})
      atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖r m_idx • rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M
          (θ_tilde m_idx ω) +
        toLp 2 (Q₀.transpose *ᵥ (r m_idx • ((totalDevices (K m_idx) : ℝ)⁻¹ •
          logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀)).ofLp)‖})
      atTop (𝓝 0)) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let r : ℕ → ℝ := fun m_idx ↦ √(totalDevices (K m_idx) : ℝ)
  let J₀ := logLogisticJMatrix x τ w γ θ₀
  let K₀ := logLogisticKMatrix x τ w γ θ₀
  have hJ₀_psd : J₀.PosSemidef := posSemidef_logLogisticJMatrix x τ hw_nn hτ γ θ₀
  have hJ₀_pos : J₀.PosDef :=
    (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ γ θ₀).mpr hJ_unit
  have hJ₀_symm : J₀.transpose = J₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hJ₀_psd.isHermitian.eq
  have hMJM_pos : ((M θ₀).transpose * J₀⁻¹ * M θ₀).PosDef :=
    posDef_transpose_mul_inv_mul hJ₀_pos hM_inj
  have hMJM_unit : IsUnit ((M θ₀).transpose * J₀⁻¹ * M θ₀).det :=
    isUnit_iff_ne_zero.mpr hMJM_pos.det_pos.ne'
  let V_aug := augKKTEquiv J₀ (M θ₀) hJ_unit hJ₀_symm hMJM_unit
  let Ψ : ParamSpace J → ParamSpace J :=
    paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀
  let Ψ_est : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J → ParamSpace J :=
    fun m_idx ω θ ↦ (totalDevices (K m_idx) : ℝ)⁻¹ •
      logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ
  let Ψ_aug : ParamSpace J × EuclideanSpace ℝ ρ → ParamSpace J × EuclideanSpace ℝ ρ :=
    fun z ↦ (Ψ z.1 + toLp 2 ((M z.1) *ᵥ z.2.ofLp), m z.1)
  let Ψ_aug_est : (m_idx : ℕ) → DeviceSample (K m_idx) →
      ParamSpace J × EuclideanSpace ℝ ρ → ParamSpace J × EuclideanSpace ℝ ρ :=
    fun m_idx ω z ↦ (Ψ_est m_idx ω z.1 + toLp 2 ((M z.1) *ᵥ z.2.ofLp), m z.1)
  have hΨ_aug0 : Ψ_aug (θ₀, 0) = 0 := by
    ext a
    · simp [Ψ_aug, Ψ, paramDPDPopScore_def]
    · simp [Ψ_aug, hm0]
  have hΨ_aug_deriv : HasFDerivAt Ψ_aug (V_aug :
      (ParamSpace J × EuclideanSpace ℝ ρ) →L[ℝ] (ParamSpace J × EuclideanSpace ℝ ρ)) (θ₀, 0) :=
    hasFDerivAt_augKKTMap x hτ hθ₀_int hJ_unit hJ₀_symm hM_cont hm_deriv hMJM_unit
  have hMM₀_pos : ((M θ₀).transpose * M θ₀).PosDef := by
    simpa only [Matrix.mul_one] using
      posDef_transpose_mul_mul
        (Matrix.PosDef.one :
          (1 : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ).PosDef)
        hM_inj
  have hMM_open : IsOpen {θ : ParamSpace J | θ ∈ interior Θ ∧
      IsUnit ((M θ).transpose * M θ).det} := by
    rw [Metric.isOpen_iff]
    intro θ ⟨hθ_in, hθ_u⟩
    have hM_at : ContinuousAt M θ :=
      ((hM_cont.mono interior_subset).continuousWithinAt hθ_in).continuousAt
        (isOpen_interior.mem_nhds hθ_in)
    have hMM_at : ContinuousAt (fun y : ParamSpace J ↦ (M y).transpose * M y) θ :=
      continuousAt_matrix_mul (continuous_matrix_transpose.continuousAt.comp hM_at) hM_at
    have hcont_det : ContinuousAt (fun y : ParamSpace J ↦ ((M y).transpose * M y).det) θ :=
      continuous_id.matrix_det.continuousAt.comp hMM_at
    have hne_nhds : {y : ParamSpace J | ((M y).transpose * M y).det ≠ 0} ∈ 𝓝 θ :=
      hcont_det.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds
        (isUnit_iff_ne_zero.mp hθ_u))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_interior.mem_nhds hθ_in) hne_nhds)
    refine ⟨δ, hδ, fun y hy ↦ ⟨(hball hy).1, isUnit_iff_ne_zero.mpr (hball hy).2⟩⟩
  have hgood_nhds : {θ : ParamSpace J | θ ∈ interior Θ ∧
      IsUnit ((M θ).transpose * M θ).det} ∈ 𝓝 θ₀ :=
    hMM_open.mem_nhds ⟨hθ₀_int, isUnit_iff_ne_zero.mpr hMM₀_pos.det_pos.ne'⟩
  obtain ⟨δ_good, hδ_good_pos, hball_good⟩ := Metric.mem_nhds_iff.mp hgood_nhds
  let μ_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → EuclideanSpace ℝ ρ := fun m_idx ω ↦
    rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)
  let z_hat : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J × EuclideanSpace ℝ ρ :=
    fun m_idx ω ↦ (θ_tilde m_idx ω, μ_hat m_idx ω)
  have hμ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖μ_hat m_idx ω‖}) atTop (𝓝 0) :=
    tendsto_measureReal_rwmdpMultiplierHat x hτ hθ₀_int γ hM_cont hM_inj K hK_pos hKtot hw
      hθ_cons
  have hz_meas : ∀ m_idx, AEMeasurable (z_hat m_idx) (P m_idx) := fun m_idx ↦
    ((hθ_meas m_idx).prodMk (measurable_rwmdpMultiplierHat x hτ (K m_idx) γ hΘ_compact
      hM_cont (hθ_meas m_idx) (fun ω ↦ (hθ_mem m_idx ω).1))).aemeasurable
  have hz_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖z_hat m_idx ω - (θ₀, 0)‖}) atTop (𝓝 0) := by
    intro ε hε
    rw [Metric.tendsto_nhds]; intro η hη
    have hc1 : ∀ᶠ m_idx in atTop, (P m_idx).real {ω | ε ≤ ‖θ_tilde m_idx ω - θ₀‖} < η / 2 := by
      simpa only [dist_eq_norm] using (hθ_cons ε hε).eventually (gt_mem_nhds (half_pos hη))
    have hc2 : ∀ᶠ m_idx in atTop, (P m_idx).real {ω | ε ≤ ‖μ_hat m_idx ω‖} < η / 2 :=
      (hμ_cons ε hε).eventually (gt_mem_nhds (half_pos hη))
    filter_upwards [hc1, hc2] with m_idx h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ ‖z_hat m_idx ω - (θ₀, 0)‖} ⊆
        {ω | ε ≤ ‖θ_tilde m_idx ω - θ₀‖} ∪ {ω | ε ≤ ‖μ_hat m_idx ω‖} := by
      intro ω hω
      change ε ≤ max ‖θ_tilde m_idx ω - θ₀‖ ‖μ_hat m_idx ω - 0‖ at hω
      rw [sub_zero, le_max_iff] at hω
      exact hω
    exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))
  have hz_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε ≤ ‖r m_idx • Ψ_aug_est m_idx ω (z_hat m_idx ω)‖}) atTop (𝓝 0) := by
    intro ε _hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m_idx ↦ measureReal_mono ?_)
      (hθ_cons δ_good hδ_good_pos)
    intro ω hω
    change δ_good ≤ dist (θ_tilde m_idx ω) θ₀
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨hθ_in, hMM_u⟩ := hball_good (Metric.mem_ball.mpr hlt)
    have h0 := augKKTEst_eq_zero_of_interior_unit x hτ (K m_idx) (hK_pos m_idx)
      (hKtot_pos m_idx) (failureCount (K m_idx) ω) hγ hM_cont hm_deriv hθ_in
      (hθ_mem m_idx ω).2 hMM_u (hθ_opt m_idx ω)
    change ε ≤ ‖r m_idx • Ψ_aug_est m_idx ω (z_hat m_idx ω)‖ at hω
    rw [show Ψ_aug_est m_idx ω (z_hat m_idx ω) = 0 from h0, smul_zero, norm_zero] at hω
    linarith
  have hz_equicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | ε * ((r m_idx)⁻¹ + ‖z_hat m_idx ω - (θ₀, 0)‖) ≤
        ‖(Ψ_aug_est m_idx ω (z_hat m_idx ω) - Ψ_aug (z_hat m_idx ω)) -
          (Ψ_aug_est m_idx ω (θ₀, 0) - Ψ_aug (θ₀, 0))‖}) atTop (𝓝 0) := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m_idx ↦ measureReal_mono ?_)
      (tendsto_measureReal_logLogisticScoreVec_equicont x hτ γ K hK_pos hKtot hw
        (fun ε' hε' ↦ by simpa only [dist_eq_norm] using hθ_cons ε' hε') ε hε)
    intro ω hω
    have hdiff_eq : (Ψ_aug_est m_idx ω (z_hat m_idx ω) - Ψ_aug (z_hat m_idx ω)) -
        (Ψ_aug_est m_idx ω (θ₀, 0) - Ψ_aug (θ₀, 0)) =
        ((Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
          (Ψ_est m_idx ω θ₀ - Ψ θ₀), (0 : EuclideanSpace ℝ ρ)) := by
      ext a <;> simp [Ψ_aug_est, Ψ_aug, z_hat]
    have hnorm_eq : ‖(Ψ_aug_est m_idx ω (z_hat m_idx ω) - Ψ_aug (z_hat m_idx ω)) -
        (Ψ_aug_est m_idx ω (θ₀, 0) - Ψ_aug (θ₀, 0))‖ =
        ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
          (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖ := by
      rw [hdiff_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hnorm_le : ‖θ_tilde m_idx ω - θ₀‖ ≤ ‖z_hat m_idx ω - (θ₀, 0)‖ :=
      norm_fst_le (z_hat m_idx ω - (θ₀, 0))
    change ε * ((r m_idx)⁻¹ + ‖z_hat m_idx ω - (θ₀, 0)‖) ≤ _ at hω
    change ε * ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤ _
    rw [← hnorm_eq]
    nlinarith [hε.le]
  have hclt := tendstoInDistribution_paramDPDScoreVec
    (p := modelFailureProb x τ) (grad := modelFailureGrad x τ)
    (fun θ i ↦ ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩)
    (θ₀ := θ₀) (w := w) γ K hK_pos hKtot hw
  have hCLT_aug : TendstoInDistribution (fun m_idx ω ↦ r m_idx • Ψ_aug_est m_idx ω (θ₀, 0))
      atTop (fun v : ParamSpace J ↦ (v, (0 : EuclideanSpace ℝ ρ))) P
      (multivariateGaussian 0
        (dpdKMatrix w (modelFailureProb x τ θ₀) (modelFailureGrad x τ θ₀) γ)) := by
    have hmap := hclt.continuous_comp (g := fun v : ParamSpace J ↦ (v, (0 : EuclideanSpace ℝ ρ)))
      (continuous_id.prodMk continuous_const)
    refine hmap.congr (fun m_idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    ext a
    · simp [r, Ψ_aug_est, Ψ_est, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ,
        paramDPDScoreVec_def, modelSurvivalProb_def]
    · simp [Ψ_aug_est, hm0]
  have hV_symm (u : ParamSpace J × EuclideanSpace ℝ ρ) :
      V_aug.symm u =
        ((rwmdpProjMatrixP J₀ (M θ₀)).toEuclideanLin u.1 +
          toLp 2 ((raoProjectionQ J₀ (M θ₀)) *ᵥ u.2.ofLp),
          toLp 2 ((raoProjectionQ J₀ (M θ₀)).transpose *ᵥ u.1.ofLp) -
            toLp 2 ((((M θ₀).transpose * J₀⁻¹ * M θ₀)⁻¹) *ᵥ u.2.ofLp)) := rfl
  have hbah_prod := (bahadur_representation_and_tendstoInDistribution (V := V_aug)
    (Real.tendsto_sqrt_atTop.comp hKtot) hΨ_aug0 hΨ_aug_deriv hz_meas hz_cons hz_approx
    hz_equicont hCLT_aug).1
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m_idx ↦ measureReal_mono ?_)
      (hbah_prod ε hε)
    intro ω hω
    have h1_le := norm_fst_le (r m_idx • (z_hat m_idx ω - (θ₀, 0)) +
      V_aug.symm (r m_idx • Ψ_aug_est m_idx ω (θ₀, 0)))
    have hf_eq : (r m_idx • (z_hat m_idx ω - (θ₀, 0)) +
        V_aug.symm (r m_idx • Ψ_aug_est m_idx ω (θ₀, 0))).1 =
        r m_idx • (θ_tilde m_idx ω - θ₀) +
          (rwmdpProjMatrixP J₀ (M θ₀)).toEuclideanLin (r m_idx • Ψ_est m_idx ω θ₀) := by
      rw [hV_symm]
      ext s; simp [Ψ_aug_est, z_hat, hm0]
    rw [hf_eq] at h1_le
    exact hω.trans h1_le
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m_idx ↦ measureReal_mono ?_)
      (hbah_prod ε hε)
    intro ω hω
    have h2_le := norm_snd_le (r m_idx • (z_hat m_idx ω - (θ₀, 0)) +
      V_aug.symm (r m_idx • Ψ_aug_est m_idx ω (θ₀, 0)))
    have hs_eq : (r m_idx • (z_hat m_idx ω - (θ₀, 0)) +
        V_aug.symm (r m_idx • Ψ_aug_est m_idx ω (θ₀, 0))).2 =
        r m_idx • μ_hat m_idx ω +
          toLp 2 ((raoProjectionQ J₀ (M θ₀)).transpose *ᵥ (r m_idx • Ψ_est m_idx ω θ₀).ofLp) := by
      rw [hV_symm]
      ext j; simp [Ψ_aug_est, z_hat, hm0]
    rw [hs_eq] at h2_le
    exact hω.trans h2_le

private lemma tendstoInDistribution_neg_proj_scoreVec {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {θ₀ : ParamSpace J} {w : Fin I → ℝ} (γ : ℝ)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    (P₀ : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ)
    (hP_symm : P₀.transpose = P₀)
    {Cov : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ}
    (hCov : P₀ * logLogisticKMatrix x τ w γ θ₀ * P₀ = Cov) :
    TendstoInDistribution
      (fun m_idx ω ↦ (-P₀.toEuclideanLin) (√(totalDevices (K m_idx) : ℝ) •
        ((totalDevices (K m_idx) : ℝ)⁻¹ •
          logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀)))
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 Cov) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hK_psd := posSemidef_logLogisticKMatrix x τ hw_nn hτ γ θ₀
  have hclt := tendstoInDistribution_paramDPDScoreVec
    (p := modelFailureProb x τ) (grad := modelFailureGrad x τ)
    (fun θ i ↦ ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩)
    (θ₀ := θ₀) (w := w) γ K hK_pos hKtot hw
  let L := -P₀
  have hcomp := hclt.continuous_comp (g := fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v)
    (LinearMap.toContinuousLinearMap (-P₀.toEuclideanLin)).continuous
  have hmap : (multivariateGaussian 0 (logLogisticKMatrix x τ w γ θ₀)).map
      (fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v) = multivariateGaussian 0 Cov := by
    have hfun : (fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v) =
        fun v ↦ L.toEuclideanLin v + 0 := by ext v a; simp [L]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian 0 hK_psd L 0, map_zero, add_zero]
    congr 1
    change (-P₀) * logLogisticKMatrix x τ w γ θ₀ * (-P₀).transpose = Cov
    rw [Matrix.transpose_neg, hP_symm, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    exact hCov
  have hpm : (⟨(multivariateGaussian 0 (logLogisticKMatrix x τ w γ θ₀)).map
      (fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v), inferInstance⟩ :
      ProbabilityMeasure (ParamSpace J)) =
      ⟨(multivariateGaussian 0 Cov).map id, inferInstance⟩ := by
    ext1
    change (multivariateGaussian 0 (logLogisticKMatrix x τ w γ θ₀)).map
        (fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v) =
      (multivariateGaussian 0 Cov).map id
    rw [Measure.map_id]
    exact hmap
  have hcomp' : TendstoInDistribution
      (fun m_idx ω ↦ (-P₀.toEuclideanLin) (√(totalDevices (K m_idx) : ℝ) •
        ((totalDevices (K m_idx) : ℝ)⁻¹ •
           logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ₀)))
      atTop (fun v : ParamSpace J ↦ (-P₀.toEuclideanLin) v)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (logLogisticKMatrix x τ w γ θ₀)) := by
    rw [logLogisticKMatrix_eq_dpdKMatrix]
    refine hcomp.congr (fun m_idx ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply]
    congr 3
    ext a
    simp [logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ, paramDPDScoreVec_def,
      modelSurvivalProb_def]
  exact ⟨hcomp'.forall_aemeasurable, aemeasurable_id, hpm ▸ hcomp'.tendsto⟩

/-- **RWMDPDE Theorem, Part (b) (`γ > 0`)**: under `H₀ : m(θ₀) = 0`,
`√K_m • (θ̃_m - θ₀)` converges in distribution to `N(0, rwmdpCovMatrix x τ w γ M θ₀)`. -/
theorem tendstoInDistribution_rwmdpMinimizer {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hident : ∀ θ ∈ restrictedParamSet Θ m,
      (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
    {γ : ℝ} (hγ : 0 < γ) (hJ_unit : IsUnit (logLogisticJMatrix x τ w γ θ₀).det)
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
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedDPDCore x τ (K m_idx) (failureCount (K m_idx) ω) γ)
        (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) • (θ_tilde m_idx ω - θ₀))
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (rwmdpCovMatrix x τ w γ M θ₀)) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_psd := posSemidef_logLogisticJMatrix x τ hw_nn hτ γ θ₀
  have hJ_symm : (logLogisticJMatrix x τ w γ θ₀).transpose =
      logLogisticJMatrix x τ w γ θ₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hJ_psd.isHermitian.eq
  have hP_symm := transpose_rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ₀) (M θ₀) hJ_symm
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_rwmdpMinimizer x hτ hΘ_compact hm_cont
      ⟨interior_subset hθ₀_int, hm0⟩ hident hγ K hK_pos hKtot hw hθ_mem hθ_min hε
  have hbah := (tendsto_bahadur_rwmdp_and_multiplier x hτ hΘ_compact hθ₀_int hγ.le hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hcons
    (fun m_idx ω ↦ by simp only [hγ.ne', ↓reduceIte]; exact hθ_min m_idx ω)).1
  have hlim := tendstoInDistribution_neg_proj_scoreVec x hτ (θ₀ := θ₀) γ K hK_pos hKtot hw
    (rwmdpProjMatrixP (logLogisticJMatrix x τ w γ θ₀) (M θ₀)) hP_symm rfl
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hlim
    (fun m_idx ↦ (measurable_const_smul _).comp_aemeasurable
      ((hθ_meas m_idx).sub_const θ₀).aemeasurable)
    fun ε hε ↦ (hbah ε hε).congr fun m_idx ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, dist_eq_norm, LinearMap.neg_apply, sub_neg_eq_add]

/-- **Restricted weighted-KL minimizer (`γ = 0`) asymptotic normality**: under `H₀ : m(θ₀) = 0`,
`√K_m • (θ̃_0 - θ₀)` converges in distribution to `N(0, mleRestrictedCovMatrix x τ w M θ₀)`. -/
theorem tendstoInDistribution_rwmdpKLMinimizer {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hident : ∀ θ ∈ restrictedParamSet Θ m,
      (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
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
    (hθ_min : ∀ m_idx ω,
      IsMinOn (weightedKL x τ (K m_idx) (failureCount (K m_idx) ω))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) • (θ_tilde m_idx ω - θ₀))
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (mleRestrictedCovMatrix x τ w M θ₀)) := by
  have hw_nn : ∀ i, 0 ≤ w i := weight_nonneg_of_tendsto hK_pos hKtot hw
  have hJ_unit : IsUnit (logLogisticJMatrix x τ w 0 θ₀).det := by
    rwa [logLogisticJMatrix_zero_eq_fisher]
  have hI_pos : (logLogisticFisherMatrix x τ w θ₀).PosDef := by
    have hJ_pos := (posDef_logLogisticJMatrix_iff_isUnit_det x τ hw_nn hτ 0 θ₀).mpr hJ_unit
    rwa [← logLogisticJMatrix_zero_eq_fisher]
  have hMIM_unit : IsUnit ((M θ₀).transpose * (logLogisticFisherMatrix x τ w θ₀)⁻¹ * M θ₀).det :=
    isUnit_iff_ne_zero.mpr (posDef_transpose_mul_inv_mul hI_pos hM_inj).det_pos.ne'
  have hJ_psd := posSemidef_logLogisticJMatrix x τ hw_nn hτ 0 θ₀
  have hJ_symm : (logLogisticJMatrix x τ w 0 θ₀).transpose =
      logLogisticJMatrix x τ w 0 θ₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hJ_psd.isHermitian.eq
  have hP_symm := transpose_rwmdpProjMatrixP (logLogisticJMatrix x τ w 0 θ₀) (M θ₀) hJ_symm
  have hS_eq := rwmdpCovMatrix_zero_eq_mleRestrictedCovMatrix x hτ w M θ₀ hI_unit hMIM_unit
  have hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_rwmdpKLMinimizer x hτ hΘ_compact hm_cont
      ⟨interior_subset hθ₀_int, hm0⟩ hident K hK_pos hKtot hw hθ_mem hθ_min hε
  have hbah := (tendsto_bahadur_rwmdp_and_multiplier x hτ hΘ_compact hθ₀_int le_rfl hJ_unit
    hm0 hM_cont hm_deriv hM_inj K hK_pos hKtot hw hθ_meas hθ_mem hcons
    (fun m_idx ω ↦ by simp only [↓reduceIte]; exact hθ_min m_idx ω)).1
  have hlim := tendstoInDistribution_neg_proj_scoreVec x hτ (θ₀ := θ₀) 0 K hK_pos hKtot hw
    (rwmdpProjMatrixP (logLogisticJMatrix x τ w 0 θ₀) (M θ₀)) hP_symm hS_eq
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hlim
    (fun m_idx ↦ (measurable_const_smul _).comp_aemeasurable
      ((hθ_meas m_idx).sub_const θ₀).aemeasurable)
    fun ε hε ↦ (hbah ε hε).congr fun m_idx ↦ ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, dist_eq_norm, LinearMap.neg_apply, sub_neg_eq_add]

/-- **Repaired Restricted MLE Corollary (`γ = 0`)**: under `H₀ : m(θ₀) = 0`, any sequence of
restricted maximum likelihood estimators maximizing `Real.log (altLikelihood ...)` on
`restrictedParamSet Θ m` satisfies `√K_m • (θ̃_MLE - θ₀) → N(0, mleRestrictedCovMatrix x τ w M θ₀)`
where `mleRestrictedCovMatrix = I_F⁻¹ (I_F - M (Mᵀ I_F⁻¹ M)⁻¹ Mᵀ) I_F⁻¹`. -/
theorem tendstoInDistribution_rwmdpMLE {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ) {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ}
    {m : ParamSpace J → EuclideanSpace ℝ ρ}
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hident : ∀ θ ∈ restrictedParamSet Θ m,
      (∀ i, 0 < w i → modelFailureProb x τ θ i = modelFailureProb x τ θ₀ i) → θ = θ₀)
    (hI_unit : IsUnit (logLogisticFisherMatrix x τ w θ₀).det)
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
    (hθ_max : ∀ m_idx ω,
      IsMaxOn (fun θ ↦ Real.log (altLikelihood x τ (K m_idx) (failureCount (K m_idx) ω) θ))
        (restrictedParamSet Θ m) (θ_tilde m_idx ω)) :
    TendstoInDistribution
      (fun m_idx ω ↦ √(totalDevices (K m_idx) : ℝ) • (θ_tilde m_idx ω - θ₀))
      atTop (id : ParamSpace J → ParamSpace J)
      (fun m_idx ↦ altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx))
      (multivariateGaussian 0 (mleRestrictedCovMatrix x τ w M θ₀)) := by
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
  have hdist' := tendstoInDistribution_rwmdpKLMinimizer x hτ hΘ_compact hθ₀_int hident
    hI_unit hm0 hm_cont hM_cont hm_deriv hM_inj K hK_pos hKtot hw (θ_tilde := θ_tilde')
    (fun m_idx ↦ Measurable.ite (hgood m_idx) (hθ_meas m_idx) (hex_kl m_idx).choose_spec.1)
    (fun m_idx ω ↦ by
      dsimp only [θ_tilde']; split_ifs
      exacts [hθ_mem m_idx ω, (hex_kl m_idx).choose_spec.2.1 ω])
    (fun m_idx ω ↦ by
      dsimp only [θ_tilde']; split_ifs with hle
      · exact (isMaxOn_log_altLikelihood_iff_isMinOn_weightedKL x τ (K m_idx)
          (failureCount (K m_idx) ω) hτ (hK_pos m_idx) hle (hKtot_pos m_idx)
          (restrictedParamSet Θ m) (θ_tilde m_idx ω)).mp (hθ_max m_idx ω)
      · exact (hex_kl m_idx).choose_spec.2.2 ω)
  refine hdist'.congr (fun m_idx ↦ ?_) EventuallyEq.rfl
  filter_upwards [ae_failureCount_le p_unit (K m_idx)] with ω hω
  dsimp only [θ_tilde']
  simp only [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω)]

end RestrictedAsymptotics

end Papers.arxiv_2502_20467

end
