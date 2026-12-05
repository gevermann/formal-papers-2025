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

public import Papers.arxiv_2502_20467.RestrictedEstimators

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.MEstimator
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Score Equicontinuity, Jacobian Derivative, and Lagrange Multiplier Consistency

This module provides the analytical and probabilistic bridges connecting the restricted WMDPDE
(`RestrictedEstimators.lean`) to the augmented Bahadur linearization (`RestrictedAsymptotics.lean`)
for González-Calderón, Jaenada, and Pardo (`arXiv:2502.20467`, Section 5.2):

1. `tendsto_measureReal_logLogisticScoreVec_equicont`: stochastic equicontinuity of the
   log-logistic weighted DPD score process around `θ₀`.
2. `hasFDerivAt_logLogisticPopScore`: Fréchet derivative of the population score at `θ₀` equals
   `Matrix.toEuclideanCLM (logLogisticJMatrix x τ w γ θ₀)`.
3. `measurable_rwmdpMultiplierHat`: measurability of the closed-form Lagrange multiplier
   estimator `rwmdpMultiplierHat` on compact `Θ`.
4. `tendsto_measureReal_rwmdpMultiplierHat`: consistency in probability `μ̂_m → 0` under
   `H₀ : m(θ₀) = 0`.

## Main declarations

* `Papers.arxiv_2502_20467.tendsto_measureReal_logLogisticScoreVec_equicont`
* `Papers.arxiv_2502_20467.hasFDerivAt_logLogisticPopScore`
* `Papers.arxiv_2502_20467.measurable_rwmdpMultiplierHat`
* `Papers.arxiv_2502_20467.tendsto_measureReal_rwmdpMultiplierHat`

## Source correspondence

* Section 5.2: RWMDPDE estimating equations `\label{eq:u}` and multiplier consistency.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace
  Topology

namespace Papers.arxiv_2502_20467

section MultiplierConsistency

/-- Stochastic equicontinuity of the log-logistic weighted DPD score process along consistent
estimators `θ_hat m → θ₀`. -/
theorem tendsto_measureReal_logLogisticScoreVec_equicont {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {θ₀ : ParamSpace J} {w : Fin I → ℝ} (γ : ℝ)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m i, 0 < K m i)
    (hKtot : Tendsto (fun m ↦ (totalDevices (K m) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m ↦ (K m i : ℝ) / (totalDevices (K m) : ℝ)) atTop (𝓝 (w i)))
    {θ_hat : (m : ℕ) → DeviceSample (K m) → ParamSpace J}
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m)).real
        {ω | ε ≤ ‖θ_hat m ω - θ₀‖}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    let p_unit : Fin I → unitInterval := fun i ↦
      ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
        (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
    let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
    let r : ℕ → ℝ := fun m ↦ √(totalDevices (K m) : ℝ)
    let Ψ : ParamSpace J → ParamSpace J :=
      paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀
    let Ψ_est : (m : ℕ) → DeviceSample (K m) → ParamSpace J → ParamSpace J :=
      fun m ω θ ↦ (totalDevices (K m) : ℝ)⁻¹ •
        logLogisticScoreVec x τ (K m) (failureCount (K m) ω) γ θ
    Tendsto (fun m ↦ (P m).real
      {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖}) atTop (𝓝 0) := by
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m : ℕ) → Measure (DeviceSample (K m)) := fun m ↦ altSampleMeasure p_unit (K m)
  let r : ℕ → ℝ := fun m ↦ √(totalDevices (K m) : ℝ)
  let Ψ : ParamSpace J → ParamSpace J :=
    paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀
  let Ψ_est : (m : ℕ) → DeviceSample (K m) → ParamSpace J → ParamSpace J :=
    fun m ω θ ↦ (totalDevices (K m) : ℝ)⁻¹ •
      logLogisticScoreVec x τ (K m) (failureCount (K m) ω) γ θ
  have hΨ0 : Ψ θ₀ = 0 := by simp [Ψ, paramDPDPopScore_def]
  by_cases hI : I = 0
  · subst hI
    have hemp (m : ℕ) : {ω : DeviceSample (K m) | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
        ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : (Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀) = 0 := by
        simp [Ψ_est, Ψ, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ, paramDPDPopScore_def]
      rw [hzero, norm_zero]
      have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
      positivity
    have hzero_seq : (fun m : ℕ ↦ (P m).real
        {ω : DeviceSample (K m) | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
          ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖}) = fun _ ↦ 0 := by
      ext m; rw [hemp m, measureReal_empty]
    dsimp only
    rw [hzero_seq]
    exact tendsto_const_nhds
  have hI_pos : 0 < (I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
  let p := modelFailureProb x τ
  let grad := modelFailureGrad x τ
  have hp01 (θ : ParamSpace J) (i : Fin I) : 0 < p θ i ∧ p θ i < 1 :=
    ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩
  let φ : Fin I → ParamSpace J → ParamSpace J := fun i θ ↦
    ((p θ i) ^ (γ - 1) + (1 - p θ i) ^ (γ - 1)) • grad θ i
  have hφ_cont (i : Fin I) : Continuous (φ i) := by
    have hp_cont : Continuous (fun θ ↦ p θ i) := continuous_modelFailureProb x hτ i
    have h1 : Continuous fun θ ↦ (p θ i) ^ (γ - 1) :=
      hp_cont.rpow_const fun θ ↦ Or.inl (hp01 θ i).1.ne'
    have h2 : Continuous fun θ ↦ (1 - p θ i) ^ (γ - 1) :=
      (continuous_const.sub hp_cont).rpow_const fun θ ↦ Or.inl (sub_pos.mpr (hp01 θ i).2).ne'
    exact (h1.add h2).smul (continuous_modelFailureGrad x hτ i)
  let Ψ_m : (m : ℕ) → ParamSpace J → ParamSpace J := fun m θ ↦
    ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ)) * (p θ i - p θ₀ i)) • φ i θ
  have hΨm_diff (m : ℕ) (ω : DeviceSample (K m)) (θ : ParamSpace J) :
      (Ψ_est m ω θ - Ψ θ) - (Ψ_est m ω θ₀ - Ψ θ₀) =
        (-∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ - φ i θ₀)) +
        ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
          (p θ i - p θ₀ i)) • φ i θ := by
    have hsub1 (θ' : ParamSpace J) : Ψ_est m ω θ' - Ψ_m m θ' =
        -∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • φ i θ' := by
      dsimp only [Ψ_est, Ψ_m]
      rw [logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ, Finset.smul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hN : (totalDevices (K m) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hKtot_pos m)).ne'
      have hscalar : ((totalDevices (K m) : ℝ)⁻¹ * (((K m i : ℝ) * p θ' i -
            (failureCount (K m) ω i : ℝ)))) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i)) =
          -((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) := by
        field_simp [hN]; ring
      dsimp only [φ]
      rw [← modelSurvivalProb_def, smul_smul, smul_smul, smul_smul, ← neg_smul, ← sub_smul]
      congr 1
      calc
        (totalDevices (K m) : ℝ)⁻¹ * (((K m i : ℝ) * p θ' i -
            (failureCount (K m) ω i : ℝ)) * ((p θ' i) ^ (γ - 1) +
              (modelSurvivalProb x τ θ' i) ^ (γ - 1))) -
            (K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i) *
              ((p θ' i) ^ (γ - 1) + (modelSurvivalProb x τ θ' i) ^ (γ - 1))
            = (((totalDevices (K m) : ℝ)⁻¹ * ((K m i : ℝ) * p θ' i -
                (failureCount (K m) ω i : ℝ))) -
              (K m i : ℝ) / (totalDevices (K m) : ℝ) * (p θ' i - p θ₀ i)) *
                ((p θ' i) ^ (γ - 1) + (modelSurvivalProb x τ θ' i) ^ (γ - 1)) := by ring
        _ = -(((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              (K m i : ℝ) / (totalDevices (K m) : ℝ) * p θ₀ i) *
                ((p θ' i) ^ (γ - 1) + (modelSurvivalProb x τ θ' i) ^ (γ - 1))) := by
              rw [hscalar, neg_mul]
    have hsub2 : (Ψ_est m ω θ - Ψ_m m θ) - (Ψ_est m ω θ₀ - Ψ_m m θ₀) =
        -∑ i : Fin I, ((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) • (φ i θ - φ i θ₀) := by
      rw [hsub1 θ, hsub1 θ₀, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_sub, ← smul_neg, neg_sub]
    have hsub3 : Ψ_m m θ - Ψ θ =
        ∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
          (p θ i - p θ₀ i)) • φ i θ := by
      dsimp only [Ψ_m, Ψ]
      rw [paramDPDPopScore_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [φ]; rw [smul_smul, smul_smul, ← sub_smul]
      congr 1; ring
    have hid : (Ψ_est m ω θ - Ψ θ) - (Ψ_est m ω θ₀ - Ψ θ₀) =
        ((Ψ_est m ω θ - Ψ_m m θ) - (Ψ_est m ω θ₀ - Ψ_m m θ₀)) + (Ψ_m m θ - Ψ θ) := by
      rw [hΨ0, sub_zero]; simp only [Ψ_m, sub_self, mul_zero, zero_smul, Finset.sum_const_zero,
        sub_zero]; abel
    rw [hid, hsub2, hsub3]
  rw [Metric.tendsto_nhds]; intro η hη
  let R : ℝ := √((2 * (I : ℝ)) / η) + 1
  have hR_pos : 0 < R := by positivity
  have hcheb_tail (i : Fin I) (m : ℕ) : (P m).real {ω | R ≤ r m *
      |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
        ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} ≤ η / (2 * (I : ℝ)) := by
    let N : ℝ := (totalDevices (K m) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (hKtot_pos m)
    let X_i : DeviceSample (K m) → ℝ := fun ω ↦
      (failureCount (K m) ω i : ℝ) / N - ((K m i : ℝ) / N) * p θ₀ i
    have hX_mem : MemLp X_i 2 (P m) := by
      have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
          fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by ext ω; rw [div_eq_inv_mul]
      exact (hrew ▸ (memLp_natCast_failureCount p_unit (K m) i).const_mul _).sub (memLp_const _)
    have hX_int : ∫ ω, X_i ω ∂P m = 0 := by
      have h1 : Integrable (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) (P m) := by
        have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
            fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by ext ω; rw [div_eq_inv_mul]
        exact hrew ▸ ((memLp_natCast_failureCount p_unit (K m) i).const_mul _).integrable
          one_le_two
      rw [integral_sub h1 (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
        one_mul]
      have h2 : ∫ ω, (failureCount (K m) ω i : ℝ) / N ∂P m = ((K m i : ℝ) / N) * p θ₀ i := by
        simp_rw [div_eq_inv_mul, integral_const_mul]
        rw [integral_failureCount]; dsimp only [p_unit]; ring
      rw [h2, sub_self]
    have hX_var : Var[X_i; P m] ≤ N⁻¹ := by
      have hsub : Var[X_i; P m] = Var[fun ω ↦ (failureCount (K m) ω i : ℝ) / N; P m] := by
        refine variance_sub_const ?_ _
        have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
            fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by ext ω; rw [div_eq_inv_mul]
        exact (hrew ▸ (memLp_natCast_failureCount p_unit (K m) i).const_mul _
          ).aestronglyMeasurable
      rw [hsub]
      have hrew : (fun ω ↦ (failureCount (K m) ω i : ℝ) / N) =
          fun ω ↦ N⁻¹ * (failureCount (K m) ω i : ℝ) := by ext ω; rw [div_eq_inv_mul]
      rw [hrew, variance_const_mul, variance_failureCount]
      have hp0 := (hp01 θ₀ i).1
      have hp1 := (hp01 θ₀ i).2
      have hp_le : (p_unit i : ℝ) * (1 - (p_unit i : ℝ)) ≤ 1 := by dsimp only [p_unit]; nlinarith
      have hKi_le : (K m i : ℝ) ≤ N := by
        change (K m i : ℝ) ≤ (totalDevices (K m) : ℝ)
        rw [totalDevices_def]
        exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      calc
        N⁻¹ ^ 2 * ((p_unit i : ℝ) * (1 - (p_unit i : ℝ)) * (K m i : ℝ))
            = ((p_unit i : ℝ) * (1 - (p_unit i : ℝ))) * ((K m i : ℝ) / N) * N⁻¹ := by
          field_simp [hN_pos.ne']
        _ ≤ 1 * 1 * N⁻¹ := by gcongr; exact (div_le_one hN_pos).mpr hKi_le
        _ = N⁻¹ := by ring
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem (div_pos hR_pos
      (Real.sqrt_pos.mpr hN_pos))
    have hr_pos : 0 < r m := Real.sqrt_pos.mpr hN_pos
    have hset_eq : {ω | R ≤ r m * |X_i ω|} = {ω | R / r m ≤ |X_i ω - ∫ ω', X_i ω' ∂P m|} := by
      ext ω; simp only [Set.mem_ofPred_eq, hX_int, sub_zero, div_le_iff₀' hr_pos]
    have hnonneg : 0 ≤ Var[X_i; P m] / (R / r m) ^ 2 := by
      have hv0 := variance_nonneg X_i (P m); positivity
    have hreal : (P m).real {ω | R ≤ r m * |X_i ω|} ≤ Var[X_i; P m] / (R / r m) ^ 2 := by
      rw [hset_eq]
      have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rwa [ENNReal.toReal_ofReal hnonneg] at hmono
    have hr_sq : (r m) ^ 2 = N := Real.sq_sqrt hN_pos.le
    have hvar_bound : Var[X_i; P m] / (R / r m) ^ 2 ≤ R⁻¹ ^ 2 := by
      have h1 : Var[X_i; P m] / (R / r m) ^ 2 ≤ N⁻¹ / (R ^ 2 / r m ^ 2) := by
        rw [div_pow]; exact div_le_div_of_nonneg_right hX_var (by positivity)
      have h2 : N⁻¹ / (R ^ 2 / r m ^ 2) = R⁻¹ ^ 2 := by
        rw [hr_sq]; field_simp [hN_pos.ne', hR_pos.ne']
      exact h1.trans_eq h2
    have hR_bound : R⁻¹ ^ 2 ≤ η / (2 * (I : ℝ)) := by
      have hsqrt_le : √((2 * (I : ℝ)) / η) ≤ R := by dsimp [R]; linarith
      have hsq_le : (2 * (I : ℝ)) / η ≤ R ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ (2 * (I : ℝ)) / η)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [inv_pow]
      calc
        (R ^ 2)⁻¹ ≤ ((2 * (I : ℝ)) / η)⁻¹ := inv_anti₀ (by positivity) hsq_le
        _ = η / (2 * (I : ℝ)) := by rw [inv_div]
    exact hreal.trans (hvar_bound.trans hR_bound)
  have hδ_phi (i : Fin I) : ∃ δ > 0, ∀ θ, ‖θ - θ₀‖ < δ →
      ‖φ i θ - φ i θ₀‖ ≤ ε / (2 * (I : ℝ) * R) := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((hφ_cont i).continuousAt (x := θ₀))
      (ε / (2 * (I : ℝ) * R)) (by positivity)
    exact ⟨δ, hδ_pos, fun θ hθ ↦
      (dist_eq_norm (φ i θ) (φ i θ₀) ▸ hδ (dist_eq_norm θ θ₀ ▸ hθ)).le⟩
  have hδ_p (i : Fin I) : ∃ δ > 0, ∃ C > (0 : ℝ), ∀ θ, ‖θ - θ₀‖ < δ →
      ‖φ i θ‖ ≤ C ∧ |p θ i - p θ₀ i| ≤ C * ‖θ - θ₀‖ := by
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hφ_cont i).continuousAt 1 zero_lt_one
    have hder := (hasFDerivAt_iff_isLittleO_nhds_zero.mp
      (hasFDerivAt_modelFailureProb x τ (hτ i) θ₀)).bound one_pos
    rw [Metric.eventually_nhds_iff] at hder
    obtain ⟨δ₂, hδ₂, h2⟩ := hder
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ‖φ i θ₀‖ + ‖grad θ₀ i‖ + 2, by positivity,
      fun θ hθ ↦ ⟨?_, ?_⟩⟩
    · have hdist : dist θ θ₀ < δ₁ := (dist_eq_norm θ θ₀).symm ▸ hθ.trans_le (min_le_left _ _)
      have hlt := dist_eq_norm (φ i θ) (φ i θ₀) ▸ h1 hdist
      have hle := norm_sub_norm_le (φ i θ) (φ i θ₀)
      linarith [norm_nonneg (grad θ₀ i)]
    · have hdist : dist (θ - θ₀) 0 < δ₂ := by
        simpa [dist_eq_norm] using hθ.trans_le (min_le_right _ _)
      have hbd := h2 hdist
      simp only [add_sub_cancel, Real.norm_eq_abs, one_mul] at hbd
      have hsub : p θ i - p θ₀ i =
          (p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)) +
            innerSL ℝ (grad θ₀ i) (θ - θ₀) := by ring
      rw [hsub]
      have hin : |innerSL ℝ (grad θ₀ i) (θ - θ₀)| ≤ ‖grad θ₀ i‖ * ‖θ - θ₀‖ := by
        have hop := (innerSL ℝ (grad θ₀ i)).le_opNorm (θ - θ₀)
        rw [Real.norm_eq_abs, innerSL_apply_norm] at hop
        exact hop
      calc
        |(p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)) +
            innerSL ℝ (grad θ₀ i) (θ - θ₀)|
            ≤ |p θ i - p θ₀ i - innerSL ℝ (grad θ₀ i) (θ - θ₀)| +
              |innerSL ℝ (grad θ₀ i) (θ - θ₀)| := abs_add_le _ _
        _ ≤ ‖θ - θ₀‖ + ‖grad θ₀ i‖ * ‖θ - θ₀‖ := add_le_add hbd hin
        _ ≤ (‖φ i θ₀‖ + ‖grad θ₀ i‖ + 2) * ‖θ - θ₀‖ := by
          nlinarith [norm_nonneg (φ i θ₀), norm_nonneg (θ - θ₀)]
  let δ₁_fun : Fin I → ℝ := fun i ↦ Classical.choose (hδ_phi i)
  let δ₂_fun : Fin I → ℝ := fun i ↦ Classical.choose (hδ_p i)
  let C_fun : Fin I → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hδ_p i)).2
  have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hI⟩, Finset.mem_univ _⟩
  let δ : ℝ := min (Finset.univ.inf' hI_ne δ₁_fun) (Finset.univ.inf' hI_ne δ₂_fun)
  have hδ_pos : 0 < δ := by
    refine lt_min ?_ ?_
    · exact (Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ (Classical.choose_spec (hδ_phi i)).1
    · exact (Finset.lt_inf'_iff hI_ne).mpr fun i _ ↦ (Classical.choose_spec (hδ_p i)).1
  let C_max : ℝ := ∑ i : Fin I, C_fun i ^ 2
  have hw_ev : ∀ᶠ m in atTop, ∀ i : Fin I,
      |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max < ε / (2 * (I : ℝ)) := by
    refine eventually_all.mpr fun i ↦ ?_
    have ht : Tendsto (fun m ↦ |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max)
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, zero_mul] using ((hw i).sub_const (w i)).abs.mul_const C_max
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hcons_ev : ∀ᶠ m in atTop, (P m).real {ω | δ ≤ ‖θ_hat m ω - θ₀‖} < η / 2 :=
    (hθ_cons δ hδ_pos).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hw_ev, hcons_ev] with m hm_w hm_cons
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  let bad : Set (DeviceSample (K m)) := {ω | δ ≤ ‖θ_hat m ω - θ₀‖} ∪
    ⋃ i : Fin I, {ω | R ≤ r m * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
      ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|}
  have hsub_bad : {ω | ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤
      ‖(Ψ_est m ω (θ_hat m ω) - Ψ (θ_hat m ω)) - (Ψ_est m ω θ₀ - Ψ θ₀)‖} ⊆ bad := by
    intro ω hω
    by_contra hnot
    simp only [bad, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_le] at hnot
    rcases hnot with ⟨hnorm_lt, hcheb_lt⟩
    have h1_lt (i : Fin I) : ‖θ_hat m ω - θ₀‖ < δ₁_fun i :=
      hnorm_lt.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
    have h2_lt (i : Fin I) : ‖θ_hat m ω - θ₀‖ < δ₂_fun i :=
      hnorm_lt.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))
    have hnorm_sum1 : ‖-∑ i : Fin I, ((failureCount (K m) ω i : ℝ) /
          (totalDevices (K m) : ℝ) - ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) •
          (φ i (θ_hat m ω) - φ i θ₀)‖ ≤ (ε / 2) * (r m)⁻¹ := by
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
      calc
        ∑ i : Fin I, ‖((failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i) •
              (φ i (θ_hat m ω) - φ i θ₀)‖
            ≤ ∑ i : Fin I, (R * (r m)⁻¹) * (ε / (2 * (I : ℝ) * R)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hcoeff : |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
              ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i| ≤ R * (r m)⁻¹ := by
            have hle := (hcheb_lt i).le
            rwa [le_mul_inv_iff₀ hr_pos, mul_comm]
          have hphi := (Classical.choose_spec (hδ_phi i)).2 (θ_hat m ω) (h1_lt i)
          exact mul_le_mul hcoeff hphi (norm_nonneg _) (by positivity)
        _ = (ε / 2) * (r m)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hI_pos.ne', hR_pos.ne']
    have hnorm_sum2 : ‖∑ i : Fin I, (((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
          (p (θ_hat m ω) i - p θ₀ i)) • φ i (θ_hat m ω)‖ ≤
          (ε / 2) * ‖θ_hat m ω - θ₀‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ i : Fin I, ‖(((K m i : ℝ) / (totalDevices (K m) : ℝ) - w i) *
              (p (θ_hat m ω) i - p θ₀ i)) • φ i (θ_hat m ω)‖
            ≤ ∑ i : Fin I, (ε / (2 * (I : ℝ))) * ‖θ_hat m ω - θ₀‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hC_spec := (Classical.choose_spec (Classical.choose_spec (hδ_p i)).2).2
            (θ_hat m ω) (h2_lt i)
          have hC_pos : 0 < C_fun i :=
            (Classical.choose_spec (Classical.choose_spec (hδ_p i)).2).1
          have hC_sq : C_fun i ^ 2 ≤ C_max :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          calc
            |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| *
                |p (θ_hat m ω) i - p θ₀ i| * ‖φ i (θ_hat m ω)‖
                ≤ |(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| *
                    (C_fun i * ‖θ_hat m ω - θ₀‖) * C_fun i := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hC_spec.2 (abs_nonneg _))
                hC_spec.1 (norm_nonneg _) (by positivity)
            _ = (|(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_fun i ^ 2) *
                  ‖θ_hat m ω - θ₀‖ := by ring
            _ ≤ (|(K m i : ℝ) / (totalDevices (K m) : ℝ) - w i| * C_max) *
                  ‖θ_hat m ω - θ₀‖ := by gcongr
            _ ≤ (ε / (2 * (I : ℝ))) * ‖θ_hat m ω - θ₀‖ :=
              mul_le_mul_of_nonneg_right (hm_w i).le (norm_nonneg _)
        _ = (ε / 2) * ‖θ_hat m ω - θ₀‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hI_pos.ne']
    have hr_pos : 0 < r m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m))
    have htot := (hΨm_diff m ω (θ_hat m ω) ▸ norm_add_le _ _).trans
      (add_le_add hnorm_sum1 hnorm_sum2)
    change ε * ((r m)⁻¹ + ‖θ_hat m ω - θ₀‖) ≤ _ at hω
    nlinarith [inv_pos.mpr hr_pos, norm_nonneg (θ_hat m ω - θ₀)]
  have hbad_lt : (P m).real bad < η := by
    have hu : (P m).real bad ≤ (P m).real {ω | δ ≤ ‖θ_hat m ω - θ₀‖} +
        ∑ i : Fin I, (P m).real {ω | R ≤ r m *
          |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
            ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
    have hsum_cheb : ∑ i : Fin I, (P m).real
        {ω | R ≤ r m * |(failureCount (K m) ω i : ℝ) / (totalDevices (K m) : ℝ) -
          ((K m i : ℝ) / (totalDevices (K m) : ℝ)) * p θ₀ i|} ≤ η / 2 := by
      calc
        ∑ i : Fin I, (P m).real _ ≤ ∑ _i : Fin I, (η / (2 * (I : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hcheb_tail i m
        _ = η / 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hI_pos.ne']
    linarith
  exact (measureReal_mono hsub_bad).trans_lt hbad_lt

/-- Exact Fréchet derivative of
`paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀`
at `θ₀` equals `Matrix.toEuclideanCLM (logLogisticJMatrix x τ w γ θ₀)`. -/
theorem hasFDerivAt_logLogisticPopScore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i) (w : Fin I → ℝ) (γ : ℝ) (θ₀ : ParamSpace J) :
    HasFDerivAt (paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (logLogisticJMatrix x τ w γ θ₀)) θ₀ := by
  let φ : Fin I → ParamSpace J → ParamSpace J := fun i θ ↦
    ((modelFailureProb x τ θ i) ^ (γ - 1) + (1 - modelFailureProb x τ θ i) ^ (γ - 1)) •
      modelFailureGrad x τ θ i
  have hφ_cont (i : Fin I) : Continuous (φ i) := by
    have hp_cont := continuous_modelFailureProb x hτ i
    have h1 : Continuous fun θ ↦ (modelFailureProb x τ θ i) ^ (γ - 1) :=
      hp_cont.rpow_const fun θ ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
    have h2 : Continuous fun θ ↦ (1 - modelFailureProb x τ θ i) ^ (γ - 1) :=
      (continuous_const.sub hp_cont).rpow_const fun θ ↦
        Or.inl (sub_pos.mpr (modelFailureProb_lt_one (x := x) (τ := τ) θ (hτ i))).ne'
    exact (h1.add h2).smul (continuous_modelFailureGrad x hτ i)
  have hterm (i : Fin I) :
      HasFDerivAt (fun θ ↦ (w i * (modelFailureProb x τ θ i - modelFailureProb x τ θ₀ i)) • φ i θ)
        ((w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)).smulRight (φ i θ₀)) θ₀ := by
    have hf := ((hasFDerivAt_modelFailureProb x τ (hτ i) θ₀).sub_const
      (modelFailureProb x τ θ₀ i)).const_mul (w i)
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := ‖φ i θ₀‖ + 1
    have hM : 0 < M := by positivity
    have hcont : ContinuousAt (fun h : ParamSpace J ↦ φ i (θ₀ + h)) 0 := by
      have hg' : ContinuousAt (φ i) (θ₀ + 0) := by
        simpa only [add_zero] using (hφ_cont i).continuousAt
      exact hg'.comp (continuous_const.add continuous_id).continuousAt
    have hg_close : ∀ᶠ h in 𝓝 (0 : ParamSpace J),
        ‖φ i (θ₀ + h) - φ i θ₀‖ ≤
          c / (2 * (‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1)) := by
      have hpos : 0 < c / (2 * (‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1)) :=
        div_pos hc (by positivity)
      refine (Metric.tendsto_nhds.mp hcont) _ hpos |>.mono fun h hh ↦ ?_
      have hh' : dist (φ i (θ₀ + h)) (φ i θ₀) <
          c / (2 * (‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1)) := by
        simpa only [add_zero] using hh
      rw [dist_eq_norm] at hh'; exact hh'.le
    have hg_bdd : ∀ᶠ h in 𝓝 (0 : ParamSpace J), ‖φ i (θ₀ + h)‖ ≤ M := by
      refine (Metric.tendsto_nhds.mp hcont) 1 zero_lt_one |>.mono fun h hh ↦ ?_
      have hh' : dist (φ i (θ₀ + h)) (φ i θ₀) < 1 := by simpa only [add_zero] using hh
      rw [dist_eq_norm] at hh'; linarith [norm_sub_norm_le (φ i (θ₀ + h)) (φ i θ₀)]
    have hf_lit := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf))
      (div_pos hc (by positivity) : 0 < c / (2 * M))
    filter_upwards [hg_close, hg_bdd, hf_lit] with h hh_close hh_bdd hh_lit
    simp only [sub_self, mul_zero, zero_smul, sub_zero, ContinuousLinearMap.smulRight_apply]
    have hsplit : (w i * (modelFailureProb x τ (θ₀ + h) i - modelFailureProb x τ θ₀ i)) •
        φ i (θ₀ + h) - ((w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h) • φ i θ₀ =
        (w i * (modelFailureProb x τ (θ₀ + h) i - modelFailureProb x τ θ₀ i) -
          (w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h) • φ i (θ₀ + h) +
        ((w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h) • (φ i (θ₀ + h) - φ i θ₀) := by
      simp only [sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(w i * (modelFailureProb x τ (θ₀ + h) i - modelFailureProb x τ θ₀ i) -
        (w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h) • φ i (θ₀ + h)‖ ≤ (c / 2) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |w i * (modelFailureProb x τ (θ₀ + h) i - modelFailureProb x τ θ₀ i) -
            (w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h| * ‖φ i (θ₀ + h)‖
            ≤ ((c / (2 * M)) * ‖h‖) * M := by
          simpa using mul_le_mul hh_lit hh_bdd (norm_nonneg _) (by positivity)
        _ = (c / 2) * ‖h‖ := by field_simp [hM.ne']
    have h2 : ‖((w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h) • (φ i (θ₀ + h) - φ i θ₀)‖ ≤
        (c / 2) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hf'_le : |(w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h| ≤
          (‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1) * ‖h‖ := by
        have hle := (w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)).le_opNorm h
        rw [Real.norm_eq_abs] at hle; linarith [norm_nonneg h]
      calc
        |(w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)) h| * ‖φ i (θ₀ + h) - φ i θ₀‖
            ≤ ((‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1) * ‖h‖) *
              (c / (2 * (‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1))) :=
          mul_le_mul hf'_le hh_close (norm_nonneg _) (by positivity)
        _ = (c / 2) * ‖h‖ := by
          have hpos : (0 : ℝ) < ‖w i • innerSL ℝ (modelFailureGrad x τ θ₀ i)‖ + 1 := by positivity
          field_simp [hpos.ne']
    exact (norm_add_le _ _).trans (by linarith)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have hfun : (∑ i : Fin I, fun θ ↦
      (w i * (modelFailureProb x τ θ i - modelFailureProb x τ θ₀ i)) • φ i θ) =
      paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ := by
    ext θ a; simp [paramDPDPopScore_def, φ, smul_smul, mul_assoc, Finset.sum_apply]
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v a
  rw [logLogisticJMatrix_eq_dpdJMatrix, dpdJMatrix_def, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, map_smul, PiLp.smul_apply,
    WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp only [smul_eq_mul, Matrix.vecMulVec_apply, φ, PiLp.smul_apply,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Measurability of the closed-form Lagrange multiplier estimator `rwmdpMultiplierHat`
along a measurable estimator `θ_hat` taking values in compact `Θ`. -/
theorem measurable_rwmdpMultiplierHat {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    (K : Fin I → ℕ) (γ : ℝ) {Θ : Set (ParamSpace J)} (hΘ_compact : IsCompact Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    {θ_hat : DeviceSample K → ParamSpace J} (hθ_meas : Measurable θ_hat)
    (hθ_mem : ∀ ω, θ_hat ω ∈ Θ) :
    Measurable fun ω : DeviceSample K ↦
      rwmdpMultiplierHat x τ K (failureCount K ω) γ M (θ_hat ω) := by
  have hM_meas : Measurable (M ∘ θ_hat) :=
    measurable_comp_of_continuousOn_compact hΘ_compact hM_cont hθ_meas hθ_mem
  have hMT_meas : Measurable (fun ω ↦ (M (θ_hat ω)).transpose) :=
    measurable_matrix_transpose hM_meas
  have hMM_meas : Measurable (fun ω ↦ (M (θ_hat ω)).transpose * M (θ_hat ω)) :=
    measurable_matrix_mul hMT_meas hM_meas
  have hMMinv_meas : Measurable (fun ω ↦ ((M (θ_hat ω)).transpose * M (θ_hat ω))⁻¹) :=
    measurable_matrix_inv.comp hMM_meas
  have hP_meas : Measurable (fun ω ↦
      ((M (θ_hat ω)).transpose * M (θ_hat ω))⁻¹ * (M (θ_hat ω)).transpose) :=
    measurable_matrix_mul hMMinv_meas hMT_meas
  have hU_meas : Measurable (fun ω : DeviceSample K ↦
      (totalDevices K : ℝ)⁻¹ •
        logLogisticScoreVec x τ K (failureCount K ω) γ (θ_hat ω)) := by
    have heq : (fun ω : DeviceSample K ↦
        (totalDevices K : ℝ)⁻¹ •
          logLogisticScoreVec x τ K (failureCount K ω) γ (θ_hat ω)) =
        fun ω ↦ ∑ i : Fin I,
          ((totalDevices K : ℝ)⁻¹ * (((K i : ℝ) * modelFailureProb x τ (θ_hat ω) i -
            (failureCount K ω i : ℝ)) *
            ((modelFailureProb x τ (θ_hat ω) i) ^ (γ - 1) +
              (modelSurvivalProb x τ (θ_hat ω) i) ^ (γ - 1)))) •
            modelFailureGrad x τ (θ_hat ω) i := by
      ext ω
      rw [logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ]
      simp only [Finset.smul_sum, smul_smul]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hF : Measurable fun ω ↦ modelFailureProb x τ (θ_hat ω) i :=
      (continuous_modelFailureProb x hτ i).measurable.comp hθ_meas
    have hR : Measurable fun ω ↦ modelSurvivalProb x τ (θ_hat ω) i := by
      simp_rw [modelSurvivalProb_def]; exact measurable_const.sub hF
    have hn : Measurable fun ω : DeviceSample K ↦ (failureCount K ω i : ℝ) :=
      Measurable.of_discrete.comp (measurable_failureCount_apply K i)
    have hFg : Measurable fun ω ↦ (modelFailureProb x τ (θ_hat ω) i) ^ (γ - 1) :=
      hF.pow_const _
    have hRg : Measurable fun ω ↦ (modelSurvivalProb x τ (θ_hat ω) i) ^ (γ - 1) :=
      hR.pow_const _
    have hg : Measurable fun ω ↦ modelFailureGrad x τ (θ_hat ω) i :=
      (continuous_modelFailureGrad x hτ i).measurable.comp hθ_meas
    exact (measurable_const.mul (((measurable_const.mul hF).sub hn).mul (hFg.add hRg))).smul hg
  simp_rw [rwmdpMultiplierHat_def]
  refine ((PiLp.continuous_toLp 2 (fun _ : ρ ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)).neg
  have heq_mv : (fun x_1 ↦ ((((M (θ_hat x_1)).transpose * M (θ_hat x_1))⁻¹) *ᵥ
      ((M (θ_hat x_1)).transpose *ᵥ ((totalDevices K : ℝ)⁻¹ •
        logLogisticScoreVec x τ K (failureCount K x_1) γ (θ_hat x_1)).ofLp)) j) =
    fun x_1 ↦ ((((M (θ_hat x_1)).transpose * M (θ_hat x_1))⁻¹ * (M (θ_hat x_1)).transpose) *ᵥ
      ((totalDevices K : ℝ)⁻¹ •
        logLogisticScoreVec x τ K (failureCount K x_1) γ (θ_hat x_1)).ofLp) j := by
    ext x_1; rw [Matrix.mulVec_mulVec]
  rw [heq_mv]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  exact (measurable_matrix_elem hP_meas j s).mul
    ((PiLp.continuous_apply 2 _ s).measurable.comp hU_meas)

private lemma norm_proj_score_sub_le {J : ℕ} {ρ : Type*} [Fintype ρ]
    {P_mat : Matrix ρ (Fin (J + 1) ⊕ Fin (J + 1)) ℝ} {v_err : ParamSpace J}
    {B_mat ε : ℝ} (hB_pos : 0 < B_mat) (hε : 0 < ε)
    (hmat_bd : ∀ j s, |P_mat j s| ≤ B_mat)
    (hv_bd : ‖v_err‖ ≤ (ε / 2) /
      (((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ) + 1) * B_mat)) :
    ‖toLp 2 (P_mat *ᵥ v_err.ofLp)‖ ≤ ε / 2 := by
  let κ_card : ℝ := (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ) + 1
  have hκ_pos : 0 < κ_card := by positivity
  have hsq : ‖toLp 2 (P_mat *ᵥ v_err.ofLp)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp (j : ρ) :
        ‖(P_mat *ᵥ v_err.ofLp) j‖ ≤
          (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * B_mat * ‖v_err‖ := by
      rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
      calc
        |∑ s, P_mat j s * v_err s|
            ≤ ∑ s, |P_mat j s| * |v_err s| := by
              simpa only [abs_mul] using
                Finset.abs_sum_le_sum_abs (fun s ↦ P_mat j s * v_err s) Finset.univ
        _ ≤ ∑ _s : Fin (J + 1) ⊕ Fin (J + 1), B_mat * ‖v_err‖ :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul (hmat_bd j s)
                (PiLp.norm_apply_le v_err s) (abs_nonneg _) hB_pos.le
        _ = (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * B_mat * ‖v_err‖ := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hcard_prod : (Fintype.card ρ : ℝ) *
        ((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * B_mat * ‖v_err‖) ^ 2 ≤
        (κ_card * B_mat * ‖v_err‖) ^ 2 := by
      by_cases hρ : Fintype.card ρ = 0
      · simp only [hρ, Nat.cast_zero, zero_mul]; exact sq_nonneg _
      · have hρ1 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) :=
          Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hρ)
        have hS0 : (0 : ℝ) ≤ (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) := Nat.cast_nonneg _
        have h1 : (Fintype.card ρ : ℝ) *
            (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) ≤ κ_card := by
          dsimp only [κ_card]; linarith [mul_comm (Fintype.card ρ : ℝ)
            (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ)]
        have h2 : (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) ≤ κ_card := by
          dsimp only [κ_card]; nlinarith
        calc
          (Fintype.card ρ : ℝ) *
              ((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * B_mat * ‖v_err‖) ^ 2
              = ((Fintype.card ρ : ℝ) * (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ)) *
                (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) *
                  (B_mat * ‖v_err‖) ^ 2 := by ring
          _ ≤ κ_card * κ_card * (B_mat * ‖v_err‖) ^ 2 := by gcongr
          _ = (κ_card * B_mat * ‖v_err‖) ^ 2 := by ring
    have hv_scaled : κ_card * B_mat * ‖v_err‖ ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hv_bd (show 0 ≤ κ_card * B_mat by positivity)
      rwa [mul_div_cancel₀ _ (show κ_card * B_mat ≠ 0 by positivity)] at this
    calc
      ∑ j : ρ, ‖(P_mat *ᵥ v_err.ofLp) j‖ ^ 2
          ≤ ∑ _j : ρ, ((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) *
              B_mat * ‖v_err‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
              exact hcomp j)
      _ = (Fintype.card ρ : ℝ) *
            ((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * B_mat * ‖v_err‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (κ_card * B_mat * ‖v_err‖) ^ 2 := hcard_prod
      _ ≤ (ε / 2) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            exact hv_scaled)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (half_pos hε).le] at habs

private lemma rwmdpMultiplierHat_norm_lt_of_bounds {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K : Fin I → ℕ)
    (n : Fin I → ℕ) (γ : ℝ)
    (M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ)
    (θ_hat Ψ_est Ψ_est₀ Ψ Ψ₀ : ParamSpace J) {B_mat ε δ κ_card : ℝ}
    (hκ_def : κ_card = (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ) + 1)
    (hΨ_est : Ψ_est = (totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_hat)
    (hΨ₀ : Ψ₀ = 0)
    (hB_pos : 0 < B_mat) (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hmat_bd : ∀ j s, |(((M θ_hat).transpose * M θ_hat)⁻¹ * (M θ_hat).transpose) j s| ≤ B_mat)
    (hg_bd : ‖(-toLp 2 ((((M θ_hat).transpose * M θ_hat)⁻¹) *ᵥ
      ((M θ_hat).transpose *ᵥ Ψ.ofLp)) : EuclideanSpace ℝ ρ)‖ < ε / 2)
    (h_eq : ‖(Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)‖ ≤
      ((ε / 4) / (κ_card * B_mat * (1 + δ))) * (1 + δ))
    (h_0 : ‖Ψ_est₀‖ < (ε / 4) / (κ_card * B_mat)) :
    ‖rwmdpMultiplierHat x τ K n γ M θ_hat‖ < ε := by
  have hκ_pos : 0 < κ_card := by rw [hκ_def]; positivity
  have hsub_id : Ψ_est - Ψ = ((Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)) + Ψ_est₀ := by
    rw [hΨ₀, sub_zero, sub_add_cancel]
  have h1_le : ‖(Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)‖ ≤ (ε / 4) / (κ_card * B_mat) := by
    calc
      ‖(Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)‖
          ≤ ((ε / 4) / (κ_card * B_mat * (1 + δ))) * (1 + δ) := h_eq
      _ = (ε / 4) / (κ_card * B_mat) := by
        field_simp [show (1 : ℝ) + δ ≠ 0 by positivity]
  have hΨ_bd : ‖Ψ_est - Ψ‖ ≤ (ε / 2) / (κ_card * B_mat) := by
    calc
      ‖Ψ_est - Ψ‖ = ‖((Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)) + Ψ_est₀‖ := congrArg norm hsub_id
      _ ≤ ‖(Ψ_est - Ψ) - (Ψ_est₀ - Ψ₀)‖ + ‖Ψ_est₀‖ := norm_add_le _ _
      _ ≤ (ε / 4) / (κ_card * B_mat) + (ε / 4) / (κ_card * B_mat) :=
        add_le_add h1_le (le_of_lt h_0)
      _ = (ε / 2) / (κ_card * B_mat) := by ring
  let g_mu : EuclideanSpace ℝ ρ := -(toLp 2 ((((M θ_hat).transpose * M θ_hat)⁻¹) *ᵥ
    ((M θ_hat).transpose *ᵥ Ψ.ofLp)) : EuclideanSpace ℝ ρ)
  have hdiff_mu : rwmdpMultiplierHat x τ K n γ M θ_hat - g_mu =
      -(toLp 2 ((((M θ_hat).transpose * M θ_hat)⁻¹ * (M θ_hat).transpose) *ᵥ
        (Ψ_est - Ψ).ofLp) : EuclideanSpace ℝ ρ) := by
    ext j
    simp only [g_mu, hΨ_est, rwmdpMultiplierHat_def, PiLp.sub_apply, PiLp.neg_apply,
      Matrix.mulVec_mulVec]
    have hsub : ((((M θ_hat).transpose * M θ_hat)⁻¹ * (M θ_hat).transpose) *ᵥ
        (((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_hat) - Ψ).ofLp) j =
      ((((M θ_hat).transpose * M θ_hat)⁻¹ * (M θ_hat).transpose) *ᵥ
        ((totalDevices K : ℝ)⁻¹ • logLogisticScoreVec x τ K n γ θ_hat).ofLp) j -
      ((((M θ_hat).transpose * M θ_hat)⁻¹ * (M θ_hat).transpose) *ᵥ Ψ.ofLp) j := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]
    linarith only [hsub]
  have hdiff_norm : ‖rwmdpMultiplierHat x τ K n γ M θ_hat - g_mu‖ ≤ ε / 2 := by
    rw [hdiff_mu, norm_neg]
    have hΨ_bd' : ‖Ψ_est - Ψ‖ ≤ (ε / 2) /
        (((Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ) + 1) * B_mat) := by
      rwa [← hκ_def]
    exact norm_proj_score_sub_le hB_pos hε hmat_bd hΨ_bd'
  have htri : ‖rwmdpMultiplierHat x τ K n γ M θ_hat‖ ≤
      ‖rwmdpMultiplierHat x τ K n γ M θ_hat - g_mu‖ + ‖g_mu‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (rwmdpMultiplierHat x τ K n γ M θ_hat - g_mu) g_mu
  linarith only [htri, hdiff_norm, hg_bd]

private lemma continuousAt_projMatrix {J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0) :
    ContinuousAt (fun θ ↦ ((M θ).transpose * M θ)⁻¹ * (M θ).transpose) θ₀ := by
  have hMM₀_pos : ((M θ₀).transpose * M θ₀).PosDef := by
    simpa only [Matrix.mul_one] using
      posDef_transpose_mul_mul
        (Matrix.PosDef.one :
          (1 : Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ).PosDef)
        hM_inj
  have hM_at : ContinuousAt M θ₀ :=
    ((hM_cont.mono interior_subset).continuousWithinAt hθ₀_int).continuousAt
      (isOpen_interior.mem_nhds hθ₀_int)
  have hMM_at : ContinuousAt (fun θ ↦ (M θ).transpose * M θ) θ₀ :=
    continuousAt_matrix_mul (continuous_matrix_transpose.continuousAt.comp hM_at) hM_at
  have hinv_at : ContinuousAt Inv.inv ((M θ₀).transpose * M θ₀) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hMM₀_pos.det_pos.ne'
  exact continuousAt_matrix_mul (ContinuousAt.comp (g := Inv.inv) hinv_at hMM_at)
    (continuous_matrix_transpose.continuousAt.comp hM_at)

private lemma continuousAt_popMultiplier {I J : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J} (hθ₀_int : θ₀ ∈ interior Θ)
    (w : Fin I → ℝ) (γ : ℝ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0) :
    ContinuousAt (fun θ ↦
      -(toLp 2 ((((M θ).transpose * M θ)⁻¹) *ᵥ ((M θ).transpose *ᵥ
        (paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ θ).ofLp)) :
        EuclideanSpace ℝ ρ)) θ₀ := by
  let Ψ : ParamSpace J → ParamSpace J :=
    paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀
  have hP_cont := continuousAt_projMatrix hθ₀_int hM_cont hM_inj
  have hΨ_cont : Continuous Ψ := by
    have heq : Ψ = fun θ ↦ ∑ i : Fin I,
        (w i * (modelFailureProb x τ θ i - modelFailureProb x τ θ₀ i) *
          ((modelFailureProb x τ θ i) ^ (γ - 1) +
            (modelSurvivalProb x τ θ i) ^ (γ - 1))) • modelFailureGrad x τ θ i := by
      ext θ a; simp [Ψ, paramDPDPopScore_def, modelSurvivalProb_def, mul_assoc]
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hF : Continuous fun θ ↦ modelFailureProb x τ θ i :=
      continuous_modelFailureProb x hτ i
    have hR : Continuous fun θ ↦ modelSurvivalProb x τ θ i := by
      simp_rw [modelSurvivalProb_def]; exact continuous_const.sub hF
    have hFg : Continuous fun θ ↦ (modelFailureProb x τ θ i) ^ (γ - 1) :=
      hF.rpow_const fun θ ↦ Or.inl (modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
    have hRg : Continuous fun θ ↦ (modelSurvivalProb x τ θ i) ^ (γ - 1) :=
      hR.rpow_const fun θ ↦ Or.inl (modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)).ne'
    exact ((continuous_const.mul (hF.sub continuous_const)).mul (hFg.add hRg)).smul
      (continuous_modelFailureGrad x hτ i)
  have hmul : ContinuousAt (fun θ ↦
      (((M θ).transpose * M θ)⁻¹ * (M θ).transpose) *ᵥ (Ψ θ).ofLp) θ₀ := by
    rw [continuousAt_pi]; intro j
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      ((continuous_id.matrix_elem j s).continuousAt.comp hP_cont).mul
        (((PiLp.continuous_apply 2 _ s).comp hΨ_cont).continuousAt)
  have hmul' : ContinuousAt (fun θ ↦
      (((M θ).transpose * M θ)⁻¹) *ᵥ ((M θ).transpose *ᵥ (Ψ θ).ofLp)) θ₀ := by
    simpa only [Matrix.mulVec_mulVec] using hmul
  exact ((PiLp.continuous_toLp 2 (fun _ : ρ ↦ ℝ)).continuousAt.comp hmul').neg

private lemma exists_nhds_popMultiplier_and_proj_bound {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) (w : Fin I → ℝ) (γ : ℝ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B_mat δ : ℝ), 0 < B_mat ∧ 0 < δ ∧ ∀ θ : ParamSpace J, ‖θ - θ₀‖ < δ →
      ‖(-toLp 2 ((((M θ).transpose * M θ)⁻¹) *ᵥ
        ((M θ).transpose *ᵥ
          (paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ θ).ofLp)) :
        EuclideanSpace ℝ ρ)‖ < ε / 2 ∧
      ∀ j s, |(((M θ).transpose * M θ)⁻¹ * (M θ).transpose) j s| ≤ B_mat := by
  have hP_cont := continuousAt_projMatrix hθ₀_int hM_cont hM_inj
  let g_mu : ParamSpace J → EuclideanSpace ℝ ρ := fun θ ↦
    -(toLp 2 ((((M θ).transpose * M θ)⁻¹) *ᵥ ((M θ).transpose *ᵥ
      (paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ θ).ofLp)) :
      EuclideanSpace ℝ ρ)
  have hg_zero : g_mu θ₀ = 0 := by
    have hΨ0 : paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀ θ₀ = 0 := by
      simp [paramDPDPopScore_def]
    simp [g_mu, hΨ0]
  have hg_cont : ContinuousAt g_mu θ₀ :=
    continuousAt_popMultiplier x hτ hθ₀_int w γ hM_cont hM_inj
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  let B_mat : ℝ := 1 + ∑ j : ρ, ∑ s : Fin (J + 1) ⊕ Fin (J + 1),
    |(((M θ₀).transpose * M θ₀)⁻¹ * (M θ₀).transpose) j s|
  have hB_pos : 0 < B_mat := by
    have h0 : 0 ≤ ∑ j : ρ, ∑ s : Fin (J + 1) ⊕ Fin (J + 1),
        |(((M θ₀).transpose * M θ₀)⁻¹ * (M θ₀).transpose) j s| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith only [h0]
  have hP_nhds : {θ : ParamSpace J | ∀ j s,
      |(((M θ).transpose * M θ)⁻¹ * (M θ).transpose) j s| ≤ B_mat} ∈ 𝓝 θ₀ := by
    have hall : ∀ j s, ∀ᶠ θ in 𝓝 θ₀,
        |(((M θ).transpose * M θ)⁻¹ * (M θ).transpose) j s| ≤ B_mat := by
      intro j s
      have hc_at : ContinuousAt
          (fun θ ↦ |(((M θ).transpose * M θ)⁻¹ * (M θ).transpose) j s|) θ₀ :=
        continuous_abs.continuousAt.comp ((continuous_id.matrix_elem j s).continuousAt.comp hP_cont)
      have hlt : |(((M θ₀).transpose * M θ₀)⁻¹ * (M θ₀).transpose) j s| < B_mat := by
        have h1 : |(((M θ₀).transpose * M θ₀)⁻¹ * (M θ₀).transpose) j s| ≤
            ∑ j' : ρ, ∑ s' : Fin (J + 1) ⊕ Fin (J + 1),
              |(((M θ₀).transpose * M θ₀)⁻¹ * (M θ₀).transpose) j' s'| :=
          (Finset.single_le_sum (f := fun s' ↦ |(((M θ₀).transpose * M θ₀)⁻¹ *
              (M θ₀).transpose) j s'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans
            (Finset.single_le_sum (f := fun j' ↦ ∑ s', |(((M θ₀).transpose * M θ₀)⁻¹ *
              (M θ₀).transpose) j' s'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
        linarith only [h1]
      exact hc_at.preimage_mem_nhds (Iic_mem_nhds hlt)
    exact eventually_all.mpr fun j ↦ eventually_all.mpr fun s ↦ hall j s
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhds_iff.mp hP_nhds
  refine ⟨B_mat, min δ₁ δ₂, hB_pos, lt_min hδ₁_pos hδ₂_pos, fun θ hθ ↦ ?_⟩
  have hdist1 : dist θ θ₀ < δ₁ := by
    rw [dist_eq_norm]; exact hθ.trans_le (min_le_left _ _)
  have hdist2 : dist θ θ₀ < δ₂ := by
    rw [dist_eq_norm]; exact hθ.trans_le (min_le_right _ _)
  refine ⟨?_, hball₂ (Metric.mem_ball.mpr hdist2)⟩
  simpa only [hg_zero, dist_zero_right] using hδ₁ hdist1

/-- **Consistency in probability of the Lagrange multiplier estimator**: under `H₀ : m(θ₀) = 0`,
`rwmdpMultiplierHat ... (θ_tilde m ω) → 0` in probability along any consistent sequence
`θ_tilde m → θ₀`. -/
theorem tendsto_measureReal_rwmdpMultiplierHat {I J : ℕ} {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ]
    (x : Fin I → Fin (J + 1) → ℝ) {τ : Fin I → ℝ} (hτ : ∀ i, 0 < τ i)
    {Θ : Set (ParamSpace J)} {θ₀ : ParamSpace J}
    (hθ₀_int : θ₀ ∈ interior Θ) {w : Fin I → ℝ} (γ : ℝ)
    {M : ParamSpace J → Matrix (Fin (J + 1) ⊕ Fin (J + 1)) ρ ℝ}
    (hM_cont : ContinuousOn M Θ)
    (hM_inj : ∀ v : ρ → ℝ, (M θ₀) *ᵥ v = 0 → v = 0)
    (K : ℕ → Fin I → ℕ) (hK_pos : ∀ m_idx i, 0 < K m_idx i)
    (hKtot : Tendsto (fun m_idx ↦ (totalDevices (K m_idx) : ℝ)) atTop atTop)
    (hw : ∀ i, Tendsto (fun m_idx ↦ (K m_idx i : ℝ) / (totalDevices (K m_idx) : ℝ)) atTop
      (𝓝 (w i)))
    {θ_tilde : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J}
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
        {ω | ε ≤ dist (θ_tilde m_idx ω) θ₀}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m_idx ↦ (altSampleMeasure (fun i ↦
        ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
          (modelFailureProb_lt_one θ₀ (hτ i)).le⟩) (K m_idx)).real
      {ω | ε ≤ ‖rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M
        (θ_tilde m_idx ω)‖}) atTop (𝓝 0) := by
  have hKtot_pos := pos_of_tendsto_totalDevices K hK_pos hKtot
  let p_unit : Fin I → unitInterval := fun i ↦
    ⟨modelFailureProb x τ θ₀ i, (modelFailureProb_pos θ₀ (hτ i)).le,
      (modelFailureProb_lt_one θ₀ (hτ i)).le⟩
  let P : (m_idx : ℕ) → Measure (DeviceSample (K m_idx)) := fun m_idx ↦
    altSampleMeasure p_unit (K m_idx)
  let r : ℕ → ℝ := fun m_idx ↦ √(totalDevices (K m_idx) : ℝ)
  let Ψ : ParamSpace J → ParamSpace J :=
    paramDPDPopScore w (modelFailureProb x τ) (modelFailureGrad x τ) γ θ₀
  let Ψ_est : (m_idx : ℕ) → DeviceSample (K m_idx) → ParamSpace J → ParamSpace J :=
    fun m_idx ω θ ↦ (totalDevices (K m_idx) : ℝ)⁻¹ •
      logLogisticScoreVec x τ (K m_idx) (failureCount (K m_idx) ω) γ θ
  obtain ⟨B_mat, δ, hB_pos, hδ_pos, hnhds⟩ :=
    exists_nhds_popMultiplier_and_proj_bound x hτ hθ₀_int w γ hM_cont hM_inj hε
  let κ_card : ℝ := (Fintype.card (Fin (J + 1) ⊕ Fin (J + 1)) : ℝ) * (Fintype.card ρ : ℝ) + 1
  have hκ_pos : 0 < κ_card := by positivity
  have hclt := tendstoInDistribution_paramDPDScoreVec
    (p := modelFailureProb x τ) (grad := modelFailureGrad x τ)
    (fun θ i ↦ ⟨modelFailureProb_pos θ (hτ i), modelFailureProb_lt_one θ (hτ i)⟩)
    (θ₀ := θ₀) (w := w) γ K hK_pos hKtot hw
  have heq_conv := tendsto_measureReal_logLogisticScoreVec_equicont x hτ γ K hK_pos hKtot hw
    (fun ε' hε' ↦ by simpa only [dist_eq_norm] using hθ_cons ε' hε')
    ((ε / 4) / (κ_card * B_mat * (1 + δ))) (by positivity)
  have h0_conv : Tendsto (fun m_idx ↦ (P m_idx).real
      {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖}) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨R_tight, hR_pos, htight⟩ := hclt.exists_eventually_measureReal_norm_ge_lt (half_pos hη)
    have hr_inv_tendsto : Tendsto (fun m_idx ↦ (r m_idx)⁻¹ * R_tight) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hKtot)).mul_const R_tight
    have hr_small : ∀ᶠ m_idx in atTop,
        (r m_idx)⁻¹ * R_tight < (ε / 4) / (κ_card * B_mat) :=
      hr_inv_tendsto.eventually (gt_mem_nhds (by positivity))
    filter_upwards [htight, hr_small] with m_idx hm_tight hm_small
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hr_pos : 0 < r m_idx := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hKtot_pos m_idx))
    have hsub : {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖} ⊆
        {ω | R_tight ≤ ‖r m_idx • Ψ_est m_idx ω θ₀‖} := by
      intro ω hω
      change (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖ at hω
      change R_tight ≤ ‖r m_idx • Ψ_est m_idx ω θ₀‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
      by_contra hlt; push Not at hlt
      have hmul : (r m_idx)⁻¹ * (r m_idx * ‖Ψ_est m_idx ω θ₀‖) ≤ (r m_idx)⁻¹ * R_tight :=
        mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hr_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at hmul
      linarith only [hmul, hm_small, hω]
    have hm_tight' : (P m_idx).real {ω | R_tight ≤ ‖r m_idx • Ψ_est m_idx ω θ₀‖} < η / 2 := by
      convert hm_tight using 2
      ext ω
      simp [r, Ψ_est, logLogisticScoreVec_eq_sum_grad x τ _ _ _ _ hτ, paramDPDScoreVec_def,
        modelSurvivalProb_def]
    exact (measureReal_mono hsub).trans_lt (lt_trans hm_tight' (half_lt_self hη))
  rw [Metric.tendsto_nhds]; intro η hη
  have hc1 : ∀ᶠ m_idx in atTop, (P m_idx).real {ω | δ ≤ ‖θ_tilde m_idx ω - θ₀‖} < η / 3 := by
    simpa only [dist_eq_norm] using (hθ_cons δ hδ_pos).eventually (gt_mem_nhds (by positivity))
  have hc2 : ∀ᶠ m_idx in atTop, (P m_idx).real
      {ω | ((ε / 4) / (κ_card * B_mat * (1 + δ))) * ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤
        ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
          (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖} < η / 3 :=
    heq_conv.eventually (gt_mem_nhds (by positivity))
  have hc3 : ∀ᶠ m_idx in atTop, (P m_idx).real
      {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖} < η / 3 :=
    h0_conv.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hc1, hc2, hc3] with m_idx h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  change (P m_idx).real {ω | ε ≤ ‖rwmdpMultiplierHat x τ (K m_idx)
    (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)‖} < η
  have hsub_bad : {ω | ε ≤ ‖rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M
      (θ_tilde m_idx ω)‖} ⊆
      {ω | δ ≤ ‖θ_tilde m_idx ω - θ₀‖} ∪
      ({ω | ((ε / 4) / (κ_card * B_mat * (1 + δ))) * ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤
          ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
            (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖} ∪
        {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖}) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨h_th, h_eq, h_0⟩
    obtain ⟨hg_bd, hmat_bd⟩ := hnhds (θ_tilde m_idx ω) h_th
    have hr_ge1 : 1 ≤ r m_idx := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (hKtot_pos m_idx))
    have hΨ0 : Ψ θ₀ = 0 := by simp [Ψ, paramDPDPopScore_def]
    have h_eq_le : ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
        (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖ ≤
        ((ε / 4) / (κ_card * B_mat * (1 + δ))) * (1 + δ) := by
      have hfac : (r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖ ≤ 1 + δ := by
        have hr1 : (r m_idx)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge1
        linarith only [hr1, h_th]
      exact h_eq.le.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
    have hmu_lt := rwmdpMultiplierHat_norm_lt_of_bounds x τ (K m_idx)
      (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)
      (Ψ_est m_idx ω (θ_tilde m_idx ω)) (Ψ_est m_idx ω θ₀) (Ψ (θ_tilde m_idx ω)) (Ψ θ₀)
      rfl rfl hΨ0 hB_pos hε hδ_pos hmat_bd hg_bd h_eq_le h_0
    change ε ≤ ‖rwmdpMultiplierHat x τ (K m_idx) (failureCount (K m_idx) ω) γ M
      (θ_tilde m_idx ω)‖ at hω
    linarith only [hmu_lt, hω]
  calc
    (P m_idx).real {ω | ε ≤ ‖rwmdpMultiplierHat x τ (K m_idx)
        (failureCount (K m_idx) ω) γ M (θ_tilde m_idx ω)‖}
        ≤ (P m_idx).real ({ω | δ ≤ ‖θ_tilde m_idx ω - θ₀‖} ∪
            ({ω | ((ε / 4) / (κ_card * B_mat * (1 + δ))) *
                ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤
                  ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
                    (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖} ∪
              {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖})) :=
          measureReal_mono hsub_bad
    _ ≤ (P m_idx).real {ω | δ ≤ ‖θ_tilde m_idx ω - θ₀‖} +
          (P m_idx).real ({ω | ((ε / 4) / (κ_card * B_mat * (1 + δ))) *
              ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤
                ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
                  (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖} ∪
            {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖}) :=
          measureReal_union_le _ _
    _ ≤ (P m_idx).real {ω | δ ≤ ‖θ_tilde m_idx ω - θ₀‖} +
          ((P m_idx).real {ω | ((ε / 4) / (κ_card * B_mat * (1 + δ))) *
              ((r m_idx)⁻¹ + ‖θ_tilde m_idx ω - θ₀‖) ≤
                ‖(Ψ_est m_idx ω (θ_tilde m_idx ω) - Ψ (θ_tilde m_idx ω)) -
                  (Ψ_est m_idx ω θ₀ - Ψ θ₀)‖} +
            (P m_idx).real {ω | (ε / 4) / (κ_card * B_mat) ≤ ‖Ψ_est m_idx ω θ₀‖}) :=
          add_le_add le_rfl (measureReal_union_le _ _)
    _ < η := by linarith only [h1, h2, h3]

end MultiplierConsistency

end Papers.arxiv_2502_20467

end
