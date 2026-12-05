module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Othmane, Kathrin Flaßkamp, "Neural
   network-enhanced integrators for simulating ordinary differential equations",
   arXiv:2504.05493v2, https://arxiv.org/abs/2504.05493v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05493.ProblemSetup

/-!
# Enhanced Integrators, Learning Loss, Richardson Extrapolation, and Global Error Analysis

Formalizes the neural network local-error learning objective, enhanced explicit one-step
integrators, Richardson extrapolation, and global error analysis from Sections 3.2, 3.3, and 3.4
(Proposition 1) of Othmane and Flaßkamp (`arXiv:2504.05493`).

## Main declarations

- Section 3.2 (`\label{sec:NN_correction}`, Eq. `\eqref{eq:NN_Training}`, `\eqref{eq:NN_OP}`,
  `\eqref{eq:NN_loss}`): `pointwiseLocalErrorLoss`, `pointwiseLocalErrorLoss_nonneg`,
  `pointwiseLocalErrorLoss_eq_zero_iff`, `empiricalLocalErrorLoss`,
  `empiricalLocalErrorLoss_nonneg`, `empiricalLocalErrorLoss_eq_zero_iff`,
  `norm_localError_sub_nn_le_of_loss_le`.
- Section 3.3 (Eq. `\eqref{eq:enhanced_explicit_num}`, `\eqref{eq:richardson}`):
  `enhancedDiscreteFlow`, `enhancedTrajectory`, `enhancedTrajectory_zero`,
  `enhancedTrajectory_succ`, `lipschitzWith_enhancedDiscreteFlow`,
  `lipschitzWith_ann_realizeAt_append`, `richardsonExtrapolation`, `richardsonExtrapolation_self`,
  `richardsonExtrapolation_error_bound`.
- Section 3.4 (Proposition 1, Eq. `\eqref{eq:error_bound}`): `enhancedErrorBound`,
  `norm_enhancedTrajectory_sub_succ_le`, `norm_enhancedTrajectory_sub_le_geom_sum`,
  `globalErrorBound_enhanced`, `globalErrorBound_enhanced_on`,
  `globalErrorBound_enhanced_of_one_lt`, `globalErrorBound_enhanced_of_eq_one`,
  `globalErrorBound_enhanced_of_lt_one`, `lipschitzWith_heunDiscreteFlow`,
  `globalErrorBound_enhanced_paramFlow`, `globalErrorBound_enhanced_eulerDiscreteFlow`,
  `globalErrorBound_enhanced_heunDiscreteFlow`.

-/

namespace Papers.arxiv_2504_05493

open scoped NNReal

@[expose] public section

/-! ### Section 3.2: Learning Problem for Local Error Correction -/

section LearningProblem

variable {E P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise squared-norm loss `\mathcal{L}_{\tilde{\theta}}(k, x_0, p_0)` from Eq.
`\eqref{eq:NN_loss}`. -/
noncomputable def pointwiseLocalErrorLoss (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p k : ℕ) (x₀ : E) (p₀ : P) : ℝ :=
  ‖N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀‖ ^ 2

/-- Definitional unfolding of `pointwiseLocalErrorLoss`. -/
lemma pointwiseLocalErrorLoss_def (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p k : ℕ) : pointwiseLocalErrorLoss N ν η h p k = fun x₀ p₀ ↦
      ‖N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀‖ ^ 2 := rfl

/-- Evaluation formula for `pointwiseLocalErrorLoss`. -/
@[simp, grind =] theorem pointwiseLocalErrorLoss_apply (N : E → P → E) (ν : ℝ → E → P → E)
    (η : ℝ → E → E) (h : ℝ) (p k : ℕ) (x₀ : E) (p₀ : P) :
    pointwiseLocalErrorLoss N ν η h p k x₀ p₀ =
      ‖N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀‖ ^ 2 := rfl

/-- Nonnegativity of `pointwiseLocalErrorLoss`. -/
theorem pointwiseLocalErrorLoss_nonneg (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p k : ℕ) (x₀ : E) (p₀ : P) : 0 ≤ pointwiseLocalErrorLoss N ν η h p k x₀ p₀ :=
  sq_nonneg _

/-- For `h ≠ 0`, `pointwiseLocalErrorLoss` vanishes iff
`localError ν η h k x₀ p₀ = h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀`. -/
theorem pointwiseLocalErrorLoss_eq_zero_iff {N : E → P → E} {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {h : ℝ} (hh : h ≠ 0) {p k : ℕ} {x₀ : E} {p₀ : P} :
    pointwiseLocalErrorLoss N ν η h p k x₀ p₀ = 0 ↔
      localError ν η h k x₀ p₀ = h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀ := by
  have hp : h ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hh
  rw [pointwiseLocalErrorLoss_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun hN ↦ by rw [hN, smul_smul, mul_inv_cancel₀ hp, one_smul],
    fun hr ↦ by rw [hr, smul_smul, inv_mul_cancel₀ hp, one_smul]⟩

/-- Empirical training objective `(1 / N_D) * ∑_{i ∈ D} \mathcal{L}_{\tilde{\theta}}(sample i)`
from Eq. `\eqref{eq:NN_OP}`. -/
noncomputable def empiricalLocalErrorLoss (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p : ℕ) (D : Finset ι) (sample : ι → ℕ × E × P) : ℝ :=
  (∑ i ∈ D, pointwiseLocalErrorLoss N ν η h p (sample i).1 (sample i).2.1 (sample i).2.2) /
    (D.card : ℝ)

/-- Definitional unfolding of `empiricalLocalErrorLoss`. -/
lemma empiricalLocalErrorLoss_def (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p : ℕ) (D : Finset ι) : empiricalLocalErrorLoss N ν η h p D = fun sample ↦
      (∑ i ∈ D, pointwiseLocalErrorLoss N ν η h p (sample i).1 (sample i).2.1 (sample i).2.2) /
        (D.card : ℝ) := rfl

/-- Evaluation formula for `empiricalLocalErrorLoss`. -/
@[simp, grind =] theorem empiricalLocalErrorLoss_apply (N : E → P → E) (ν : ℝ → E → P → E)
    (η : ℝ → E → E) (h : ℝ) (p : ℕ) (D : Finset ι) (sample : ι → ℕ × E × P) :
    empiricalLocalErrorLoss N ν η h p D sample =
      (∑ i ∈ D, pointwiseLocalErrorLoss N ν η h p (sample i).1 (sample i).2.1 (sample i).2.2) /
        (D.card : ℝ) := rfl

/-- Nonnegativity of `empiricalLocalErrorLoss`. -/
theorem empiricalLocalErrorLoss_nonneg (N : E → P → E) (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (h : ℝ) (p : ℕ) (D : Finset ι) (sample : ι → ℕ × E × P) :
    0 ≤ empiricalLocalErrorLoss N ν η h p D sample :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ pointwiseLocalErrorLoss_nonneg N ν η h p _ _ _)
    (Nat.cast_nonneg D.card)

/-- For `h ≠ 0`, `empiricalLocalErrorLoss` vanishes iff every sample `i ∈ D` has exact local
error compensation. -/
theorem empiricalLocalErrorLoss_eq_zero_iff {N : E → P → E} {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {h : ℝ} (hh : h ≠ 0) {p : ℕ} {D : Finset ι} {sample : ι → ℕ × E × P} :
    empiricalLocalErrorLoss N ν η h p D sample = 0 ↔
      ∀ i ∈ D, localError ν η h (sample i).1 (sample i).2.1 (sample i).2.2 =
        h ^ (p + 1) •
          N (ν ((sample i).1 * h) (sample i).2.1 (sample i).2.2) (sample i).2.2 := by
  rw [empiricalLocalErrorLoss_apply]
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  · have hcard : (D.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
    rw [div_eq_zero_iff, or_iff_left hcard, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ ↦ pointwiseLocalErrorLoss_nonneg N ν η h p _ _ _)]
    exact forall₂_congr fun _ _ ↦ pointwiseLocalErrorLoss_eq_zero_iff hh

/-- Local error approximation order (Section 3.2, lines 292–301): if `0 < h`, `h ≤ 1`, `0 ≤ C`,
and `pointwiseLocalErrorLoss N ν η h p k x₀ p₀ ≤ C * h ^ (p + 2)`, then
`‖localError ν η h k x₀ p₀ - h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀‖ ≤ Real.sqrt C * h ^ (p + 2)`. -/
theorem norm_localError_sub_nn_le_of_loss_le {N : E → P → E} {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {h C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hC : 0 ≤ C) {p k : ℕ} {x₀ : E} {p₀ : P}
    (hloss : pointwiseLocalErrorLoss N ν η h p k x₀ p₀ ≤ C * h ^ (p + 2)) :
    ‖localError ν η h k x₀ p₀ - h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀‖ ≤
      Real.sqrt C * h ^ (p + 2) := by
  have hp1 : h ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hh.ne'
  have hsplit : localError ν η h k x₀ p₀ - h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀ =
      -(h ^ (p + 1) •
        (N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hp1, one_smul, neg_sub]
  rw [hsplit, norm_neg, norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le (p + 1))]
  have hsqrt_loss :
      ‖N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀‖ ≤
        Real.sqrt (C * h ^ (p + 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hloss
  have hsqrt_pow : Real.sqrt (h ^ (p + 2)) ≤ h :=
    (Real.sqrt_le_sqrt (pow_le_pow_of_le_one hh.le hh1 (by omega))).trans_eq (Real.sqrt_sq hh.le)
  calc
    h ^ (p + 1) *
        ‖N (ν (k * h) x₀ p₀) p₀ - (h ^ (p + 1))⁻¹ • localError ν η h k x₀ p₀‖
        ≤ h ^ (p + 1) * Real.sqrt (C * h ^ (p + 2)) :=
      mul_le_mul_of_nonneg_left hsqrt_loss (pow_nonneg hh.le (p + 1))
    _ = Real.sqrt C * (h ^ (p + 1) * Real.sqrt (h ^ (p + 2))) := by rw [Real.sqrt_mul hC]; ring
    _ ≤ Real.sqrt C * (h ^ (p + 1) * h) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt_pow (pow_nonneg hh.le (p + 1))) (Real.sqrt_nonneg C)
    _ = Real.sqrt C * h ^ (p + 2) := by rw [← pow_succ]

end LearningProblem

/-! ### Section 3.3: Enhanced Solvers and Richardson Extrapolation -/

section EnhancedSolvers

variable {E P : Type*}

/-- Neural network-enhanced discrete flow
`\varphi_{h, \mathcal{N}}(x, p_0) = \eta_h(x) + h^{p+1} \mathcal{N}(x, p_0)` from Eq.
`\eqref{eq:enhanced_explicit_num}`. -/
def enhancedDiscreteFlow [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x : E) : E :=
  η h x + h ^ (p + 1) • N x p₀

/-- Definitional unfolding of `enhancedDiscreteFlow`. -/
lemma enhancedDiscreteFlow_def [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) :
    enhancedDiscreteFlow η N p h p₀ = fun x ↦ η h x + h ^ (p + 1) • N x p₀ := rfl

/-- Evaluation formula for `enhancedDiscreteFlow`. -/
@[simp, grind =] theorem enhancedDiscreteFlow_apply [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x : E) :
    enhancedDiscreteFlow η N p h p₀ x = η h x + h ^ (p + 1) • N x p₀ := rfl

/-- Enhanced numerical trajectory `\tilde{x}_{k+1} = \varphi_{h, \mathcal{N}}(\tilde{x}_k, p_0)`
with `\tilde{x}_0 = x_0`. -/
def enhancedTrajectory [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x₀ : E) (k : ℕ) : E :=
  discreteTrajectory (fun τ y ↦ enhancedDiscreteFlow η N p τ p₀ y) h x₀ k

/-- Definitional unfolding of `enhancedTrajectory`. -/
lemma enhancedTrajectory_def [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x₀ : E) :
    enhancedTrajectory η N p h p₀ x₀ =
      discreteTrajectory (fun τ y ↦ enhancedDiscreteFlow η N p τ p₀ y) h x₀ := rfl

/-- Initial state `\tilde{x}_0 = x_0` of `enhancedTrajectory`. -/
@[simp, grind =] lemma enhancedTrajectory_zero [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x₀ : E) :
    enhancedTrajectory η N p h p₀ x₀ 0 = x₀ := rfl

/-- One-step recursion `\tilde{x}_{k+1} = \varphi_{h, \mathcal{N}}(\tilde{x}_k, p_0)` of
`enhancedTrajectory`. -/
@[simp, grind =] lemma enhancedTrajectory_succ [AddCommMonoid E] [Module ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) (h : ℝ) (p₀ : P) (x₀ : E) (k : ℕ) :
    enhancedTrajectory η N p h p₀ x₀ (k + 1) =
      enhancedDiscreteFlow η N p h p₀ (enhancedTrajectory η N p h p₀ x₀ k) :=
  discreteTrajectory_succ _ h x₀ k

/-- Global Lipschitz bound `L_η + ⟨h ^ (p + 1), ...⟩ * L_N` for `enhancedDiscreteFlow η N p h p₀`
when `0 ≤ h`, `η h` is `L_η`-Lipschitz, and `N · p₀` is `L_N`-Lipschitz. -/
theorem lipschitzWith_enhancedDiscreteFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ → E → E) (N : E → P → E) (p : ℕ) {h : ℝ} (hh : 0 ≤ h) (p₀ : P)
    {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) :
    LipschitzWith (L_η + NNReal.mk (h ^ (p + 1)) (pow_nonneg hh (p + 1)) * L_N)
      (enhancedDiscreteFlow η N p h p₀) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, enhancedDiscreteFlow_apply, enhancedDiscreteFlow_apply]
  have hcoe : ((L_η + NNReal.mk (h ^ (p + 1)) (pow_nonneg hh (p + 1)) * L_N : ℝ≥0) : ℝ) =
      (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ) := by rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
  rw [hcoe]
  have hsplit : η h u + h ^ (p + 1) • N u p₀ - (η h v + h ^ (p + 1) • N v p₀) =
      (η h u - η h v) + h ^ (p + 1) • (N u p₀ - N v p₀) := by rw [smul_sub]; abel
  have hnorm := hsplit ▸ norm_add_le (η h u - η h v) (h ^ (p + 1) • (N u p₀ - N v p₀))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hh (p + 1))] at hnorm
  have h1 : ‖η h u - η h v‖ ≤ (L_η : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hη.dist_le_mul u v
  have h2 : ‖N u p₀ - N v p₀‖ ≤ (L_N : ℝ) * ‖u - v‖ := by
    simpa [dist_eq_norm] using hN.dist_le_mul u v
  linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hh (p + 1))]

/-- A feedforward neural network `Φ : NeuralNetwork.ANN` with `K_ξ`-Lipschitz activation acting on
`(x, p₀) ↦ Fin.append x p₀` is `annSupLip Φ K_ξ`-Lipschitz in `x` for fixed `p₀`. -/
theorem lipschitzWith_ann_realizeAt_append (Φ : NeuralNetwork.ANN) {ξ : ℝ → ℝ} {K_ξ : ℝ≥0}
    (hξ : LipschitzWith K_ξ ξ) {n_x n_p : ℕ} (hin : Φ.inDim = n_x + n_p)
    (hout : Φ.outDim = n_x) (p₀ : Fin n_p → ℝ) :
    LipschitzWith (annSupLip Φ K_ξ)
      (fun x : Fin n_x → ℝ ↦ Φ.realizeAt ξ hin hout (Fin.append x p₀)) := by
  have hcast : ∀ {m n : ℕ} (h : m = n), LipschitzWith 1 (NeuralNetwork.castVec h) := fun h ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      exact fun i ↦ by simpa [NeuralNetwork.castVec_apply] using dist_le_pi_dist x y (i.cast h)
  have hcomp : LipschitzWith (1 * (annSupLip Φ K_ξ * (1 * 1)))
      (fun x : Fin n_x → ℝ ↦ Φ.realizeAt ξ hin hout (Fin.append x p₀)) :=
    (hcast hout.symm).comp ((lipschitzWith_ann_realize Φ hξ).comp
      ((hcast hin).comp (lipschitzWith_append_left p₀)))
  simpa using hcomp

/-- Richardson extrapolation `\tilde{x}^{\mathrm{rich}} = (2^p - 1)^{-1} (2^p x_{h_2} - x_{h_1})`
from Eq. `\eqref{eq:richardson}`. -/
noncomputable def richardsonExtrapolation [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (x_h1 x_h2 : E) : E :=
  ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • x_h2 - x_h1)

/-- Definitional unfolding of `richardsonExtrapolation`. -/
lemma richardsonExtrapolation_def [AddCommGroup E] [Module ℝ E] (p : ℕ) :
    richardsonExtrapolation (E := E) p =
      fun x_h1 x_h2 ↦ ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • x_h2 - x_h1) := rfl

/-- Evaluation formula for `richardsonExtrapolation`. -/
@[simp, grind =] theorem richardsonExtrapolation_apply [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (x_h1 x_h2 : E) :
    richardsonExtrapolation p x_h1 x_h2 =
      ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • x_h2 - x_h1) := rfl

private lemma two_pow_sub_one_pos {p : ℕ} (hp : 1 ≤ p) : 0 < (2 : ℝ) ^ p - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp)
  linarith

/-- Idempotence of `richardsonExtrapolation` on identical inputs when `1 ≤ p`. -/
theorem richardsonExtrapolation_self [AddCommGroup E] [Module ℝ E]
    {p : ℕ} (hp : 1 ≤ p) (x : E) : richardsonExtrapolation p x x = x := by
  have hden : 0 < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  rw [richardsonExtrapolation_apply, show (2 : ℝ) ^ p • x - x = ((2 : ℝ) ^ p - 1) • x by
    rw [sub_smul, one_smul], smul_smul, inv_mul_cancel₀ hden.ne', one_smul]

/-- Richardson extrapolation cancels the leading `O(h₁^p)` truncation error term when `1 ≤ p` and
`0 < h₁`, yielding an `O(h₁^(p+1))` error bound. -/
theorem richardsonExtrapolation_error_bound [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 ≤ p) {x_exact x_h1 x_h2 c : E} {h₁ C₁ C₂ : ℝ} (hh₁ : 0 < h₁)
    (herr₁ : ‖x_h1 - (x_exact + h₁ ^ p • c)‖ ≤ C₁ * h₁ ^ (p + 1))
    (herr₂ : ‖x_h2 - (x_exact + (h₁ / 2) ^ p • c)‖ ≤ C₂ * (h₁ / 2) ^ (p + 1)) :
    ‖richardsonExtrapolation p x_h1 x_h2 - x_exact‖ ≤
      ((C₁ + C₂ / 2) / ((2 : ℝ) ^ p - 1)) * h₁ ^ (p + 1) := by
  have hden : 0 < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  let r₁ : E := x_h1 - (x_exact + h₁ ^ p • c)
  let r₂ : E := x_h2 - (x_exact + (h₁ / 2) ^ p • c)
  have hcancel : (2 : ℝ) ^ p • ((h₁ / 2) ^ p • c) - h₁ ^ p • c = 0 := by
    rw [smul_smul, ← mul_pow, show (2 : ℝ) * (h₁ / 2) = h₁ by ring, sub_self]
  have hdiff : richardsonExtrapolation p x_h1 x_h2 - x_exact =
      ((2 : ℝ) ^ p - 1)⁻¹ • ((2 : ℝ) ^ p • r₂ - r₁) := by
    conv_lhs => rw [← richardsonExtrapolation_self hp x_exact]
    rw [richardsonExtrapolation_apply, richardsonExtrapolation_apply, ← smul_sub]
    congr 1
    have hx1 : x_h1 = x_exact + h₁ ^ p • c + r₁ := by simp [r₁]
    have hx2 : x_h2 = x_exact + (h₁ / 2) ^ p • c + r₂ := by simp [r₂]
    rw [hx1, hx2, smul_add, smul_add]
    have hlin : (2 : ℝ) ^ p • x_exact + (2 : ℝ) ^ p • ((h₁ / 2) ^ p • c) +
        (2 : ℝ) ^ p • r₂ - (x_exact + h₁ ^ p • c + r₁) -
        ((2 : ℝ) ^ p • x_exact - x_exact) =
        ((2 : ℝ) ^ p • ((h₁ / 2) ^ p • c) - h₁ ^ p • c) + ((2 : ℝ) ^ p • r₂ - r₁) := by abel
    rw [hlin, hcancel, zero_add]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le)]
  have htri : ‖(2 : ℝ) ^ p • r₂ - r₁‖ ≤ (2 : ℝ) ^ p * ‖r₂‖ + ‖r₁‖ := by
    simpa [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)] using
      norm_sub_le ((2 : ℝ) ^ p • r₂) r₁
  have h2pow : (2 : ℝ) ^ p * (C₂ * (h₁ / 2) ^ (p + 1)) = (C₂ / 2) * h₁ ^ (p + 1) := by
    rw [div_pow, pow_succ (2 : ℝ) p]; field_simp
  have hcomb : (2 : ℝ) ^ p * ‖r₂‖ + ‖r₁‖ ≤ (C₁ + C₂ / 2) * h₁ ^ (p + 1) := by
    linarith [herr₁, mul_le_mul_of_nonneg_left herr₂ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p), h2pow]
  exact (mul_le_mul_of_nonneg_left (htri.trans hcomb) (inv_nonneg.mpr hden.le)).trans_eq (by ring)

end EnhancedSolvers

/-! ### Section 3.4: Global Error Analysis (Proposition 1) -/

section GlobalErrorAnalysis

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Piecewise global error bound from Proposition 1 (`\label{eq:error_bound}`). -/
noncomputable def enhancedErrorBound (α ε h : ℝ) (p k : ℕ) : ℝ :=
  if 1 < α then (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) * (ε * h ^ (p + 1))
  else if α = 1 then (k + 1 : ℕ) * (ε * h ^ (p + 1))
  else (ε * h ^ (p + 1)) / (1 - α)

/-- Definitional unfolding of `enhancedErrorBound`. -/
lemma enhancedErrorBound_def (α ε h : ℝ) (p : ℕ) : enhancedErrorBound α ε h p = fun k ↦
    if 1 < α then (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) * (ε * h ^ (p + 1))
    else if α = 1 then (k + 1 : ℕ) * (ε * h ^ (p + 1))
    else (ε * h ^ (p + 1)) / (1 - α) := rfl

/-- Evaluation formula for `enhancedErrorBound`. -/
@[simp, grind =] theorem enhancedErrorBound_apply (α ε h : ℝ) (p k : ℕ) :
    enhancedErrorBound α ε h p k =
      if 1 < α then (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) * (ε * h ^ (p + 1))
      else if α = 1 then (k + 1 : ℕ) * (ε * h ^ (p + 1))
      else (ε * h ^ (p + 1)) / (1 - α) := rfl

/-- Branch evaluation of `enhancedErrorBound` when `1 < α`. -/
lemma enhancedErrorBound_of_one_lt {α : ℝ} (hα : 1 < α) (ε h : ℝ) (p k : ℕ) :
    enhancedErrorBound α ε h p k =
      (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) * (ε * h ^ (p + 1)) := by
  simp [enhancedErrorBound_apply, hα]

/-- Branch evaluation of `enhancedErrorBound` when `α = 1`. -/
lemma enhancedErrorBound_of_eq_one {α : ℝ} (hα : α = 1) (ε h : ℝ) (p k : ℕ) :
    enhancedErrorBound α ε h p k = (k + 1 : ℕ) * (ε * h ^ (p + 1)) := by
  subst hα; simp [enhancedErrorBound_apply]

/-- Branch evaluation of `enhancedErrorBound` when `α < 1`. -/
lemma enhancedErrorBound_of_lt_one {α : ℝ} (hα : α < 1) (ε h : ℝ) (p k : ℕ) :
    enhancedErrorBound α ε h p k = (ε * h ^ (p + 1)) / (1 - α) := by
  simp [enhancedErrorBound_apply, not_lt.mpr hα.le, ne_of_lt hα]

/-- One-step global error recurrence `‖e_{k+1}‖ ≤ α * ‖e_k‖ + ‖r(k, x₀, p₀) - h^{p+1} N(...)‖`
where `α = L_η + h ^ (p + 1) * L_N`. -/
theorem norm_enhancedTrajectory_sub_succ_le (ν : ℝ → E → P → E) (η : ℝ → E → E)
    (N : E → P → E) (p : ℕ) {h : ℝ} (hh : 0 ≤ h) (p₀ : P) (x₀ : E) {L_η L_N : ℝ≥0}
    (hη : LipschitzWith L_η (η h)) (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) *
        ‖enhancedTrajectory η N p h p₀ x₀ k - ν (k * h) x₀ p₀‖ +
        ‖localError ν η h k x₀ p₀ - h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀‖ := by
  rw [enhancedTrajectory_succ]
  set x_tilde := enhancedTrajectory η N p h p₀ x₀ k
  set x_exact := ν (k * h) x₀ p₀
  have hsplit : enhancedDiscreteFlow η N p h p₀ x_tilde - ν ((k + 1 : ℕ) * h) x₀ p₀ =
      (enhancedDiscreteFlow η N p h p₀ x_tilde - enhancedDiscreteFlow η N p h p₀ x_exact) -
        (localError ν η h k x₀ p₀ - h ^ (p + 1) • N x_exact p₀) := by
    simp only [enhancedDiscreteFlow_apply, localError_apply, x_exact]; abel
  have htri :
      ‖enhancedDiscreteFlow η N p h p₀ x_tilde - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
        ‖enhancedDiscreteFlow η N p h p₀ x_tilde - enhancedDiscreteFlow η N p h p₀ x_exact‖ +
          ‖localError ν η h k x₀ p₀ - h ^ (p + 1) • N x_exact p₀‖ := hsplit ▸ norm_sub_le _ _
  have hlip :
      ‖enhancedDiscreteFlow η N p h p₀ x_tilde - enhancedDiscreteFlow η N p h p₀ x_exact‖ ≤
        ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) * ‖x_tilde - x_exact‖ := by
    have hdist := (lipschitzWith_enhancedDiscreteFlow η N p hh p₀ hη hN).dist_le_mul x_tilde x_exact
    rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk] at hdist
  exact htri.trans (add_le_add hlip le_rfl)

/-- Geometric-sum unrolling of the global error recurrence:
`‖e_{k+1}‖ ≤ (ε * h ^ (p + 1)) * ∑ j ∈ Finset.range (k + 1), α ^ j`. -/
theorem norm_enhancedTrajectory_sub_le_geom_sum {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {N : E → P → E} {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) {p₀ : P} {x₀ : E}
    (hν0 : ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ)
    (hloc : ∀ m ≤ k, ‖localError ν η h m x₀ p₀ - h ^ (p + 1) • N (ν (m * h) x₀ p₀) p₀‖ ≤
      ε * h ^ (p + 1)) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      (ε * h ^ (p + 1)) *
        ∑ j ∈ Finset.range (k + 1), ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) ^ j := by
  set α : ℝ := (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  induction k with
  | zero =>
    have hstep := norm_enhancedTrajectory_sub_succ_le ν η N p hh p₀ x₀ hη hN 0
    have he0 : ‖enhancedTrajectory η N p h p₀ x₀ 0 - ν ((0 : ℕ) * h) x₀ p₀‖ = 0 := by simp [hν0]
    rw [he0, mul_zero, zero_add] at hstep
    simpa using hstep.trans (by simpa using hloc 0 le_rfl)
  | succ m ih =>
    have ihm := ih (fun j hj ↦ hloc j (Nat.le_succ_of_le hj))
    have hstep := norm_enhancedTrajectory_sub_succ_le ν η N p hh p₀ x₀ hη hN (m + 1)
    have hsum : ∑ j ∈ Finset.range (m + 1 + 1), α ^ j =
        α * ∑ j ∈ Finset.range (m + 1), α ^ j + 1 := by
      rw [Finset.sum_range_succ', pow_zero]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' α j
    calc
      ‖enhancedTrajectory η N p h p₀ x₀ (m + 1 + 1) - ν ((m + 1 + 1 : ℕ) * h) x₀ p₀‖
          ≤ α * ‖enhancedTrajectory η N p h p₀ x₀ (m + 1) - ν ((m + 1 : ℕ) * h) x₀ p₀‖ +
              ‖localError ν η h (m + 1) x₀ p₀ -
                h ^ (p + 1) • N (ν ((m + 1 : ℕ) * h) x₀ p₀) p₀‖ := hstep
      _ ≤ α * ((ε * h ^ (p + 1)) * ∑ j ∈ Finset.range (m + 1), α ^ j) + ε * h ^ (p + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ihm hα_nn) (hloc (m + 1) le_rfl)
      _ = (ε * h ^ (p + 1)) * ∑ j ∈ Finset.range (m + 1 + 1), α ^ j := by rw [hsum]; ring

private lemma mul_geom_sum_le_enhancedErrorBound {α ε h : ℝ} {p : ℕ} (hα : 0 ≤ α)
    (hβ : 0 ≤ ε * h ^ (p + 1)) (k : ℕ) :
    (ε * h ^ (p + 1)) * ∑ j ∈ Finset.range (k + 1), α ^ j ≤ enhancedErrorBound α ε h p k := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · rw [enhancedErrorBound_of_lt_one hlt, geom_sum_eq hlt.ne,
      ← neg_sub (1 : ℝ) (α ^ (k + 1)), ← neg_sub (1 : ℝ) α, neg_div_neg_eq]
    have hdiv : (1 - α ^ (k + 1)) / (1 - α) ≤ 1 / (1 - α) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hα (k + 1))) (sub_pos.mpr hlt).le
    exact (mul_le_mul_of_nonneg_left hdiv hβ).trans_eq (by ring)
  · rw [enhancedErrorBound_of_eq_one rfl]; simp [mul_comm]
  · rw [enhancedErrorBound_of_one_lt hgt, geom_sum_eq hgt.ne']
    have hpow : α ^ (k + 1) ≤ Real.exp ((k + 1 : ℕ) * (α - 1)) :=
      (pow_le_pow_left₀ hα (by linarith [Real.add_one_le_exp (α - 1)]) (k + 1)).trans_eq
        (Real.exp_nat_mul (α - 1) (k + 1)).symm
    have hdiv : (α ^ (k + 1) - 1) / (α - 1) ≤
        (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) (sub_pos.mpr hgt).le
    exact (mul_le_mul_of_nonneg_left hdiv hβ).trans_eq (by ring)

/-- Proposition 1 (`\label{eq:error_bound}`): pointwise global error bound for the enhanced
integrator trajectory relative to an exact flow `ν` satisfying `ν 0 x₀ p₀ = x₀`. -/
theorem globalErrorBound_enhanced {ν : ℝ → E → P → E} {η : ℝ → E → E} {N : E → P → E}
    {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) {p₀ : P} {x₀ : E}
    (hν0 : ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ)
    (hloc : ∀ m ≤ k, ‖localError ν η h m x₀ p₀ - h ^ (p + 1) • N (ν (m * h) x₀ p₀) p₀‖ ≤
      ε * h ^ (p + 1)) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      enhancedErrorBound ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) ε h p k :=
  (norm_enhancedTrajectory_sub_le_geom_sum hh hν0 hη hN k hloc).trans
    (mul_geom_sum_le_enhancedErrorBound (by positivity)
      (mul_nonneg hε (pow_nonneg hh (p + 1))) k)

/-- Domain-quantified Proposition 1 (`\label{eq:error_bound}`): uniform global error bound over
all steps `k ∈ ℕ`, initial states `x₀ ∈ S_x`, and parameters `p₀ ∈ S_p`. -/
theorem globalErrorBound_enhanced_on (S_x : Set E) (S_p : Set P) {ν : ℝ → E → P → E}
    {η : ℝ → E → E} {N : E → P → E} {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hν0 : ∀ x₀ ∈ S_x, ∀ p₀ ∈ S_p, ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0}
    (hη : LipschitzWith L_η (η h)) (hN : ∀ p₀ ∈ S_p, LipschitzWith L_N (fun x ↦ N x p₀))
    (hloc : ∀ k : ℕ, ∀ x₀ ∈ S_x, ∀ p₀ ∈ S_p,
      ‖localError ν η h k x₀ p₀ - h ^ (p + 1) • N (ν (k * h) x₀ p₀) p₀‖ ≤ ε * h ^ (p + 1)) :
    ∀ k : ℕ, ∀ x₀ ∈ S_x, ∀ p₀ ∈ S_p,
      ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
        enhancedErrorBound ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) ε h p k :=
  fun k x₀ hx₀ p₀ hp₀ ↦ globalErrorBound_enhanced hh hε (hν0 x₀ hx₀ p₀ hp₀) hη (hN p₀ hp₀) k
    fun m _ ↦ hloc m x₀ hx₀ p₀ hp₀

/-- Proposition 1 corollary in the expansive regime `1 < L_η + h ^ (p + 1) * L_N`. -/
theorem globalErrorBound_enhanced_of_one_lt {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {N : E → P → E} {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) {p₀ : P} {x₀ : E}
    (hν0 : ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (hα : 1 < (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ))
    (k : ℕ) (hloc : ∀ m ≤ k, ‖localError ν η h m x₀ p₀ -
      h ^ (p + 1) • N (ν (m * h) x₀ p₀) p₀‖ ≤ ε * h ^ (p + 1)) :
    let α : ℝ := (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      (Real.exp ((k + 1 : ℕ) * (α - 1)) - 1) / (α - 1) * (ε * h ^ (p + 1)) :=
  (globalErrorBound_enhanced hh hε hν0 hη hN k hloc).trans_eq
    (enhancedErrorBound_of_one_lt hα ε h p k)

/-- Proposition 1 corollary in the neutral regime `L_η + h ^ (p + 1) * L_N = 1`. -/
theorem globalErrorBound_enhanced_of_eq_one {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {N : E → P → E} {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) {p₀ : P} {x₀ : E}
    (hν0 : ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (hα : (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ) = 1)
    (k : ℕ) (hloc : ∀ m ≤ k, ‖localError ν η h m x₀ p₀ -
      h ^ (p + 1) • N (ν (m * h) x₀ p₀) p₀‖ ≤ ε * h ^ (p + 1)) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      (k + 1 : ℕ) * (ε * h ^ (p + 1)) :=
  (globalErrorBound_enhanced hh hε hν0 hη hN k hloc).trans_eq
    (enhancedErrorBound_of_eq_one hα ε h p k)

/-- Proposition 1 corollary in the contractive regime `L_η + h ^ (p + 1) * L_N < 1`. -/
theorem globalErrorBound_enhanced_of_lt_one {ν : ℝ → E → P → E} {η : ℝ → E → E}
    {N : E → P → E} {p : ℕ} {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) {p₀ : P} {x₀ : E}
    (hν0 : ν 0 x₀ p₀ = x₀) {L_η L_N : ℝ≥0} (hη : LipschitzWith L_η (η h))
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (hα : (L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ) < 1)
    (k : ℕ) (hloc : ∀ m ≤ k, ‖localError ν η h m x₀ p₀ -
      h ^ (p + 1) • N (ν (m * h) x₀ p₀) p₀‖ ≤ ε * h ^ (p + 1)) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - ν ((k + 1 : ℕ) * h) x₀ p₀‖ ≤
      (ε * h ^ (p + 1)) / (1 - ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ))) :=
  (globalErrorBound_enhanced hh hε hν0 hη hN k hloc).trans_eq
    (enhancedErrorBound_of_lt_one hα ε h p k)

/-- Global Lipschitz bound `1 + h * (K + h * K ^ 2 / 2)` for `heunDiscreteFlow f p₀ h`
when `0 ≤ h` and `y ↦ f (y, p₀)` is `K`-Lipschitz. -/
theorem lipschitzWith_heunDiscreteFlow (f : E × P → E) (p₀ : P) {K : ℝ≥0}
    (hf : LipschitzWith K (fun y ↦ f (y, p₀))) {h : ℝ} (hh : 0 ≤ h) :
    LipschitzWith (NNReal.mk (1 + h * ((K : ℝ) + h * (K : ℝ) ^ 2 / 2)) (by positivity))
      (heunDiscreteFlow f p₀ h) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [heunDiscreteFlow_apply]
  · exact (hasLipschitzIncrement_heunDiscreteFlow f p₀ K.coe_nonneg
      (fun x y ↦ by simpa [dist_eq_norm] using hf.dist_le_mul x y) h).norm_sub_le
      ⟨hh_pos, le_rfl⟩ u v

/-- Specialization of Proposition 1 (`globalErrorBound_enhanced`) to `paramFlow f p₀ hf`. -/
theorem globalErrorBound_enhanced_paramFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0}
    (p₀ : P) (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (η : ℝ → E → E) (N : E → P → E)
    (p : ℕ) {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 ≤ ε) (x₀ : E) {L_η L_N : ℝ≥0}
    (hη : LipschitzWith L_η (η h)) (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ)
    (hloc : ∀ m ≤ k, ‖paramFlow f p₀ hf ((m + 1 : ℕ) * h) x₀ -
      η h (paramFlow f p₀ hf (m * h) x₀) -
      h ^ (p + 1) • N (paramFlow f p₀ hf (m * h) x₀) p₀‖ ≤ ε * h ^ (p + 1)) :
    ‖enhancedTrajectory η N p h p₀ x₀ (k + 1) - paramFlow f p₀ hf ((k + 1 : ℕ) * h) x₀‖ ≤
      enhancedErrorBound ((L_η : ℝ) + h ^ (p + 1) * (L_N : ℝ)) ε h p k :=
  globalErrorBound_enhanced (ν := fun t x _ ↦ paramFlow f p₀ hf t x) hh hε
    (paramFlow_zero f p₀ hf x₀) hη hN k hloc

/-- Specialization of Proposition 1 to Forward Euler (`eulerDiscreteFlow`, `p = 1`) along
`paramFlow f p₀ hf`. -/
theorem globalErrorBound_enhanced_eulerDiscreteFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0}
    (p₀ : P) (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (N : E → P → E) {h ε : ℝ}
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (x₀ : E) {L_N : ℝ≥0}
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ)
    (hloc : ∀ m ≤ k, ‖paramFlow f p₀ hf ((m + 1 : ℕ) * h) x₀ -
      eulerDiscreteFlow f p₀ h (paramFlow f p₀ hf (m * h) x₀) -
      h ^ 2 • N (paramFlow f p₀ hf (m * h) x₀) p₀‖ ≤ ε * h ^ 2) :
    ‖enhancedTrajectory (eulerDiscreteFlow f p₀) N 1 h p₀ x₀ (k + 1) -
      paramFlow f p₀ hf ((k + 1 : ℕ) * h) x₀‖ ≤
      enhancedErrorBound (1 + h * (K : ℝ) + h ^ 2 * (L_N : ℝ)) ε h 1 k := by
  have hbound := globalErrorBound_enhanced_paramFlow f p₀ hf (eulerDiscreteFlow f p₀) N 1
    hh hε x₀ (lipschitzWith_eulerDiscreteFlow f p₀ hf h) hN k hloc
  have hα : ((1 + ‖h‖₊ * K : ℝ≥0) : ℝ) + h ^ (1 + 1) * (L_N : ℝ) =
      1 + h * (K : ℝ) + h ^ 2 * (L_N : ℝ) := by simp [Real.norm_of_nonneg hh]
  rwa [hα] at hbound

/-- Specialization of Proposition 1 to Heun's method (`heunDiscreteFlow`, `p = 2`) along
`paramFlow f p₀ hf`. -/
theorem globalErrorBound_enhanced_heunDiscreteFlow [CompleteSpace E] (f : E × P → E) {K : ℝ≥0}
    (p₀ : P) (hf : LipschitzWith K (fun x ↦ f (x, p₀))) (N : E → P → E) {h ε : ℝ}
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (x₀ : E) {L_N : ℝ≥0}
    (hN : LipschitzWith L_N (fun x ↦ N x p₀)) (k : ℕ)
    (hloc : ∀ m ≤ k, ‖paramFlow f p₀ hf ((m + 1 : ℕ) * h) x₀ -
      heunDiscreteFlow f p₀ h (paramFlow f p₀ hf (m * h) x₀) -
      h ^ 3 • N (paramFlow f p₀ hf (m * h) x₀) p₀‖ ≤ ε * h ^ 3) :
    ‖enhancedTrajectory (heunDiscreteFlow f p₀) N 2 h p₀ x₀ (k + 1) -
      paramFlow f p₀ hf ((k + 1 : ℕ) * h) x₀‖ ≤
      enhancedErrorBound
        (1 + h * ((K : ℝ) + h * (K : ℝ) ^ 2 / 2) + h ^ 3 * (L_N : ℝ)) ε h 2 k := by
  have hbound := globalErrorBound_enhanced_paramFlow f p₀ hf (heunDiscreteFlow f p₀) N 2
    hh hε x₀ (lipschitzWith_heunDiscreteFlow f p₀ hf hh) hN k hloc
  have hα : (NNReal.mk (1 + h * ((K : ℝ) + h * (K : ℝ) ^ 2 / 2)) (by positivity) : ℝ) +
      h ^ (2 + 1) * (L_N : ℝ) =
      1 + h * ((K : ℝ) + h * (K : ℝ) ^ 2 / 2) + h ^ 3 * (L_N : ℝ) := by rw [NNReal.coe_mk]
  rwa [hα] at hbound

end GlobalErrorAnalysis

end

end Papers.arxiv_2504_05493
