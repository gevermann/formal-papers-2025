module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharine Fisher, Youssef Marzouk, "Can
   Bayesian Neural Networks Make Confident Predictions?", arXiv:2501.11773 (v1),
   https://arxiv.org/abs/2501.11773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11773.ConditionalGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Posterior Mixture Representation, Variance Reduction, and ReLU Scaling

This module formalizes the posterior mixture representation of Section 2 (`\label{model}`,
Eqs. (5) and (7)) and the variance reduction and prior normalization properties of Section 3
(`\label{gaussian}`) of Fisher and Marzouk (`arXiv:2501.11773v1`), *Can Bayesian Neural Networks
Make Confident Predictions?*:

* **Bayes' rule and likelihood-ratio mixture weights (Eq. (7))**:
  `posteriorWeight_eq_inv_one_add_sum`, `posteriorWeight_uniformDiscretePrior`, and
  `posteriorWeight_uniformDiscretePrior_le_iff`.
* **Gaussian mixture predictive density and moments (Eq. (5))**:
  `posteriorPredictiveMeasure_eq_withDensity`, `posteriorPredictivePDF_nonneg`,
  `integral_id_posteriorPredictiveMeasure`, and `variance_id_posteriorPredictiveMeasure`.
* **Data conditioning variance reduction and ReLU prior scaling (Section 3)**:
  `condPredVar_le_priorPredVar`, `condPredVar_lt_priorPredVar`, and
  `relu_gaussian_unit_variance_constant` (`c = 2π / (π - 1)`).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2501_11773

/-! ### Posterior Mixture Weights, Density, Moments, and Variance Reduction -/

/-- Likelihood-ratio form of Bayes' rule:
`ℙ(Θ^(j) | X_1, Y) = (1 + ∑_{k ≠ j} (ρ_k ℒ(Θ^(k))) / (ρ_j ℒ(Θ^(j))))⁻¹`. -/
theorem posteriorWeight_eq_inv_one_add_sum {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    {j : Fin J} (hj : 0 < prior.weights.weights j) :
    posteriorWeight prior γ X₁ Y j =
      (1 + ∑ k ∈ Finset.univ.erase j,
        ((prior.weights.weights k : ℝ) *
          marginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates k) X₁) Y) /
        ((prior.weights.weights j : ℝ) *
          marginalLikelihood (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y))⁻¹ := by
  let a : Fin J → ℝ := fun k =>
    (prior.weights.weights k : ℝ) *
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (prior.candidates k) X₁) Y
  have haj : 0 < a j :=
    mul_pos (NNReal.coe_pos.mpr hj) (marginalLikelihood_pos _ hγ _ Y)
  have hevid : posteriorEvidence prior γ X₁ Y = a j + ∑ k ∈ Finset.univ.erase j, a k := by
    rw [posteriorEvidence_def]
    exact (Finset.add_sum_erase Finset.univ a (Finset.mem_univ j)).symm
  have hsum :
      1 + ∑ k ∈ Finset.univ.erase j, a k / a j = posteriorEvidence prior γ X₁ Y / a j := by
    rw [← Finset.sum_div, ← div_self haj.ne', ← add_div, hevid]
  rw [posteriorWeight_def]
  change a j / posteriorEvidence prior γ X₁ Y = (1 + ∑ k ∈ Finset.univ.erase j, a k / a j)⁻¹
  rw [hsum, inv_div]

/-- Under a uniform discrete prior `ρ_j = 1 / J`, the posterior weights simplify to normalized
marginal likelihoods `ℒ(Θ^(j)) / ∑_k ℒ(Θ^(k))`. -/
theorem posteriorWeight_uniformDiscretePrior {L J n : ℕ} (arch : BNNArchitecture L)
    (hJ : 0 < J) (candidates : Fin J → InteriorParams arch) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j : Fin J) :
    posteriorWeight (uniformDiscretePrior arch hJ candidates) γ X₁ Y j =
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (candidates j) X₁) Y /
      ∑ k : Fin J,
        marginalLikelihood (arch.d (Fin.last L)) γ
          (forwardBatch arch (candidates k) X₁) Y := by
  have hc : ((J : ℝ≥0)⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hJ.ne')
  rw [posteriorWeight_def, posteriorEvidence_def]
  simp only [uniformDiscretePrior_candidates, uniformDiscretePrior_weights,
    uniformWeights_apply, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- Under a uniform discrete prior `ρ_j = 1 / J`, candidate `j` receives at least as much
posterior weight as candidate `k` if and only if `ℒ(Θ^(j)) ≥ ℒ(Θ^(k))`. -/
theorem posteriorWeight_uniformDiscretePrior_le_iff {L J n : ℕ} (arch : BNNArchitecture L)
    (hJ : 0 < J) (candidates : Fin J → InteriorParams arch) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ) (j k : Fin J) :
    posteriorWeight (uniformDiscretePrior arch hJ candidates) γ X₁ Y j ≤
      posteriorWeight (uniformDiscretePrior arch hJ candidates) γ X₁ Y k ↔
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (candidates j) X₁) Y ≤
      marginalLikelihood (arch.d (Fin.last L)) γ
        (forwardBatch arch (candidates k) X₁) Y := by
  rw [posteriorWeight_uniformDiscretePrior arch hJ candidates γ,
    posteriorWeight_uniformDiscretePrior arch hJ candidates γ]
  have hden :
      0 < ∑ i : Fin J,
        marginalLikelihood (arch.d (Fin.last L)) γ
          (forwardBatch arch (candidates i) X₁) Y := by
    have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
    exact Finset.sum_pos (fun i _ => marginalLikelihood_pos _ hγ _ Y) Finset.univ_nonempty
  exact div_le_div_iff_of_pos_right hden

/-- Posterior predictive distribution `π(ỹ | X_1, Y, x̃_1)` is absolutely continuous with respect
to Lebesgue measure with density `posteriorPredictivePDF`. -/
theorem posteriorPredictiveMeasure_eq_withDensity {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) :
    posteriorPredictiveMeasure prior hγ X₁ Y x_tilde₀ =
      volume.withDensity fun y =>
        ENNReal.ofReal (posteriorPredictivePDF prior γ X₁ Y x_tilde₀ y) := by
  rw [posteriorPredictiveMeasure_def, TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity]
  · refine withDensity_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [TauCeti.Probability.gaussianMixturePDF_eq_ofReal,
      TauCeti.Probability.gaussianMixturePDFReal_def, posteriorPredictivePDF_def]
    simp only [posteriorSimplex_weights_apply, condPredPDF_def]
  · intro j _
    exact (Real.toNNReal_pos.mpr (condPredVar_pos _ hγ _ _)).ne'

/-- Posterior predictive density `posteriorPredictivePDF` is everywhere nonnegative. -/
theorem posteriorPredictivePDF_nonneg {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) (γ : ℝ)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) (y_tilde : ℝ) :
    0 ≤ posteriorPredictivePDF prior γ X₁ Y x_tilde₀ y_tilde := by
  rw [posteriorPredictivePDF_def]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [posteriorWeight_def, posteriorEvidence_def, condPredPDF_def]
  refine mul_nonneg ?_ (gaussianPDFReal_nonneg _ _ _)
  exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (marginalLikelihood_nonneg _ _ _ _))
    (Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (marginalLikelihood_nonneg _ _ _ _))
where
  marginalLikelihood_nonneg {m : ℕ} (q : ℕ) (σ : ℝ)
      (M : Matrix (Fin q) (Fin m) ℝ) (v : Fin m → ℝ) :
      0 ≤ marginalLikelihood q σ M v := by
    rw [marginalLikelihood_def]
    exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Posterior predictive mean `𝔼[ỹ | X_1, Y, x̃_1]` is the posterior-weighted average of the
conditional predictive means across candidate interior parameters. -/
theorem integral_id_posteriorPredictiveMeasure {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) :
    ∫ y, y ∂posteriorPredictiveMeasure prior hγ X₁ Y x_tilde₀ =
      ∑ j : Fin J,
        posteriorWeight prior γ X₁ Y j *
          condPredMean (arch.d (Fin.last L)) γ
            (forwardBatch arch (prior.candidates j) X₁) Y
            (forwardFeatures arch (prior.candidates j) x_tilde₀) := by
  rw [posteriorPredictiveMeasure_def, TauCeti.Probability.integral_id_gaussianMixtureMeasure]
  simp only [posteriorSimplex_weights_apply]

/-- Law of total variance for the posterior predictive mixture:
`Var(ỹ | X_1, Y, x̃_1) = ∑_j ℙ(Θ^(j) | X_1, Y) (Var_j + (μ_j - μ̄)²)`. -/
theorem variance_id_posteriorPredictiveMeasure {L J n : ℕ} {arch : BNNArchitecture L}
    (prior : DiscretePrior arch J) {γ : ℝ} (hγ : γ ≠ 0)
    (X₁ : Matrix (Fin (arch.d 0)) (Fin n) ℝ) (Y : Fin n → ℝ)
    (x_tilde₀ : Fin (arch.d 0) → ℝ) :
    Var[id; posteriorPredictiveMeasure prior hγ X₁ Y x_tilde₀] =
      ∑ j : Fin J,
        posteriorWeight prior γ X₁ Y j *
          (condPredVar (arch.d (Fin.last L)) γ
              (forwardBatch arch (prior.candidates j) X₁)
              (forwardFeatures arch (prior.candidates j) x_tilde₀) +
            (condPredMean (arch.d (Fin.last L)) γ
                (forwardBatch arch (prior.candidates j) X₁) Y
                (forwardFeatures arch (prior.candidates j) x_tilde₀) -
              ∑ k : Fin J,
                posteriorWeight prior γ X₁ Y k *
                  condPredMean (arch.d (Fin.last L)) γ
                    (forwardBatch arch (prior.candidates k) X₁) Y
                    (forwardFeatures arch (prior.candidates k) x_tilde₀)) ^ 2) := by
  rw [posteriorPredictiveMeasure_def, TauCeti.Probability.variance_id_gaussianMixtureMeasure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [posteriorSimplex_weights_apply,
    Real.coe_toNNReal _ (condPredVar_pos _ hγ _ _).le]
  simp only [posteriorSimplex_weights_apply]

/-- Prior predictive variance `γ² + p⁻¹ ‖x̃_L‖²` given interior feature vector `x̃_L`. -/
def priorPredVar (p : ℕ) (γ : ℝ) (x_tilde : Fin p → ℝ) : ℝ :=
  γ ^ 2 + (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde)

theorem priorPredVar_def (p : ℕ) (γ : ℝ) (x_tilde : Fin p → ℝ) :
    priorPredVar p γ x_tilde = γ ^ 2 + (p : ℝ)⁻¹ * (x_tilde ⬝ᵥ x_tilde) := (rfl)

/-- Uncertainty reduction: conditioning on training data never increases component predictive
variance (`condPredVar ≤ priorPredVar`). -/
theorem condPredVar_le_priorPredVar {n : ℕ} (p : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) :
    condPredVar p γ X_L x_tilde ≤ priorPredVar p γ x_tilde := by
  rw [condPredVar_eq_schurComplement p hγ X_L x_tilde, priorPredVar_def]
  have hinv : (gramKernelN p γ X_L)⁻¹.PosSemidef :=
    (gramKernelN_posDef p hγ X_L).posSemidef.inv
  have hquad : 0 ≤ (X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde)) := by
    simpa using hinv.dotProduct_mulVec_nonneg (X_Lᵀ *ᵥ x_tilde)
  have hsub :
      0 ≤ (p : ℝ)⁻¹ ^ 2 * ((X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde))) :=
    mul_nonneg (sq_nonneg _) hquad
  linarith

/-- Strict uncertainty reduction: when `0 < p`, `γ ≠ 0`, and `X_Lᵀ x̃_L ≠ 0`, the conditional
predictive variance is strictly smaller than the prior predictive variance. -/
theorem condPredVar_lt_priorPredVar {n : ℕ} {p : ℕ} (hp : 0 < p) {γ : ℝ} (hγ : γ ≠ 0)
    (X_L : Matrix (Fin p) (Fin n) ℝ) (x_tilde : Fin p → ℝ) (hx : X_Lᵀ *ᵥ x_tilde ≠ 0) :
    condPredVar p γ X_L x_tilde < priorPredVar p γ x_tilde := by
  rw [condPredVar_eq_schurComplement p hγ X_L x_tilde, priorPredVar_def]
  have hinv : (gramKernelN p γ X_L)⁻¹.PosDef :=
    (gramKernelN_posDef p hγ X_L).inv
  have hquad : 0 < (X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde)) := by
    simpa using hinv.re_dotProduct_pos hx
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 :=
    sq_pos_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hp))
  have hsub :
      0 < (p : ℝ)⁻¹ ^ 2 * ((X_Lᵀ *ᵥ x_tilde) ⬝ᵥ ((gramKernelN p γ X_L)⁻¹ *ᵥ (X_Lᵀ *ᵥ x_tilde))) :=
    mul_pos hp_pos hquad
  linarith

/-! ### Two-Layer ReLU Variance and Second-Moment Normalization Constants -/

private theorem gaussianPDFReal_zero_one_zero :
    gaussianPDFReal 0 1 0 = 1 / √(2 * π) := by
  rw [gaussianPDFReal_def]
  simp

/-- First moment `𝔼[relu(z)] = 1 / √(2π)` for `z ~ 𝒩(0, 1)`, derived from
`ProbabilityTheory.integral_max_zero_gaussianReal`. -/
theorem integral_relu_gaussianReal_zero_one :
    ∫ x, NeuralNetwork.relu x ∂gaussianReal 0 1 = 1 / √(2 * π) := by
  have heq : (fun x : ℝ => NeuralNetwork.relu x) = fun x => max x 0 :=
    funext NeuralNetwork.relu_def
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  rw [heq, h1, ProbabilityTheory.integral_max_zero_gaussianReal 0 one_pos]
  simp

/-- Second moment `𝔼[relu(z)²] = 1 / 2` for `z ~ 𝒩(0, 1)`, derived from
`ProbabilityTheory.integral_sq_max_zero_gaussianReal`. -/
theorem integral_relu_sq_gaussianReal_zero_one :
    ∫ x, NeuralNetwork.relu x ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have heq : (fun x : ℝ => NeuralNetwork.relu x ^ 2) = fun x => (max x 0) ^ 2 :=
    funext fun x => by rw [NeuralNetwork.relu_def]
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  rw [heq, h1, ProbabilityTheory.integral_sq_max_zero_gaussianReal 0 one_pos]
  simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

/-- Variance `Var[relu(z)] = (π - 1) / (2π)` for `z ~ 𝒩(0, 1)`, derived from
`ProbabilityTheory.variance_max_zero_gaussianReal`. -/
theorem variance_relu_gaussianReal_zero_one :
    Var[NeuralNetwork.relu; gaussianReal 0 1] = (π - 1) / (2 * π) := by
  have heq : NeuralNetwork.relu = fun x : ℝ => max x 0 :=
    funext NeuralNetwork.relu_def
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  rw [heq, h1, ProbabilityTheory.variance_max_zero_gaussianReal 0 one_pos]
  simp only [zero_mul, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, zero_add, one_mul, add_zero,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, gaussianPDFReal_zero_one_zero]
  have hπ : 0 < π := Real.pi_pos
  have hsq : (1 / √(2 * π)) ^ 2 = 1 / (2 * π) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hsq]
  field_simp [hπ.ne']

/-- Hidden-unit ReLU variance normalization identity: setting `c = 2π / (π - 1)` normalizes the
centered hidden-unit variance `c · Var[relu(z)] = 1` for `z ~ 𝒩(0, 1)` (whereas normalizing the
uncentered second moment `c · 𝔼[relu(z)²] = 1` that governs zero-mean readout variance gives
`c = 2`; see `relu_gaussian_second_moment_constant`). -/
theorem relu_gaussian_unit_variance_constant :
    0 < 2 * π / (π - 1) ∧
      (2 * π / (π - 1)) * Var[NeuralNetwork.relu; gaussianReal 0 1] = 1 := by
  have hpi_gt : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hsub_pos : 0 < π - 1 := sub_pos.mpr hpi_gt
  have hpi_pos : 0 < π := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [variance_relu_gaussianReal_zero_one]
  field_simp [hsub_pos.ne', hpi_pos.ne']

/-- Uncentered ReLU second-moment (He/Kaiming) normalization identity: `2 · 𝔼[relu(z)²] = 1` for
`z ~ 𝒩(0, 1)`, whereas `(2π / (π - 1)) · 𝔼[relu(z)²] = π / (π - 1) > 1`. -/
theorem relu_gaussian_second_moment_constant :
    2 * ∫ x, NeuralNetwork.relu x ^ 2 ∂gaussianReal 0 1 = 1 ∧
      1 < (2 * π / (π - 1)) * ∫ x, NeuralNetwork.relu x ^ 2 ∂gaussianReal 0 1 := by
  rw [integral_relu_sq_gaussianReal_zero_one]
  refine ⟨by norm_num, ?_⟩
  have hsub_pos : 0 < π - 1 := by linarith [Real.pi_gt_three]
  have heq : (2 * π / (π - 1)) * (1 / 2) = π / (π - 1) := by
    field_simp [hsub_pos.ne']
  rw [heq, one_lt_div hsub_pos]
  linarith

end Papers.arxiv_2501_11773
