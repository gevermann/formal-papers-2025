module
/- Source paper attribution (adapted work):
   Adapted from Jinchao Feng, Sui Tang (https://arxiv.org/abs/2505.07068); copyright (c) 2025
   the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2505.07068/README.md. -/
public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2505_07068.MotschTadmorODE
public import Papers.arxiv_2505_07068.VariationalLoss
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sparse Bayesian Learning for Motsch--Tadmor Interaction Kernel Identification

Formalization of Section 3.2--3.4 (lines 598--843) of Jinchao Feng and Sui Tang, *A Sparse
Bayesian Learning Algorithm for Estimation of Interaction Kernels in Motsch--Tadmor Model*
(`arXiv:2505.07068`, `main_SBL.tex`): noisy linear inverse
reformulation, velocity-noise covariance pushforward, SBL Gaussian likelihood and ARD prior,
exact conjugate Gaussian posterior factorization, marginal likelihood and log marginal likelihood,
hierarchical Gamma--Jeffreys hyperpriors, noise-variance re-estimation, model selection criteria
(`wPE`, `wEU`, `wTU`), Algorithm 1 selection and reconstruction, uncertainty quantification
bounds, and compiling source-errata disproofs.

## Main declarations

* **Noisy inverse**:
  `Papers.arxiv_2505_07068.noisyResidual_of_mulVec_eq_zero`,
  `Papers.arxiv_2505_07068.noisyRegressionMatrix_residual_of_dynamics`.
* **Velocity noise pushforward**:
  `Papers.arxiv_2505_07068.velocityNoiseLinearMap`,
  `Papers.arxiv_2505_07068.velocityNoiseCovariance`,
  `Papers.arxiv_2505_07068.sourcePrintedVelocityNoiseVar`,
  `Papers.arxiv_2505_07068.regressionMatrix_velocity_perturbation_eq`,
  `Papers.arxiv_2505_07068.map_velocityNoise_multivariateGaussian`,
  `Papers.arxiv_2505_07068.covariance_eval_map_velocityNoise_multivariateGaussian`,
  `Papers.arxiv_2505_07068.variance_eval_map_velocityNoise_multivariateGaussian`,
  `Papers.arxiv_2505_07068.erratum_velocity_noise_variance_disproof`.
* **SBL conjugate Bayes and marginal likelihood**:
  `Papers.arxiv_2505_07068.sblLikelihoodPDF`, `Papers.arxiv_2505_07068.ardPriorPDF`,
  `Papers.arxiv_2505_07068.sblPosteriorPrecision`, `Papers.arxiv_2505_07068.sblPosteriorCov`,
  `Papers.arxiv_2505_07068.sblPosteriorMean`, `Papers.arxiv_2505_07068.sblMarginalCov`,
  `Papers.arxiv_2505_07068.sblLogMarginalLikelihood`,
  `Papers.arxiv_2505_07068.sblMarginalCov_det_eq`,
  `Papers.arxiv_2505_07068.sblMarginalCov_inv_eq`,
  `Papers.arxiv_2505_07068.sblLikelihoodPDF_mul_ardPriorPDF`,
  `Papers.arxiv_2505_07068.integral_sblLikelihoodPDF_mul_ardPriorPDF`,
  `Papers.arxiv_2505_07068.sblLogMarginalLikelihood_eq`.
* **Hierarchical Laplace hyperpriors**:
  `Papers.arxiv_2505_07068.ardGammaHyperpriorPDF`,
  `Papers.arxiv_2505_07068.ardGammaHyperpriorPDF_eq`,
  `Papers.arxiv_2505_07068.integral_ardGammaHyperpriorPDF_eq_one`,
  `Papers.arxiv_2505_07068.jeffreysHyperpriorWeight`.
* **Noise variance estimation**:
  `Papers.arxiv_2505_07068.sourcePrintedNoiseVarEstimate`, `Papers.arxiv_2505_07068.sblNoiseVarMle`,
  `Papers.arxiv_2505_07068.sblEffectiveDof`, `Papers.arxiv_2505_07068.sblNoiseVarTippingUpdate`,
  `Papers.arxiv_2505_07068.sblEffectiveDof_le_card`,
  `Papers.arxiv_2505_07068.sub_sblEffectiveDof_pos`,
  `Papers.arxiv_2505_07068.sblLikelihoodPDF_le_sblLikelihoodPDF_mle`,
  `Papers.arxiv_2505_07068.erratum_eq_noise_hat_disproof`.
* **Model selection, Algorithm 1, and UQ**:
  `Papers.arxiv_2505_07068.weightedPredictiveError`,
  `Papers.arxiv_2505_07068.weightedEstimationUncertainty`,
  `Papers.arxiv_2505_07068.weightedTotalUncertainty`,
  `Papers.arxiv_2505_07068.learnKernelSelectIndex`,
  `Papers.arxiv_2505_07068.sblReconstructedKernel`,
  `Papers.arxiv_2505_07068.sblReconstructedKernel_eq_sum`,
  `Papers.arxiv_2505_07068.uqLowerBound`, `Papers.arxiv_2505_07068.uqUpperBound`,
  `Papers.arxiv_2505_07068.sblReconstructedKernel_mem_uqRegion`,
  `Papers.arxiv_2505_07068.uqUpperBound_sub_uqLowerBound_eq`,
  `Papers.arxiv_2505_07068.sbl_pipeline_fin_two_witness`.

## Source correspondence

From `main_SBL.tex`: Section 3.1–3.2 (noisy linear inverse system); Section 3.2.1 (velocity-noise
model); Section 3.2.2–3.2.3 (Gaussian likelihood and ARD/Gamma/Jeffreys priors); Section 3.2.4
(conjugate posterior decomposition, log marginal likelihood, and noise-variance re-estimate);
Section 3.3 (model selection criteria wPE, wEU, wTU, and Algorithm 1); and Section 3.4 (UQ
envelope).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2505_07068

/-! ### 1. Noisy Linear Inverse System -/

section NoisyInverseSystem

/-- Noisy de-homogenized linear inverse identity: if `A *ᵥ c = 0` and `c k₀ ≠ 0`, then for any
perturbation `eps`, `b := targetRhsVector (A + eps) k₀`, `Φ := reducedDesignMatrix (A + eps) k₀`,
and `w := (c k₀)⁻¹ • dropCoord k₀ c` satisfy `(A + eps) *ᵥ c = eps *ᵥ c` and
`b = Φ *ᵥ w + (-(c k₀)⁻¹ • (eps *ᵥ c))`. -/
theorem noisyResidual_of_mulVec_eq_zero {ι : Type*} {K : ℕ}
    (A eps : Matrix ι (Fin K) ℝ) {k₀ : Fin K} {c : Fin K → ℝ}
    (hA : A *ᵥ c = 0) (hc : c k₀ ≠ 0) :
    let b := targetRhsVector (A + eps) k₀
    let Φ := reducedDesignMatrix (A + eps) k₀
    let w := (c k₀)⁻¹ • dropCoord k₀ c
    (A + eps) *ᵥ c = eps *ᵥ c ∧ b = Φ *ᵥ w + (-(c k₀)⁻¹ • (eps *ᵥ c)) := by
  dsimp only
  have hpert : (A + eps) *ᵥ c = eps *ᵥ c := by rw [Matrix.add_mulVec, hA, zero_add]
  refine ⟨hpert, ?_⟩
  set w : Fin (K - 1) → ℝ := (c k₀)⁻¹ • dropCoord k₀ c
  have hscaled : Pi.single k₀ (1 : ℝ) + insertZeroAt k₀ w = (c k₀)⁻¹ • c := by
    have hdecomp := congrArg ((c k₀)⁻¹ • ·) (eq_single_add_insertZeroAt_dropCoord k₀ c)
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul] at hdecomp
    have hins : (c k₀)⁻¹ • insertZeroAt k₀ (dropCoord k₀ c) = insertZeroAt k₀ w := by
      ext k; by_cases hk : k = k₀
      · subst hk; simp
      · obtain ⟨j, rfl⟩ := exists_skipIndex_eq_of_ne hk; simp [w]
    rw [hins] at hdecomp; exact hdecomp.symm
  ext i
  have hrow : ((A + eps) *ᵥ (Pi.single k₀ 1 + insertZeroAt k₀ w)) i =
      (A + eps) i k₀ + (reducedDesignMatrix (A + eps) k₀ *ᵥ w) i := by
    simp only [Matrix.mulVec, dotProduct]; rw [sum_univ_eq_add_sum_skipIndex k₀]
    simp only [Pi.add_apply, Pi.single_eq_same, insertZeroAt_self, add_zero, mul_one,
      Pi.single_eq_of_ne (skipIndex_ne k₀ _), zero_add, insertZeroAt_skipIndex,
      reducedDesignMatrix_apply]
  have hmul : ((A + eps) *ᵥ (Pi.single k₀ 1 + insertZeroAt k₀ w)) i =
      ((c k₀)⁻¹ • (eps *ᵥ c)) i := by rw [hscaled, Matrix.mulVec_smul, hpert]
  rw [hrow] at hmul; rw [targetRhsVector_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
  linarith

/-- Specialization of `MotschTadmor.noisyResidual_of_mulVec_eq_zero` to clean and perturbed
trajectory data `(x, v)` and `(xNoisy, vNoisy)`. -/
theorem noisyRegressionMatrix_residual_of_dynamics {M L N d K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (x v xNoisy vNoisy : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    {k₀ : Fin K} {c : Fin K → ℝ}
    (hdyn : ∀ m l i,
      (∑ j : Fin N, ∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • v m l i =
        ∑ j : Fin N, (∑ k : Fin K, c k * ξ k ‖x m l j - x m l i‖) • (x m l j - x m l i))
    (hc : c k₀ ≠ 0) :
    let A := regressionMatrix ξ x v
    let ANoisy := regressionMatrix ξ xNoisy vNoisy
    let eps := ANoisy - A
    ANoisy *ᵥ c = eps *ᵥ c ∧
      targetRhsVector ANoisy k₀ =
        reducedDesignMatrix ANoisy k₀ *ᵥ ((c k₀)⁻¹ • dropCoord k₀ c) +
          (-(c k₀)⁻¹ • (eps *ᵥ c)) := by
  dsimp only
  have hres := noisyResidual_of_mulVec_eq_zero (regressionMatrix ξ x v)
    (regressionMatrix ξ xNoisy vNoisy - regressionMatrix ξ x v)
    (regressionMatrix_mulVec_eq_zero_of_dynamics ξ x v c hdyn) hc
  rwa [add_sub_cancel] at hres

end NoisyInverseSystem

/-! ### 2. Velocity Noise Covariance Pushforward -/

section VelocityNoisePushforward

variable {N d : ℕ}

/-- Linear operator mapping velocity perturbations $\zeta \in \mathbb{R}^{N \times d}$ to
regression-matrix column perturbations
$\tilde{\epsilon}_{i,k} = \bigl(\sum_j \phi(\|x_j - x_i\|)\bigr) \zeta_i$. -/
noncomputable def velocityNoiseLinearMap (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.diagonal fun p ↦ totalKernelWeight φ x p.1

lemma velocityNoiseLinearMap_def (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    velocityNoiseLinearMap φ x = Matrix.diagonal fun p ↦ totalKernelWeight φ x p.1 := by rfl

@[simp, grind =]
lemma velocityNoiseLinearMap_apply (φ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (p q : Fin N × Fin d) :
    velocityNoiseLinearMap φ x p q = if p = q then totalKernelWeight φ x p.1 else 0 := by
  rw [velocityNoiseLinearMap_def, Matrix.diagonal_apply]

/-- Exact pushforward covariance matrix for the velocity-noise perturbation of column `k`:
diagonal entries $\sigma_v^2 \bigl(\sum_{j=1}^N \phi(\|x_j - x_i\|)\bigr)^2$. -/
noncomputable def velocityNoiseCovariance (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.diagonal fun p ↦ σv ^ 2 * (totalKernelWeight φ x p.1) ^ 2

lemma velocityNoiseCovariance_def (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    velocityNoiseCovariance σv φ x =
      Matrix.diagonal fun p ↦ σv ^ 2 * (totalKernelWeight φ x p.1) ^ 2 := by rfl

@[simp, grind =]
lemma velocityNoiseCovariance_apply (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin N × Fin d) :
    velocityNoiseCovariance σv φ x p q =
      if p = q then σv ^ 2 * (∑ j : Fin N, φ ‖x j - x p.1‖) ^ 2 else 0 := by
  rw [velocityNoiseCovariance_def, Matrix.diagonal_apply, totalKernelWeight_apply]

lemma velocityNoiseCovariance_posSemidef (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : (velocityNoiseCovariance σv φ x).PosSemidef := by
  rw [velocityNoiseCovariance_def]; exact Matrix.PosSemidef.diagonal fun _ ↦ by positivity

/-- Sum-of-squares velocity-noise variance variant
$\sigma_v^2 \sum_{j=1}^N \phi(\|x_j - x_i\|)^2$, missing the cross-neighbor terms. -/
noncomputable def sourcePrintedVelocityNoiseVar (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  σv ^ 2 * ∑ j : Fin N, (φ ‖x j - x i‖) ^ 2

lemma sourcePrintedVelocityNoiseVar_def (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    sourcePrintedVelocityNoiseVar σv φ x =
      fun i ↦ σv ^ 2 * ∑ j : Fin N, (φ ‖x j - x i‖) ^ 2 := by rfl

@[simp, grind =]
lemma sourcePrintedVelocityNoiseVar_apply (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    sourcePrintedVelocityNoiseVar σv φ x i =
      σv ^ 2 * ∑ j : Fin N, (φ ‖x j - x i‖) ^ 2 := by rfl

/-- Exact algebraic identification of the regression-matrix perturbation induced by additive
velocity noise `ζ`. -/
theorem regressionMatrix_velocity_perturbation_eq {K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (x v ζ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (α : Fin d) (k : Fin K) :
    regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v + ζ) (0, 0, i, α) k -
        regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v) (0, 0, i, α) k =
      ((velocityNoiseLinearMap (ξ k) x).toEuclideanLin
        (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) (i, α) := by
  simp only [regressionMatrix_apply, Pi.add_apply]
  have hlin : (velocityNoiseLinearMap (ξ k) x).toEuclideanLin
      (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2) =
      WithLp.toLp 2 (velocityNoiseLinearMap (ξ k) x *ᵥ
        (fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) := by simp
  rw [hlin]
  change (∑ j : Fin N, ξ k ‖x j - x i‖ • (v i + ζ i - (x j - x i))).ofLp α -
      (∑ j : Fin N, ξ k ‖x j - x i‖ • (v i - (x j - x i))).ofLp α =
    (velocityNoiseLinearMap (ξ k) x *ᵥ fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2) (i, α)
  rw [velocityNoiseLinearMap_def, Matrix.mulVec_diagonal, totalKernelWeight_apply]
  have hvec : (∑ j : Fin N, ξ k ‖x j - x i‖ • (v i + ζ i - (x j - x i))) -
      (∑ j : Fin N, ξ k ‖x j - x i‖ • (v i - (x j - x i))) =
      (∑ j : Fin N, ξ k ‖x j - x i‖) • ζ i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← smul_sub]; congr 1; abel
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp α) hvec
  simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hcoord

/-- Exact velocity-noise Gaussian pushforward: pushing `multivariateGaussian 0 (σv ^ 2 • 1)` along
`(velocityNoiseLinearMap φ x).toEuclideanLin` yields
`multivariateGaussian 0 (velocityNoiseCovariance σv φ x)`. -/
theorem map_velocityNoise_multivariateGaussian (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin d))
        (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map
        (fun ζ ↦ (velocityNoiseLinearMap φ x).toEuclideanLin ζ) =
      multivariateGaussian 0 (velocityNoiseCovariance σv φ x) := by
  have hS : (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σv)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N × Fin d)) hS (velocityNoiseLinearMap φ x) 0
  have hcov : velocityNoiseLinearMap φ x *
      (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ)) *
      (velocityNoiseLinearMap φ x).transpose = velocityNoiseCovariance σv φ x := by
    rw [velocityNoiseLinearMap_def, Matrix.diagonal_transpose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.diagonal_mul_diagonal, velocityNoiseCovariance_def]
    ext p q; by_cases hpq : p = q <;> simp [hpq, sq]
  simpa only [add_zero, map_zero, zero_add, hcov] using hmap

/-- Exact coordinate covariance of the velocity-noise pushforward law. -/
theorem covariance_eval_map_velocityNoise_multivariateGaussian (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p q : Fin N × Fin d) :
    cov[fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦ z p, fun z ↦ z q;
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin d))
          (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map
          (fun ζ ↦ (velocityNoiseLinearMap φ x).toEuclideanLin ζ)] =
      velocityNoiseCovariance σv φ x p q := by
  rw [map_velocityNoise_multivariateGaussian,
    ProbabilityTheory.covariance_eval_multivariateGaussian
      (velocityNoiseCovariance_posSemidef σv φ x)]

/-- Exact coordinate variance of the velocity-noise pushforward law:
$\mathrm{Var}(\tilde{\epsilon}_{i,\alpha}) = \sigma_v^2 (\sum_{j=1}^N \phi(\|x_j - x_i\|))^2$. -/
theorem variance_eval_map_velocityNoise_multivariateGaussian (σv : ℝ) (φ : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N × Fin d) :
    Var[fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦ z p;
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin d))
          (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map
          (fun ζ ↦ (velocityNoiseLinearMap φ x).toEuclideanLin ζ)] =
      σv ^ 2 * (∑ j : Fin N, φ ‖x j - x p.1‖) ^ 2 := by
  rw [map_velocityNoise_multivariateGaussian,
    ProbabilityTheory.variance_eval_multivariateGaussian
      (velocityNoiseCovariance_posSemidef σv φ x), velocityNoiseCovariance_apply, ite_eq_left rfl]

/-- Counterexample to the single-basis sum-of-squares variance formula: for
`N = 2, d = 1, σv = 1, ξ k ≡ 1`, the pushforward coordinate variance is `4`, whereas
`sourcePrintedVelocityNoiseVar` is `2 ≠ 4`. -/
theorem erratum_velocity_noise_variance_disproof :
    let σv : ℝ := 1
    let ξ : Fin 1 → ℝ → ℝ := ![fun _ ↦ 1]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let μ := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) (σv ^ 2 • 1)).map
      (fun ζ ↦ (velocityNoiseLinearMap (ξ 0) x).toEuclideanLin ζ)
    Var[fun z ↦ z (0, 0); μ] = 4 ∧
      sourcePrintedVelocityNoiseVar σv (ξ 0) x 0 = 2 ∧
      Var[fun z ↦ z (0, 0); μ] ≠ sourcePrintedVelocityNoiseVar σv (ξ 0) x 0 := by
  dsimp only
  have hvar : Var[fun z ↦ z (0, 0);
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 × Fin 1)) ((1 : ℝ) ^ 2 • 1)).map
        (fun ζ ↦ (velocityNoiseLinearMap ((![fun _ ↦ (1 : ℝ)] : Fin 1 → ℝ → ℝ) 0)
          ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]).toEuclideanLin ζ)] = 4 := by
    rw [variance_eval_map_velocityNoise_multivariateGaussian]; simp; norm_num
  have hprinted : sourcePrintedVelocityNoiseVar 1
      ((![fun _ ↦ (1 : ℝ)] : Fin 1 → ℝ → ℝ) 0)
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]] 0 = 2 := by
    simp [sourcePrintedVelocityNoiseVar_apply]
  refine ⟨hvar, hprinted, ?_⟩
  rw [hvar, hprinted]; norm_num

end VelocityNoisePushforward

/-! ### 3. SBL Likelihood, ARD Prior, Exact Conjugate Posterior, and Marginal Likelihood -/

section SblConjugateBayes

private lemma inner_toEuclideanLin_eq_dotProduct {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (x y : EuclideanSpace ℝ α) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  have hlin : M.toEuclideanLin y = WithLp.toLp 2 (M *ᵥ y.ofLp) := by
    simpa using Matrix.toLpLin_apply 2 2 M y
  rw [hlin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inv_smul_one_eq {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix α α ℝ))⁻¹ = c⁻¹ • (1 : Matrix α α ℝ) := by
  simpa [Units.smul_def] using
    Matrix.inv_smul' (1 : Matrix α α ℝ) (Units.mk0 c hc) (by simp : IsUnit (1 : Matrix α α ℝ).det)

private lemma inv_diagonal_eq_of_ne_zero {α : Type*} [Fintype α] [DecidableEq α] {v : α → ℝ}
    (hv : ∀ a, v a ≠ 0) : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun a ↦ (v a)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext a; exact inv_mul_cancel₀ (hv a)

private lemma rpow_neg_half_mul_pow {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (c ^ n) ^ (-(1 : ℝ) / 2) = c ^ (-(n : ℝ) / 2) := by
  rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc.le]; congr 1; ring

private lemma prod_sqrt_eq_rpow_neg_half_inv {κ : Type*} [Fintype κ] {γ : κ → ℝ}
    (hγ : ∀ k, 0 < γ k) :
    (∏ k : κ, Real.sqrt (γ k)) = (∏ k : κ, (γ k)⁻¹) ^ (-(1 : ℝ) / 2) := by
  have hprod_pos : 0 < ∏ k : κ, γ k := Finset.prod_pos fun k _ ↦ hγ k
  have hsq : (∏ k : κ, Real.sqrt (γ k)) ^ 2 = ∏ k : κ, γ k := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun k _ ↦ Real.sq_sqrt (hγ k).le
  rw [Finset.prod_inv_distrib, Real.inv_rpow hprod_pos.le, neg_div, Real.rpow_neg hprod_pos.le,
    inv_inv, ← Real.sqrt_eq_rpow]
  exact ((Real.sqrt_eq_iff_eq_sq hprod_pos.le
    (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).mpr hsq.symm).symm

private lemma prod_inv_sqrt_two_pi {κ : Type*} [Fintype κ] :
    (∏ _k : κ, (Real.sqrt (2 * Real.pi))⁻¹) = (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Finset.prod_const, Finset.card_univ, Real.sqrt_eq_rpow, ← Real.rpow_neg hπ.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hπ.le]
  congr 1; ring

private lemma sum_neg_mul_sq_div_two {κ : Type*} [Fintype κ] (γ w : κ → ℝ) :
    -(∑ k : κ, γ k * w k ^ 2) / 2 = ∑ k : κ, -γ k * w k ^ 2 / 2 := by
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Gaussian likelihood density
`(2π σ²) ^ (-card ι / 2) * exp (-‖b - Φ w‖² / (2 σ²))` for `0 < σsq` (`0` otherwise). -/
noncomputable def sblLikelihoodPDF {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) : ℝ :=
  if 0 < σsq then
    (2 * Real.pi * σsq) ^ (-(Fintype.card ι : ℝ) / 2) *
      Real.exp (-‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq))
  else 0

lemma sblLikelihoodPDF_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF σsq Φ b w = if 0 < σsq then
      (2 * Real.pi * σsq) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq)) else 0 := by rfl

lemma sblLikelihoodPDF_of_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF σsq Φ b w =
      (2 * Real.pi * σsq) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq)) := by
  rw [sblLikelihoodPDF_def, ite_eq_left hσ]

@[simp, grind =]
lemma sblLikelihoodPDF_of_nonpos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σsq : ℝ} (hσ : σsq ≤ 0) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF σsq Φ b w = 0 := by
  rw [sblLikelihoodPDF_def, ite_eq_right (not_lt.mpr hσ)]

lemma sblLikelihoodPDF_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    0 ≤ sblLikelihoodPDF σsq Φ b w := by rw [sblLikelihoodPDF_def]; split_ifs <;> positivity

lemma sblLikelihoodPDF_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    0 < sblLikelihoodPDF σsq Φ b w := by rw [sblLikelihoodPDF_of_pos hσ]; positivity

/-- Standard-deviation form of `MotschTadmor.sblLikelihoodPDF` for `0 < σ`. -/
theorem sblLikelihoodPDF_eq_stdDev_pow {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σ : ℝ} (hσ : 0 < σ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF (σ ^ 2) Φ b w =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * σ ^ (-(Fintype.card ι : ℝ)) *
        Real.exp (-‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [sblLikelihoodPDF_of_pos (sq_pos_of_pos hσ),
    Real.mul_rpow (by positivity) (sq_nonneg σ), ← Real.rpow_natCast σ 2,
    ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
    show (2 : ℝ) * (-(Fintype.card ι : ℝ) / 2) = -(Fintype.card ι : ℝ) by ring]

/-- Equivalence between `MotschTadmor.sblLikelihoodPDF` and `multivariateGaussianPDFReal` for
`0 < σsq`. -/
theorem sblLikelihoodPDF_eq_multivariateGaussianPDFReal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF σsq Φ b w =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (Φ *ᵥ w))
        (σsq • (1 : Matrix ι ι ℝ)) (WithLp.toLp 2 b) := by
  rw [sblLikelihoodPDF_of_pos hσ, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Matrix.det_smul, Matrix.det_one, mul_one, inv_smul_one_eq hσ.ne',
    map_smul, LinearMap.smul_apply]
  have hlin : (1 : Matrix ι ι ℝ).toEuclideanLin (WithLp.toLp 2 b - WithLp.toLp 2 (Φ *ᵥ w)) =
      WithLp.toLp 2 b - WithLp.toLp 2 (Φ *ᵥ w) := by simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, rpow_neg_half_mul_pow hσ,
    Real.mul_rpow (by positivity) hσ.le]
  have hsub : WithLp.toLp 2 b - WithLp.toLp 2 (Φ *ᵥ w) = WithLp.toLp 2 (b - Φ *ᵥ w) := rfl
  rw [hsub, show -(σsq⁻¹ * ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2) / 2 =
    -‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq) by field_simp [hσ.ne']]

/-- ARD Gaussian prior density $\prod_{k \in \kappa} p_{\mathcal{N}}(w_k \mid 0, \gamma_k^{-1})$
over `[Fintype κ]` (specialized to `Fin (K - 1)` after column removal). -/
noncomputable def ardPriorPDF {κ : Type*} [Fintype κ] (γ w : κ → ℝ) : ℝ :=
  ∏ k : κ, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (γ k)⁻¹) (w k)

lemma ardPriorPDF_def {κ : Type*} [Fintype κ] (γ w : κ → ℝ) :
    ardPriorPDF γ w =
      ∏ k : κ, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (γ k)⁻¹) (w k) := by rfl

lemma ardPriorPDF_nonneg {κ : Type*} [Fintype κ] (γ w : κ → ℝ) : 0 ≤ ardPriorPDF γ w :=
  Finset.prod_nonneg fun k _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 _ (w k)

lemma ardPriorPDF_pos {κ : Type*} [Fintype κ] {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (w : κ → ℝ) :
    0 < ardPriorPDF γ w := by
  refine Finset.prod_pos fun k _ ↦ ProbabilityTheory.gaussianPDFReal_pos 0 _ (w k) ?_
  intro hz; have hcoe := congrArg NNReal.toReal hz
  simp only [Real.coe_toNNReal', NNReal.coe_zero, max_eq_right_iff, inv_nonpos] at hcoe
  linarith [hγ k]

/-- Closed-form product expansion of `MotschTadmor.ardPriorPDF` for `∀ k, 0 < γ k`. -/
theorem ardPriorPDF_eq {κ : Type*} [Fintype κ] {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (w : κ → ℝ) :
    ardPriorPDF γ w =
      ∏ k : κ, (Real.sqrt (γ k) / Real.sqrt (2 * Real.pi)) *
        Real.exp (-γ k * w k ^ 2 / 2) := by
  rw [ardPriorPDF_def]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hgk := hγ k; rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only
  rw [Real.coe_toNNReal (γ k)⁻¹ (inv_nonneg.mpr hgk.le), sub_zero]
  congr 1
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  · congr 1; field_simp [hgk.ne']

/-- Equivalence between `MotschTadmor.ardPriorPDF` and `multivariateGaussianPDFReal` for
`∀ k, 0 < γ k`. -/
theorem ardPriorPDF_eq_multivariateGaussianPDFReal {κ : Type*} [Fintype κ] [DecidableEq κ]
    {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (w : κ → ℝ) :
    ardPriorPDF γ w =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ κ)
        (Matrix.diagonal fun k ↦ (γ k)⁻¹) (WithLp.toLp 2 w) := by
  rw [ardPriorPDF_eq hγ, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, Matrix.det_diagonal,
    inv_diagonal_eq_of_ne_zero (fun k ↦ (inv_pos.mpr (hγ k)).ne'),
    inner_toEuclideanLin_eq_dotProduct]
  simp only [inv_inv, Matrix.mulVec_diagonal, dotProduct]
  have hdiv : ∀ k : κ, Real.sqrt (γ k) / Real.sqrt (2 * Real.pi) =
      Real.sqrt (γ k) * (Real.sqrt (2 * Real.pi))⁻¹ := fun _ ↦ div_eq_mul_inv _ _
  have hconst : (∏ k : κ, Real.sqrt (γ k) / Real.sqrt (2 * Real.pi)) =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
        (∏ k : κ, (γ k)⁻¹) ^ (-(1 : ℝ) / 2) := by
    rw [Finset.prod_congr rfl fun k _ ↦ hdiv k, Finset.prod_mul_distrib,
      prod_sqrt_eq_rpow_neg_half_inv hγ, prod_inv_sqrt_two_pi, mul_comm]
  have hexp : (∏ k : κ, Real.exp (-γ k * w k ^ 2 / 2)) =
      Real.exp (-(∑ x : κ, w x * (γ x * w x)) / 2) := by
    rw [← Real.exp_sum, ← sum_neg_mul_sq_div_two,
      show (∑ k : κ, γ k * w k ^ 2) = ∑ x : κ, w x * (γ x * w x) from
        Finset.sum_congr rfl fun k _ ↦ by ring]
  rw [Finset.prod_mul_distrib, hconst, hexp]

/-- SBL posterior precision $\Sigma^{-1} = \mathrm{diag}(\gamma) + \sigma^{-2} \Phi^\top \Phi$. -/
noncomputable def sblPosteriorPrecision {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal γ + σsq⁻¹ • (Φᵀ * Φ)

lemma sblPosteriorPrecision_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) :
    sblPosteriorPrecision σsq Φ γ = Matrix.diagonal γ + σsq⁻¹ • (Φᵀ * Φ) := by rfl

@[simp, grind =]
lemma sblPosteriorPrecision_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (j k : κ) :
    sblPosteriorPrecision σsq Φ γ j k = Matrix.diagonal γ j k + σsq⁻¹ * (Φᵀ * Φ) j k := by rfl

/-- SBL posterior covariance $\Sigma = (\mathrm{diag}(\gamma) + \sigma^{-2}\Phi^\top\Phi)^{-1}$. -/
noncomputable def sblPosteriorCov {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) : Matrix κ κ ℝ :=
  (sblPosteriorPrecision σsq Φ γ)⁻¹

lemma sblPosteriorCov_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) :
    sblPosteriorCov σsq Φ γ = (sblPosteriorPrecision σsq Φ γ)⁻¹ := by rfl

/-- SBL posterior mean $\mu = \sigma^{-2} \Sigma \Phi^\top b$. -/
noncomputable def sblPosteriorMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) : κ → ℝ :=
  σsq⁻¹ • (sblPosteriorCov σsq Φ γ *ᵥ (Φᵀ *ᵥ b))

lemma sblPosteriorMean_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) :
    sblPosteriorMean σsq Φ γ b = σsq⁻¹ • (sblPosteriorCov σsq Φ γ *ᵥ (Φᵀ *ᵥ b)) := by rfl

@[simp, grind =]
lemma sblPosteriorMean_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) (k : κ) :
    sblPosteriorMean σsq Φ γ b k = σsq⁻¹ * (sblPosteriorCov σsq Φ γ *ᵥ (Φᵀ *ᵥ b)) k := by rfl

/-- Exact identification of `sblPosteriorPrecision` with `ProbabilityTheory.ridgePrecision`. -/
theorem sblPosteriorPrecision_eq_ridgePrecision {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) :
    sblPosteriorPrecision σsq Φ γ =
      ProbabilityTheory.ridgePrecision ((Real.sqrt σsq)⁻¹ • Φ) γ := by
  rw [sblPosteriorPrecision_def, ProbabilityTheory.ridgePrecision_def, add_comm,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hσ.le]

/-- Exact identification of `sblPosteriorMean` with `ProbabilityTheory.ridgeMean`. -/
theorem sblPosteriorMean_eq_ridgeMean {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) :
    sblPosteriorMean σsq Φ γ b =
      ProbabilityTheory.ridgeMean ((Real.sqrt σsq)⁻¹ • Φ) γ ((Real.sqrt σsq)⁻¹ • b) := by
  rw [sblPosteriorMean_def, ProbabilityTheory.ridgeMean_def,
    ← sblPosteriorPrecision_eq_ridgePrecision hσ, ← sblPosteriorCov_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  rw [← mul_inv, Real.mul_self_sqrt hσ.le]

/-- Symmetry of `sblPosteriorPrecision`. -/
theorem sblPosteriorPrecision_isSymm {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) : (sblPosteriorPrecision σsq Φ γ).IsSymm := by
  rw [sblPosteriorPrecision_def]
  exact (Matrix.isSymm_diagonal γ).add ((by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose] :
    (Φᵀ * Φ).IsSymm).smul σsq⁻¹)

/-- Positive definiteness of `sblPosteriorPrecision` when `0 ≤ σsq` and `∀ k, 0 < γ k`. -/
theorem sblPosteriorPrecision_posDef {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    (sblPosteriorPrecision σsq Φ γ).PosDef := by
  rw [sblPosteriorPrecision_def]
  have hgram : (Φᵀ * Φ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Φ
  exact (Matrix.PosDef.diagonal hγ).add_posSemidef (hgram.smul (inv_nonneg.mpr hσ))

/-- Positive definiteness of `sblPosteriorCov` when `0 ≤ σsq` and `∀ k, 0 < γ k`. -/
theorem sblPosteriorCov_posDef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    (sblPosteriorCov σsq Φ γ).PosDef :=
  (sblPosteriorPrecision_posDef hσ Φ hγ).inv

/-- Positivity of diagonal entries of `sblPosteriorCov` when `0 ≤ σsq` and `∀ k, 0 < γ k`. -/
theorem sblPosteriorCov_diag_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (k : κ) :
    0 < sblPosteriorCov σsq Φ γ k k :=
  (sblPosteriorCov_posDef hσ Φ hγ).diag_pos

/-- Right inverse identity `sblPosteriorPrecision * sblPosteriorCov = 1` when `0 ≤ σsq` and
`∀ k, 0 < γ k`. -/
theorem sblPosteriorPrecision_mul_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    sblPosteriorPrecision σsq Φ γ * sblPosteriorCov σsq Φ γ = 1 :=
  Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (sblPosteriorPrecision_posDef hσ Φ hγ).det_pos.ne')

/-- SBL marginal data covariance $C = \sigma^2 I + \Phi \mathrm{diag}(\gamma)^{-1} \Phi^\top$. -/
noncomputable def sblMarginalCov {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) : Matrix ι ι ℝ :=
  σsq • (1 : Matrix ι ι ℝ) + Φ * Matrix.diagonal (fun k ↦ (γ k)⁻¹) * Φᵀ

lemma sblMarginalCov_def {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) :
    sblMarginalCov σsq Φ γ =
      σsq • (1 : Matrix ι ι ℝ) + Φ * Matrix.diagonal (fun k ↦ (γ k)⁻¹) * Φᵀ := by rfl

@[simp, grind =]
lemma sblMarginalCov_apply {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (i j : ι) :
    sblMarginalCov σsq Φ γ i j =
      (σsq • (1 : Matrix ι ι ℝ)) i j + (Φ * Matrix.diagonal (fun k ↦ (γ k)⁻¹) * Φᵀ) i j := by rfl

/-- Positive definiteness of `sblMarginalCov` when `0 < σsq` and `∀ k, 0 < γ k`. -/
theorem sblMarginalCov_posDef {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    (sblMarginalCov σsq Φ γ).PosDef := by
  rw [sblMarginalCov_def]
  have hdiag : (Matrix.diagonal fun k ↦ (γ k)⁻¹).PosSemidef :=
    Matrix.PosSemidef.diagonal fun k ↦ (inv_pos.mpr (hγ k)).le
  have hquad : (Φ * Matrix.diagonal (fun k ↦ (γ k)⁻¹) * Φᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same Φ
  exact (Matrix.PosDef.one.smul hσ).add_posSemidef hquad

/-- **Sylvester / Weinstein--Aronszajn determinant identity for `MotschTadmor.sblMarginalCov`**:
$\det(\sigma^2 I + \Phi \mathrm{diag}(\gamma)^{-1} \Phi^\top) =
(\sigma^2)^{|\iota|} \bigl(\prod_k \gamma_k^{-1}\bigr) \det(\Sigma^{-1})$. -/
theorem sblMarginalCov_det_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    (sblMarginalCov σsq Φ γ).det =
      σsq ^ Fintype.card ι * (∏ k : κ, (γ k)⁻¹) * (sblPosteriorPrecision σsq Φ γ).det := by
  let A : Matrix ι ι ℝ := σsq • (1 : Matrix ι ι ℝ)
  let Dinv : Matrix κ κ ℝ := Matrix.diagonal fun k ↦ (γ k)⁻¹
  have hAdet : A.det = σsq ^ Fintype.card ι := by simp [A]
  have hAunit : IsUnit A.det := hAdet ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero _ hσ.ne')
  have hAinv : A⁻¹ = σsq⁻¹ • (1 : Matrix ι ι ℝ) := inv_smul_one_eq hσ.ne'
  rw [sblMarginalCov_def, Matrix.mul_assoc Φ Dinv Φᵀ, Matrix.det_add_mul Φ (Dinv * Φᵀ) hAunit,
    hAdet]
  have hmat : 1 + Dinv * Φᵀ * A⁻¹ * Φ = Dinv * sblPosteriorPrecision σsq Φ γ := by
    have hD : Dinv * Matrix.diagonal γ = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext k; exact inv_mul_cancel₀ (hγ k).ne'
    rw [hAinv, sblPosteriorPrecision_def, Matrix.mul_add, hD]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_assoc]

/-- **Woodbury matrix inversion identity for `MotschTadmor.sblMarginalCov`**:
$C^{-1} = \sigma^{-2} I - \sigma^{-4} \Phi \Sigma \Phi^\top$. -/
theorem sblMarginalCov_inv_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) :
    (sblMarginalCov σsq Φ γ)⁻¹ =
      σsq⁻¹ • (1 : Matrix ι ι ℝ) - (σsq⁻¹ ^ 2) • (Φ * sblPosteriorCov σsq Φ γ * Φᵀ) := by
  let A : Matrix ι ι ℝ := σsq • (1 : Matrix ι ι ℝ)
  let Dinv : Matrix κ κ ℝ := Matrix.diagonal fun k ↦ (γ k)⁻¹
  have hAinv : A⁻¹ = σsq⁻¹ • (1 : Matrix ι ι ℝ) := inv_smul_one_eq hσ.ne'
  have hDinv_inv : Dinv⁻¹ = Matrix.diagonal γ := by
    rw [inv_diagonal_eq_of_ne_zero fun k ↦ (inv_pos.mpr (hγ k)).ne']; simp_rw [inv_inv]
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hσ.ne'))
  have hDu : IsUnit Dinv := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun k ↦
    isUnit_iff_ne_zero.mpr (inv_pos.mpr (hγ k)).ne')
  have hmid : Dinv⁻¹ + Φᵀ * A⁻¹ * Φ = sblPosteriorPrecision σsq Φ γ := by
    rw [hDinv_inv, hAinv, sblPosteriorPrecision_def, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have hSu : IsUnit (Dinv⁻¹ + Φᵀ * A⁻¹ * Φ) := hmid ▸ (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (sblPosteriorPrecision_posDef hσ.le Φ hγ).det_pos.ne')
  rw [sblMarginalCov_def]; change (A + Φ * Dinv * Φᵀ)⁻¹ = _
  rw [Matrix.add_mul_mul_inv_eq_sub A Φ Dinv Φᵀ hAu hDu hSu, hmid, ← sblPosteriorCov_def, hAinv]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq,
    Matrix.mul_assoc]

/-- Exact equality between $b^\top C^{-1} b$ and `ProbabilityTheory.ridgeRss`. -/
theorem dotProduct_inv_sblMarginalCov_eq_ridgeRss {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (b : ι → ℝ) :
    b ⬝ᵥ ((sblMarginalCov σsq Φ γ)⁻¹ *ᵥ b) =
      ProbabilityTheory.ridgeRss ((Real.sqrt σsq)⁻¹ • Φ) γ ((Real.sqrt σsq)⁻¹ • b) := by
  have hsqrt : (Real.sqrt σsq)⁻¹ * (Real.sqrt σsq)⁻¹ = σsq⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hσ.le]
  have hquad : b ⬝ᵥ ((Φ * sblPosteriorCov σsq Φ γ * Φᵀ) *ᵥ b) =
      (Φᵀ *ᵥ b) ⬝ᵥ (sblPosteriorCov σsq Φ γ *ᵥ (Φᵀ *ᵥ b)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [sblMarginalCov_inv_eq hσ Φ hγ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hquad, ProbabilityTheory.ridgeRss_eq_sub_quad, ← sblPosteriorPrecision_eq_ridgePrecision hσ,
    ← sblPosteriorCov_def]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.transpose_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [show (Real.sqrt σsq)⁻¹ * ((Real.sqrt σsq)⁻¹ * (b ⬝ᵥ b)) = σsq⁻¹ * (b ⬝ᵥ b) by
    rw [← mul_assoc, hsqrt]]
  rw [sq, show σsq⁻¹ * σsq⁻¹ = (Real.sqrt σsq)⁻¹ * (Real.sqrt σsq)⁻¹ *
    ((Real.sqrt σsq)⁻¹ * (Real.sqrt σsq)⁻¹) by rw [hsqrt]]
  ring

/-- Exact Bayesian posterior factorization: for `0 < σsq` and `∀ k, 0 < γ k`,
`sblLikelihoodPDF * ardPriorPDF` factors into the marginal Gaussian density at `b` times the
conjugate Gaussian posterior density at `w`. -/
theorem sblLikelihoodPDF_mul_ardPriorPDF {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (b : ι → ℝ) (w : κ → ℝ) :
    sblLikelihoodPDF σsq Φ b w * ardPriorPDF γ w =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b))
          (sblPosteriorCov σsq Φ γ) (WithLp.toLp 2 w) := by
  have hPdet := (sblPosteriorPrecision_posDef hσ.le Φ hγ).det_pos
  have hPinv : (sblPosteriorCov σsq Φ γ)⁻¹ = sblPosteriorPrecision σsq Φ γ := by
    rw [sblPosteriorCov_def, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hPdet.ne')]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hconst : (2 * Real.pi * σsq) ^ (-(Fintype.card ι : ℝ) / 2) *
      (∏ k : κ, Real.sqrt (γ k) / Real.sqrt (2 * Real.pi)) =
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (sblMarginalCov σsq Φ γ).det ^ (-(1 : ℝ) / 2)) *
      ((2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) *
        (sblPosteriorCov σsq Φ γ).det ^ (-(1 : ℝ) / 2)) := by
    have hprod_pos : 0 < ∏ k : κ, (γ k)⁻¹ := Finset.prod_pos fun k _ ↦ inv_pos.mpr (hγ k)
    have hCdet_rpow : (sblMarginalCov σsq Φ γ).det ^ (-(1 : ℝ) / 2) =
        σsq ^ (-(Fintype.card ι : ℝ) / 2) * (∏ k : κ, (γ k)⁻¹) ^ (-(1 : ℝ) / 2) *
          (sblPosteriorPrecision σsq Φ γ).det ^ (-(1 : ℝ) / 2) := by
      rw [sblMarginalCov_det_eq hσ Φ hγ, Real.mul_rpow (by positivity) hPdet.le,
        Real.mul_rpow (by positivity) hprod_pos.le, rpow_neg_half_mul_pow hσ]
    have hSdet_rpow : (sblPosteriorCov σsq Φ γ).det ^ (-(1 : ℝ) / 2) =
        ((sblPosteriorPrecision σsq Φ γ).det ^ (-(1 : ℝ) / 2))⁻¹ := by
      rw [sblPosteriorCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        Real.inv_rpow hPdet.le, neg_div, Real.rpow_neg hPdet.le, inv_inv]
    have hPne : (sblPosteriorPrecision σsq Φ γ).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hPdet _).ne'
    rw [hCdet_rpow, hSdet_rpow, ← prod_sqrt_eq_rpow_neg_half_inv hγ, Real.mul_rpow hπ.le hσ.le,
      Finset.prod_congr rfl fun k _ ↦ div_eq_mul_inv _ _, Finset.prod_mul_distrib,
      prod_inv_sqrt_two_pi, mul_comm (∏ k : κ, Real.sqrt (γ k))]
    field_simp [hPne]
  have hcomp := ProbabilityTheory.ridge_completion_of_square ((Real.sqrt σsq)⁻¹ • Φ) hγ
    ((Real.sqrt σsq)⁻¹ • b) w
  have hL1 : ((Real.sqrt σsq)⁻¹ • b - ((Real.sqrt σsq)⁻¹ • Φ) *ᵥ w) ⬝ᵥ
      ((Real.sqrt σsq)⁻¹ • b - ((Real.sqrt σsq)⁻¹ • Φ) *ᵥ w) =
      ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / σsq := by
    rw [Matrix.smul_mulVec, ← smul_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, EuclideanSpace.real_norm_sq_eq,
      show (b - Φ *ᵥ w) ⬝ᵥ (b - Φ *ᵥ w) = ∑ i : ι, (b - Φ *ᵥ w) i ^ 2 by
        simp only [dotProduct, sq],
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hσ.le, inv_mul_eq_div]
  have hL2 : w ⬝ᵥ (Matrix.diagonal γ *ᵥ w) = ∑ k : κ, γ k * w k ^ 2 := by
    simp only [Matrix.mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hR1 : ⟪WithLp.toLp 2 b - 0,
      (sblMarginalCov σsq Φ γ)⁻¹.toEuclideanLin (WithLp.toLp 2 b - 0)⟫ =
      ProbabilityTheory.ridgeRss ((Real.sqrt σsq)⁻¹ • Φ) γ ((Real.sqrt σsq)⁻¹ • b) := by
    rw [sub_zero, inner_toEuclideanLin_eq_dotProduct,
      dotProduct_inv_sblMarginalCov_eq_ridgeRss hσ Φ hγ b]
  have hR2 : ⟪WithLp.toLp 2 w - WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b),
      (sblPosteriorCov σsq Φ γ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 w - WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b))⟫ =
      (w - ProbabilityTheory.ridgeMean ((Real.sqrt σsq)⁻¹ • Φ) γ ((Real.sqrt σsq)⁻¹ • b)) ⬝ᵥ
        (ProbabilityTheory.ridgePrecision ((Real.sqrt σsq)⁻¹ • Φ) γ *ᵥ
          (w - ProbabilityTheory.ridgeMean ((Real.sqrt σsq)⁻¹ • Φ) γ ((Real.sqrt σsq)⁻¹ • b))) := by
    rw [inner_toEuclideanLin_eq_dotProduct, hPinv,
      sblPosteriorPrecision_eq_ridgePrecision hσ, sblPosteriorMean_eq_ridgeMean hσ]; rfl
  rw [hL1, hL2] at hcomp
  have hexp :
      -‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq) + ∑ k : κ, -γ k * w k ^ 2 / 2 =
        -⟪WithLp.toLp 2 b - 0,
            (sblMarginalCov σsq Φ γ)⁻¹.toEuclideanLin (WithLp.toLp 2 b - 0)⟫ / 2 +
          -⟪WithLp.toLp 2 w - WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b),
            (sblPosteriorCov σsq Φ γ)⁻¹.toEuclideanLin
              (WithLp.toLp 2 w - WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b))⟫ / 2 := by
    rw [hR1, hR2, ← sum_neg_mul_sq_div_two]
    calc -‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq) + (-∑ k : κ, γ k * w k ^ 2) / 2
        = -(‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / σsq + ∑ k : κ, γ k * w k ^ 2) / 2 := by ring
      _ = _ := by rw [hcomp]; ring
  rw [sblLikelihoodPDF_of_pos hσ, ardPriorPDF_eq hγ,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, Finset.prod_mul_distrib, ← Real.exp_sum]
  calc _ = ((2 * Real.pi * σsq) ^ (-(Fintype.card ι : ℝ) / 2) *
            (∏ k : κ, Real.sqrt (γ k) / Real.sqrt (2 * Real.pi))) *
          Real.exp (-‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (2 * σsq) +
            ∑ k : κ, -γ k * w k ^ 2 / 2) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hconst, hexp, Real.exp_add]; ring

private lemma lintegral_multivariateGaussianPDFReal_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ α) :
    ∫⁻ x : EuclideanSpace ℝ α,
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x) = 1 := by
  have huniv : (ProbabilityTheory.multivariateGaussian m S) Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using huniv

private lemma sblJointPDF_eq_prod {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k)
    (b : ι → ℝ) :
    (fun w : EuclideanSpace ℝ κ ↦ sblLikelihoodPDF σsq Φ b w.ofLp * ardPriorPDF γ w.ofLp) =
      fun w ↦ TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b) *
        TauCeti.Probability.multivariateGaussianPDFReal
          (WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b)) (sblPosteriorCov σsq Φ γ) w := by
  funext w; simpa only [WithLp.toLp_ofLp] using sblLikelihoodPDF_mul_ardPriorPDF hσ Φ hγ b w.ofLp

/-- Integrability of the joint SBL likelihood-prior density over `w : EuclideanSpace ℝ κ`. -/
theorem integrable_sblLikelihoodPDF_mul_ardPriorPDF {ι κ : Type*} [Fintype ι] [Fintype κ]
    {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (b : ι → ℝ) :
    Integrable (fun w : EuclideanSpace ℝ κ ↦
      sblLikelihoodPDF σsq Φ b w.ofLp * ardPriorPDF γ w.ofLp) := by
  classical
  rw [sblJointPDF_eq_prod hσ Φ hγ b]
  refine Integrable.const_mul ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _
      ).aestronglyMeasurable, ?_⟩ _
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _)),
    lintegral_multivariateGaussianPDFReal_eq_one (sblPosteriorCov_posDef hσ.le Φ hγ) _]
  exact ENNReal.one_lt_top

/-- Exact SBL marginal likelihood: integrating
`sblLikelihoodPDF σsq Φ b w.ofLp * ardPriorPDF γ w.ofLp` over `w : EuclideanSpace ℝ κ` yields
`multivariateGaussianPDFReal 0 (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b)`. -/
theorem integral_sblLikelihoodPDF_mul_ardPriorPDF {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (b : ι → ℝ) :
    ∫ w : EuclideanSpace ℝ κ, sblLikelihoodPDF σsq Φ b w.ofLp * ardPriorPDF γ w.ofLp =
      TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b) := by
  have h1 : ∫ w : EuclideanSpace ℝ κ, TauCeti.Probability.multivariateGaussianPDFReal
      (WithLp.toLp 2 (sblPosteriorMean σsq Φ γ b)) (sblPosteriorCov σsq Φ γ) w = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _))
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).aestronglyMeasurable,
      lintegral_multivariateGaussianPDFReal_eq_one (sblPosteriorCov_posDef hσ.le Φ hγ) _,
      ENNReal.toReal_one]
  rw [sblJointPDF_eq_prod hσ Φ hγ b, integral_const_mul, h1, mul_one]

/-- Type-II log marginal likelihood $\mathcal{L}(\gamma, \sigma^2) =
\log p(\mathbf{b} \mid \gamma, \sigma^2)$. -/
noncomputable def sblLogMarginalLikelihood {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) : ℝ :=
  Real.log (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
    (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b))

lemma sblLogMarginalLikelihood_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) :
    sblLogMarginalLikelihood σsq Φ γ b =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι)
        (sblMarginalCov σsq Φ γ) (WithLp.toLp 2 b)) := by rfl

/-- Exact closed-form expansion of `MotschTadmor.sblLogMarginalLikelihood` for `0 < σsq` and
`∀ k, 0 < γ k`. -/
theorem sblLogMarginalLikelihood_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {σsq : ℝ} (hσ : 0 < σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ k, 0 < γ k) (b : ι → ℝ) :
    sblLogMarginalLikelihood σsq Φ γ b =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) -
        2⁻¹ * Real.log (sblMarginalCov σsq Φ γ).det -
        2⁻¹ * (b ⬝ᵥ ((sblMarginalCov σsq Φ γ)⁻¹ *ᵥ b)) := by
  have hCdet := (sblMarginalCov_posDef hσ Φ hγ).det_pos
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [sblLogMarginalLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only
  rw [sub_zero, inner_toEuclideanLin_eq_dotProduct]
  have h1 : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (sblMarginalCov σsq Φ γ).det ^ (-(1 : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hπ _).ne' (Real.rpow_pos_of_pos hCdet _).ne'
  rw [Real.log_mul h1 (Real.exp_ne_zero _),
    Real.log_mul (Real.rpow_pos_of_pos hπ _).ne' (Real.rpow_pos_of_pos hCdet _).ne',
    Real.log_rpow hπ, Real.log_rpow hCdet, Real.log_exp]
  ring

end SblConjugateBayes

/-! ### 4. Stage 1/2 Hierarchical Laplace Hyperpriors -/

section HierarchicalHyperpriors

/-- Stage-1 Gamma hyperprior density $\prod_{k \in \kappa} \Gamma(\gamma_k \mid 1, \lambda / 2)$.
-/
noncomputable def ardGammaHyperpriorPDF {κ : Type*} [Fintype κ] (lam : ℝ) (γ : κ → ℝ) : ℝ :=
  ∏ k : κ, ProbabilityTheory.gammaPDFReal 1 (lam / 2) (γ k)

lemma ardGammaHyperpriorPDF_def {κ : Type*} [Fintype κ] (lam : ℝ) (γ : κ → ℝ) :
    ardGammaHyperpriorPDF lam γ = ∏ k : κ, ProbabilityTheory.gammaPDFReal 1 (lam / 2) (γ k) := by
  rfl

/-- Closed-form exponential product formula for `MotschTadmor.ardGammaHyperpriorPDF` on
`∀ k, 0 ≤ γ k`. -/
theorem ardGammaHyperpriorPDF_eq {κ : Type*} [Fintype κ] (lam : ℝ)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    ardGammaHyperpriorPDF lam γ =
      (lam / 2) ^ Fintype.card κ * Real.exp (-(lam / 2) * ∑ k : κ, γ k) := by
  rw [ardGammaHyperpriorPDF_def]
  have hfac : ∀ k : κ, ProbabilityTheory.gammaPDFReal 1 (lam / 2) (γ k) =
      (lam / 2) * Real.exp (-(lam / 2) * γ k) := fun k ↦ by
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (hγ k), Real.rpow_one, Real.Gamma_one, div_one,
      sub_self, Real.rpow_zero, mul_one, neg_mul]
  rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, Finset.mul_sum]

lemma ardGammaHyperpriorPDF_nonneg {κ : Type*} [Fintype κ] {lam : ℝ} (hlam : 0 < lam)
    (γ : κ → ℝ) : 0 ≤ ardGammaHyperpriorPDF lam γ :=
  Finset.prod_nonneg fun k _ ↦
    ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one (half_pos hlam) (γ k)

lemma ardGammaHyperpriorPDF_pos {κ : Type*} [Fintype κ] {lam : ℝ} (hlam : 0 < lam)
    {γ : κ → ℝ} (hγ : ∀ k, 0 ≤ γ k) : 0 < ardGammaHyperpriorPDF lam γ := by
  rw [ardGammaHyperpriorPDF_eq lam hγ]; positivity

lemma ardGammaHyperpriorPDF_eq_zero_of_exists_neg {κ : Type*} [Fintype κ] (lam : ℝ)
    {γ : κ → ℝ} (hneg : ∃ k, γ k < 0) : ardGammaHyperpriorPDF lam γ = 0 := by
  obtain ⟨k, hk⟩ := hneg; rw [ardGammaHyperpriorPDF_def]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hk)]

lemma integrable_ardGammaHyperpriorPDF {κ : Type*} [Fintype κ] {lam : ℝ} (hlam : 0 < lam) :
    Integrable (ardGammaHyperpriorPDF lam) (volume : Measure (κ → ℝ)) := by
  rw [show (volume : Measure (κ → ℝ)) = Measure.pi fun _ : κ ↦ volume from volume_pi.symm]
  exact Integrable.fintype_prod fun _ ↦
    TauCeti.Probability.integrable_gammaPDFReal zero_lt_one (half_pos hlam)

/-- Normalization of `MotschTadmor.ardGammaHyperpriorPDF` on `κ → ℝ` for `0 < lam`. -/
theorem integral_ardGammaHyperpriorPDF_eq_one {κ : Type*} [Fintype κ] {lam : ℝ} (hlam : 0 < lam) :
    ∫ γ : κ → ℝ, ardGammaHyperpriorPDF lam γ = 1 := by
  have h1d : ∫ x : ℝ, ProbabilityTheory.gammaPDFReal 1 (lam / 2) x = 1 := by
    have hg : ∫ x : ℝ, (1 : ℝ) ∂ProbabilityTheory.gammaMeasure 1 (lam / 2) =
        ∫ x : ℝ, ProbabilityTheory.gammaPDFReal 1 (lam / 2) x := by
      simpa only [smul_eq_mul, mul_one] using
        TauCeti.Probability.integral_gammaMeasure_eq zero_lt_one (half_pos hlam) (fun _ ↦ (1 : ℝ))
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 (lam / 2)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one (half_pos hlam)
    rw [← hg, integral_const, smul_eq_mul, mul_one, Measure.real_def, measure_univ,
      ENNReal.toReal_one]
  rw [show (volume : Measure (κ → ℝ)) = Measure.pi fun _ : κ ↦ volume from volume_pi.symm]
  simp_rw [ardGammaHyperpriorPDF_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]; simp [h1d]

/-- Stage-2 improper Jeffreys hyperprior weight $p(\lambda) \propto \lambda^{-1}$, guarded to
`0` for `lam ≤ 0`. -/
noncomputable def jeffreysHyperpriorWeight (lam : ℝ) : ℝ := if 0 < lam then lam⁻¹ else 0

lemma jeffreysHyperpriorWeight_def (lam : ℝ) :
    jeffreysHyperpriorWeight lam = if 0 < lam then lam⁻¹ else 0 := by rfl

lemma jeffreysHyperpriorWeight_of_pos {lam : ℝ} (hlam : 0 < lam) :
    jeffreysHyperpriorWeight lam = lam⁻¹ := by rw [jeffreysHyperpriorWeight_def, ite_eq_left hlam]

@[simp, grind =]
lemma jeffreysHyperpriorWeight_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    jeffreysHyperpriorWeight lam = 0 := by
  rw [jeffreysHyperpriorWeight_def, ite_eq_right (not_lt.mpr hlam)]

lemma jeffreysHyperpriorWeight_nonneg (lam : ℝ) : 0 ≤ jeffreysHyperpriorWeight lam := by
  rw [jeffreysHyperpriorWeight_def]; split_ifs <;> positivity

lemma jeffreysHyperpriorWeight_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < jeffreysHyperpriorWeight lam := by rw [jeffreysHyperpriorWeight_of_pos hlam]; positivity

/-- Haar scale invariance of $p(\lambda)\,d\lambda$:
`c * jeffreysHyperpriorWeight (c * lam) = jeffreysHyperpriorWeight lam` for `0 < c`. -/
theorem jeffreysHyperpriorWeight_smul {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    c * jeffreysHyperpriorWeight (c * lam) = jeffreysHyperpriorWeight lam := by
  by_cases hlam : 0 < lam
  · rw [jeffreysHyperpriorWeight_of_pos (mul_pos hc hlam), jeffreysHyperpriorWeight_of_pos hlam]
    field_simp [hc.ne', hlam.ne']
  · rw [jeffreysHyperpriorWeight_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp hlam)),
      jeffreysHyperpriorWeight_of_nonpos (not_lt.mp hlam), mul_zero]

end HierarchicalHyperpriors

/-! ### 5. Noise Variance Estimation and Tipping's Degrees of Freedom -/

section NoiseVarianceEstimation

/-- Unsquared raw-precision noise variance formula
`‖b - Φ w‖ / ((d * N * M * L : ℝ) - ∑ k, γ k)`. -/
noncomputable def sourcePrintedNoiseVarEstimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d N M L : ℕ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w γ : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ / ((d * N * M * L : ℝ) - ∑ k : κ, γ k)

lemma sourcePrintedNoiseVarEstimate_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d N M L : ℕ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w γ : κ → ℝ) :
    sourcePrintedNoiseVarEstimate d N M L Φ b w γ =
      ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ / ((d * N * M * L : ℝ) - ∑ k : κ, γ k) := by rfl

/-- Maximum-likelihood noise variance estimate $\hat{\sigma}_{\mathrm{MLE}}^2 =
\|\mathbf{b} - \Phi \mathbf{w}\|^2 / |\iota|$. -/
noncomputable def sblNoiseVarMle {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (Fintype.card ι : ℝ)

lemma sblNoiseVarMle_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblNoiseVarMle Φ b w = ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 / (Fintype.card ι : ℝ) := by rfl

lemma sblNoiseVarMle_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) : 0 ≤ sblNoiseVarMle Φ b w := by
  rw [sblNoiseVarMle_def]; positivity

/-- Quadratic scaling of `MotschTadmor.sblNoiseVarMle` under simultaneous scaling `(a • Φ, a • b)`.
-/
theorem sblNoiseVarMle_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ℝ) (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ) :
    sblNoiseVarMle (a • Φ) (a • b) w = a ^ 2 * sblNoiseVarMle Φ b w := by
  rw [sblNoiseVarMle_def, sblNoiseVarMle_def, Matrix.smul_mulVec, ← smul_sub]
  have hnorm : ‖WithLp.toLp 2 (a • (b - Φ *ᵥ w))‖ ^ 2 =
      a ^ 2 * ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 := by
    change ‖a • WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hnorm, mul_div_assoc]

/-- Tipping's SBL effective degrees of freedom $\sum_{k \in \kappa} (1 - \gamma_k S_{kk})$. -/
noncomputable def sblEffectiveDof {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) : ℝ :=
  ∑ k : κ, (1 - γ k * sblPosteriorCov σsq Φ γ k k)

lemma sblEffectiveDof_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) :
    sblEffectiveDof σsq Φ γ = ∑ k : κ, (1 - γ k * sblPosteriorCov σsq Φ γ k k) := by rfl

/-- Repaired Tipping SBL noise variance update:
$\|\mathbf{b} - \Phi \mu\|^2 / (|\iota| - \sum_k (1 - \gamma_k S_{kk}))$. -/
noncomputable def sblNoiseVarTippingUpdate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) (μ : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (b - Φ *ᵥ μ)‖ ^ 2 / ((Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ)

lemma sblNoiseVarTippingUpdate_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (σsq : ℝ) (Φ : Matrix ι κ ℝ) (γ : κ → ℝ) (b : ι → ℝ) (μ : κ → ℝ) :
    sblNoiseVarTippingUpdate σsq Φ γ b μ =
      ‖WithLp.toLp 2 (b - Φ *ᵥ μ)‖ ^ 2 / ((Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ) := by
  rfl

/-- Strict positivity of `γ k * sblPosteriorCov σsq Φ γ k k` when `0 ≤ σsq` and `∀ j, 0 < γ j`. -/
theorem mul_sblPosteriorCov_diag_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) (k : κ) :
    0 < γ k * sblPosteriorCov σsq Φ γ k k :=
  mul_pos (hγ k) (sblPosteriorCov_diag_pos hσ Φ hγ k)

/-- Upper bound `γ k * sblPosteriorCov σsq Φ γ k k ≤ 1` when `0 ≤ σsq` and `∀ j, 0 < γ j`. -/
theorem mul_sblPosteriorCov_diag_le_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) (k : κ) :
    γ k * sblPosteriorCov σsq Φ γ k k ≤ 1 := by
  let S := sblPosteriorCov σsq Φ γ; let P := sblPosteriorPrecision σsq Φ γ
  let u : κ → ℝ := S *ᵥ Pi.single k 1
  have hPu : P *ᵥ u = Pi.single k 1 := by
    dsimp [u, P, S]
    rw [Matrix.mulVec_mulVec, sblPosteriorPrecision_mul_inv hσ Φ hγ, Matrix.one_mulVec]
  have hdiag : S k k = u k := by dsimp [u]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have huPu_eq : u ⬝ᵥ (P *ᵥ u) = S k k := by rw [hPu, dotProduct_single, mul_one, ← hdiag]
  have huPu_ge : γ k * (S k k) ^ 2 ≤ u ⬝ᵥ (P *ᵥ u) := by
    dsimp only [P]
    rw [sblPosteriorPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have hdiag_quad : γ k * (S k k) ^ 2 ≤ u ⬝ᵥ (Matrix.diagonal γ *ᵥ u) := by
      simp only [Matrix.mulVec_diagonal, dotProduct]; rw [hdiag, sq]
      calc γ k * (u k * u k) = u k * (γ k * u k) := by ring
        _ ≤ ∑ j : κ, u j * (γ j * u j) :=
          Finset.single_le_sum (f := fun j ↦ u j * (γ j * u j))
            (fun j _ ↦ by have hj := (hγ j).le; nlinarith [sq_nonneg (u j)]) (Finset.mem_univ k)
    have hgram_nn : 0 ≤ σsq⁻¹ * (u ⬝ᵥ ((Φᵀ * Φ) *ᵥ u)) := by
      have hgram : (Φᵀ * Φ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self Φ
      exact mul_nonneg (inv_nonneg.mpr hσ) (hgram.dotProduct_mulVec_nonneg u)
    linarith
  have hSk := sblPosteriorCov_diag_pos hσ Φ hγ k
  nlinarith [huPu_eq ▸ huPu_ge]

/-- Nonnegativity of `MotschTadmor.sblEffectiveDof` when `0 ≤ σsq` and `∀ j, 0 < γ j`. -/
theorem sblEffectiveDof_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 ≤ sblEffectiveDof σsq Φ γ :=
  Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (mul_sblPosteriorCov_diag_le_one hσ Φ hγ k)

/-- Upper bound `sblEffectiveDof σsq Φ γ ≤ Fintype.card κ` when `0 ≤ σsq` and `∀ j, 0 < γ j`. -/
theorem sblEffectiveDof_le_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) :
    sblEffectiveDof σsq Φ γ ≤ Fintype.card κ := by
  rw [sblEffectiveDof_def]
  calc ∑ k : κ, (1 - γ k * sblPosteriorCov σsq Φ γ k k)
      ≤ ∑ _k : κ, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ sub_le_self 1 (mul_sblPosteriorCov_diag_pos hσ Φ hγ k).le
    _ = Fintype.card κ := by simp

/-- Strict upper bound `sblEffectiveDof σsq Φ γ < Fintype.card κ` when `Nonempty κ`, `0 ≤ σsq`,
and `∀ j, 0 < γ j`. -/
theorem sblEffectiveDof_lt_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) :
    sblEffectiveDof σsq Φ γ < Fintype.card κ := by
  rw [sblEffectiveDof_def]
  calc ∑ k : κ, (1 - γ k * sblPosteriorCov σsq Φ γ k k)
      < ∑ _k : κ, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦
          sub_lt_self 1 (mul_sblPosteriorCov_diag_pos hσ Φ hγ k)
    _ = Fintype.card κ := by simp

/-- Positivity of `(Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ` when `card κ < card ι`. -/
theorem sub_sblEffectiveDof_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hcard : Fintype.card κ < Fintype.card ι) {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < (Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ := by
  linarith [sblEffectiveDof_le_card hσ Φ hγ, (Nat.cast_lt.mpr hcard : (Fintype.card κ : ℝ) < _)]

/-- Positivity of `(Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ` when `Nonempty κ` and
`card κ ≤ card ι`. -/
theorem sub_sblEffectiveDof_pos_of_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (hcard : Fintype.card κ ≤ Fintype.card ι) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (Φ : Matrix ι κ ℝ) {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < (Fintype.card ι : ℝ) - sblEffectiveDof σsq Φ γ := by
  linarith [sblEffectiveDof_lt_card hσ Φ hγ, (Nat.cast_le.mpr hcard : (Fintype.card κ : ℝ) ≤ _)]

/-- Nonnegativity of `MotschTadmor.sblNoiseVarTippingUpdate` when `card κ ≤ card ι`, `0 ≤ σsq`,
and `∀ j, 0 < γ j`. -/
theorem sblNoiseVarTippingUpdate_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hcard : Fintype.card κ ≤ Fintype.card ι) {σsq : ℝ} (hσ : 0 ≤ σsq) (Φ : Matrix ι κ ℝ)
    {γ : κ → ℝ} (hγ : ∀ j, 0 < γ j) (b : ι → ℝ) (μ : κ → ℝ) :
    0 ≤ sblNoiseVarTippingUpdate σsq Φ γ b μ := by
  rw [sblNoiseVarTippingUpdate_def]
  have hle := sblEffectiveDof_le_card hσ Φ hγ
  have hcard_r : (Fintype.card κ : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard
  exact div_nonneg (sq_nonneg _) (by linarith)

/-- **Maximum-likelihood optimality of `MotschTadmor.sblNoiseVarMle`**: when
`0 < ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖`, `sblNoiseVarMle Φ b w` globally maximizes
`sblLikelihoodPDF · Φ b w` over `σsq : ℝ`. -/
theorem sblLikelihoodPDF_le_sblLikelihoodPDF_mle {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (b : ι → ℝ) (w : κ → ℝ)
    (hres : 0 < ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖) (σsq : ℝ) :
    sblLikelihoodPDF σsq Φ b w ≤ sblLikelihoodPDF (sblNoiseVarMle Φ b w) Φ b w := by
  have hm_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have hzero : ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ = 0 := by simp [EuclideanSpace.norm_eq]
    linarith
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hm_pos
  have hmle : 0 < sblNoiseVarMle Φ b w := div_pos (sq_pos_of_pos hres) hm
  rcases le_or_gt σsq 0 with hσ | hσ
  · rw [sblLikelihoodPDF_of_nonpos hσ]; exact (sblLikelihoodPDF_pos hmle Φ b w).le
  rw [← Real.log_le_log_iff (sblLikelihoodPDF_pos hσ Φ b w) (sblLikelihoodPDF_pos hmle Φ b w),
    sblLikelihoodPDF_of_pos hσ, sblLikelihoodPDF_of_pos hmle]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul (Real.rpow_pos_of_pos (mul_pos hπ hσ) _).ne' (Real.exp_ne_zero _),
    Real.log_mul (Real.rpow_pos_of_pos (mul_pos hπ hmle) _).ne' (Real.exp_ne_zero _),
    Real.log_rpow (mul_pos hπ hσ), Real.log_rpow (mul_pos hπ hmle), Real.log_exp, Real.log_exp,
    Real.log_mul hπ.ne' hσ.ne', Real.log_mul hπ.ne' hmle.ne']
  have hlog_sub : Real.log σsq - Real.log (sblNoiseVarMle Φ b w) =
      -Real.log (sblNoiseVarMle Φ b w / σsq) := by rw [Real.log_div hmle.ne' hσ.ne']; ring
  have hineq := Real.log_le_sub_one_of_pos (div_pos hmle hσ)
  have hr_eq : ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ ^ 2 = (Fintype.card ι : ℝ) * sblNoiseVarMle Φ b w := by
    rw [sblNoiseVarMle_def]; field_simp [hm.ne']
  rw [hr_eq, show -((Fintype.card ι : ℝ) * sblNoiseVarMle Φ b w) / (2 * sblNoiseVarMle Φ b w) =
    -(Fintype.card ι : ℝ) / 2 by field_simp [hmle.ne']]
  have hdiff :
      -(Fintype.card ι : ℝ) / 2 * (Real.log (2 * Real.pi) + Real.log (sblNoiseVarMle Φ b w)) +
        -(Fintype.card ι : ℝ) / 2 -
        (-(Fintype.card ι : ℝ) / 2 * (Real.log (2 * Real.pi) + Real.log σsq) +
          -((Fintype.card ι : ℝ) * sblNoiseVarMle Φ b w) / (2 * σsq)) =
        ((Fintype.card ι : ℝ) / 2) *
          (sblNoiseVarMle Φ b w / σsq - 1 - Real.log (sblNoiseVarMle Φ b w / σsq)) := by
    rw [show sblNoiseVarMle Φ b w / σsq - 1 - Real.log (sblNoiseVarMle Φ b w / σsq) =
      sblNoiseVarMle Φ b w / σsq - 1 + (Real.log σsq - Real.log (sblNoiseVarMle Φ b w)) by
      rw [hlog_sub]; ring]
    field_simp [hσ.ne']; ring
  linarith [mul_nonneg (half_pos hm).le (sub_nonneg.mpr hineq)]

/-- Counterexample to the unsquared raw-precision noise variance estimate:
(1) `sourcePrintedNoiseVarEstimate` fails quadratic scaling under `(Φ, b) ↦ (2 • Φ, 2 • b)`;
(2) for `d = N = M = L = 1`, ambient `K = 2` (reduced `Fin 1`), `γ = ![2]`, its denominator and
estimate are negative, while the repaired denominator and Tipping update are strictly positive. -/
theorem erratum_eq_noise_hat_disproof :
    let Φ : Matrix (RowIdx 1 1 1 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : RowIdx 1 1 1 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → ℝ := 0
    let γ : Fin 1 → ℝ := ![2]
    (sourcePrintedNoiseVarEstimate 1 1 1 1 ((2 : ℝ) • Φ) ((2 : ℝ) • b) w ![1 / 2] =
        2 * sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w ![1 / 2] ∧
      sourcePrintedNoiseVarEstimate 1 1 1 1 ((2 : ℝ) • Φ) ((2 : ℝ) • b) w ![1 / 2] ≠
        4 * sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w ![1 / 2] ∧
      sblNoiseVarMle ((2 : ℝ) • Φ) ((2 : ℝ) • b) w = 4 * sblNoiseVarMle Φ b w) ∧
    ((1 * 1 * 1 * 1 : ℝ) - ∑ k : Fin 1, γ k < 0 ∧
      sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w γ < 0 ∧
      0 < (Fintype.card (RowIdx 1 1 1 1) : ℝ) - sblEffectiveDof 1 Φ γ ∧
      0 < sblNoiseVarTippingUpdate 1 Φ γ b (sblPosteriorMean 1 Φ γ b)) := by
  dsimp only
  let Φ : Matrix (RowIdx 1 1 1 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : RowIdx 1 1 1 1 → ℝ := fun _ ↦ 1
  let w : Fin 1 → ℝ := 0
  let γ : Fin 1 → ℝ := ![2]
  have hnorm_b : ‖WithLp.toLp 2 (b - Φ *ᵥ w)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [b, w]
  have hnorm_2b : ‖WithLp.toLp 2 ((2 : ℝ) • b - ((2 : ℝ) • Φ) *ᵥ w)‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp [b, w]
  have hscale_src :
      sourcePrintedNoiseVarEstimate 1 1 1 1 ((2 : ℝ) • Φ) ((2 : ℝ) • b) w ![1 / 2] =
        2 * sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w ![1 / 2] := by
    rw [sourcePrintedNoiseVarEstimate_def, sourcePrintedNoiseVarEstimate_def, hnorm_2b, hnorm_b]
    norm_num
  have hscale_ne :
      sourcePrintedNoiseVarEstimate 1 1 1 1 ((2 : ℝ) • Φ) ((2 : ℝ) • b) w ![1 / 2] ≠
        4 * sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w ![1 / 2] := by
    rw [hscale_src, sourcePrintedNoiseVarEstimate_def, hnorm_b]; norm_num
  have hscale_mle : sblNoiseVarMle ((2 : ℝ) • Φ) ((2 : ℝ) • b) w = 4 * sblNoiseVarMle Φ b w := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using sblNoiseVarMle_smul (2 : ℝ) Φ b w
  have hden_neg : (1 * 1 * 1 * 1 : ℝ) - ∑ k : Fin 1, γ k < 0 := by simp [γ]
  have hsrc_neg : sourcePrintedNoiseVarEstimate 1 1 1 1 Φ b w γ < 0 := by
    rw [sourcePrintedNoiseVarEstimate_def, hnorm_b]; simp [γ]
  have hγ_pos : ∀ k : Fin 1, 0 < γ k := fun k ↦ by fin_cases k; simp [γ]
  have hrep_den : 0 < (Fintype.card (RowIdx 1 1 1 1) : ℝ) - sblEffectiveDof 1 Φ γ :=
    sub_sblEffectiveDof_pos_of_le (by decide) zero_le_one Φ hγ_pos
  have hμ : sblPosteriorMean 1 Φ γ b 0 = 1 / 3 := by
    have hP : sblPosteriorPrecision 1 Φ γ = Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [sblPosteriorPrecision_apply, Φ, γ, Matrix.mul_apply]; norm_num
    have hS : sblPosteriorCov 1 Φ γ = Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)⁻¹) := by
      rw [sblPosteriorCov_def, hP]; refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    rw [sblPosteriorMean_apply, hS]; simp [Matrix.mulVec, dotProduct, Φ, b]
  have hdiff : (b - Φ *ᵥ sblPosteriorMean 1 Φ γ b) (0, 0, 0, 0) = 2 / 3 := by
    rw [Pi.sub_apply, Matrix.mulVec_apply]
    simp only [b, Φ, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [hμ]; norm_num
  have hres_pos : 0 < ‖WithLp.toLp 2 (b - Φ *ᵥ sblPosteriorMean 1 Φ γ b)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun i : RowIdx 1 1 1 1 ↦
      (b - Φ *ᵥ sblPosteriorMean 1 Φ γ b) i ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ((0, 0, 0, 0) : RowIdx 1 1 1 1))
    rw [hdiff] at hle; linarith
  exact ⟨⟨hscale_src, hscale_ne, hscale_mle⟩,
    ⟨hden_neg, hsrc_neg, hrep_den, div_pos hres_pos hrep_den⟩⟩

end NoiseVarianceEstimation

/-! ### 6. Model Selection Criteria, Index Selection, and Uncertainty Quantification -/

section ModelSelectionAndUQ

/-- Weighted predictive error
$\mathrm{wPE} = \|\Phi \mathbf{w} - \Phi \hat{\mathbf{w}}\|_2^2 / \|\hat{\mathbf{w}}\|_2^2$. -/
noncomputable def weightedPredictiveError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (w wHat : κ → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Φ *ᵥ w - Φ *ᵥ wHat)‖ ^ 2 / ‖WithLp.toLp 2 wHat‖ ^ 2

lemma weightedPredictiveError_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (w wHat : κ → ℝ) :
    weightedPredictiveError Φ w wHat =
      ‖WithLp.toLp 2 (Φ *ᵥ w - Φ *ᵥ wHat)‖ ^ 2 / ‖WithLp.toLp 2 wHat‖ ^ 2 := by rfl

lemma weightedPredictiveError_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) (w wHat : κ → ℝ) : 0 ≤ weightedPredictiveError Φ w wHat := by
  rw [weightedPredictiveError_def]; positivity

lemma weightedPredictiveError_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) {w wHat : κ → ℝ} (hpred : Φ *ᵥ w ≠ Φ *ᵥ wHat) (hw : wHat ≠ 0) :
    0 < weightedPredictiveError Φ w wHat := by
  rw [weightedPredictiveError_def]
  have hnum : 0 < ‖WithLp.toLp 2 (Φ *ᵥ w - Φ *ᵥ wHat)‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]
    exact fun hz ↦ hpred (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp hz))
  have hden : 0 < ‖WithLp.toLp 2 wHat‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]; exact fun hz ↦ hw ((WithLp.toLp_eq_zero 2).mp hz)
  exact div_pos hnum hden

/-- Vanishing of `MotschTadmor.weightedPredictiveError` under exact prediction agreement. -/
theorem weightedPredictiveError_eq_zero_of_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Φ : Matrix ι κ ℝ) {b : ι → ℝ} {w wHat : κ → ℝ} (hb : b = Φ *ᵥ w) (hw : Φ *ᵥ wHat = b) :
    weightedPredictiveError Φ w wHat = 0 := by
  rw [weightedPredictiveError_def, hw, ← hb, sub_self]; simp

/-- Weighted estimation uncertainty $\mathrm{wEU} = \mathrm{tr}(S) / \|\mu\|_2^2$. -/
noncomputable def weightedEstimationUncertainty {κ : Type*} [Fintype κ]
    (S : Matrix κ κ ℝ) (μ : κ → ℝ) : ℝ := Matrix.trace S / ‖WithLp.toLp 2 μ‖ ^ 2

lemma weightedEstimationUncertainty_def {κ : Type*} [Fintype κ]
    (S : Matrix κ κ ℝ) (μ : κ → ℝ) :
    weightedEstimationUncertainty S μ = Matrix.trace S / ‖WithLp.toLp 2 μ‖ ^ 2 := by rfl

lemma weightedEstimationUncertainty_nonneg {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : ∀ k, 0 ≤ S k k) (μ : κ → ℝ) :
    0 ≤ weightedEstimationUncertainty S μ := by
  rw [weightedEstimationUncertainty_def]
  exact div_nonneg (Finset.sum_nonneg fun k _ ↦ hS k) (sq_nonneg _)

lemma weightedEstimationUncertainty_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {S : Matrix κ κ ℝ} (hS : ∀ k, 0 < S k k) {μ : κ → ℝ} (hμ : μ ≠ 0) :
    0 < weightedEstimationUncertainty S μ := by
  rw [weightedEstimationUncertainty_def]
  have hden : 0 < ‖WithLp.toLp 2 μ‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]; exact fun hz ↦ hμ ((WithLp.toLp_eq_zero 2).mp hz)
  exact div_pos (Finset.sum_pos (fun k _ ↦ hS k) Finset.univ_nonempty) hden

/-- Weighted total uncertainty
$\mathrm{wTU} = (\hat{\sigma}_{\mathrm{noise}}^2 + \mathrm{tr}(S)) / (1 + \|\mu\|_2^2)$. -/
noncomputable def weightedTotalUncertainty {κ : Type*} [Fintype κ]
    (σsq : ℝ) (S : Matrix κ κ ℝ) (μ : κ → ℝ) : ℝ :=
  (σsq + Matrix.trace S) / (1 + ‖WithLp.toLp 2 μ‖ ^ 2)

lemma weightedTotalUncertainty_def {κ : Type*} [Fintype κ]
    (σsq : ℝ) (S : Matrix κ κ ℝ) (μ : κ → ℝ) :
    weightedTotalUncertainty σsq S μ =
      (σsq + Matrix.trace S) / (1 + ‖WithLp.toLp 2 μ‖ ^ 2) := by rfl

lemma weightedTotalUncertainty_nonneg {κ : Type*} [Fintype κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) {S : Matrix κ κ ℝ} (hS : ∀ k, 0 ≤ S k k) (μ : κ → ℝ) :
    0 ≤ weightedTotalUncertainty σsq S μ := by
  rw [weightedTotalUncertainty_def]
  have htr : 0 ≤ Matrix.trace S := Finset.sum_nonneg fun k _ ↦ hS k
  have hden : 0 < 1 + ‖WithLp.toLp 2 μ‖ ^ 2 := by linarith [sq_nonneg ‖WithLp.toLp 2 μ‖]
  exact div_nonneg (add_nonneg hσ htr) hden.le

lemma weightedTotalUncertainty_pos {κ : Type*} [Fintype κ]
    {σsq : ℝ} (hσ : 0 < σsq) {S : Matrix κ κ ℝ} (hS : ∀ k, 0 ≤ S k k) (μ : κ → ℝ) :
    0 < weightedTotalUncertainty σsq S μ := by
  rw [weightedTotalUncertainty_def]
  have htr : 0 ≤ Matrix.trace S := Finset.sum_nonneg fun k _ ↦ hS k
  have hden : 0 < 1 + ‖WithLp.toLp 2 μ‖ ^ 2 := by linarith [sq_nonneg ‖WithLp.toLp 2 μ‖]
  exact div_pos (add_pos_of_pos_of_nonneg hσ htr) hden

/-- Global upper bound `weightedTotalUncertainty σsq S μ ≤ σsq + Matrix.trace S`. -/
theorem weightedTotalUncertainty_le_add_trace {κ : Type*} [Fintype κ]
    {σsq : ℝ} (hσ : 0 ≤ σsq) {S : Matrix κ κ ℝ} (hS : ∀ k, 0 ≤ S k k) (μ : κ → ℝ) :
    weightedTotalUncertainty σsq S μ ≤ σsq + Matrix.trace S := by
  rw [weightedTotalUncertainty_def]
  exact div_le_self (add_nonneg hσ (Finset.sum_nonneg fun k _ ↦ hS k))
    (by linarith [sq_nonneg ‖WithLp.toLp 2 μ‖])

/-- Comparison `weightedTotalUncertainty 0 S μ ≤ weightedEstimationUncertainty S μ` for `μ ≠ 0`.
-/
theorem weightedTotalUncertainty_zero_noise_le_wEU {κ : Type*} [Fintype κ]
    {S : Matrix κ κ ℝ} (hS : ∀ k, 0 ≤ S k k) {μ : κ → ℝ} (hμ : μ ≠ 0) :
    weightedTotalUncertainty 0 S μ ≤ weightedEstimationUncertainty S μ := by
  rw [weightedTotalUncertainty_def, weightedEstimationUncertainty_def, zero_add]
  have hden : 0 < ‖WithLp.toLp 2 μ‖ ^ 2 := by
    rw [sq_pos_iff, norm_ne_zero_iff]; exact fun hz ↦ hμ ((WithLp.toLp_eq_zero 2).mp hz)
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ hS k) hden (by linarith)

/-- Model selection index choosing `k* : Fin K` minimizing
`weightedTotalUncertainty (σsq k) (S k) (μ k)` whenever `0 < K`. -/
noncomputable def learnKernelSelectIndex {K : ℕ} (hK : 0 < K) (σsq : Fin K → ℝ)
    (S : Fin K → Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (μ : Fin K → Fin (K - 1) → ℝ) : Fin K :=
  (Finset.univ.exists_min_image (fun k ↦ weightedTotalUncertainty (σsq k) (S k) (μ k))
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose

lemma learnKernelSelectIndex_def {K : ℕ} (hK : 0 < K) (σsq : Fin K → ℝ)
    (S : Fin K → Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (μ : Fin K → Fin (K - 1) → ℝ) :
    learnKernelSelectIndex hK σsq S μ =
      (Finset.univ.exists_min_image (fun k ↦ weightedTotalUncertainty (σsq k) (S k) (μ k))
        ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose := by rfl

/-- Minimality property of `MotschTadmor.learnKernelSelectIndex` among all `k : Fin K`. -/
theorem learnKernelSelectIndex_le {K : ℕ} (hK : 0 < K) (σsq : Fin K → ℝ)
    (S : Fin K → Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (μ : Fin K → Fin (K - 1) → ℝ)
    (k : Fin K) :
    weightedTotalUncertainty (σsq (learnKernelSelectIndex hK σsq S μ))
        (S (learnKernelSelectIndex hK σsq S μ)) (μ (learnKernelSelectIndex hK σsq S μ)) ≤
      weightedTotalUncertainty (σsq k) (S k) (μ k) :=
  (Finset.univ.exists_min_image (fun j ↦ weightedTotalUncertainty (σsq j) (S j) (μ j))
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩).choose_spec.2 k (Finset.mem_univ k)

/-- `IsMinOn` characterization of `MotschTadmor.learnKernelSelectIndex` over `Set.univ`. -/
theorem isMinOn_learnKernelSelectIndex {K : ℕ} (hK : 0 < K) (σsq : Fin K → ℝ)
    (S : Fin K → Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (μ : Fin K → Fin (K - 1) → ℝ) :
    IsMinOn (fun k ↦ weightedTotalUncertainty (σsq k) (S k) (μ k)) Set.univ
      (learnKernelSelectIndex hK σsq S μ) :=
  fun k _ ↦ learnKernelSelectIndex_le hK σsq S μ k

/-- Reconstructed interaction kernel
$\bar{\phi}^\ast(r) = \xi_{k_0}(r) + \sum_{j} \mu_j \xi_{\mathrm{skipIndex}\,k_0\,j}(r)$. -/
noncomputable def sblReconstructedKernel {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (r : ℝ) : ℝ :=
  ξ k₀ r + ∑ j : Fin (K - 1), μ j * ξ (skipIndex k₀ j) r

lemma sblReconstructedKernel_def {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) :
    sblReconstructedKernel ξ k₀ μ =
      fun r ↦ ξ k₀ r + ∑ j : Fin (K - 1), μ j * ξ (skipIndex k₀ j) r := by rfl

@[simp, grind =]
lemma sblReconstructedKernel_apply {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (r : ℝ) :
    sblReconstructedKernel ξ k₀ μ r =
      ξ k₀ r + ∑ j : Fin (K - 1), μ j * ξ (skipIndex k₀ j) r := by rfl

/-- Agreement between `MotschTadmor.sblReconstructedKernel` and the full basis expansion with
coefficients `(Pi.single k₀ 1 + insertZeroAt k₀ μ : Fin K → ℝ)`. -/
theorem sblReconstructedKernel_eq_sum {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (r : ℝ) :
    sblReconstructedKernel ξ k₀ μ r =
      ∑ k : Fin K, (Pi.single k₀ 1 + insertZeroAt k₀ μ : Fin K → ℝ) k * ξ k r := by
  rw [sblReconstructedKernel_apply, sum_univ_eq_add_sum_skipIndex k₀]; simp

/-- Lower uncertainty quantification envelope with width `2 * S j j` per reduced basis component.
-/
noncomputable def uqLowerBound {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (r : ℝ) : ℝ :=
  ξ k₀ r + ∑ j : Fin (K - 1),
    min ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r) ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r)

lemma uqLowerBound_def {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) :
    uqLowerBound ξ k₀ μ S = fun r ↦ ξ k₀ r + ∑ j : Fin (K - 1),
      min ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r)
        ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r) := by rfl

@[simp, grind =]
lemma uqLowerBound_apply {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (r : ℝ) :
    uqLowerBound ξ k₀ μ S r = ξ k₀ r + ∑ j : Fin (K - 1),
      min ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r)
        ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r) := by rfl

/-- Upper uncertainty quantification envelope with width `2 * S j j` per reduced basis component.
-/
noncomputable def uqUpperBound {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (r : ℝ) : ℝ :=
  ξ k₀ r + ∑ j : Fin (K - 1),
    max ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r) ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r)

lemma uqUpperBound_def {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) :
    uqUpperBound ξ k₀ μ S = fun r ↦ ξ k₀ r + ∑ j : Fin (K - 1),
      max ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r)
        ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r) := by rfl

@[simp, grind =]
lemma uqUpperBound_apply {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) (S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ) (r : ℝ) :
    uqUpperBound ξ k₀ μ S r = ξ k₀ r + ∑ j : Fin (K - 1),
      max ((μ j - 2 * S j j) * ξ (skipIndex k₀ j) r)
        ((μ j + 2 * S j j) * ξ (skipIndex k₀ j) r) := by rfl

private lemma min_le_mul_and_le_max {m s x : ℝ} (hs : 0 ≤ s) :
    min ((m - 2 * s) * x) ((m + 2 * s) * x) ≤ m * x ∧
      m * x ≤ max ((m - 2 * s) * x) ((m + 2 * s) * x) := by
  rcases le_total 0 x with hx | hx
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- Unconditional pointwise containment of `MotschTadmor.sblReconstructedKernel` in the UQ band
`[uqLowerBound, uqUpperBound]` whenever `∀ j, 0 ≤ S j j`. -/
theorem sblReconstructedKernel_mem_uqRegion {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) {S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ} (hS : ∀ j, 0 ≤ S j j)
    (r : ℝ) :
    uqLowerBound ξ k₀ μ S r ≤ sblReconstructedKernel ξ k₀ μ r ∧
      sblReconstructedKernel ξ k₀ μ r ≤ uqUpperBound ξ k₀ μ S r := by
  rw [uqLowerBound_apply, uqUpperBound_apply, sblReconstructedKernel_apply]
  exact ⟨add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (min_le_mul_and_le_max (hS j)).1),
    add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (min_le_mul_and_le_max (hS j)).2)⟩

/-- UQ containment specialized to `MotschTadmor.sblPosteriorCov σsq Φ γ`. -/
theorem sblReconstructedKernel_mem_uqRegion_posteriorCov {ι : Type*} [Fintype ι] {K : ℕ}
    (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K) {σsq : ℝ} (hσ : 0 ≤ σsq)
    (Φ : Matrix ι (Fin (K - 1)) ℝ) {γ : Fin (K - 1) → ℝ} (hγ : ∀ j, 0 < γ j)
    (μ : Fin (K - 1) → ℝ) (r : ℝ) :
    uqLowerBound ξ k₀ μ (sblPosteriorCov σsq Φ γ) r ≤ sblReconstructedKernel ξ k₀ μ r ∧
      sblReconstructedKernel ξ k₀ μ r ≤ uqUpperBound ξ k₀ μ (sblPosteriorCov σsq Φ γ) r :=
  sblReconstructedKernel_mem_uqRegion ξ k₀ μ
    (fun j ↦ (sblPosteriorCov_diag_pos hσ Φ hγ j).le) r

/-- Exact pointwise width of the UQ band when `∀ j, 0 ≤ S j j`. -/
theorem uqUpperBound_sub_uqLowerBound_eq {K : ℕ} (ξ : Fin K → ℝ → ℝ) (k₀ : Fin K)
    (μ : Fin (K - 1) → ℝ) {S : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ} (hS : ∀ j, 0 ≤ S j j)
    (r : ℝ) :
    uqUpperBound ξ k₀ μ S r - uqLowerBound ξ k₀ μ S r =
      4 * ∑ j : Fin (K - 1), S j j * |ξ (skipIndex k₀ j) r| := by
  rw [uqUpperBound_apply, uqLowerBound_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [max_sub_min_eq_abs, show (μ j + 2 * S j j) * ξ (skipIndex k₀ j) r -
      (μ j - 2 * S j j) * ξ (skipIndex k₀ j) r = (4 * S j j) * ξ (skipIndex k₀ j) r by ring,
    abs_mul, abs_of_nonneg (by linarith [hS j]), mul_assoc]

/-- **Joint intended-domain non-vacuity witness**: instantiates the full SBL regression, conjugate
posterior, effective degrees of freedom, `wTU` model selection, and UQ band on a concrete
two-agent 1D Motsch--Tadmor system (`M = 1, L = 1, N = 2, d = 1, K = 2`). -/
theorem sbl_pipeline_fin_two_witness :
    let ξ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r]
    let x : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let v : Fin 1 → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
    let A := regressionMatrix ξ x v
    let Φ : Fin 2 → Matrix (RowIdx 1 1 2 1) (Fin 1) ℝ := fun k ↦ reducedDesignMatrix A k
    let b : Fin 2 → RowIdx 1 1 2 1 → ℝ := fun k ↦ targetRhsVector A k
    let γ : Fin 1 → ℝ := ![1]
    let σsq : ℝ := 1
    let μ : Fin 2 → Fin 1 → ℝ := fun k ↦ sblPosteriorMean σsq (Φ k) γ (b k)
    let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ sblPosteriorCov σsq (Φ k) γ
    let kStar := learnKernelSelectIndex (by decide : 0 < 2) (fun _ ↦ σsq) S μ
    0 < (Fintype.card (RowIdx 1 1 2 1) : ℝ) - sblEffectiveDof σsq (Φ kStar) γ ∧
      0 < weightedTotalUncertainty σsq (S kStar) (μ kStar) ∧
      (∀ r, uqLowerBound ξ kStar (μ kStar) (S kStar) r ≤
        sblReconstructedKernel ξ kStar (μ kStar) r ∧
        sblReconstructedKernel ξ kStar (μ kStar) r ≤
          uqUpperBound ξ kStar (μ kStar) (S kStar) r) := by
  dsimp only
  have hγ : ∀ j : Fin 1, 0 < (![1] : Fin 1 → ℝ) j := fun j ↦ by fin_cases j; simp
  exact ⟨sub_sblEffectiveDof_pos (by decide) zero_le_one _ hγ,
    weightedTotalUncertainty_pos zero_lt_one
      (fun j ↦ (sblPosteriorCov_diag_pos zero_le_one _ hγ j).le) _,
    fun r ↦ sblReconstructedKernel_mem_uqRegion_posteriorCov _ _ zero_le_one _ hγ _ r⟩

end ModelSelectionAndUQ

end Papers.arxiv_2505_07068
