module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Sui Tang, "A Sparse Bayesian
   Learning Algorithm for Estimation of Interaction Kernels in Motsch-Tadmor Model",
   arXiv:2505.07068, https://arxiv.org/abs/2505.07068. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2505_07068.Identifiability
public import Papers.arxiv_2505_07068.MotschTadmorODE
public import Papers.arxiv_2505_07068.SparseBayesianLearning
public import Papers.arxiv_2505_07068.VariationalLoss

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Kernel Recovery, Piecewise-Constant Congruence, and Numerical Models

Formalization (under standard Lean axioms) completing the analytical and numerical pipeline from
Sections 2--4 of
Jinchao Feng and Sui Tang, *A Sparse Bayesian Learning Algorithm for Estimation of Interaction
Kernels in Motsch--Tadmor Model* (`arXiv:2505.07068`,
`main_SBL.tex`): piecewise-weighted vs. piecewise-constant population
Gram congruence and Davis--Kahan eigenvector perturbation bounds, multi-basis velocity-noise
pushforward and counterexamples, Algorithm 1 initial noise variance tuning and half-zero column
pruning, Section 4 empirical distance measures and concrete kernels, and a non-Dirac
infinite-product joint non-vacuity witness for
`Papers.arxiv_2505_07068.proposition2_slln_and_identifiability` and
`Papers.arxiv_2505_07068.davisKahan_empiricalStochasticGram_asymptotic`.

## Main declarations

* **Piecewise-constant vs. piecewise-weighted congruence**:
  `Papers.arxiv_2505_07068.singleTrialRegressionMatrix_pw_eq_mul_diagonal`,
  `Papers.arxiv_2505_07068.singleTrialGramMatrix_pw_eq_diagonal_mul`,
  `Papers.arxiv_2505_07068.populationGramMatrix_pw_eq_diagonal_mul`,
  `Papers.arxiv_2505_07068.populationGramMatrix_pc_eq_inv_diagonal_mul`,
  `Papers.arxiv_2505_07068.piecewise_const_congruence_singularValue_bounds`,
  `Papers.arxiv_2505_07068.davisKahan_piecewise_const_eigenvector_bound`.
* **Multi-basis velocity-noise perturbation & ARD dimension counterexamples**:
  `Papers.arxiv_2505_07068.regressionMatrix_mulVec_velocity_perturbation_eq`,
  `Papers.arxiv_2505_07068.variance_eval_combinedVelocityNoise`,
  `Papers.arxiv_2505_07068.sourcePrintedCombinedVelocityNoiseVar`,
  `Papers.arxiv_2505_07068.erratum_eq_noise_multi_basis_disproof`,
  `Papers.arxiv_2505_07068.erratum_ard_prior_index_dim_disproof`.
* **Algorithm 1 tuning, half-zero column pruning, & 2nd-order dimension**:
  `Papers.arxiv_2505_07068.sblInitialNoiseVar`,
  `Papers.arxiv_2505_07068.isHalfZeroColumnPruned`,
  `Papers.arxiv_2505_07068.sblInitialNoiseVar_pos_of_not_isHalfZeroColumnPruned`,
  `Papers.arxiv_2505_07068.erratum_eq_assemble_A_2nd_dim_disproof`.
* **Section 4 numerical setup, concrete kernels, and partitions**:
  `Papers.arxiv_2505_07068.empiricalMeanVelocity`,
  `Papers.arxiv_2505_07068.empiricalPairwiseDistanceMeasure`,
  `Papers.arxiv_2505_07068.kernelL1Norm`, `Papers.arxiv_2505_07068.kernelL1RescaleFactor`,
  `Papers.arxiv_2505_07068.normalizedKernelEstimate`,
  `Papers.arxiv_2505_07068.opinionDynamicsKernel`,
  `Papers.arxiv_2505_07068.opinionDynamicsCoeffs`,
  `Papers.arxiv_2505_07068.piecewiseConstBasisHalfOpen`,
  `Papers.arxiv_2505_07068.piecewiseConstBasisClosed`,
  `Papers.arxiv_2505_07068.opinionDynamicsKernel_eq_sum_halfOpen`,
  `Papers.arxiv_2505_07068.erratum_piecewise_const_closed_interval_disproof`,
  `Papers.arxiv_2505_07068.erratum_ck_table_domain_mismatch`,
  `Papers.arxiv_2505_07068.cuckerSmaleCutoffKernel`,
  `Papers.arxiv_2505_07068.cuckerSmaleRapidDecayKernel`.
* **Non-Dirac stochastic joint non-vacuity witness**:
  `Papers.arxiv_2505_07068.prop2_nonDirac_bernoulli_witness`.

## Source correspondence

From `main_SBL.tex`: Section 2 (piecewise-constant congruence and Davis–Kahan robustness);
Section 3.1–3.2 (noisy linear inverse and multi-basis velocity noise); Section 3.2.3 (ARD prior);
Section 3.2.4 (initial noise variance); Section 3.3 (half-zero column pruning); Section 4 (velocity
mean, empirical pairwise distance measure, and $L^1$ rescaling); Section 4.1 (opinion-dynamics
kernel and parameter table); and Section 4.2 (second-order regression matrix, Cucker–Smale
parameter table, cut-off kernel, and rapid-decay kernel).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology ENNReal

namespace Papers.arxiv_2505_07068

/-! ### 1. Piecewise-Weighted vs. Piecewise-Constant Congruence and Davis--Kahan -/

section PiecewiseCongruence

/-- When each basis function scales as $\xi^{\mathrm{pw}}_k(r) = d_k \xi^{\mathrm{pc}}_k(r)$,
the single-trial regression matrix right-multiplies by `Matrix.diagonal d`. -/
theorem singleTrialRegressionMatrix_pw_eq_mul_diagonal {L N d K : ℕ}
    (ξ_pw ξ_pc : Fin K → ℝ → ℝ) (w : Fin K → ℝ)
    (hξ : ∀ k r, ξ_pw k r = w k * ξ_pc k r)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    singleTrialRegressionMatrix ξ_pw x v =
      singleTrialRegressionMatrix ξ_pc x v * Matrix.diagonal w := by
  ext ⟨l, i, α⟩ k
  rw [singleTrialRegressionMatrix_apply, Matrix.mul_diagonal, singleTrialRegressionMatrix_apply]
  have hsum : (∑ j : Fin N, ξ_pw k ‖x l j - x l i‖ • (v l i - (x l j - x l i))) =
      w k • ∑ j : Fin N, ξ_pc k ‖x l j - x l i‖ • (v l i - (x l j - x l i)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hξ, smul_smul]
  rw [hsum, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- When $\xi^{\mathrm{pw}}_k = d_k \xi^{\mathrm{pc}}_k$, the single-trial Gram matrices satisfy
exact diagonal congruence `diag(d) * G_pc * diag(d)`. -/
theorem singleTrialGramMatrix_pw_eq_diagonal_mul {L N d K : ℕ}
    (ξ_pw ξ_pc : Fin K → ℝ → ℝ) (w : Fin K → ℝ)
    (hξ : ∀ k r, ξ_pw k r = w k * ξ_pc k r)
    (x v : Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    singleTrialGramMatrix ξ_pw x v =
      Matrix.diagonal w * singleTrialGramMatrix ξ_pc x v * Matrix.diagonal w := by
  rw [singleTrialGramMatrix_def, singleTrialGramMatrix_def,
    singleTrialRegressionMatrix_pw_eq_mul_diagonal ξ_pw ξ_pc w hξ, Matrix.transpose_mul,
    Matrix.diagonal_transpose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Population Gram congruence: if $\xi^{\mathrm{pw}}_k = d_k \xi^{\mathrm{pc}}_k$, then
`populationGramMatrix P ξ_pw X₀ V₀ = diag(d) * populationGramMatrix P ξ_pc X₀ V₀ * diag(d)`. -/
theorem populationGramMatrix_pw_eq_diagonal_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ_pw ξ_pc : Fin K → ℝ → ℝ) (w : Fin K → ℝ)
    (hξ : ∀ k r, ξ_pw k r = w k * ξ_pc k r)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    populationGramMatrix P ξ_pw X₀ V₀ =
      Matrix.diagonal w * populationGramMatrix P ξ_pc X₀ V₀ * Matrix.diagonal w := by
  ext k₁ k₂
  simp only [populationGramMatrix_apply,
    singleTrialGramMatrix_pw_eq_diagonal_mul ξ_pw ξ_pc w hξ, Matrix.mul_diagonal,
    Matrix.diagonal_mul, integral_const_mul, integral_mul_const]

/-- Inverse congruence relation `B_pc = diag(d)⁻¹ * B_pw * diag(d)⁻¹` when `∀ k, d k ≠ 0`. -/
theorem populationGramMatrix_pc_eq_inv_diagonal_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {L N d K : ℕ} (ξ_pw ξ_pc : Fin K → ℝ → ℝ) (w : Fin K → ℝ)
    (hξ : ∀ k r, ξ_pw k r = w k * ξ_pc k r) (hw : ∀ k, w k ≠ 0)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    populationGramMatrix P ξ_pc X₀ V₀ =
      Matrix.diagonal (fun k ↦ (w k)⁻¹) * populationGramMatrix P ξ_pw X₀ V₀ *
        Matrix.diagonal (fun k ↦ (w k)⁻¹) := by
  rw [populationGramMatrix_pw_eq_diagonal_mul P ξ_pw ξ_pc w hξ]
  have hid : Matrix.diagonal (fun k ↦ (w k)⁻¹) * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact inv_mul_cancel₀ (hw k)
  have hidR : Matrix.diagonal w * Matrix.diagonal (fun k ↦ (w k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext k; exact mul_inv_cancel₀ (hw k)
  calc populationGramMatrix P ξ_pc X₀ V₀
      = 1 * populationGramMatrix P ξ_pc X₀ V₀ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Matrix.diagonal (fun k ↦ (w k)⁻¹) * Matrix.diagonal w) *
          populationGramMatrix P ξ_pc X₀ V₀ *
          (Matrix.diagonal w * Matrix.diagonal (fun k ↦ (w k)⁻¹)) := by rw [hid, hidR]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Two-sided smallest singular value comparison under diagonal congruence: when
`0 < c ≤ |d k| ≤ M` and `B_pc` is entrywise integrable,
`c ^ 2 * σ_{K-1}(B_pc) ≤ σ_{K-1}(B_pw) ≤ M ^ 2 * σ_{K-1}(B_pc)`. -/
theorem piecewise_const_congruence_singularValue_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L N d K : ℕ} (hK : 1 ≤ K) (ξ_pw ξ_pc : Fin K → ℝ → ℝ) (w : Fin K → ℝ)
    (hξ : ∀ k r, ξ_pw k r = w k * ξ_pc k r)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ_pc (X₀ ω) (V₀ ω) k₁ k₂) P)
    {c M : ℝ} (hc : 0 < c) (hlo : ∀ k, c ≤ |w k|) (hhi : ∀ k, |w k| ≤ M) :
    c ^ 2 * (populationGramMatrix P ξ_pc X₀ V₀).singularValue (K - 1) ≤
        (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 1) ∧
      (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 1) ≤
        M ^ 2 * (populationGramMatrix P ξ_pc X₀ V₀).singularValue (K - 1) := by
  have hBpc : (populationGramMatrix P ξ_pc X₀ V₀).PosSemidef :=
    populationGramMatrix_posSemidef P ξ_pc X₀ V₀ hint
  have hint_pw : ∀ k₁ k₂,
      Integrable (fun ω ↦ singleTrialGramMatrix ξ_pw (X₀ ω) (V₀ ω) k₁ k₂) P := by
    intro k₁ k₂
    simp_rw [singleTrialGramMatrix_pw_eq_diagonal_mul ξ_pw ξ_pc w hξ, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    exact ((hint k₁ k₂).const_mul (w k₁)).mul_const (w k₂)
  have hBpw : (populationGramMatrix P ξ_pw X₀ V₀).PosSemidef :=
    populationGramMatrix_posSemidef P ξ_pw X₀ V₀ hint_pw
  have hlower : c ^ 2 * (populationGramMatrix P ξ_pc X₀ V₀).singularValue (K - 1) ≤
      (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 1) := by
    rw [populationGramMatrix_pw_eq_diagonal_mul P ξ_pw ξ_pc w hξ]
    exact congruence_min_singularValue_lower_bound hK hBpc hc.le hlo
  have hw_ne : ∀ k, w k ≠ 0 := fun k hw0 ↦ by
    have h0 := hlo k
    rw [hw0, abs_zero] at h0
    linarith
  have hM : 0 < M := lt_of_lt_of_le hc ((hlo ⟨0, hK⟩).trans (hhi ⟨0, hK⟩))
  have hinv_lo : ∀ k, M⁻¹ ≤ |(w k)⁻¹| := fun k ↦ by
    rw [abs_inv]
    exact (inv_le_inv₀ hM (abs_pos.mpr (hw_ne k))).mpr (hhi k)
  have hupper_aux : (M⁻¹) ^ 2 * (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 1) ≤
      (populationGramMatrix P ξ_pc X₀ V₀).singularValue (K - 1) := by
    rw [populationGramMatrix_pc_eq_inv_diagonal_mul P ξ_pw ξ_pc w hξ hw_ne]
    exact congruence_min_singularValue_lower_bound hK hBpw (inv_nonneg.mpr hM.le) hinv_lo
  have hupper : (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 1) ≤
      M ^ 2 * (populationGramMatrix P ξ_pc X₀ V₀).singularValue (K - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hupper_aux (sq_nonneg M)
    have hMsq : M ^ 2 * (M⁻¹) ^ 2 = 1 := by field_simp [hM.ne']
    rw [← mul_assoc, hMsq, one_mul] at hmul
    exact hmul
  exact ⟨hlower, hupper⟩

/-- Piecewise-constant Davis--Kahan eigenvector robustness: for a perturbed symmetric matrix `Bhat`
and rank-`(K - 1)` positive-semidefinite population Gram matrix `B_pw` (`2 ≤ K`),
`0 < B_pw.singularValue (K - 2)` and any unit bottom eigenvector `uhat` of `Bhat` aligns with a
unit bottom eigenvector `u` of `B_pw` up to a sign `s ∈ {±1}` controlled by
`2 * √2 * spectralNorm (Bhat - B_pw) / B_pw.singularValue (K - 2)`. -/
theorem davisKahan_piecewise_const_eigenvector_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {L N d K : ℕ} (hK : 2 ≤ K) (ξ_pw : Fin K → ℝ → ℝ)
    (X₀ V₀ : Ω → Fin L → Fin N → EuclideanSpace ℝ (Fin d))
    (hint : ∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ_pw (X₀ ω) (V₀ ω) k₁ k₂) P)
    (hrank : (populationGramMatrix P ξ_pw X₀ V₀).rank = K - 1)
    {Bhat : Matrix (Fin K) (Fin K) ℝ} (hBhat : Bhat.IsHermitian)
    {u uhat : EuclideanSpace ℝ (Fin K)} (hu : ‖u‖ = 1) (huhat : ‖uhat‖ = 1)
    (hBu : (populationGramMatrix P ξ_pw X₀ V₀).toEuclideanLin u =
      (populationGramMatrix_posSemidef P ξ_pw X₀ V₀ hint).isHermitian.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ • u)
    (hBhatu : Bhat.toEuclideanLin uhat =
      hBhat.eigenvalues₀
        ⟨K - 1, (Fintype.card_fin K).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ • uhat) :
    0 < (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 2) ∧
      ∃ s : ℝ, |s| = 1 ∧
        ‖s • uhat - u‖ ≤
          2 * Real.sqrt 2 *
            Matrix.spectralNorm (Bhat - populationGramMatrix P ξ_pw X₀ V₀) /
            (populationGramMatrix P ξ_pw X₀ V₀).singularValue (K - 2) := by
  have hBpw := populationGramMatrix_posSemidef P ξ_pw X₀ V₀ hint
  obtain ⟨hpos, hgap⟩ := smallestEigenvalue_gap_of_rank_eq_sub_one hK hBpw hrank
  exact ⟨hpos, davisKahan_minEigenvector_bound (by omega) hBpw.isHermitian hBhat hu huhat
    hBu hBhatu hpos hgap⟩

end PiecewiseCongruence

/-! ### 2. Multi-Basis Velocity Noise Pushforward and ARD Index Dimension -/

section MultiBasisVelocityNoise

/-- Combined velocity-noise perturbation identity: for true coefficients `c : Fin K → ℝ` and
combined kernel `φ := fun r ↦ ∑ k, c k * ξ k r`, additive velocity noise `ζ` shifts
`(regressionMatrix ... *ᵥ c) (0, 0, i, α)` by the linear pushforward of `ζ` under
`velocityNoiseLinearMap φ x`. -/
theorem regressionMatrix_mulVec_velocity_perturbation_eq {N d K : ℕ} (ξ : Fin K → ℝ → ℝ)
    (c : Fin K → ℝ) (x v ζ : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) (α : Fin d) :
    ((regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v + ζ) *ᵥ c) -
        (regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v) *ᵥ c))
          (0, 0, i, α) =
      ((velocityNoiseLinearMap (fun r ↦ ∑ k : Fin K, c k * ξ k r) x).toEuclideanLin
        (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) (i, α) := by
  rw [Pi.sub_apply, Matrix.mulVec, Matrix.mulVec]
  dsimp only [dotProduct]
  rw [← Finset.sum_sub_distrib]
  have hsum : ∑ k : Fin K,
      (regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v + ζ) (0, 0, i, α) k *
        c k -
      regressionMatrix (M := 1) (L := 1) ξ (fun _ _ ↦ x) (fun _ _ ↦ v) (0, 0, i, α) k * c k) =
      ∑ k : Fin K, c k *
        ((velocityNoiseLinearMap (ξ k) x).toEuclideanLin
          (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) (i, α) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_mul, regressionMatrix_velocity_perturbation_eq, mul_comm]
  rw [hsum]
  have hlin : ∀ (φ : ℝ → ℝ),
      ((velocityNoiseLinearMap φ x).toEuclideanLin
        (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) (i, α) =
      totalKernelWeight φ x i * (ζ i).ofLp α := fun φ ↦ by
    have hto : (velocityNoiseLinearMap φ x).toEuclideanLin
        (WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2) =
        WithLp.toLp 2 (velocityNoiseLinearMap φ x *ᵥ
          (fun p : Fin N × Fin d ↦ (ζ p.1).ofLp p.2)) := by simp
    rw [hto, PiLp.toLp_apply, velocityNoiseLinearMap_def, Matrix.mulVec_diagonal]
  simp_rw [hlin, totalKernelWeight_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact pushforward coordinate variance of the combined velocity-noise vector
`η = \tilde{ε} c` under `ζ ~ N(0, σ_v² I_{dN})`. -/
theorem variance_eval_combinedVelocityNoise {N d K : ℕ} (σv : ℝ) (ξ : Fin K → ℝ → ℝ)
    (c : Fin K → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (p : Fin N × Fin d) :
    Var[fun z : EuclideanSpace ℝ (Fin N × Fin d) ↦ z p;
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N × Fin d))
          (σv ^ 2 • (1 : Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ))).map
          (fun ζ ↦
            (velocityNoiseLinearMap (fun r ↦ ∑ k : Fin K, c k * ξ k r) x).toEuclideanLin ζ)] =
      σv ^ 2 * (∑ j : Fin N, ∑ k : Fin K, c k * ξ k ‖x j - x p.1‖) ^ 2 :=
  variance_eval_map_velocityNoise_multivariateGaussian σv _ x p

/-- Sum-of-squares multi-basis velocity-noise variance variant
$\sigma_v^2 \sum_{j=1}^N \sum_{k=1}^K c_k^2 \xi_k(\|x_j - x_i\|)^2$, omitting cross-neighbor
and cross-basis terms. -/
noncomputable def sourcePrintedCombinedVelocityNoiseVar {N d K : ℕ} (σv : ℝ)
    (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : ℝ :=
  σv ^ 2 * ∑ j : Fin N, ∑ k : Fin K, c k ^ 2 * (ξ k ‖x j - x i‖) ^ 2

lemma sourcePrintedCombinedVelocityNoiseVar_def {N d K : ℕ} (σv : ℝ)
    (ξ : Fin K → ℝ → ℝ) (c : Fin K → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    sourcePrintedCombinedVelocityNoiseVar σv ξ c x i =
      σv ^ 2 * ∑ j : Fin N, ∑ k : Fin K, c k ^ 2 * (ξ k ‖x j - x i‖) ^ 2 := by
  rfl

/-- Counterexample to the sum-of-squares multi-basis velocity-noise variance formula: for
`N = 1, d = 1, K = 2, σv = 1` and `ξ = ![fun _ ↦ 1, fun _ ↦ 1]`:
1. With `c = ![1, -1]` (destructive cancellation), the pushforward variance is `0`, while
   `sourcePrintedCombinedVelocityNoiseVar` is `2`.
2. With `c = ![1, 1]` (constructive interference), the pushforward variance is `4`, while
   `sourcePrintedCombinedVelocityNoiseVar` is `2`. -/
theorem erratum_eq_noise_multi_basis_disproof :
    let σv : ℝ := 1
    let ξ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 1]
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0]]
    let μ (c : Fin 2 → ℝ) :=
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) (σv ^ 2 • 1)).map
        (fun ζ ↦
          (velocityNoiseLinearMap (fun r ↦ ∑ k : Fin 2, c k * ξ k r) x).toEuclideanLin ζ)
    (Var[fun z ↦ z (0, 0); μ ![1, -1]] = 0 ∧
      sourcePrintedCombinedVelocityNoiseVar σv ξ ![1, -1] x 0 = 2 ∧
      Var[fun z ↦ z (0, 0); μ ![1, -1]] ≠
        sourcePrintedCombinedVelocityNoiseVar σv ξ ![1, -1] x 0) ∧
    (Var[fun z ↦ z (0, 0); μ ![1, 1]] = 4 ∧
      sourcePrintedCombinedVelocityNoiseVar σv ξ ![1, 1] x 0 = 2 ∧
      Var[fun z ↦ z (0, 0); μ ![1, 1]] ≠
        sourcePrintedCombinedVelocityNoiseVar σv ξ ![1, 1] x 0) := by
  dsimp only
  have h1 : Var[fun z : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ z (0, 0);
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) ((1 : ℝ) ^ 2 • 1)).map
        (fun ζ ↦ (velocityNoiseLinearMap (fun r ↦ ∑ k : Fin 2,
          (![1, -1] : Fin 2 → ℝ) k * (![fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → ℝ → ℝ) k r)
          ![WithLp.toLp 2 ![0]]).toEuclideanLin ζ)] = 0 := by
    rw [variance_eval_combinedVelocityNoise]; simp
  have h2 : sourcePrintedCombinedVelocityNoiseVar 1 (![fun _ ↦ (1 : ℝ), fun _ ↦ 1])
      ![1, -1] ![WithLp.toLp 2 ![0]] 0 = 2 := by
    simp [sourcePrintedCombinedVelocityNoiseVar_def]; norm_num
  have h3 : Var[fun z : EuclideanSpace ℝ (Fin 1 × Fin 1) ↦ z (0, 0);
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1 × Fin 1)) ((1 : ℝ) ^ 2 • 1)).map
        (fun ζ ↦ (velocityNoiseLinearMap (fun r ↦ ∑ k : Fin 2,
          (![1, 1] : Fin 2 → ℝ) k * (![fun _ ↦ (1 : ℝ), fun _ ↦ 1] : Fin 2 → ℝ → ℝ) k r)
          ![WithLp.toLp 2 ![0]]).toEuclideanLin ζ)] = 4 := by
    rw [variance_eval_combinedVelocityNoise]; simp; norm_num
  have h4 : sourcePrintedCombinedVelocityNoiseVar 1 (![fun _ ↦ (1 : ℝ), fun _ ↦ 1])
      ![1, 1] ![WithLp.toLp 2 ![0]] 0 = 2 := by
    simp [sourcePrintedCombinedVelocityNoiseVar_def]; norm_num
  refine ⟨⟨h1, h2, ?_⟩, ⟨h3, h4, ?_⟩⟩ <;> linarith

/-- Dimension mismatch between reduced parameters in `Fin (K - 1)` and ambient bases in
`Fin K`: for every `1 ≤ K`, the two finite index sets have unequal cardinalities and admit no
bijection. -/
theorem erratum_ard_prior_index_dim_disproof {K : ℕ} (hK : 1 ≤ K) :
    Fintype.card (Fin (K - 1)) ≠ Fintype.card (Fin K) ∧ IsEmpty (Fin (K - 1) ≃ Fin K) := by
  refine ⟨by simp only [Fintype.card_fin]; omega, ⟨fun e ↦ ?_⟩⟩
  have h := Fintype.card_congr e
  simp only [Fintype.card_fin] at h
  omega

end MultiBasisVelocityNoise

/-! ### 3. Initial Noise Variance Tuning, Half-Zero Pruning, and 2nd-Order Dimension -/

section AlgorithmOneAndSecondOrderDim

/-- Initial SBL noise variance choice $\sigma_{\mathrm{noise}}^2 = 0.01 \|\mathbf{b}\|_2^2$. -/
noncomputable def sblInitialNoiseVar {ι : Type*} [Fintype ι] (b : ι → ℝ) : ℝ :=
  (1 / 100 : ℝ) * ‖WithLp.toLp 2 b‖ ^ 2

lemma sblInitialNoiseVar_def {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    sblInitialNoiseVar b = (1 / 100 : ℝ) * ‖WithLp.toLp 2 b‖ ^ 2 := by
  rfl

lemma sblInitialNoiseVar_nonneg {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    0 ≤ sblInitialNoiseVar b := by
  rw [sblInitialNoiseVar_def]
  positivity

lemma sblInitialNoiseVar_pos_of_ne_zero {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : b ≠ 0) :
    0 < sblInitialNoiseVar b := by
  rw [sblInitialNoiseVar_def]
  have hnorm : ‖WithLp.toLp 2 b‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h ↦ hb ((WithLp.toLp_eq_zero 2).mp h)
  positivity

/-- Candidate-pruning predicate excluding column `k` of `A` when strictly more than half of its
rows vanish, i.e., `Fintype.card ι < 2 * |{r : ι | A r k = 0}|`. -/
def isHalfZeroColumnPruned {ι : Type*} [Fintype ι] {K : ℕ}
    (A : Matrix ι (Fin K) ℝ) (k : Fin K) : Prop :=
  Fintype.card ι <
    2 * (@Finset.filter ι (fun r : ι ↦ A r k = 0) (Classical.decPred _) Finset.univ).card

lemma isHalfZeroColumnPruned_def {ι : Type*} [Fintype ι] {K : ℕ}
    (A : Matrix ι (Fin K) ℝ) (k : Fin K) [DecidablePred (fun r : ι ↦ A r k = 0)] :
    isHalfZeroColumnPruned A k =
      (Fintype.card ι < 2 * (Finset.univ.filter fun r : ι ↦ A r k = 0).card) := by
  change (Fintype.card ι <
    2 * (@Finset.filter ι (fun r : ι ↦ A r k = 0) (Classical.decPred _) Finset.univ).card) = _
  rw [Finset.filter_congr_decidable]

@[simp, grind =]
lemma isHalfZeroColumnPruned_iff {ι : Type*} [Fintype ι] {K : ℕ}
    (A : Matrix ι (Fin K) ℝ) (k : Fin K) [DecidablePred (fun r : ι ↦ A r k = 0)] :
    isHalfZeroColumnPruned A k ↔
      Fintype.card ι < 2 * (Finset.univ.filter fun r : ι ↦ A r k = 0).card := by
  rw [isHalfZeroColumnPruned_def]

/-- Surviving half-zero pruning on a nonempty row index set (`0 < Fintype.card ι`) guarantees a
nonzero column `targetRhsVector A k ≠ 0` and strictly positive initial noise variance
`0 < sblInitialNoiseVar (targetRhsVector A k)`. -/
theorem sblInitialNoiseVar_pos_of_not_isHalfZeroColumnPruned {ι : Type*} [Fintype ι]
    {K : ℕ} (hcard : 0 < Fintype.card ι) (A : Matrix ι (Fin K) ℝ) (k : Fin K)
    (hkeep : ¬ isHalfZeroColumnPruned A k) :
    targetRhsVector A k ≠ 0 ∧ 0 < sblInitialNoiseVar (targetRhsVector A k) := by
  classical
  rw [isHalfZeroColumnPruned_iff] at hkeep
  have hb : targetRhsVector A k ≠ 0 := by
    intro hb0
    have hzero : ∀ r : ι, A r k = 0 := fun r ↦ by
      have hr := congrFun hb0 r
      rw [targetRhsVector_apply, Pi.zero_apply, neg_eq_zero] at hr
      exact hr
    have hfilt : (Finset.univ.filter fun r : ι ↦ A r k = 0) = Finset.univ :=
      Finset.filter_eq_self.mpr fun r _ ↦ hzero r
    rw [hfilt, Finset.card_univ] at hkeep
    omega
  exact ⟨hb, sblInitialNoiseVar_pos_of_ne_zero hb⟩

/-- Single-snapshot second-order regression row cardinality: `RowIdx 1 1 N d` has `d * N` rows,
strictly less than `2 * d * N` whenever `0 < d` and `0 < N`. -/
theorem erratum_eq_assemble_A_2nd_dim_disproof {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    Fintype.card (RowIdx 1 1 N d) = d * N ∧ Fintype.card (RowIdx 1 1 N d) ≠ 2 * d * N := by
  have hrow : RowIdx 1 1 N d ≃ Fin 1 × Fin 1 × Fin N × Fin d := Equiv.refl _
  rw [Fintype.card_congr hrow, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin, one_mul]
  rw [Nat.mul_comm N d, Nat.mul_assoc 2 d N]
  have hdn : 0 < d * N := Nat.mul_pos hd hN
  exact ⟨rfl, by omega⟩

end AlgorithmOneAndSecondOrderDim

/-! ### 4. Empirical Measures, Kernel Normalization, Partitions, and Concrete Kernels -/

section NumericalExperiments

/-- Empirical mean velocity vector $\bar{v} = \frac{1}{NML} \sum_{m,l,i} v_i^{(m)}(t_l)$. -/
noncomputable def empiricalMeanVelocity {M L N d : ℕ}
    (v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((N * M * L : ℝ))⁻¹ • ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, v m l i

lemma empiricalMeanVelocity_def {M L N d : ℕ}
    (v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMeanVelocity v =
      ((N * M * L : ℝ))⁻¹ • ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, v m l i := by
  rfl

lemma empiricalMeanVelocity_smul {M L N d : ℕ} (a : ℝ)
    (v : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalMeanVelocity (a • v) = a • empiricalMeanVelocity v := by
  rw [empiricalMeanVelocity_def, empiricalMeanVelocity_def]
  simp only [Pi.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

/-- On constant velocity fields (`0 < M`, `0 < L`, `0 < N`), `empiricalMeanVelocity` equals `v₀`.
-/
theorem empiricalMeanVelocity_const {M L N d : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    empiricalMeanVelocity (fun (_ : Fin M) (_ : Fin L) (_ : Fin N) ↦ v₀) = v₀ := by
  rw [empiricalMeanVelocity_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ (M * (L * N)) v₀, smul_smul]
  push_cast
  have hne : (N : ℝ) * (M : ℝ) * (L : ℝ) ≠ 0 := by positivity
  rw [show ((N : ℝ) * (M : ℝ) * (L : ℝ))⁻¹ * ((M : ℝ) * ((L : ℝ) * (N : ℝ))) = 1 by
    field_simp [hne], one_smul]

/-- Empirical pairwise-distance measure
$\rho_r^{\mathcal{D}_{M,L}} = \frac{1}{M L N (N - 1)} \sum_{m,l,i} \sum_{j \neq i}
  \delta_{\|x_j^{(m)}(t_l) - x_i^{(m)}(t_l)\|}$. -/
noncomputable def empiricalPairwiseDistanceMeasure {M L N d : ℕ}
    (x : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  (((M * L * (N * (N - 1)) : ℕ) : ℝ≥0∞))⁻¹ •
    ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
      Measure.dirac ‖x m l j - x m l i‖

lemma empiricalPairwiseDistanceMeasure_def {M L N d : ℕ}
    (x : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    empiricalPairwiseDistanceMeasure x =
      (((M * L * (N * (N - 1)) : ℕ) : ℝ≥0∞))⁻¹ •
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
          Measure.dirac ‖x m l j - x m l i‖ := by
  rfl

@[simp, grind =]
lemma empiricalPairwiseDistanceMeasure_apply {M L N d : ℕ}
    (x : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) :
    empiricalPairwiseDistanceMeasure x s =
      (((M * L * (N * (N - 1)) : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
          Measure.dirac ‖x m l j - x m l i‖ s := by
  simp [empiricalPairwiseDistanceMeasure_def]

private lemma card_filter_ne_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter fun j : Fin N ↦ j ≠ i).card = N - 1 := by
  have himg : Finset.univ.filter (fun j : Fin N ↦ j ≠ i) = Finset.univ.erase i := by
    ext j; simp [and_comm]
  rw [himg, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Whenever `0 < M`, `0 < L`, and `2 ≤ N`, `empiricalPairwiseDistanceMeasure x` is a probability
measure on `ℝ`. -/
theorem empiricalPairwiseDistanceMeasure_isProbabilityMeasure {M L N d : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hN : 2 ≤ N)
    (x : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (empiricalPairwiseDistanceMeasure x) := by
  refine ⟨?_⟩
  rw [empiricalPairwiseDistanceMeasure_apply]
  simp only [measure_univ, Finset.sum_const, card_filter_ne_fin,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcast : ((M : ℝ≥0∞) * ((L : ℝ≥0∞) * ((N : ℝ≥0∞) * ((N - 1 : ℕ) : ℝ≥0∞)))) =
      ((M * L * (N * (N - 1)) : ℕ) : ℝ≥0∞) := by push_cast; ring
  have hne0 : (M * L * (N * (N - 1)) : ℕ) ≠ 0 := by
    refine Nat.mul_ne_zero (Nat.mul_ne_zero hM.ne' hL.ne') (Nat.mul_ne_zero (by omega) (by omega))
  rw [hcast]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hne0) (ENNReal.natCast_ne_top _)

/-- Exact integration identity for `MotschTadmor.empiricalPairwiseDistanceMeasure x`. -/
theorem integral_empiricalPairwiseDistanceMeasure {M L N d : ℕ} (hN : 1 ≤ N)
    (x : Fin M → Fin L → Fin N → EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) :
    ∫ r, f r ∂empiricalPairwiseDistanceMeasure x =
      ((M * L * (N * (N - 1)) : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
          f ‖x m l j - x m l i‖ := by
  rw [empiricalPairwiseDistanceMeasure_def, integral_smul_measure]
  have hfin : ∀ (p : Fin M × Fin L × Fin N × Fin N),
      Integrable f (Measure.dirac ‖x p.1 p.2.1 p.2.2.2 - x p.1 p.2.1 p.2.2.1‖) := fun _ ↦
    integrable_dirac (by simp)
  have hsum :
      ∫ r, f r ∂(∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
          Measure.dirac ‖x m l j - x m l i‖) =
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : Fin N, ∑ j : Fin N with j ≠ i,
          f ‖x m l j - x m l i‖ := by
    rw [integral_finsetSum_measure (fun m _ ↦ integrable_finsetSum_measure.mpr fun l _ ↦
      integrable_finsetSum_measure.mpr fun i _ ↦ integrable_finsetSum_measure.mpr fun j _ ↦
        hfin (m, l, i, j))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum_measure (fun l _ ↦ integrable_finsetSum_measure.mpr fun i _ ↦
      integrable_finsetSum_measure.mpr fun j _ ↦ hfin (m, l, i, j))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum_measure (fun i _ ↦ integrable_finsetSum_measure.mpr fun j _ ↦
      hfin (m, l, i, j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum_measure (fun j _ ↦ hfin (m, l, i, j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact integral_dirac f _
  rw [hsum, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  push_cast
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1]

/-- Weighted $L^1$ norm $\int |\phi(r)| \, d\rho(r)$ with respect to `ρ : Measure ℝ`. -/
noncomputable def kernelL1Norm (ρ : Measure ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ r, |φ r| ∂ρ

lemma kernelL1Norm_def (ρ : Measure ℝ) (φ : ℝ → ℝ) :
    kernelL1Norm ρ φ = ∫ r, |φ r| ∂ρ := by
  rfl

lemma kernelL1Norm_nonneg (ρ : Measure ℝ) (φ : ℝ → ℝ) : 0 ≤ kernelL1Norm ρ φ :=
  integral_nonneg fun _ ↦ abs_nonneg _

lemma kernelL1Norm_smul (ρ : Measure ℝ) (a : ℝ) (φ : ℝ → ℝ) :
    kernelL1Norm ρ (a • φ) = |a| * kernelL1Norm ρ φ := by
  rw [kernelL1Norm_def, kernelL1Norm_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp [abs_mul]

/-- Relative weighted rescaling factor
$\frac{\int |\phi_{\mathrm{true}}|\, d\rho}{\int |\hat{\phi}|\, d\rho}$. -/
noncomputable def kernelL1RescaleFactor (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ) : ℝ :=
  kernelL1Norm ρ φTrue / kernelL1Norm ρ φHat

lemma kernelL1RescaleFactor_def (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ) :
    kernelL1RescaleFactor ρ φTrue φHat = kernelL1Norm ρ φTrue / kernelL1Norm ρ φHat := by
  rfl

/-- Normalized kernel estimate
$\frac{\int |\phi_{\mathrm{true}}|\, d\rho}{\int |\hat{\phi}|\, d\rho} \, \hat{\phi}(r)$. -/
noncomputable def normalizedKernelEstimate (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ) (r : ℝ) : ℝ :=
  kernelL1RescaleFactor ρ φTrue φHat * φHat r

lemma normalizedKernelEstimate_def (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ) (r : ℝ) :
    normalizedKernelEstimate ρ φTrue φHat r =
      kernelL1RescaleFactor ρ φTrue φHat * φHat r := by
  rfl

/-- Scale invariance of `MotschTadmor.normalizedKernelEstimate` under positive scaling `a > 0`. -/
theorem normalizedKernelEstimate_smul_right (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ)
    {a : ℝ} (ha : 0 < a) (r : ℝ) :
    normalizedKernelEstimate ρ φTrue (a • φHat) r =
      normalizedKernelEstimate ρ φTrue φHat r := by
  rw [normalizedKernelEstimate_def, normalizedKernelEstimate_def, kernelL1RescaleFactor_def,
    kernelL1RescaleFactor_def, kernelL1Norm_smul, abs_of_pos ha, Pi.smul_apply, smul_eq_mul]
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp [ha_ne]

/-- Exact kernel recovery after weighted normalization when `φHat = a • φTrue` for `a > 0` and
`0 < kernelL1Norm ρ φTrue`. -/
theorem normalizedKernelEstimate_eq_of_smul (ρ : Measure ℝ) (φTrue : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hnorm : 0 < kernelL1Norm ρ φTrue) (r : ℝ) :
    normalizedKernelEstimate ρ φTrue (a • φTrue) r = φTrue r := by
  rw [normalizedKernelEstimate_smul_right ρ φTrue φTrue ha r, normalizedKernelEstimate_def,
    kernelL1RescaleFactor_def, div_self hnorm.ne', one_mul]

/-- Weighted norm preservation: `kernelL1Norm ρ (normalizedKernelEstimate ρ φTrue φHat) =
kernelL1Norm ρ φTrue` whenever `0 < kernelL1Norm ρ φHat`. -/
theorem kernelL1Norm_normalizedKernelEstimate (ρ : Measure ℝ) (φTrue φHat : ℝ → ℝ)
    (hpos : 0 < kernelL1Norm ρ φHat) :
    kernelL1Norm ρ (normalizedKernelEstimate ρ φTrue φHat) = kernelL1Norm ρ φTrue := by
  have hfac : 0 ≤ kernelL1RescaleFactor ρ φTrue φHat :=
    div_nonneg (kernelL1Norm_nonneg ρ φTrue) (kernelL1Norm_nonneg ρ φHat)
  change kernelL1Norm ρ (kernelL1RescaleFactor ρ φTrue φHat • φHat) = _
  rw [kernelL1Norm_smul, abs_of_nonneg hfac, kernelL1RescaleFactor_def,
    div_mul_cancel₀ _ hpos.ne']

/-- Piecewise-constant opinion-dynamics kernel equal to `1` on `[0, 1/2)`, `1 / 10` on
`[1/2, 1)`, and `0` elsewhere. -/
noncomputable def opinionDynamicsKernel (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r < 1 / 2 then 1 else if 1 / 2 ≤ r ∧ r < 1 then 1 / 10 else 0

lemma opinionDynamicsKernel_def (r : ℝ) :
    opinionDynamicsKernel r =
      if 0 ≤ r ∧ r < 1 / 2 then 1 else if 1 / 2 ≤ r ∧ r < 1 then 1 / 10 else 0 := by
  rfl

/-- Opinion-dynamics basis coefficients: `1` for `k < 5`, `1 / 10` for `5 ≤ k < 10`, and `0` for
`10 ≤ k < 100`. -/
noncomputable def opinionDynamicsCoeffs (k : Fin 100) : ℝ :=
  if k.1 < 5 then 1 else if k.1 < 10 then 1 / 10 else 0

lemma opinionDynamicsCoeffs_def (k : Fin 100) :
    opinionDynamicsCoeffs k = if k.1 < 5 then 1 else if k.1 < 10 then 1 / 10 else 0 := by
  rfl

/-- Half-open piecewise-constant basis function $\chi_{[R k / K, R (k+1) / K)}(r)$ on `Fin K`. -/
noncomputable def piecewiseConstBasisHalfOpen (K : ℕ) (R : ℝ) (k : Fin K) (r : ℝ) : ℝ :=
  if (k.1 : ℝ) * R / K ≤ r ∧ r < ((k.1 + 1 : ℕ) : ℝ) * R / K then 1 else 0

lemma piecewiseConstBasisHalfOpen_def (K : ℕ) (R : ℝ) (k : Fin K) (r : ℝ) :
    piecewiseConstBasisHalfOpen K R k r =
      if (k.1 : ℝ) * R / K ≤ r ∧ r < ((k.1 + 1 : ℕ) : ℝ) * R / K then 1 else 0 := by
  rfl

/-- Closed-interval piecewise-constant basis function $\chi_{[R k / K, R (k+1) / K]}(r)$ on
`Fin K`, double-counting interior breakpoints. -/
noncomputable def piecewiseConstBasisClosed (K : ℕ) (R : ℝ) (k : Fin K) (r : ℝ) : ℝ :=
  if (k.1 : ℝ) * R / K ≤ r ∧ r ≤ ((k.1 + 1 : ℕ) : ℝ) * R / K then 1 else 0

lemma piecewiseConstBasisClosed_def (K : ℕ) (R : ℝ) (k : Fin K) (r : ℝ) :
    piecewiseConstBasisClosed K R k r =
      if (k.1 : ℝ) * R / K ≤ r ∧ r ≤ ((k.1 + 1 : ℕ) : ℝ) * R / K then 1 else 0 := by
  rfl

/-- Mutual disjointness of `MotschTadmor.piecewiseConstBasisHalfOpen` across distinct `k₁ ≠ k₂`
when `0 ≤ R`. -/
theorem piecewiseConstBasisHalfOpen_disjoint {K : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) (r : ℝ)
    (h1 : piecewiseConstBasisHalfOpen K R k₁ r ≠ 0) :
    piecewiseConstBasisHalfOpen K R k₂ r = 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le K) with rfl | hK
  · exact Fin.elim0 k₁
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [piecewiseConstBasisHalfOpen_def] at h1 ⊢
  have hmem₁ : (k₁.1 : ℝ) * R / K ≤ r ∧ r < ((k₁.1 + 1 : ℕ) : ℝ) * R / K := by
    split_ifs at h1 with hmem
    · exact hmem
    · exact False.elim (h1 rfl)
  split_ifs with hmem₂
  · exfalso
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hk1 : ((k₁.1 + 1 : ℕ) : ℝ) ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have hbd : ((k₁.1 + 1 : ℕ) : ℝ) * R / K ≤ (k₂.1 : ℝ) * R / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hR) hKpos.le
      linarith [hmem₁.2, hmem₂.1]
    · have hk2 : ((k₂.1 + 1 : ℕ) : ℝ) ≤ (k₁.1 : ℝ) := by exact_mod_cast hlt
      have hbd : ((k₂.1 + 1 : ℕ) : ℝ) * R / K ≤ (k₁.1 : ℝ) * R / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk2 hR) hKpos.le
      linarith [hmem₁.1, hmem₂.2]
  · rfl

private lemma sum_piecewiseConstBasisHalfOpen_100 {a b : ℕ} (hb : b ≤ 100)
    (r : ℝ) (hr_lo : (a : ℝ) / 10 ≤ r) (hr_hi : r < (b : ℝ) / 10) :
    ∃ k : Fin 100, a ≤ k.1 ∧ k.1 < b ∧
      piecewiseConstBasisHalfOpen 100 10 k r = 1 ∧
      ∀ k' : Fin 100, k' ≠ k → piecewiseConstBasisHalfOpen 100 10 k' r = 0 := by
  have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have h10_lo : (a : ℝ) ≤ 10 * r := by linarith
  have h10_hi : 10 * r < (b : ℝ) := by linarith
  have hfl_ge : a ≤ Nat.floor (10 * r) := Nat.le_floor (by simpa using h10_lo)
  have hfl_lt : Nat.floor (10 * r) < b := by
    rw [Nat.floor_lt (by linarith)]
    exact h10_hi
  let k : Fin 100 := ⟨Nat.floor (10 * r), lt_of_lt_of_le hfl_lt hb⟩
  have hk_bounds := Nat.floor_le (by linarith : 0 ≤ 10 * r)
  have hk_succ := Nat.lt_floor_add_one (10 * r)
  have hk_val : piecewiseConstBasisHalfOpen 100 10 k r = 1 := by
    rw [piecewiseConstBasisHalfOpen_def]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      refine ⟨?_, ?_⟩
      · calc (k.1 : ℝ) * 10 / 100 = (Nat.floor (10 * r) : ℝ) / 10 := by dsimp [k]; ring
          _ ≤ r := by linarith
      · calc r < ((Nat.floor (10 * r) : ℝ) + 1) / 10 := by linarith
          _ = ((k.1 + 1 : ℕ) : ℝ) * 10 / 100 := by push_cast [k]; ring
  exact ⟨k, hfl_ge, hfl_lt, hk_val, fun k' hk' ↦
    piecewiseConstBasisHalfOpen_disjoint (by norm_num) hk'.symm r (by rw [hk_val]; norm_num)⟩

/-- Exact representation of `MotschTadmor.opinionDynamicsKernel` using the half-open basis
`MotschTadmor.piecewiseConstBasisHalfOpen 100 10`. -/
theorem opinionDynamicsKernel_eq_sum_halfOpen (r : ℝ) :
    opinionDynamicsKernel r =
      ∑ k : Fin 100, opinionDynamicsCoeffs k * piecewiseConstBasisHalfOpen 100 10 k r := by
  rw [opinionDynamicsKernel_def]
  split_ifs with h01 h12
  · obtain ⟨k, _, hlt, hk1, hk_other⟩ :=
      sum_piecewiseConstBasisHalfOpen_100 (a := 0) (b := 5) (by norm_num) r
        (by linarith [h01.1]) (by linarith [h01.2])
    rw [Finset.sum_eq_single k
      (fun k' _ hk' ↦ by rw [hk_other k' hk', mul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp [opinionDynamicsCoeffs_def, hlt, hk1]
  · obtain ⟨k, hge, hlt, hk1, hk_other⟩ :=
      sum_piecewiseConstBasisHalfOpen_100 (a := 5) (b := 10) (by norm_num) r
        (by linarith [h12.1]) (by linarith [h12.2])
    have hnot : ¬ k.1 < 5 := by omega
    rw [Finset.sum_eq_single k
      (fun k' _ hk' ↦ by rw [hk_other k' hk', mul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp [opinionDynamicsCoeffs_def, hnot, hlt, hk1]
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk10 : k.1 < 10
    · suffices hbasis : piecewiseConstBasisHalfOpen 100 10 k r = 0 by rw [hbasis, mul_zero]
      rw [piecewiseConstBasisHalfOpen_def]
      split_ifs with h
      · exfalso
        have ⟨hlo, hhi⟩ := h
        have hge0 : 0 ≤ r := le_trans (by positivity) hlo
        have hk_le : ((k.1 + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hk10
        have hlt1 : r < 1 := lt_of_lt_of_le hhi (by
          calc ((k.1 + 1 : ℕ) : ℝ) * 10 / 100 ≤ 10 * 10 / 100 := by gcongr
            _ = 1 := by norm_num)
        rcases lt_or_ge r (1 / 2) with hlt | hge_half
        · exact h01 ⟨hge0, hlt⟩
        · exact h12 ⟨hge_half, hlt1⟩
      · rfl
    · have hnot5 : ¬ k.1 < 5 := by omega
      simp [opinionDynamicsCoeffs_def, hnot5, hk10]

private lemma sum_fin100_eq_pair {a b : Fin 100} (hne : a ≠ b) (f : Fin 100 → ℝ)
    (hzero : ∀ k : Fin 100, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin 100, f k = f a + f b := by
  have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f hbmem]
  have h0 : ∑ k ∈ (Finset.univ.erase a).erase b, f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      hzero k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  rw [h0, add_zero]

private lemma piecewiseConstBasisClosed_eq_zero_of_out {k : Fin 100} {r : ℝ}
    (hr : r < (k.1 : ℝ) / 10 ∨ ((k.1 : ℝ) + 1) / 10 < r) :
    piecewiseConstBasisClosed 100 10 k r = 0 := by
  rw [piecewiseConstBasisClosed_def]
  split_ifs with h
  · exfalso
    have ⟨hlo, hhi⟩ := h
    have h1 : (k.1 : ℝ) * 10 / 100 = (k.1 : ℝ) / 10 := by ring
    have h2 : ((k.1 + 1 : ℕ) : ℝ) * 10 / 100 = ((k.1 : ℝ) + 1) / 10 := by push_cast; ring
    rcases hr with hlt | hlt <;> linarith
  · rfl

/-- Closed-interval partition counterexample: using `MotschTadmor.piecewiseConstBasisClosed 100 10`
double-counts interior breakpoints:
1. At `r = 1 / 10`, `∑ k : Fin 100, piecewiseConstBasisClosed 100 10 k (1 / 10) = 2 ≠ 1`.
2. At `r = 1 / 2`, the closed-interval linear combination evaluates to `11 / 10` rather than
   `opinionDynamicsKernel (1 / 2) = 1 / 10`. -/
theorem erratum_piecewise_const_closed_interval_disproof :
    (∑ k : Fin 100, piecewiseConstBasisClosed 100 10 k (1 / 10) = 2 ∧
      (∑ k : Fin 100, piecewiseConstBasisClosed 100 10 k (1 / 10)) ≠ 1) ∧
    (∑ k : Fin 100, opinionDynamicsCoeffs k * piecewiseConstBasisClosed 100 10 k (1 / 2) =
        11 / 10 ∧
      opinionDynamicsKernel (1 / 2) = 1 / 10 ∧
      ∑ k : Fin 100, opinionDynamicsCoeffs k * piecewiseConstBasisClosed 100 10 k (1 / 2) ≠
        opinionDynamicsKernel (1 / 2)) := by
  have hsum_01 : ∑ k : Fin 100, piecewiseConstBasisClosed 100 10 k (1 / 10) = 2 := by
    rw [sum_fin100_eq_pair (by decide : (0 : Fin 100) ≠ 1) _ fun k hk0 hk1 ↦ by
      refine piecewiseConstBasisClosed_eq_zero_of_out ?_
      have hge : 2 ≤ k.1 := by
        have := Fin.val_ne_of_ne hk0; have := Fin.val_ne_of_ne hk1; omega
      have hge_r : (2 : ℝ) ≤ k.1 := by exact_mod_cast hge
      left; linarith]
    simp [piecewiseConstBasisClosed_def]; norm_num
  have hsum_half :
      ∑ k : Fin 100, opinionDynamicsCoeffs k * piecewiseConstBasisClosed 100 10 k (1 / 2) =
        11 / 10 := by
    rw [sum_fin100_eq_pair (by decide : (4 : Fin 100) ≠ 5) _ fun k hk4 hk5 ↦ by
      suffices hb : piecewiseConstBasisClosed 100 10 k (1 / 2) = 0 by rw [hb, mul_zero]
      refine piecewiseConstBasisClosed_eq_zero_of_out ?_
      have hsplit : k.1 ≤ 3 ∨ 6 ≤ k.1 := by
        have := Fin.val_ne_of_ne hk4; have := Fin.val_ne_of_ne hk5; omega
      rcases hsplit with hle | hge
      · have hle_r : (k.1 : ℝ) ≤ 3 := by exact_mod_cast hle
        right; linarith
      · have hge_r : (6 : ℝ) ≤ k.1 := by exact_mod_cast hge
        left; linarith]
    simp [opinionDynamicsCoeffs_def, piecewiseConstBasisClosed_def]; norm_num
  have hker_half : opinionDynamicsKernel (1 / 2) = 1 / 10 := by
    simp [opinionDynamicsKernel_def]; norm_num
  refine ⟨⟨hsum_01, by rw [hsum_01]; norm_num⟩,
    ⟨hsum_half, hker_half, by rw [hsum_half, hker_half]; norm_num⟩⟩

/-- Learning-domain endpoint mismatch: for `K = 100` and interval scale `R = 10`, the right
endpoint is `10 ∉ Set.Icc (0 : ℝ) 5`, and the last basis interval `[9.9, 10)` lies outside
`Set.Icc (0 : ℝ) 5`. -/
theorem erratum_ck_table_domain_mismatch :
    let kLast : Fin 100 := ⟨99, by decide⟩
    (((kLast.1 + 1 : ℕ) : ℝ) * 10 / 100 = 10 ∧
      ((kLast.1 + 1 : ℕ) : ℝ) * 10 / 100 ∉ Set.Icc (0 : ℝ) 5) ∧
    (piecewiseConstBasisHalfOpen 100 10 kLast (199 / 20) = 1 ∧
      (199 / 20 : ℝ) ∉ Set.Icc (0 : ℝ) 5) := by
  dsimp only [Set.mem_Icc]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  rw [piecewiseConstBasisHalfOpen_def]
  split_ifs with h
  · rfl
  · exfalso; apply h; norm_num

/-- Cut-off Cucker--Smale interaction kernel $\phi(r) = \chi_{[0, 0.5]}(r)$. -/
noncomputable def cuckerSmaleCutoffKernel (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 1 / 2 then 1 else 0

lemma cuckerSmaleCutoffKernel_def (r : ℝ) :
    cuckerSmaleCutoffKernel r = if 0 ≤ r ∧ r ≤ 1 / 2 then 1 else 0 := by
  rfl

lemma cuckerSmaleCutoffKernel_nonneg (r : ℝ) : 0 ≤ cuckerSmaleCutoffKernel r := by
  rw [cuckerSmaleCutoffKernel_def]; split_ifs <;> positivity

/-- Exact support characterization `cuckerSmaleCutoffKernel r = 1 ↔ 0 ≤ r ∧ r ≤ 1 / 2`. -/
theorem cuckerSmaleCutoffKernel_eq_one_iff (r : ℝ) :
    cuckerSmaleCutoffKernel r = 1 ↔ 0 ≤ r ∧ r ≤ 1 / 2 := by
  rw [cuckerSmaleCutoffKernel_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- Exact zero-locus characterization `cuckerSmaleCutoffKernel r = 0 ↔ r < 0 ∨ 1 / 2 < r`. -/
theorem cuckerSmaleCutoffKernel_eq_zero_iff (r : ℝ) :
    cuckerSmaleCutoffKernel r = 0 ↔ r < 0 ∨ 1 / 2 < r := by
  rw [cuckerSmaleCutoffKernel_def]; split_ifs with h
  · constructor
    · intro h1; norm_num at h1
    · rintro (hr | hr) <;> linarith
  · push Not at h
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases lt_or_ge r 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h h0)

/-- Rapid-decay Cucker--Smale interaction kernel $\phi(r) = (1 + r^2)^{-1/4}$. -/
noncomputable def cuckerSmaleRapidDecayKernel (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(1 / 4 : ℝ))

lemma cuckerSmaleRapidDecayKernel_def (r : ℝ) :
    cuckerSmaleRapidDecayKernel r = (1 + r ^ 2) ^ (-(1 / 4 : ℝ)) := by
  rfl

lemma cuckerSmaleRapidDecayKernel_pos (r : ℝ) : 0 < cuckerSmaleRapidDecayKernel r := by
  rw [cuckerSmaleRapidDecayKernel_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Global upper bound `cuckerSmaleRapidDecayKernel r ≤ 1`. -/
theorem cuckerSmaleRapidDecayKernel_le_one (r : ℝ) : cuckerSmaleRapidDecayKernel r ≤ 1 := by
  rw [cuckerSmaleRapidDecayKernel_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg r]) (by norm_num)

/-- `cuckerSmaleRapidDecayKernel` is strictly decreasing on `[0, ∞)`. -/
theorem cuckerSmaleRapidDecayKernel_strictAntiOn :
    StrictAntiOn cuckerSmaleRapidDecayKernel (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [cuckerSmaleRapidDecayKernel_def, cuckerSmaleRapidDecayKernel_def]
  refine Real.rpow_lt_rpow_of_neg (by positivity) ?_ (by norm_num)
  have hr₁_nn : 0 ≤ r₁ := hr₁
  nlinarith

/-- Decay at infinity: `cuckerSmaleRapidDecayKernel r → 0` as `r → ∞`. -/
theorem cuckerSmaleRapidDecayKernel_tendsto_zero :
    Tendsto cuckerSmaleRapidDecayKernel atTop (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ ↦ 1 + r ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hpow

end NumericalExperiments

/-! ### 5. Non-Dirac Infinite-Product Joint Non-Vacuity Witness -/

section NonDiracJointWitness

private noncomputable def e1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]

private lemma e1_sub (a b : ℝ) : e1 a - e1 b = e1 (a - b) := by
  ext k; fin_cases k; simp [e1]

private lemma e1_smul (c a : ℝ) : c • e1 a = e1 (c * a) := by
  ext k; fin_cases k; simp [e1]

private lemma e1_add (a b : ℝ) : e1 a + e1 b = e1 (a + b) := by
  ext k; fin_cases k; simp [e1]

private lemma norm_e1 (a : ℝ) : ‖e1 a‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e1, Real.sqrt_sq_eq_abs]

private lemma hasDerivAt_e1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ e1 (f s)) (e1 f') t := by
  simpa [e1_smul, mul_one] using hf.smul_const (e1 1)

private noncomputable def bwHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def bwMu0 : Measure (Fin 2) :=
  ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 bwHalf

private noncomputable def bwP : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ bwMu0)

private instance : IsProbabilityMeasure bwMu0 := by
  dsimp [bwMu0]; infer_instance

private instance : IsProbabilityMeasure bwP := by
  dsimp [bwP]; infer_instance

private noncomputable def bwScale : Fin 2 → ℝ := ![1, 2]

private noncomputable def bwXTraj (m : ℕ) (ω : ℕ → Fin 2) (t : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![-(bwScale (ω m) * Real.exp (-t))],
    WithLp.toLp 2 ![bwScale (ω m) * Real.exp (-t)]]

private noncomputable def bwVTraj (m : ℕ) (ω : ℕ → Fin 2) (t : ℝ) :
    Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![bwScale (ω m) * Real.exp (-t)],
    WithLp.toLp 2 ![-(bwScale (ω m) * Real.exp (-t))]]

private noncomputable def bwGramVal (z : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, if z = 0 then (4 : ℝ) else 64]

private lemma bwP_not_dirac : ¬ ∃ ω₀ : ℕ → Fin 2, bwP = Measure.dirac ω₀ := by
  rintro ⟨ω₀, hω₀⟩
  have hmap : Measure.map (fun ω : ℕ → Fin 2 ↦ ω 0) bwP = bwMu0 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ bwMu0) 0
  have hdir : Measure.map (fun ω : ℕ → Fin 2 ↦ ω 0) bwP = Measure.dirac (ω₀ 0) := by
    rw [hω₀, Measure.map_dirac' (measurable_pi_apply 0)]
  have heval := congrArg (fun ν : Measure (Fin 2) ↦ ν.real ({ω₀ 0} : Set (Fin 2)))
    (hmap.symm.trans hdir)
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hhalf : bwMu0.real ({ω₀ 0} : Set (Fin 2)) = 1 / 2 := by
    dsimp [bwMu0]
    rcases h01 (ω₀ 0) with hz | hz
    · rw [hz]; simp [bwHalf]
    · rw [hz, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
        (x := (0 : Fin 2)) (y := (1 : Fin 2)) bwHalf
        (MeasurableSet.singleton (1 : Fin 2)) (by decide) rfl]
      norm_num [bwHalf]
  rw [hhalf, show (Measure.dirac (ω₀ 0)).real ({ω₀ 0} : Set (Fin 2)) = 1 by
    simp [Measure.real]] at heval
  norm_num at heval

private lemma bwXTraj_isSolution (m : ℕ) (ω : ℕ → Fin 2) :
    IsFirstOrderMotschTadmorSolution
      (fun r ↦ ∑ k : Fin 2, (![1, 0] : Fin 2 → ℝ) k * (![fun _ ↦ (1 : ℝ), fun r ↦ r] k r))
      (bwXTraj m ω) (bwVTraj m ω) Set.univ := by
  have hphi : ∀ r : ℝ, (∑ k : Fin 2, (![1, 0] : Fin 2 → ℝ) k *
      (![fun _ ↦ (1 : ℝ), fun r ↦ r] : Fin 2 → ℝ → ℝ) k r) = 1 := fun r ↦ by simp
  rw [isFirstOrderMotschTadmorSolution_iff]
  intro t _
  simp_rw [hphi]
  have hx_eq : ∀ s : ℝ, bwXTraj m ω s =
      ![e1 (-(bwScale (ω m) * Real.exp (-s))), e1 (bwScale (ω m) * Real.exp (-s))] :=
    fun _ ↦ rfl
  have hv_eq : ∀ s : ℝ, bwVTraj m ω s =
      ![e1 (bwScale (ω m) * Real.exp (-s)), e1 (-(bwScale (ω m) * Real.exp (-s)))] :=
    fun _ ↦ rfl
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [mul_neg_one] using (hasDerivAt_id t).neg.exp
  have hder₀ : HasDerivAt (fun s ↦ -(bwScale (ω m) * Real.exp (-s)))
      (bwScale (ω m) * Real.exp (-t)) t := by
    simpa only [neg_mul, mul_neg, neg_neg] using h1.const_mul (-bwScale (ω m))
  have hder₁ : HasDerivAt (fun s ↦ bwScale (ω m) * Real.exp (-s))
      (-(bwScale (ω m) * Real.exp (-t))) t := by
    simpa only [mul_neg] using h1.const_mul (bwScale (ω m))
  rw [Fin.forall_fin_two]
  have hw : ∀ i, totalKernelWeight (fun _ ↦ 1) (bwXTraj m ω t) i = 2 := fun i ↦ by
    norm_num [totalKernelWeight_apply]
  refine ⟨⟨by rw [hw]; norm_num, ?_, ?_⟩, ⟨by rw [hw]; norm_num, ?_, ?_⟩⟩
  · simpa [hx_eq, hv_eq] using hasDerivAt_e1 hder₀
  · simp only [hv_eq, motschTadmorRhs_apply, asymmetricInfluence_apply, totalKernelWeight_apply,
      Fin.sum_univ_two, hx_eq, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add]
    congr 1; ring
  · simpa [hx_eq, hv_eq] using hasDerivAt_e1 hder₁
  · simp only [hv_eq, motschTadmorRhs_apply, asymmetricInfluence_apply, totalKernelWeight_apply,
      Fin.sum_univ_two, hx_eq, Matrix.cons_val_zero, Matrix.cons_val_one, e1_sub, e1_smul, e1_add]
    congr 1; ring

private lemma bwSingleTrial_eq (m : ℕ) (ω : ℕ → Fin 2) :
    singleTrialGramMatrix ![fun _ ↦ 1, fun r ↦ r]
        (fun _ : Fin 1 ↦ bwXTraj m ω 0) (fun _ : Fin 1 ↦ bwVTraj m ω 0) =
      bwGramVal (ω m) := by
  have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
  have hX_e1 : (fun _ : Fin 1 ↦ bwXTraj m ω 0) =
      fun _ ↦ ![e1 (-bwScale (ω m)), e1 (bwScale (ω m))] := by
    ext l j α; fin_cases j <;> simp [bwXTraj, e1]
  have hV_e1 : (fun _ : Fin 1 ↦ bwVTraj m ω 0) =
      fun _ ↦ ![e1 (bwScale (ω m)), e1 (-bwScale (ω m))] := by
    ext l j α; fin_cases j <;> simp [bwVTraj, e1]
  rw [hX_e1, hV_e1]
  ext k₁ k₂
  rcases h01 (ω m) with hwm | hwm <;> fin_cases k₁ <;> fin_cases k₂ <;>
  · simp only [bwGramVal, hwm, singleTrialGramMatrix_apply_eq_sum_inner, Nat.cast_one,
      Nat.cast_ofNat, one_mul, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, bwScale, e1_sub, norm_e1]
    simp only [e1, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_one, Fin.isValue,
      Matrix.cons_val_zero, mul_comm, starRingEnd_apply, star_trivial, Fin.reduceEq, ↓reduceIte]
    norm_num

private lemma bwGram_iid_and_pop :
    let ξ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r]
    let X : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω _ ↦ bwXTraj m ω 0
    let V : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω _ ↦ bwVTraj m ω 0
    Pairwise (Function.onFun (· ⟂ᵢ[bwP] ·)
      fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω)) ∧
    (∀ m, IdentDistrib (fun ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω))
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω)) bwP bwP) ∧
    (∀ k₁ k₂, Integrable (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω) k₁ k₂) bwP) ∧
    populationGramMatrix bwP ξ (X 0) (V 0) = Matrix.diagonal ![0, 34] := by
  intro ξ X V
  have hXeq : ∀ m ω, X m ω = fun _ : Fin 1 ↦ bwXTraj m ω 0 := fun _ _ ↦ rfl
  have hVeq : ∀ m ω, V m ω = fun _ : Fin 1 ↦ bwVTraj m ω 0 := fun _ _ ↦ rfl
  have hξeq : ξ = ![fun _ ↦ 1, fun r ↦ r] := rfl
  have htrial : ∀ m ω, singleTrialGramMatrix ξ (X m ω) (V m ω) = bwGramVal (ω m) := by
    intro m ω; rw [hξeq, hXeq, hVeq]; exact bwSingleTrial_eq m ω
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[bwP] ·)
      fun m ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω)) := by
    intro m₁ m₂ hne
    have hi := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ bwMu0)
      (X := fun _ ↦ bwGramVal) (fun _ ↦ measurable_of_finite bwGramVal)
    simpa only [Function.onFun, htrial, bwP] using hi.indepFun hne
  have hident : ∀ m, IdentDistrib (fun ω ↦ singleTrialGramMatrix ξ (X m ω) (V m ω))
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω)) bwP bwP := by
    intro m; simp_rw [htrial]
    refine ⟨((measurable_of_finite bwGramVal).comp (measurable_pi_apply m)).aemeasurable,
      ((measurable_of_finite bwGramVal).comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have hcomp : ∀ j : ℕ, (fun ω : ℕ → Fin 2 ↦ bwGramVal (ω j)) =
        bwGramVal ∘ (fun ω : ℕ → Fin 2 ↦ ω j) := fun _ ↦ rfl
    rw [hcomp m, hcomp 0,
      ← Measure.map_map (measurable_of_finite bwGramVal) (measurable_pi_apply m),
      ← Measure.map_map (measurable_of_finite bwGramVal) (measurable_pi_apply 0),
      show bwP = Measure.infinitePi (fun _ : ℕ ↦ bwMu0) from rfl,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ bwMu0) m,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ bwMu0) 0]
  have hint : ∀ k₁ k₂, Integrable
      (fun ω ↦ singleTrialGramMatrix ξ (X 0 ω) (V 0 ω) k₁ k₂) bwP := by
    intro k₁ k₂; simp_rw [htrial]
    simpa only [Function.comp_def, bwP] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bwMu0) 0).integrable_comp_of_integrable
        (ProbabilityTheory.integrable_bernoulliMeasure (0 : Fin 2) 1 bwHalf
          (fun z ↦ bwGramVal z k₁ k₂))
  have hB : populationGramMatrix bwP ξ (X 0) (V 0) = Matrix.diagonal ![0, 34] := by
    ext k₁ k₂; rw [populationGramMatrix_apply]; simp_rw [htrial]
    have hcomb : ∫ ω : ℕ → Fin 2, bwGramVal (ω 0) k₁ k₂ ∂bwP =
        ∫ z : Fin 2, bwGramVal z k₁ k₂ ∂bwMu0 := by
      have him := integral_map (μ := bwP) (φ := fun ω : ℕ → Fin 2 ↦ ω 0)
        (f := fun z : Fin 2 ↦ bwGramVal z k₁ k₂) (measurable_pi_apply 0).aemeasurable
        ((measurable_of_finite (fun z : Fin 2 ↦ bwGramVal z k₁ k₂)).aestronglyMeasurable)
      rw [show bwP = Measure.infinitePi (fun _ : ℕ ↦ bwMu0) from rfl,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ bwMu0) 0] at him
      exact him.symm
    rw [hcomb, show bwMu0 = ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 bwHalf from rfl,
      ProbabilityTheory.integral_bernoulliMeasure (0 : Fin 2) 1 bwHalf]
    fin_cases k₁ <;> fin_cases k₂ <;> simp [bwGramVal, bwHalf]; norm_num
  exact ⟨hindep, hident, hint, hB⟩

private lemma bwDiag_rank_eq_one : (Matrix.diagonal ![0, 34] : Matrix (Fin 2) (Fin 2) ℝ).rank =
    2 - 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 34]
  have hBc : B *ᵥ ![1, 0] = 0 := by ext k; rw [Matrix.mulVec_diagonal]; fin_cases k <;> simp
  have hle : B.rank ≤ 2 - 1 := by
    have hdim := B.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker B.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨![1, 0], LinearMap.mem_ker.mpr hBc⟩, by simp⟩
    omega
  have hpos_rank : 0 < B.rank := by
    by_contra h0
    have hr0 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = 0 := by
      rw [← Matrix.rank]; omega
    have hmem : B *ᵥ ![0, 1] ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
      (Submodule.finrank_eq_zero.mp hr0) ▸ LinearMap.mem_range_self B.mulVecLin ![0, 1]
    have hzero : (B *ᵥ ![0, 1]) 1 = 0 := congrFun ((Submodule.mem_bot ℝ).mp hmem) 1
    rw [Matrix.mulVec_diagonal] at hzero; norm_num at hzero
  change B.rank = 2 - 1
  omega

/-- **Joint intended-domain non-vacuity witness on a non-Dirac infinite product measure**:
constructs an i.i.d. Bernoulli sequence probability space `(ℕ → Fin 2, P)` that is genuinely
non-Dirac (`¬ ∃ ω₀, P = Measure.dirac ω₀`), an infinite sequence of global collision-free
two-agent 1D Motsch--Tadmor solutions with `φ(r) = 1`, exact rank `B.rank = 1 = K - 1`
(`B = diag(0, 34)`), and simultaneously verifies all conclusions of both
`MotschTadmor.proposition2_slln_and_identifiability` and
`MotschTadmor.davisKahan_empiricalStochasticGram_asymptotic`. -/
theorem prop2_nonDirac_bernoulli_witness :
    let μ₀ : Measure (Fin 2) :=
      ProbabilityTheory.bernoulliMeasure (0 : Fin 2) 1 ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let ξ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r]
    let c_true : Fin 2 → ℝ := ![1, 0]
    let scale : Fin 2 → ℝ := ![1, 2]
    let xTraj : ℕ → (ℕ → Fin 2) → ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω t ↦
        ![WithLp.toLp 2 ![-(scale (ω m) * Real.exp (-t))],
          WithLp.toLp 2 ![scale (ω m) * Real.exp (-t)]]
    let vTraj : ℕ → (ℕ → Fin 2) → ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω t ↦
        ![WithLp.toLp 2 ![scale (ω m) * Real.exp (-t)],
          WithLp.toLp 2 ![-(scale (ω m) * Real.exp (-t))]]
    let X : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω _ ↦ xTraj m ω 0
    let V : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun m ω _ ↦ vTraj m ω 0
    let B := populationGramMatrix P ξ (X 0) (V 0)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 c_true
    let δ : ℝ := B.singularValue 0
    IsProbabilityMeasure P ∧
      (¬ ∃ ω₀ : ℕ → Fin 2, P = Measure.dirac ω₀) ∧
      (∀ m ω, IsFirstOrderMotschTadmorSolution
        (fun r ↦ ∑ k : Fin 2, c_true k * ξ k r) (xTraj m ω) (vTraj m ω) Set.univ) ∧
      B = Matrix.diagonal ![0, 34] ∧
      B.rank = 2 - 1 ∧
      0 < δ ∧
      (∀ᵐ ω ∂P,
        (∀ k₁ k₂, Tendsto (fun M ↦ empiricalStochasticGram ξ X V M ω k₁ k₂) atTop (𝓝 (B k₁ k₂))) ∧
        Tendsto (fun M ↦ Matrix.spectralNorm (empiricalStochasticGram ξ X V M ω - B))
          atTop (𝓝 0) ∧
        (∀ j : ℕ, Tendsto (fun M ↦ (empiricalStochasticGram ξ X V M ω).singularValue j)
          atTop (𝓝 (B.singularValue j))) ∧
        (∃ M₀ : ℕ, ∀ M ≥ M₀,
          (empiricalStochasticGram ξ X V M ω).rank = 2 - 1 ∧
          ∀ c : Fin 2 → ℝ, empiricalStochasticGram ξ X V M ω *ᵥ c = 0 →
            ∃ α : ℝ, c = α • c_true)) ∧
      (B *ᵥ c_true = 0 ∧ ∀ c : Fin 2 → ℝ, B *ᵥ c = 0 → ∃ α : ℝ, c = α • c_true) ∧
      (∀ᵐ ω ∂P, ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ uhat : EuclideanSpace ℝ (Fin 2),
        ‖uhat‖ = 1 →
        (empiricalStochasticGram ξ X V M ω).toEuclideanLin uhat =
          (empiricalStochasticGram_posSemidef ξ X V M ω).isHermitian.eigenvalues₀
            ⟨2 - 1, (Fintype.card_fin 2).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ • uhat →
        ∃ s : ℝ, |s| = 1 ∧ ‖s • uhat - u‖ < ε) := by
  dsimp only
  let ξ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun r ↦ r]
  let c_true : Fin 2 → ℝ := ![1, 0]
  let X : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun m ω _ ↦ bwXTraj m ω 0
  let V : ℕ → (ℕ → Fin 2) → Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun m ω _ ↦ bwVTraj m ω 0
  obtain ⟨hindep, hident, hint, hB_eq⟩ := bwGram_iid_and_pop
  let B := populationGramMatrix bwP ξ (X 0) (V 0)
  have hB_eq' : B = Matrix.diagonal ![0, 34] := hB_eq
  have hB_rank : B.rank = 2 - 1 := hB_eq' ▸ bwDiag_rank_eq_one
  have hc_ne : c_true ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [c_true] at h0
  have hker : ∀ m, ∀ᵐ ω ∂bwP, singleTrialGramMatrix ξ (X m ω) (V m ω) *ᵥ c_true = 0 := fun m ↦
    Eventually.of_forall fun ω ↦ by
      dsimp [ξ, X, V, c_true]
      rw [bwSingleTrial_eq]; ext k; fin_cases k <;> simp [bwGramVal, Matrix.mulVec_diagonal]
  have hB_psd : B.PosSemidef := populationGramMatrix_posSemidef bwP ξ (X 0) (V 0) hint
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 c_true
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [u, c_true]
  have hBu_zero : B.toEuclideanLin u = 0 := by
    have hBc : B *ᵥ c_true = 0 := by
      rw [hB_eq']; ext k; rw [Matrix.mulVec_diagonal]; fin_cases k <;> simp [c_true]
    ext k; simpa [u] using congrFun hBc k
  have hlam1 : hB_psd.isHermitian.eigenvalues₀
      ⟨2 - 1, (Fintype.card_fin 2).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 := by
    rw [symmetric_posSemidef_smallestEigenvalue_eq_singularValue (by omega) hB_psd]
    exact Matrix.singularValue_eq_zero_of_rank_le (by omega)
  have hBu : B.toEuclideanLin u = hB_psd.isHermitian.eigenvalues₀
      ⟨2 - 1, (Fintype.card_fin 2).symm ▸ Nat.sub_lt (by omega) Nat.one_pos⟩ • u := by
    rw [hBu_zero, hlam1, zero_smul]
  obtain ⟨hδ_pos, hgap⟩ := smallestEigenvalue_gap_of_rank_eq_sub_one (by omega) hB_psd hB_rank
  obtain ⟨hslln, hident_ker⟩ :=
    proposition2_slln_and_identifiability ξ X V hindep hident hint hB_rank hc_ne hker
  have hdk := davisKahan_empiricalStochasticGram_asymptotic (by omega : 1 ≤ 2) ξ X V
    hindep hident hint hu hBu hδ_pos hgap
  have hprob : IsProbabilityMeasure bwP := inferInstance
  exact ⟨hprob, bwP_not_dirac, bwXTraj_isSolution, hB_eq', hB_rank, hδ_pos,
    hslln, hident_ker, hdk⟩

end NonDiracJointWitness

end Papers.arxiv_2505_07068
