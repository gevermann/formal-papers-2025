module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Target Gibbs Density and Forward Diffusion Chain

This module formalizes the optimal target distribution `eq:score_dist` (`main.tex:453`), the
discrete linear-Gaussian forward diffusion chain `eq:discrete_forward_sde` (`main.tex:484`),
the closed-form forward Gaussian conditional law `lem:sde_ddpm_equivalence` (`main.tex:492-516`),
asymptotic Gaussian convergence (`main.tex:517-520`) together with the literal DDPM/SGM schedule
discrepancy (`main.tex:490`), and the covariance-index disproof for `eq:proposed_forward_diffusion`
(`main.tex:679`) and `eq:receding_horizon_prior` (`main.tex:738`).

## Main declarations

* `Papers.«arxiv-2502.09918».boltzmannUnnorm`,
  `Papers.«arxiv-2502.09918».boltzmannDensity`,
  `Papers.«arxiv-2502.09918».boltzmannUnnorm_ratio_tendsto_zero`,
  `Papers.«arxiv-2502.09918».boltzmannDensity_ratio_tendsto_zero`: target Gibbs distribution
  `eq:score_dist` and concentration on global minimizers as `λ → 0⁺`.
* `Papers.«arxiv-2502.09918».cumForwardMat`, `Papers.«arxiv-2502.09918».forwardMean`,
  `Papers.«arxiv-2502.09918».forwardCov`,
  `Papers.«arxiv-2502.09918».forwardConditionalDist`: linear-Gaussian forward diffusion transition
  mean, covariance, and conditional distribution on `EuclideanSpace ℝ ι`.
* `Papers.«arxiv-2502.09918».lem_sde_ddpm_equivalence`: exact equivalence
  `q^{τ|0}(· | y₀) = N(μ^τ(y₀), Σ^τ)` (`lem:sde_ddpm_equivalence`).
* `Papers.«arxiv-2502.09918».contracting_forwardMean_tendsto_zero`,
  `Papers.«arxiv-2502.09918».contracting_forwardCov_tendsto_one`,
  `Papers.«arxiv-2502.09918».literal_ddpm_schedule_diverges`: asymptotic `N(0, I)` convergence
  (`main.tex:517-520`) and divergence under the literal `Ã = √(1 - β) I` formula (`main.tex:490`).
* `Papers.«arxiv-2502.09918».proposed_forward_diffusion_cov_refuted`,
  `Papers.«arxiv-2502.09918».proposed_receding_prior_refuted`: standard-Lean-axioms disproofs of
  the `Σ^τ` vs `Σ^{τ+1}` covariance mismatch in `eq:proposed_forward_diffusion` and
  `eq:receding_horizon_prior`.

## Source correspondence

* `main.tex:451-455` (`eq:score_dist`): `boltzmannUnnorm`, `boltzmannDensity`,
  `boltzmannUnnorm_ratio_tendsto_zero`, `boltzmannDensity_ratio_tendsto_zero`.
* `main.tex:483-520` (`eq:discrete_forward_sde`, `lem:sde_ddpm_equivalence`):
  `cumForwardMat`, `forwardMean`, `forwardCov`, `forwardConditionalDist`,
  `lem_sde_ddpm_equivalence`, `contracting_forwardMean_tendsto_zero`,
  `contracting_forwardCov_tendsto_one`, `literal_ddpm_schedule_diverges`.
* `main.tex:671-687`, `738` (`eq:proposed_forward_diffusion`, `eq:receding_horizon_prior`):
  `proposedForwardDist`, `proposed_forward_diffusion_cov_refuted`,
  `proposed_receding_prior_refuted`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory Real Filter TauCeti.Probability
open scoped Topology BigOperators

section TargetBoltzmann

variable {E : Type*}

/-- Unnormalized Gibbs/Boltzmann target score density `exp(-J(u) / λ)` (`eq:score_dist`,
`main.tex:453`). -/
noncomputable def boltzmannUnnorm (J : E → ℝ) (lam : ℝ) (u : E) : ℝ :=
  Real.exp (-J u / lam)

lemma boltzmannUnnorm_def (J : E → ℝ) (lam : ℝ) (u : E) :
    boltzmannUnnorm J lam u = Real.exp (-J u / lam) :=
  (rfl)

/-- Normalized Gibbs target probability density `s⁰(u) = exp(-J(u)/λ) / ∫ exp(-J(v)/λ)`
(`eq:score_dist`). -/
noncomputable def boltzmannDensity [MeasurableSpace E] (μ : Measure E)
    (J : E → ℝ) (lam : ℝ) (u : E) : ℝ :=
  boltzmannUnnorm J lam u / ∫ v, boltzmannUnnorm J lam v ∂μ

lemma boltzmannDensity_def [MeasurableSpace E] (μ : Measure E)
    (J : E → ℝ) (lam : ℝ) (u : E) :
    boltzmannDensity μ J lam u =
      boltzmannUnnorm J lam u / ∫ v, boltzmannUnnorm J lam v ∂μ :=
  (rfl)

lemma boltzmannUnnorm_pos (J : E → ℝ) (lam : ℝ) (u : E) :
    0 < boltzmannUnnorm J lam u :=
  Real.exp_pos _

/-- Lower cost implies higher target density (`eq:score_dist`) for every temperature `λ > 0`. -/
lemma boltzmannUnnorm_le_iff (J : E → ℝ) {lam : ℝ} (hlam : 0 < lam) (u₁ u₂ : E) :
    boltzmannUnnorm J lam u₂ ≤ boltzmannUnnorm J lam u₁ ↔ J u₁ ≤ J u₂ := by
  simp only [boltzmannUnnorm_def, Real.exp_le_exp]
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hlam]

/-- Dirac-limit concentration (`main.tex:455`): relative to a strictly lower-cost point `u_opt`
(`J u_opt < J u`), the density ratio `s⁰(u) / s⁰(u_opt)` vanishes exponentially as `λ → 0⁺`. -/
theorem boltzmannUnnorm_ratio_tendsto_zero (J : E → ℝ) (u u_opt : E)
    (hgap : J u_opt < J u) :
    Tendsto (fun lam : ℝ => boltzmannUnnorm J lam u / boltzmannUnnorm J lam u_opt)
      (𝓝[>] 0) (𝓝 0) := by
  have hfun :
      (fun lam : ℝ => boltzmannUnnorm J lam u / boltzmannUnnorm J lam u_opt) =
        fun lam : ℝ => Real.exp (-(J u - J u_opt) * lam⁻¹) := by
    ext lam
    rw [boltzmannUnnorm_def, boltzmannUnnorm_def, ← Real.exp_sub]
    congr 1
    ring
  rw [hfun]
  have hinv : Tendsto (fun lam : ℝ => lam⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun lam : ℝ => -(J u - J u_opt) * lam⁻¹) (𝓝[>] 0) atBot := by
    have hneg : -(J u - J u_opt) < 0 := sub_pos.mpr hgap |> neg_lt_zero.mpr
    exact Tendsto.const_mul_atTop_of_neg hneg hinv
  exact Real.tendsto_exp_atBot.comp hmul

/-- Normalized Gibbs density ratio equals the unnormalized ratio whenever the partition integral
is nonzero. -/
lemma boltzmannDensity_ratio [MeasurableSpace E] {μ : Measure E} {J : E → ℝ} {lam : ℝ}
    (hZ : ∫ v, boltzmannUnnorm J lam v ∂μ ≠ 0) (u u_opt : E) :
    boltzmannDensity μ J lam u / boltzmannDensity μ J lam u_opt =
      boltzmannUnnorm J lam u / boltzmannUnnorm J lam u_opt := by
  rw [boltzmannDensity_def, boltzmannDensity_def, div_div_div_cancel_right₀ hZ]

/-- Normalized Gibbs density concentration (`eq:score_dist`, `main.tex:455`): whenever the
partition integral is nonzero for `λ > 0`, the normalized density ratio
`boltzmannDensity μ J lam u / boltzmannDensity μ J lam u_opt` vanishes as `λ → 0⁺` for any
`J u_opt < J u`. -/
theorem boltzmannDensity_ratio_tendsto_zero [MeasurableSpace E] (μ : Measure E) (J : E → ℝ)
    (u u_opt : E) (hgap : J u_opt < J u)
    (hZ : ∀ lam, 0 < lam → ∫ v, boltzmannUnnorm J lam v ∂μ ≠ 0) :
    Tendsto (fun lam : ℝ => boltzmannDensity μ J lam u / boltzmannDensity μ J lam u_opt)
      (𝓝[>] 0) (𝓝 0) := by
  refine (boltzmannUnnorm_ratio_tendsto_zero J u u_opt hgap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (boltzmannDensity_ratio (hZ lam hlam) u u_opt).symm

end TargetBoltzmann

section ForwardDiffusionChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward step transition matrix `F_τ = I + Ã^τ` (`eq:discrete_forward_sde`, `main.tex:484`). -/
def forwardStepMat (A_tilde : ℕ → Matrix ι ι ℝ) (τ : ℕ) : Matrix ι ι ℝ :=
  1 + A_tilde τ

/-- Cumulative forward transition matrix `Ā^{τ-1} = (I + Ã^{τ-1}) ⋯ (I + Ã^0)` starting from `I`
at `τ = 0` (`eq:discrete_forward_sde`, `lem:sde_ddpm_equivalence`). -/
def cumForwardMat (A_tilde : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | τ + 1 => forwardStepMat A_tilde τ * cumForwardMat A_tilde τ

@[simp]
lemma cumForwardMat_zero (A_tilde : ℕ → Matrix ι ι ℝ) :
    cumForwardMat A_tilde 0 = 1 :=
  (rfl)

@[simp]
lemma cumForwardMat_succ (A_tilde : ℕ → Matrix ι ι ℝ) (τ : ℕ) :
    cumForwardMat A_tilde (τ + 1) = (1 + A_tilde τ) * cumForwardMat A_tilde τ :=
  (rfl)

/-- Scalar-schedule specialization: when `Ã^i = a_i I`, `cumForwardMat Ã τ` equals the product
`(∏ i ∈ range τ, (1 + a i)) • I` (`main.tex:500`). -/
lemma cumForwardMat_smul_one (a : ℕ → ℝ) :
    ∀ τ : ℕ, cumForwardMat (fun i => a i • (1 : Matrix ι ι ℝ)) τ =
      (∏ i ∈ Finset.range τ, (1 + a i)) • (1 : Matrix ι ι ℝ)
  | 0 => by simp
  | τ + 1 => by
    rw [cumForwardMat_succ, cumForwardMat_smul_one a τ, Finset.prod_range_succ, add_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1
    ring

/-- Conditional forward diffusion mean `μ^τ(y₀) = cumForwardMat Ã τ · y₀` (`main.tex:500, 504`). -/
noncomputable def forwardMean (A_tilde : ℕ → Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) (τ : ℕ) :
    EuclideanSpace ℝ ι :=
  (cumForwardMat A_tilde τ).toEuclideanLin y₀

@[simp]
lemma forwardMean_zero (A_tilde : ℕ → Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) :
    forwardMean A_tilde y₀ 0 = y₀ := by
  simp [forwardMean]

lemma forwardMean_succ (A_tilde : ℕ → Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) (τ : ℕ) :
    forwardMean A_tilde y₀ (τ + 1) =
      (1 + A_tilde τ).toEuclideanLin (forwardMean A_tilde y₀ τ) := by
  simp only [forwardMean, cumForwardMat_succ, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Forward diffusion covariance recursion `Σ^{τ+1} = (I + Ã^τ) Σ^τ (I + Ã^τ)ᵀ + B^τ B^{τ⊤}`
with `Σ^0 = 0` (`eq:sde_sigma_dynamics`, `main.tex:509-511`). -/
def forwardCov (A_tilde B : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 0
  | τ + 1 =>
      (1 + A_tilde τ) * forwardCov A_tilde B τ * (1 + A_tilde τ).transpose +
        B τ * (B τ).transpose

@[simp]
lemma forwardCov_zero (A_tilde B : ℕ → Matrix ι ι ℝ) :
    forwardCov A_tilde B 0 = 0 :=
  (rfl)

@[simp]
lemma forwardCov_succ (A_tilde B : ℕ → Matrix ι ι ℝ) (τ : ℕ) :
    forwardCov A_tilde B (τ + 1) =
      (1 + A_tilde τ) * forwardCov A_tilde B τ * (1 + A_tilde τ).transpose +
        B τ * (B τ).transpose :=
  (rfl)

omit [DecidableEq ι] in
private lemma matrix_mul_transpose_posSemidef (M : Matrix ι ι ℝ) :
    (M * M.transpose).PosSemidef := by
  classical
  have h := Matrix.PosSemidef.one (R := ℝ) (n := ι) |>.mul_mul_conjTranspose_same M
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Every forward covariance matrix `Σ^τ` generated by `eq:sde_sigma_dynamics` is positive
semidefinite. -/
theorem forwardCov_posSemidef (A_tilde B : ℕ → Matrix ι ι ℝ) :
    ∀ τ : ℕ, (forwardCov A_tilde B τ).PosSemidef
  | 0 => Matrix.PosSemidef.zero
  | τ + 1 => by
    rw [forwardCov_succ]
    have h1 :
        ((1 + A_tilde τ) * forwardCov A_tilde B τ * (1 + A_tilde τ).transpose).PosSemidef := by
      have h := (forwardCov_posSemidef A_tilde B τ).mul_mul_conjTranspose_same (1 + A_tilde τ)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    exact h1.add (matrix_mul_transpose_posSemidef (B τ))

/-- Single forward Markov transition step `y_{τ+1} = (I + Ã^τ) y_τ + B^τ z_τ` with independent
`z_τ ~ N(0, I)` (`eq:discrete_forward_sde`, `main.tex:484`). -/
noncomputable def forwardStepMeasure (F B : Matrix ι ι ℝ)
    (μ_prev : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  (μ_prev.map F.toEuclideanLin) ∗ ((stdGaussian (EuclideanSpace ℝ ι)).map B.toEuclideanLin)

lemma forwardStepMeasure_def (F B : Matrix ι ι ℝ)
    (μ_prev : Measure (EuclideanSpace ℝ ι)) :
    forwardStepMeasure F B μ_prev =
      (μ_prev.map F.toEuclideanLin) ∗ ((stdGaussian (EuclideanSpace ℝ ι)).map B.toEuclideanLin) :=
  (rfl)

/-- Conditional forward law `q^{τ|0}(· | y₀)` induced iteratively by `eq:discrete_forward_sde`
starting from `δ_{y₀}` at `τ = 0`. -/
noncomputable def forwardConditionalDist (A_tilde B : ℕ → Matrix ι ι ℝ)
    (y₀ : EuclideanSpace ℝ ι) : ℕ → Measure (EuclideanSpace ℝ ι)
  | 0 => Measure.dirac y₀
  | τ + 1 => forwardStepMeasure (1 + A_tilde τ) (B τ) (forwardConditionalDist A_tilde B y₀ τ)

/-- Forward-diffusion Gaussian equivalence (`lem:sde_ddpm_equivalence`, `main.tex:492-516`): the
marginal conditional law `q^{τ|0}(· | y₀)` induced by `eq:discrete_forward_sde` is exactly the
multivariate Gaussian `N(μ^τ(y₀), Σ^τ)` for every diffusion step `τ : ℕ`. -/
theorem lem_sde_ddpm_equivalence (A_tilde B : ℕ → Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) :
    ∀ τ : ℕ,
      forwardConditionalDist A_tilde B y₀ τ =
        multivariateGaussian (forwardMean A_tilde y₀ τ) (forwardCov A_tilde B τ)
  | 0 => by
    simp [forwardConditionalDist, forwardMean_zero, forwardCov_zero,
      TauCeti.Probability.multivariateGaussian_zero_right]
  | τ + 1 => by
    rw [forwardConditionalDist, lem_sde_ddpm_equivalence A_tilde B y₀ τ, forwardStepMeasure]
    have hS : (forwardCov A_tilde B τ).PosSemidef := forwardCov_posSemidef A_tilde B τ
    have hmap₁ := TauCeti.Probability.map_affine_multivariateGaussian
      (forwardMean A_tilde y₀ τ) hS (1 + A_tilde τ) 0
    simp only [add_zero] at hmap₁
    have hmap₂ := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (B τ) 0
    simp only [map_zero, add_zero, multivariateGaussian_zero_one, Matrix.mul_one] at hmap₂
    have hS₁ :
        ((1 + A_tilde τ) * forwardCov A_tilde B τ * (1 + A_tilde τ).transpose).PosSemidef := by
      have h := hS.mul_mul_conjTranspose_same (1 + A_tilde τ)
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
    rw [show (Measure.map ⇑(1 + A_tilde τ).toEuclideanLin
          (multivariateGaussian (forwardMean A_tilde y₀ τ) (forwardCov A_tilde B τ))) =
        multivariateGaussian ((1 + A_tilde τ).toEuclideanLin (forwardMean A_tilde y₀ τ))
          ((1 + A_tilde τ) * forwardCov A_tilde B τ * (1 + A_tilde τ).transpose) from hmap₁,
      show (Measure.map ⇑(B τ).toEuclideanLin (stdGaussian (EuclideanSpace ℝ ι))) =
        multivariateGaussian 0 (B τ * (B τ).transpose) from hmap₂,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _ hS₁
        (matrix_mul_transpose_posSemidef (B τ))]
    simp [forwardMean_succ, forwardCov_succ]

end ForwardDiffusionChain

section Remark1AndDDPMCheck

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form forward mean and covariance for an isotropic contraction schedule
`I + Ã^τ = c I`, `B^τ = √(1 - c²) I` (`0 ≤ c < 1`): `μ^τ = c^τ y₀`, `Σ^τ = (1 - c^{2τ}) I`. -/
lemma contracting_schedule_closed_form {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (y₀ : EuclideanSpace ℝ ι) :
    ∀ τ : ℕ,
      forwardMean (fun _ => (c - 1) • (1 : Matrix ι ι ℝ)) y₀ τ = (c ^ τ) • y₀ ∧
      forwardCov (fun _ => (c - 1) • (1 : Matrix ι ι ℝ))
        (fun _ => √(1 - c ^ 2) • (1 : Matrix ι ι ℝ)) τ =
        (1 - c ^ (2 * τ)) • (1 : Matrix ι ι ℝ)
  | 0 => by simp
  | τ + 1 => by
    obtain ⟨hm, hcov⟩ := contracting_schedule_closed_form hc0 hc1 y₀ τ
    have h1c : (1 : Matrix ι ι ℝ) + (c - 1) • (1 : Matrix ι ι ℝ) = c • 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j <;> simp [hij]
    have hsq : √(1 - c ^ 2) * √(1 - c ^ 2) = 1 - c ^ 2 :=
      Real.mul_self_sqrt (by nlinarith)
    refine ⟨?_, ?_⟩
    · rw [forwardMean_succ, hm, h1c]
      simp only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        smul_smul, pow_succ']
      rw [mul_comm]
    · rw [forwardCov_succ, hcov, h1c]
      simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, ← add_smul]
      congr 1
      rw [hsq, mul_add 2 τ 1, pow_add]
      ring

/-- Asymptotic mean convergence (`main.tex:517-520`): under an isotropic contraction schedule
`c ∈ [0, 1)`, the forward conditional mean converges to `0` as `N_d → ∞`. -/
theorem contracting_forwardMean_tendsto_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (y₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun τ : ℕ => forwardMean (fun _ => (c - 1) • (1 : Matrix ι ι ℝ)) y₀ τ)
      atTop (𝓝 0) := by
  have hfun :
      (fun τ : ℕ => forwardMean (fun _ => (c - 1) • (1 : Matrix ι ι ℝ)) y₀ τ) =
        fun τ => (c ^ τ) • y₀ :=
    funext fun τ => (contracting_schedule_closed_form hc0 hc1 y₀ τ).1
  rw [hfun]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).smul_const y₀

/-- Asymptotic covariance convergence (`main.tex:517-520`): under an isotropic contraction schedule
`c ∈ [0, 1)`, every entry of the forward covariance matrix `Σ^{N_d}` converges to `I` as
`N_d → ∞`. -/
theorem contracting_forwardCov_tendsto_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (i j : ι) :
    Tendsto
      (fun τ : ℕ =>
        forwardCov (fun _ => (c - 1) • (1 : Matrix ι ι ℝ))
          (fun _ => √(1 - c ^ 2) • (1 : Matrix ι ι ℝ)) τ i j)
      atTop (𝓝 ((1 : Matrix ι ι ℝ) i j)) := by
  have hfun :
      (fun τ : ℕ =>
        forwardCov (fun _ => (c - 1) • (1 : Matrix ι ι ℝ))
          (fun _ => √(1 - c ^ 2) • (1 : Matrix ι ι ℝ)) τ i j) =
        fun τ => (1 - c ^ (2 * τ)) * (1 : Matrix ι ι ℝ) i j := by
    ext τ
    rw [(contracting_schedule_closed_form hc0 hc1 (0 : EuclideanSpace ℝ ι) τ).2]
    simp [smul_eq_mul]
  rw [hfun]
  have hc2_lt : c ^ 2 < 1 := by nlinarith
  have hpow : Tendsto (fun τ : ℕ => c ^ (2 * τ)) atTop (𝓝 0) := by
    simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg c) hc2_lt
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const ((1 : Matrix ι ι ℝ) i j)

/-- Disproof of the literal DDPM/SGM schedule specification in `main.tex:490`: substituting
`Ã^τ = √(1 - β) I` (`β ∈ (0, 1)`) or `Ã^τ = I` into `eq:discrete_forward_sde`
(`y^{τ+1} = (I + Ã^τ) y^τ + B^τ z^τ`) gives an expanding multiplier `> 1`, so `forwardMean`
fails to converge to `0` for `y₀ ≠ 0`. -/
theorem literal_ddpm_schedule_diverges {β : ℝ} (hβ1 : β < 1)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ≠ 0) :
    ¬ Tendsto (fun τ : ℕ =>
        forwardMean (fun _ => √(1 - β) • (1 : Matrix ι ι ℝ)) y₀ τ)
      atTop (𝓝 0) := by
  have hmean :
      ∀ τ : ℕ,
        forwardMean (fun _ => √(1 - β) • (1 : Matrix ι ι ℝ)) y₀ τ =
          ((1 + √(1 - β)) ^ τ) • y₀ := by
    intro τ
    induction τ with
    | zero => simp
    | succ τ ih =>
      rw [forwardMean_succ, ih]
      ext i
      simp [Matrix.toEuclideanLin, pow_succ']
      ring
  have hsqrt_pos : 0 < √(1 - β) := Real.sqrt_pos.mpr (sub_pos.mpr hβ1)
  have hr : 1 ≤ 1 + √(1 - β) := le_of_lt (lt_add_of_pos_right 1 hsqrt_pos)
  have hnorm_ge :
      ∀ τ : ℕ, ‖y₀‖ ≤ ‖forwardMean (fun _ => √(1 - β) • (1 : Matrix ι ι ℝ)) y₀ τ‖ := by
    intro τ
    rw [hmean τ, norm_smul, Real.norm_of_nonneg (pow_nonneg (by positivity) τ)]
    exact le_mul_of_one_le_left (norm_nonneg y₀) (one_le_pow₀ hr)
  intro htend
  have hnorm_t :
      Tendsto (fun τ : ℕ => ‖forwardMean (fun _ => √(1 - β) • (1 : Matrix ι ι ℝ)) y₀ τ‖)
        atTop (𝓝 0) := by
    simpa using htend.norm
  have h0_le : ‖y₀‖ ≤ 0 := ge_of_tendsto hnorm_t (Eventually.of_forall hnorm_ge)
  have hnorm_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  linarith

end Remark1AndDDPMCheck

section ProposedForwardErrata

/-- Stated forward diffusion law in `eq:proposed_forward_diffusion` (`main.tex:679`):
`N(Ā^τ u₀, Σ^τ)`, which pairs step-(τ+1) mean `Ā^τ u₀ = forwardMean Ã u₀ (τ + 1)` with step-τ
covariance `Σ^τ = forwardCov Ã B τ`. -/
noncomputable def proposedForwardDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_tilde B : ℕ → Matrix ι ι ℝ) (u₀ : EuclideanSpace ℝ ι) (τ : ℕ) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (forwardMean A_tilde u₀ (τ + 1)) (forwardCov A_tilde B τ)

/-- Formal disproof of `eq:proposed_forward_diffusion` (`main.tex:679`): at `τ = 0` on `Fin 1`
with `Ã = 0`, `B = I`, `u₀ = 0`, the true step-1 distribution from `eq:proposed_markov_diffusion`
is `N(0, I)` with covariance `1`, whereas `eq:proposed_forward_diffusion` gives `N(0, Σ⁰) = δ₀`
with covariance `0`. -/
theorem proposed_forward_diffusion_cov_refuted :
    forwardConditionalDist (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 ≠
    proposedForwardDist (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 := by
  rw [lem_sde_ddpm_equivalence, proposedForwardDist]
  have hcov1 :
      forwardCov (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 1 := by
    simp [forwardCov_succ, forwardCov_zero]
  have hcov0 :
      forwardCov (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 = 0 :=
    forwardCov_zero _ _
  rw [hcov1, hcov0]
  intro heq
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => 1
  have hbilin := congrArg (fun ν => covarianceBilin ν e₀ e₀) heq
  rw [covarianceBilin_multivariateGaussian Matrix.PosSemidef.one,
    covarianceBilin_multivariateGaussian Matrix.PosSemidef.zero] at hbilin
  simp [e₀, dotProduct] at hbilin

/-- Formal disproof of the covariance index `Σ^{N_d - 1}` in `eq:receding_horizon_prior`
(`main.tex:738`) when `N_d = 1` (single-step horizon prior `u^{1,j}` drawn from `Σ^0 = 0` rather
than `Σ^1 = B^0 B^{0⊤}`). -/
theorem proposed_receding_prior_refuted :
    forwardConditionalDist (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1 ≠
    multivariateGaussian (forwardMean (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) 0 1)
      (forwardCov (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 - 1)) :=
  proposed_forward_diffusion_cov_refuted

end ProposedForwardErrata

end Papers.arxiv_2502_09918
