module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.Model
public import PaperLib.Probability.Distributions.HermiteCovariance

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Gaussian Hermite Kernels and Bivariate Mehler Reduction

This module formalizes the Gaussian Hermite kernels (`\label{eq:gamma0}`,
`main.tex:171`) and the bivariate Gaussian Hermite / Mehler reduction (`main.tex:147–158`,
repaired) of Section 3 of George, Veiga, and Macris (`arXiv:2502.04339v1`):

- `gamma0`, `gamma1`, `gamma2` and their bridges to `ProbabilityTheory.gaussianHermiteCoeff` and
  Gaussian integration by parts (`TauCeti.Probability.integral_mul_comp_affine_gaussianReal`).
- Row projections `rowProj`, projected centers `lambdaCenter`, row correlations `rowCorr`, and
  latent first/second moments `zetaFirst`, `zetaSecond` (with the second factor of `\zeta_{jl}`
  repaired from `\lambda_j` to `\lambda_l`).
- Exact 1D and 2D Gaussian pushforwards onto `gaussianReal 0 1` and
  `ProbabilityTheory.bivariateStdGaussian (rowCorr F j l)`, the full Mehler series expansion
  `zetaSecond_eq_tsum`, and the quadratic truncation bound `abs_zetaSecond_sub_first_order_le`.

## Source correspondence

- `main.tex` (Section 3, lines 147–172).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix

namespace Papers.arxiv_2502_04339

/-! ### 1. Gaussian Hermite Kernels -/

section GaussianHermiteKernels

/-- Zeroth Gaussian Hermite kernel `Γ_0(y) = E_{u ~ N(0,1)}[φ(√ρ * u + y)]` (`\label{eq:gamma0}`,
`main.tex:162`). -/
@[expose] def gamma0 (φ : ℝ → ℝ) (ρ y : ℝ) : ℝ :=
  ∫ u, φ (Real.sqrt ρ * u + y) ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Pointwise unfolding lemma for `gamma0`. -/
theorem gamma0_apply (φ : ℝ → ℝ) (ρ y : ℝ) :
    gamma0 φ ρ y = ∫ u, φ (Real.sqrt ρ * u + y) ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- First Gaussian Hermite kernel `Γ_1(y) = E_{u ~ N(0,1)}[φ(√ρ * u + y) * u]`
(`\label{eq:gamma1}`, `main.tex:163`). -/
@[expose] def gamma1 (φ : ℝ → ℝ) (ρ y : ℝ) : ℝ :=
  ∫ u, φ (Real.sqrt ρ * u + y) * u ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Pointwise unfolding lemma for `gamma1`. -/
theorem gamma1_apply (φ : ℝ → ℝ) (ρ y : ℝ) :
    gamma1 φ ρ y = ∫ u, φ (Real.sqrt ρ * u + y) * u ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Second-moment Gaussian kernel `Γ^{(2)}(y) = E_{u ~ N(0,1)}[φ(√ρ * u + y)²]`
(`main.tex:171`). -/
@[expose] def gamma2 (φ : ℝ → ℝ) (ρ y : ℝ) : ℝ :=
  ∫ u, (φ (Real.sqrt ρ * u + y)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1)

/-- Pointwise unfolding lemma for `gamma2`. -/
theorem gamma2_apply (φ : ℝ → ℝ) (ρ y : ℝ) :
    gamma2 φ ρ y = ∫ u, (φ (Real.sqrt ρ * u + y)) ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) :=
  rfl

/-- `gamma0` equals the zeroth `ProbabilityTheory.gaussianHermiteCoeff` of `u ↦ φ(√ρ u + y)`. -/
theorem gamma0_eq_gaussianHermiteCoeff_zero (φ : ℝ → ℝ) (ρ y : ℝ) :
    gamma0 φ ρ y =
      ProbabilityTheory.gaussianHermiteCoeff (fun u ↦ φ (Real.sqrt ρ * u + y)) 0 := by
  rw [gamma0_apply, ProbabilityTheory.gaussianHermiteCoeff_zero]

/-- `gamma1` equals the first `ProbabilityTheory.gaussianHermiteCoeff` of `u ↦ φ(√ρ u + y)`. -/
theorem gamma1_eq_gaussianHermiteCoeff_one (φ : ℝ → ℝ) (ρ y : ℝ) :
    gamma1 φ ρ y =
      ProbabilityTheory.gaussianHermiteCoeff (fun u ↦ φ (Real.sqrt ρ * u + y)) 1 := by
  rw [gamma1_apply, ProbabilityTheory.gaussianHermiteCoeff_one]

/-- `gamma2` is always nonnegative. -/
theorem gamma2_nonneg (φ : ℝ → ℝ) (ρ y : ℝ) : 0 ≤ gamma2 φ ρ y := by
  rw [gamma2_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem gamma0_const (c ρ y : ℝ) : gamma0 (fun _ ↦ c) ρ y = c := by simp [gamma0_apply]

@[simp] theorem gamma1_const (c ρ y : ℝ) : gamma1 (fun _ ↦ c) ρ y = 0 := by
  rw [gamma1_apply, integral_const_mul, ProbabilityTheory.integral_id_gaussianReal, mul_zero]

@[simp] theorem gamma2_const (c ρ y : ℝ) : gamma2 (fun _ ↦ c) ρ y = c ^ 2 := by
  simp [gamma2_apply]

/-- For a bounded measurable function `φ`, `u ↦ φ(√ρ u + y)` belongs to `L²(N(0, 1))`. -/
theorem memLp_two_shift_of_abs_le {φ : ℝ → ℝ} (hφm : Measurable φ) {C : ℝ}
    (hφb : ∀ u, |φ u| ≤ C) (ρ y : ℝ) :
    MemLp (fun u ↦ φ (Real.sqrt ρ * u + y)) 2 (ProbabilityTheory.gaussianReal 0 1) :=
  MemLp.of_bound (hφm.comp (by fun_prop)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hφb _)

/-- If `|φ u| ≤ C` everywhere with `0 ≤ C`, then `|gamma0 φ ρ y| ≤ C`. -/
theorem abs_gamma0_le_of_abs_le {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφb : ∀ u, |φ u| ≤ C)
    (ρ y : ℝ) : |gamma0 φ ρ y| ≤ C := by
  rw [gamma0_apply]; refine abs_integral_le_integral_abs.trans ?_
  by_cases hi : Integrable (fun u ↦ |φ (Real.sqrt ρ * u + y)|)
      (ProbabilityTheory.gaussianReal 0 1)
  · exact (integral_mono hi (integrable_const C) fun _ ↦ hφb _).trans (by simp)
  · simpa [integral_undef hi] using hC

/-- Variance of `u ↦ φ(√ρ u + y)` under `N(0, 1)` equals `Γ^{(2)}(y) - Γ_0(y)²`. -/
theorem variance_shift_eq_gamma2_sub_gamma0_sq {φ : ℝ → ℝ} (ρ y : ℝ)
    (hf : MemLp (fun u ↦ φ (Real.sqrt ρ * u + y)) 2 (ProbabilityTheory.gaussianReal 0 1)) :
    ProbabilityTheory.variance (fun u ↦ φ (Real.sqrt ρ * u + y))
        (ProbabilityTheory.gaussianReal 0 1) =
      gamma2 φ ρ y - gamma0 φ ρ y ^ 2 := by
  rw [ProbabilityTheory.variance_eq_sub hf, gamma2_apply, gamma0_apply]; rfl

/-- Gaussian integration-by-parts formula `Γ_1(y) = √ρ E_{u ~ N(0,1)}[φ'(√ρ u + y)]` for bounded
`C¹` activations with bounded derivative. -/
theorem gamma1_eq_sqrt_mul_integral_deriv {φ : ℝ → ℝ} {A B : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hA : ∀ u, |φ u| ≤ A) (hB : ∀ u, |deriv φ u| ≤ B) (ρ y : ℝ) :
    gamma1 φ ρ y =
      Real.sqrt ρ * ∫ u, deriv φ (Real.sqrt ρ * u + y) ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [gamma1_apply]; simpa [mul_comm, add_comm] using
    TauCeti.Probability.integral_mul_comp_affine_gaussianReal hφ hA hB y (Real.sqrt ρ)

end GaussianHermiteKernels

/-! ### 2. Latent Moments and Bivariate Gaussian Hermite Reduction -/

section LatentMomentsAndMehler

/-- Normalized row projection `(F z)_j / √p` of `z ∈ ℝ^p` along row `j` of `F`. -/
@[expose] def rowProj {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) (z : Fin p → ℝ) : ℝ :=
  (F.mulVec z j) / Real.sqrt p

/-- Pointwise unfolding lemma for `rowProj`. -/
theorem rowProj_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) (z : Fin p → ℝ) :
    rowProj F j z = (F.mulVec z j) / Real.sqrt p := rfl

@[fun_prop]
theorem measurable_rowProj {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) :
    Measurable (rowProj F j) := by
  rw [show rowProj F j = fun z ↦ (∑ k : Fin p, F j k * z k) / Real.sqrt p from
    funext fun z ↦ by simp [rowProj_apply, Matrix.mulVec, dotProduct]]
  fun_prop

/-- Latent projected center `λ_j = (F μ)_j / √p` (`main.tex:150`). -/
@[expose] def lambdaCenter {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (μ : Fin p → ℝ) (j : Fin d) :
    ℝ :=
  rowProj F j μ

/-- Pointwise unfolding lemma for `lambdaCenter`. -/
theorem lambdaCenter_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (μ : Fin p → ℝ) (j : Fin d) :
    lambdaCenter F μ j = rowProj F j μ := rfl

/-- Row correlation `θ_{jl} = (f_jᵀ f_l) / p` (`main.tex:155`). -/
@[expose] def rowCorr {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j l : Fin d) : ℝ :=
  (∑ k : Fin p, F j k * F l k) / p

/-- Pointwise unfolding lemma for `rowCorr`. -/
theorem rowCorr_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j l : Fin d) :
    rowCorr F j l = (∑ k : Fin p, F j k * F l k) / p := rfl

/-- Latent first moment `ζ_j = E_{z ~ N(0, I_p)}[φ(√ρ (f_jᵀ z / √p) + λ_j)]`
(`main.tex:147`). -/
@[expose] def zetaFirst {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (j : Fin d) : ℝ :=
  ∫ z : Fin p → ℝ, φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j)
    ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Pointwise unfolding lemma for `zetaFirst`. -/
theorem zetaFirst_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (j : Fin d) :
    zetaFirst F φ ρ μ j =
      ∫ z : Fin p → ℝ, φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j)
        ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Latent second moment `ζ_{jl} = E_{z ~ N(0, I_p)}[φ(√ρ (f_jᵀ z / √p) + λ_j) *
φ(√ρ (f_lᵀ z / √p) + λ_l)]` (`main.tex:148`, with the second shift repaired from `λ_j` to
`λ_l`). -/
@[expose] def zetaSecond {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (j l : Fin d) : ℝ :=
  ∫ z : Fin p → ℝ,
    φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) *
      φ (Real.sqrt ρ * rowProj F l z + lambdaCenter F μ l)
    ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Pointwise unfolding lemma for `zetaSecond`. -/
theorem zetaSecond_apply {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (j l : Fin d) :
    zetaSecond F φ ρ μ j l =
      ∫ z : Fin p → ℝ,
        φ (Real.sqrt ρ * rowProj F j z + lambdaCenter F μ j) *
          φ (Real.sqrt ρ * rowProj F l z + lambdaCenter F μ l)
        ∂(Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1) := rfl

@[simp] theorem rowProj_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) :
    rowProj F j 0 = 0 := by simp [rowProj_apply, Matrix.mulVec_zero]

@[simp] theorem rowProj_neg {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) (z : Fin p → ℝ) :
    rowProj F j (-z) = -rowProj F j z := by simp [rowProj_apply, Matrix.mulVec_neg, neg_div]

@[simp] theorem lambdaCenter_zero {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d) :
    lambdaCenter F 0 j = 0 := by simp [lambdaCenter_apply]

@[simp] theorem lambdaCenter_neg {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (μ : Fin p → ℝ)
    (j : Fin d) : lambdaCenter F (-μ) j = -lambdaCenter F μ j := by simp [lambdaCenter_apply]

theorem rowCorr_symm {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j l : Fin d) :
    rowCorr F j l = rowCorr F l j := by simp only [rowCorr_apply, mul_comm]

theorem zetaSecond_symm {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) (j l : Fin d) : zetaSecond F φ ρ μ j l = zetaSecond F φ ρ μ l j := by
  simp only [zetaSecond_apply, mul_comm]

/-- Cauchy–Schwarz bound: normalized rows (`‖f_j‖² / p = 1`, `‖f_l‖² / p = 1`) satisfy
`rowCorr F j l ∈ [-1, 1]`. -/
theorem rowCorr_mem_Icc {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {j l : Fin d} (hp : 0 < p)
    (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) (hl : (∑ k : Fin p, F l k ^ 2) / p = 1) :
    rowCorr F j l ∈ Set.Icc (-1 : ℝ) 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) (F j) (F l)
  rw [(div_eq_one_iff_eq hp_pos.ne').mp hj, (div_eq_one_iff_eq hp_pos.ne').mp hl] at hcs
  have hsq : rowCorr F j l ^ 2 ≤ 1 := by
    rw [rowCorr_apply, div_pow, div_le_one (sq_pos_of_pos hp_pos)]; linarith
  exact abs_le.mp (by nlinarith [sq_abs (rowCorr F j l), abs_nonneg (rowCorr F j l)])

/-- Corollary of `rowCorr_mem_Icc`: `|rowCorr F j l| ≤ 1` for unit-normalized rows. -/
theorem abs_rowCorr_le_one {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {j l : Fin d} (hp : 0 < p)
    (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) (hl : (∑ k : Fin p, F l k ^ 2) / p = 1) :
    |rowCorr F j l| ≤ 1 :=
  abs_le.mpr (rowCorr_mem_Icc F hp hj hl)

private lemma rowProj_eq_sum_div {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (j : Fin d)
    (z : Fin p → ℝ) : rowProj F j z = ∑ k : Fin p, (F j k / Real.sqrt p) * z k := by
  rw [rowProj_apply, Matrix.mulVec, dotProduct, sum_div]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Pushforward of `N(0, I_p)` under a unit-norm linear functional `z ↦ ∑ k, v k * z k` is
`N(0, 1)`. -/
theorem map_sum_mul_pi_gaussianReal {p : ℕ} (v : Fin p → ℝ)
    (hv : ∑ k : Fin p, v k ^ 2 = 1) :
    (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun z ↦ ∑ k : Fin p, v k * z k) = ProbabilityTheory.gaussianReal 0 1 := by
  let L : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ k ↦ v k
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one L 0
  have hcov : L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose = 1 := by
    ext i j; fin_cases i; fin_cases j; simpa [L, Matrix.mul_apply, sq] using hv
  have hmean : L.toEuclideanLin (0 : EuclideanSpace ℝ (Fin p)) + 0 = 0 := by simp
  rw [hcov, hmean, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)] at h1
  have hproj := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦
    μ.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) h1
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hproj
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at hproj
  have hlhs : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘
      (fun x ↦ L.toEuclideanLin x + 0) ∘ WithLp.toLp 2) =
      fun z : Fin p → ℝ ↦ ∑ k : Fin p, v k * z k := by ext z; simp [L, Matrix.mulVec, dotProduct]
  have hrhs : ((Measure.pi fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1).map
      ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘ WithLp.toLp 2)) =
      ProbabilityTheory.gaussianReal 0 1 := by
    simpa [Function.eval, Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) 0).map_eq
  rwa [hlhs, hrhs] at hproj

/-- Exact 1D Gaussian pushforward: for `0 < p` and `(∑ k, F j k ^ 2) / p = 1`, the normalized
projection `rowProj F j` pushes `N(0, I_p)` forward to `gaussianReal 0 1`. -/
theorem map_rowProj_eq_gaussianReal {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) {j : Fin d}
    (hp : 0 < p) (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) :
    (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1).map (rowProj F j) =
      ProbabilityTheory.gaussianReal 0 1 := by
  have hv : ∑ k : Fin p, (F j k / Real.sqrt p) ^ 2 = 1 := by
    simp_rw [div_pow, ← sum_div, Real.sq_sqrt (Nat.cast_pos.mpr hp).le, hj]
  rw [show rowProj F j = fun z ↦ ∑ k : Fin p, (F j k / Real.sqrt p) * z k from
    funext (rowProj_eq_sum_div F j)]
  exact map_sum_mul_pi_gaussianReal _ hv

/-- Exact 2D Gaussian pushforward: for `0 < p` and unit-normalized rows `j, l`, the pair
`(rowProj F j, rowProj F l)` pushes `N(0, I_p)` forward to `bivariateStdGaussian (rowCorr F j l)`.
-/
theorem map_rowProj_pair_eq_bivariateStdGaussian {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {j l : Fin d} (hp : 0 < p) (hj : (∑ k : Fin p, F j k ^ 2) / p = 1)
    (hl : (∑ k : Fin p, F l k ^ 2) / p = 1) :
    (Measure.pi fun _ : Fin p ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun z ↦ (rowProj F j z, rowProj F l z)) =
      ProbabilityTheory.bivariateStdGaussian (rowCorr F j l) := by
  let L : Matrix (Fin 2) (Fin p) ℝ :=
    Matrix.of fun i k ↦ if i = 0 then F j k / Real.sqrt p else F l k / Real.sqrt p
  have hS := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one L 0
  have hmean : L.toEuclideanLin (0 : EuclideanSpace ℝ (Fin p)) + 0 = 0 := by simp
  rw [hmean, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at hS
  have hsq_p : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_pos.mpr hp).le
  have hdot : ∀ a b : Fin d, ∑ k : Fin p, (F a k / Real.sqrt p) * (F b k / Real.sqrt p) =
      rowCorr F a b := fun a b ↦ by simp_rw [div_mul_div_comm, ← sum_div, hsq_p]; rfl
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have h00 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 0 0 = 1 := by
    have h0 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 0 0 = rowCorr F j j := by
      simpa [L, Matrix.mul_apply] using hdot j j
    rw [h0, rowCorr_apply]; simp_rw [← sq]; exact hj
  have h11 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 1 1 = 1 := by
    have h1 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 1 1 = rowCorr F l l := by
      simpa [L, Matrix.mul_apply, hne] using hdot l l
    rw [h1, rowCorr_apply]; simp_rw [← sq]; exact hl
  have h01 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 0 1 = rowCorr F j l := by
    simpa [L, Matrix.mul_apply, hne] using hdot j l
  have h10 : (L * (1 : Matrix (Fin p) (Fin p) ℝ) * L.transpose) 1 0 = rowCorr F j l := by
    simpa [L, Matrix.mul_apply, hne, rowCorr_symm F l j] using hdot l j
  have hpair := ProbabilityTheory.map_pair_multivariateGaussian_eq_bivariateStdGaussian
    (rowCorr_mem_Icc F hp hj hl) h00 h11 h01 h10
  have hcomp := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦
    μ.map (fun x ↦ (x 0, x 1))) hS
  rw [hpair, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hcomp
  refine Eq.trans ?_ hcomp; congr 1; ext z : 1
  simp [L, rowProj_eq_sum_div, Matrix.mulVec, dotProduct]

/-- Exact equality `ζ_j = Γ_0(λ_j)` for `0 < p` and unit-normalized row `j` (`main.tex:152`). -/
theorem zetaFirst_eq_gamma0 {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) {j : Fin d} (hp : 0 < p) (hj : (∑ k : Fin p, F j k ^ 2) / p = 1)
    (hf : AEStronglyMeasurable (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j))
      (ProbabilityTheory.gaussianReal 0 1)) :
    zetaFirst F φ ρ μ j = gamma0 φ ρ (lambdaCenter F μ j) := by
  have hmap := map_rowProj_eq_gaussianReal F hp hj
  have hint := integral_map (measurable_rowProj F j).aemeasurable (by rwa [hmap])
  rw [hmap] at hint; simpa [zetaFirst_apply, gamma0_apply, Function.comp_def] using hint.symm

/-- Exact bivariate Gaussian representation of `ζ_{jl}` (`main.tex:153`, repaired). -/
theorem zetaSecond_eq_integral_bivariateStdGaussian {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (φ : ℝ → ℝ) (ρ : ℝ) (μ : Fin p → ℝ) {j l : Fin d} (hp : 0 < p)
    (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) (hl : (∑ k : Fin p, F l k ^ 2) / p = 1)
    (hfj : AEStronglyMeasurable (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j))
      (ProbabilityTheory.gaussianReal 0 1))
    (hfl : AEStronglyMeasurable (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l))
      (ProbabilityTheory.gaussianReal 0 1)) :
    zetaSecond F φ ρ μ j l =
      ∫ q : ℝ × ℝ,
        φ (Real.sqrt ρ * q.1 + lambdaCenter F μ j) *
          φ (Real.sqrt ρ * q.2 + lambdaCenter F μ l)
        ∂(ProbabilityTheory.bivariateStdGaussian (rowCorr F j l)) := by
  have hρ := rowCorr_mem_Icc F hp hj hl
  have hmap := map_rowProj_pair_eq_bivariateStdGaussian F hp hj hl
  have hf1 := hfj.comp_quasiMeasurePreserving
    (ProbabilityTheory.measurePreserving_fst_bivariateStdGaussian
      (rowCorr F j l)).quasiMeasurePreserving
  have hf2 := hfl.comp_quasiMeasurePreserving
    (ProbabilityTheory.measurePreserving_snd_bivariateStdGaussian hρ).quasiMeasurePreserving
  have hint := integral_map
    ((measurable_rowProj F j).prodMk (measurable_rowProj F l)).aemeasurable
    (by rw [hmap]; exact hf1.mul hf2)
  rw [hmap] at hint; simpa [zetaSecond_apply, Function.comp_def] using hint.symm

/-- Exact Mehler–Hermite series expansion of `ζ_{jl}` (`main.tex:155–157`, repaired). -/
theorem zetaSecond_eq_tsum {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ)
    (μ : Fin p → ℝ) {j l : Fin d} (hp : 0 < p)
    (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) (hl : (∑ k : Fin p, F l k ^ 2) / p = 1)
    (hfj : MemLp (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j)) 2
      (ProbabilityTheory.gaussianReal 0 1))
    (hfl : MemLp (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l)) 2
      (ProbabilityTheory.gaussianReal 0 1)) :
    zetaSecond F φ ρ μ j l =
      ∑' k : ℕ,
        ProbabilityTheory.gaussianHermiteCoeff
            (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j)) k *
          ProbabilityTheory.gaussianHermiteCoeff
            (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l)) k /
          (k.factorial : ℝ) * rowCorr F j l ^ k := by
  rw [zetaSecond_eq_integral_bivariateStdGaussian F φ ρ μ hp hj hl hfj.aestronglyMeasurable
    hfl.aestronglyMeasurable]
  exact ProbabilityTheory.integral_mul_bivariateStdGaussian_eq_tsum hfj hfl
    (rowCorr_mem_Icc F hp hj hl)

/-- First-order Mehler–Hermite truncation bound (`main.tex:157`, repaired):
`|ζ_{jl} - (Γ_0(λ_j) Γ_0(λ_l) + θ_{jl} Γ_1(λ_j) Γ_1(λ_l))| ≤ θ_{jl}² √(Var_j · Var_l)`. -/
theorem abs_zetaSecond_sub_first_order_le {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) {j l : Fin d} (hp : 0 < p)
    (hj : (∑ k : Fin p, F j k ^ 2) / p = 1) (hl : (∑ k : Fin p, F l k ^ 2) / p = 1)
    (hfj : MemLp (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j)) 2
      (ProbabilityTheory.gaussianReal 0 1))
    (hfl : MemLp (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l)) 2
      (ProbabilityTheory.gaussianReal 0 1)) :
    |zetaSecond F φ ρ μ j l -
        (gamma0 φ ρ (lambdaCenter F μ j) * gamma0 φ ρ (lambdaCenter F μ l) +
          rowCorr F j l * gamma1 φ ρ (lambdaCenter F μ j) * gamma1 φ ρ (lambdaCenter F μ l))| ≤
      rowCorr F j l ^ 2 *
        Real.sqrt
          (ProbabilityTheory.variance (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j))
              (ProbabilityTheory.gaussianReal 0 1) *
            ProbabilityTheory.variance (fun u ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l))
              (ProbabilityTheory.gaussianReal 0 1)) := by
  set θ : ℝ := rowCorr F j l
  have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := rowCorr_mem_Icc F hp hj hl
  set f := fun u : ℝ ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ j)
  set g := fun u : ℝ ↦ φ (Real.sqrt ρ * u + lambdaCenter F μ l)
  have mp₁ := ProbabilityTheory.measurePreserving_fst_bivariateStdGaussian θ
  have mp₂ := ProbabilityTheory.measurePreserving_snd_bivariateStdGaussian hθ
  have hcov_eq : ProbabilityTheory.covariance (fun p : ℝ × ℝ ↦ f p.1) (fun p : ℝ × ℝ ↦ g p.2)
      (ProbabilityTheory.bivariateStdGaussian θ) =
      zetaSecond F φ ρ μ j l -
        gamma0 φ ρ (lambdaCenter F μ j) * gamma0 φ ρ (lambdaCenter F μ l) := by
    change ProbabilityTheory.covariance (f ∘ Prod.fst) (g ∘ Prod.snd)
      (ProbabilityTheory.bivariateStdGaussian θ) = _
    rw [ProbabilityTheory.covariance_eq_sub (hfj.comp_measurePreserving mp₁)
      (hfl.comp_measurePreserving mp₂)]
    have hm₁ : ∫ q : ℝ × ℝ, (f ∘ Prod.fst) q ∂(ProbabilityTheory.bivariateStdGaussian θ) =
        gamma0 φ ρ (lambdaCenter F μ j) := by
      have h := (integral_map mp₁.aemeasurable
        (by rw [mp₁.map_eq]; exact hfj.aestronglyMeasurable)).symm
      rw [mp₁.map_eq] at h; simpa [gamma0_apply] using h
    have hm₂ : ∫ q : ℝ × ℝ, (g ∘ Prod.snd) q ∂(ProbabilityTheory.bivariateStdGaussian θ) =
        gamma0 φ ρ (lambdaCenter F μ l) := by
      have h := (integral_map mp₂.aemeasurable
        (by rw [mp₂.map_eq]; exact hfl.aestronglyMeasurable)).symm
      rw [mp₂.map_eq] at h; simpa [gamma0_apply] using h
    have hprod := (zetaSecond_eq_integral_bivariateStdGaussian F φ ρ μ hp hj hl
      hfj.aestronglyMeasurable hfl.aestronglyMeasurable).symm
    change (∫ q : ℝ × ℝ, f q.1 * g q.2 ∂(ProbabilityTheory.bivariateStdGaussian θ)) -
        (∫ q : ℝ × ℝ, (f ∘ Prod.fst) q ∂(ProbabilityTheory.bivariateStdGaussian θ)) *
          (∫ q : ℝ × ℝ, (g ∘ Prod.snd) q ∂(ProbabilityTheory.bivariateStdGaussian θ)) = _
    rw [hprod, hm₁, hm₂]
  have hbound := ProbabilityTheory.abs_covariance_bivariateStdGaussian_sub_first_term_le hfj hfl hθ
  rw [hcov_eq, ← gamma1_eq_gaussianHermiteCoeff_one, ← gamma1_eq_gaussianHermiteCoeff_one] at hbound
  refine le_trans (le_of_eq ?_) hbound; congr 1; ring

end LatentMomentsAndMehler

end Papers.arxiv_2502_04339
