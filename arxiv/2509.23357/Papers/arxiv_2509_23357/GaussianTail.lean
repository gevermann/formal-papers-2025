module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Tail Bounds, Taylor Remainders, and Shared Whitening Lemmas

This module formalizes the standard Gaussian tail decay bounds, first- and second-order Laplace
Taylor remainders with mean-value and Lagrange bounds on open balls, Euclidean Hessian and minimum
eigenvalue estimates, and anisotropic Gaussian whitening identities for `arXiv:2509.23357v2`
inside `namespace Papers.«arxiv-2509.23357»`.

## Main declarations

- `gaussianTailG0_nonneg`, `gaussianTailG2_nonneg`, `gaussianTailG0_anti`, `gaussianTailG2_anti`,
  `gaussianTailG0_le_one`, `gaussianTailG0_le`, `gaussianTailG2_le`,
  `gaussianTailG0_mul_abs_log_isBigO`, `gaussianTailG2_mul_abs_log_isBigO`,
  `gaussianTailG0_abs_log_isBigO`, `gaussianTailG2_abs_log_isBigO`,
  `gaussianNormConst_two_mul`, `gaussianNormConst_eq_pow_mul`: explicit upper bounds, polynomial
  decay rates in $\sigma$, and normalizing-constant identities for $\mathrm{G}_0(R)$ and
  $\mathrm{G}_2(R)$.
- `integrable_exp_neg_norm_sq_div_two`, `integral_stdGaussian_eq`,
  `integral_stdGaussian_density_eq_one`, `integrable_norm_sq_mul_exp_neg_norm_sq_div_two`,
  `integral_inner_stdGaussian_density`, `integral_norm_sq_stdGaussian_density`: standard Gaussian
  Lebesgue density expectations and second-moment trace identities.
- `laplaceFirstRemainder`, `abs_laplaceFirstRemainder_le`, `laplaceSecondRemainder`,
  `abs_laplaceSecondRemainder_le`, `laplaceMinGap`, `sub_zero_ge_min_of_notMem_ball`,
  `laplaceMinGap_ge_min`, `hessianMatrix`, `inner_hessianMatrix_toEuclideanLin`,
  `isHermitian_hessianMatrix`, `isSymmetric_hessianMatrix`,
  `posDef_hessianMatrix_of_quadraticGrowth`, `minEigenvalue`, `minEigenvalue_pos_of_posDef`,
  `le_minEigenvalue_iff`, `minEigenvalue_mul_norm_sq_le`, `laplaceSigmaConst`: Taylor remainders
  $\zeta_f, \chi_h$, ball remainder bounds, minimum gap $\gamma_h(\delta)$, Euclidean Hessian
  matrix $\nabla^2 h(x)$, minimum eigenvalue $\lambda_{\min}(\Sigma)$, and normalizing constant
  $Z_\sigma^\Sigma$.
- `mul_abs_log_le_two_sqrt`, `mul_abs_log_cube_le_rpow_quarter`, `abs_exp_neg_sub_one_le_two_mul`,
  `setIntegral_euclideanCLE`, `norm_sqrt_toEuclideanCLM_sq`, `setIntegral_posDef_sqrt`,
  `gaussian_integral_posDef`, `integrable_exp_neg_half_quad`,
  `image_compl_ball_subset_of_le_inner`, `inv_pow_mul_exp_neg_min_isBigO`: shared Gaussian
  whitening, change-of-variables, and decay lemmas reused by the first- and second-order Laplace
  theorems.

## Source correspondence

- Appendix G.3.2, Lemma 26 (`lem:secondMomentGaussianDecay`, lines 2635–2653 of
  `iclr2026_conference_camera.tex` in `arXiv:2509.23357v2`): `gaussianTailG0_le`,
  `gaussianTailG2_le`, `gaussianTailG0_abs_log_isBigO`, `gaussianTailG2_abs_log_isBigO`.
- Appendix E.1, notation, Taylor remainder bounds, and residual gap bound (`eq:remainderBounds`,
  `eq:quadraticGrowth`, `eq:minimumSeparation`, `eq:residualLowerBound`, lines 1316–1369):
  `laplaceFirstRemainder`, `abs_laplaceFirstRemainder_le`, `laplaceSecondRemainder`,
  `abs_laplaceSecondRemainder_le`, `laplaceMinGap`, `laplaceMinGap_ge_min`.
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace
open scoped Topology

noncomputable section

/-! ### 1. Gaussian Tail Bounds and Standard Gaussian Moments -/

/-- The zeroth-moment Gaussian tail $\mathrm{G}_0(R)$ is nonnegative. -/
theorem gaussianTailG0_nonneg (n : ℕ) (R : ℝ) : 0 ≤ gaussianTailG0 n R := by
  rw [gaussianTailG0_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ (Real.exp_pos _).le)

/-- The second-moment Gaussian tail $\mathrm{G}_2(R)$ is nonnegative. -/
theorem gaussianTailG2_nonneg (n : ℕ) (R : ℝ) : 0 ≤ gaussianTailG2 n R := by
  rw [gaussianTailG2_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ by positivity)

/-- Integrability of the unnormalized standard Gaussian kernel $e^{-\|u\|^2/2}$ on
$\mathbb{R}^\iota$. -/
theorem integrable_exp_neg_norm_sq_div_two {ι : Type*} [Fintype ι] :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-‖u‖ ^ 2 / 2)) := by
  classical
  have hpdf := TauCeti.Probability.stdGaussian_eq_withDensity (ι := ι)
  have hlt : ∫⁻ u : EuclideanSpace ℝ ι,
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖u‖ ^ 2 / 2)) < ⊤ := by
    have h1 : (volume.withDensity fun x : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-‖x‖ ^ 2 / 2))) Set.univ < ⊤ := by
      rw [← hpdf]; exact measure_lt_top _ _
    simpa [withDensity_apply _ MeasurableSet.univ] using h1
  have hc : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hint : Integrable (fun u : EuclideanSpace ℝ ι ↦
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ by positivity)).mpr hlt⟩
  refine (hint.const_mul ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2))⁻¹).congr
    (Eventually.of_forall fun u ↦ ?_)
  dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Lebesgue density formula for expectations under the standard Gaussian measure on
$\mathbb{R}^\iota$. -/
theorem integral_stdGaussian_eq {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ u, g u ∂stdGaussian (EuclideanSpace ℝ ι) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ∫ u : EuclideanSpace ℝ ι, g u * Real.exp (-‖u‖ ^ 2 / 2) := by
  classical
  have hpdf := TauCeti.Probability.stdGaussian_eq_withDensity (ι := ι)
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))) volume :=
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1).aemeasurable.congr
      (Eventually.of_forall fun x ↦ by
        simp [TauCeti.Probability.multivariateGaussianPDF_def,
          TauCeti.Probability.multivariateGaussianPDFReal_def])
  rw [hpdf, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hnn : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]; ring

/-- Normalization $(2\pi)^{-\lvert\iota\rvert/2}\int_{\mathbb{R}^\iota} e^{-\|u\|^2/2}\,\mathrm{d}u
= 1$ of the standard Gaussian density. -/
theorem integral_stdGaussian_density_eq_one {ι : Type*} [Fintype ι] :
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (∫ u : EuclideanSpace ℝ ι, Real.exp (-‖u‖ ^ 2 / 2)) = 1 := by
  have h1 : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂stdGaussian (EuclideanSpace ℝ ι) = 1 := by simp
  rw [integral_stdGaussian_eq] at h1; simpa [one_mul] using h1

/-- Integrability of $\|u\|^2 e^{-\|u\|^2/2}$ on $\mathbb{R}^\iota$. -/
theorem integrable_norm_sq_mul_exp_neg_norm_sq_div_two {ι : Type*} [Fintype ι] :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2)) := by
  have hgauss : Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-‖u‖ ^ 2 / 4)) := by
    refine ((integrable_exp_neg_norm_sq_div_two (ι := ι)).comp_smul
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two))).congr (Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
    congr 1; rw [mul_pow, inv_pow, Real.sq_sqrt zero_lt_two.le]; ring_nf
  refine (hgauss.const_mul 4).mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖u‖ ^ 2 ≤ 4 * Real.exp (‖u‖ ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (‖u‖ ^ 2 / 4)]
  calc ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2)
      ≤ 4 * Real.exp (‖u‖ ^ 2 / 4) * Real.exp (-‖u‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 4 * Real.exp (-‖u‖ ^ 2 / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Standard Gaussian quadratic-form trace identity
$(2\pi)^{-\lvert\iota\rvert/2}\int_{\mathbb{R}^\iota} \langle u, M u\rangle
e^{-\|u\|^2/2}\,\mathrm{d}u = \mathrm{tr}(M)$. -/
theorem integral_inner_stdGaussian_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (∫ u : EuclideanSpace ℝ ι, ⟪u, M.toEuclideanLin u⟫ * Real.exp (-‖u‖ ^ 2 / 2)) = M.trace := by
  rw [← integral_stdGaussian_eq]
  have hmem : MemLp id 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) 2 (by norm_num)
  have hcov : TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
    rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have htr := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (stdGaussian (EuclideanSpace ℝ ι)) hmem M
  simp only [integral_id_stdGaussian, sub_zero, hcov, mul_one] at htr
  simpa [real_inner_comm] using htr

/-- Standard Gaussian second-moment identity
$(2\pi)^{-\lvert\iota\rvert/2}\int_{\mathbb{R}^\iota} \|u\|^2 e^{-\|u\|^2/2}\,\mathrm{d}u =
\lvert\iota\rvert$. -/
theorem integral_norm_sq_stdGaussian_density {ι : Type*} [Fintype ι] :
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (∫ u : EuclideanSpace ℝ ι, ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2)) = Fintype.card ι := by
  classical
  have h := integral_inner_stdGaussian_density (1 : Matrix ι ι ℝ)
  simpa [real_inner_self_eq_norm_sq] using h

/-- Antitonicity of $\mathrm{G}_0(R)$ in the radius $R$. -/
theorem gaussianTailG0_anti (n : ℕ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianTailG0 n R₂ ≤ gaussianTailG0 n R₁ := by
  rw [gaussianTailG0_def, gaussianTailG0_def]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integrable_exp_neg_norm_sq_div_two (ι := Fin n)).integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hu h1 ↦ hu (Metric.ball_subset_ball hR h1)))
    (Real.rpow_nonneg (by positivity) _)

/-- Antitonicity of $\mathrm{G}_2(R)$ in the radius $R$. -/
theorem gaussianTailG2_anti (n : ℕ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianTailG2 n R₂ ≤ gaussianTailG2 n R₁ := by
  rw [gaussianTailG2_def, gaussianTailG2_def]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (integrable_norm_sq_mul_exp_neg_norm_sq_div_two (ι := Fin n)).integrableOn
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hu h1 ↦ hu (Metric.ball_subset_ball hR h1)))
    (Real.rpow_nonneg (by positivity) _)

/-- Every zeroth-moment Gaussian tail $\mathrm{G}_0(R)$ is bounded above by $1$. -/
theorem gaussianTailG0_le_one (n : ℕ) (R : ℝ) : gaussianTailG0 n R ≤ 1 := by
  rw [gaussianTailG0_def]
  have hle := setIntegral_le_integral (s := (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ)
    (integrable_exp_neg_norm_sq_div_two (ι := Fin n))
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  calc (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2))
      ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (∫ u : EuclideanSpace ℝ (Fin n), Real.exp (-‖u‖ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by positivity) _)
    _ = 1 := by simpa [Fintype.card_fin] using integral_stdGaussian_density_eq_one (ι := Fin n)

@[simp]
theorem gaussianTailG0_zero {R : ℝ} (hR : 0 < R) : gaussianTailG0 0 R = 0 := by
  rw [gaussianTailG0_def]
  have hball : (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) R)ᶜ = ∅ := by
    ext u; simp [Subsingleton.elim u 0, hR]
  simp [hball]

@[simp]
theorem gaussianTailG2_zero (R : ℝ) : gaussianTailG2 0 R = 0 := by
  rw [gaussianTailG2_def]
  have hzero : ∀ u : EuclideanSpace ℝ (Fin 0), ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2) = 0 := fun u ↦ by
    simp [Subsingleton.elim u 0]
  simp [hzero]

/-- Product-dimension normalizing constant $Z_\sigma^{(2n)} = (Z_\sigma^{(n)})^2$. -/
theorem gaussianNormConst_two_mul (n : ℕ) (σ : ℝ) :
    gaussianNormConst (2 * n) σ = gaussianNormConst n σ ^ 2 := by
  rw [gaussianNormConst_def, gaussianNormConst_def, Nat.cast_mul, Nat.cast_ofNat,
    ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Scaling identity $Z_\sigma^{(k)} = \sigma^k (2\pi)^{k/2}$ for $\sigma > 0$. -/
theorem gaussianNormConst_eq_pow_mul (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    gaussianNormConst k σ = σ ^ k * (2 * Real.pi) ^ ((k : ℝ) / 2) := by
  rw [gaussianNormConst_def, show 2 * Real.pi * σ ^ 2 = (2 * Real.pi) * σ ^ 2 by ring,
    Real.mul_rpow (by positivity) (by positivity)]
  have hpow : (σ ^ 2) ^ ((k : ℝ) / 2) = σ ^ k := by
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
  rw [hpow, mul_comm]

private lemma radial_compl_integral_le {m : ℕ} {R a : ℝ} (ha : 0 < a) (hR : 0 < R)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ r ≥ R, 0 ≤ f r)
    (hf_le : ∀ r ≥ R, r ^ m * f r ≤ r * Real.exp (-a * r ^ 2)) :
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ, f ‖u‖ ≤
      ((m + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) *
        ((1 / (2 * a)) * Real.exp (-a * R ^ 2)) := by
  let g : ℝ → ℝ := (Ici R).indicator f
  have hind : (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R)ᶜ, f ‖u‖) =
      ∫ u : EuclideanSpace ℝ (Fin (m + 1)), g ‖u‖ := by
    rw [← integral_indicator measurableSet_ball.compl]; congr 1 with u
    by_cases hu : R ≤ ‖u‖
    · simp [g, Metric.mem_ball, dist_zero_right, not_lt.mpr hu, hu]
    · simp [g, Metric.mem_ball, dist_zero_right, lt_of_not_ge hu, hu]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  have hderiv : ∀ r ∈ Ici R, HasDerivAt (fun x ↦ -(1 / (2 * a)) * Real.exp (-a * x ^ 2))
      (r * Real.exp (-a * r ^ 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-2 * a * r) r := by
      convert (hasDerivAt_pow 2 r).const_mul (-a) using 1; ring
    convert h1.exp.const_mul (-(1 / (2 * a))) using 1; field_simp
  have hpos : ∀ r ∈ Ioi R, 0 ≤ r * Real.exp (-a * r ^ 2) := fun r hr ↦ by
    have : 0 ≤ r := hR.le.trans (mem_Ioi.mp hr).le; positivity
  have htend : Tendsto (fun x : ℝ ↦ -(1 / (2 * a)) * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ -a * x ^ 2) atTop atBot :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    simpa using (tendsto_exp_atBot.comp h2).const_mul (-(1 / (2 * a)))
  have himp : ∫ r in Ioi R, r * Real.exp (-a * r ^ 2) = (1 / (2 * a)) * Real.exp (-a * R ^ 2) := by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  have hint_rhs : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-a * r ^ 2)) (Ioi R) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hint_le : (∫ y in Ioi (0 : ℝ), y ^ m * g y) ≤ (1 / (2 * a)) * Real.exp (-a * R ^ 2) := by
    rw [← himp, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hae : ∀ᵐ y ∂volume,
        0 ≤ (Ioi (0 : ℝ)).indicator (fun y ↦ y ^ m * g y) y ∧
          (Ioi (0 : ℝ)).indicator (fun y ↦ y ^ m * g y) y ≤
            (Ioi R).indicator (fun r ↦ r * Real.exp (-a * r ^ 2)) y := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton R)] with y hyR
      by_cases hy : R < y
      · have hy0 : 0 < y := hR.trans hy
        simp only [indicator_of_mem (mem_Ioi.mpr hy0), indicator_of_mem (mem_Ioi.mpr hy), g,
          indicator_of_mem (mem_Ici.mpr hy.le)]
        exact ⟨mul_nonneg (pow_nonneg hy0.le m) (hf_nn y hy.le), hf_le y hy.le⟩
      · rcases lt_or_eq_of_le (not_lt.mp hy) with hlt | hy_eq
        · have hgz : g y = 0 := indicator_of_notMem (fun hmem ↦ not_lt_of_ge hmem hlt) f
          have hnot2 : y ∉ Ioi R := hy
          rw [indicator_of_notMem hnot2]
          by_cases hy0 : y ∈ Ioi (0 : ℝ)
          · simp [indicator_of_mem hy0, hgz]
          · simp [indicator_of_notMem hy0]
        · exact False.elim (hyR (mem_singleton_iff.mpr hy_eq))
    have hint_ind := (integrable_indicator_iff measurableSet_Ioi).mpr hint_rhs
    refine integral_mono_ae (hint_ind.mono' ?_ ?_) hint_ind (hae.mono fun _ h ↦ h.2)
    · exact (((measurable_id.pow_const m).mul
        (hf_meas.indicator measurableSet_Ici)).indicator measurableSet_Ioi).aestronglyMeasurable
    · exact hae.mono fun y hy ↦ by rw [Real.norm_of_nonneg hy.1]; exact hy.2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)

private lemma div_sub_one_pow_le_four {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) / ((n : ℝ) - 1)) ^ n ≤ 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn3; · norm_num
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn3) with rfl | hn4; · norm_num
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn4
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hrew : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by field_simp; ring
  have hexp : (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
    calc (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1)
        ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ (n - 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
      _ = Real.exp ((n - 1 : ℕ) * (1 / ((n : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
  have hbase : 1 + 1 / ((n : ℝ) - 1) ≤ 4 / 3 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ n - 1)
    linarith
  rw [show ((n : ℝ) / ((n : ℝ) - 1)) ^ n =
    (1 + 1 / ((n : ℝ) - 1)) * (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) by
    rw [hrew, ← pow_succ', Nat.sub_add_cancel (by omega)]]
  have hnn : 0 ≤ (1 + 1 / ((n : ℝ) - 1)) ^ (n - 1) := by positivity
  nlinarith [Real.exp_one_lt_three]

/-- Upper bound $\mathrm{G}_0(R) \le 2 e^{-R^2 / (2n)}$ on the zeroth-moment standard Gaussian tail
in dimension $n \ge 1$ for $R \ge 0$. -/
theorem gaussianTailG0_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    gaussianTailG0 n R ≤ 2 * Real.exp (-(1 / (2 * (n : ℝ))) * R ^ 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.cast_one]
    by_cases hR1 : R ≤ 1
    · have h1 := gaussianTailG0_le_one 1 R
      have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsqe : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
      have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mpr hlt.le |>.trans_eq' (by norm_num)
      have hmono : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(1 / (2 * (1 : ℝ))) * R ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · push Not at hR1
      rw [gaussianTailG0_def]; simp only [Nat.cast_one]
      have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
        rw [Measure.real, EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin, ENNReal.ofReal_one, one_mul, pow_one, Nat.cast_one]
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
          ENNReal.toReal_ofReal (by positivity)]; field_simp
      have hrad := radial_compl_integral_le (m := 0) (a := 1 / 2) (by norm_num)
        (zero_lt_one.trans hR1) (f := fun r ↦ Real.exp (-r ^ 2 / 2)) (by fun_prop)
        (fun _ _ ↦ (Real.exp_pos _).le) fun r hr ↦ by
          simp only [pow_zero, one_mul]
          calc Real.exp (-r ^ 2 / 2) ≤ r * Real.exp (-r ^ 2 / 2) :=
                le_mul_of_one_le_left (Real.exp_pos _).le (hR1.le.trans hr)
            _ = r * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by congr 2; ring
      simp only [Nat.zero_add, Nat.cast_one, one_mul, hvol] at hrad
      have h2pi : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
      calc (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2))
          ≤ 1 * (2 * ((1 / (2 * (1 / 2 : ℝ))) * Real.exp (-(1 / 2 : ℝ) * R ^ 2))) :=
            mul_le_mul h2pi hrad
              (setIntegral_nonneg measurableSet_ball.compl fun _ _ ↦ (Real.exp_pos _).le)
              zero_le_one
        _ = 2 * Real.exp (-(1 / (2 * (1 : ℝ))) * R ^ 2) := by ring_nf
  · have hn2' : 2 ≤ n := Nat.succ_le_of_lt hn2
    have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2'
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    set t : ℝ := 1 / (2 * (n : ℝ))
    have h1m2t : 1 - 2 * t = ((n : ℝ) - 1) / (n : ℝ) := by simp only [t]; field_simp
    have h1m2t_pos : 0 < 1 - 2 * t := by rw [h1m2t]; positivity
    set s : ℝ := Real.sqrt (1 - 2 * t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1m2t_pos
    have hscal : ∀ u : EuclideanSpace ℝ (Fin n),
        Real.exp (-‖s • u‖ ^ 2 / 2) = Real.exp (-(1 / 2 - t) * ‖u‖ ^ 2) := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, Real.sq_sqrt h1m2t_pos.le]
      congr 1; ring
    have hint_scaled : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(1 / 2 - t) * ‖u‖ ^ 2)) :=
      ((integrable_exp_neg_norm_sq_div_two (ι := Fin n)).comp_smul hs_pos.ne').congr
        (Eventually.of_forall hscal)
    have heval_scaled : ∫ u : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / 2 - t) * ‖u‖ ^ 2) =
        (s ^ n)⁻¹ * (2 * Real.pi) ^ ((n : ℝ) / 2) := by
      have h0 := Measure.integral_comp_smul_of_nonneg
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun v : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖v‖ ^ 2 / 2)) s (hR := hs_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at h0
      have hstd := integral_stdGaussian_density_eq_one (ι := Fin n)
      simp only [Fintype.card_fin] at hstd
      have h2pi_pos : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      rw [← integral_congr_ae (Eventually.of_forall hscal), h0,
        show ∫ u : EuclideanSpace ℝ (Fin n), Real.exp (-‖u‖ ^ 2 / 2) =
          (2 * Real.pi) ^ ((n : ℝ) / 2) by
        rw [← inv_mul_cancel_left₀ h2pi_pos.ne' (∫ u : EuclideanSpace ℝ (Fin n), _), hstd,
          mul_one, ← Real.rpow_neg (by positivity)]; congr 1; ring]
    have hset : (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2)) ≤
        Real.exp (-t * R ^ 2) * ∫ u : EuclideanSpace ℝ (Fin n),
          Real.exp (-(1 / 2 - t) * ‖u‖ ^ 2) := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on (integrable_exp_neg_norm_sq_div_two (ι := Fin n)).integrableOn
        (hint_scaled.const_mul _).integrableOn measurableSet_ball.compl fun u hu ↦ ?_).trans
        (setIntegral_le_integral (hint_scaled.const_mul _)
          (Eventually.of_forall fun _ ↦ by positivity))
      have hRu : R ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_le_sq' (by linarith) hRu, show 0 < t by positivity])
    have hsn : (s ^ n)⁻¹ ≤ 2 := by
      have hsq : ((s ^ n)⁻¹) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [show ((s ^ n)⁻¹) ^ 2 = ((s ^ 2)⁻¹) ^ n by ring, Real.sq_sqrt h1m2t_pos.le, h1m2t,
          inv_div]
        exact (div_sub_one_pow_le_four hn2').trans (by norm_num)
      nlinarith [pow_pos hs_pos n]
    rw [gaussianTailG0_def]
    have hcancel : (2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    calc (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ, Real.exp (-‖u‖ ^ 2 / 2))
        ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
            (Real.exp (-t * R ^ 2) * ((s ^ n)⁻¹ * (2 * Real.pi) ^ ((n : ℝ) / 2))) := by
          rw [← heval_scaled]
          exact mul_le_mul_of_nonneg_left hset (Real.rpow_nonneg (by positivity) _)
      _ = (s ^ n)⁻¹ * Real.exp (-t * R ^ 2) := by
          rw [show (2 * Real.pi) ^ (-(n : ℝ) / 2) *
                (Real.exp (-t * R ^ 2) * ((s ^ n)⁻¹ * (2 * Real.pi) ^ ((n : ℝ) / 2))) =
              (s ^ n)⁻¹ * Real.exp (-t * R ^ 2) *
                ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2)) by ring,
            hcancel, mul_one]
      _ ≤ 2 * Real.exp (-(1 / (2 * (n : ℝ))) * R ^ 2) :=
          mul_le_mul_of_nonneg_right hsn (Real.exp_pos _).le

/-- Upper bound $\mathrm{G}_2(R) \le \frac{2^{2 - n/2}}{\Gamma(n/2)} e^{-R^2 / 4}$ on the
second-moment standard Gaussian tail in dimension $n \ge 1$ for $R \ge 2n$. -/
theorem gaussianTailG2_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 2 * (n : ℝ) ≤ R) :
    gaussianTailG2 n R ≤
      (2 : ℝ) ^ (2 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        Real.exp (-(1 / 4 : ℝ) * R ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set n' : ℕ := m + 1
  have hn_pos : (0 : ℝ) < n' := by exact_mod_cast hn
  have hR_pos : 0 < R := by change 2 * (n' : ℝ) ≤ R at hR; linarith
  have hvol : (n' : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n')) 1) =
      2 * Real.pi ^ ((n' : ℝ) / 2) / Real.Gamma ((n' : ℝ) / 2) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hgam_pos : 0 < Real.Gamma ((n' : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.Gamma_add_one (by positivity), show Real.sqrt Real.pi ^ n' =
      Real.pi ^ ((n' : ℝ) / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring,
      ENNReal.toReal_ofReal (by positivity)]; field_simp
  have hrad := radial_compl_integral_le (m := m) (a := 1 / 4) (by norm_num) hR_pos
    (f := fun r ↦ r ^ 2 * Real.exp (-r ^ 2 / 2)) (by fun_prop) (fun _ _ ↦ by positivity)
    fun r hr_R ↦ by
      have hr : 2 * (n' : ℝ) ≤ r := hR.trans hr_R
      have hr0 : 0 ≤ r := by linarith
      set u : ℝ := r / (2 * (n' : ℝ))
      have hu1 : 1 ≤ u := (le_div_iff₀ (by positivity)).mpr (by linarith)
      set t : ℝ := (n' : ℝ) * u ^ 2
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hsum
      have hr_le_poly : r ≤ 1 + t + t ^ 2 / 2 := by
        rw [show r = 2 * (n' : ℝ) * u by simp only [u]; field_simp]
        rcases eq_or_lt_of_le hn with h1 | hn2
        · have hn1 : (n' : ℝ) = 1 := by exact_mod_cast h1.symm
          simp only [t, hn1, one_mul]; nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2)]
        · have hn2' : (2 : ℝ) ≤ n' := by exact_mod_cast Nat.succ_le_of_lt hn2
          have hu2 : 1 ≤ u ^ 2 := by nlinarith
          have ht2 : 2 ≤ t := by simp only [t]; nlinarith
          have htu : (n' : ℝ) * u ≤ t := by simp only [t]; nlinarith
          nlinarith
      have hrn_le : r ^ n' ≤ Real.exp (r ^ 2 / 4) := by
        have ht_eq : t = r ^ 2 / (4 * (n' : ℝ)) := by simp only [t, u]; field_simp; ring
        calc r ^ n' ≤ (Real.exp (r ^ 2 / (4 * (n' : ℝ)))) ^ n' :=
              pow_le_pow_left₀ hr0 (hr_le_poly.trans (ht_eq ▸ hsum)) n'
          _ = Real.exp ((n' : ℝ) * (r ^ 2 / (4 * (n' : ℝ)))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (r ^ 2 / 4) := by congr 1; field_simp
      calc r ^ m * (r ^ 2 * Real.exp (-r ^ 2 / 2))
          = r * r ^ n' * Real.exp (-r ^ 2 / 2) := by
            rw [show n' = m + 1 from rfl, pow_succ]; ring
        _ ≤ r * Real.exp (r ^ 2 / 4) * Real.exp (-r ^ 2 / 2) := by gcongr
        _ = r * Real.exp (-(1 / 4 : ℝ) * r ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [gaussianTailG2_def]
  have hpi : Real.pi ^ (-(n' : ℝ) / 2) * Real.pi ^ ((n' : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show -(n' : ℝ) / 2 + (n' : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have h2pow : (2 : ℝ) ^ (2 - (n' : ℝ) / 2) = (2 : ℝ) ^ (-(n' : ℝ) / 2) * 4 := by
    rw [show (2 : ℝ) - (n' : ℝ) / 2 = -(n' : ℝ) / 2 + 2 by ring, Real.rpow_add zero_lt_two]
    norm_num
  calc (2 * Real.pi) ^ (-(n' : ℝ) / 2) *
        (∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n')) R)ᶜ,
          ‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2 / 2))
      ≤ (2 * Real.pi) ^ (-(n' : ℝ) / 2) *
          ((2 * Real.pi ^ ((n' : ℝ) / 2) / Real.Gamma ((n' : ℝ) / 2)) *
            ((1 / (2 * (1 / 4 : ℝ))) * Real.exp (-(1 / 4 : ℝ) * R ^ 2))) := by
        rw [← hvol]; exact mul_le_mul_of_nonneg_left hrad (Real.rpow_nonneg (by positivity) _)
    _ = (2 : ℝ) ^ (2 - (n' : ℝ) / 2) / Real.Gamma ((n' : ℝ) / 2) *
          Real.exp (-(1 / 4 : ℝ) * R ^ 2) := by
        rw [Real.mul_rpow zero_le_two Real.pi_pos.le, h2pow]
        calc _ = ((2 : ℝ) ^ (-(n' : ℝ) / 2) * 4 / Real.Gamma ((n' : ℝ) / 2)) *
                (Real.pi ^ (-(n' : ℝ) / 2) * Real.pi ^ ((n' : ℝ) / 2)) *
                Real.exp (-(1 / 4 : ℝ) * R ^ 2) := by ring
          _ = _ := by rw [hpi, mul_one]

/-- Polynomial decay $\mathrm{G}_0(a \lvert\log\sigma\rvert) = O(\sigma^l)$ as $\sigma \to 0^+$ for
any $n \in \mathbb{N}$, $a > 0$, and $l \in \mathbb{N}$. -/
theorem gaussianTailG0_mul_abs_log_isBigO (n : ℕ) {a : ℝ} (ha : 0 < a) (l : ℕ) :
    (fun σ : ℝ ↦ gaussianTailG0 n (a * |Real.log σ|)) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    simp [gaussianTailG0_zero (mul_pos ha (abs_pos.mpr (Real.log_neg hσ.1 hσ.2).ne))]
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    set M : ℝ := max 1 (2 * (n : ℝ) * (l : ℝ) / a ^ 2)
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-M))] with σ hσ
    have hM1 : 1 ≤ M := le_max_left _ _
    have hlog_lt : Real.log σ < -M := by simpa using Real.log_lt_log hσ.1 hσ.2
    have habs : |Real.log σ| = -Real.log σ := abs_of_neg (by linarith)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (gaussianTailG0_nonneg _ _),
      Real.norm_of_nonneg (pow_nonneg hσ.1.le l)]
    have hexp_le : Real.exp (-(1 / (2 * (n : ℝ))) * (a * |Real.log σ|) ^ 2) ≤ σ ^ l := by
      rw [show σ ^ l = Real.exp ((l : ℝ) * Real.log σ) by
        rw [Real.exp_nat_mul, Real.exp_log hσ.1], habs]
      refine Real.exp_le_exp.mpr ?_
      have hmul : 2 * (n : ℝ) * (l : ℝ) ≤ -Real.log σ * a ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos ha)).mp ((le_max_right _ _).trans (by linarith))
      have hquad : 2 * (n : ℝ) * (l : ℝ) * (-Real.log σ) ≤ (a * (-Real.log σ)) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ -Real.log σ)]
      have hdiv : (l : ℝ) * (-Real.log σ) ≤ (1 / (2 * (n : ℝ))) * (a * -Real.log σ) ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact (gaussianTailG0_le hn (mul_nonneg ha.le (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hexp_le zero_le_two)

/-- Polynomial decay $\mathrm{G}_2(a \lvert\log\sigma\rvert) = O(\sigma^l)$ as $\sigma \to 0^+$ for
any $n \in \mathbb{N}$, $a > 0$, and $l \in \mathbb{N}$. -/
theorem gaussianTailG2_mul_abs_log_isBigO (n : ℕ) {a : ℝ} (ha : 0 < a) (l : ℕ) :
    (fun σ : ℝ ↦ gaussianTailG2 n (a * |Real.log σ|)) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [self_mem_nhdsWithin] with σ _; simp
  · set K : ℝ := (2 : ℝ) ^ (2 - (n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)
    refine Asymptotics.IsBigO.of_bound K ?_
    set M : ℝ := max 1 (max (2 * (n : ℝ) / a) (4 * (l : ℝ) / a ^ 2))
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-M))] with σ hσ
    have hM1 : 1 ≤ M := le_max_left _ _
    have hlog_lt : Real.log σ < -M := by simpa using Real.log_lt_log hσ.1 hσ.2
    have habs : |Real.log σ| = -Real.log σ := abs_of_neg (by linarith)
    have hR2n : 2 * (n : ℝ) ≤ a * |Real.log σ| := by
      rw [habs]
      exact (div_le_iff₀ ha).mp (((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith))
        |>.trans_eq (mul_comm _ _)
    rw [Real.norm_of_nonneg (gaussianTailG2_nonneg _ _),
      Real.norm_of_nonneg (pow_nonneg hσ.1.le l)]
    have hexp_le : Real.exp (-(1 / 4 : ℝ) * (a * |Real.log σ|) ^ 2) ≤ σ ^ l := by
      rw [show σ ^ l = Real.exp ((l : ℝ) * Real.log σ) by
        rw [Real.exp_nat_mul, Real.exp_log hσ.1], habs]
      refine Real.exp_le_exp.mpr ?_
      have hmul : 4 * (l : ℝ) ≤ -Real.log σ * a ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos ha)).mp
          (((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith))
      have hquad : 4 * (l : ℝ) * (-Real.log σ) ≤ (a * (-Real.log σ)) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ -Real.log σ)]
      linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact (gaussianTailG2_le hn hR2n).trans (mul_le_mul_of_nonneg_left hexp_le
      (div_nonneg (Real.rpow_nonneg zero_le_two _) (Real.Gamma_pos_of_pos (by positivity)).le))

/-- Polynomial decay $\mathrm{G}_0(\lvert\log\sigma\rvert) = O(\sigma^l)$ as $\sigma \to 0^+$. -/
theorem gaussianTailG0_abs_log_isBigO (n l : ℕ) :
    (fun σ : ℝ ↦ gaussianTailG0 n |Real.log σ|) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ l) := by
  simpa using gaussianTailG0_mul_abs_log_isBigO n zero_lt_one l

/-- Polynomial decay $\mathrm{G}_2(\lvert\log\sigma\rvert) = O(\sigma^l)$ as $\sigma \to 0^+$. -/
theorem gaussianTailG2_abs_log_isBigO (n l : ℕ) :
    (fun σ : ℝ ↦ gaussianTailG2 n |Real.log σ|) =O[𝓝[>] (0 : ℝ)] (fun σ : ℝ ↦ σ ^ l) := by
  simpa using gaussianTailG2_mul_abs_log_isBigO n zero_lt_one l

/-! ### 2. Laplace Method Remainders, Gap Function, and Hessian Matrix -/

/-- First-order Taylor remainder $\zeta_f(z) = f(z) - f(0)$ at the origin. -/
def laplaceFirstRemainder {E : Type*} [Zero E] (f : E → ℝ) (z : E) : ℝ :=
  f z - f 0

/-- Definitional unfolding of `laplaceFirstRemainder`. -/
theorem laplaceFirstRemainder_def {E : Type*} [Zero E] (f : E → ℝ) (z : E) :
    laplaceFirstRemainder f z = f z - f 0 := by
  rfl

@[simp]
theorem laplaceFirstRemainder_zero {E : Type*} [Zero E] (f : E → ℝ) :
    laplaceFirstRemainder f 0 = 0 := by
  simp [laplaceFirstRemainder_def]

/-- Mean-value bound $\lvert\zeta_f(z)\rvert \le C\|z\|$ on an open ball $B_\eta(0)$ when $f$ is
differentiable on $B_\eta(0)$ with $\|\mathrm{d}f(x)\|_{\mathrm{op}} \le C$. -/
theorem abs_laplaceFirstRemainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {η C : ℝ} (hf : DifferentiableOn ℝ f (Metric.ball 0 η))
    (hbound : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ f x‖ ≤ C)
    {z : E} (hz : z ∈ Metric.ball (0 : E) η) :
    |laplaceFirstRemainder f z| ≤ C * ‖z‖ := by
  have hη : 0 < η :=
    (norm_nonneg z).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have hdiff : ∀ x ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ f x := fun x hx ↦
    (hf x hx).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hbound
    (convex_ball (0 : E) η) (Metric.mem_ball_self hη) hz
  simpa [laplaceFirstRemainder_def, Real.norm_eq_abs, sub_zero] using hmv

/-- Second-order Taylor remainder $\chi_h(z) = h(z) - h(0) - \mathrm{d}h(0)(z) -
\frac{1}{2}\mathrm{d}^2 h(0)(z, z)$ at the origin on a real normed space. -/
def laplaceSecondRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (z : E) : ℝ :=
  h z - h 0 - fderiv ℝ h 0 z - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) 0 z z

/-- Definitional unfolding of `laplaceSecondRemainder`. -/
theorem laplaceSecondRemainder_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (z : E) :
    laplaceSecondRemainder h z =
      h z - h 0 - fderiv ℝ h 0 z - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) 0 z z := by
  rfl

/-- Gradient form $\chi_h(z) = h(z) - h(0) - \langle\nabla h(0), z\rangle -
\frac{1}{2}\mathrm{d}^2 h(0)(z, z)$ on any complete real inner product space. -/
theorem laplaceSecondRemainder_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (h : E → ℝ) (z : E) :
    laplaceSecondRemainder h z =
      h z - h 0 - ⟪∇ h 0, z⟫ - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) 0 z z := by
  rw [laplaceSecondRemainder_def, inner_gradient_left]

@[simp]
theorem laplaceSecondRemainder_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) : laplaceSecondRemainder h 0 = 0 := by
  simp [laplaceSecondRemainder_def]

/-- Lagrange Taylor remainder bound $\lvert\chi_h(z)\rvert \le \frac{M}{6}\|z\|^3$ on an open ball
$B_\eta(0)$ when $h \in C^3(B_\eta(0))$ satisfies
$\|\mathrm{d}^3 h(x)\|_{\mathrm{op}} \le M$ on $B_\eta(0)$. -/
theorem abs_laplaceSecondRemainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {η M : ℝ} (hh : ContDiffOn ℝ 3 h (Metric.ball 0 η))
    (hbound : ∀ x ∈ Metric.ball (0 : E) η, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x‖ ≤ M)
    {z : E} (hz : z ∈ Metric.ball (0 : E) η) :
    |laplaceSecondRemainder h z| ≤ (M / 6) * ‖z‖ ^ 3 := by
  have hz_lt : ‖z‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have htz_mem : ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Metric.ball (0 : E) η := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz_lt
  have hh1 : ContDiffOn ℝ 2 (fderiv ℝ h) (Metric.ball 0 η) :=
    hh.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hh2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ h)) (Metric.ball 0 η) :=
    hh1.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hd0 : ∀ y ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ h y := fun y hy ↦
    ((hh.differentiableOn (by norm_num)) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hd1 : ∀ y ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ (fderiv ℝ h) y := fun y hy ↦
    ((hh1.differentiableOn (by norm_num)) y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hd2 : ∀ y ∈ Metric.ball (0 : E) η, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ h)) y :=
    fun y hy ↦ ((hh2.differentiableOn (by norm_num)) y hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)
  let eval₁ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
  let eval₂ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    eval₁.comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) z)
  let γ₀ : ℝ → ℝ := fun t ↦ h (t • z)
  let γ₁ : ℝ → ℝ := fun t ↦ fderiv ℝ h (t • z) z
  let γ₂ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ h) (t • z) z z
  let γ₃ : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (t • z) z z z
  have hsmul : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • z) z t := fun t ↦ by
    simpa using (hasDerivAt_id' t).smul_const z
  have hγ₀_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ₀ (γ₁ t) t := fun t ht ↦
    (hd0 _ (htz_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hsmul t)
  have hγ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ₁ (γ₂ t) t := fun t ht ↦
    eval₁.hasFDerivAt.comp_hasDerivAt t
      ((hd1 _ (htz_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hsmul t))
  have hγ₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ₂ (γ₃ t) t := fun t ht ↦
    eval₂.hasFDerivAt.comp_hasDerivAt t
      ((hd2 _ (htz_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hsmul t))
  let φ : ℝ → ℝ := fun t ↦ γ₀ t - γ₀ 0 - t * γ₁ 0 - (1 / 2 : ℝ) * t ^ 2 * γ₂ 0
  let φ₁ : ℝ → ℝ := fun t ↦ γ₁ t - γ₁ 0 - t * γ₂ 0
  let φ₂ : ℝ → ℝ := fun t ↦ γ₂ t - γ₂ 0
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ₁ t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ γ₀ s - γ₀ 0 - s * γ₁ 0) (γ₁ t - 1 * γ₁ 0) t :=
      ((hγ₀_deriv t ht).sub_const (γ₀ 0)).sub ((hasDerivAt_id' t).mul_const (γ₁ 0))
    have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s ^ 2 * γ₂ 0)
        ((1 / 2 : ℝ) * ((2 : ℕ) * t ^ (2 - 1)) * γ₂ 0) t :=
      ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (γ₂ 0)
    exact (h1.sub h2).congr_deriv (by simp only [φ₁, Nat.cast_ofNat]; ring)
  have hφ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₁ (φ₂ t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ γ₁ s - γ₁ 0) (γ₂ t) t := (hγ₁_deriv t ht).sub_const (γ₁ 0)
    have h2 : HasDerivAt (fun s ↦ s * γ₂ 0) (1 * γ₂ 0) t := (hasDerivAt_id' t).mul_const (γ₂ 0)
    exact (h1.sub h2).congr_deriv (by simp only [φ₂]; ring)
  have hφ₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ₂ (γ₃ t) t := fun t ht ↦
    (hγ₂_deriv t ht).sub_const (γ₂ 0)
  let g₀ : ℝ → ℝ := fun t ↦ (1 / 6 : ℝ) * t ^ 3
  let g₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  have hg₀_deriv : ∀ t : ℝ, HasDerivAt g₀ (g₁ t) t := fun t ↦ by
    convert (hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ) using 1; simp only [g₁]; ring
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ t t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
  obtain ⟨t₁, ht₁, heq₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ₁ zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
    g₀ g₁ (by fun_prop) (fun t _ ↦ hg₀_deriv t)
  obtain ⟨t₂, ht₂, heq₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ₁ φ₂ ht₁.1
    (fun t ht ↦ (hφ₁_deriv t ⟨ht.1, ht.2.trans ht₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ₁_deriv t ⟨ht.1.le, (ht.2.trans ht₁.2).le⟩)
    g₁ id (by fun_prop) (fun t _ ↦ hg₁_deriv t)
  obtain ⟨t₃, ht₃, heq₃⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ₂ γ₃ ht₂.1
    (fun t ht ↦ (hφ₂_deriv t
      ⟨ht.1, ht.2.trans (ht₂.2.trans ht₁.2).le⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ₂_deriv t ⟨ht.1.le, (ht.2.trans (ht₂.2.trans ht₁.2)).le⟩)
    id (fun _ ↦ 1) (by fun_prop) (fun t _ ↦ hasDerivAt_id t)
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hφ₁₀ : φ₁ 0 = 0 := by simp [φ₁]
  have hφ₂₀ : φ₂ 0 = 0 := by simp [φ₂]
  have hg₀₀ : g₀ 0 = 0 := by simp [g₀]
  have hg₀₁ : g₀ 1 = 1 / 6 := by simp [g₀]
  have hg₁₀ : g₁ 0 = 0 := by simp [g₁]
  simp only [hφ₀, hφ₁₀, hφ₂₀, hg₀₀, hg₀₁, hg₁₀, sub_zero, id_eq, mul_one] at heq₁ heq₂ heq₃
  have ht₁_pos : 0 < g₁ t₁ := by simp only [g₁]; positivity [ht₁.1]
  have ht₂_pos : 0 < t₂ := ht₂.1
  have hφ₁_eq : φ₁ t₁ = g₁ t₁ * γ₃ t₃ := by
    nlinarith [heq₂, heq₃]
  have hφ_eq : φ 1 = (1 / 6 : ℝ) * γ₃ t₃ := by
    nlinarith [heq₁, hφ₁_eq]
  have hrem_eq : laplaceSecondRemainder h z = φ 1 := by
    simp [laplaceSecondRemainder_def, φ, γ₀, γ₁, γ₂]
  have ht₃_mem : t₃ ∈ Icc (0 : ℝ) 1 :=
    ⟨ht₃.1.le, (ht₃.2.trans (ht₂.2.trans ht₁.2)).le⟩
  have hγ₃_le : |γ₃ t₃| ≤ M * ‖z‖ ^ 3 := by
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (t₃ • z) z z z‖
        ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (t₃ • z) z z‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ z
      _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (t₃ • z) z‖ * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg z)
      _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) (t₃ • z)‖ * ‖z‖) * ‖z‖) * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg z))
            (norm_nonneg z)
      _ ≤ ((M * ‖z‖) * ‖z‖) * ‖z‖ := by
          gcongr; exact hbound (t₃ • z) (htz_mem t₃ ht₃_mem)
      _ = M * ‖z‖ ^ 3 := by ring
  rw [hrem_eq, hφ_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  linarith

/-- Minimum gap $\gamma_h(\delta) = \inf_{z \in V \setminus B_\delta(0)} (h(z) - h(0))$ outside the
open ball of radius $\delta$ around $0$. -/
def laplaceMinGap {E : Type*} [PseudoMetricSpace E] [Zero E]
    (h : E → ℝ) (V : Set E) (δ : ℝ) : ℝ :=
  sInf ((fun z ↦ h z - h 0) '' (V \ Metric.ball 0 δ))

/-- Definitional unfolding of `laplaceMinGap`. -/
theorem laplaceMinGap_def {E : Type*} [PseudoMetricSpace E] [Zero E]
    (h : E → ℝ) (V : Set E) (δ : ℝ) :
    laplaceMinGap h V δ = sInf ((fun z ↦ h z - h 0) '' (V \ Metric.ball 0 δ)) := by
  rfl

/-- Pointwise gap lower bound $h(z) - h(0) \ge \min\{c\delta^2, \Delta\}$ for
$z \in V \setminus B_\delta(0)$ under local quadratic growth and outside separation. -/
theorem sub_zero_ge_min_of_notMem_ball {E : Type*} [SeminormedAddCommGroup E]
    {h : E → ℝ} {V : Set E} {η c Δ δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hquad : ∀ z ∈ Metric.ball (0 : E) η, c * ‖z‖ ^ 2 ≤ h z - h 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E) η, Δ ≤ h z - h 0)
    {z : E} (hz : z ∈ V \ Metric.ball (0 : E) δ) :
    min (c * δ ^ 2) Δ ≤ h z - h 0 := by
  by_cases hzη : z ∈ Metric.ball (0 : E) η
  · have hnorm : δ ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    exact (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hnorm) hc).trans (hquad z hzη))
  · exact (min_le_right _ _).trans (hsep z ⟨hz.1, hzη⟩)

/-- Under local quadratic growth $h(z) - h(0) \ge c\|z\|^2$ on $B_\eta(0)$ and minimum separation
$h(z) - h(0) \ge \Delta$ on $V \setminus B_\eta(0)$, if $V \setminus B_\delta(0)$ is nonempty then
$\gamma_h(\delta) \ge \min\{c\delta^2, \Delta\}$. -/
theorem laplaceMinGap_ge_min {E : Type*} [SeminormedAddCommGroup E]
    {h : E → ℝ} {V : Set E} {η c Δ δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hquad : ∀ z ∈ Metric.ball (0 : E) η, c * ‖z‖ ^ 2 ≤ h z - h 0)
    (hsep : ∀ z ∈ V \ Metric.ball (0 : E) η, Δ ≤ h z - h 0)
    (hne : (V \ Metric.ball (0 : E) δ).Nonempty) :
    min (c * δ ^ 2) Δ ≤ laplaceMinGap h V δ := by
  rw [laplaceMinGap_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact sub_zero_ge_min_of_notMem_ball hc hδ hquad hsep hz

/-- Euclidean Hessian matrix $\nabla^2 h(x) \in \mathbb{R}^{k \times k}$ with entries
$\mathrm{d}^2 h(x)(e_i, e_j)$. -/
def hessianMatrix {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    hessianMatrix h x =
      Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ h) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

/-- Bilinear evaluation identity $\langle v, \nabla^2 h(x) w\rangle = \mathrm{d}^2 h(x)(v, w)$ on
$\mathbb{R}^k$. -/
theorem inner_hessianMatrix_toEuclideanLin {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin k)) :
    ⟪v, (hessianMatrix h x).toEuclideanLin w⟫ = fderiv ℝ (fderiv ℝ h) x v w := by
  have hv : v = ∑ i : Fin k, v i • EuclideanSpace.single i 1 := by
    ext i; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hw : w = ∑ j : Fin k, w j • EuclideanSpace.single j 1 := by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_rhs => rw [hv, hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, hessianMatrix_def, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Hermitian symmetry of `hessianMatrix h x` when $h$ is $C^2$ at $x$. -/
theorem isHermitian_hessianMatrix {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hh : ContDiffAt ℝ 2 h x) :
    (hessianMatrix h x).IsHermitian := by
  have hsymm : IsSymmSndFDerivAt ℝ h x := hh.isSymmSndFDerivAt (by simp)
  ext i j
  simpa [hessianMatrix_def] using hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Transpose symmetry of `hessianMatrix h x` when $h$ is $C^2$ at $x$. -/
theorem isSymmetric_hessianMatrix {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {x : EuclideanSpace ℝ (Fin k)} (hh : ContDiffAt ℝ 2 h x) :
    (hessianMatrix h x).IsSymm :=
  (isHermitian_hessianMatrix hh).isSymm

/-- Local quadratic growth $h(z) - h(0) \ge c\|z\|^2$ near a critical point $\nabla h(0) = 0$ of a
$C^2$ function with cubic remainder bound implies $\langle w, \nabla^2 h(0) w\rangle \ge 2c\|w\|^2$
and positive definiteness of $\nabla^2 h(0)$. -/
theorem posDef_hessianMatrix_of_quadraticGrowth {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {η C c : ℝ} (hh : ContDiffAt ℝ 2 h 0) (hgrad : ∇ h 0 = 0)
    (hη : 0 < η) (hC : 0 ≤ C) (hc : 0 < c)
    (hrem : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η,
      |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3)
    (hquad : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η, c * ‖z‖ ^ 2 ≤ h z - h 0) :
    (∀ w : EuclideanSpace ℝ (Fin k),
      (2 * c) * ‖w‖ ^ 2 ≤ ⟪w, (hessianMatrix h 0).toEuclideanLin w⟫) ∧
      (hessianMatrix h 0).PosDef := by
  have hlow : ∀ w : EuclideanSpace ℝ (Fin k),
      (2 * c) * ‖w‖ ^ 2 ≤ ⟪w, (hessianMatrix h 0).toEuclideanLin w⟫ := by
    intro w
    by_cases hw : w = 0; · simp [hw]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t : ℝ := min (η / (2 * ‖w‖)) (ε / (2 * C * ‖w‖ ^ 3 + 1))
    have ht_pos : 0 < t := lt_min (div_pos hη (by positivity)) (div_pos hε (by positivity))
    have hmem : t • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖w‖ ≤ (η / (2 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hwn.le
        _ = η / 2 := by field_simp [hwn.ne']
        _ < η := half_lt_self hη
    have hq := hquad (t • w) hmem
    have hr := (abs_le.mp (hrem (t • w) hmem)).2
    have hexp := laplaceSecondRemainder_eq_inner_gradient h (t • w)
    rw [hgrad, inner_zero_left, sub_zero, ← inner_hessianMatrix_toEuclideanLin] at hexp
    simp only [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, map_smul,
      inner_smul_left, inner_smul_right, conj_trivial] at hq hr hexp
    have hdiv : 2 * c * ‖w‖ ^ 2 ≤
        ⟪w, (hessianMatrix h 0).toEuclideanLin w⟫ + t * (2 * C * ‖w‖ ^ 3) := by
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos; nlinarith
    have hstep : t * (2 * C * ‖w‖ ^ 3) < ε := by
      calc t * (2 * C * ‖w‖ ^ 3) < t * (2 * C * ‖w‖ ^ 3 + 1) := by nlinarith
        _ ≤ (ε / (2 * C * ‖w‖ ^ 3 + 1)) * (2 * C * ‖w‖ ^ 3 + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  refine ⟨hlow, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hessianMatrix hh, fun x hx ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have heq : ⟪w, (hessianMatrix h 0).toEuclideanLin w⟫ =
      star x ⬝ᵥ ((hessianMatrix h 0) *ᵥ x) := by
    simp [w, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [← heq]; exact lt_of_lt_of_le (by positivity) (hlow w)

/-- Minimum eigenvalue $\lambda_{\min}(S)$ of a symmetric $k \times k$ matrix $S$ in dimension
$k \ge 1$. -/
def minEigenvalue {k : ℕ} (hk : 1 ≤ k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) hS.eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {k : ℕ} (hk : 1 ≤ k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) :
    minEigenvalue hk hS =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        hS.eigenvalues := by
  rfl

/-- Positivity $\lambda_{\min}(S) > 0$ for positive definite $S$ when $k \ge 1$. -/
theorem minEigenvalue_pos_of_posDef {k : ℕ} (hk : 1 ≤ k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) : 0 < minEigenvalue hk hS.isHermitian := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  intro i _; exact hS.eigenvalues_pos i

/-- Rayleigh-quotient characterization $c \le \lambda_{\min}(S) \iff \forall w,\;
c\|w\|^2 \le \langle w, S w\rangle$ for symmetric $S$ in dimension $k \ge 1$. -/
theorem le_minEigenvalue_iff {k : ℕ} (hk : 1 ≤ k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) {lamMin : ℝ} :
    lamMin ≤ minEigenvalue hk hS ↔
      ∀ w : EuclideanSpace ℝ (Fin k), lamMin * ‖w‖ ^ 2 ≤ ⟪w, S.toEuclideanLin w⟫ := by
  rw [minEigenvalue_def, Finset.le_inf'_iff]
  constructor
  · intro hle w
    have heig : ∀ j : Fin k, S.toEuclideanLin (hS.eigenvectorBasis j) =
        (hS.eigenvalues j : ℝ) • hS.eigenvectorBasis j := fun j ↦ by
      ext i; simpa [Matrix.toLpLin_apply] using congrFun (hS.mulVec_eigenvectorBasis j) i
    simpa [real_inner_comm] using LinearMap.le_re_inner_of_eigenbasis S.toEuclideanLin
      hS.eigenvectorBasis heig (s := Set.univ) (c := lamMin)
      (fun j _ ↦ hle j (Finset.mem_univ j)) (x := w) (by simp)
  · intro hle j _
    let v := hS.eigenvectorBasis j
    have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.1 j
    have hv_eq : S.toEuclideanLin v = hS.eigenvalues j • v := by
      ext i; simpa [v, Matrix.toLpLin_apply] using congrFun (hS.mulVec_eigenvectorBasis j) i
    have h1 := hle v
    rwa [hv_eq, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
      mul_one] at h1

/-- Pointwise quadratic lower bound $\lambda_{\min}(S)\|w\|^2 \le \langle w, S w\rangle$ for
symmetric $S$ in dimension $k \ge 1$. -/
theorem minEigenvalue_mul_norm_sq_le {k : ℕ} (hk : 1 ≤ k) {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsHermitian) (w : EuclideanSpace ℝ (Fin k)) :
    minEigenvalue hk hS * ‖w‖ ^ 2 ≤ ⟪w, S.toEuclideanLin w⟫ :=
  (le_minEigenvalue_iff hk hS).mp le_rfl w

/-- Anisotropic Gaussian normalizing constant $Z_\sigma^S = Z_\sigma / \sqrt{\det S}$. -/
def laplaceSigmaConst {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (σ : ℝ) : ℝ :=
  gaussianNormConst k σ / Real.sqrt S.det

/-- Definitional unfolding of `laplaceSigmaConst`. -/
theorem laplaceSigmaConst_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (σ : ℝ) :
    laplaceSigmaConst S σ = gaussianNormConst k σ / Real.sqrt S.det := by
  rfl

/-- Positivity of $Z_\sigma^S$ when $S$ is positive definite and $\sigma \neq 0$. -/
theorem laplaceSigmaConst_pos {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef)
    {σ : ℝ} (hσ : σ ≠ 0) : 0 < laplaceSigmaConst S σ :=
  div_pos (gaussianNormConst_pos k hσ) (Real.sqrt_pos.mpr hS.det_pos)

/-! ### 3. Shared Gaussian Whitening and Decay Lemmas -/

/-- Elementary bound $\sigma\lvert\log\sigma\rvert \le 2\sqrt{\sigma}$ on $(0, 1)$. -/
theorem mul_abs_log_le_two_sqrt {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    σ * |Real.log σ| ≤ 2 * Real.sqrt σ := by
  rw [abs_of_neg (Real.log_neg hσ0 hσ1)]
  set u : ℝ := (Real.sqrt σ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (Real.sqrt_pos.mpr hσ0)
  have hlog_u : -Real.log σ ≤ 2 * u := by
    rw [show -Real.log σ = Real.log (u ^ 2) by
      simp [u, inv_pow, Real.sq_sqrt hσ0.le, Real.log_inv], Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  calc σ * -Real.log σ ≤ σ * (2 * u) := mul_le_mul_of_nonneg_left hlog_u hσ0.le
    _ = 2 * (Real.sqrt σ * Real.sqrt σ * (Real.sqrt σ)⁻¹) := by
        simp only [u]; rw [Real.mul_self_sqrt hσ0.le]; ring
    _ = 2 * Real.sqrt σ := by rw [mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hσ0).ne']

/-- Elementary bound $\sigma\lvert\log\sigma\rvert^3 \le 64\,\sigma^{1/4}$ on $(0, 1)$. -/
theorem mul_abs_log_cube_le_rpow_quarter {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    σ * |Real.log σ| ^ 3 ≤ 64 * σ ^ (1 / 4 : ℝ) := by
  rw [abs_of_neg (Real.log_neg hσ0 hσ1)]
  set u : ℝ := σ ^ (-(1 / 4 : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hσ0 _
  have hu4 : u ^ 4 = σ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]; norm_num; exact Real.rpow_neg_one σ
  have hlog_u : -Real.log σ ≤ 4 * u := by
    rw [show -Real.log σ = Real.log (u ^ 4) by rw [hu4, Real.log_inv],
      Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  calc σ * (-Real.log σ) ^ 3 ≤ σ * (4 * u) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_neg hσ0 hσ1]) hlog_u 3)
          hσ0.le
    _ = 64 * (σ ^ (1 : ℝ) * (σ ^ (-(1 / 4 : ℝ))) ^ (3 : ℕ)) := by
        simp only [u, Real.rpow_one]; ring
    _ = 64 * σ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (σ ^ _), ← Real.rpow_mul hσ0.le, ← Real.rpow_add hσ0]; norm_num

/-- Exponential linearization bound $\lvert e^{-x} - 1\rvert \le 2\lvert x\rvert$ for
$\lvert x\rvert \le \log 2$. -/
theorem abs_exp_neg_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ Real.log 2) :
    |Real.exp (-x) - 1| ≤ 2 * |x| := by
  have hx1 : |-x| ≤ 1 := by
    rw [abs_neg]; exact hx.trans (Real.log_two_lt_d9.le.trans (by norm_num))
  simpa [abs_neg] using Real.abs_exp_sub_one_le hx1

/-- Linear change-of-variables formula for Lebesgue set integrals under an invertible continuous
linear equivalence on $\mathbb{R}^\iota$. -/
theorem setIntegral_euclideanCLE {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (s : Set (EuclideanSpace ℝ ι)) (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ w in s, g w =
      |LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹ *
        ∫ u in A '' s, g (A.symm u) := by
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := A.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] _))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume)
      (f := (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
      A.toLinearEquiv.isUnit_det'.ne_zero
  have heq := setIntegral_map_equiv e (fun u ↦ g (A.symm u)) (e '' s)
    (μ := (volume : Measure (EuclideanSpace ℝ ι)))
  have hpre : e ⁻¹' (e '' s) = s := e.preimage_image s
  have hcomp : ∀ w, A.symm (e w) = w := A.symm_apply_apply
  simp_rw [hpre, hcomp] at heq
  rw [← heq, show e '' s = A '' s from rfl, hmap, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

/-- Quadratic-form identity $\|S^{1/2} w\|^2 = \langle w, S w\rangle$ for positive semidefinite
$S$. -/
theorem norm_sqrt_toEuclideanCLM_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (w : EuclideanSpace ℝ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w‖ ^ 2 = ⟪w, S.toEuclideanLin w⟫ := by
  have hR_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hRR : (CFC.sqrt S)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt S = S := by
    rw [mul_one, hR_herm.eq, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have hid : (CFC.sqrt S).toEuclideanLin w =
      (1 : Matrix ι ι ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin w) := by simp
  rw [← real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
  conv_lhs => rhs; rw [hid]
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S) (1 : Matrix ι ι ℝ) w, hRR]

/-- Whitening substitution $u = S^{1/2} w$ for anisotropic Gaussian set integrals. -/
theorem setIntegral_posDef_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (s : Set (EuclideanSpace ℝ ι))
    (g : EuclideanSpace ℝ ι → ℝ) :
    let hdetR : (CFC.sqrt S).det ≠ 0 := by
      have h1 : (CFC.sqrt S).det = Real.sqrt S.det := by simpa using hS.posSemidef.det_sqrt
      rw [h1]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'
    let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetR
    Real.sqrt S.det * (∫ w in s, g w * Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) =
      ∫ u in A '' s, g (A.symm u) * Real.exp (-‖u‖ ^ 2 / 2) := by
  intro hdetR A
  have hdetR_eq : (CFC.sqrt S).det = Real.sqrt S.det := by simpa using hS.posSemidef.det_sqrt
  have hdet_pos : 0 < Real.sqrt S.det := Real.sqrt_pos.mpr hS.det_pos
  have hdetA : |LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] _)| = Real.sqrt S.det := by
    rw [Matrix.det_toEuclideanCLE, hdetR_eq, abs_of_pos hdet_pos]
  rw [setIntegral_euclideanCLE A s, hdetA, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hAu : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (A.symm u) = u := by
    rw [← Matrix.coe_toEuclideanCLE (CFC.sqrt S) hdetR]; exact A.apply_symm_apply u
  rw [← norm_sqrt_toEuclideanCLM_sq hS.posSemidef (A.symm u), hAu]; congr 2; ring

/-- Normalization $\sqrt{\det S}(2\pi)^{-\lvert\iota\rvert/2}\int_{\mathbb{R}^\iota}
e^{-\frac{1}{2}\langle w, S w\rangle}\,\mathrm{d}w = 1$ for positive definite $S$. -/
theorem gaussian_integral_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Real.sqrt S.det * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (∫ w : EuclideanSpace ℝ ι, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) = 1 := by
  have h1 := setIntegral_posDef_sqrt hS Set.univ (fun _ ↦ 1)
  simp only [setIntegral_univ, one_mul, image_univ, EquivLike.range_eq_univ] at h1
  calc Real.sqrt S.det * (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (∫ w, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫))
      = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
          (Real.sqrt S.det * ∫ w, Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) := by ring
    _ = 1 := by rw [h1, integral_stdGaussian_density_eq_one]

/-- Integrability of the anisotropic Gaussian kernel $e^{-\frac{1}{2}\langle w, S w\rangle}$ for
positive definite $S$. -/
theorem integrable_exp_neg_half_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪w, S.toEuclideanLin w⟫)) := by
  have hdetR : (CFC.sqrt S).det ≠ 0 := by
    have h1 : (CFC.sqrt S).det = Real.sqrt S.det := by simpa using hS.posSemidef.det_sqrt
    rw [h1]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetR
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := A.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] _))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume)
      (f := (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
      A.toLinearEquiv.isUnit_det'.ne_zero
  have hint_u : Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-‖u‖ ^ 2 / 2))
      (Measure.map e volume) := by
    rw [hmap]
    exact (integrable_exp_neg_norm_sq_div_two (ι := ι)).smul_measure ENNReal.ofReal_ne_top
  refine ((integrable_map_equiv e
    (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-‖u‖ ^ 2 / 2))).mp hint_u).congr
    (Eventually.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  have hAw : e w = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w := by
    change A w = _; rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply]
  rw [hAw, norm_sqrt_toEuclideanCLM_sq hS.posSemidef w]; congr 1; ring

/-- Complement-ball image inclusion $S^{1/2}(B_\beta(0)^{\mathrm{c}}) \subseteq
B_{\sqrt{\lambda_{\min}}\beta}(0)^{\mathrm{c}}$ under $\lambda_{\min}\|w\|^2 \le
\langle w, S w\rangle$. -/
theorem image_compl_ball_subset_of_le_inner {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {lamMin β : ℝ} (hlamMin : 0 < lamMin) (hβ : 0 < β)
    (hlam : ∀ w : EuclideanSpace ℝ (Fin k), lamMin * ‖w‖ ^ 2 ≤ ⟪w, S.toEuclideanLin w⟫)
    (hdetR : (CFC.sqrt S).det ≠ 0) :
    Matrix.toEuclideanCLE (CFC.sqrt S) hdetR '' (Metric.ball 0 β)ᶜ ⊆
      (Metric.ball 0 (Real.sqrt lamMin * β))ᶜ := by
  let A := Matrix.toEuclideanCLE (CFC.sqrt S) hdetR
  rintro _ ⟨w, hw, rfl⟩
  have hw_le : β ≤ ‖w‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have hAw_sq : ‖A w‖ ^ 2 = ⟪w, S.toEuclideanLin w⟫ := by
    rw [show A w = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) w by
      rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply],
      norm_sqrt_toEuclideanCLM_sq hS.posSemidef w]
  have hlow_Aw : (Real.sqrt lamMin * β) ^ 2 ≤ ‖A w‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlamMin.le, hAw_sq]
    exact (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hw_le) hlamMin.le).trans (hlam w)
  have hnorm_Aw : Real.sqrt lamMin * β ≤ ‖A w‖ := by
    nlinarith [norm_nonneg (A w), mul_pos (Real.sqrt_pos.mpr hlamMin) hβ]
  rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hnorm_Aw

/-- Super-polynomial decay $\sigma^{-m} \exp(-\min\{c(\log\sigma)^2, \Delta/\sigma^2\}) =
O(\sigma\lvert\log\sigma\rvert^3)$ as $\sigma \to 0^+$ for any $m \in \mathbb{N}$ and
$c, \Delta > 0$. -/
theorem inv_pow_mul_exp_neg_min_isBigO (m : ℕ) {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    (fun σ : ℝ ↦ (σ ^ m)⁻¹ * Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2))) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  set c₀ : ℝ := min c Δ
  have hc₀ : 0 < c₀ := lt_min hc hΔ
  set M : ℝ := max 1 (((m : ℝ) + 1) / c₀)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-M))] with σ hσ
  have hM1 : 1 ≤ M := le_max_left _ _
  have hlog_lt : Real.log σ < -M := by simpa using Real.log_lt_log hσ.1 hσ.2
  have habs : |Real.log σ| = -Real.log σ := abs_of_neg (by linarith)
  have hlog_le_inv : Real.log σ ^ 2 ≤ 1 / σ ^ 2 := by
    have h1 : -Real.log σ ≤ σ⁻¹ := by
      rw [← Real.log_inv]; linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hσ.1)]
    simpa [inv_pow, one_div] using sq_le_sq' (by linarith) h1
  have hmin_ge : c₀ * (-Real.log σ) ^ 2 ≤ min (c * Real.log σ ^ 2) (Δ / σ ^ 2) :=
    le_min (by nlinarith [min_le_left c Δ])
      (by calc c₀ * (-Real.log σ) ^ 2 ≤ Δ * Real.log σ ^ 2 := by nlinarith [min_le_right c Δ]
            _ ≤ Δ / σ ^ 2 := by simpa [div_eq_mul_inv] using
              mul_le_mul_of_nonneg_left hlog_le_inv hΔ.le)
  have hmul : (m : ℝ) + 1 ≤ -Real.log σ * c₀ :=
    (div_le_iff₀ hc₀).mp ((le_max_right _ _).trans (by linarith))
  have hquad : ((m : ℝ) + 1) * (-Real.log σ) ≤ c₀ * (-Real.log σ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ -Real.log σ)]
  have hexp_bound : (σ ^ m)⁻¹ * Real.exp (-min (c * Real.log σ ^ 2) (Δ / σ ^ 2)) ≤ σ := by
    rw [show (σ ^ m)⁻¹ = Real.exp (-(m : ℝ) * Real.log σ) by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hσ.1], ← Real.exp_add]
    conv_rhs => rw [(Real.exp_log hσ.1).symm]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hσ.1.le m)) (Real.exp_pos _).le),
    Real.norm_of_nonneg (mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)), one_mul]
  exact hexp_bound.trans (le_mul_of_one_le_right hσ.1.le
    (by rw [habs]; exact one_le_pow₀ (by linarith)))

end

end Papers.arxiv_2509_23357
