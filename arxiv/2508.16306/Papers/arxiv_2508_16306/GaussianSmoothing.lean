module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nishant Jain, Tong Zhang, "A Sharp
   KL-Convergence Analysis for Diffusion Models under Minimal Assumptions", arXiv:2508.16306
   (v1), https://arxiv.org/abs/2508.16306v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16306.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Smoothing, Tweedie Identities, Moment Bounds, and Rescaled FPE (`arXiv:2508.16306v1`)

This module establishes the analytical and probabilistic properties of the forward
Ornstein–Uhlenbeck and rescaled Gaussian-smoothed processes under standard Lean axioms, without
any moment assumptions on the data distribution `pData`:

1. Pushforward and `withDensity` bridges between `(p_t, s)` and `(q_t, s_r)`.
2. Joint space-time smoothness (`ContDiffOn ℝ ∞` on `(0, ∞) × ℝ^d`), differentiation under the
   data integral, Bayes posterior disintegration, standardized Gaussian residual law, and the
   rescaled Fokker–Planck equation.
3. Tweedie identities for the rescaled score, Jacobian, and density Laplacian (`Lemma A.5`,
   `Lemma A.6`, and `Lemma A.14`).
4. Chi-squared / Gaussian moment bounds (`Lemma A.7`) and score / Jacobian moment bounds
   (`Lemma A.8`), including sharp fourth-moment and combined Jacobian–quartic bounds.
5. Reusable integration-by-parts and zero-divergence identities against `rescaledDensity`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Topology ContDiff
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2508_16306

/-! ### Isotropic Gaussian Kernel Helpers -/

/-- Isotropic Gaussian density `(2 π v)^{-d / 2} exp(-‖z - y‖^2 / (2 v))` on `ℝ^d`. -/
def gaussPDF (d : ℕ) (v : ℝ) (y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * v))

theorem gaussPDF_def (d : ℕ) (v : ℝ) (y z : EuclideanSpace ℝ (Fin d)) :
    gaussPDF d v y z =
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * v)) := by
  rfl

/-- Positive semidefiniteness of `v • I_d` for `0 ≤ v`. -/
private theorem posSemidef_smul_one {d : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hv

/-- Positive definiteness of `v • I_d` for `0 < v`. -/
private theorem posDef_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hv

/-- Determinant of `v • I_d` is `v ^ d`. -/
private theorem det_smul_one {d : ℕ} (v : ℝ) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det = v ^ d := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

/-- Inverse of `v • I_d` for `0 < v` is `v⁻¹ • I_d`. -/
theorem inv_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ hv.ne', one_smul]

/-- Identification of `TauCeti.Probability.multivariateGaussianPDFReal` with `gaussPDF` for
isotropic covariance `v • I_d`. -/
theorem isotropicGaussianPDFReal_eq {d : ℕ} {v : ℝ} (hv : 0 < v)
    (m z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m
      (v • (1 : Matrix (Fin d) (Fin d) ℝ)) z = gaussPDF d v m z := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, gaussPDF]
  simp only [Fintype.card_fin, det_smul_one, inv_smul_one hv]
  have hv_rpow : (v ^ d) ^ (-(1 : ℝ) / 2) = v ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_natCast v d, ← Real.rpow_mul hv.le]; ring_nf
  have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hv.le]
  have hquad : ⟪z - m, (v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (z - m)⟫ =
      v⁻¹ * ‖z - m‖ ^ 2 := by
    have hlin : (v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (z - m) = v⁻¹ • (z - m) := by
      simp
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hv_rpow, hpi, hquad]; congr 2; ring

/-- Identification of `gaussPDF d v m z` with `TauCeti.heatKernel (v / 2) (z - m)`. -/
theorem gaussPDF_eq_heatKernel {d : ℕ} (v : ℝ) (m z : EuclideanSpace ℝ (Fin d)) :
    gaussPDF d v m z = TauCeti.heatKernel (v / 2) (z - m) := by
  rw [gaussPDF, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]; congr 2 <;> ring_nf

/-- Strict positivity of `gaussPDF` for `0 < v`. -/
theorem gaussPDF_pos {d : ℕ} {v : ℝ} (hv : 0 < v) (m z : EuclideanSpace ℝ (Fin d)) :
    0 < gaussPDF d v m z := by
  rw [gaussPDF]; positivity

/-- Joint Borel measurability of `(y, z) ↦ multivariateGaussianPDFReal (c • y) (v • I_d) z`. -/
theorem measurable_isotropicGaussianPDFReal {d : ℕ} {v : ℝ} (hv : 0 < v) (c : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal (c • p.1)
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussPDF d v (c • p.1) p.2) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gaussPDF d v (c • p.1) p.2) =
      fun p ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2 - c • p.1‖ ^ 2 / (2 * v)) from
      funext fun p ↦ gaussPDF_def d v (c • p.1) p.2]
    fun_prop
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal (c • p.1)
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) =
      fun p ↦ gaussPDF d v (c • p.1) p.2 from
    funext fun p ↦ isotropicGaussianPDFReal_eq hv (c • p.1) p.2]
  exact hcont.measurable

private theorem isotropicGaussianPDFReal_le {d : ℕ} {v : ℝ} (hv : 0 < v)
    (m z : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal m
      (v • (1 : Matrix (Fin d) (Fin d) ℝ)) z ≤ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) := by
  rw [isotropicGaussianPDFReal_eq hv, gaussPDF]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Integrability of `y ↦ multivariateGaussianPDFReal (c • y) (v • I_d) z` under any finite
measure `μ`. -/
theorem integrable_isotropicGaussianPDFReal_left {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal (c • y)
      (v • (1 : Matrix (Fin d) (Fin d) ℝ)) z) μ := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d v (c • y) z) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussPDF d v (c • y) z) =
      fun y ↦ (2 * Real.pi * v) ^ (-(d : ℝ) / 2) * Real.exp (-‖z - c • y‖ ^ 2 / (2 * v)) from
      funext fun y ↦ gaussPDF_def d v (c • y) z]
    fun_prop
  have heq : (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal (c • y)
      (v • (1 : Matrix (Fin d) (Fin d) ℝ)) z) = fun y ↦ gaussPDF d v (c • y) z :=
    funext fun y ↦ isotropicGaussianPDFReal_eq hv (c • y) z
  rw [heq]
  refine Integrable.of_bound hcont.aestronglyMeasurable ((2 * Real.pi * v) ^ (-(d : ℝ) / 2))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (gaussPDF_pos hv _ _).le, ← isotropicGaussianPDFReal_eq hv]
  exact isotropicGaussianPDFReal_le hv (c • y) z

private theorem pow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ N * Real.exp (-(c * r ^ 2)) ≤
      (N.factorial : ℝ) / Real.sqrt c ^ N * Real.exp (Real.sqrt c + 1 / 4) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hpow := Real.pow_div_factorial_le_exp (Real.sqrt c * (1 + r)) (by positivity) N
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hpow
  have hsq : Real.sqrt c * (1 + r) - c * r ^ 2 ≤ Real.sqrt c + 1 / 4 := by
    nlinarith [sq_nonneg (Real.sqrt c * r - 1 / 2), Real.sq_sqrt hc.le]
  have hexp : Real.exp (Real.sqrt c * (1 + r)) * Real.exp (-(c * r ^ 2)) ≤
      Real.exp (Real.sqrt c + 1 / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(c * r ^ 2))).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hsc N)]
  calc
    (1 + r) ^ N * Real.exp (-(c * r ^ 2)) * Real.sqrt c ^ N
      = (Real.sqrt c ^ N * (1 + r) ^ N) * Real.exp (-(c * r ^ 2)) := by ring
    _ ≤ (Real.exp (Real.sqrt c * (1 + r)) * (N.factorial : ℝ)) * Real.exp (-(c * r ^ 2)) := hmul
    _ = (N.factorial : ℝ) * (Real.exp (Real.sqrt c * (1 + r)) * Real.exp (-(c * r ^ 2))) := by
      ring
    _ ≤ (N.factorial : ℝ) * Real.exp (Real.sqrt c + 1 / 4) :=
      mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)

/-- Uniform polynomial-Gaussian decay bound `(1 + ‖y - z‖)^N gaussPDF d v y z ≤ C(d, v, N)`. -/
theorem norm_pow_mul_gaussPDF_le {d : ℕ} {v : ℝ} (hv : 0 < v) (N : ℕ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖y - z‖) ^ N * gaussPDF d v y z ≤
      (2 * Real.pi * v) ^ (-(d : ℝ) / 2) *
        ((N.factorial : ℝ) / Real.sqrt (2 * v)⁻¹ ^ N *
          Real.exp (Real.sqrt (2 * v)⁻¹ + 1 / 4)) := by
  rw [gaussPDF, norm_sub_rev y z, ← mul_assoc, mul_comm ((1 + _) ^ N), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show -‖z - y‖ ^ 2 / (2 * v) = -((2 * v)⁻¹ * ‖z - y‖ ^ 2) by ring]
  exact pow_mul_exp_neg_sq_le (by positivity) N ‖z - y‖ (norm_nonneg _)

/-! ### Section 1: Scaling and `withDensity` Bridges -/

/-- Rescaled marginal `q_t` as the pushforward of `p_t` under `x ↦ e^t x` for `0 ≤ t`. -/
theorem rescaledMarginal_eq_map_ouMarginal {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : 0 ≤ t) :
    rescaledMarginal pData t = (ouMarginal pData t).map (fun x ↦ Real.exp t • x) := by
  rw [rescaledMarginal_def, ouMarginal_def,
    Measure.map_bind (Kernel.measurable _).aemeasurable (by fun_prop)]
  congr 1; ext y : 1
  rw [rescaledOUKernel_apply, forwardOUKernel_apply]
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (Real.exp (-t) • y) (posSemidef_smul_one (ouVariance_nonneg ht)) 0 (Real.exp t)
  simp only [zero_add, smul_smul, ← Real.exp_add] at hmap
  have hexp2 : Real.exp t ^ 2 * ouVariance t = rescaledVariance t := by
    rw [sq, ← Real.exp_add, show t + t = 2 * t by ring, ← rescaledVariance_eq_exp_mul_ouVariance]
  rw [show t + -t = 0 by ring, Real.exp_zero, one_smul, hexp2] at hmap
  exact hmap.symm

/-- Forward OU marginal `p_t` as the pushforward of `q_t` under `z ↦ e^{-t} z` for `0 ≤ t`. -/
theorem ouMarginal_eq_map_rescaledMarginal {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : 0 ≤ t) :
    ouMarginal pData t = (rescaledMarginal pData t).map (fun z ↦ Real.exp (-t) • z) := by
  rw [rescaledMarginal_eq_map_ouMarginal pData ht, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : ((fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t) • z) ∘
      fun x ↦ Real.exp t • x) = id := by ext x; simp [smul_smul, ← Real.exp_add]
  rw [hid, Measure.map_id]

/-- Nonnegativity of `rescaledDensity`. -/
theorem rescaledDensity_nonneg {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ rescaledDensity pData t z := by
  rw [rescaledDensity_def]
  exact integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Nonnegativity of `ouDensity`. -/
theorem ouDensity_nonneg {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ouDensity pData t x := by
  rw [ouDensity_def]
  exact integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Strict positivity of `rescaledDensity` at positive times for any probability measure `pData`. -/
theorem rescaledDensity_pos {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    0 < rescaledDensity pData t z := by
  rw [rescaledDensity_def]
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hint : Integrable (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z) pData := by
    simpa using integrable_isotropicGaussianPDFReal_left pData hv 1 z
  have hpos : ∀ y, 0 < TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z := fun y ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos (by rw [det_smul_one]; positivity) y z
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hpos y).le) hint]
  have hsupp : Function.support (fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal y
      (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z) = univ :=
    eq_univ_iff_forall.mpr fun y ↦ (hpos y).ne'
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Pointwise change-of-variables identity `p_t(x) = e^{dt} q_t(e^t x)` for `0 < t`. -/
theorem ouDensity_eq_exp_mul_rescaledDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ouDensity pData t x =
      Real.exp ((d : ℝ) * t) * rescaledDensity pData t (Real.exp t • x) := by
  rw [ouDensity_def, rescaledDensity_def, ← integral_const_mul]
  congr 1; ext y
  rw [isotropicGaussianPDFReal_eq (ouVariance_pos ht),
    isotropicGaussianPDFReal_eq (rescaledVariance_pos ht), gaussPDF, gaussPDF]
  have hv : rescaledVariance t = Real.exp (2 * t) * ouVariance t :=
    rescaledVariance_eq_exp_mul_ouVariance t
  have hnorm : ‖Real.exp t • x - y‖ ^ 2 = Real.exp (2 * t) * ‖x - Real.exp (-t) • y‖ ^ 2 := by
    have hsub : Real.exp t • x - y = Real.exp t • (x - Real.exp (-t) • y) := by
      rw [smul_sub, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mul_pow, ← Real.exp_nat_mul]
    norm_num
  have hexp_arg : -‖Real.exp t • x - y‖ ^ 2 / (2 * rescaledVariance t) =
      -‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t) := by
    rw [hnorm, hv]; have := (Real.exp_pos (2 * t)).ne'; field_simp
  have hpref : (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) =
      Real.exp ((d : ℝ) * t) * (2 * Real.pi * rescaledVariance t) ^ (-(d : ℝ) / 2) := by
    have hou_pos : 0 < ouVariance t := ouVariance_pos ht
    rw [hv, show 2 * Real.pi * (Real.exp (2 * t) * ouVariance t) =
        Real.exp (2 * t) * (2 * Real.pi * ouVariance t) by ring,
      Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, ← mul_assoc,
      ← Real.exp_add, show (d : ℝ) * t + 2 * t * (-(d : ℝ) / 2) = 0 by ring, Real.exp_zero, one_mul]
  rw [hexp_arg, hpref, mul_assoc]

/-- Strict positivity of `ouDensity` at positive times for any probability measure `pData`. -/
theorem ouDensity_pos {d : ℕ} (pData : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure pData] {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    0 < ouDensity pData t x := by
  rw [ouDensity_eq_exp_mul_rescaledDensity pData ht]
  exact mul_pos (Real.exp_pos _) (rescaledDensity_pos pData ht _)

/-- Lebesgue `withDensity` representation of `rescaledMarginal pData t` for `0 < t`. -/
theorem rescaledMarginal_eq_withDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    rescaledMarginal pData t =
      volume.withDensity (fun z ↦ ENNReal.ofReal (rescaledDensity pData t z)) := by
  have hv : 0 < rescaledVariance t := rescaledVariance_pos ht
  have hjoint : Measurable (Function.uncurry fun y z : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) := by
    convert ENNReal.measurable_ofReal.comp (measurable_isotropicGaussianPDFReal hv 1) using 1
    ext ⟨y, z⟩; dsimp; rw [one_smul]
  ext s hs
  rw [rescaledMarginal_def, Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    withDensity_apply _ hs]
  have hker : ∀ y, rescaledOUKernel d t y s =
      ∫⁻ z in s, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal y
        (rescaledVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) z) ∂volume := fun y ↦ by
    rw [rescaledOUKernel_apply,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one hv),
      withDensity_apply _ hs, TauCeti.Probability.multivariateGaussianPDF_def]
  simp_rw [hker]
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rw [rescaledDensity_def, ofReal_integral_eq_lintegral_ofReal
    (by simpa using integrable_isotropicGaussianPDFReal_left pData hv 1 z)
    (Filter.Eventually.of_forall fun _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]

/-- Lebesgue `withDensity` representation of `ouMarginal pData t` for `0 < t`. -/
theorem ouMarginal_eq_withDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ouMarginal pData t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouDensity pData t x)) := by
  have hv : 0 < ouVariance t := ouVariance_pos ht
  have hjoint : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal (Real.exp (-t) • y)
        (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) x)) :=
    ENNReal.measurable_ofReal.comp (measurable_isotropicGaussianPDFReal (d := d) hv (Real.exp (-t)))
  ext s hs
  rw [ouMarginal_def, Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    withDensity_apply _ hs]
  have hker : ∀ y, forwardOUKernel d t y s =
      ∫⁻ x in s, ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal
        (Real.exp (-t) • y) (ouVariance t • (1 : Matrix (Fin d) (Fin d) ℝ)) x) ∂volume := fun y ↦ by
    rw [forwardOUKernel_apply,
      TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_smul_one hv),
      withDensity_apply _ hs, TauCeti.Probability.multivariateGaussianPDF_def]
  simp_rw [hker]
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [ouDensity_def, ofReal_integral_eq_lintegral_ofReal
    (integrable_isotropicGaussianPDFReal_left pData hv (Real.exp (-t)) x)
    (Filter.Eventually.of_forall fun _ ↦
      TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]

private theorem gradient_apply_eq_coordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f z i = coordDeriv i f z := by
  have h := EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1 (gradient f z)
  simp only [conj_trivial, one_mul] at h
  rw [← h, gradient, InnerProductSpace.toDual_symm_apply, coordDeriv_def]

/-- Forward score `s(t, x)` in terms of the rescaled score `s_r(t, e^t x)` (`s(t,x) = e^t s_r`). -/
theorem score_eq_exp_smul_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    score pData t x = Real.exp t • rescaledScore pData t (Real.exp t • x) := by
  ext i
  rw [score_def, rescaledScore_def, PiLp.smul_apply, smul_eq_mul,
    gradient_apply_eq_coordDeriv, gradient_apply_eq_coordDeriv, coordDeriv_def, coordDeriv_def]
  have hlog : (fun w ↦ Real.log (ouDensity pData t w)) =
      fun w ↦ (d : ℝ) * t + Real.log (rescaledDensity pData t (Real.exp t • w)) := by
    ext w
    rw [ouDensity_eq_exp_mul_rescaledDensity pData ht,
      Real.log_mul (Real.exp_pos _).ne' (rescaledDensity_pos pData ht _).ne', Real.log_exp]
  rw [hlog, fderiv_const_add]
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp t) (Real.exp_pos t).ne')
  change fderiv ℝ ((fun z ↦ Real.log (rescaledDensity pData t z)) ∘ L) x
      (EuclideanSpace.single i 1) = _
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun z ↦ Real.log (rescaledDensity pData t z)) (Real.exp t • x)
    (Real.exp t • EuclideanSpace.single i 1) = _
  rw [map_smul, smul_eq_mul]

/-- Rescaled score `s_r(t, z)` in terms of the forward OU score `s(t, e^{-t} z)`
(`main.tex`, line 489). -/
theorem rescaledScore_eq_exp_smul_score {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) :
    rescaledScore pData t z = Real.exp (-t) • score pData t (Real.exp (-t) • z) := by
  have hz : Real.exp t • (Real.exp (-t) • z) = z := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [score_eq_exp_smul_rescaledScore pData ht (Real.exp (-t) • z), hz, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-! ### Section 2: Joint Smoothness, Posterior Law, and Rescaled Fokker–Planck Equation -/

private theorem exists_norm_iteratedFDeriv_eventuallyConst_le {d : ℕ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c₀ r : ℝ} (c : ℝ)
    (hconst : ∀ s, r < dist s c₀ → φ s = c) (i : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i (fun q ↦ φ q.1) q‖ ≤ A := by
  let K : Set ℝ := Metric.closedBall c₀ r
  have hcont : Continuous (fun t ↦ ‖iteratedFDeriv ℝ i φ t‖) :=
    (hφ.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall c₀ r).exists_bound_of_continuousOn hcont.continuousOn
  let A : ℝ := max (max 0 M) ‖iteratedFDeriv ℝ i (fun _ : ℝ ↦ c) 0‖
  have hA0 : 0 ≤ A := le_trans (le_max_left 0 M) (le_max_left _ _)
  have hφ_t : ∀ t : ℝ, ‖iteratedFDeriv ℝ i φ t‖ ≤ A := fun t ↦ by
    by_cases htK : t ∈ K
    · exact (Real.le_norm_self _).trans
        ((hM t htK).trans ((le_max_right 0 M).trans (le_max_left _ _)))
    · have heq : φ =ᶠ[𝓝 t] fun _ ↦ c := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds htK] with s hs
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hs
        exact hconst s hs
      rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [norm_iteratedFDeriv_zero]; dsimp only [A]; rw [norm_iteratedFDeriv_zero]
        exact le_max_right (max 0 M) ‖c‖
      · rw [iteratedFDeriv_const_of_ne hi, Pi.zero_apply, norm_zero]; exact hA0
  let Lfst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hfst_op : ‖Lfst‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Lfst, Prod.norm_def]
  refine ⟨A, hA0, fun q ↦ ?_⟩
  change ‖iteratedFDeriv ℝ i (φ ∘ Lfst) q‖ ≤ A
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : ∀ m : ℕ, ∏ _ : Fin m, ‖Lfst‖ ≤ 1 := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Fin.prod_univ_succ]; nlinarith [hfst_op, norm_nonneg Lfst]
  exact (mul_le_mul (hφ_t q.1) (hprod i) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hA0).trans_eq
    (mul_one A)

/-- Smooth clamped Gaussian density kernel on `(a, b) × ℝ^d` with uniformly bounded derivatives
of all orders. -/
theorem exists_norm_iteratedFDeriv_clamped_le {d : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ G ∧
      (∀ t ∈ Ioo a b, ∀ w : EuclideanSpace ℝ (Fin d),
        G (t, w) = gaussPDF d (rescaledVariance t) 0 w) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ n G q‖ ≤ C := by
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2, (b - a) / 2 + a / 2, by linarith, by linarith⟩
  let vχ : ℝ → ℝ := fun t ↦ 1 + χ t * (rescaledVariance t - 1)
  have hvχ_smooth : ContDiff ℝ ∞ vχ := by
    have hr : ContDiff ℝ ∞ rescaledVariance := by
      rw [show rescaledVariance = fun t ↦ Real.exp (2 * t) - 1 from funext rescaledVariance_def]
      fun_prop
    exact contDiff_const.add (χ.contDiff.mul (hr.sub contDiff_const))
  have hvχ_eq : ∀ t ∈ Ioo a b, vχ t = rescaledVariance t := fun t ht ↦ by
    have hmem : t ∈ Metric.closedBall ((a + b) / 2) χ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -((b - a) / 2) ≤ _ ∧ _ ≤ (b - a) / 2
      exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
    simp [vχ, χ.one_of_mem_closedBall hmem]
  let vmin : ℝ := min 1 (rescaledVariance (a / 2))
  let vmax : ℝ := max 1 (rescaledVariance (b + a / 2))
  have hvmin_pos : 0 < vmin := lt_min zero_lt_one (rescaledVariance_pos (by linarith))
  have hvχ_bounds : ∀ t, vmin ≤ vχ t ∧ vχ t ≤ vmax := fun t ↦ by
    by_cases hdist : χ.rOut ≤ dist t ((a + b) / 2)
    · simp [vχ, χ.zero_of_le_dist hdist, vmin, vmax]
    · push Not at hdist
      have hrOut : χ.rOut = (b - a) / 2 + a / 2 := rfl
      rw [hrOut, Real.dist_eq, abs_lt] at hdist
      have hv_lo : vmin ≤ rescaledVariance t :=
        (min_le_right _ _).trans (by
          rw [rescaledVariance_def, rescaledVariance_def]
          linarith [Real.exp_le_exp.mpr (by linarith [hdist.1] : 2 * (a / 2) ≤ 2 * t)])
      have hv_hi : rescaledVariance t ≤ vmax :=
        le_trans (by
          rw [rescaledVariance_def, rescaledVariance_def]
          linarith [Real.exp_le_exp.mpr (by linarith [hdist.2] : 2 * t ≤ 2 * (b + a / 2))])
          (le_max_right _ _)
      constructor <;> dsimp only [vχ] <;>
        nlinarith [χ.nonneg (x := t), χ.le_one (x := t), min_le_left 1 (rescaledVariance (a / 2)),
          le_max_left 1 (rescaledVariance (b + a / 2))]
  have hvχ_pos : ∀ t, 0 < vχ t := fun t ↦ hvmin_pos.trans_le (hvχ_bounds t).1
  let α : ℝ → ℝ := fun t ↦ (2 * Real.pi * vχ t) ^ (-(d : ℝ) / 2)
  let β : ℝ → ℝ := fun t ↦ (2 * vχ t)⁻¹
  have hα_smooth : ContDiff ℝ ∞ α :=
    (contDiff_const.mul hvχ_smooth).rpow_const_of_ne fun t ↦ by have := hvχ_pos t; positivity
  have hβ_smooth : ContDiff ℝ ∞ β :=
    (contDiff_const.mul hvχ_smooth).inv fun t ↦ by have := hvχ_pos t; positivity
  let u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ β q.1 * ‖q.2‖ ^ 2
  let g : ℝ → ℝ := fun r ↦ Real.exp (-r)
  let G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ α q.1 * g (u q)
  have hu_smooth : ContDiff ℝ ∞ u :=
    (hβ_smooth.comp contDiff_fst).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hg_smooth : ContDiff ℝ ∞ g := Real.contDiff_exp.comp contDiff_neg
  refine ⟨G, (hα_smooth.comp contDiff_fst).mul (hg_smooth.comp hu_smooth), fun t ht w ↦ ?_,
    fun n ↦ ?_⟩
  · simp only [G, g, u, α, β, hvχ_eq t ht, gaussPDF, sub_zero]; congr 2; ring
  · have hα_comp : ∀ i : ℕ, ∃ A : ℝ, 0 ≤ A ∧
        ∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i (fun q ↦ α q.1) q‖ ≤ A :=
      exists_norm_iteratedFDeriv_eventuallyConst_le hα_smooth (c₀ := (a + b) / 2) (r := χ.rOut)
        ((2 * Real.pi) ^ (-(d : ℝ) / 2)) fun s hs ↦ by simp [α, vχ, χ.zero_of_le_dist hs.le]
    have hβ_comp : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i (fun q ↦ β q.1) q‖ ≤ B :=
      exists_norm_iteratedFDeriv_eventuallyConst_le hβ_smooth (c₀ := (a + b) / 2) (r := χ.rOut)
        (2 : ℝ)⁻¹ fun s hs ↦ by simp [β, vχ, χ.zero_of_le_dist hs.le]
    let Lsnd := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have hsnd_op : ‖Lsnd‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Lsnd, Prod.norm_def]
    have hnsq : ∀ j : ℕ, ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j (fun q ↦ ‖q.2‖ ^ 2) q‖ ≤ (2 : ℝ) ^ j * (1 + ‖q.2‖) ^ 2 := by
      intro j q
      have hLj : ∀ k : ℕ, ‖iteratedFDeriv ℝ k Lsnd q‖ ≤ 1 + ‖q.2‖ := by
        intro k; cases k with
        | zero => simp [Lsnd]
        | succ k =>
          rw [← norm_iteratedFDeriv_fderiv,
            show fderiv ℝ (Lsnd : ℝ × EuclideanSpace ℝ (Fin d) → _) = fun _ ↦ Lsnd from
              funext fun _ ↦ Lsnd.fderiv]
          cases k with
          | zero =>
            rw [norm_iteratedFDeriv_zero]
            exact hsnd_op.trans (by linarith [norm_nonneg q.2])
          | succ m =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
            linarith [norm_nonneg q.2]
      have heq_inner : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖q.2‖ ^ 2) =
          fun q ↦ innerSL ℝ (Lsnd q) (Lsnd q) := by ext p; simp [Lsnd]
      rw [heq_inner]
      have hB_le : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ]
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun y ↦ by
            simpa [mul_comm] using abs_real_inner_le_norm x y
      refine ((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one
        Lsnd.contDiff Lsnd.contDiff q (N := ∞) (by simp) hB_le).trans ?_
      calc
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i Lsnd q‖ *
            ‖iteratedFDeriv ℝ (j - i) Lsnd q‖
          ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (1 + ‖q.2‖) * (1 + ‖q.2‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hc : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hLj i) hc) (hLj (j - i))
              (norm_nonneg _) (mul_nonneg hc (by linarith [norm_nonneg q.2]))
        _ = ((∑ i ∈ Finset.range (j + 1), j.choose i : ℕ) : ℝ) * (1 + ‖q.2‖) ^ 2 := by
            rw [Nat.cast_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (2 : ℝ) ^ j * (1 + ‖q.2‖) ^ 2 := by
            rw [Nat.sum_range_choose j, Nat.cast_pow, Nat.cast_ofNat]
    choose A hA0 hA using hα_comp
    choose B hB0 hB using hβ_comp
    let U_const : ℕ → ℝ := fun k ↦
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * (2 : ℝ) ^ (k - j)
    have hu_bound : ∀ k : ℕ, ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ k u q‖ ≤ U_const k * (1 + ‖q.2‖) ^ 2 := fun k q ↦ by
      refine (norm_iteratedFDeriv_mul_le (hβ_smooth.comp contDiff_fst)
        ((contDiff_norm_sq ℝ).comp contDiff_snd) q (N := ∞) (n := k) (by simp)).trans ?_
      rw [show U_const k * (1 + ‖q.2‖) ^ 2 = ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * B j * ((2 : ℝ) ^ (k - j) * (1 + ‖q.2‖) ^ 2) by
        simp only [U_const, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc : (0 : ℝ) ≤ k.choose j := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB j q) hc)
        (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hnsq (k - j) q) (mul_nonneg hc (hB0 j)))
    let M_u : ℝ := 1 + ∑ k ∈ Finset.range (n + 1), U_const k
    have hU_nn : ∀ k, 0 ≤ U_const k := fun k ↦
      Finset.sum_nonneg fun j _ ↦ by have := hB0 j; positivity
    have hMu_ge : ∀ k ≤ n, U_const k ≤ M_u := fun k hk ↦ by
      have hle := Finset.single_le_sum (fun j _ ↦ hU_nn j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    have hg_deriv : ∀ j : ℕ, ∀ r : ℝ, ‖iteratedFDeriv ℝ j g r‖ = Real.exp (-r) := by
      intro j r
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have hiter : ∀ m : ℕ, iteratedDeriv m g = fun x ↦ (-1 : ℝ) ^ m * Real.exp (-x) := by
        intro m; induction m with
        | zero => ext x; simp [g]
        | succ m ih =>
          ext x; rw [iteratedDeriv_succ, ih]
          have hd : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ m * Real.exp (-y))
              ((-1 : ℝ) ^ m * (Real.exp (-x) * (-1))) x :=
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul ((-1 : ℝ) ^ m)
          rw [hd.deriv]; ring
      rw [hiter j, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    let c₀ : ℝ := (2 * vmax)⁻¹
    have hc₀_pos : 0 < c₀ := by have := (hvχ_pos a).trans_le (hvχ_bounds a).2; positivity
    let E_bound : ℕ → ℝ := fun m ↦
      (m.factorial : ℝ) * M_u ^ m *
        ((2 * m).factorial / Real.sqrt c₀ ^ (2 * m) * Real.exp (Real.sqrt c₀ + 1 / 4))
    have hgu_bound : ∀ m ≤ n, ∀ q : ℝ × EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ m (g ∘ u) q‖ ≤ E_bound m := fun m hm q ↦ by
      let Dq : ℝ := M_u * (1 + ‖q.2‖) ^ 2
      have hMu_one : 1 ≤ M_u := by
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1)) ↦ hU_nn j]
      have hDq_one : 1 ≤ Dq := by
        have : 1 ≤ (1 + ‖q.2‖) ^ 2 := by nlinarith [norm_nonneg q.2]
        nlinarith
      have hcomp := norm_iteratedFDeriv_comp_le hg_smooth hu_smooth (N := ∞) (by simp) q
        (C := Real.exp (-u q)) (D := Dq) (fun i _ ↦ by rw [hg_deriv])
        (fun i hi1 him ↦ ((hu_bound i q).trans
          (mul_le_mul_of_nonneg_right (hMu_ge i (him.trans hm)) (sq_nonneg _))).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hDq_one hi1))
      have hexp_le : Real.exp (-u q) ≤ Real.exp (-(c₀ * ‖q.2‖ ^ 2)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
        have := hvχ_pos q.1
        exact inv_anti₀ (by positivity) (by linarith [(hvχ_bounds q.1).2])
      refine hcomp.trans ?_
      calc
        (m.factorial : ℝ) * Real.exp (-u q) * Dq ^ m
          ≤ (m.factorial : ℝ) * Real.exp (-(c₀ * ‖q.2‖ ^ 2)) * Dq ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)) (by positivity)
        _ = (m.factorial : ℝ) * M_u ^ m *
              ((1 + ‖q.2‖) ^ (2 * m) * Real.exp (-(c₀ * ‖q.2‖ ^ 2))) := by
            simp only [Dq, mul_pow, ← pow_mul]; ring
        _ ≤ E_bound m := by
            refine mul_le_mul_of_nonneg_left
              (pow_mul_exp_neg_sq_le hc₀_pos (2 * m) ‖q.2‖ (norm_nonneg _)) ?_
            have : 0 ≤ M_u := by linarith
            positivity
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A i * E_bound (n - i), fun q ↦ ?_⟩
    refine (norm_iteratedFDeriv_mul_le (hα_smooth.comp contDiff_fst)
      (hg_smooth.comp hu_smooth) q (N := ∞) (n := n) (by simp)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    have hc : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i q) hc)
      (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hgu_bound (n - i) (Nat.sub_le n i) q) (mul_nonneg hc (hA0 i)))

/-- Differentiation under the integral sign against a globally bounded-derivative kernel `K`. -/
theorem fderiv_clamped_integral {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hK : ContDiff ℝ 1 K)
    {M₀ M₁ : ℝ} (hM₀ : ∀ q, ‖K q‖ ≤ M₀) (hM₁ : ∀ q, ‖fderiv ℝ K q‖ ≤ M₁)
    (q₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q ↦ ∫ y, K (q + (0, -y)) ∂pData)
      (∫ y, fderiv ℝ (fun r ↦ K (r + (0, -y))) q₀ ∂pData) q₀ ∧
    Integrable (fun y ↦ fderiv ℝ (fun r ↦ K (r + (0, -y))) q₀) pData := by
  have hK_shift : ∀ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun r ↦ K (r + (0, -y))) = fun q ↦ fderiv ℝ K (q + (0, -y)) := fun y ↦ by
    funext q
    have hd := (hK.differentiable one_ne_zero (q + ((0 : ℝ), -y))).hasFDerivAt.comp q
      ((hasFDerivAt_id q).add_const ((0 : ℝ), -y))
    simpa [Function.comp_def] using hd.fderiv
  have hF'_cont : ∀ q, Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun r ↦ K (r + (0, -y))) q) := fun q ↦ by
    simp_rw [hK_shift]
    exact (hK.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have hF'_bdd : ∀ q y, ‖fderiv ℝ (fun r ↦ K (r + (0, -y))) q‖ ≤ M₁ := fun q y ↦ by
    rw [hK_shift]; exact hM₁ _
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun _ ↦ M₁)
    Filter.univ_mem ?_ ?_ (hF'_cont q₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y q _ ↦ hF'_bdd q y) (integrable_const M₁) ?_,
    Integrable.of_bound (hF'_cont q₀).aestronglyMeasurable M₁
      (Filter.Eventually.of_forall fun y ↦ hF'_bdd q₀ y)⟩
  · refine Filter.Eventually.of_forall fun q ↦ ?_
    exact (hK.continuous.comp (by fun_prop : Continuous fun y ↦ q + (0, -y))).aestronglyMeasurable
  · exact Integrable.of_bound
      (hK.continuous.comp (by fun_prop : Continuous fun y ↦ q₀ + (0, -y))).aestronglyMeasurable M₀
      (Filter.Eventually.of_forall fun y ↦ hM₀ _)
  · refine Filter.Eventually.of_forall fun y q _ ↦ ?_
    exact ((hK.differentiable one_ne_zero).comp (by fun_prop)).differentiableAt.hasFDerivAt

/-- Joint smoothness of `(t, z) ↦ rescaledDensity pData t z` on `{p | 0 < p.1}` for any finite
measure `pData` (no moment hypothesis required). -/
theorem contDiffOn_rescaledDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData] :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledDensity pData p.1 p.2)
      {p | 0 < p.1} := by
  intro p₀ hp₀
  have ht₀ : 0 < p₀.1 := hp₀
  obtain ⟨G, hG, hG_eq, hG_bdd⟩ :=
    exists_norm_iteratedFDeriv_clamped_le (d := d) (a := p₀.1 / 2) (b := p₀.1 + 1)
      (by linarith) (by linarith)
  choose C hC using hG_bdd
  have hser : HasFTaylorSeriesUpToOn ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫ y, G (q + (0, -y)) ∂pData)
      (fun q i ↦ ∫ y, _root_.ftaylorSeries ℝ (fun r ↦ G (r + (0, -y))) q i ∂pData) univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun i _ ↦ max 0 (C i))
      isOpen_univ ?_ ?_ (fun i _ ↦ integrable_const _) ?_
    · intro q _ i _
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          _root_.ftaylorSeries ℝ (fun r ↦ G (r + (0, -y))) q i) =
          fun y ↦ iteratedFDeriv ℝ i G (q + (0, -y)) := funext fun y ↦ by
        change iteratedFDeriv ℝ i (fun r ↦ G (r + (0, -y))) q = _
        rw [iteratedFDeriv_comp_add_right]
      rw [heq]
      exact ((hG.continuous_iteratedFDeriv (by simp)).comp (by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y q _ i _ ↦ ?_
      change ‖iteratedFDeriv ℝ i (fun r ↦ G (r + (0, -y))) q‖ ≤ max 0 (C i)
      rw [iteratedFDeriv_comp_add_right]
      exact (hC i _).trans (le_max_right 0 _)
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      exact (hG.comp (contDiff_id.add contDiff_const)).ftaylorSeries.hasFTaylorSeriesUpToOn univ
  have hsmooth : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y, G (q + (0, -y)) ∂pData) := contDiffOn_univ.mp hser.contDiffOn
  have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledDensity pData q.1 q.2) =ᶠ[𝓝 p₀]
      fun q ↦ ∫ y, G (q + (0, -y)) ∂pData := by
    filter_upwards [((isOpen_Ioo (a := p₀.1 / 2) (b := p₀.1 + 1)).prod isOpen_univ).mem_nhds
      (x := p₀) ⟨⟨by linarith, by linarith⟩, trivial⟩] with q hq
    rw [rescaledDensity_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hadd : q + (0, -y) = (q.1, q.2 - y) := by ext <;> simp [sub_eq_add_neg]
    change TauCeti.Probability.multivariateGaussianPDFReal y (rescaledVariance q.1 • 1) q.2 =
      G (q + (0, -y))
    rw [hadd, hG_eq q.1 hq.1 (q.2 - y),
      isotropicGaussianPDFReal_eq (rescaledVariance_pos (by linarith [hq.1.1])),
      gaussPDF, gaussPDF, sub_zero]
  exact (hsmooth.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Spatial smoothness (`ContDiff ℝ ∞`) of `rescaledDensity pData t` for `0 < t`. -/
theorem contDiff_rescaledDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (rescaledDensity pData t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact ((contDiffOn_rescaledDensity pData).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := (t, z)) ht)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Joint smoothness of `(t, z) ↦ rescaledScore pData t z` on `{p | 0 < p.1}`. -/
theorem contDiffOn_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ rescaledScore pData p.1 p.2)
      {p | 0 < p.1} := by
  let swapCLE : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let V : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {q | 0 < q.2}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_snd
  have hlog : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.log (rescaledDensity pData q.2 q.1)) V :=
    ((contDiffOn_rescaledDensity pData).comp swapCLE.contDiff.contDiffOn fun _ hq ↦ hq).log
      fun q hq ↦ (rescaledDensity_pos pData hq q.1).ne'
  have hfderiv := ContDiffOn.fderiv_partial_of_isOpen (m := ∞) (by simpa using hlog) hV
  refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
    (hfderiv.comp swapCLE.symm.contDiff.contDiffOn fun _ hp ↦ hp)).congr fun p _ ↦ ?_
  rw [rescaledScore_def]; rfl

/-- Spatial smoothness (`ContDiff ℝ ∞`) of `rescaledScore pData t` for `0 < t`. -/
theorem contDiff_rescaledScore {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (rescaledScore pData t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact ((contDiffOn_rescaledScore pData).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := (t, z)) ht)).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Joint smoothness of `(t, x) ↦ score pData t x` on `{p | 0 < p.1}`. -/
theorem contDiffOn_score {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData] :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ score pData p.1 p.2)
      {p | 0 < p.1} := by
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (p.1, Real.exp p.1 • p.2)) :=
    contDiff_fst.prodMk ((Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd)
  exact ((Real.contDiff_exp.comp contDiff_fst).contDiffOn.smul
    ((contDiffOn_rescaledScore pData).comp hmap.contDiffOn fun _ hp ↦ hp)).congr
    fun p hp ↦ score_eq_exp_smul_rescaledScore pData hp p.2

/-- Spatial smoothness (`ContDiff ℝ ∞`) of `score pData t` for `0 < t`. -/
theorem contDiff_score {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (score pData t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiffOn_score pData).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (x := (t, x)) ht)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Symmetry of the spatial Jacobian `∇ s_r(t, z)` (`∂_j s_r(t, z)_i = ∂_i s_r(t, z)_j`). -/
theorem rescaledScoreJacobian_symm {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rescaledScoreJacobian pData t z i j = rescaledScoreJacobian pData t z j i := by
  let L : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ Real.log (rescaledDensity pData t w)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_rescaledDensity pData ht).log fun w ↦ (rescaledDensity_pos pData ht w).ne'
  have hcoord : ∀ a b : Fin d, rescaledScoreJacobian pData t z a b =
      fderiv ℝ (fderiv ℝ L) z (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    rw [rescaledScoreJacobian_apply, coordDeriv_def]
    let evalCLM : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1)
    have hfn : (fun w ↦ rescaledScore pData t w a) = evalCLM ∘ fderiv ℝ L := by
      ext w; simp [evalCLM, rescaledScore_def, L, gradient_apply_eq_coordDeriv, coordDeriv_def]
    have hdiff : DifferentiableAt ℝ (fderiv ℝ L) z :=
      (hL.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    rw [hfn, (evalCLM.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]
    rfl
  rw [hcoord i j, hcoord j i]
  exact (hL.contDiffAt.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- `coordDeriv i q_t(z) = q_t(z) s_r(t, z)_i` for `0 < t`. -/
theorem coordDeriv_rescaledDensity {d : ℕ}
    (pData : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure pData]
    {t : ℝ} (ht : 0 < t) (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (rescaledDensity pData t) z =
      rescaledDensity pData t z * rescaledScore pData t z i := by
  have hq_diff : DifferentiableAt ℝ (rescaledDensity pData t) z :=
    (contDiff_rescaledDensity pData ht).differentiable (by simp) z
  have hq_pos : rescaledDensity pData t z ≠ 0 := (rescaledDensity_pos pData ht z).ne'
  rw [rescaledScore_def, gradient_apply_eq_coordDeriv, coordDeriv_def, coordDeriv_def,
    (hq_diff.hasFDerivAt.log hq_pos).fderiv, smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hq_pos, one_mul]


end Papers.arxiv_2508_16306
