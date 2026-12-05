module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886,
   https://arxiv.org/abs/2501.13886. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2501_13886.Convex
public import Papers.arxiv_2501_13886.Setup
public import Papers.arxiv_2501_13886.Smooth
public import Papers.arxiv_2501_13886.StronglyConvex
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# Concrete Search Distributions, Unit-Sphere Rates, and Nesterov Benchmark

Formalizes the concrete search-direction distributions (scaled isotropic Gaussian
$\mathcal{N}(0, I_d / d)$ and uniform unit-sphere law), the resulting dimension-explicit
unit-sphere convergence rates across smooth, smooth convex, and smooth strongly convex classes,
and the Section 6 Nesterov tridiagonal benchmark objective under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13886.scaledGaussianMeasure`,
  `Papers.arxiv_2501_13886.scaledGaussianMeasure_eq_map_stdGaussian`,
  `Papers.arxiv_2501_13886.secondMoment_scaledGaussianMeasure`,
  `Papers.arxiv_2501_13886.integral_abs_inner_stdGaussian`,
  `Papers.arxiv_2501_13886.integral_abs_inner_scaledGaussianMeasure`,
  `Papers.arxiv_2501_13886.isEuclideanSearchDistribution_scaledGaussianMeasure`,
  `Papers.arxiv_2501_13886.scaledGaussian_muD_lt_one`: scaled isotropic Gaussian
  $\mathcal{N}(0, I_d / d)$ verification.
* `Papers.arxiv_2501_13886.embeddedUniformSphereMeasure`,
  `Papers.arxiv_2501_13886.isUnitBallSupported_embeddedUniformSphereMeasure`,
  `Papers.arxiv_2501_13886.secondMoment_embeddedUniformSphereMeasure`,
  `Papers.arxiv_2501_13886.integral_abs_inner_embeddedUniformSphereMeasure`,
  `Papers.arxiv_2501_13886.spherical_integral_const_isEquivalent_atTop`,
  `isEuclideanSearchDistribution_embeddedUniformSphereMeasure_sqrt_two_div`,
  `Papers.arxiv_2501_13886.isEuclideanSearchDistribution_embeddedUniformSphereMeasure`,
  `Papers.arxiv_2501_13886.uniformSphere_muD_lt_one`: uniform unit-sphere distribution, exact
  Gamma constant, large-dimension asymptotic $\sim \sqrt{2 / (\pi d)}$, and universal lower bound
  $1 / \sqrt{2 \pi d}$.
* `Papers.arxiv_2501_13886.ae_bestGradNorm_uniformSphere_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.ae_tendsto_and_tendsto_integral_grad_uniformSphere`,
  `Papers.arxiv_2501_13886.integral_stp_sub_uniformSphere_isBigO_dim_div`,
  `Papers.arxiv_2501_13886.ae_forall_stp_sub_uniformSphere_isLittleO_rpow`,
  `Papers.arxiv_2501_13886.integral_adaptive_stp_uniformSphere_le`,
  `Papers.arxiv_2501_13886.integral_adaptive_stp_uniformSphere_isBigO`,
  `Papers.arxiv_2501_13886.ae_forall_adaptive_stp_uniformSphere_isLittleO`: concrete unit-sphere
  convergence rates.
* `Papers.arxiv_2501_13886.nesterovBenchmark`,
  `Papers.arxiv_2501_13886.isLSmooth_nesterovBenchmark`,
  `Papers.arxiv_2501_13886.isStronglyConvex_nesterovBenchmark`,
  `Papers.arxiv_2501_13886.nesterovBenchmark_500_stp_convergence`,
  `Papers.arxiv_2501_13886.nesterovBenchmark_convex_uniformSphere_rates`,
  `Papers.arxiv_2501_13886.nesterovBenchmark_adaptive_uniformSphere_rates`: Nesterov tridiagonal
  benchmark and $d = 500$ numerical-experiment instantiation.

## Source correspondence

Read against `iclr2025_conference.tex`:

* `\label{NorDis}` (lines 309–315, 341, 516): `scaledGaussianMeasure`,
  `secondMoment_scaledGaussianMeasure`, `integral_abs_inner_scaledGaussianMeasure`,
  `isEuclideanSearchDistribution_scaledGaussianMeasure`, `scaledGaussian_muD_lt_one`.
* `\label{unit-sphere}` (lines 64–65, 316–322, 516, 542–546, 596–598):
  `embeddedUniformSphereMeasure`, `isUnitBallSupported_embeddedUniformSphereMeasure`,
  `secondMoment_embeddedUniformSphereMeasure`, `integral_abs_inner_embeddedUniformSphereMeasure`,
  `spherical_integral_const_isEquivalent_atTop`,
  `isEuclideanSearchDistribution_embeddedUniformSphereMeasure`, `uniformSphere_muD_lt_one`, and the
  unit-sphere specializations of `\label{Thm1}`–`\label{Thm7}`. Note that the exact unit-sphere
  projection expectation $\Gamma(d/2)/(\sqrt{\pi}\Gamma((d+1)/2))\|v\|_2$ satisfies the exact
  large-dimension asymptotic $\sim \sqrt{2/(\pi d)}\|v\|_2$ and is universally bounded below by
  $\sqrt{2/(\pi d)}\|v\|_2 > \frac{1}{\sqrt{2\pi d}}\|v\|_2$ for every $d \ge 1$.
* `\label{exper}` (lines 610–641): `nesterovBenchmark`, `isLSmooth_nesterovBenchmark`,
  `isStronglyConvex_nesterovBenchmark`, `nesterovBenchmark_500_stp_convergence`,
  `nesterovBenchmark_convex_uniformSphere_rates`, `nesterovBenchmark_adaptive_uniformSphere_rates`.

## Formalization Notes

None in the concrete search-distribution properties, unit-sphere rate specializations, or Section 6
benchmark objective formalized in this module.
-/

public section

namespace Papers.arxiv_2501_13886

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Scaled isotropic Gaussian search distribution `N(0, I_d / d)` -/

section ScaledGaussian

/-- Centered isotropic Gaussian measure `N(0, I_d / d)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def scaledGaussianMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0
    ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem scaledGaussianMeasure_def (d : ℕ) :
    scaledGaussianMeasure d =
      ProbabilityTheory.multivariateGaussian 0
        ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- `scaledGaussianMeasure d` is a probability measure in every dimension `d : ℕ`. -/
instance instIsProbabilityMeasureScaledGaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (scaledGaussianMeasure d) := by
  rw [scaledGaussianMeasure_def]
  infer_instance

private lemma posSemidef_one_div_smul_one (d : ℕ) :
    ((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)

/-- In positive dimension (`[NeZero d]`), `scaledGaussianMeasure d` is the pushforward of the
standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))` by the scaling `x ↦ (1 / √d) • x`. -/
theorem scaledGaussianMeasure_eq_map_stdGaussian (d : ℕ) [NeZero d] :
    scaledGaussianMeasure d =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ (1 / Real.sqrt d) • x) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hS := posSemidef_one_div_smul_one d
  refine Measure.ext_of_charFun ?_
  ext t
  rw [scaledGaussianMeasure_def, charFun_multivariateGaussian hS t]
  have hmap :
      charFun ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ (1 / Real.sqrt d) • x)) t =
      charFun (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
        ((1 / Real.sqrt d) • t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1 with x
    rw [real_inner_smul_left, ← real_inner_smul_right]
  rw [hmap, charFun_stdGaussian]
  have hdot :
      t.ofLp ⬝ᵥ (((1 / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec t.ofLp) =
        (1 / (d : ℝ)) * ‖t‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hnorm : ‖(1 / Real.sqrt d) • t‖ ^ 2 = (1 / (d : ℝ)) * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      Real.sq_sqrt hd_pos.le]
  rw [← Complex.ofReal_pow, hdot, hnorm]
  simp [neg_div]

/-- Square-norm integrability `Integrable (fun s ↦ ‖s‖ ^ 2) (scaledGaussianMeasure d)` in every
dimension `d : ℕ`. -/
theorem integrable_norm_sq_scaledGaussianMeasure (d : ℕ) :
    Integrable (fun s ↦ ‖s‖ ^ 2) (scaledGaussianMeasure d) := by
  have hgaussian : IsGaussian (scaledGaussianMeasure d) := by
    rw [scaledGaussianMeasure_def]
    infer_instance
  exact (memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mp
    hgaussian.memLp_two_id.norm

/-- The second moment of `scaledGaussianMeasure d` equals `1` in every positive dimension. -/
theorem secondMoment_scaledGaussianMeasure (d : ℕ) [NeZero d] :
    secondMoment (scaledGaussianMeasure d) = 1 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [secondMoment_def, scaledGaussianMeasure_eq_map_stdGaussian d,
    integral_map (by fun_prop) (by fun_prop)]
  have hnorm :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(1 / Real.sqrt d) • x‖ ^ 2) =
        fun x ↦ (1 / (d : ℝ)) * ‖x‖ ^ 2 := funext fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, one_pow,
      Real.sq_sqrt hd_pos.le]
  rw [hnorm, integral_const_mul]
  have hchi :
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) = (d : ℝ) := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ ∫ r, r ∂μ)
      (TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d)))
    rw [integral_map (by fun_prop) (by fun_prop), finrank_euclideanSpace_fin,
      TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg d)] at hmap
    exact hmap
  rw [hchi, one_div_mul_cancel hd_pos.ne']

/-- Exact absolute inner-product expectation under the standard Gaussian law:
`∫ x, |⟪v, x⟫| ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = √(2 / π) * ‖v‖`. -/
theorem integral_abs_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, |⟪v, x⟫| ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      Real.sqrt (2 / Real.pi) * ‖v‖ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
  have hmap_law :
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
        gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    have h := (isGaussian_stdGaussian (E := EuclideanSpace ℝ (Fin d))).map_eq_gaussianReal L
    rwa [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have hint :
      ∫ x, |⟪v, x⟫| ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
        ∫ y, |y| ∂((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map L) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hint, hmap_law, TauCeti.Probability.integral_abs_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg ‖v‖)]
  rw [show 2 * ‖v‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖v‖ ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]

/-- Exact absolute inner-product expectation under `scaledGaussianMeasure d`:
`∫ s, |⟪v, s⟫| ∂scaledGaussianMeasure d = √2 / √(d * π) * ‖v‖`. -/
theorem integral_abs_inner_scaledGaussianMeasure {d : ℕ} [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ s, |⟪v, s⟫| ∂scaledGaussianMeasure d =
      Real.sqrt 2 / Real.sqrt ((d : ℝ) * Real.pi) * ‖v‖ := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [scaledGaussianMeasure_eq_map_stdGaussian d, integral_map (by fun_prop) (by fun_prop)]
  have heq :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ |⟪v, (1 / Real.sqrt d) • x⟫|) =
        fun x ↦ (1 / Real.sqrt d) * |⟪v, x⟫| := funext fun x ↦ by
    rw [real_inner_smul_right, abs_mul, abs_of_pos (by positivity)]
  rw [heq, integral_const_mul, integral_abs_inner_stdGaussian]
  have hcoef :
      (1 / Real.sqrt d) * Real.sqrt (2 / Real.pi) =
        Real.sqrt 2 / Real.sqrt ((d : ℝ) * Real.pi) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul hd_pos.le]
    ring
  rw [← mul_assoc, hcoef]

/-- `scaledGaussianMeasure d` satisfies the Euclidean search-distribution condition with constant
`μ_D = √2 / √(d * π)` in every positive dimension. -/
theorem isEuclideanSearchDistribution_scaledGaussianMeasure (d : ℕ) [NeZero d] :
    IsEuclideanSearchDistribution (scaledGaussianMeasure d)
      (Real.sqrt 2 / Real.sqrt ((d : ℝ) * Real.pi)) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [isEuclideanSearchDistribution_iff, isSearchDistribution_iff]
  refine ⟨instIsProbabilityMeasureScaledGaussianMeasure d,
    integrable_norm_sq_scaledGaussianMeasure d, isVectorNorm_normSeminorm d, by positivity,
    fun v ↦ ?_⟩
  rw [coe_normSeminorm, integral_abs_inner_scaledGaussianMeasure]

/-- For every positive dimension `d`, the Gaussian search-distribution constant satisfies
`√2 / √(d * π) < 1`. -/
theorem scaledGaussian_muD_lt_one (d : ℕ) [NeZero d] :
    Real.sqrt 2 / Real.sqrt ((d : ℝ) * Real.pi) < 1 := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
  have h2_lt : (2 : ℝ) < (d : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
  exact (div_lt_one (Real.sqrt_pos.mpr (by linarith))).mpr (Real.sqrt_lt_sqrt (by norm_num) h2_lt)

end ScaledGaussian

/-! ### Section 2: Uniform unit-sphere search distribution -/

section UniformSphere

/-- Uniform probability distribution on the Euclidean unit sphere `sphere (0 : EuclideanSpace ℝ
(Fin d)) 1`, embedded into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def embeddedUniformSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))

theorem embeddedUniformSphereMeasure_def (d : ℕ) :
    embeddedUniformSphereMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)) := by
  rfl

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by simpa using congrArg norm h⟩⟩

/-- In every positive dimension, `embeddedUniformSphereMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureEmbeddedUniformSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (embeddedUniformSphereMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [embeddedUniformSphereMeasure_def]
  exact ⟨by
    rw [Measure.map_apply continuous_subtype_val.measurable .univ, preimage_univ, measure_univ]⟩

/-- `embeddedUniformSphereMeasure d` is supported in the closed unit Euclidean ball (`‖s‖ ≤ 1`
almost surely) in every positive dimension. -/
theorem isUnitBallSupported_embeddedUniformSphereMeasure (d : ℕ) [NeZero d] :
    IsUnitBallSupported (embeddedUniformSphereMeasure d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [isUnitBallSupported_iff, embeddedUniformSphereMeasure_def,
    ae_map_iff continuous_subtype_val.measurable.aemeasurable
      (isClosed_le continuous_norm continuous_const).measurableSet]
  refine Eventually.of_forall fun u ↦ ?_
  exact (mem_sphere_zero_iff_norm.mp u.2).le

/-- The second moment of `embeddedUniformSphereMeasure d` equals `1` in every positive
dimension. -/
theorem secondMoment_embeddedUniformSphereMeasure (d : ℕ) [NeZero d] :
    secondMoment (embeddedUniformSphereMeasure d) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [secondMoment_def, embeddedUniformSphereMeasure_def,
    integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)]
  have h1 :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ‖(u : EuclideanSpace ℝ (Fin d))‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun u ↦ by rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
  rw [h1, integral_const, probReal_univ, one_smul]

/-- Exact absolute inner-product expectation under the uniform unit-sphere law:
`∫ s, |⟪v, s⟫| ∂embeddedUniformSphereMeasure d = Γ(d / 2) / (√π * Γ((d + 1) / 2)) * ‖v‖`. -/
theorem integral_abs_inner_embeddedUniformSphereMeasure {d : ℕ} [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ s, |⟪v, s⟫| ∂embeddedUniformSphereMeasure d =
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) * ‖v‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
    (normSeminorm ℝ ℝ).comp (innerSL ℝ v).toLinearMap
  have hp_apply : ∀ x : EuclideanSpace ℝ (Fin d), p x = |⟪v, x⟫| := fun x ↦ by
    simp [p, Real.norm_eq_abs]
  rw [embeddedUniformSphereMeasure_def,
    integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)]
  have hint_p :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |⟪v, (u : EuclideanSpace ℝ (Fin d))⟫|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, p u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    simp only [hp_apply]
  rw [hint_p, Seminorm.integral_seminorm_uniformSphereMeasure p, finrank_euclideanSpace_fin,
    TauCeti.Probability.integral_id_chiMeasure (Nat.cast_nonneg d) one_pos]
  have hgauss :
      ∫ x : EuclideanSpace ℝ (Fin d), p x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      Real.sqrt (2 / Real.pi) * ‖v‖ := by
    simpa only [hp_apply] using integral_abs_inner_stdGaussian v
  rw [hgauss, one_mul, Real.sqrt_div (by norm_num)]
  have hG1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hrt2, hrtpi, hG1.ne', hG2.ne']

/-- Universal lower bound `√(2 / (π * d)) * ‖v‖ ≤ ∫ s, |⟪v, s⟫| ∂embeddedUniformSphereMeasure d`. -/
theorem sqrt_two_div_mul_norm_le_integral_abs_inner_embeddedUniformSphereMeasure {d : ℕ} [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (2 / (Real.pi * (d : ℝ))) * ‖v‖ ≤
      ∫ s, |⟪v, s⟫| ∂embeddedUniformSphereMeasure d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
    (normSeminorm ℝ ℝ).comp (innerSL ℝ v).toLinearMap
  have hp_apply : ∀ x : EuclideanSpace ℝ (Fin d), p x = |⟪v, x⟫| := fun x ↦ by
    simp [p, Real.norm_eq_abs]
  have hdiv := p.div_sqrt_finrank_le_integral_seminorm_uniformSphereMeasure
  rw [finrank_euclideanSpace_fin] at hdiv
  have hgauss :
      ∫ x : EuclideanSpace ℝ (Fin d), p x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) =
      Real.sqrt (2 / Real.pi) * ‖v‖ := by
    simpa only [hp_apply] using integral_abs_inner_stdGaussian v
  have hsph :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, p u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ s, |⟪v, s⟫| ∂embeddedUniformSphereMeasure d := by
    rw [embeddedUniformSphereMeasure_def,
      integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)]
    simp only [hp_apply]
  rw [hgauss, hsph] at hdiv
  have hcoef : Real.sqrt (2 / (Real.pi * (d : ℝ))) * ‖v‖ =
      Real.sqrt (2 / Real.pi) * ‖v‖ / Real.sqrt d := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul Real.pi_pos.le]
    ring
  exact hcoef.symm ▸ hdiv

/-- Strict comparison `1 / √(2 * π * d) < √(2 / (π * d))` in every positive dimension. -/
theorem one_div_sqrt_two_pi_mul_lt_sqrt_two_div_pi_mul (d : ℕ) [NeZero d] :
    1 / Real.sqrt (2 * Real.pi * (d : ℝ)) < Real.sqrt (2 / (Real.pi * (d : ℝ))) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrw :
      Real.sqrt (2 / (Real.pi * (d : ℝ))) = 2 * (1 / Real.sqrt (2 * Real.pi * (d : ℝ))) := by
    have hsq : Real.sqrt (2 * Real.pi * (d : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.pi * (d : ℝ)) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_div (by norm_num), hsq]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrtpd : Real.sqrt (Real.pi * (d : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hrt2, hrtpd]
    linarith
  rw [hrw]
  have hpos : 0 < 1 / Real.sqrt (2 * Real.pi * (d : ℝ)) := by positivity
  linarith

/-- Two-sided universal bounds and unit upper bound on the exact unit-sphere expectation factor:
`√(2 / (π * d)) ≤ Γ(d / 2) / (√π * Γ((d + 1) / 2)) ≤ 2 / √(π * d)` and `≤ 1`. -/
theorem spherical_integral_const_bounds (d : ℕ) [NeZero d] :
    Real.sqrt (2 / (Real.pi * (d : ℝ))) ≤
        Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ∧
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ≤
        2 / Real.sqrt (Real.pi * (d : ℝ)) ∧
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ≤ 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hlow := sqrt_two_div_mul_norm_le_integral_abs_inner_embeddedUniformSphereMeasure e₀
  rw [integral_abs_inner_embeddedUniformSphereMeasure e₀, he₀, mul_one, mul_one] at hlow
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) :=
    (normSeminorm ℝ ℝ).comp (innerSL ℝ e₀).toLinearMap
  have hp_apply : ∀ x : EuclideanSpace ℝ (Fin d), p x = |⟪e₀, x⟫| := fun x ↦ by
    simp [p, Real.norm_eq_abs]
  have hupp := p.integral_seminorm_uniformSphereMeasure_le_mul_sqrt_two_div_finrank
  rw [finrank_euclideanSpace_fin] at hupp
  have hgauss :
      ∫ x : EuclideanSpace ℝ (Fin d), p x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) = Real.sqrt (2 / Real.pi) := by
    simpa only [hp_apply, he₀, mul_one] using integral_abs_inner_stdGaussian e₀
  have hsph :
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, p u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) := by
    have heq := integral_abs_inner_embeddedUniformSphereMeasure e₀
    rw [he₀, mul_one, embeddedUniformSphereMeasure_def,
      integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)] at heq
    simpa only [hp_apply] using heq
  rw [hgauss, hsph] at hupp
  have hprod_eq :
      Real.sqrt (2 / (d : ℝ)) * Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (Real.pi * (d : ℝ)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_mul Real.pi_pos.le]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hrtd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hrtpi, hrtd]
    linarith
  have hle_one :
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)) ≤ 1 := by
    have h1 := integral_abs_inner_embeddedUniformSphereMeasure e₀
    rw [he₀, mul_one] at h1
    rw [← h1]
    have hle_pt :
        (fun s : EuclideanSpace ℝ (Fin d) ↦ |⟪e₀, s⟫|) ≤ᵐ[embeddedUniformSphereMeasure d]
          fun _ ↦ (1 : ℝ) := by
      filter_upwards [isUnitBallSupported_iff.mp
        (isUnitBallSupported_embeddedUniformSphereMeasure d)] with s hs
      have hcs := abs_real_inner_le_norm e₀ s
      rw [he₀, one_mul] at hcs
      exact hcs.trans hs
    have hint_abs : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦ |⟪e₀, s⟫|)
        (embeddedUniformSphereMeasure d) := by
      refine (integrable_const (1 : ℝ)).mono'
        ((continuous_abs.comp (innerSL ℝ e₀).continuous).aestronglyMeasurable) ?_
      filter_upwards [hle_pt] with s hs
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hs
    exact (integral_mono_ae hint_abs (integrable_const 1) hle_pt).trans_eq (by simp)
  exact ⟨hlow, hupp.trans_eq hprod_eq, hle_one⟩

/-- Exact large-dimension asymptotic equivalence for the unit-sphere proportionality constant:
`Γ(d / 2) / (√π * Γ((d + 1) / 2)) ~[atTop] √(2 / (π * d))` as `d → ∞`. -/
theorem spherical_integral_const_isEquivalent_atTop :
    (fun d : ℕ ↦
        Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2)))
      ~[atTop] (fun d : ℕ ↦ Real.sqrt (2 / (Real.pi * (d : ℝ)))) := by
  rw [isEquivalent_iff_tendsto_one]
  · have h_tend_chi :
        Tendsto (fun d : ℕ ↦
          (∫ r, r ∂TauCeti.Probability.chiMeasure (d : ℝ) 1) / Real.sqrt (d : ℝ)) atTop (𝓝 1) := by
      have h_low : Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) atTop (𝓝 1) := by
        have h_rat : Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) + 1)) atTop (𝓝 1) := by
          have hev : (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) + 1)) =ᶠ[atTop]
              fun d : ℕ ↦ (1 : ℝ) - 1 / ((d : ℝ) + 1) := by
            filter_upwards [eventually_ge_atTop 1] with d _
            have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hd1]
            ring
          refine Tendsto.congr' hev.symm ?_
          simpa using (tendsto_const_nhds.sub
            (tendsto_one_div_add_atTop_nhds_zero_nat :
              Tendsto (fun d : ℕ ↦ (1 : ℝ) / ((d : ℝ) + 1)) atTop (𝓝 0)))
        have hlim :
            Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / ((d : ℝ) + 1))) atTop (𝓝 (Real.sqrt 1)) :=
          (Real.continuous_sqrt.tendsto 1).comp h_rat
        rwa [Real.sqrt_one] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with d hd
        have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
        have hchi_low := TauCeti.Probability.mul_div_sqrt_add_one_le_integral_id_chiMeasure
          hd_pos.le zero_le_one
        rw [one_mul] at hchi_low
        have hdiv := div_le_div_of_nonneg_right hchi_low (Real.sqrt_pos.mpr hd_pos).le
        have hrw : (d : ℝ) / Real.sqrt ((d : ℝ) + 1) / Real.sqrt (d : ℝ) =
            Real.sqrt ((d : ℝ) / ((d : ℝ) + 1)) := by
          rw [Real.sqrt_div hd_pos.le]
          have hrt_d : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
          have hrt_d1 : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hrt_d, hrt_d1]
          rw [Real.sq_sqrt hd_pos.le]
        exact hrw ▸ hdiv
      · filter_upwards [eventually_ge_atTop 1] with d hd
        have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
        have hchi_upp := TauCeti.Probability.integral_id_chiMeasure_le (k := (d : ℝ)) zero_le_one
        rw [one_mul] at hchi_upp
        exact (div_le_one (Real.sqrt_pos.mpr hd_pos)).mpr hchi_upp
    have hev_eq :
        (fun d : ℕ ↦
          (Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) + 1) / 2))) /
            Real.sqrt (2 / (Real.pi * (d : ℝ)))) =ᶠ[atTop]
        fun d : ℕ ↦
          ((∫ r, r ∂TauCeti.Probability.chiMeasure (d : ℝ) 1) / Real.sqrt (d : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [TauCeti.Probability.integral_id_chiMeasure hd_pos.le one_pos, one_mul,
        Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le]
      have hG1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hG2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hrtpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hrtd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hrt2, hrtpi, hrtd, hG1.ne', hG2.ne']
    refine Tendsto.congr' hev_eq.symm ?_
    simpa using h_tend_chi.inv₀ one_ne_zero
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- `embeddedUniformSphereMeasure d` satisfies the Euclidean search-distribution assumption with
the sharp universal constant `√(2 / (π * d))` in every positive dimension. -/
theorem isEuclideanSearchDistribution_embeddedUniformSphereMeasure_sqrt_two_div
    (d : ℕ) [NeZero d] :
    IsEuclideanSearchDistribution (embeddedUniformSphereMeasure d)
      (Real.sqrt (2 / (Real.pi * (d : ℝ)))) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [isEuclideanSearchDistribution_iff, isSearchDistribution_iff]
  refine ⟨instIsProbabilityMeasureEmbeddedUniformSphereMeasure d,
    integrable_norm_sq_of_isUnitBallSupported (isUnitBallSupported_embeddedUniformSphereMeasure d),
    isVectorNorm_normSeminorm d, Real.sqrt_pos.mpr (by positivity), fun v ↦ ?_⟩
  rw [coe_normSeminorm]
  exact sqrt_two_div_mul_norm_le_integral_abs_inner_embeddedUniformSphereMeasure v

/-- `embeddedUniformSphereMeasure d` satisfies the Euclidean search-distribution assumption with
constant `1 / √(2 * π * d)` in every positive dimension. -/
theorem isEuclideanSearchDistribution_embeddedUniformSphereMeasure (d : ℕ) [NeZero d] :
    IsEuclideanSearchDistribution (embeddedUniformSphereMeasure d)
      (1 / Real.sqrt (2 * Real.pi * (d : ℝ))) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [isEuclideanSearchDistribution_iff, isSearchDistribution_iff]
  refine ⟨instIsProbabilityMeasureEmbeddedUniformSphereMeasure d,
    integrable_norm_sq_of_isUnitBallSupported (isUnitBallSupported_embeddedUniformSphereMeasure d),
    isVectorNorm_normSeminorm d, by positivity, fun v ↦ ?_⟩
  rw [coe_normSeminorm]
  have h1 := mul_le_mul_of_nonneg_right
    (one_div_sqrt_two_pi_mul_lt_sqrt_two_div_pi_mul d).le (norm_nonneg v)
  exact h1.trans (sqrt_two_div_mul_norm_le_integral_abs_inner_embeddedUniformSphereMeasure v)

/-- In every positive dimension, `1 / √(2 * π * d) < 1`. -/
theorem uniformSphere_muD_lt_one (d : ℕ) [NeZero d] :
    1 / Real.sqrt (2 * Real.pi * (d : ℝ)) < 1 := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
  have hgt : 1 < 2 * Real.pi * (d : ℝ) := by nlinarith [Real.pi_gt_three]
  exact (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr
    (Real.lt_sqrt_of_sq_lt (by simpa using hgt))

/-- In every positive dimension, `√(2 / (π * d)) < 1`. -/
theorem uniformSphere_sharp_muD_lt_one (d : ℕ) [NeZero d] :
    Real.sqrt (2 / (Real.pi * (d : ℝ))) < 1 := by
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (NeZero.pos d)
  have hlt : 2 / (Real.pi * (d : ℝ)) < 1 :=
    (div_lt_one (by nlinarith [Real.pi_gt_three])).mpr (by nlinarith [Real.pi_gt_three])
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) hlt

private lemma uniformSphere_rate_eq (d : ℕ) [NeZero d] (μ L : ℝ) :
    (1 / Real.sqrt (2 * Real.pi * (d : ℝ))) ^ 2 * μ / L =
      μ / (2 * Real.pi * (d : ℝ) * L) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  ring

end UniformSphere

/-! ### Section 3: Concrete unit-sphere convergence rates across function classes -/

section UniformSphereRates

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {L μ : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ θStar : EuclideanSpace ℝ (Fin d)}
  {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Best-iterate almost-sure gradient convergence rate `o(1 / T ^ (1 / 2 - ε))` with uniform
unit-sphere search directions. -/
theorem ae_bestGradNorm_uniformSphere_isLittleO_rpow
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {α : ℕ → ℝ} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    ∀ᵐ ω ∂P,
      (fun T : ℕ ↦ bestGradNorm f (normSeminorm ℝ (EuclideanSpace ℝ (Fin d)))
        (fun t ↦ θ t ω) T) =o[atTop]
        (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 / 2 - ε)) :=
  ae_bestGradNorm_normSeminorm_isLittleO_rpow hbdd hf
    (isEuclideanSearchDistribution_iff.mp
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
    (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hα₀ hε hα

/-- Almost-sure and expected last-iterate Euclidean gradient convergence to zero with uniform
unit-sphere search directions under square-summable non-summable nonnegative step sizes. -/
theorem ae_tendsto_and_tendsto_integral_grad_uniformSphere
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {α : ℕ → ℝ} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t) (hα_sq : Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1))) :
    (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ ‖∇ f (θ T ω)‖) atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, ‖∇ f (θ T ω)‖ ∂P) atTop (𝓝 0) :=
  ⟨ae_tendsto_norm_grad_zero hbdd hf
      (isEuclideanSearchDistribution_iff.mp
        (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
      (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hα_nonneg hα_sq hα_div,
    tendsto_integral_norm_grad_zero hbdd hf
      (isEuclideanSearchDistribution_iff.mp
        (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
      (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hα_nonneg hα_sq hα_div⟩

/-- Polynomial step-size specialization of almost-sure and expected last-iterate gradient
convergence with uniform unit-sphere search directions. -/
theorem ae_tendsto_and_tendsto_integral_grad_uniformSphere_of_rpow_step
    (hbdd : BddBelow (Set.range f)) (hf : IsLSmooth L f)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {α : ℕ → ℝ} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {α₀ ε : ℝ} (hα₀ : 0 < α₀) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ t ≥ 1, α t = α₀ / (t : ℝ) ^ (1 / 2 + ε)) :
    Summable (fun t : ℕ ↦ (α (t + 1)) ^ 2) ∧
      ¬ Summable (fun t : ℕ ↦ α (t + 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ ‖∇ f (θ T ω)‖) atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, ‖∇ f (θ T ω)‖ ∂P) atTop (𝓝 0) := by
  have hres := ae_tendsto_and_tendsto_integral_gradNorm_of_rpow_step hbdd hf
    (isEuclideanSearchDistribution_iff.mp
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
    (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hα₀ hε hα
  simpa only [coe_normSeminorm] using hres

/-- Expected objective-gap complexity `O(d / T)` for smooth convex functions with bounded
sublevel sets using uniform unit-sphere search directions and step sizes `α_t = (2 R / μ_D) / t`
where `μ_D = 1 / √(2 * π * d)`. -/
theorem integral_stp_sub_uniformSphere_isBigO_dim_div
    (hf : IsLSmooth L f) (hmin : IsMinOn f univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {α : ℕ → ℝ} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    (hα : ∀ t ≥ 1,
      α t = (2 * sublevelRadius f (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) θ₁ θStar /
        (1 / Real.sqrt (2 * Real.pi * (d : ℝ)))) / (t : ℝ)) :
    (fun T : ℕ ↦ ∫ ω, f (θ T ω) ∂P - f θStar) =O[atTop] (fun T : ℕ ↦ (d : ℝ) / (T : ℝ)) := by
  have hK : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
  have hμD : 1 / Real.sqrt (2 * Real.pi * (d : ℝ)) =
      (1 / Real.sqrt (2 * Real.pi)) / Real.sqrt (d : ℝ) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    ring
  exact integral_stp_sub_isBigO_dim_div_of_two_mul_radius hf hmin hcvx
    (isEuclideanSearchDistribution_iff.mp
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
    (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hK hμD hα

/-- Uniform-in-`ε` almost-sure convergence rate `o(1 / T ^ (1 - ε))` for smooth convex functions
with bounded sublevel sets using uniform unit-sphere search directions. -/
theorem ae_forall_stp_sub_uniformSphere_isLittleO_rpow
    (hf : IsLSmooth L f) (hmin : IsMinOn f univ θStar)
    (hcvx : IsConvexWithBoundedSublevel f)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {α : ℕ → ℝ} (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα_nonneg : ∀ t ≥ 1, 0 ≤ α t)
    (hα_theta : α =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β))) :
    ∀ᵐ ω ∂P, ∀ ε ∈ Set.Ioo (2 * β) 1,
      (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε)) :=
  ae_forall_stp_sub_isLittleO_rpow hf hmin hcvx
    (isEuclideanSearchDistribution_iff.mp
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d))
    (isUnitBallSupported_embeddedUniformSphereMeasure d) hS hθ hβ hα_nonneg hα_theta

/-- Non-asymptotic geometric expectation bound for adaptive STP on smooth strongly convex
objectives with uniform unit-sphere search directions and `μ_D = 1 / √(2 * π * d)`. -/
theorem integral_adaptive_stp_uniformSphere_le
    (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {h : ℝ} (hh : 1 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)) < h)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {T : ℕ} (hT : 2 ≤ T) :
    ∫ ω, (f (θ T ω) - f θStar) ∂P ≤
      (1 - μ / (2 * Real.pi * (d : ℝ) * L)) ^ (T - 1) *
        (f θ₁ - f θStar + L / 8 * (1 / (h ^ 2 * (1 - μ / (2 * Real.pi * (d : ℝ) * L)) - 1))) := by
  have hrate := uniformSphere_rate_eq d μ L
  have hh' : 1 / Real.sqrt (1 - (1 / Real.sqrt (2 * Real.pi * (d : ℝ))) ^ 2 * μ / L) < h := by
    simpa only [hrate] using hh
  have hres := integral_adaptive_stp_sub_le hf hsc hmin
    (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d)
    (isUnitBallSupported_embeddedUniformSphereMeasure d)
    (uniformSphere_muD_lt_one d) hh' hS hθ hT
  simpa only [hrate] using hres

/-- Geometric expectation convergence rate `O((1 - μ / (2 * π * d * L)) ^ T)` for adaptive STP on
smooth strongly convex objectives with uniform unit-sphere search directions for any
`h > 1 / √(1 - μ / (2 * π * d * L))`. -/
theorem integral_adaptive_stp_uniformSphere_isBigO_of_lt
    (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {h : ℝ} (hh : 1 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)) < h)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    (fun T : ℕ ↦ ∫ ω, (f (θ T ω) - f θStar) ∂P) =O[atTop]
      (fun T : ℕ ↦ (1 - μ / (2 * Real.pi * (d : ℝ) * L)) ^ T) := by
  set r := 1 - μ / (2 * Real.pi * (d : ℝ) * L)
  have hrate := uniformSphere_rate_eq d μ L
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [← hrate]
    exact one_sub_sq_mul_div_pos hf hsc
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d) (uniformSphere_muD_lt_one d)
  set C := f θ₁ - f θStar + L / 8 * (1 / (h ^ 2 * r - 1))
  refine IsBigO.of_bound (C / r) (eventually_atTop.mpr ⟨2, fun T hT ↦ ?_⟩)
  have hnonneg : 0 ≤ ∫ ω, (f (θ T ω) - f θStar) ∂P :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (isMinOn_iff.mp hmin (θ T ω) (mem_univ _))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (pow_nonneg hr_pos.le T)]
  have hle := integral_adaptive_stp_uniformSphere_le hf hsc hmin hS hh hθ hT
  have hpow : r ^ (T - 1) = r ^ T / r := by
    rw [eq_div_iff hr_pos.ne', ← pow_succ, show T - 1 + 1 = T by omega]
  calc ∫ ω, (f (θ T ω) - f θStar) ∂P
      ≤ r ^ (T - 1) * C := hle
    _ = C / r * r ^ T := by rw [hpow]; ring

/-- Concrete `h = 2 / √(1 - μ / (2 * π * d * L))` geometric expectation convergence rate
`O((1 - μ / (2 * π * d * L)) ^ T)` for adaptive STP on smooth strongly convex objectives with
uniform unit-sphere search directions. -/
theorem integral_adaptive_stp_uniformSphere_isBigO
    (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {h : ℝ} (hh : h = 2 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)))
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    (fun T : ℕ ↦ ∫ ω, (f (θ T ω) - f θStar) ∂P) =O[atTop]
      (fun T : ℕ ↦ (1 - μ / (2 * Real.pi * (d : ℝ) * L)) ^ T) := by
  have hrate := uniformSphere_rate_eq d μ L
  have hr_pos : 0 < 1 - μ / (2 * Real.pi * (d : ℝ) * L) := by
    rw [← hrate]
    exact one_sub_sq_mul_div_pos hf hsc
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d) (uniformSphere_muD_lt_one d)
  have hh_gt : 1 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)) < h := by
    rw [hh]
    exact div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hr_pos)
  exact integral_adaptive_stp_uniformSphere_isBigO_of_lt hf hsc hmin hS hh_gt hθ

/-- Uniform-in-`sParam` almost-sure geometric convergence rate
`o((1 - sParam * μ / (2 * π * d * L)) ^ T)` for adaptive STP on smooth strongly convex objectives
with uniform unit-sphere search directions. -/
theorem ae_forall_adaptive_stp_uniformSphere_isLittleO
    (hf : IsLSmooth L f) (hsc : IsStronglyConvex μ f) (hmin : IsMinOn f univ θStar)
    (hS : IsIIDSample P (embeddedUniformSphereMeasure d) s)
    {h : ℝ} (hh : 1 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)) < h)
    (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) :
    ∀ᵐ ω ∂P, ∀ sParam ∈ Ioo (0 : ℝ) 1,
      (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
        (fun T : ℕ ↦ (1 - sParam * (μ / (2 * Real.pi * (d : ℝ) * L))) ^ T) := by
  have hrate := uniformSphere_rate_eq d μ L
  have hh' : 1 / Real.sqrt (1 - (1 / Real.sqrt (2 * Real.pi * (d : ℝ))) ^ 2 * μ / L) < h := by
    simpa only [hrate] using hh
  have hres := ae_forall_adaptive_stp_sub_isLittleO_pow hf hsc hmin
    (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d)
    (isUnitBallSupported_embeddedUniformSphereMeasure d)
    (uniformSphere_muD_lt_one d) hh' hS hθ
  simpa only [hrate] using hres

end UniformSphereRates

/-! ### Section 4: Section 6 Nesterov tridiagonal benchmark and instantiations -/

section NesterovBenchmark

/-- Nesterov tridiagonal quadratic objective on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`):
`f(θ) = 1/2 θ₀^2 + 1/2 ∑_{i=0}^{d-2} (θ_{i+1} - θ_i)^2 + 1/2 θ_{d-1}^2 - θ₀`. -/
noncomputable def nesterovBenchmark (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (θ ⟨0, NeZero.pos d⟩) ^ 2 +
    (1 / 2 : ℝ) * (∑ i : Fin (d - 1),
      (θ ⟨i.1 + 1, by have := i.2; omega⟩ - θ ⟨i.1, by have := i.2; omega⟩) ^ 2) +
    (1 / 2 : ℝ) * (θ ⟨d - 1, by have := NeZero.pos d; omega⟩) ^ 2 - θ ⟨0, NeZero.pos d⟩

theorem nesterovBenchmark_def (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    nesterovBenchmark d θ =
      (1 / 2 : ℝ) * (θ ⟨0, NeZero.pos d⟩) ^ 2 +
        (1 / 2 : ℝ) * (∑ i : Fin (d - 1),
          (θ ⟨i.1 + 1, by have := i.2; omega⟩ - θ ⟨i.1, by have := i.2; omega⟩) ^ 2) +
        (1 / 2 : ℝ) * (θ ⟨d - 1, by have := NeZero.pos d; omega⟩) ^ 2 -
        θ ⟨0, NeZero.pos d⟩ := by rfl

private noncomputable def nesterovLinear (d : ℕ) [NeZero d] :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun θ ↦ WithLp.toLp 2 (fun j : Fin (d + 1) ↦
        if hj0 : j.1 = 0 then θ ⟨0, NeZero.pos d⟩
        else if hj : j.1 < d then θ ⟨j.1, hj⟩ - θ ⟨j.1 - 1, by omega⟩
        else θ ⟨d - 1, by have := NeZero.pos d; omega⟩)
      map_add' := fun x y ↦ by
        ext j
        dsimp only [PiLp.toLp_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext j
        dsimp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  L.toContinuousLinearMap

private lemma norm_sq_nesterovLinear (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    ‖nesterovLinear d θ‖ ^ 2 =
      (θ ⟨0, NeZero.pos d⟩) ^ 2 +
        (∑ i : Fin (d - 1),
          (θ ⟨i.1 + 1, by have := i.2; omega⟩ - θ ⟨i.1, by have := i.2; omega⟩) ^ 2) +
        (θ ⟨d - 1, by have := NeZero.pos d; omega⟩) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : nesterovLinear (m + 1) θ 0 = θ ⟨0, Nat.succ_pos m⟩ := by
    simp [nesterovLinear, PiLp.toLp_apply]
  have hlast :
      nesterovLinear (m + 1) θ (Fin.last m).succ = θ ⟨m, Nat.lt_succ_self m⟩ := by
    simp [nesterovLinear, PiLp.toLp_apply]
  have hmid :
      ∑ i : Fin m, (nesterovLinear (m + 1) θ i.castSucc.succ) ^ 2 =
        ∑ i : Fin (m + 1 - 1),
          (θ ⟨i.1 + 1, by have := i.2; omega⟩ - θ ⟨i.1, by have := i.2; omega⟩) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [nesterovLinear, PiLp.toLp_apply]
  rw [h0, hlast, hmid]
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  ring

private lemma nesterovBenchmark_eq_half_norm_sq_sub_inner (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) :
    nesterovBenchmark d θ =
      (1 / 2 : ℝ) * ‖nesterovLinear d θ‖ ^ 2 -
        ⟪EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), θ⟫ := by
  have h0 : ⟪EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), θ⟫ = θ ⟨0, NeZero.pos d⟩ := by
    rw [PiLp.inner_apply]
    simp
  rw [nesterovBenchmark_def, norm_sq_nesterovLinear, h0]
  ring

private lemma norm_sq_nesterovLinear_le_four_mul (d : ℕ) [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖nesterovLinear d v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [norm_sq_nesterovLinear]
  have hdiff : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a + b)]
  have hsum_diff :
      ∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2 ≤
        2 * (∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2) +
          2 * (∑ i : Fin m, (v ⟨i.1, by have := i.2; omega⟩) ^ 2) := by
    calc ∑ i : Fin m,
          (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2
        ≤ ∑ i : Fin m,
            (2 * (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2 +
              2 * (v ⟨i.1, by have := i.2; omega⟩) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hdiff _ _
      _ = 2 * (∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2) +
            2 * (∑ i : Fin m, (v ⟨i.1, by have := i.2; omega⟩) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 :
      ∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2 =
        ‖v‖ ^ 2 - (v ⟨0, Nat.succ_pos m⟩) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h0_eq : v 0 = v ⟨0, Nat.succ_pos m⟩ := rfl
    have hsum_eq :
        ∑ i : Fin m, (v i.succ) ^ 2 =
          ∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2 := rfl
    rw [h0_eq, hsum_eq]
    ring
  have h2 :
      ∑ i : Fin m, (v ⟨i.1, by have := i.2; omega⟩) ^ 2 =
        ‖v‖ ^ 2 - (v ⟨m, Nat.lt_succ_self m⟩) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    have hlast_eq : v (Fin.last m) = v ⟨m, Nat.lt_succ_self m⟩ := rfl
    have hsum_eq :
        ∑ i : Fin m, (v i.castSucc) ^ 2 =
          ∑ i : Fin m, (v ⟨i.1, by have := i.2; omega⟩) ^ 2 := rfl
    rw [hlast_eq, hsum_eq]
    ring
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  calc (v ⟨0, Nat.succ_pos m⟩) ^ 2 +
        (∑ i : Fin m,
          (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2) +
        (v ⟨m, Nat.lt_succ_self m⟩) ^ 2
      ≤ (v ⟨0, Nat.succ_pos m⟩) ^ 2 +
          (2 * (∑ i : Fin m, (v ⟨i.1 + 1, by have := i.2; omega⟩) ^ 2) +
            2 * (∑ i : Fin m, (v ⟨i.1, by have := i.2; omega⟩) ^ 2)) +
          (v ⟨m, Nat.lt_succ_self m⟩) ^ 2 := by linarith [hsum_diff]
    _ = 4 * ‖v‖ ^ 2 - (v ⟨0, Nat.succ_pos m⟩) ^ 2 - (v ⟨m, Nat.lt_succ_self m⟩) ^ 2 := by
        rw [h1, h2]; ring
    _ ≤ 4 * ‖v‖ ^ 2 := by
        linarith [sq_nonneg (v ⟨0, Nat.succ_pos m⟩), sq_nonneg (v ⟨m, Nat.lt_succ_self m⟩)]

private lemma opNorm_nesterovLinear_le_two (d : ℕ) [NeZero d] :
    ‖nesterovLinear d‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖nesterovLinear d v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact norm_sq_nesterovLinear_le_four_mul d v
  calc ‖nesterovLinear d v‖
      = Real.sqrt (‖nesterovLinear d v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ‖v‖ := Real.sqrt_sq (by positivity)

private lemma norm_sq_le_sq_dim_mul_norm_sq_nesterovLinear (d : ℕ) [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 ≤ (d : ℝ) ^ 2 * ‖nesterovLinear d v‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hcoord :
      ∀ k : Fin (m + 1), (v k) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ‖nesterovLinear (m + 1) v‖ ^ 2 := by
    intro k
    let δ : Fin (k.1 + 1) → ℝ := fun j ↦
      if hj : j.1 = 0 then v ⟨0, Nat.succ_pos m⟩
      else v ⟨j.1, by omega⟩ - v ⟨j.1 - 1, by omega⟩
    have htele : ∀ n : ℕ, (hn : n ≤ k.1) →
        ∑ j : Fin (n + 1), (if hj : j.1 = 0 then v ⟨0, Nat.succ_pos m⟩
          else v ⟨j.1, by omega⟩ - v ⟨j.1 - 1, by omega⟩) = v ⟨n, by omega⟩ := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        change (∑ j : Fin (n + 1), if hj : j.1 = 0 then v ⟨0, Nat.succ_pos m⟩
            else v ⟨j.1, by omega⟩ - v ⟨j.1 - 1, by omega⟩) +
          (if hj : (n + 1) = 0 then v ⟨0, Nat.succ_pos m⟩
            else v ⟨n + 1, by omega⟩ - v ⟨(n + 1) - 1, by omega⟩) = v ⟨n + 1, by omega⟩
        rw [ih (by omega)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        ring
    have hvk : v k = ∑ j : Fin (k.1 + 1), δ j := by
      simpa [δ, Fin.eta] using (htele k.1 le_rfl).symm
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := δ)
    rw [Finset.card_univ, Fintype.card_fin, ← hvk] at hcs
    have hsum_δ :
        ∑ j : Fin (k.1 + 1), (δ j) ^ 2 =
          (v ⟨0, Nat.succ_pos m⟩) ^ 2 +
            ∑ i : Fin k.1, (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [δ]
    have hsum_le :
        ∑ i : Fin k.1, (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 ≤
          ∑ i : Fin m,
            (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2 := by
      have hk_le : k.1 ≤ m := Nat.le_of_lt_succ k.2
      let f_m : Fin m → ℝ := fun i ↦
        (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2
      have hsub :
          ∑ i : Fin k.1, (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 =
            ∑ i ∈ Finset.univ.map ⟨Fin.castLE hk_le, Fin.castLE_injective hk_le⟩, f_m i := by
        rw [Finset.sum_map]
        rfl
      rw [hsub]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
    have hle_Mv : ∑ j : Fin (k.1 + 1), (δ j) ^ 2 ≤ ‖nesterovLinear (m + 1) v‖ ^ 2 := by
      rw [hsum_δ, norm_sq_nesterovLinear]
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      have h1_le :
          (v ⟨0, Nat.succ_pos m⟩) ^ 2 +
              ∑ i : Fin k.1, (v ⟨i.1 + 1, by omega⟩ - v ⟨i.1, by omega⟩) ^ 2 ≤
            (v ⟨0, Nat.succ_pos m⟩) ^ 2 +
              ∑ i : Fin m,
                (v ⟨i.1 + 1, by have := i.2; omega⟩ - v ⟨i.1, by have := i.2; omega⟩) ^ 2 :=
        add_le_add (le_refl _) hsum_le
      exact h1_le.trans (le_add_of_nonneg_right (sq_nonneg (v ⟨m, Nat.lt_succ_self m⟩)))
    have hk_cast : ((k.1 + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))
    calc (v k) ^ 2
        ≤ ((k.1 + 1 : ℕ) : ℝ) * ∑ j : Fin (k.1 + 1), (δ j) ^ 2 := hcs
      _ ≤ ((m + 1 : ℕ) : ℝ) * ‖nesterovLinear (m + 1) v‖ ^ 2 :=
          mul_le_mul hk_cast hle_Mv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ k : Fin (m + 1), (v k) ^ 2
      ≤ ∑ _k : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * ‖nesterovLinear (m + 1) v‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * ‖nesterovLinear (m + 1) v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma hasGradientAt_nesterovBenchmark (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (nesterovBenchmark d)
      ((nesterovLinear d).adjoint (nesterovLinear d θ) -
        EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)) θ := by
  have heq : nesterovBenchmark d =
      fun x ↦ (1 : ℝ) / 2 * ‖nesterovLinear d x‖ ^ 2 + 0 -
        ⟪EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ), x⟫ := funext fun x ↦ by
    simpa [add_zero] using nesterovBenchmark_eq_half_norm_sq_sub_inner d x
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hquad :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0)
        (innerSL ℝ (nesterovLinear d θ)) (nesterovLinear d θ) := by
    have h := (((HasFDerivAt.norm_sq (hasFDerivAt_id (nesterovLinear d θ))).const_mul
      ((1 : ℝ) / 2)).add_const 0)
    refine h.congr_fderiv ?_
    ext u
    simp [innerSL_apply_apply]
  have hcomp :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 2 * ‖nesterovLinear d x‖ ^ 2 + 0)
        ((innerSL ℝ (nesterovLinear d θ)).comp (nesterovLinear d)) θ :=
    hquad.comp θ (nesterovLinear d).hasFDerivAt
  have hsub := hcomp.sub (innerSL ℝ (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ))).hasFDerivAt
  refine hsub.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Differentiability of `nesterovBenchmark d` in every positive dimension. -/
theorem differentiable_nesterovBenchmark (d : ℕ) [NeZero d] :
    Differentiable ℝ (nesterovBenchmark d) := fun θ ↦
  (hasGradientAt_nesterovBenchmark d θ).differentiableAt

private lemma gradient_nesterovBenchmark (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    ∇ (nesterovBenchmark d) θ =
      (nesterovLinear d).adjoint (nesterovLinear d θ) -
        EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) :=
  (hasGradientAt_nesterovBenchmark d θ).gradient

/-- `nesterovBenchmark d` is `4`-smooth (`IsLSmooth 4 (nesterovBenchmark d)`) in every positive
dimension. -/
theorem isLSmooth_nesterovBenchmark (d : ℕ) [NeZero d] :
    IsLSmooth 4 (nesterovBenchmark d) := by
  rw [isLSmooth_iff]
  refine ⟨differentiable_nesterovBenchmark d, fun x y ↦ ?_⟩
  rw [gradient_nesterovBenchmark d x, gradient_nesterovBenchmark d y]
  have hdiff :
      (nesterovLinear d).adjoint (nesterovLinear d x) -
          EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) -
        ((nesterovLinear d).adjoint (nesterovLinear d y) -
          EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)) =
        (nesterovLinear d).adjoint (nesterovLinear d (x - y)) := by
    rw [sub_sub_sub_cancel_right, ← map_sub, ← map_sub]
  rw [hdiff]
  have hadj : ‖(nesterovLinear d).adjoint‖ ≤ 2 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact opNorm_nesterovLinear_le_two d
  calc ‖(nesterovLinear d).adjoint (nesterovLinear d (x - y))‖
      ≤ ‖(nesterovLinear d).adjoint‖ * ‖nesterovLinear d (x - y)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (2 * ‖x - y‖) :=
        mul_le_mul hadj ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_nesterovLinear_le_two d) (norm_nonneg _)))
          (norm_nonneg _) (by norm_num)
    _ = 4 * ‖x - y‖ := by ring

/-- `nesterovBenchmark d` is `(1 / d ^ 2)`-strongly convex in every positive dimension. -/
theorem isStronglyConvex_nesterovBenchmark (d : ℕ) [NeZero d] :
    IsStronglyConvex (1 / (d : ℝ) ^ 2) (nesterovBenchmark d) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  rw [isStronglyConvex_iff]
  refine ⟨by positivity, differentiable_nesterovBenchmark d, fun x y ↦ ?_⟩
  have hident :
      nesterovBenchmark d y - nesterovBenchmark d x - ⟪∇ (nesterovBenchmark d) x, y - x⟫ =
        (1 / 2 : ℝ) * ‖nesterovLinear d (y - x)‖ ^ 2 := by
    rw [nesterovBenchmark_eq_half_norm_sq_sub_inner d y,
      nesterovBenchmark_eq_half_norm_sq_sub_inner d x, gradient_nesterovBenchmark d x,
      inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
    simp only [inner_sub_right]
    have hnorm_sub :
        ‖nesterovLinear d y - nesterovLinear d x‖ ^ 2 =
          ‖nesterovLinear d y‖ ^ 2 - 2 * ⟪nesterovLinear d x, nesterovLinear d y⟫ +
            ‖nesterovLinear d x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hnorm_sub, real_inner_self_eq_norm_sq]
    ring
  have hlow : (1 / (d : ℝ) ^ 2) * ‖y - x‖ ^ 2 ≤ ‖nesterovLinear d (y - x)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (sq_pos_of_pos hd_pos), mul_comm]
    exact norm_sq_le_sq_dim_mul_norm_sq_nesterovLinear d (y - x)
  linarith

/-- `nesterovBenchmark d` is convex with bounded sublevel sets in every positive dimension. -/
theorem isConvexWithBoundedSublevel_nesterovBenchmark (d : ℕ) [NeZero d] :
    IsConvexWithBoundedSublevel (nesterovBenchmark d) :=
  (isStronglyConvex_nesterovBenchmark d).isConvexWithBoundedSublevel

/-- `nesterovBenchmark d` attains a global minimum in every positive dimension. -/
theorem hasGlobalMinimizer_nesterovBenchmark (d : ℕ) [NeZero d] :
    HasGlobalMinimizer (nesterovBenchmark d) :=
  (isConvexWithBoundedSublevel_nesterovBenchmark d).hasGlobalMinimizer

/-- `nesterovBenchmark d` is bounded below in every positive dimension. -/
theorem bddBelow_nesterovBenchmark (d : ℕ) [NeZero d] :
    BddBelow (Set.range (nesterovBenchmark d)) :=
  (isStronglyConvex_nesterovBenchmark d).bddBelow

/-- At the initial iterate `θ¹ = 0`, the gradient of `nesterovBenchmark d` is `-e₀ ≠ 0`. -/
theorem grad_nesterovBenchmark_zero_ne_zero (d : ℕ) [NeZero d] :
    ∇ (nesterovBenchmark d) 0 ≠ 0 := by
  rw [gradient_nesterovBenchmark, map_zero, map_zero, zero_sub, neg_ne_zero]
  intro h0
  simpa using congrArg norm h0

/-- The initial iterate `0` is strictly distinct from the unique global minimizer of
`nesterovBenchmark d`. -/
theorem zero_ne_uniqueMinimizer_nesterovBenchmark (d : ℕ) [NeZero d] :
    (0 : EuclideanSpace ℝ (Fin d)) ≠ uniqueMinimizer (isStronglyConvex_nesterovBenchmark d) := by
  intro heq
  have hmin : IsMinOn (nesterovBenchmark d) univ (0 : EuclideanSpace ℝ (Fin d)) := by
    rw [heq]
    exact isMinOn_uniqueMinimizer (isStronglyConvex_nesterovBenchmark d)
  exact grad_nesterovBenchmark_zero_ne_zero d
    ((isLSmooth_nesterovBenchmark d).hasLipschitzGrad.grad_eq_zero_of_isMin hmin)

/-- High-dimensional benchmark instantiation (`d = 500`, `θ¹ = 0`,
`α_t = 4 / t ^ (51 / 100)`, `ε = 1 / 100`, uniform unit-sphere directions): `0 ≠ θ*`,
`bestGradNorm =o[atTop] (1 / T ^ (49 / 100))` almost surely, and `‖∇ f(θ^T)‖ → 0` almost surely
and in expectation. -/
theorem nesterovBenchmark_500_stp_convergence :
    let f : EuclideanSpace ℝ (Fin 500) → ℝ := nesterovBenchmark 500
    let D : Measure (EuclideanSpace ℝ (Fin 500)) := embeddedUniformSphereMeasure 500
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin 500)) := canonicalMeasure D
    let s : ℕ → (ℕ → EuclideanSpace ℝ (Fin 500)) → EuclideanSpace ℝ (Fin 500) :=
      canonicalDirections
    let α : ℕ → ℝ := fun t ↦ 4 / (t : ℝ) ^ (51 / 100 : ℝ)
    let θ : ℕ → (ℕ → EuclideanSpace ℝ (Fin 500)) → EuclideanSpace ℝ (Fin 500) :=
      stpIterate f 0 α s
    (0 : EuclideanSpace ℝ (Fin 500)) ≠ uniqueMinimizer (isStronglyConvex_nesterovBenchmark 500) ∧
      (∀ᵐ ω ∂P,
        (fun T : ℕ ↦ bestGradNorm f (normSeminorm ℝ (EuclideanSpace ℝ (Fin 500)))
          (fun t ↦ θ t ω) T) =o[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) ^ (49 / 100 : ℝ))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ ‖∇ f (θ T ω)‖) atTop (𝓝 0)) ∧
      Tendsto (fun T : ℕ ↦ ∫ ω, ‖∇ f (θ T ω)‖ ∂P) atTop (𝓝 0) := by
  intro f D P s α θ
  have hf := isLSmooth_nesterovBenchmark 500
  have hbdd := bddBelow_nesterovBenchmark 500
  have hS := isIIDSample_canonical D
  have hs_meas : ∀ t ≥ 1, Measurable (s t) := (isIIDSample_iff.mp hS).2.2.1
  have hθ := isSTPTrajectory_stpIterate hf.continuous 0 α s hs_meas
  have hε : (1 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hα : ∀ t ≥ 1, α t = 4 / (t : ℝ) ^ (1 / 2 + (1 / 100 : ℝ)) := fun t _ ↦ by
    dsimp [α]; norm_num
  have hbest := ae_bestGradNorm_uniformSphere_isLittleO_rpow hbdd hf hS hθ
    (by norm_num : (0 : ℝ) < 4) hε hα
  have hbest' :
      ∀ᵐ ω ∂P,
        (fun T : ℕ ↦ bestGradNorm f (normSeminorm ℝ (EuclideanSpace ℝ (Fin 500)))
          (fun t ↦ θ t ω) T) =o[atTop] (fun T : ℕ ↦ 1 / (T : ℝ) ^ (49 / 100 : ℝ)) := by
    simpa only [show (1 / 2 : ℝ) - (1 / 100 : ℝ) = (49 / 100 : ℝ) by norm_num] using hbest
  obtain ⟨_, _, hae_grad, hint_grad⟩ :=
    ae_tendsto_and_tendsto_integral_grad_uniformSphere_of_rpow_step
      hbdd hf hS hθ (by norm_num : (0 : ℝ) < 4) hε hα
  exact ⟨zero_ne_uniqueMinimizer_nesterovBenchmark 500, hbest', hae_grad, hint_grad⟩

/-- Smooth convex STP complexity `O(d / T)` in expectation and `o(1 / T ^ (1 - ε))` almost surely
on `nesterovBenchmark d` with uniform unit-sphere directions in every positive dimension. -/
theorem nesterovBenchmark_convex_uniformSphere_rates (d : ℕ) [NeZero d]
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2)) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := nesterovBenchmark d
    let D : Measure (EuclideanSpace ℝ (Fin d)) := embeddedUniformSphereMeasure d
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := canonicalMeasure D
    let s : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      canonicalDirections
    let θStar : EuclideanSpace ℝ (Fin d) :=
      uniqueMinimizer (isStronglyConvex_nesterovBenchmark d)
    let R : ℝ := sublevelRadius f (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) 0 θStar
    let μD : ℝ := 1 / Real.sqrt (2 * Real.pi * (d : ℝ))
    let αInv : ℕ → ℝ := fun t ↦ (2 * R / μD) / (t : ℝ)
    let αPoly : ℕ → ℝ := fun t ↦ α₀ / (t : ℝ) ^ (1 - β)
    (0 : EuclideanSpace ℝ (Fin d)) ≠ θStar ∧
      ((fun T : ℕ ↦ ∫ ω, f (stpIterate f 0 αInv s T ω) ∂P - f θStar) =O[atTop]
        (fun T : ℕ ↦ (d : ℝ) / (T : ℝ))) ∧
      (∀ᵐ ω ∂P, ∀ ε ∈ Set.Ioo (2 * β) 1,
        (fun T : ℕ ↦ f (stpIterate f 0 αPoly s T ω) - f θStar) =o[atTop]
          (fun T : ℕ ↦ 1 / (T : ℝ) ^ (1 - ε))) := by
  intro f D P s θStar R μD αInv αPoly
  have hf := isLSmooth_nesterovBenchmark d
  have hsc := isStronglyConvex_nesterovBenchmark d
  have hmin : IsMinOn f univ θStar := isMinOn_uniqueMinimizer hsc
  have hcvx := isConvexWithBoundedSublevel_nesterovBenchmark d
  have hS := isIIDSample_canonical D
  have hs_meas : ∀ t ≥ 1, Measurable (s t) := (isIIDSample_iff.mp hS).2.2.1
  have hθInv := isSTPTrajectory_stpIterate hf.continuous 0 αInv s hs_meas
  have hθPoly := isSTPTrajectory_stpIterate hf.continuous 0 αPoly s hs_meas
  have hbigO := integral_stp_sub_uniformSphere_isBigO_dim_div hf hmin hcvx hS hθInv
    (fun t _ ↦ rfl)
  have hα_nonneg : ∀ t ≥ 1, 0 ≤ αPoly t := fun t _ ↦ by dsimp [αPoly]; positivity
  have hα_theta : αPoly =Θ[atTop] (fun t : ℕ ↦ 1 / (t : ℝ) ^ (1 - β)) := by
    refine ⟨IsBigO.of_bound α₀ ?_, IsBigO.of_bound α₀⁻¹ ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      rw [Real.norm_of_nonneg (hα_nonneg t ht),
        Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg ht_pos.le _))]
      dsimp [αPoly]
      rw [div_eq_mul_inv, one_div]
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      rw [Real.norm_of_nonneg (hα_nonneg t ht),
        Real.norm_of_nonneg (one_div_nonneg.2 (Real.rpow_nonneg ht_pos.le _))]
      dsimp [αPoly]
      exact le_of_eq (by field_simp [hα₀.ne'])
  have hae := ae_forall_stp_sub_uniformSphere_isLittleO_rpow hf hmin hcvx hS hθPoly
    hβ hα_nonneg hα_theta
  exact ⟨zero_ne_uniqueMinimizer_nesterovBenchmark d, hbigO, hae⟩

/-- Adaptive strongly convex STP geometric convergence in expectation (`O((1 - r) ^ T)`) and almost
surely (`o((1 - sParam * r) ^ T)`) on `nesterovBenchmark d` with uniform unit-sphere directions in
every positive dimension, where `r = (1 / d ^ 2) / (2 * π * d * 4)`. -/
theorem nesterovBenchmark_adaptive_uniformSphere_rates (d : ℕ) [NeZero d] :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := nesterovBenchmark d
    let D : Measure (EuclideanSpace ℝ (Fin d)) := embeddedUniformSphereMeasure d
    let P : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := canonicalMeasure D
    let s : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      canonicalDirections
    let θStar : EuclideanSpace ℝ (Fin d) :=
      uniqueMinimizer (isStronglyConvex_nesterovBenchmark d)
    let μ : ℝ := 1 / (d : ℝ) ^ 2
    let L : ℝ := 4
    let h : ℝ := 2 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L))
    let θ : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      stpAdaptiveIterate f L h 0 s
    (0 : EuclideanSpace ℝ (Fin d)) ≠ θStar ∧
      ((fun T : ℕ ↦ ∫ ω, (f (θ T ω) - f θStar) ∂P) =O[atTop]
        (fun T : ℕ ↦ (1 - μ / (2 * Real.pi * (d : ℝ) * L)) ^ T)) ∧
      (∀ᵐ ω ∂P, ∀ sParam ∈ Ioo (0 : ℝ) 1,
        (fun T : ℕ ↦ f (θ T ω) - f θStar) =o[atTop]
          (fun T : ℕ ↦ (1 - sParam * (μ / (2 * Real.pi * (d : ℝ) * L))) ^ T)) := by
  intro f D P s θStar μ L h θ
  have hf := isLSmooth_nesterovBenchmark d
  have hsc := isStronglyConvex_nesterovBenchmark d
  have hmin : IsMinOn f univ θStar := isMinOn_uniqueMinimizer hsc
  have hS := isIIDSample_canonical D
  have hs_meas : ∀ t ≥ 1, Measurable (s t) := (isIIDSample_iff.mp hS).2.2.1
  have hθ := isAdaptiveSTPTrajectory_stpAdaptiveIterate hf.continuous L h 0 s hs_meas
  have hr_pos : 0 < 1 - μ / (2 * Real.pi * (d : ℝ) * L) := by
    rw [← uniformSphere_rate_eq d μ L]
    exact one_sub_sq_mul_div_pos hf hsc
      (isEuclideanSearchDistribution_embeddedUniformSphereMeasure d) (uniformSphere_muD_lt_one d)
  have hh_lt : 1 / Real.sqrt (1 - μ / (2 * Real.pi * (d : ℝ) * L)) < h := by
    dsimp [h]
    exact div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hr_pos)
  exact ⟨zero_ne_uniqueMinimizer_nesterovBenchmark d,
    integral_adaptive_stp_uniformSphere_isBigO hf hsc hmin hS rfl hθ,
    ae_forall_adaptive_stp_uniformSphere_isLittleO hf hsc hmin hS hh_lt hθ⟩

end NesterovBenchmark

end Papers.arxiv_2501_13886
