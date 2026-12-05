module

/-
Source paper attribution (adapted work):
  Author: Julian G. Soltes.
  Title: "Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
    High-Dimensional Numerical Optimization", arXiv:2511.07836 (2026-08-11 revision),
    https://arxiv.org/abs/2511.07836.
  Copyright (c) 2026 Julian G. Soltes, retained under Creative Commons Attribution 4.0
    International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
    https://creativecommons.org/licenses/by/4.0/legalcode (including the Section 5
    disclaimer of warranties).
  Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import PaperLib.Geometry.Convex.JohnUniqueness

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Uniform.Ball.Radius

/-!
# Hyperellipsoid Sampling, Radial Scaling, and Adaptive Void Filling

This module formalizes under standard Lean axioms the probabilistic and geometric sampling core
of Julian G. Soltes, *Hyperellipsoid Density Sampling: Exploitative Sequences to Accelerate
High-Dimensional Numerical Optimization* (`arXiv:2511.07836`, 2026-08-11 revision,
Sections 2.2.9–2.2.13):

1. **Unit hypersphere initialization** (`unitDirection`): Marsaglia-polar radial normalization
   $\hat{\mathbf{u}} = \mathbf{s} / \|\mathbf{s}\|$ of a standard Gaussian vector
   $\mathbf{s} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_D)$, proving uniformity on the unit sphere
   (`stdGaussian_map_unitDirection`) and stochastic independence of direction and Euclidean norm
   (`indepFun_unitDirection_norm_stdGaussian`).
2. **Dimension-variant radial scaling factor** (`hdsDimConstant`, `chiSqCritical`,
   `hdsRadialScale`): the empirical factor $C_D = 0.55 - 0.01 \log_2(D)$, its strict antitonicity
   on $D \ge 1$, its exact positivity range $1 \le D < 2^{55}$ and positivity on all CEC2017
   benchmark dimensions $D \in \{10, 30, 50, 100\}$, positivity of the $\chi^2_{\alpha, D}$
   critical value and global scale $\lambda = C_D \sqrt{\chi^2_{\alpha, D}}$, and the exact
   Gaussian squared-norm coverage $\mathbb{P}(\|\mathbf{z}\|^2 \le \chi^2_{\alpha, D}) = \alpha$.
3. **Power-law radial scaling** (`radialBallSample`): proof that
   $\mathbf{u} = (q^{1/D}\lambda)\hat{\mathbf{u}}$ with $q \sim \mathrm{Unif}([0, 1])$ and
   $\hat{\mathbf{u}} \sim \mathrm{Unif}(S^{D-1})$ induces `uniformBallMeasure 0 lam`
   (`map_radialBallSample_eq_uniformBallMeasure`), contrasted with the failure of naive linear
   radial scaling $(q \lambda)\hat{\mathbf{u}}$ for all $D \ge 2$
   (`map_linearRadialSample_ne_uniformBallMeasure`).
4. **PCA hyperellipsoid transformation** (`hyperellipsoidBatch`, `hyperellipsoidMap`,
   `openHyperellipsoid`, `closedHyperellipsoid`, `hdsClusterSample`, `hdsGaussianSample`): rowwise
   consistency of $\mathbf{X} = \mathbf{S}\mathbf{\Sigma}\mathbf{P}^\top + \mathbf{C}_k$,
   affine-ellipsoid structure (`Convex.IsEllipsoid`), quadratic-form membership criteria, exact
   Lebesgue volume $(\lambda^D \prod_i \sigma_i) \mathrm{vol}(B_D(0, 1))$ (via `volume.real`), and
   exact pushforward uniformity (`volume[|openHyperellipsoid σ P c lam]`) for both
   sphere-initialized and Gaussian-initialized HDS cluster samples.
5. **Unit-cube rejection and adaptive truncated-normal void filling** (`validSamples`,
   `validCount`, `voidDeficit`, `voidFillMeasure`): unit-cube filtering on $[0, 1]^D$, target
   sample-count conservation, and the coordinatewise $[0, 1]$-truncated normal resampling law
   centered at sparse-region anchor points.

## Main declarations

- **Section 2.2.9**: `Papers.arxiv_2511_07836.unitDirection`,
  `Papers.arxiv_2511_07836.norm_unitDirection`,
  `Papers.arxiv_2511_07836.unitDirection_mem_sphere`,
  `Papers.arxiv_2511_07836.measurable_unitDirection`,
  `Papers.arxiv_2511_07836.unitDirection_eq_coe_sphereDirection`,
  `Papers.arxiv_2511_07836.stdGaussian_map_unitDirection`,
  `Papers.arxiv_2511_07836.indepFun_unitDirection_norm_stdGaussian`.
- **Section 2.2.10**: `Papers.arxiv_2511_07836.hdsDimConstant`,
  `Papers.arxiv_2511_07836.hdsDimConstant_pos_iff`,
  `Papers.arxiv_2511_07836.hdsDimConstant_strictAntiOn`,
  `Papers.arxiv_2511_07836.hdsDimConstant_two_pow_fiftyFive`,
  `Papers.arxiv_2511_07836.hdsDimConstant_pos_of_mem_benchmarks`,
  `Papers.arxiv_2511_07836.defaultConfidenceLevel`, `Papers.arxiv_2511_07836.chiSqCritical`,
  `Papers.arxiv_2511_07836.hdsRadialScale`, `Papers.arxiv_2511_07836.chiSqCritical_pos`,
  `Papers.arxiv_2511_07836.hdsRadialScale_pos`,
  `Papers.arxiv_2511_07836.hdsRadialScale_defaultConfidenceLevel_pos`,
  `Papers.arxiv_2511_07836.stdGaussian_real_norm_sq_le_chiSqCritical`.
- **Section 2.2.11**: `Papers.arxiv_2511_07836.radialBallSample`,
  `Papers.arxiv_2511_07836.map_radialBallSample_eq_uniformBallMeasure`,
  `Papers.arxiv_2511_07836.map_linearRadialSample_ne_uniformBallMeasure`.
- **Section 2.2.12**: `Papers.arxiv_2511_07836.hyperellipsoidBatch`,
  `Papers.arxiv_2511_07836.hyperellipsoidMap`,
  `Papers.arxiv_2511_07836.hyperellipsoidBatch_row_eq_hyperellipsoidMap`,
  `Papers.arxiv_2511_07836.openHyperellipsoid`, `Papers.arxiv_2511_07836.closedHyperellipsoid`,
  `Papers.arxiv_2511_07836.isEllipsoid_closedHyperellipsoid`,
  `Papers.arxiv_2511_07836.mem_openHyperellipsoid_iff`,
  `Papers.arxiv_2511_07836.mem_closedHyperellipsoid_iff`,
  `Papers.arxiv_2511_07836.volume_real_openHyperellipsoid`,
  `Papers.arxiv_2511_07836.volume_real_closedHyperellipsoid`,
  `Papers.arxiv_2511_07836.map_hyperellipsoidMap_uniformBallMeasure`,
  `Papers.arxiv_2511_07836.hdsClusterSample`, `Papers.arxiv_2511_07836.hdsGaussianSample`,
  `Papers.arxiv_2511_07836.map_hdsClusterSample_eq_cond_volume`,
  `Papers.arxiv_2511_07836.map_hdsGaussianSample_eq_cond_volume`.
- **Section 2.2.13**: `Papers.arxiv_2511_07836.validSamples`,
  `Papers.arxiv_2511_07836.validCount`, `Papers.arxiv_2511_07836.voidDeficit`,
  `Papers.arxiv_2511_07836.validCount_add_voidDeficit`, `Papers.arxiv_2511_07836.voidFillMeasure`,
  `Papers.arxiv_2511_07836.isProbabilityMeasure_voidFillMeasure`,
  `Papers.arxiv_2511_07836.voidFillMeasure_compl_univ_pi_Icc`,
  `Papers.arxiv_2511_07836.ae_mem_unitCube_voidFillMeasure`.

## Source correspondence

Source: `HDS.tex` (`arXiv:2511.07836`, 2026-08-11 revision),
Sections 2.2.9–2.2.13 (ll. 130–177) and Section 2.1.1 (ll. 60–61).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Pointwise

namespace Papers.arxiv_2511_07836

/-! ### 1. Unit Hypersphere Initialization (`\hat{u} = s / ‖s‖`) -/

section UnitHypersphere

/-- Radial normalization `s ↦ ‖s‖⁻¹ • s` projecting a vector `s ∈ ℝ^D` onto the unit hypersphere
when `s ≠ 0` (and mapping `0` to `0`). -/
def unitDirection {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) := ‖s‖⁻¹ • s

/-- Definitional expansion of `Papers.arxiv_2511_07836.unitDirection`. -/
theorem unitDirection_def {D : ℕ} (s : EuclideanSpace ℝ (Fin D)) : unitDirection s = ‖s‖⁻¹ • s :=
  rfl

@[simp, grind =]
theorem unitDirection_zero (D : ℕ) : unitDirection (0 : EuclideanSpace ℝ (Fin D)) = 0 := by
  simp [unitDirection]

/-- Every nonzero vector normalizes to unit Euclidean norm. -/
theorem norm_unitDirection {D : ℕ} {s : EuclideanSpace ℝ (Fin D)} (hs : s ≠ 0) :
    ‖unitDirection s‖ = 1 := by
  rw [unitDirection_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hs)]

/-- Every nonzero vector normalizes into the unit sphere `Metric.sphere 0 1`. -/
theorem unitDirection_mem_sphere {D : ℕ} {s : EuclideanSpace ℝ (Fin D)} (hs : s ≠ 0) :
    unitDirection s ∈ sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_unitDirection hs)

/-- Away from the origin, `unitDirection s` agrees with the ambient coercion of
`TauCeti.sphereDirection e s` for any reference point `e` on the unit sphere. -/
theorem unitDirection_eq_coe_sphereDirection {D : ℕ}
    (e : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) {s : EuclideanSpace ℝ (Fin D)} (hs : s ≠ 0) :
    unitDirection s = (TauCeti.sphereDirection e s : EuclideanSpace ℝ (Fin D)) := by
  rw [TauCeti.coe_sphereDirection_of_ne_zero e hs]
  rfl

/-- Radial normalization `unitDirection` is Borel measurable on `EuclideanSpace ℝ (Fin D)`. -/
@[fun_prop]
theorem measurable_unitDirection {D : ℕ} : Measurable (unitDirection (D := D)) := by
  unfold unitDirection; fun_prop

private def canonicalSpherePoint (D : ℕ) [NeZero D] :
    sphere (0 : EuclideanSpace ℝ (Fin D)) 1 :=
  ⟨PiLp.single 2 (⟨0, NeZero.pos D⟩ : Fin D) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩

private theorem ae_ne_zero_stdGaussian (D : ℕ) [NeZero D] :
    ∀ᵐ s ∂stdGaussian (EuclideanSpace ℝ (Fin D)), s ≠ 0 := by
  have hD : (0 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.cast_pos.2 (NeZero.pos D)
  have hzero : stdGaussian (EuclideanSpace ℝ (Fin D)) {(0 : EuclideanSpace ℝ (Fin D))} = 0 := by
    have hpre : {(0 : EuclideanSpace ℝ (Fin D))} =
        (fun s : EuclideanSpace ℝ (Fin D) ↦ ‖s‖ ^ 2) ⁻¹' {(0 : ℝ)} := by ext s; simp
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
      stdGaussian_map_norm_sq]
    exact chiSquaredMeasure_singleton hD 0
  have hset : {s : EuclideanSpace ℝ (Fin D) | ¬ s ≠ 0} = {0} := by ext s; simp
  rw [ae_iff, hset]
  exact hzero

/-- **Marsaglia polar direction law.** For `D ≥ 1`, pushing the standard Gaussian law on `ℝ^D`
forward by `unitDirection` yields the uniform probability measure on the unit sphere embedded in
`ℝ^D`. -/
theorem stdGaussian_map_unitDirection {D : ℕ} [NeZero D] :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).map unitDirection =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin D))).map Subtype.val := by
  let e := canonicalSpherePoint D
  have hae : (unitDirection (D := D)) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin D))]
      fun s ↦ (TauCeti.sphereDirection e s : EuclideanSpace ℝ (Fin D)) :=
    (ae_ne_zero_stdGaussian D).mono fun s hs ↦ unitDirection_eq_coe_sphereDirection e hs
  rw [Measure.map_congr hae, ← stdGaussian_map_sphereDirection e,
    Measure.map_map measurable_subtype_coe (TauCeti.measurable_sphereDirection e)]
  rfl

/-- **Direction–radius independence.** For `D ≥ 1`, the normalized direction `unitDirection s` and
the Euclidean norm `‖s‖` are independent under the standard Gaussian measure on `ℝ^D`. -/
theorem indepFun_unitDirection_norm_stdGaussian {D : ℕ} [NeZero D] :
    IndepFun (unitDirection (D := D)) (fun s ↦ ‖s‖)
      (stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  let e := canonicalSpherePoint D
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (stdGaussian (EuclideanSpace ℝ (Fin D))) (stdGaussian (EuclideanSpace ℝ (Fin D))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hindep := (hlaw.indepFun_sphereDirection_norm_stdGaussian e).comp
    measurable_subtype_coe measurable_id
  refine hindep.congr ?_ Filter.EventuallyEq.rfl
  exact (ae_ne_zero_stdGaussian D).mono fun s hs ↦
    (unitDirection_eq_coe_sphereDirection e hs).symm

end UnitHypersphere

/-! ### 2. Dimension-Variant Constant `C_D` and `χ²_{α, D}` Radial Scale `λ` -/

section RadialScaleFactor

/-- Dimension-variant scaling constant `C_D = 0.55 - 0.01 * log₂(D)` tuning the global radial
spread of hyperellipsoid clusters in dimension `D`. -/
def hdsDimConstant (D : ℕ) : ℝ := 0.55 - 0.01 * Real.logb 2 (D : ℝ)

/-- Definitional expansion of `Papers.arxiv_2511_07836.hdsDimConstant`. -/
theorem hdsDimConstant_def (D : ℕ) : hdsDimConstant D = 0.55 - 0.01 * Real.logb 2 (D : ℝ) := rfl

@[simp, grind =]
theorem hdsDimConstant_one : hdsDimConstant 1 = 0.55 := by simp [hdsDimConstant]

/-- `hdsDimConstant` is strictly decreasing on positive dimensions `D ≥ 1`. -/
theorem hdsDimConstant_strictAntiOn : StrictAntiOn hdsDimConstant (Set.Ici 1) := by
  intro a ha b _ hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ha)
  have hlog : Real.logb 2 (a : ℝ) < Real.logb 2 (b : ℝ) :=
    Real.logb_lt_logb (by norm_num) ha_pos (Nat.cast_lt.2 hab)
  rw [hdsDimConstant_def, hdsDimConstant_def]
  linarith

/-- At `D = 2 ^ 55`, the dimension-variant constant `C_D` vanishes exactly. -/
@[simp]
theorem hdsDimConstant_two_pow_fiftyFive : hdsDimConstant (2 ^ 55) = 0 := by
  rw [hdsDimConstant_def, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- **Exact positivity regime of `C_D`.** For `1 ≤ D`, `0 < hdsDimConstant D` holds if and only if
`D < 2 ^ 55`. -/
theorem hdsDimConstant_pos_iff {D : ℕ} (hD : 1 ≤ D) :
    0 < hdsDimConstant D ↔ D < 2 ^ 55 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  have h55 : (55 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (55 : ℕ)) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]; norm_num
  have hiff : 0 < hdsDimConstant D ↔ Real.logb 2 (D : ℝ) < 55 := by
    rw [hdsDimConstant_def]; constructor <;> intro h <;> linarith
  rw [hiff, h55, Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hD_pos (by positivity)]
  exact_mod_cast Iff.rfl

/-- Above `2 ^ 55`, the empirical linear-in-`log₂(D)` formula `C_D` becomes strictly negative. -/
theorem hdsDimConstant_neg_of_two_pow_fiftyFive_lt {D : ℕ} (hD : 2 ^ 55 < D) :
    hdsDimConstant D < 0 := by
  have h1 : (1 : ℕ) ≤ 2 ^ 55 := Nat.one_le_pow 55 2 (by norm_num)
  have hlt := hdsDimConstant_strictAntiOn h1 (h1.trans hD.le) hD
  rwa [hdsDimConstant_two_pow_fiftyFive] at hlt

/-- On all four CEC2017 benchmark dimensions `D ∈ {10, 30, 50, 100}`, `hdsDimConstant D` is
strictly positive. -/
theorem hdsDimConstant_pos_of_mem_benchmarks {D : ℕ}
    (hD : D ∈ ({10, 30, 50, 100} : Set ℕ)) : 0 < hdsDimConstant D := by
  have hpow : (2 : ℕ) ^ 7 ≤ 2 ^ 55 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  simp only [mem_insert_iff, mem_singleton_iff] at hD
  rcases hD with rfl | rfl | rfl | rfl <;>
    exact (hdsDimConstant_pos_iff (by norm_num)).2 (lt_of_lt_of_le (by omega) hpow)

/-- Default `χ²` confidence level `α = 0.9999` used to capture cluster variance. -/
def defaultConfidenceLevel : ℝ := 0.9999

/-- Definitional value of `Papers.arxiv_2511_07836.defaultConfidenceLevel`. -/
theorem defaultConfidenceLevel_def : defaultConfidenceLevel = 0.9999 := rfl

/-- `defaultConfidenceLevel` lies strictly inside `(0, 1)`. -/
theorem defaultConfidenceLevel_mem_Ioo : defaultConfidenceLevel ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [defaultConfidenceLevel_def]; constructor <;> norm_num

/-- Critical value `χ²_{α, D}` defined as the `α`-quantile of the chi-squared distribution with `D`
degrees of freedom. -/
def chiSqCritical (D : ℕ) (α : ℝ) : ℝ := (chiSquaredMeasure (D : ℝ)).quantile α

/-- Definitional expansion of `Papers.arxiv_2511_07836.chiSqCritical`. -/
theorem chiSqCritical_def (D : ℕ) (α : ℝ) :
    chiSqCritical D α = (chiSquaredMeasure (D : ℝ)).quantile α := rfl

/-- Explicit inverse-regularized-gamma representation of `chiSqCritical D α` for `α ∈ (0, 1)`. -/
theorem chiSqCritical_eq_mul_inverseRegularizedGamma {D : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    chiSqCritical D α = 2 * TauCeti.inverseRegularizedGamma ((D : ℝ) / 2) α := by
  rw [chiSqCritical_def, quantile_chiSquaredMeasure (Nat.cast_nonneg D) hα]

/-- Global radial scaling factor `λ = C_D * √(χ²_{α, D})` applied to hyperellipsoid semi-axes. -/
def hdsRadialScale (D : ℕ) (α : ℝ) : ℝ := hdsDimConstant D * Real.sqrt (chiSqCritical D α)

/-- Definitional expansion of `Papers.arxiv_2511_07836.hdsRadialScale`. -/
theorem hdsRadialScale_def (D : ℕ) (α : ℝ) :
    hdsRadialScale D α = hdsDimConstant D * Real.sqrt (chiSqCritical D α) := rfl

/-- For `D ≥ 1` and confidence level `α ∈ (0, 1)`, the chi-squared critical value `χ²_{α, D}` is
strictly positive. -/
theorem chiSqCritical_pos {D : ℕ} [NeZero D] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < chiSqCritical D α := by
  rw [chiSqCritical_eq_mul_inverseRegularizedGamma hα]
  exact mul_pos two_pos
    (TauCeti.inverseRegularizedGamma_pos (half_pos (Nat.cast_pos.2 (NeZero.pos D))) hα)

/-- For `1 ≤ D < 2 ^ 55` and `α ∈ (0, 1)`, `hdsRadialScale D α` is strictly positive. -/
theorem hdsRadialScale_pos {D : ℕ} [NeZero D] {α : ℝ} (hD : D < 2 ^ 55)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < hdsRadialScale D α := by
  rw [hdsRadialScale_def]
  exact mul_pos ((hdsDimConstant_pos_iff NeZero.one_le).2 hD)
    (Real.sqrt_pos.2 (chiSqCritical_pos hα))

/-- At `defaultConfidenceLevel = 0.9999`, `hdsRadialScale D defaultConfidenceLevel` is strictly
positive for every `1 ≤ D < 2 ^ 55`. -/
theorem hdsRadialScale_defaultConfidenceLevel_pos {D : ℕ} [NeZero D] (hD : D < 2 ^ 55) :
    0 < hdsRadialScale D defaultConfidenceLevel :=
  hdsRadialScale_pos hD defaultConfidenceLevel_mem_Ioo

/-- **Exact Gaussian coverage of `χ²_{α, D}`.** For `D ≥ 1` and `α ∈ (0, 1)`, a standard Gaussian
vector `z ∈ ℝ^D` satisfies `‖z‖ ^ 2 ≤ chiSqCritical D α` with exact probability `α`. -/
theorem stdGaussian_real_norm_sq_le_chiSqCritical {D : ℕ} [NeZero D] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin D))).real {z | ‖z‖ ^ 2 ≤ chiSqCritical D α} = α := by
  have hD : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (NeZero.pos D)
  have _ : IsProbabilityMeasure (chiSquaredMeasure (D : ℝ)) :=
    isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg D)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin D))).map (fun z ↦ ‖z‖ ^ 2) =
      chiSquaredMeasure (D : ℝ) := by simp
  have hpre : {z : EuclideanSpace ℝ (Fin D) | ‖z‖ ^ 2 ≤ chiSqCritical D α} =
      (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ 2) ⁻¹' Set.Iic (chiSqCritical D α) := rfl
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hmap, ← cdf_eq_real,
    cdf_chiSquaredMeasure_eq hD, chiSqCritical_eq_mul_inverseRegularizedGamma hα,
    mul_div_cancel_left₀ _ two_ne_zero]
  exact TauCeti.regularizedGamma_inverseRegularizedGamma (half_pos hD) hα

end RadialScaleFactor

/-! ### 3. Power-Law Radial Scaling (`u = (q^{1/D} λ) \hat{u}`) and Ball Uniformity -/

section RadialScaling

/-- Power-law radial projection mapping a scalar `q ∈ [0, 1]` and unit direction
`u ∈ S^{D - 1}` to `(q ^ D⁻¹ * lam) • u` inside the `D`-ball of radius `lam`. -/
def radialBallSample {D : ℕ} (lam : ℝ) (q : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) : EuclideanSpace ℝ (Fin D) :=
  (q ^ (D : ℝ)⁻¹ * lam) • (u : EuclideanSpace ℝ (Fin D))

/-- Definitional expansion of `Papers.arxiv_2511_07836.radialBallSample`. -/
theorem radialBallSample_def {D : ℕ} (lam q : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    radialBallSample lam q u = (q ^ (D : ℝ)⁻¹ * lam) • (u : EuclideanSpace ℝ (Fin D)) := rfl

/-- `radialBallSample lam` is jointly measurable on `ℝ × S^{D - 1}`. -/
@[fun_prop]
theorem measurable_radialBallSample {D : ℕ} (lam : ℝ) :
    Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      radialBallSample lam p.1 p.2 := by
  unfold radialBallSample; fun_prop

@[simp, grind =]
theorem norm_radialBallSample {D : ℕ} (lam q : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    ‖radialBallSample lam q u‖ = |q ^ (D : ℝ)⁻¹ * lam| := by
  rw [radialBallSample_def, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, mul_one]

/-- For `0 ≤ lam` and `q ∈ [0, 1]`, `radialBallSample lam q u` lies in `closedBall 0 lam`. -/
theorem radialBallSample_mem_closedBall {D : ℕ} {lam q : ℝ} (hlam : 0 ≤ lam)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    radialBallSample lam q u ∈ closedBall (0 : EuclideanSpace ℝ (Fin D)) lam := by
  rw [mem_closedBall_zero_iff, norm_radialBallSample,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.1 _) hlam)]
  exact mul_le_of_le_one_left hlam (Real.rpow_le_one hq.1 hq.2 (inv_nonneg.2 (Nat.cast_nonneg D)))

/-- For `D ≥ 1`, `0 < lam`, and `q ∈ [0, 1)`, `radialBallSample lam q u` lies in `ball 0 lam`. -/
theorem radialBallSample_mem_ball {D : ℕ} [NeZero D] {lam q : ℝ} (hlam : 0 < lam)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    radialBallSample lam q u ∈ ball (0 : EuclideanSpace ℝ (Fin D)) lam := by
  have hD : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos D))
  rw [mem_ball_zero_iff, norm_radialBallSample,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hq.1 _) hlam.le)]
  exact mul_lt_of_lt_one_left hlam (Real.rpow_lt_one hq.1 hq.2 hD)

/-- **Uniform ball theorem for power-law radial scaling.** In dimension `D ≥ 1` with `0 < lam`,
drawing `q ~ Unif([0, 1])` and `u ~ Unif(S^{D - 1})` independently and applying
`radialBallSample lam q u = (q ^ D⁻¹ * lam) • u` yields `uniformBallMeasure 0 lam`. -/
theorem map_radialBallSample_eq_uniformBallMeasure {D : ℕ} [NeZero D] {lam : ℝ} (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ radialBallSample lam p.1 p.2) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin D)) lam := by
  let E := EuclideanSpace ℝ (Fin D)
  let e := canonicalSpherePoint D
  have _ : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have hD : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 (NeZero.pos D)
  have _ : IsProbabilityMeasure (betaMeasure (D : ℝ) 1) := isProbabilityMeasureBeta hD one_pos
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]; exact ⟨by simp⟩
  have hpow : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun q : ℝ ↦ q ^ (D : ℝ)⁻¹) =
      betaMeasure (D : ℝ) 1 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      ← Measure.map_quantile_volume_Ioo (betaMeasure (D : ℝ) 1)]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact (quantile_betaMeasure_one_right hD hq).symm
  have hpolar := map_sphereDirection_prod_uniformBallMeasure e (0 : E) hlam
  simp only [sub_zero, finrank_euclideanSpace_fin] at hpolar
  let scaleMap : sphere (0 : E) 1 × ℝ → E := fun p ↦ (p.2 * lam) • (p.1 : E)
  have hscale_meas : Measurable scaleMap := by unfold scaleMap; fun_prop
  have hfactor : (fun p : ℝ × sphere (0 : E) 1 ↦ radialBallSample lam p.1 p.2) =
      (scaleMap ∘ Prod.map id (fun q : ℝ ↦ q ^ (D : ℝ)⁻¹)) ∘ Prod.swap := rfl
  rw [hfactor, ← Measure.map_map
      (hscale_meas.comp (measurable_id.prodMap (by fun_prop))) measurable_swap, Measure.prod_swap,
    ← Measure.map_map hscale_meas (measurable_id.prodMap (by fun_prop)),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hpow, ← hpolar,
    Measure.map_map hscale_meas ((TauCeti.measurable_sphereDirection e).prodMk (by fun_prop))]
  have hid : scaleMap ∘ (fun x : E ↦ (TauCeti.sphereDirection e x, ‖x‖ / lam)) = id := by
    funext x; simp [scaleMap, div_mul_cancel₀ _ hlam.ne']
  rw [hid, Measure.map_id]

/-- **Failure of naive linear radial scaling.** For `D ≥ 2` and `0 < lam`, scaling a uniform
`[0, 1]` radius linearly as `(q * lam) • u` does *not* yield `uniformBallMeasure 0 lam` (it assigns
mass `1 / 2` rather than `2 ^ (-D)` to `closedBall 0 (lam / 2)`). -/
theorem map_linearRadialSample_ne_uniformBallMeasure {D : ℕ} {lam : ℝ} (hD : 2 ≤ D)
    (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ (p.1 * lam) • (p.2 : EuclideanSpace ℝ (Fin D))) ≠
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin D)) lam := by
  have _ : NeZero D := ⟨by omega⟩
  let E := EuclideanSpace ℝ (Fin D)
  let e := canonicalSpherePoint D
  have _ : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : E) lam) :=
    isProbabilityMeasure_uniformBallMeasure hlam.le
  have _ : IsProbabilityMeasure ((uniformBallMeasure (0 : E) lam).map (fun y ↦ ‖y - 0‖)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let μL := ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (uniformSphereMeasure E)).map
    (fun p : ℝ × sphere (0 : E) 1 ↦ (p.1 * lam) • (p.2 : E))
  intro heq
  have hreal := congrArg (fun ν : Measure E ↦ ν.real (closedBall (0 : E) (lam / 2))) heq
  have hL : μL (closedBall (0 : E) (lam / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_closedBall]
    have hpre : (fun p : ℝ × sphere (0 : E) 1 ↦ (p.1 * lam) • (p.2 : E)) ⁻¹'
        closedBall (0 : E) (lam / 2) = Set.Icc (-(1 / 2)) (1 / 2) ×ˢ Set.univ := by
      ext ⟨q, u⟩
      simp only [mem_preimage, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere u, mul_one, abs_mul, abs_of_pos hlam, mem_prod, mem_Icc,
        mem_univ, and_true, ← abs_le]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, Measure.restrict_apply measurableSet_Icc]
    have hinter : Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
      ext t; simp only [mem_inter_iff, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, h3, _⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1, by linarith⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero]
  have hL_real : μL.real (closedBall (0 : E) (lam / 2)) = 1 / 2 := by
    rw [measureReal_def, hL, ENNReal.toReal_ofReal (by norm_num)]
  have hU_real : (uniformBallMeasure (0 : E) lam).real (closedBall (0 : E) (lam / 2)) =
      (1 / 2 : ℝ) ^ D := by
    have hcdf := cdf_map_norm_sub_uniformBallMeasure (0 : E) hlam.le (lam / 2)
    have hnotneg : ¬ lam / 2 < 0 := not_lt.2 (half_pos hlam).le
    have hnotle : ¬ lam ≤ lam / 2 := not_le.2 (half_lt_self hlam)
    have hdiv : lam / 2 / lam = (1 / 2 : ℝ) := by field_simp
    rw [ite_eq_right hnotneg, ite_eq_right hnotle, finrank_euclideanSpace_fin, hdiv] at hcdf
    rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic] at hcdf
    have hset : (fun y : E ↦ ‖y - 0‖) ⁻¹' Set.Iic (lam / 2) = closedBall (0 : E) (lam / 2) := by
      ext y; simp
    rwa [hset] at hcdf
  rw [hL_real, hU_real] at hreal
  have hpow_le : (1 / 2 : ℝ) ^ D ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  linarith

end RadialScaling

/-! ### 4. Hyperellipsoid Transformation (`X = S Σ Pᵀ + C_k`) and Uniform Hyperellipsoid Law -/

section HyperellipsoidTransformation

/-- Batch matrix transformation `X = S * diag(σ) * Pᵀ + C_k` mapping a matrix `S` of scaled ball
samples (one sample per row) into a cluster hyperellipsoid with semi-axes `σ`, orthogonal PCA
orientation `P`, and centroid `c`. -/
def hyperellipsoidBatch {ι : Type*} {D : ℕ} (S : Matrix ι (Fin D) ℝ)
    (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : Matrix ι (Fin D) ℝ :=
  S * Matrix.diagonal σ * P.transpose + Matrix.of fun _ j ↦ c.ofLp j

/-- Definitional expansion of `Papers.arxiv_2511_07836.hyperellipsoidBatch`. -/
theorem hyperellipsoidBatch_def {ι : Type*} {D : ℕ} (S : Matrix ι (Fin D) ℝ)
    (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ) (c : EuclideanSpace ℝ (Fin D)) :
    hyperellipsoidBatch S σ P c =
      S * Matrix.diagonal σ * P.transpose + Matrix.of fun _ j ↦ c.ofLp j := rfl

/-- Single-sample affine hyperellipsoid transformation `u ↦ P (diag(σ) u) + c` on `ℝ^D`. -/
def hyperellipsoidMap {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c u : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (P *ᵥ (Matrix.diagonal σ *ᵥ u.ofLp)) + c

/-- Definitional expansion of `Papers.arxiv_2511_07836.hyperellipsoidMap`. -/
theorem hyperellipsoidMap_def {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c u : EuclideanSpace ℝ (Fin D)) :
    hyperellipsoidMap σ P c u = WithLp.toLp 2 (P *ᵥ (Matrix.diagonal σ *ᵥ u.ofLp)) + c := rfl

@[simp, grind =]
theorem hyperellipsoidMap_zero {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : hyperellipsoidMap σ P c 0 = c := by
  ext j; simp [hyperellipsoidMap]

/-- Every row `r` of `hyperellipsoidBatch S σ P c` agrees with `hyperellipsoidMap σ P c` applied
to row `r` of `S`. -/
theorem hyperellipsoidBatch_row_eq_hyperellipsoidMap {ι : Type*} {D : ℕ}
    (S : Matrix ι (Fin D) ℝ) (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (r : ι) :
    WithLp.toLp 2 (hyperellipsoidBatch S σ P c r) =
      hyperellipsoidMap σ P c (WithLp.toLp 2 (S r)) := by
  rw [hyperellipsoidBatch_def, hyperellipsoidMap_def]
  ext j
  simp only [PiLp.add_apply, Matrix.add_apply, Matrix.of_apply]
  congr 1
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mulVec_diagonal]
  ring

private def hyperellipsoidLinear {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm.toLinearMap ∘ₗ
    Matrix.toLin' (P * Matrix.diagonal σ) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).toLinearMap)

private theorem hyperellipsoidLinear_apply {D : ℕ} (σ : Fin D → ℝ)
    (P : Matrix (Fin D) (Fin D) ℝ) (u : EuclideanSpace ℝ (Fin D)) :
    hyperellipsoidLinear σ P u = WithLp.toLp 2 (P *ᵥ (Matrix.diagonal σ *ᵥ u.ofLp)) := by
  ext j; simp [hyperellipsoidLinear, Matrix.mulVec_mulVec]

private theorem hyperellipsoidMap_eq_linear_add {D : ℕ} (σ : Fin D → ℝ)
    (P : Matrix (Fin D) (Fin D) ℝ) (c u : EuclideanSpace ℝ (Fin D)) :
    hyperellipsoidMap σ P c u = hyperellipsoidLinear σ P u + c := by
  rw [hyperellipsoidMap_def, hyperellipsoidLinear_apply]

/-- `hyperellipsoidMap σ P c` is Borel measurable on `EuclideanSpace ℝ (Fin D)`. -/
@[fun_prop]
theorem measurable_hyperellipsoidMap {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) : Measurable (hyperellipsoidMap σ P c) := by
  have h : hyperellipsoidMap σ P c = fun u ↦ hyperellipsoidLinear σ P u + c :=
    funext (hyperellipsoidMap_eq_linear_add σ P c)
  rw [h]; fun_prop

private def hyperellipsoidLinearEquiv {D : ℕ} {σ : Fin D → ℝ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i) :
    EuclideanSpace ℝ (Fin D) ≃L[ℝ] EuclideanSpace ℝ (Fin D) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (hyperellipsoidLinear σ P :
        EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
      invFun := fun y ↦ WithLp.toLp 2 (fun i ↦ (P.transpose *ᵥ y.ofLp) i / σ i)
      left_inv := fun u ↦ by
        have hPtP : P.transpose * P = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin D) ℝ).1 hP
        change WithLp.toLp 2
          (fun i ↦ (P.transpose *ᵥ (hyperellipsoidLinear σ P u).ofLp) i / σ i) = u
        rw [hyperellipsoidLinear_apply]
        have hmul : P.transpose *ᵥ (P *ᵥ (Matrix.diagonal σ *ᵥ u.ofLp)) =
            Matrix.diagonal σ *ᵥ u.ofLp := by rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
        ext i; change (P.transpose *ᵥ (P *ᵥ (Matrix.diagonal σ *ᵥ u.ofLp))) i / σ i = u.ofLp i
        rw [hmul, Matrix.mulVec_diagonal, mul_div_cancel_left₀ _ (hσ i).ne']
      right_inv := fun y ↦ by
        have hPPt : P * P.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).1 hP
        change hyperellipsoidLinear σ P (WithLp.toLp 2 fun i ↦ (P.transpose *ᵥ y.ofLp) i / σ i) = y
        rw [hyperellipsoidLinear_apply]
        have hdiag : (Matrix.diagonal σ *ᵥ fun i ↦ (P.transpose *ᵥ y.ofLp) i / σ i) =
            P.transpose *ᵥ y.ofLp := by
          ext i; rw [Matrix.mulVec_diagonal, mul_div_cancel₀ _ (hσ i).ne']
        ext j
        change (P *ᵥ (Matrix.diagonal σ *ᵥ fun i ↦ (P.transpose *ᵥ y.ofLp) i / σ i)) j = y.ofLp j
        rw [hdiag, Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec] }

private theorem hyperellipsoidLinearEquiv_apply {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (u : EuclideanSpace ℝ (Fin D)) :
    hyperellipsoidLinearEquiv hP hσ u = hyperellipsoidLinear σ P u := rfl

private theorem hyperellipsoidLinearEquiv_symm_apply {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (y : EuclideanSpace ℝ (Fin D)) :
    (hyperellipsoidLinearEquiv hP hσ).symm y =
      WithLp.toLp 2 (fun i ↦ (P.transpose *ᵥ y.ofLp) i / σ i) := rfl

private theorem abs_det_hyperellipsoidLinear {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) :
    |LinearMap.det (hyperellipsoidLinear σ P :
      EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))| = ∏ i, σ i := by
  have hdet_eq : LinearMap.det (hyperellipsoidLinear σ P :
      EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)) = (P * Matrix.diagonal σ).det :=
    (LinearMap.det_conj (Matrix.toLin' (P * Matrix.diagonal σ))
      (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm).trans (LinearMap.det_toLin' _)
  have hP_sq : P.det * P.det = 1 := by
    have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).1 hP)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hP_abs : |P.det| = 1 := by
    have h1 : |P.det| * |P.det| = 1 := by rw [← abs_mul, hP_sq, abs_one]
    nlinarith [abs_nonneg P.det]
  rw [hdet_eq, Matrix.det_mul, Matrix.det_diagonal, abs_mul, hP_abs, one_mul,
    abs_of_pos (Finset.prod_pos fun i _ ↦ hσ i)]

/-- Open cluster hyperellipsoid `hyperellipsoidMap σ P c '' ball 0 lam` in `ℝ^D`. -/
def openHyperellipsoid {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperellipsoidMap σ P c '' ball (0 : EuclideanSpace ℝ (Fin D)) lam

/-- Definitional expansion of `Papers.arxiv_2511_07836.openHyperellipsoid`. -/
theorem openHyperellipsoid_def {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    openHyperellipsoid σ P c lam =
      hyperellipsoidMap σ P c '' ball (0 : EuclideanSpace ℝ (Fin D)) lam := rfl

/-- Closed cluster hyperellipsoid `hyperellipsoidMap σ P c '' closedBall 0 lam` in `ℝ^D`. -/
def closedHyperellipsoid {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperellipsoidMap σ P c '' closedBall (0 : EuclideanSpace ℝ (Fin D)) lam

/-- Definitional expansion of `Papers.arxiv_2511_07836.closedHyperellipsoid`. -/
theorem closedHyperellipsoid_def {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    closedHyperellipsoid σ P c lam =
      hyperellipsoidMap σ P c '' closedBall (0 : EuclideanSpace ℝ (Fin D)) lam := rfl

/-- The open hyperellipsoid is contained in the closed hyperellipsoid of the same parameters. -/
theorem openHyperellipsoid_subset_closedHyperellipsoid {D : ℕ} (σ : Fin D → ℝ)
    (P : Matrix (Fin D) (Fin D) ℝ) (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    openHyperellipsoid σ P c lam ⊆ closedHyperellipsoid σ P c lam :=
  image_mono ball_subset_closedBall

/-- Under orthogonal `P` and positive semi-axes `σ i > 0`, `openHyperellipsoid σ P c lam` is
an open subset of `ℝ^D`. -/
theorem isOpen_openHyperellipsoid {D : ℕ} {σ : Fin D → ℝ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    IsOpen (openHyperellipsoid σ P c lam) := by
  let L := hyperellipsoidLinearEquiv hP hσ
  have heq : openHyperellipsoid σ P c lam = (fun x ↦ x + c) '' (L '' ball 0 lam) := by
    rw [openHyperellipsoid_def, ← image_comp]; congr 1; funext u
    exact hyperellipsoidMap_eq_linear_add σ P c u
  rw [heq]
  exact (Homeomorph.addRight c).isOpenMap _ (L.toHomeomorph.isOpenMap _ isOpen_ball)

/-- Under orthogonal `P` and positive semi-axes `σ i > 0`, `openHyperellipsoid σ P c lam` is
Borel measurable. -/
theorem measurableSet_openHyperellipsoid {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    MeasurableSet (openHyperellipsoid σ P c lam) :=
  (isOpen_openHyperellipsoid hP hσ c lam).measurableSet

/-- **Ellipsoid geometry.** For orthogonal `P`, positive semi-axes `σ i > 0`, and `0 < lam`,
`closedHyperellipsoid σ P c lam` is an affine ellipsoid (`Convex.IsEllipsoid`). -/
theorem isEllipsoid_closedHyperellipsoid {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    Convex.IsEllipsoid (closedHyperellipsoid σ P c lam) := by
  let L := (hyperellipsoidLinearEquiv hP hσ).toLinearEquiv
  let Sscale := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin D)) lam hlam.ne'
  rw [Convex.isEllipsoid_iff_exists_linearEquiv_add]
  refine ⟨Sscale.trans L, c, ?_⟩
  have hball : (lam • ·) '' closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 =
      closedBall (0 : EuclideanSpace ℝ (Fin D)) lam := by
    ext y; simp only [mem_image, mem_closedBall_zero_iff]
    refine ⟨?_, fun hy ↦ ⟨lam⁻¹ • y, ?_, smul_inv_smul₀ hlam.ne' y⟩⟩
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hlam.le]; exact mul_le_of_le_one_right hlam.le hz
    · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_le_one₀ hlam]
  rw [closedHyperellipsoid_def, ← hball, ← image_comp]; congr 1; funext z
  exact hyperellipsoidMap_eq_linear_add σ P c (lam • z)

private theorem mem_image_hyperellipsoidMap_iff {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D))
    (A : Set (EuclideanSpace ℝ (Fin D))) (x : EuclideanSpace ℝ (Fin D)) :
    x ∈ hyperellipsoidMap σ P c '' A ↔ (hyperellipsoidLinearEquiv hP hσ).symm (x - c) ∈ A := by
  let L := hyperellipsoidLinearEquiv hP hσ
  rw [mem_image]
  refine ⟨?_, fun hx ↦ ⟨L.symm (x - c), hx, ?_⟩⟩
  · rintro ⟨u, hu, rfl⟩
    rwa [hyperellipsoidMap_eq_linear_add, add_sub_cancel_right,
      ← hyperellipsoidLinearEquiv_apply hP hσ, L.symm_apply_apply]
  · rw [hyperellipsoidMap_eq_linear_add, ← hyperellipsoidLinearEquiv_apply hP hσ,
      L.apply_symm_apply, sub_add_cancel]

/-- **Quadratic-form characterization of `openHyperellipsoid`.** Under orthogonal `P`, `σ i > 0`,
and `0 < lam`, a point `x ∈ ℝ^D` belongs to `openHyperellipsoid σ P c lam` if and only if its
PCA-aligned standardized coordinates satisfy `∑ i, ((Pᵀ *ᵥ (x - c)) i / σ i) ^ 2 < lam ^ 2`. -/
theorem mem_openHyperellipsoid_iff {D : ℕ} {σ : Fin D → ℝ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ openHyperellipsoid σ P c lam ↔
      ∑ i, ((P.transpose *ᵥ (x - c).ofLp) i / σ i) ^ 2 < lam ^ 2 := by
  rw [openHyperellipsoid_def, mem_image_hyperellipsoidMap_iff hP hσ c, mem_ball_zero_iff,
    ← sq_lt_sq₀ (norm_nonneg _) hlam.le, EuclideanSpace.real_norm_sq_eq,
    hyperellipsoidLinearEquiv_symm_apply]

/-- **Quadratic-form characterization of `closedHyperellipsoid`.** Under orthogonal `P`, `σ i > 0`,
and `0 < lam`, a point `x ∈ ℝ^D` belongs to `closedHyperellipsoid σ P c lam` if and only if
`∑ i, ((Pᵀ *ᵥ (x - c)) i / σ i) ^ 2 ≤ lam ^ 2`. -/
theorem mem_closedHyperellipsoid_iff {D : ℕ} {σ : Fin D → ℝ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ closedHyperellipsoid σ P c lam ↔
      ∑ i, ((P.transpose *ᵥ (x - c).ofLp) i / σ i) ^ 2 ≤ lam ^ 2 := by
  rw [closedHyperellipsoid_def, mem_image_hyperellipsoidMap_iff hP hσ c, mem_closedBall_zero_iff,
    ← sq_le_sq₀ (norm_nonneg _) hlam.le, EuclideanSpace.real_norm_sq_eq,
    hyperellipsoidLinearEquiv_symm_apply]

private theorem volume_image_hyperellipsoidMap {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D))
    (A : Set (EuclideanSpace ℝ (Fin D))) :
    volume (hyperellipsoidMap σ P c '' A) = ENNReal.ofReal (∏ i, σ i) * volume A := by
  let L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (hyperellipsoidLinear σ P : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))
  have heq : hyperellipsoidMap σ P c '' A = c +ᵥ (L '' A) := by
    ext y
    simp only [mem_image, mem_vadd_set, vadd_eq_add, hyperellipsoidMap_eq_linear_add]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ ⟨L u, ⟨u, hu, rfl⟩, add_comm (L u) c ▸ huy⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, huy⟩ ↦ ⟨u, hu, add_comm c (L u) ▸ huy⟩⟩
  rw [heq, measure_vadd, Measure.addHaar_image_linearMap volume L,
    abs_det_hyperellipsoidLinear hP hσ]

/-- **Lebesgue volume of `openHyperellipsoid`.** Under orthogonal `P`, `σ i > 0`, and `0 < lam`,
the real Lebesgue volume of `openHyperellipsoid σ P c lam` equals `(lam ^ D * ∏ i, σ i)` times the
volume of the unit `D`-ball. -/
theorem volume_real_openHyperellipsoid {D : ℕ} {σ : Fin D → ℝ} {P : Matrix (Fin D) (Fin D) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hσ : ∀ i, 0 < σ i)
    (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    volume.real (openHyperellipsoid σ P c lam) =
      (lam ^ D * ∏ i, σ i) * volume.real (ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [openHyperellipsoid_def, measureReal_def, volume_image_hyperellipsoidMap hP hσ c,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hσ i).le),
    ← measureReal_def, volume.addHaar_real_ball_of_pos (0 : EuclideanSpace ℝ (Fin D)) hlam,
    finrank_euclideanSpace_fin]
  ring

/-- **Lebesgue volume of `closedHyperellipsoid`.** Under orthogonal `P`, `σ i > 0`, and `0 < lam`,
the real Lebesgue volume of `closedHyperellipsoid σ P c lam` equals `(lam ^ D * ∏ i, σ i)` times
the volume of the unit `D`-ball. -/
theorem volume_real_closedHyperellipsoid {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    volume.real (closedHyperellipsoid σ P c lam) =
      (lam ^ D * ∏ i, σ i) * volume.real (ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [closedHyperellipsoid_def, measureReal_def, volume_image_hyperellipsoidMap hP hσ c,
    measure_congr (volume.addHaar_closedBall_ae_eq_ball_of_ne_zero 0 lam hlam.ne'),
    ← volume_image_hyperellipsoidMap hP hσ c, ← openHyperellipsoid_def, ← measureReal_def,
    volume_real_openHyperellipsoid hP hσ c hlam]

/-- **Uniform hyperellipsoid transport.** Pushing `uniformBallMeasure 0 lam` forward under
`hyperellipsoidMap σ P c` yields Lebesgue measure conditioned on `openHyperellipsoid σ P c lam`. -/
theorem map_hyperellipsoidMap_uniformBallMeasure {D : ℕ} {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin D)) lam).map (hyperellipsoidMap σ P c) =
      volume[|openHyperellipsoid σ P c lam] := by
  let L := hyperellipsoidLinearEquiv hP hσ
  have hf_eq : hyperellipsoidMap σ P c = fun u ↦ c + L u := by
    funext u; rw [hyperellipsoidMap_eq_linear_add, hyperellipsoidLinearEquiv_apply, add_comm]
  have hf_inj : Function.Injective (hyperellipsoidMap σ P c) := by
    rw [hf_eq]; exact (add_right_injective c).comp L.injective
  have hpre : hyperellipsoidMap σ P c ⁻¹' openHyperellipsoid σ P c lam =
      ball (0 : EuclideanSpace ℝ (Fin D)) lam := Set.preimage_image_eq _ hf_inj
  have hdet_pos :
      0 < |(LinearMap.det (L : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D)))⁻¹| := by
    rw [abs_inv]
    exact inv_pos.2 (by
      change 0 < |LinearMap.det (hyperellipsoidLinear σ P :
        EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D))|
      rw [abs_det_hyperellipsoidLinear hP hσ]; exact Finset.prod_pos fun i _ ↦ hσ i)
  have hvol_map :=
    Measure.map_affine_addHaar_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin D))) L c
  rw [← hf_eq] at hvol_map
  rw [uniformBallMeasure_of_ne_zero hlam.ne', ← hpre]
  refine map_cond_preimage (μ := volume) (ν := volume) (measurable_hyperellipsoidMap σ P c)
    (ENNReal.ofReal_pos.2 hdet_pos).ne' ENNReal.ofReal_ne_top (fun A hA ↦ ?_)
    (measurableSet_openHyperellipsoid hP hσ c lam)
  have happly := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin D)) ↦ ν A) hvol_map
  rwa [Measure.map_apply (measurable_hyperellipsoidMap σ P c) hA, _root_.smul_apply,
    smul_eq_mul] at happly

/-- End-to-end single-cluster HDS generator from `q ∈ [0, 1]` and `u ∈ S^{D - 1}`. -/
def hdsClusterSample {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam q : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) : EuclideanSpace ℝ (Fin D) :=
  hyperellipsoidMap σ P c (radialBallSample lam q u)

/-- Definitional expansion of `Papers.arxiv_2511_07836.hdsClusterSample`. -/
theorem hdsClusterSample_def {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam q : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    hdsClusterSample σ P c lam q u = hyperellipsoidMap σ P c (radialBallSample lam q u) := rfl

/-- `hdsClusterSample` is jointly measurable in `(q, u)`. -/
@[fun_prop]
theorem measurable_hdsClusterSample {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    Measurable fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      hdsClusterSample σ P c lam p.1 p.2 :=
  (measurable_hyperellipsoidMap σ P c).comp (measurable_radialBallSample lam)

/-- **Uniformity of `hdsClusterSample`.** For `D ≥ 1`, orthogonal `P`, `σ i > 0`, and `0 < lam`,
drawing `q ~ Unif([0, 1])` and `u ~ Unif(S^{D - 1})` independently yields a sample uniformly
distributed on `openHyperellipsoid σ P c lam`. -/
theorem map_hdsClusterSample_eq_cond_volume {D : ℕ} [NeZero D] {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ hdsClusterSample σ P c lam p.1 p.2) = volume[|openHyperellipsoid σ P c lam] := by
  have hcomp : (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin D)) 1 ↦
      hdsClusterSample σ P c lam p.1 p.2) =
      hyperellipsoidMap σ P c ∘ fun p ↦ radialBallSample lam p.1 p.2 := rfl
  rw [hcomp, ← Measure.map_map (measurable_hyperellipsoidMap σ P c)
      (measurable_radialBallSample lam),
    map_radialBallSample_eq_uniformBallMeasure hlam,
    map_hyperellipsoidMap_uniformBallMeasure hP hσ c hlam]

/-- End-to-end single-cluster HDS generator from `q ∈ [0, 1]` and `s ~ N(0, I_D)`. -/
def hdsGaussianSample {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam q : ℝ) (s : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  hyperellipsoidMap σ P c ((q ^ (D : ℝ)⁻¹ * lam) • unitDirection s)

/-- Definitional expansion of `Papers.arxiv_2511_07836.hdsGaussianSample`. -/
theorem hdsGaussianSample_def {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam q : ℝ) (s : EuclideanSpace ℝ (Fin D)) :
    hdsGaussianSample σ P c lam q s =
      hyperellipsoidMap σ P c ((q ^ (D : ℝ)⁻¹ * lam) • unitDirection s) := rfl

/-- `hdsGaussianSample` is jointly measurable in `(q, s)`. -/
@[fun_prop]
theorem measurable_hdsGaussianSample {D : ℕ} (σ : Fin D → ℝ) (P : Matrix (Fin D) (Fin D) ℝ)
    (c : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ hdsGaussianSample σ P c lam p.1 p.2 := by
  unfold hdsGaussianSample; fun_prop

/-- **End-to-end HDS hyperellipsoid uniformity theorem.** For `D ≥ 1`, orthogonal `P`, `σ i > 0`,
and `0 < lam`, drawing `q ~ Unif([0, 1])` and `s ~ N(0, I_D)` independently and applying
`hdsGaussianSample σ P c lam` yields Lebesgue measure conditioned on `openHyperellipsoid σ P c lam`
(in particular at `lam = hdsRadialScale D defaultConfidenceLevel` for `1 ≤ D < 2 ^ 55`). -/
theorem map_hdsGaussianSample_eq_cond_volume {D : ℕ} [NeZero D] {σ : Fin D → ℝ}
    {P : Matrix (Fin D) (Fin D) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hσ : ∀ i, 0 < σ i) (c : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (stdGaussian (EuclideanSpace ℝ (Fin D)))).map
      (fun p ↦ hdsGaussianSample σ P c lam p.1 p.2) =
      volume[|openHyperellipsoid σ P c lam] := by
  let ambientMap : ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun p ↦ hyperellipsoidMap σ P c ((p.1 ^ (D : ℝ)⁻¹ * lam) • p.2)
  have hambient : Measurable ambientMap := by unfold ambientMap; fun_prop
  have _ : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]; exact ⟨by simp⟩
  have _ : Nontrivial (EuclideanSpace ℝ (Fin D)) :=
    ⟨⟨canonicalSpherePoint D, 0, ne_zero_of_mem_sphere one_ne_zero (canonicalSpherePoint D)⟩⟩
  have hfactor : (fun p : ℝ × EuclideanSpace ℝ (Fin D) ↦ hdsGaussianSample σ P c lam p.1 p.2) =
      ambientMap ∘ Prod.map id (unitDirection (D := D)) := rfl
  rw [hfactor, ← Measure.map_map hambient (measurable_id.prodMap measurable_unitDirection),
    ← Measure.map_prod_map _ _ measurable_id measurable_unitDirection, Measure.map_id,
    stdGaussian_map_unitDirection, ← Measure.map_id (μ := volume.restrict (Set.Icc (0 : ℝ) 1)),
    Measure.map_prod_map _ _ measurable_id measurable_subtype_coe,
    Measure.map_map hambient (measurable_id.prodMap measurable_subtype_coe)]
  exact map_hdsClusterSample_eq_cond_volume hP hσ c hlam

end HyperellipsoidTransformation

/-! ### 5. Unit-Cube Rejection and Adaptive Truncated-Normal Void Filling -/

section VoidFilling

/-- Sublist of generated candidate points retained inside `[0, 1]^D` after rejection. -/
def validSamples {D : ℕ} (samples : List (Fin D → ℝ)) : List (Fin D → ℝ) :=
  samples.filter fun x ↦ @decide (x ∈ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) (Classical.dec _)

/-- Definitional expansion of `Papers.arxiv_2511_07836.validSamples`. -/
theorem validSamples_def {D : ℕ} (samples : List (Fin D → ℝ)) :
    validSamples samples = samples.filter fun x ↦
      @decide (x ∈ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) (Classical.dec _) := rfl

@[simp, grind =]
theorem validSamples_nil (D : ℕ) : validSamples ([] : List (Fin D → ℝ)) = [] := rfl

/-- Every retained sample in `validSamples samples` lies inside `[0, 1]^D`. -/
theorem mem_univ_pi_Icc_of_mem_validSamples {D : ℕ} {samples : List (Fin D → ℝ)}
    {x : Fin D → ℝ} (hx : x ∈ validSamples samples) :
    x ∈ Set.univ.pi fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1 := by
  rw [validSamples_def, List.mem_filter] at hx
  exact @of_decide_eq_true _ (Classical.dec _) hx.2

/-- Count of valid candidate samples inside `[0, 1]^D` after boundary rejection. -/
def validCount {D : ℕ} (samples : List (Fin D → ℝ)) : ℕ := (validSamples samples).length

/-- Definitional expansion of `Papers.arxiv_2511_07836.validCount`. -/
theorem validCount_def {D : ℕ} (samples : List (Fin D → ℝ)) :
    validCount samples = (validSamples samples).length := rfl

@[simp, grind =]
theorem validCount_nil (D : ℕ) : validCount ([] : List (Fin D → ℝ)) = 0 := rfl

/-- Unit-cube rejection never increases the number of candidate samples. -/
theorem validCount_le_length {D : ℕ} (samples : List (Fin D → ℝ)) :
    validCount samples ≤ samples.length := List.length_filter_le _ samples

/-- Void-filling sample deficit `N_void = N - validCount samples` needed to reach target `N`. -/
def voidDeficit {D : ℕ} (N : ℕ) (samples : List (Fin D → ℝ)) : ℕ := N - validCount samples

/-- Definitional expansion of `Papers.arxiv_2511_07836.voidDeficit`. -/
theorem voidDeficit_def {D : ℕ} (N : ℕ) (samples : List (Fin D → ℝ)) :
    voidDeficit N samples = N - validCount samples := rfl

/-- Positive void-filling points are needed if and only if `validCount samples < N`. -/
@[simp, grind =]
theorem voidDeficit_pos_iff {D : ℕ} {N : ℕ} {samples : List (Fin D → ℝ)} :
    0 < voidDeficit N samples ↔ validCount samples < N := Nat.sub_pos_iff_lt

/-- **Sample-count conservation.** Whenever at most `N` valid samples survive unit-cube rejection,
adding `voidDeficit N samples` adaptive void-filling points restores the exact target count `N`. -/
theorem validCount_add_voidDeficit {D : ℕ} {N : ℕ} {samples : List (Fin D → ℝ)}
    (h : validCount samples ≤ N) : validCount samples + voidDeficit N samples = N :=
  Nat.add_sub_of_le h

/-- Product `[0, 1]`-truncated normal resampling law on `ℝ^D` centered at `center` with coordinate
variance `v`. -/
def voidFillMeasure {D : ℕ} (center : Fin D → ℝ) (v : NNReal) : Measure (Fin D → ℝ) :=
  Measure.pi fun i ↦ truncatedNormalMeasure (center i) v (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `Papers.arxiv_2511_07836.voidFillMeasure`. -/
theorem voidFillMeasure_def {D : ℕ} (center : Fin D → ℝ) (v : NNReal) :
    voidFillMeasure center v =
      Measure.pi fun i ↦ truncatedNormalMeasure (center i) v (Set.Icc (0 : ℝ) 1) := rfl

/-- For `0 < v`, `voidFillMeasure center v` is a probability measure on `Fin D → ℝ`. -/
theorem isProbabilityMeasure_voidFillMeasure {D : ℕ} (center : Fin D → ℝ) {v : NNReal}
    (hv : 0 < v) : IsProbabilityMeasure (voidFillMeasure center v) := by
  rw [voidFillMeasure_def]
  have _ (i : Fin D) :
      IsProbabilityMeasure (truncatedNormalMeasure (center i) v (Set.Icc (0 : ℝ) 1)) := by
    refine isProbabilityMeasure_truncatedNormalMeasure_of_lt
      (l := ((0 : ℝ) : EReal)) (r := ((1 : ℝ) : EReal)) hv.ne' (by norm_num) ?_
    exact fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.1 hx.1).le, (EReal.coe_lt_coe_iff.1 hx.2).le⟩
  infer_instance

/-- `voidFillMeasure center v` assigns zero mass to the exterior of `[0, 1]^D`. -/
theorem voidFillMeasure_compl_univ_pi_Icc {D : ℕ} (center : Fin D → ℝ) (v : NNReal) :
    voidFillMeasure center v (Set.univ.pi fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  let μ : Fin D → Measure ℝ := fun i ↦ truncatedNormalMeasure (center i) v (Set.Icc (0 : ℝ) 1)
  have _ (i : Fin D) : IsFiniteMeasure (μ i) := by
    dsimp only [μ]; rw [truncatedNormalMeasure_def]; infer_instance
  have hcoord (i : Fin D) : μ i (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [μ]
    rw [truncatedNormalMeasure_def, cond_apply measurableSet_Icc,
      Set.inter_compl_self, measure_empty, mul_zero]
  have hcompl : (Set.univ.pi fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1)ᶜ ⊆
      ⋃ i : Fin D, Set.univ.pi (Function.update (fun _ : Fin D ↦ Set.univ) i (Set.Icc 0 1)ᶜ) := by
    intro x hx; rw [mem_compl_iff, mem_univ_pi, not_forall] at hx; obtain ⟨i, hi⟩ := hx
    refine mem_iUnion.2 ⟨i, mem_univ_pi.2 fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using hi
    · simp [Function.update_of_ne hji]
  rw [voidFillMeasure_def]
  refine measure_mono_null hcompl (measure_iUnion_null fun i ↦ ?_)
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self]; exact hcoord i

/-- Points resampled from `voidFillMeasure center v` lie inside `[0, 1]^D` almost surely. -/
theorem ae_mem_unitCube_voidFillMeasure {D : ℕ} (center : Fin D → ℝ) (v : NNReal) :
    ∀ᵐ x ∂voidFillMeasure center v, x ∈ Set.univ.pi fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]; simpa only [compl_def] using voidFillMeasure_compl_univ_pi_Icc center v

end VoidFilling

end Papers.arxiv_2511_07836

end
