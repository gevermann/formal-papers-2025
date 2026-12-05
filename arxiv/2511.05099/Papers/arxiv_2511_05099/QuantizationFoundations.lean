module
/-
Source paper attribution (adapted work):
- Title: Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models -- A
  Beginner-Friendly Expository Study
- Author: Mrinal Kanti Roychowdhury
- Source: arXiv:2511.05099 (staged TeX dated 2025-12-24), https://arxiv.org/abs/2511.05099
- Copyright: Copyright © 2025 Mrinal Kanti Roychowdhury, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; see Section 5 for the
  disclaimer of warranties: provided without warranties of any kind).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation modified from the
  source preprint above.
- Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the original
  author or licensor.
-/

public import PaperLib.Probability.Quantization.Basic
public import PaperLib.Statistics.Asymptotic.FrechetAntimean
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fréchet Means, Metric Quantization Error, Voronoi Regions, and Centroid Conditions

Foundational metric and Hilbert-space quantization theory of Roychowdhury (`arXiv:2511.05099`,
Sections 1.8--1.13 and Section 3) in `MeasureTheory`, built on `ProbabilityTheory` canonical
carriers from `PaperLib` (`frechetSqFun`, `IsFrechetMean`, `frechetMeanSet`, `voronoiRegion`,
`distortionError`, `quantizationError`, `IsOptimalNMeans`, `HasQuantizationDimension`) and bridged
to `TauCeti.IsFrechetBarycenter`, `TauCeti.frechetBarycenters`, and
`TauCeti.wassersteinQuantizationError`.

## Main declarations

- **Fréchet mean (`ProbabilityTheory` bridges)**: `frechetSqFun_eq_integral_dist_sq`,
  `integrable_dist_sq_of_integrable_dist_sq`, `isFrechetMean_iff_isFrechetBarycenter`,
  `frechetMeanSet_eq_frechetBarycenters`, `frechetSqFun_eq_add_norm_sub_sq`,
  `isFrechetMean_iff_eq_integral`, `frechetMeanSet_eq_singleton_integral`.
- **Distortion, quantization error, and Voronoi decompositions**: `pointSetDist`,
  `distortionOrder`, `quantErrorOrder`, `IsOptimalCodebookOrder`, `exists_isOptimalCodebookOrder`,
  `quantErrorOrder_eq_wassersteinQuantizationError_rpow`, `distortionOrder_two_eq_distortionError`,
  `quantErrorOrder_two_eq_quantizationError`, `isOptimalCodebookOrder_two_iff_isOptimalNMeans`,
  `distortionOrder_map_isometryEquiv`, `quantErrorOrder_map_isometryEquiv`,
  `isOptimalCodebookOrder_map_isometryEquiv`, `distortionError_map_isometryEquiv`,
  `quantizationError_map_isometryEquiv`, `isOptimalNMeans_map_isometryEquiv`, `IsVoronoiPartition`,
  `exists_isVoronoiPartition`, `distortionOrder_eq_sum_voronoiPartition`,
  `distortionOrder_eq_sum_voronoiRegion`.
- **Centroid conditions and asymptotics**: `isOptimalNMeans_voronoiCell_min`,
  `hasDerivAt_intervalWeightedSq`, `hasDerivAt_intervalWeightedSq_second`,
  `intervalWeightedSq_unique_min`, `intervalWeightedSq_const_midpoint`, `sphereRadialProj`,
  `extrinsicSphereCentroid_min`, `extrinsicDiscreteSphereCentroid_min`, `HasQuantizationDim`,
  `hasQuantizationDim_two_iff_hasQuantizationDimension`, `upperQuantCoeff`, `lowerQuantCoeff`,
  `HasQuantizationCoeff`, `upperQuantCoeff_eq_and_lowerQuantCoeff_eq_of_hasQuantizationCoeff`,
  `hasQuantizationDim_of_eventually_bounds`, `hasQuantizationDim_and_coeff_of_exact`.

## Source correspondence

- Section 1.8 (`\eqref{eq:frechet}`, Example 1.8.1): Fréchet functional, `TauCeti` bridge, and
  Hilbert-space bias-variance identity.
- Sections 1.9–1.11 and Section 3: codebook distortion, quantization error, Wasserstein bridge,
  isometry invariance, closed Voronoi regions, and measurable Voronoi partitions.
- Section 1.12 (`\eqref{eq5}`) and Section 3 (`\label{prop:centroid}`, `\eqref{eq:centroid}`):
  Voronoi-cell centroid optimality, interval variations/midpoint rule, and extrinsic sphere
  centroids.
- Section 1.13: quantization dimension and upper/lower/exact quantization coefficients.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace ProbabilityTheory
export PaperLib.ProbabilityTheory (frechetMeanSet)
end ProbabilityTheory

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

section FrechetMean
variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- Symmetrized integrand form `ProbabilityTheory.frechetSqFun P q = ∫ x, dist x q ^ 2 ∂P`. -/
theorem frechetSqFun_eq_integral_dist_sq (P : Measure M) (q : M) :
    ProbabilityTheory.frechetSqFun P q = ∫ x, dist x q ^ 2 ∂P := by
  rw [ProbabilityTheory.frechetSqFun_def]
  simp_rw [dist_comm]

private lemma integrable_dist_rpow_of_integrable [OpensMeasurableSpace M] {P : Measure M}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 ≤ r) {q₀ : M}
    (hq₀ : Integrable (fun x ↦ dist x q₀ ^ r) P) (q : M) :
    Integrable (fun x ↦ dist x q ^ r) P := by
  have hmeas : AEStronglyMeasurable (fun x : M ↦ dist x q ^ r) P :=
    ((continuous_id.dist continuous_const).measurable.pow_const r).aestronglyMeasurable
  have hdom : Integrable (fun x : M ↦ (2 : ℝ) ^ r * (dist x q₀ ^ r + dist q₀ q ^ r)) P :=
    (hq₀.add (integrable_const _)).const_mul _
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg r)]
  have htri : dist x q ≤ 2 * max (dist x q₀) (dist q₀ q) := by
    linarith [dist_triangle x q₀ q, le_max_left (dist x q₀) (dist q₀ q),
      le_max_right (dist x q₀) (dist q₀ q)]
  refine (Real.rpow_le_rpow dist_nonneg htri hr).trans ?_
  rw [Real.mul_rpow (by positivity) (le_max_of_le_left dist_nonneg)]; gcongr
  rcases max_cases (dist x q₀) (dist q₀ q) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.rpow_nonneg (dist_nonneg (x := q₀) (y := q)) r]
  · linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := q₀)) r]

/-- Integrability of `x ↦ dist x q₀ ^ 2` at one point `q₀` implies integrability at every `q`. -/
theorem integrable_dist_sq_of_integrable_dist_sq [OpensMeasurableSpace M] {P : Measure M}
    [IsFiniteMeasure P] {q₀ : M} (hq₀ : Integrable (fun x ↦ dist x q₀ ^ 2) P) (q : M) :
    Integrable (fun x ↦ dist x q ^ 2) P := by
  have hq₀' : Integrable (fun x ↦ dist x q₀ ^ (2 : ℝ)) P := by simpa only [Real.rpow_two] using hq₀
  simpa only [Real.rpow_two] using integrable_dist_rpow_of_integrable (by positivity) hq₀' q

private lemma frechetPower_two_eq_lintegral_ofReal_dist_sq (P : Measure M) (q : M) :
    TauCeti.frechetPower 2 P q = ∫⁻ x, ENNReal.ofReal (dist x q ^ 2) ∂P := by
  rw [TauCeti.frechetPower_def]; exact lintegral_congr fun x ↦ by
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_comm, edist_dist,
      ← ENNReal.ofReal_pow dist_nonneg 2]

private lemma integrable_dist_sq_iff_frechetRadius_two_ne_top [OpensMeasurableSpace M]
    (P : Measure M) (q : M) :
    Integrable (fun x ↦ dist x q ^ 2) P ↔ TauCeti.frechetRadius 2 P q ≠ ⊤ := by
  have hm : AEMeasurable (fun y ↦ edist q y) P :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  have hrpow := TauCeti.frechetRadius_rpow_eq_frechetPower (p := 2) (by norm_num) (by simp) hm
  rw [ENNReal.toReal_ofNat, frechetPower_two_eq_lintegral_ofReal_dist_sq] at hrpow
  have hmeas : AEStronglyMeasurable (fun x : M ↦ dist x q ^ 2) P :=
    ((continuous_id.dist continuous_const).pow 2).measurable.aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun x : M ↦ dist x q ^ 2) P ↔
      (∫⁻ x, ENNReal.ofReal (dist x q ^ 2) ∂P) ≠ ⊤ := by
    rw [hasFiniteIntegral_iff_eNorm, lt_top_iff_ne_top]
    exact eq_iff_iff.1 (congrArg (· ≠ ⊤)
      (lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)))
  rw [Integrable, and_iff_right hmeas, hfin, ← hrpow]
  refine ⟨fun h htop ↦ h ?_, ENNReal.rpow_ne_top_of_nonneg (by positivity)⟩
  rw [htop, ENNReal.top_rpow_of_pos (by positivity)]

/-- Equivalence between `ProbabilityTheory.IsFrechetMean P q` and
`TauCeti.IsFrechetBarycenter 2 P q` when `P` has finite second moment. -/
theorem isFrechetMean_iff_isFrechetBarycenter [OpensMeasurableSpace M] {P : Measure M}
    [IsFiniteMeasure P] (hmom : ∃ q₀ : M, Integrable (fun x ↦ dist x q₀ ^ 2) P) {q : M} :
    ProbabilityTheory.IsFrechetMean P q ↔ TauCeti.IsFrechetBarycenter 2 P q := by
  have hm : ∀ z : M, AEMeasurable (fun y ↦ edist z y) P := fun _ ↦
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [ProbabilityTheory.isFrechetMean_iff,
    TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le (p := 2) (by norm_num) (by simp) hm]
  obtain ⟨q₀, hq₀⟩ := hmom
  have hall : ∀ z : M, Integrable (fun x ↦ dist x z ^ 2) P :=
    integrable_dist_sq_of_integrable_dist_sq hq₀
  have hrad : TauCeti.frechetRadius 2 P q ≠ ⊤ :=
    (integrable_dist_sq_iff_frechetRadius_two_ne_top P q).1 (hall q)
  have heq : ∀ z : M,
      TauCeti.frechetPower 2 P z = ENNReal.ofReal (ProbabilityTheory.frechetSqFun P z) :=
    fun z ↦ by
      rw [frechetPower_two_eq_lintegral_ofReal_dist_sq, frechetSqFun_eq_integral_dist_sq,
        ofReal_integral_eq_lintegral_ofReal (hall z) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  rw [and_iff_right hrad]
  refine forall_congr' fun q' ↦ ?_
  rw [heq q, heq q', ENNReal.ofReal_le_ofReal_iff (ProbabilityTheory.frechetSqFun_nonneg P q')]

/-- For a finite Borel measure `P` with finite second moment,
`ProbabilityTheory.frechetMeanSet P = TauCeti.frechetBarycenters 2 P`. -/
theorem frechetMeanSet_eq_frechetBarycenters [OpensMeasurableSpace M] (P : Measure M)
    [IsFiniteMeasure P] (hmom : ∃ q₀ : M, Integrable (fun x ↦ dist x q₀ ^ 2) P) :
    ProbabilityTheory.frechetMeanSet P = TauCeti.frechetBarycenters 2 P := by
  ext q
  rw [← ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet, TauCeti.mem_frechetBarycenters,
    isFrechetMean_iff_isFrechetBarycenter hmom]
end FrechetMean

section EuclideanFrechetMean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- **Hilbert-space bias-variance (Steiner) identity**: for a probability measure `P` on `E` with
`MemLp id 2 P`,
`frechetSqFun P q = frechetSqFun P (∫ x, x ∂P) + ‖q - ∫ x, x ∂P‖ ^ 2`. -/
theorem frechetSqFun_eq_add_norm_sub_sq (P : Measure E) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (q : E) :
    ProbabilityTheory.frechetSqFun P q =
      ProbabilityTheory.frechetSqFun P (∫ x, x ∂P) + ‖q - ∫ x, x ∂P‖ ^ 2 := by
  set μ₀ : E := ∫ x, x ∂P
  have hint_id : Integrable (fun x : E ↦ x) P := hP.integrable one_le_two
  have hint_dist_μ₀ : Integrable (fun x : E ↦ dist x μ₀ ^ 2) P := by
    simpa only [dist_eq_norm, Pi.sub_apply, id_eq] using
      (hP.sub (memLp_const μ₀)).integrable_norm_pow (by norm_num)
  have hint_sub : Integrable (fun x : E ↦ x - μ₀) P := hint_id.sub (integrable_const μ₀)
  have heq : (fun x : E ↦ 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ) =
      fun x : E ↦ 2 * (innerSL ℝ (μ₀ - q)) (x - μ₀) := by
    ext x; change 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ = 2 * ⟪μ₀ - q, x - μ₀⟫_ℝ; rw [real_inner_comm]
  have hint_inner : Integrable (fun x : E ↦ 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ) P :=
    heq ▸ (((innerSL ℝ (μ₀ - q)).integrable_comp hint_sub).const_mul 2)
  have hint12 : Integrable (fun x : E ↦ dist x μ₀ ^ 2 + 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ) P :=
    hint_dist_μ₀.add hint_inner
  have hexpand : ∀ x : E,
      dist x q ^ 2 = dist x μ₀ ^ 2 + 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ + ‖q - μ₀‖ ^ 2 := fun x ↦ by
    rw [dist_eq_norm, dist_eq_norm, show x - q = (x - μ₀) + (μ₀ - q) by abel,
      norm_add_sq_real, norm_sub_rev q μ₀]
  have hcross : ∫ x, 2 * ⟪x - μ₀, μ₀ - q⟫_ℝ ∂P = 0 := by
    rw [heq, integral_const_mul, (innerSL ℝ (μ₀ - q)).integral_comp_comm hint_sub,
      integral_sub hint_id (integrable_const μ₀), integral_const, probReal_univ, one_smul]
    simp [μ₀]
  rw [frechetSqFun_eq_integral_dist_sq, frechetSqFun_eq_integral_dist_sq,
    integral_congr_ae (ae_of_all _ hexpand), integral_add hint12 (integrable_const _),
    integral_add hint_dist_μ₀ hint_inner, integral_const, probReal_univ, smul_eq_mul, one_mul,
    hcross, add_zero]

/-- For a probability measure `P` on `E` with `MemLp id 2 P`,
`ProbabilityTheory.IsFrechetMean P q ↔ q = ∫ x, x ∂P`. -/
theorem isFrechetMean_iff_eq_integral (P : Measure E) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) {q : E} : ProbabilityTheory.IsFrechetMean P q ↔ q = ∫ x, x ∂P := by
  rw [ProbabilityTheory.isFrechetMean_iff]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun q' ↦ ?_⟩
  · have hle := frechetSqFun_eq_add_norm_sub_sq P hP q ▸ hmin (∫ x, x ∂P)
    have h0 : ‖q - ∫ x, x ∂P‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
  · rw [frechetSqFun_eq_add_norm_sub_sq P hP q']; linarith [sq_nonneg ‖q' - ∫ x, x ∂P‖]

/-- For a probability measure `P` on `E` with `MemLp id 2 P`,
`ProbabilityTheory.frechetMeanSet P = {∫ x, x ∂P}`. -/
theorem frechetMeanSet_eq_singleton_integral (P : Measure E) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) : ProbabilityTheory.frechetMeanSet P = {∫ x, x ∂P} := by
  ext q
  rw [← ProbabilityTheory.isFrechetMean_iff_mem_frechetMeanSet, mem_singleton_iff,
    isFrechetMean_iff_eq_integral P hP]
end EuclideanFrechetMean

/-! ### 2. Codebook Distance, Voronoi Regions, Distortion, Quantization Error, and Asymptotics -/

section MetricVoronoi
variable {M : Type*} [PseudoMetricSpace M]

/-- Distance `min_{a ∈ α} dist x a` from `x : M` to a nonempty finite codebook `α : Finset M`. -/
def pointSetDist (α : Finset M) (hα : α.Nonempty) (x : M) : ℝ := α.inf' hα fun a ↦ dist x a
theorem pointSetDist_def (α : Finset M) (hα : α.Nonempty) (x : M) :
    pointSetDist α hα x = α.inf' hα fun a ↦ dist x a := by rw [pointSetDist]
/-- Distance to a nonempty finite codebook is nonnegative. -/
theorem pointSetDist_nonneg {α : Finset M} (hα : α.Nonempty) (x : M) :
    0 ≤ pointSetDist α hα x := by
  rw [pointSetDist_def]; exact Finset.le_inf' hα _ fun _ _ ↦ dist_nonneg
/-- Distance to a nonempty finite codebook is at most the distance to any member codepoint. -/
theorem pointSetDist_le {α : Finset M} (hα : α.Nonempty) {a : M} (ha : a ∈ α) (x : M) :
    pointSetDist α hα x ≤ dist x a := by rw [pointSetDist_def]; exact Finset.inf'_le _ ha
/-- Every point `x` has a nearest codepoint in any nonempty finite codebook `α`. -/
theorem exists_mem_pointSetDist_eq {α : Finset M} (hα : α.Nonempty) (x : M) :
    ∃ a ∈ α, pointSetDist α hα x = dist x a := by
  rw [pointSetDist_def]; exact Finset.exists_mem_eq_inf' hα (fun b ↦ dist x b)
/-- The distance function `pointSetDist α hα` to a nonempty finite codebook is continuous. -/
theorem continuous_pointSetDist {α : Finset M} (hα : α.Nonempty) :
    Continuous (pointSetDist α hα) := by
  rw [funext (pointSetDist_def α hα)]
  exact Continuous.finset_inf'_apply hα fun _ _ ↦ continuous_id.dist continuous_const

/-- For `0 ≤ r`, raising `pointSetDist α hα x` to the power `r` commutes with the finite minimum.
-/
theorem pointSetDist_rpow_eq_inf' {α : Finset M} (hα : α.Nonempty) {r : ℝ} (hr : 0 ≤ r) (x : M) :
    pointSetDist α hα x ^ r = α.inf' hα fun a ↦ dist x a ^ r := by
  refine le_antisymm (Finset.le_inf' hα _ fun a ha ↦
    Real.rpow_le_rpow (pointSetDist_nonneg hα x) (pointSetDist_le hα ha x) hr) ?_
  obtain ⟨a, ha, heq⟩ := exists_mem_pointSetDist_eq hα x
  exact heq ▸ Finset.inf'_le (fun b ↦ dist x b ^ r) ha

private lemma ofReal_pointSetDist_eq_infEDist {α : Finset M} (hα : α.Nonempty) (x : M) :
    ENNReal.ofReal (pointSetDist α hα x) = infEDist x (α : Set M) := by
  refine le_antisymm (le_infEDist.2 fun b hb ↦ edist_dist x b ▸
    ENNReal.ofReal_le_ofReal (pointSetDist_le hα hb x)) ?_
  obtain ⟨a, ha, heq⟩ := exists_mem_pointSetDist_eq hα x
  exact heq ▸ edist_dist x a ▸ infEDist_le_edist_of_mem ha

/-- On `ProbabilityTheory.voronoiRegion α a` (`a ∈ α`), `pointSetDist α hα x = dist x a`. -/
theorem pointSetDist_eq_dist_of_mem_voronoiRegion {α : Finset M} (hα : α.Nonempty) {a : M}
    (ha : a ∈ α) {x : M} (hx : x ∈ ProbabilityTheory.voronoiRegion α a) :
    pointSetDist α hα x = dist x a := by
  refine le_antisymm (pointSetDist_le hα ha x) ?_
  rw [pointSetDist_def]
  exact Finset.le_inf' hα _ fun b hb ↦ ProbabilityTheory.mem_voronoiRegion_iff.1 hx b hb
end MetricVoronoi

section DistortionAndError
variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- Order-`r` quantization distortion `V_r(P; α) = ∫ x, pointSetDist α hα x ^ r ∂P`. -/
def distortionOrder (r : ℝ) (P : Measure M) (α : Finset M) (hα : α.Nonempty) : ℝ :=
  ∫ x, pointSetDist α hα x ^ r ∂P
theorem distortionOrder_def (r : ℝ) (P : Measure M) (α : Finset M) (hα : α.Nonempty) :
    distortionOrder r P α hα = ∫ x, pointSetDist α hα x ^ r ∂P := by rw [distortionOrder]
/-- Order-`r` codebook distortion is nonnegative. -/
theorem distortionOrder_nonneg (r : ℝ) (P : Measure M) (α : Finset M) (hα : α.Nonempty) :
    0 ≤ distortionOrder r P α hα := by
  rw [distortionOrder_def]
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (pointSetDist_nonneg hα x) r

/-- Bridge from `distortionOrder 2` to `ProbabilityTheory.distortionError`. -/
theorem distortionOrder_two_eq_distortionError (P : Measure M) (α : Finset M)
    (hα : α.Nonempty) :
    distortionOrder 2 P α hα = ProbabilityTheory.distortionError P α := by
  rw [distortionOrder_def, ProbabilityTheory.distortionError_of_nonempty P hα]
  simp only [pointSetDist_def, Real.rpow_two]

private lemma integrable_pointSetDist_rpow [OpensMeasurableSpace M] {P : Measure M}
    [IsFiniteMeasure P] {r : ℝ} (hr : 0 ≤ r) (hmom : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ r) P)
    {α : Finset M} (hα : α.Nonempty) : Integrable (fun x ↦ pointSetDist α hα x ^ r) P := by
  obtain ⟨x₀, hx₀⟩ := hmom; obtain ⟨a₀, ha₀⟩ := id hα
  refine (integrable_dist_rpow_of_integrable hr hx₀ a₀).mono'
    (((continuous_pointSetDist hα).measurable.pow_const r).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (pointSetDist_nonneg hα x) r)]
  exact Real.rpow_le_rpow (pointSetDist_nonneg hα x) (pointSetDist_le hα ha₀ x) hr

/-- The `n`-th quantization error of order `r` for `P` over nonempty codebooks of size `≤ n`. -/
def quantErrorOrder (n : ℕ) (r : ℝ) (P : Measure M) : ℝ :=
  sInf {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty), α.card ≤ n ∧ v = distortionOrder r P α hα}
theorem quantErrorOrder_def (n : ℕ) (r : ℝ) (P : Measure M) :
    quantErrorOrder n r P = sInf {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty),
      α.card ≤ n ∧ v = distortionOrder r P α hα} := by rw [quantErrorOrder]

/-- Bridge from `quantErrorOrder n 2` to `ProbabilityTheory.quantizationError n`. -/
theorem quantErrorOrder_two_eq_quantizationError (n : ℕ) (P : Measure M) :
    quantErrorOrder n 2 P = ProbabilityTheory.quantizationError n P := by
  rw [quantErrorOrder_def, ProbabilityTheory.quantizationError_def]
  congr 1; ext v; constructor
  · rintro ⟨α, hα, hcard, rfl⟩
    exact ⟨α, hα, hcard, distortionOrder_two_eq_distortionError P α hα⟩
  · rintro ⟨α, hα, hcard, rfl⟩
    exact ⟨α, hα, hcard, (distortionOrder_two_eq_distortionError P α hα).symm⟩

/-- The set of order-`r` codebook distortions of size at most `n` is bounded below by `0`. -/
theorem bddBelow_distortionOrder_set (n : ℕ) (r : ℝ) (P : Measure M) :
    BddBelow {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty),
      α.card ≤ n ∧ v = distortionOrder r P α hα} :=
  ⟨0, fun _ ⟨α, hα, _, hv⟩ ↦ hv ▸ distortionOrder_nonneg r P α hα⟩
/-- On a nonempty space `M`, for `1 ≤ n`, the distortion set of size at most `n` is nonempty. -/
theorem nonempty_distortionOrder_set [Nonempty M] {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (P : Measure M) :
    {v : ℝ | ∃ (α : Finset M) (hα : α.Nonempty),
      α.card ≤ n ∧ v = distortionOrder r P α hα}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact ⟨_, {x₀}, Finset.singleton_nonempty x₀, by simpa using hn, rfl⟩
/-- The `n`-th quantization error of order `r` is nonnegative. -/
theorem quantErrorOrder_nonneg (n : ℕ) (r : ℝ) (P : Measure M) : 0 ≤ quantErrorOrder n r P := by
  rw [quantErrorOrder_def]
  exact Real.sInf_nonneg fun _ ⟨α, hα, _, hv⟩ ↦ hv ▸ distortionOrder_nonneg r P α hα
/-- Every nonempty codebook `α` with `α.card ≤ n` bounds `quantErrorOrder n r P` from above. -/
theorem quantErrorOrder_le_distortionOrder {n : ℕ} {r : ℝ} {P : Measure M} {α : Finset M}
    (hα : α.Nonempty) (hcard : α.card ≤ n) :
    quantErrorOrder n r P ≤ distortionOrder r P α hα := by
  rw [quantErrorOrder_def]; exact csInf_le (bddBelow_distortionOrder_set n r P) ⟨α, hα, hcard, rfl⟩
/-- Greatest-lower-bound characterization of `quantErrorOrder n r P` for `[Nonempty M]`, `1 ≤ n`. -/
theorem le_quantErrorOrder_iff [Nonempty M] {n : ℕ} (hn : 1 ≤ n) {r : ℝ} {P : Measure M} {c : ℝ} :
    c ≤ quantErrorOrder n r P ↔
      ∀ (α : Finset M) (hα : α.Nonempty), α.card ≤ n → c ≤ distortionOrder r P α hα := by
  rw [quantErrorOrder_def, le_csInf_iff (bddBelow_distortionOrder_set n r P)
    (nonempty_distortionOrder_set hn r P)]
  exact ⟨fun h α hα hcard ↦ h (distortionOrder r P α hα) ⟨α, hα, hcard, rfl⟩,
    fun h _ ⟨α, hα, hcard, hv⟩ ↦ hv ▸ h α hα hcard⟩
/-- Monotonicity of `quantErrorOrder` in `n`: for `1 ≤ m ≤ n`, `V_{n, r}(P) ≤ V_{m, r}(P)`. -/
theorem quantErrorOrder_anti_n [Nonempty M] {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (r : ℝ)
    (P : Measure M) : quantErrorOrder n r P ≤ quantErrorOrder m r P := by
  rw [quantErrorOrder_def, quantErrorOrder_def]
  exact csInf_le_csInf (bddBelow_distortionOrder_set n r P) (nonempty_distortionOrder_set hm r P)
    fun _ ⟨α, hα, hcard, hv⟩ ↦ ⟨α, hα, hcard.trans hmn, hv⟩

/-- `α : Finset M` is an optimal `n`-codebook of order `r` for `P` if `α.card ≤ n` and it attains
`quantErrorOrder n r P`. -/
def IsOptimalCodebookOrder (n : ℕ) (r : ℝ) (P : Measure M) (α : Finset M) : Prop :=
  ∃ hα : α.Nonempty, α.card ≤ n ∧ distortionOrder r P α hα = quantErrorOrder n r P
theorem isOptimalCodebookOrder_def (n : ℕ) (r : ℝ) (P : Measure M) (α : Finset M) :
    IsOptimalCodebookOrder n r P α = (∃ hα : α.Nonempty,
      α.card ≤ n ∧ distortionOrder r P α hα = quantErrorOrder n r P) := by
  rw [IsOptimalCodebookOrder]
@[simp, grind =] theorem isOptimalCodebookOrder_iff {n : ℕ} {r : ℝ} {P : Measure M} {α : Finset M} :
    IsOptimalCodebookOrder n r P α ↔
      ∃ hα : α.Nonempty, α.card ≤ n ∧ distortionOrder r P α hα = quantErrorOrder n r P := by
  rw [IsOptimalCodebookOrder]

/-- Bridge from `IsOptimalCodebookOrder n 2` to `ProbabilityTheory.IsOptimalNMeans`. -/
theorem isOptimalCodebookOrder_two_iff_isOptimalNMeans {n : ℕ} {P : Measure M} {α : Finset M} :
    IsOptimalCodebookOrder n 2 P α ↔ ProbabilityTheory.IsOptimalNMeans n P α := by
  rw [isOptimalCodebookOrder_iff,
    ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError,
    quantErrorOrder_two_eq_quantizationError]
  constructor
  · rintro ⟨hα, hcard, heq⟩
    exact ⟨hα, hcard, (distortionOrder_two_eq_distortionError P α hα).symm.trans heq⟩
  · rintro ⟨hα, hcard, heq⟩
    exact ⟨hα, hcard, (distortionOrder_two_eq_distortionError P α hα).trans heq⟩

private lemma eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder [OpensMeasurableSpace M]
    {P : Measure M} [IsFiniteMeasure P] {r : ℝ} (hr : 0 < r)
    (hmom : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ r) P) {α : Finset M} (hα : α.Nonempty) :
    eLpNorm (fun x ↦ infEDist x (α : Set M)) (ENNReal.ofReal r) P ^ r =
      ENNReal.ofReal (distortionOrder r P α hα) := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hmeas : AEMeasurable (fun x : M ↦ infEDist x (α : Set M)) P :=
    (continuous_infEDist (s := (α : Set M))).measurable.aemeasurable
  have hrpow := TauCeti.eLpNorm_rpow_eq_lintegral hp0 ENNReal.ofReal_ne_top hmeas
  rw [ENNReal.toReal_ofReal hr.le] at hrpow
  rw [hrpow, distortionOrder_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_pointSetDist_rpow hr.le hmom hα)
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (pointSetDist_nonneg hα x) r)]
  exact lintegral_congr fun x ↦ by
    rw [← ofReal_pointSetDist_eq_infEDist hα x,
      ENNReal.ofReal_rpow_of_nonneg (pointSetDist_nonneg hα x) hr.le]

/-- **Existence of an optimal `n`-codebook of order `r`** on a proper Borel pseudometric space. -/
theorem exists_isOptimalCodebookOrder [ProperSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsFiniteMeasure P] {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hmom : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ r) P) :
    ∃ α : Finset M, IsOptimalCodebookOrder n r P α := by
  obtain ⟨x₀, hx₀⟩ := hmom; have : Nonempty M := ⟨x₀⟩
  obtain ⟨α, hα, hcard, hmin⟩ := TauCeti.exists_forall_eLpNorm_infEDist_le
    (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top (Nat.pos_iff_ne_zero.1 hn) P
  refine ⟨α, isOptimalCodebookOrder_iff.2
    ⟨hα, hcard, le_antisymm ?_ (quantErrorOrder_le_distortionOrder hα hcard)⟩⟩
  refine (le_quantErrorOrder_iff hn).2 fun β hβ hβcard ↦ ?_
  have hle := ENNReal.rpow_le_rpow (hmin β hβ hβcard) hr.le
  rwa [eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder hr ⟨x₀, hx₀⟩ hα,
    eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder hr ⟨x₀, hx₀⟩ hβ,
    ENNReal.ofReal_le_ofReal_iff (distortionOrder_nonneg r P β hβ)] at hle

/-- **Bridge to `TauCeti.wassersteinQuantizationError`**: for `0 < r` and `1 ≤ n` on a proper space,
`quantErrorOrder n r P = (wassersteinQuantizationError (ENNReal.ofReal r) n P).toReal ^ r`. -/
theorem quantErrorOrder_eq_wassersteinQuantizationError_rpow [ProperSpace M]
    [OpensMeasurableSpace M] [MeasurableSingletonClass M] (P : Measure M) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (hmom : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ r) P) :
    quantErrorOrder n r P =
      (TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n P).toReal ^ r := by
  obtain ⟨α, hα_opt⟩ := exists_isOptimalCodebookOrder hn hr hmom
  obtain ⟨hα, hcard, hopt⟩ := isOptimalCodebookOrder_iff.1 hα_opt
  have hW_eq : TauCeti.wassersteinQuantizationError (ENNReal.ofReal r) n P =
      eLpNorm (fun x ↦ infEDist x (α : Set M)) (ENNReal.ofReal r) P := by
    rw [TauCeti.wassersteinQuantizationError_eq_iInf_eLpNorm_infEDist measurable_edist]
    refine le_antisymm (iInf₂_le_of_le α hα (iInf_le _ hcard))
      (le_iInf₂ fun β hβ ↦ le_iInf fun hβcard ↦ ?_)
    rw [← ENNReal.rpow_le_rpow_iff hr,
      eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder hr hmom hα,
      eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder hr hmom hβ,
      ENNReal.ofReal_le_ofReal_iff (distortionOrder_nonneg r P β hβ), hopt]
    exact quantErrorOrder_le_distortionOrder hβ hβcard
  rw [hW_eq, ENNReal.toReal_rpow, eLpNorm_infEDist_rpow_eq_ofReal_distortionOrder hr hmom hα,
    ENNReal.toReal_ofReal (distortionOrder_nonneg r P α hα), hopt]

/-- A family `R : M → Set M` is a measurable Voronoi partition for `α : Finset M` if each `R a` is
measurable, `(R a)_{a ∈ α}` is pairwise disjoint and covers `Set.univ`, and
`R a ⊆ ProbabilityTheory.voronoiRegion α a`. -/
def IsVoronoiPartition (α : Finset M) (R : M → Set M) : Prop :=
  (∀ a ∈ α, MeasurableSet (R a)) ∧ (α : Set M).PairwiseDisjoint R ∧
    (⋃ a ∈ α, R a) = Set.univ ∧ ∀ a ∈ α, R a ⊆ ProbabilityTheory.voronoiRegion α a
theorem isVoronoiPartition_def (α : Finset M) (R : M → Set M) :
    IsVoronoiPartition α R = ((∀ a ∈ α, MeasurableSet (R a)) ∧ (α : Set M).PairwiseDisjoint R ∧
      (⋃ a ∈ α, R a) = Set.univ ∧ ∀ a ∈ α, R a ⊆ ProbabilityTheory.voronoiRegion α a) := by
  rw [IsVoronoiPartition]
@[simp, grind =] theorem isVoronoiPartition_iff {α : Finset M} {R : M → Set M} :
    IsVoronoiPartition α R ↔ (∀ a ∈ α, MeasurableSet (R a)) ∧ (α : Set M).PairwiseDisjoint R ∧
      (⋃ a ∈ α, R a) = Set.univ ∧ ∀ a ∈ α, R a ⊆ ProbabilityTheory.voronoiRegion α a := by
  rw [IsVoronoiPartition]

private def tieBrokenVoronoiCell (α : Finset M) (a : M) : Set M :=
  {x : M | (∀ b ∈ α, dist x a ≤ dist x b) ∧
    ∀ b ∈ α, dist x b = dist x a → ¬ WellOrderingRel b a}

private lemma isVoronoiPartition_tieBrokenVoronoiCell [OpensMeasurableSpace M] {α : Finset M}
    (hα : α.Nonempty) : IsVoronoiPartition α (tieBrokenVoronoiCell α) := by
  classical
  rw [isVoronoiPartition_iff]
  refine ⟨fun a _ ↦ ?_, fun a₁ ha₁ a₂ ha₂ hne ↦ Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_, ?_,
    fun a _ _ hx ↦ ProbabilityTheory.mem_voronoiRegion_iff.2 hx.1⟩
  · have heq : tieBrokenVoronoiCell α a = ProbabilityTheory.voronoiRegion α a ∩
        ⋂ b ∈ α, if WellOrderingRel b a then {x : M | dist x b ≠ dist x a} else Set.univ := by
      ext x
      simp only [tieBrokenVoronoiCell, mem_ofPred_eq, mem_inter_iff,
        ProbabilityTheory.mem_voronoiRegion_iff, mem_iInter]
      refine ⟨fun ⟨hmin, htie⟩ ↦ ⟨hmin, fun b hb ↦ ?_⟩,
        fun ⟨hmin, htie⟩ ↦ ⟨hmin, fun b hb heq hrel ↦ ?_⟩⟩
      · by_cases hrel : WellOrderingRel b a
        · simp only [hrel, ↓reduceIte, mem_ofPred_eq]; exact fun heq ↦ htie b hb heq hrel
        · simp [hrel]
      · have h := htie b hb; simp only [hrel, ↓reduceIte, mem_ofPred_eq] at h; exact h heq
    rw [heq]
    refine (ProbabilityTheory.isClosed_voronoiRegion α a).measurableSet.inter
      (Finset.measurableSet_biInter α fun b _ ↦ ?_)
    by_cases hrel : WellOrderingRel b a
    · simp only [hrel, ↓reduceIte]
      exact (isClosed_eq (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).isOpen_compl.measurableSet
    · simp [hrel]
  · have hdist : dist x a₁ = dist x a₂ := le_antisymm (hx₁.1 a₂ ha₂) (hx₂.1 a₁ ha₁)
    rcases trichotomous_of WellOrderingRel a₁ a₂ with h12 | rfl | h21
    · exact hx₂.2 a₁ ha₁ hdist h12
    · exact hne rfl
    · exact hx₁.2 a₂ ha₂ hdist.symm h21
  · ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
    let S : Set M := {a | a ∈ α ∧ ∀ b ∈ α, dist x a ≤ dist x b}
    have hSne : S.Nonempty := by
      obtain ⟨a, ha, heq⟩ := exists_mem_pointSetDist_eq hα x
      exact ⟨a, ha, fun b hb ↦ heq ▸ pointSetDist_le hα hb x⟩
    have haS : WellOrderingRel.isWellOrder.wf.min S hSne ∈ S := WellFounded.min_mem _ S hSne
    exact ⟨_, haS.1, haS.2, fun b hb heq hrel ↦
      WellOrderingRel.isWellOrder.wf.not_lt_min S
        ⟨hb, fun c hc ↦ heq.symm ▸ haS.2 c hc⟩ hrel⟩

/-- Every nonempty finite codebook `α` admits a measurable Voronoi partition. -/
theorem exists_isVoronoiPartition [OpensMeasurableSpace M] {α : Finset M} (hα : α.Nonempty) :
    ∃ R : M → Set M, IsVoronoiPartition α R :=
  ⟨tieBrokenVoronoiCell α, isVoronoiPartition_tieBrokenVoronoiCell hα⟩

/-- **Voronoi-partition decomposition**: `distortionOrder r P α hα = ∑ a ∈ α, ∫_{R a} dist · a ^ r`.
-/
theorem distortionOrder_eq_sum_voronoiPartition {r : ℝ} {P : Measure M} {α : Finset M}
    (hα : α.Nonempty) {R : M → Set M} (hR : IsVoronoiPartition α R)
    (hint : Integrable (fun x ↦ pointSetDist α hα x ^ r) P) :
    distortionOrder r P α hα = ∑ a ∈ α, ∫ x in R a, dist x a ^ r ∂P := by
  obtain ⟨hmeas, hdisj, hunion, hsub⟩ := isVoronoiPartition_iff.1 hR
  rw [distortionOrder_def, ← setIntegral_univ, ← hunion,
    integral_biUnion_finset α hmeas hdisj fun _ _ ↦ hint.integrableOn]
  refine Finset.sum_congr rfl fun a ha ↦ setIntegral_congr_fun (hmeas a ha) fun x hx ↦ ?_
  rw [pointSetDist_eq_dist_of_mem_voronoiRegion hα ha (hsub a ha hx)]

/-- **Closed Voronoi-region decomposition** under pairwise `P`-null Voronoi overlaps. -/
theorem distortionOrder_eq_sum_voronoiRegion [OpensMeasurableSpace M] {r : ℝ} {P : Measure M}
    {α : Finset M} (hα : α.Nonempty)
    (hpair : (α : Set M).Pairwise fun a b ↦
      P (ProbabilityTheory.voronoiRegion α a ∩ ProbabilityTheory.voronoiRegion α b) = 0)
    (hint : Integrable (fun x ↦ pointSetDist α hα x ^ r) P) :
    distortionOrder r P α hα =
      ∑ a ∈ α, ∫ x in ProbabilityTheory.voronoiRegion α a, dist x a ^ r ∂P := by
  classical
  have hpart := isVoronoiPartition_tieBrokenVoronoiCell (M := M) hα
  rw [distortionOrder_eq_sum_voronoiPartition hα hpart hint]
  refine Finset.sum_congr rfl fun a ha ↦ setIntegral_congr_set (ae_eq_set.2
    ⟨measure_mono_null (sdiff_eq_empty.2 ((isVoronoiPartition_iff.1 hpart).2.2.2 a ha)).subset
      measure_empty, ?_⟩)
  have hsub : ProbabilityTheory.voronoiRegion α a \ tieBrokenVoronoiCell α a ⊆
      ⋃ b ∈ α.erase a,
        (ProbabilityTheory.voronoiRegion α a ∩ ProbabilityTheory.voronoiRegion α b) := by
    intro x ⟨hxV, hxnot⟩
    have hxV' := ProbabilityTheory.mem_voronoiRegion_iff.1 hxV
    simp only [tieBrokenVoronoiCell, mem_ofPred_eq] at hxnot; push Not at hxnot
    obtain ⟨b, hbα, heq, hrel⟩ := hxnot hxV'
    exact mem_iUnion₂.2 ⟨b, Finset.mem_erase.2
      ⟨fun h ↦ (irrefl_of WellOrderingRel a) (h ▸ hrel), hbα⟩, hxV,
      ProbabilityTheory.mem_voronoiRegion_iff.2 fun c hc ↦ heq.symm ▸ hxV' c hc⟩
  exact measure_mono_null hsub <| le_antisymm ((measure_biUnion_finset_le (α.erase a) _).trans_eq <|
    Finset.sum_eq_zero fun b hb ↦
      hpair ha (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm) zero_le

/-- A measure `P` has quantization dimension `s` of order `r` if
`r * Real.log n / (-Real.log (quantErrorOrder n r P)) → s` as `n → ∞`. -/
def HasQuantizationDim (r : ℝ) (P : Measure M) (s : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ r * Real.log (n : ℝ) / (-Real.log (quantErrorOrder n r P))) atTop (𝓝 s)
theorem hasQuantizationDim_def (r : ℝ) (P : Measure M) (s : ℝ) : HasQuantizationDim r P s =
    Tendsto (fun n : ℕ ↦ r * Real.log (n : ℝ) / (-Real.log (quantErrorOrder n r P))) atTop (𝓝 s) :=
  by rw [HasQuantizationDim]
@[simp, grind =] theorem hasQuantizationDim_iff {r : ℝ} {P : Measure M} {s : ℝ} :
    HasQuantizationDim r P s ↔ Tendsto
      (fun n : ℕ ↦ r * Real.log (n : ℝ) / (-Real.log (quantErrorOrder n r P))) atTop (𝓝 s) := by
  rw [HasQuantizationDim]

/-- Equivalence between `HasQuantizationDim 2 P s` and
`ProbabilityTheory.HasQuantizationDimension P s`. -/
theorem hasQuantizationDim_two_iff_hasQuantizationDimension {P : Measure M} {s : ℝ} :
    HasQuantizationDim 2 P s ↔ ProbabilityTheory.HasQuantizationDimension P s := by
  rw [hasQuantizationDim_iff, ProbabilityTheory.hasQuantizationDimension_iff]
  simp only [quantErrorOrder_two_eq_quantizationError]

/-- Upper `s`-dimensional quantization coefficient `limsup_{n → ∞} n ^ (r / s) * V_{n, r}(P)`. -/
def upperQuantCoeff (r s : ℝ) (P : Measure M) : ℝ :=
  limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop
theorem upperQuantCoeff_def (r s : ℝ) (P : Measure M) : upperQuantCoeff r s P =
    limsup (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop := by rw [upperQuantCoeff]
/-- Lower `s`-dimensional quantization coefficient `liminf_{n → ∞} n ^ (r / s) * V_{n, r}(P)`. -/
def lowerQuantCoeff (r s : ℝ) (P : Measure M) : ℝ :=
  liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop
theorem lowerQuantCoeff_def (r s : ℝ) (P : Measure M) : lowerQuantCoeff r s P =
    liminf (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop := by rw [lowerQuantCoeff]
/-- A measure `P` has `s`-dimensional quantization coefficient `Q` of order `r` if
`n ^ (r / s) * quantErrorOrder n r P → Q` as `n → ∞`. -/
def HasQuantizationCoeff (r s : ℝ) (P : Measure M) (Q : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop (𝓝 Q)
theorem hasQuantizationCoeff_def (r s : ℝ) (P : Measure M) (Q : ℝ) : HasQuantizationCoeff r s P Q =
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop (𝓝 Q) := by
  rw [HasQuantizationCoeff]
@[simp, grind =] theorem hasQuantizationCoeff_iff {r s : ℝ} {P : Measure M} {Q : ℝ} :
    HasQuantizationCoeff r s P Q ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r / s) * quantErrorOrder n r P) atTop (𝓝 Q) := by
  rw [HasQuantizationCoeff]
/-- When `HasQuantizationCoeff r s P Q` holds, both upper and lower quantization coefficients
equal `Q`. -/
theorem upperQuantCoeff_eq_and_lowerQuantCoeff_eq_of_hasQuantizationCoeff {r s : ℝ}
    {P : Measure M} {Q : ℝ} (h : HasQuantizationCoeff r s P Q) :
    upperQuantCoeff r s P = Q ∧ lowerQuantCoeff r s P = Q := by
  rw [hasQuantizationCoeff_iff] at h; rw [upperQuantCoeff_def, lowerQuantCoeff_def]
  exact ⟨h.limsup_eq, h.liminf_eq⟩

private lemma tendsto_quantDim_bound {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (r * Real.log (n : ℝ)) / ((r / s) * Real.log (n : ℝ) - c))
      atTop (𝓝 s) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ r / s - c / Real.log (n : ℝ)) atTop (𝓝 (r / s)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := r / s)).sub
      (tendsto_const_nhds.div_atTop hlog)
  have hquot : Tendsto (fun n : ℕ ↦ r / (r / s - c / Real.log (n : ℝ))) atTop (𝓝 s) := by
    have hq := (tendsto_const_nhds (x := r)).div hden (div_ne_zero hr.ne' hs.ne')
    rwa [show r / (r / s) = s by field_simp] at hq
  refine hquot.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  field_simp

/-- **Two-sided power-law bounds determine the quantization dimension**: if `0 < r`, `0 < s`,
`0 < c₁ ≤ c₂`, and eventually `c₁ * n ^ (-(r / s)) ≤ V_{n, r}(P) ≤ c₂ * n ^ (-(r / s))`, then
`HasQuantizationDim r P s`. -/
theorem hasQuantizationDim_of_eventually_bounds {r s c₁ c₂ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) {P : Measure M}
    (hbound : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(r / s)) ≤ quantErrorOrder n r P ∧
        quantErrorOrder n r P ≤ c₂ * (n : ℝ) ^ (-(r / s))) :
    HasQuantizationDim r P s := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have htend_zero : Tendsto (fun n : ℕ ↦ c₂ * (n : ℝ) ^ (-(r / s))) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (div_pos hr hs)).comp
      tendsto_natCast_atTop_atTop).const_mul c₂
    rwa [mul_zero] at h0
  have hev : ∀ᶠ n : ℕ in atTop,
      (r * Real.log (n : ℝ)) / ((r / s) * Real.log (n : ℝ) - Real.log c₁) ≤
        r * Real.log (n : ℝ) / (-Real.log (quantErrorOrder n r P)) ∧
      r * Real.log (n : ℝ) / (-Real.log (quantErrorOrder n r P)) ≤
        (r * Real.log (n : ℝ)) / ((r / s) * Real.log (n : ℝ) - Real.log c₂) := by
    filter_upwards [hbound, htend_zero.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop 2] with n ⟨hlo, hhi⟩ hlt1 hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hrpow_pos : 0 < (n : ℝ) ^ (-(r / s)) := Real.rpow_pos_of_pos hn_pos _
    have hlo_pos : 0 < c₁ * (n : ℝ) ^ (-(r / s)) := mul_pos hc₁ hrpow_pos
    have hhi_pos : 0 < c₂ * (n : ℝ) ^ (-(r / s)) := mul_pos hc₂ hrpow_pos
    have hV_pos : 0 < quantErrorOrder n r P := hlo_pos.trans_le hlo
    have hlog_c : ∀ {c : ℝ}, 0 < c →
        Real.log (c * (n : ℝ) ^ (-(r / s))) = Real.log c - (r / s) * Real.log (n : ℝ) :=
      fun hc ↦ by rw [Real.log_mul hc.ne' hrpow_pos.ne', Real.log_rpow hn_pos]; ring
    have hlog_lo := hlog_c hc₁ ▸ Real.log_le_log hlo_pos hlo
    have hlog_hi := hlog_c hc₂ ▸ Real.log_le_log hV_pos hhi
    have hden_pos : 0 < (r / s) * Real.log (n : ℝ) - Real.log c₂ := by
      linarith [hlog_c hc₂ ▸ Real.log_neg hhi_pos hlt1]
    exact ⟨div_le_div_of_nonneg_left (mul_pos hr hlog_pos).le
        (neg_pos.2 (Real.log_neg hV_pos (hhi.trans_lt hlt1))) (by linarith),
      div_le_div_of_nonneg_left (mul_pos hr hlog_pos).le hden_pos (by linarith)⟩
  rw [hasQuantizationDim_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_quantDim_bound hr hs (Real.log c₁)) (tendsto_quantDim_bound hr hs (Real.log c₂))
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Exact power-law quantization rate yields both dimension and coefficient**: if `0 < r`,
`0 < s`, `0 < C`, and `quantErrorOrder n r P = C / n ^ (r / s)` for all `1 ≤ n`, then
`HasQuantizationDim r P s` and `HasQuantizationCoeff r s P C`. -/
theorem hasQuantizationDim_and_coeff_of_exact {r s C : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    {P : Measure M}
    (hexact : ∀ n : ℕ, 1 ≤ n → quantErrorOrder n r P = C / (n : ℝ) ^ (r / s)) :
    HasQuantizationDim r P s ∧ HasQuantizationCoeff r s P C := by
  refine ⟨hasQuantizationDim_of_eventually_bounds hr hs hC le_rfl ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have heq : quantErrorOrder n r P = C * (n : ℝ) ^ (-(r / s)) := by
      rw [hexact n hn, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact ⟨heq.ge, heq.le⟩
  · rw [hasQuantizationCoeff_iff]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [hexact n hn, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn_pos _).ne']
end DistortionAndError

/-! ### 3. Isometry Invariance, Centroid Optimality, Curve Calculus, and Sphere Centroids -/

section IsometryInvariance
variable {M N : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Order-`r` codebook distortion is preserved along an isometric equivalence `e : M ≃ᵢ N`. -/
theorem distortionOrder_map_isometryEquiv (e : M ≃ᵢ N) (r : ℝ) (P : Measure M) {α : Finset M}
    (hα : α.Nonempty) :
    distortionOrder r (P.map e) (α.map e.toEquiv.toEmbedding) hα.map =
      distortionOrder r P α hα := by
  rw [distortionOrder_def, distortionOrder_def, integral_map e.continuous.measurable.aemeasurable
    (((continuous_pointSetDist hα.map).measurable.pow_const r).aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  simp only [pointSetDist_def, Finset.inf'_map, Function.Embedding.coeFn_mk]
  congr 1; exact Finset.inf'_congr hα rfl fun a _ ↦ e.dist_eq x a

/-- The `n`-th quantization error of order `r` is invariant under an isometric equivalence `e`. -/
theorem quantErrorOrder_map_isometryEquiv (e : M ≃ᵢ N) (n : ℕ) (r : ℝ) (P : Measure M) :
    quantErrorOrder n r (P.map e) = quantErrorOrder n r P := by
  have hcongr : ∀ {β₁ β₂ : Finset N}, β₁ = β₂ → ∀ (h₁ : β₁.Nonempty) (h₂ : β₂.Nonempty),
      distortionOrder r (P.map e) β₁ h₁ = distortionOrder r (P.map e) β₂ h₂ := by
    rintro β₁ _ rfl _ _; rfl
  rw [quantErrorOrder_def, quantErrorOrder_def]; congr 1; ext v; constructor
  · rintro ⟨β, hβ, hcard, rfl⟩
    let α : Finset M := β.map e.symm.toEquiv.toEmbedding
    have hmap : α.map e.toEquiv.toEmbedding = β := by ext y; simp [α]
    exact ⟨α, hβ.map, by simpa [α] using hcard,
      (hcongr hmap hβ.map.map hβ).symm.trans (distortionOrder_map_isometryEquiv e r P hβ.map)⟩
  · rintro ⟨α, hα, hcard, rfl⟩
    exact ⟨α.map e.toEquiv.toEmbedding, hα.map, by simpa using hcard,
      (distortionOrder_map_isometryEquiv e r P hα).symm⟩

/-- Codebook optimality of order `r` is preserved under an isometric equivalence `e : M ≃ᵢ N`. -/
theorem isOptimalCodebookOrder_map_isometryEquiv (e : M ≃ᵢ N) (n : ℕ) (r : ℝ) (P : Measure M)
    (α : Finset M) :
    IsOptimalCodebookOrder n r (P.map e) (α.map e.toEquiv.toEmbedding) ↔
      IsOptimalCodebookOrder n r P α := by
  rw [isOptimalCodebookOrder_iff, isOptimalCodebookOrder_iff, quantErrorOrder_map_isometryEquiv]
  refine ⟨fun ⟨hβ, hcard, hopt⟩ ↦ ?_, fun ⟨hα, hcard, hopt⟩ ↦
    ⟨hα.map, by simpa using hcard, (distortionOrder_map_isometryEquiv e r P hα).trans hopt⟩⟩
  have hα : α.Nonempty := Finset.map_nonempty.1 hβ
  exact ⟨hα, Finset.card_map _ ▸ hcard,
    (distortionOrder_map_isometryEquiv e r P hα).symm.trans hopt⟩

/-- `ProbabilityTheory.distortionError` is preserved along an isometric equivalence `e : M ≃ᵢ N`. -/
theorem distortionError_map_isometryEquiv (e : M ≃ᵢ N) (P : Measure M) {α : Finset M}
    (hα : α.Nonempty) :
    ProbabilityTheory.distortionError (P.map e) (α.map e.toEquiv.toEmbedding) =
      ProbabilityTheory.distortionError P α := by
  rw [← distortionOrder_two_eq_distortionError (P.map e) _ hα.map,
    ← distortionOrder_two_eq_distortionError P α hα]
  exact distortionOrder_map_isometryEquiv e 2 P hα

/-- `ProbabilityTheory.quantizationError` is invariant under an isometric equivalence `e : M ≃ᵢ N`.
-/
theorem quantizationError_map_isometryEquiv (e : M ≃ᵢ N) (n : ℕ) (P : Measure M) :
    ProbabilityTheory.quantizationError n (P.map e) = ProbabilityTheory.quantizationError n P := by
  rw [← quantErrorOrder_two_eq_quantizationError n (P.map e),
    ← quantErrorOrder_two_eq_quantizationError n P]
  exact quantErrorOrder_map_isometryEquiv e n 2 P

/-- `ProbabilityTheory.IsOptimalNMeans` is preserved under an isometric equivalence `e : M ≃ᵢ N`. -/
theorem isOptimalNMeans_map_isometryEquiv (e : M ≃ᵢ N) (n : ℕ) (P : Measure M) (α : Finset M) :
    ProbabilityTheory.IsOptimalNMeans n (P.map e) (α.map e.toEquiv.toEmbedding) ↔
      ProbabilityTheory.IsOptimalNMeans n P α := by
  rw [← isOptimalCodebookOrder_two_iff_isOptimalNMeans,
    ← isOptimalCodebookOrder_two_iff_isOptimalNMeans]
  exact isOptimalCodebookOrder_map_isometryEquiv e n 2 P α
end IsometryInvariance

section MetricCentroid
variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- **Voronoi-cell centroid optimality**: every `a ∈ α` in an optimal `n`-means codebook `α`
minimizes `b ↦ ∫ x in R a, dist x b ^ 2 ∂P` over `M` for any measurable Voronoi partition `R` of
`α`. -/
theorem isOptimalNMeans_voronoiCell_min {P : Measure M} [IsFiniteMeasure P]
    (hmom : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ 2) P) {n : ℕ} {α : Finset M}
    (hopt : ProbabilityTheory.IsOptimalNMeans n P α) {R : M → Set M}
    (hR : IsVoronoiPartition α R) {a : M} (ha : a ∈ α) (b : M) :
    ∫ x in R a, dist x a ^ 2 ∂P ≤ ∫ x in R a, dist x b ^ 2 ∂P := by
  classical
  obtain ⟨x₀, hx₀⟩ := hmom
  have hmom2 : ∃ x₀ : M, Integrable (fun x ↦ dist x x₀ ^ (2 : ℝ)) P :=
    ⟨x₀, by simpa only [Real.rpow_two] using hx₀⟩
  obtain ⟨hα, hcard, hmin⟩ :=
    ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.1 hopt
  let β : Finset M := insert b (α.erase a)
  have hβ : β.Nonempty := Finset.insert_nonempty b (α.erase a)
  have hβcard : β.card ≤ n := by
    have hpos : 1 ≤ α.card := Finset.card_pos.2 ⟨a, ha⟩
    have herase := Finset.card_erase_of_mem ha; have hins := Finset.card_insert_le b (α.erase a)
    dsimp only [β]; omega
  have hle_dist :
      ProbabilityTheory.distortionError P α ≤ ProbabilityTheory.distortionError P β := by
    rw [hmin]
    exact ProbabilityTheory.quantizationError_le_distortionError hβ hβcard
  have hint_β : Integrable (fun x ↦ pointSetDist β hβ x ^ 2) P := by
    simpa only [Real.rpow_two] using integrable_pointSetDist_rpow (by positivity) hmom2 hβ
  have hd := distortionOrder_eq_sum_voronoiPartition hα hR
    (integrable_pointSetDist_rpow (by positivity) hmom2 hα)
  rw [distortionOrder_two_eq_distortionError] at hd
  simp only [Real.rpow_two] at hd
  obtain ⟨hmeas, hdisj, hunion, _⟩ := isVoronoiPartition_iff.1 hR
  have hsum_β : ProbabilityTheory.distortionError P β ≤
      ∑ c ∈ α, ∫ x in R c, dist x (if c = a then b else c) ^ 2 ∂P := by
    rw [← distortionOrder_two_eq_distortionError P β hβ, distortionOrder_def]
    simp only [Real.rpow_two]
    rw [← setIntegral_univ, ← hunion,
      integral_biUnion_finset α hmeas hdisj (fun _ _ ↦ hint_β.integrableOn)]
    refine Finset.sum_le_sum fun c hc ↦ setIntegral_mono_on hint_β.integrableOn
      (integrable_dist_sq_of_integrable_dist_sq hx₀ _).integrableOn (hmeas c hc) fun x _ ↦
      pow_le_pow_left₀ (pointSetDist_nonneg hβ x) (pointSetDist_le hβ ?_ x) 2
    by_cases hca : c = a <;> simp [β, hca, hc]
  have hlhs := (Finset.add_sum_erase _ (fun c ↦ ∫ x in R c, dist x c ^ 2 ∂P) ha).symm
  have hrhs := (Finset.add_sum_erase _
    (fun c ↦ ∫ x in R c, dist x (if c = a then b else c) ^ 2 ∂P) ha).symm
  have hrest : ∑ c ∈ α.erase a, ∫ x in R c, dist x (if c = a then b else c) ^ 2 ∂P =
      ∑ c ∈ α.erase a, ∫ x in R c, dist x c ^ 2 ∂P :=
    Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
  simp only [↓reduceIte] at hrhs; linarith
end MetricCentroid

section CurveIntervalCalculus

private lemma intervalWeightedSq_expand {sL sR : ℝ} (hLR : sL < sR) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc sL sR)) (s₀ : ℝ) :
    ∫ s in sL..sR, (s - s₀) ^ 2 * f s = (∫ s in sL..sR, s ^ 2 * f s) -
      2 * s₀ * (∫ s in sL..sR, s * f s) + s₀ ^ 2 * (∫ s in sL..sR, f s) := by
  have hf_u : ContinuousOn f (Set.uIcc sL sR) := (Set.uIcc_of_le hLR.le).symm ▸ hf
  have hf_int : IntervalIntegrable f volume sL sR := hf_u.intervalIntegrable
  have hsf_int : IntervalIntegrable (fun s ↦ s * f s) volume sL sR :=
    (continuousOn_id.mul hf_u).intervalIntegrable
  have hs2f_int : IntervalIntegrable (fun s ↦ s ^ 2 * f s) volume sL sR :=
    ((continuousOn_id.pow 2).mul hf_u).intervalIntegrable
  have hcongr : (fun s ↦ (s - s₀) ^ 2 * f s) =
      fun s ↦ (s ^ 2 * f s - (2 * s₀) * (s * f s)) + s₀ ^ 2 * f s := by ext s; ring
  rw [hcongr, intervalIntegral.integral_add (hs2f_int.sub (hsf_int.const_mul (2 * s₀)))
      (hf_int.const_mul (s₀ ^ 2)),
    intervalIntegral.integral_sub hs2f_int (hsf_int.const_mul (2 * s₀)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma intervalWeightedLinear_expand {sL sR : ℝ} (hLR : sL < sR) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc sL sR)) (s₀ : ℝ) :
    ∫ s in sL..sR, (s₀ - s) * f s =
      s₀ * (∫ s in sL..sR, f s) - ∫ s in sL..sR, s * f s := by
  have hf_u : ContinuousOn f (Set.uIcc sL sR) := (Set.uIcc_of_le hLR.le).symm ▸ hf
  have hf_int : IntervalIntegrable f volume sL sR := hf_u.intervalIntegrable
  have hsf_int : IntervalIntegrable (fun s ↦ s * f s) volume sL sR :=
    (continuousOn_id.mul hf_u).intervalIntegrable
  have hcongr : (fun s ↦ (s₀ - s) * f s) = fun s ↦ s₀ * f s - s * f s := by ext s; ring
  rw [hcongr, intervalIntegral.integral_sub (hf_int.const_mul s₀) hsf_int,
    intervalIntegral.integral_const_mul]

/-- First variation of `s₀ ↦ ∫ s in sL..sR, (s - s₀) ^ 2 * f s` for `sL < sR` and continuous `f`. -/
theorem hasDerivAt_intervalWeightedSq {sL sR : ℝ} (hLR : sL < sR) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc sL sR)) (s₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in sL..sR, (s - t) ^ 2 * f s)
      (2 * ∫ s in sL..sR, (s₀ - s) * f s) s₀ := by
  rw [funext (intervalWeightedSq_expand hLR hf), intervalWeightedLinear_expand hLR hf s₀]
  convert ((hasDerivAt_const s₀ (∫ s in sL..sR, s ^ 2 * f s)).sub
    (((hasDerivAt_id s₀).const_mul 2).mul_const (∫ s in sL..sR, s * f s))).add
    (((hasDerivAt_id s₀).pow 2).mul_const (∫ s in sL..sR, f s)) using 1
  · ext t; simp
  · simp; ring

/-- Second variation: derivative of `s₀ ↦ 2 * ∫ s in sL..sR, (s₀ - s) * f s` equals
`2 * ∫ s in sL..sR, f s`. -/
theorem hasDerivAt_intervalWeightedSq_second {sL sR : ℝ} (hLR : sL < sR) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc sL sR)) (s₀ : ℝ) :
    HasDerivAt (fun t ↦ 2 * ∫ s in sL..sR, (t - s) * f s) (2 * ∫ s in sL..sR, f s) s₀ := by
  rw [show (fun t ↦ 2 * ∫ s in sL..sR, (t - s) * f s) =
    fun t ↦ 2 * (t * (∫ s in sL..sR, f s) - ∫ s in sL..sR, s * f s) from
      funext fun t ↦ by rw [intervalWeightedLinear_expand hLR hf t]]
  convert (((hasDerivAt_id s₀).mul_const (∫ s in sL..sR, f s)).sub
    (hasDerivAt_const s₀ (∫ s in sL..sR, s * f s))).const_mul 2 using 1
  · ext t; simp
  · simp

/-- **Unique strict minimizer of the weighted interval squared-distance functional** at
`(∫ t in sL..sR, t * f t) / (∫ t in sL..sR, f t)` when `0 < ∫ t in sL..sR, f s`. -/
theorem intervalWeightedSq_unique_min {sL sR : ℝ} (hLR : sL < sR) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc sL sR)) (hpos : 0 < ∫ s in sL..sR, f s) (s₀ : ℝ) :
    ∫ s in sL..sR, (s - (∫ t in sL..sR, t * f t) / (∫ t in sL..sR, f t)) ^ 2 * f s ≤
      ∫ s in sL..sR, (s - s₀) ^ 2 * f s ∧
    (∫ s in sL..sR, (s - s₀) ^ 2 * f s =
        ∫ s in sL..sR, (s - (∫ t in sL..sR, t * f t) / (∫ t in sL..sR, f t)) ^ 2 * f s ↔
      s₀ = (∫ t in sL..sR, t * f t) / (∫ t in sL..sR, f t)) := by
  let A₀ : ℝ := ∫ t in sL..sR, f t
  let A₁ : ℝ := ∫ t in sL..sR, t * f t
  let A₂ : ℝ := ∫ t in sL..sR, t ^ 2 * f t
  let μ₀ : ℝ := A₁ / A₀
  have hA₀ : A₀ ≠ 0 := hpos.ne'
  have hid : ∫ s in sL..sR, (s - s₀) ^ 2 * f s =
      (∫ s in sL..sR, (s - μ₀) ^ 2 * f s) + (s₀ - μ₀) ^ 2 * A₀ := by
    rw [intervalWeightedSq_expand hLR hf s₀, intervalWeightedSq_expand hLR hf μ₀]
    change A₂ - 2 * s₀ * A₁ + s₀ ^ 2 * A₀ =
      (A₂ - 2 * (A₁ / A₀) * A₁ + (A₁ / A₀) ^ 2 * A₀) + (s₀ - A₁ / A₀) ^ 2 * A₀
    field_simp; ring
  rw [hid]
  refine ⟨by linarith [mul_nonneg (sq_nonneg (s₀ - μ₀)) hpos.le],
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]; ring⟩⟩
  rcases mul_eq_zero.1 (by linarith : (s₀ - μ₀) ^ 2 * A₀ = 0) with hsq | h0
  · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · exact absurd h0 hA₀

/-- **Constant-density interval midpoint rule**: for `sL < sR` and `0 < c`, the unique global
minimum of `s₀ ↦ ∫ s in sL..sR, (s - s₀) ^ 2 * c` is `c * (sR - sL) ^ 3 / 12` at `(sL + sR) / 2`.
-/
theorem intervalWeightedSq_const_midpoint {sL sR c : ℝ} (hLR : sL < sR) (hc : 0 < c) :
    (∫ s in sL..sR, (s - (sL + sR) / 2) ^ 2 * c = c * (sR - sL) ^ 3 / 12) ∧
    ∀ s₀ : ℝ,
      c * (sR - sL) ^ 3 / 12 ≤ ∫ s in sL..sR, (s - s₀) ^ 2 * c ∧
      (∫ s in sL..sR, (s - s₀) ^ 2 * c = c * (sR - sL) ^ 3 / 12 ↔ s₀ = (sL + sR) / 2) := by
  let m : ℝ := (sL + sR) / 2
  have hval : ∫ s in sL..sR, (s - m) ^ 2 * c = c * (sR - sL) ^ 3 / 12 := by
    have hderiv : ∀ s ∈ Set.uIcc sL sR,
        HasDerivAt (fun t : ℝ ↦ c * (t - m) ^ 3 / 3) ((s - m) ^ 2 * c) s := fun s _ ↦ by
      convert ((((hasDerivAt_id s).sub_const m).pow 3).const_mul c).div_const 3 using 1
      · ext t; simp
      · simp; ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ (s - m) ^ 2 * c) volume sL sR :=
      (((continuous_id.sub continuous_const).pow 2).mul continuous_const).intervalIntegrable sL sR
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; dsimp [m]; ring
  have hA₀ : ∫ _ in sL..sR, c = (sR - sL) * c := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hA₁ : ∫ s in sL..sR, s * c = (sR ^ 2 - sL ^ 2) * c / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc sL sR,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 * c / 2) (s * c) s := fun s _ ↦ by
      convert (((hasDerivAt_id s).pow 2).mul_const c).div_const 2 using 1
      · ext t; simp
      · simp; ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ s * c) volume sL sR :=
      (continuous_id.mul continuous_const).intervalIntegrable sL sR
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
  have hratio : (∫ s in sL..sR, s * c) / (∫ _ in sL..sR, c) = m := by
    rw [hA₁, hA₀]
    have hne : sR - sL ≠ 0 := sub_ne_zero.2 hLR.ne'
    have hcne : c ≠ 0 := hc.ne'
    dsimp [m]; field_simp; ring
  have hpos : 0 < ∫ _ in sL..sR, c := hA₀ ▸ mul_pos (sub_pos.2 hLR) hc
  refine ⟨hval, fun s₀ ↦ ?_⟩
  have hmin := intervalWeightedSq_unique_min hLR continuousOn_const hpos s₀
  rwa [hratio, hval] at hmin
end CurveIntervalCalculus

section ExtrinsicSphereCentroid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection `(ρ / ‖m‖) • m` of `m ≠ 0` onto `Metric.sphere (0 : E) ρ` (`0 < ρ`). -/
def sphereRadialProj {ρ : ℝ} (hρ : 0 < ρ) {m : E} (hm : m ≠ 0) : Metric.sphere (0 : E) ρ :=
  ⟨(ρ / ‖m‖) • m, by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (div_nonneg hρ.le (norm_nonneg m)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hm)]⟩
@[simp, grind =] theorem coe_sphereRadialProj {ρ : ℝ} (hρ : 0 < ρ) {m : E} (hm : m ≠ 0) :
    ((sphereRadialProj hρ hm : Metric.sphere (0 : E) ρ) : E) = (ρ / ‖m‖) • m := by
  rw [sphereRadialProj]
theorem sphereRadialProj_def {ρ : ℝ} (hρ : 0 < ρ) {m : E} (hm : m ≠ 0) :
    sphereRadialProj hρ hm =
      ⟨(ρ / ‖m‖) • m, (coe_sphereRadialProj hρ hm) ▸ (sphereRadialProj hρ hm).2⟩ :=
  Subtype.ext (coe_sphereRadialProj hρ hm)

private lemma sphereRadialProj_diff_min {ρ : ℝ} (hρ : 0 < ρ) {m : E} (hm : m ≠ 0)
    (a : Metric.sphere (0 : E) ρ) {v₀ v : ℝ}
    (hv : v - v₀ = 2 * ⟪m, (sphereRadialProj hρ hm : E)⟫_ℝ - 2 * ⟪m, (a : E)⟫_ℝ) :
    v₀ ≤ v ∧ (v = v₀ ↔ a = sphereRadialProj hρ hm) := by
  set a₀ : Metric.sphere (0 : E) ρ := sphereRadialProj hρ hm
  have ha : ‖(a : E)‖ = ρ := mem_sphere_zero_iff_norm.1 a.2
  have hp : ‖(a₀ : E)‖ = ρ := mem_sphere_zero_iff_norm.1 a₀.2
  have hm_ne : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hid : v - v₀ = (‖m‖ / ρ) * ‖(a₀ : E) - (a : E)‖ ^ 2 := by
    rw [hv, norm_sub_sq_real, hp, ha, coe_sphereRadialProj, inner_smul_right,
      real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real]
    field_simp; ring
  have hpos : 0 < ‖m‖ / ρ := div_pos (norm_pos_iff.2 hm) hρ
  refine ⟨by linarith [mul_nonneg hpos.le (sq_nonneg ‖(a₀ : E) - (a : E)‖)],
    ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp [a₀] at hid; linarith⟩⟩
  rcases mul_eq_zero.1 (by linarith : (‖m‖ / ρ) * ‖(a₀ : E) - (a : E)‖ ^ 2 = 0) with hc | hsq
  · exact absurd hc hpos.ne'
  · exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm

/-- **Continuous extrinsic sphere centroid optimality**: when `m = ∫ x in R, (x : E) ∂P ≠ 0`,
`sphereRadialProj hρ hm` uniquely minimizes `a ↦ ∫ x in R, ‖(x : E) - (a : E)‖ ^ 2 ∂P`. -/
theorem extrinsicSphereCentroid_min [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ρ : ℝ} (hρ : 0 < ρ) {P : Measure (Metric.sphere (0 : E) ρ)}
    [IsFiniteMeasure P] {R : Set (Metric.sphere (0 : E) ρ)}
    (hm : (∫ x in R, (x : E) ∂P) ≠ 0) (a : Metric.sphere (0 : E) ρ) :
    ∫ x in R, ‖(x : E) - (sphereRadialProj hρ hm : E)‖ ^ 2 ∂P ≤
      ∫ x in R, ‖(x : E) - (a : E)‖ ^ 2 ∂P ∧
    (∫ x in R, ‖(x : E) - (a : E)‖ ^ 2 ∂P =
        ∫ x in R, ‖(x : E) - (sphereRadialProj hρ hm : E)‖ ^ 2 ∂P ↔
      a = sphereRadialProj hρ hm) := by
  set m : E := ∫ x in R, (x : E) ∂P
  have hint_val : Integrable (fun x : Metric.sphere (0 : E) ρ ↦ (x : E)) (P.restrict R) :=
    Integrable.of_bound continuous_subtype_val.measurable.aestronglyMeasurable ρ
      (ae_of_all _ fun x ↦ (mem_sphere_zero_iff_norm.1 x.2).le)
  have hexpand : ∀ b : Metric.sphere (0 : E) ρ,
      ∫ x in R, ‖(x : E) - (b : E)‖ ^ 2 ∂P =
        (∫ _ in R, 2 * ρ ^ 2 ∂P) - 2 * ⟪m, (b : E)⟫_ℝ := fun b ↦ by
    have hpt : (fun x : Metric.sphere (0 : E) ρ ↦ ‖(x : E) - (b : E)‖ ^ 2) =
        fun x : Metric.sphere (0 : E) ρ ↦ 2 * ρ ^ 2 - 2 * (innerSL ℝ (b : E)) (x : E) := by
      ext x; have hin : (innerSL ℝ (b : E)) (x : E) = ⟪(b : E), (x : E)⟫_ℝ := rfl
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 b.2,
        hin, real_inner_comm]; ring
    have hval_in : ∫ x in R, 2 * (innerSL ℝ (b : E)) (x : E) ∂P = 2 * ⟪m, (b : E)⟫_ℝ := by
      rw [integral_const_mul, (innerSL ℝ (b : E)).integral_comp_comm hint_val]
      change 2 * ⟪(b : E), m⟫_ℝ = 2 * ⟪m, (b : E)⟫_ℝ; rw [real_inner_comm]
    rw [hpt, integral_sub (integrable_const (2 * ρ ^ 2))
      (((innerSL ℝ (b : E)).integrable_comp hint_val).const_mul 2), hval_in]
  refine sphereRadialProj_diff_min hρ hm a ?_
  rw [hexpand a, hexpand (sphereRadialProj hρ hm)]; ring

/-- **Discrete extrinsic sphere centroid optimality**: when `m = ∑ i ∈ s, p i • (x i : E) ≠ 0`,
`sphereRadialProj hρ hm` uniquely minimizes `a ↦ ∑ i ∈ s, p i * ‖(x i : E) - (a : E)‖ ^ 2`. -/
theorem extrinsicDiscreteSphereCentroid_min {ι : Type*} (s : Finset ι) (p : ι → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (x : ι → Metric.sphere (0 : E) ρ)
    (hm : (∑ i ∈ s, p i • (x i : E)) ≠ 0) (a : Metric.sphere (0 : E) ρ) :
    ∑ i ∈ s, p i * ‖(x i : E) - (sphereRadialProj hρ hm : E)‖ ^ 2 ≤
      ∑ i ∈ s, p i * ‖(x i : E) - (a : E)‖ ^ 2 ∧
    (∑ i ∈ s, p i * ‖(x i : E) - (a : E)‖ ^ 2 =
        ∑ i ∈ s, p i * ‖(x i : E) - (sphereRadialProj hρ hm : E)‖ ^ 2 ↔
      a = sphereRadialProj hρ hm) := by
  set m : E := ∑ i ∈ s, p i • (x i : E)
  have hexpand : ∀ b : Metric.sphere (0 : E) ρ,
      ∑ i ∈ s, p i * ‖(x i : E) - (b : E)‖ ^ 2 =
        (∑ i ∈ s, p i * (2 * ρ ^ 2)) - 2 * ⟪m, (b : E)⟫_ℝ := fun b ↦ by
    have hsum_in : ⟪m, (b : E)⟫_ℝ = ∑ i ∈ s, p i * ⟪(x i : E), (b : E)⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real]
    rw [hsum_in, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 (x i).2, mem_sphere_zero_iff_norm.1 b.2]; ring
  refine sphereRadialProj_diff_min hρ hm a ?_
  rw [hexpand a, hexpand (sphereRadialProj hρ hm)]; ring
end ExtrinsicSphereCentroid

end Papers.arxiv_2511_05099
end
