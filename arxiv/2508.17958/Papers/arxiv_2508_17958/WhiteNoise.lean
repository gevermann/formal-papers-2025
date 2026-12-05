module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Passariello, "Stochastic Backscatter
   Model for Unstructured Solvers", arXiv:2508.17958 (v1), https://arxiv.org/abs/2508.17958.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17958.Defs
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic

import PaperLib.Probability.Gaussian.WienerSpace.Isonormal
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

/-!
# Isonormal White-Noise Realization and Spatial Covariance Analysis

This module formalizes the stochastic white-noise framework, spatial and space-time smoothed
differential fields, non-vacuous existence of the corresponding isonormal Gaussian processes, and
the comparison with Kok's (2017) structured-grid factored correlation kernel for
*Stochastic Backscatter Model for Unstructured Solvers* (`arXiv:2508.17958v1`), stated under
standard Lean axioms.

## Main declarations

- `SpatialNoiseH`, `SpaceTimeNoiseH`: canonical Hilbert spaces
  `(EuclideanSpace ℝ (Fin 3) →₂[volume] ℝ)³` and `((EuclideanSpace ℝ (Fin 3) × ℝ) →₂[volume] ℝ)³`.
- `smoothedSpatialKernel`, `smoothedDifferentialSpatial`,
  `smoothedDifferentialSpatial_covariance_eq_integral`: spatial smoothed kernel
  `8 b^{3/2} G(x - x') e_i`, smoothed differential field `dW_i(x)`, and exact spatial covariance.
- `smoothedTimeTestKernel`, `smoothedDifferential`, `smoothedDifferential_covariance_eq_integral`:
  space-time test kernel `8 b^{3/2} G(x - x') ψ(t) e_i`, tested differential field `dW_i(x, ψ)`,
  and space-time covariance identity.
- `exists_isIsonormalProcess_spaceTimeNoiseH`, `exists_isIsonormalProcess_spatialNoiseH`:
  non-vacuous existence of isonormal Gaussian processes over `SpaceTimeNoiseH` and
  `SpatialNoiseH`.
- `integrable_factoredGreen1D`, `factoredGreen1D_self_convolution`,
  `factoredGreen_self_convolution_scaled`, `kokApproxCorrelation_sub_gaussianCorrelation_isBigO`:
  self-convolution of the 1D and 3D factored structured-grid Green's kernels and the `O(‖r‖³)`
  short-range comparison with the isotropic Gaussian correlation.

## Source correspondence

Compiled source `template_Article.tex` (`arXiv:2508.17958v1`):

- Section 1, Steps 1–2 (lines 23–36): `SpatialNoiseH`, `SpaceTimeNoiseH`,
  `smoothedDifferentialSpatial`, `smoothedDifferential`.
- Section 3, Eq. (26) (line 170) & Eq. (27) (`eq:corr`, lines 174–178): `smoothedSpatialKernel`,
  `smoothedTimeTestKernel`, `smoothedDifferentialSpatial_covariance_eq_integral`,
  `smoothedDifferential_covariance_eq_integral`.
- Section 3, Eq. (34) (line 213): `factoredGreen1D_self_convolution`,
  `factoredGreen_self_convolution_scaled`, `kokApproxCorrelation_sub_gaussianCorrelation_isBigO`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17958

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. White-Noise Hilbert Spaces -/

section HilbertSpaces

/-- Canonical Hilbert space `L²(ℝ³)³` for 3-component spatial white noise. -/
abbrev SpatialNoiseH : Type :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))

/-- Canonical Hilbert space `L²(ℝ³ × ℝ)³` for 3-component space-time white noise. -/
abbrev SpaceTimeNoiseH : Type :=
  PiLp 2 (fun _ : Fin 3 ↦ Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ)))

end HilbertSpaces

/-! ### 2. Spatial Smoothed Kernel and Differential Field -/

section SpatialField

/-- Square-integrability of `x' ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x')`. -/
theorem memLp_two_scaledGreenShift {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 3)) :
    MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x'))
      2 volume := by
  have hsub : (fun x' : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b (x - x')) =
      fun x' ↦ screenedGreen b (x' - x) := by
    ext x'
    rw [← screenedGreen_neg, neg_sub]
  have hm : MemLp (fun x' : EuclideanSpace ℝ (Fin 3) ↦ screenedGreen b (x - x')) 2 volume := by
    rw [hsub]
    exact (memLp_two_screenedGreen hb).comp_measurePreserving
      (measurePreserving_sub_right volume x)
  exact hm.const_mul (8 * b ^ (3 / 2 : ℝ))

/-- Spatial smoothing kernel `8 b^{3/2} G(x - ·) e_i` in `SpatialNoiseH`. -/
def smoothedSpatialKernel (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : SpatialNoiseH :=
  WithLp.toLp 2 (Pi.single i ((memLp_two_scaledGreenShift hb x).toLp
    (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x'))))

/-- Definitional expansion of `smoothedSpatialKernel`. -/
theorem smoothedSpatialKernel_def (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    smoothedSpatialKernel b hb i x =
      (WithLp.toLp 2 (Pi.single i ((memLp_two_scaledGreenShift hb x).toLp
        (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x')))) : SpatialNoiseH) := by
  rw [smoothedSpatialKernel]

/-- Coordinate evaluation of `smoothedSpatialKernel`. -/
@[simp]
theorem smoothedSpatialKernel_apply (b : ℝ) (hb : 0 < b) (i k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    smoothedSpatialKernel b hb i x k =
      if k = i then ((memLp_two_scaledGreenShift hb x).toLp
        (fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x')) :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) else 0 := by
  rw [smoothedSpatialKernel_def]
  by_cases hki : k = i
  · subst hki
    rw [PiLp.toLp_apply, Pi.single_eq_same]
    simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `smoothedSpatialKernel`. -/
theorem coeFn_smoothedSpatialKernel_self (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ⇑(smoothedSpatialKernel b hb i x i) =ᵐ[volume]
      fun x' ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x') := by
  rw [smoothedSpatialKernel_apply]
  simp only [↓reduceIte]
  exact (memLp_two_scaledGreenShift hb x).coeFn_toLp

/-- Spatial smoothed differential field `dW_i(x) = V(smoothedSpatialKernel b hb i x)`. -/
def smoothedDifferentialSpatial {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) : Ω → ℝ :=
  V (smoothedSpatialKernel b hb i x)

/-- Definitional expansion of `smoothedDifferentialSpatial`. -/
theorem smoothedDifferentialSpatial_def {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    smoothedDifferentialSpatial V b hb i x = V (smoothedSpatialKernel b hb i x) := by
  rw [smoothedDifferentialSpatial]

/-- Pointwise evaluation of `smoothedDifferentialSpatial`. -/
@[simp]
theorem smoothedDifferentialSpatial_apply {Ω : Type*}
    (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    smoothedDifferentialSpatial V b hb i x ω = V (smoothedSpatialKernel b hb i x) ω := by
  rw [smoothedDifferentialSpatial]

private lemma rpow_three_halves_mul_self {b : ℝ} (hb : 0 < b) :
    (8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ)) = 64 * b ^ 3 := by
  have hpow : b ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [← Real.rpow_add hb, show (3 / 2 : ℝ) + (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  calc (8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))
      = 64 * (b ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ)) := by ring
    _ = 64 * b ^ 3 := by rw [hpow]

/-- Spatial covariance identity for the smoothed stochastic differential `dW_i(x)`. -/
theorem smoothedDifferentialSpatial_covariance_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ∫ ω, smoothedDifferentialSpatial V b hb i x ω *
        smoothedDifferentialSpatial V b hb j y ω ∂P =
      if i = j then
        64 * b ^ 3 * ∫ x' : EuclideanSpace ℝ (Fin 3),
          screenedGreen b (x - x') * screenedGreen b (y - x')
      else 0 := by
  simp_rw [smoothedDifferentialSpatial_apply]
  rw [hV.integral_mul (smoothedSpatialKernel b hb i x) (smoothedSpatialKernel b hb j y),
    PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun x' : EuclideanSpace ℝ (Fin 3) ↦
            inner ℝ (smoothedSpatialKernel b hb i x i x')
              (smoothedSpatialKernel b hb i y i x')) =ᵐ[volume]
          fun x' ↦ (64 * b ^ 3) * (screenedGreen b (x - x') * screenedGreen b (y - x')) := by
        filter_upwards [coeFn_smoothedSpatialKernel_self b hb i x,
          coeFn_smoothedSpatialKernel_self b hb i y] with x' hx' hy'
        rw [hx', hy', RCLike.inner_apply, starRingEnd_apply, star_trivial]
        calc (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (y - x')) *
              (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x'))
            = ((8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))) *
                (screenedGreen b (x - x') * screenedGreen b (y - x')) := by ring
          _ = 64 * b ^ 3 * (screenedGreen b (x - x') * screenedGreen b (y - x')) := by
              rw [rpow_three_halves_mul_self hb]
      rw [integral_congr_ae hae, integral_const_mul]
    · intro k _ hki
      simp [smoothedSpatialKernel_apply, hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h ↦ hij (hki ▸ h)
      simp [smoothedSpatialKernel_apply, hkj]
    · simp [smoothedSpatialKernel_apply, hki]

end SpatialField

/-! ### 3. Space-Time Smoothed Kernel and Differential Field -/

section SpaceTimeField

/-- Square-integrability of `(x', t) ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x') * ψ t`. -/
theorem memLp_two_spaceTimeKernelFun {b : ℝ} (hb : 0 < b)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2) volume := by
    have hf : StronglyMeasurable
        (fun x' : EuclideanSpace ℝ (Fin 3) ↦
          8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x')) :=
      (measurable_const.mul ((measurable_screenedGreen b).comp
        (measurable_const.sub measurable_id))).stronglyMeasurable
    have hg : AEStronglyMeasurable (fun t : ℝ ↦ ψ t) volume := Lp.aestronglyMeasurable ψ
    rw [Measure.volume_eq_prod]
    exact (hf.aestronglyMeasurable.comp_fst).mul hg.comp_snd
  rw [memLp_two_iff_integrable_sq hmeas, Measure.volume_eq_prod]
  have h1 : Integrable (fun x' : EuclideanSpace ℝ (Fin 3) ↦
      (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - x')) ^ 2) volume :=
    (memLp_two_scaledGreenShift hb x).integrable_sq
  have h2 : Integrable (fun t : ℝ ↦ ψ t ^ 2) volume := (Lp.memLp ψ).integrable_sq
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1)) ^ 2 * ψ p.2 ^ 2)
      (volume.prod volume) := h1.mul_prod h2
  refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  ring

/-- Space-time smoothing kernel `(x', t) ↦ 8 b^{3/2} G(x - x') ψ(t) e_i` in `SpaceTimeNoiseH`. -/
def smoothedTimeTestKernel (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) : SpaceTimeNoiseH :=
  WithLp.toLp 2 (Pi.single i ((memLp_two_spaceTimeKernelFun hb x ψ).toLp
    (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2)))

/-- Definitional expansion of `smoothedTimeTestKernel`. -/
theorem smoothedTimeTestKernel_def (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    smoothedTimeTestKernel b hb i x ψ =
      (WithLp.toLp 2 (Pi.single i ((memLp_two_spaceTimeKernelFun hb x ψ).toLp
        (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2))) :
        SpaceTimeNoiseH) := by
  rw [smoothedTimeTestKernel]

/-- Coordinate evaluation of `smoothedTimeTestKernel`. -/
@[simp]
theorem smoothedTimeTestKernel_apply (b : ℝ) (hb : 0 < b) (i k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    smoothedTimeTestKernel b hb i x ψ k =
      if k = i then ((memLp_two_spaceTimeKernelFun hb x ψ).toLp
        (fun p ↦ 8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2) :
          Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ))) else 0 := by
  rw [smoothedTimeTestKernel_def]
  by_cases hki : k = i
  · subst hki
    rw [PiLp.toLp_apply, Pi.single_eq_same]
    simp only [↓reduceIte]
  · rw [PiLp.toLp_apply, Pi.single_eq_of_ne hki, ite_eq_right_iff.mpr fun h ↦ (hki h).elim]

/-- Almost-everywhere representative of the `i`-th coordinate of `smoothedTimeTestKernel`. -/
theorem coeFn_smoothedTimeTestKernel_self (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(smoothedTimeTestKernel b hb i x ψ i) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ p.2 := by
  rw [smoothedTimeTestKernel_apply]
  simp only [↓reduceIte]
  exact (memLp_two_spaceTimeKernelFun hb x ψ).coeFn_toLp

/-- Space-time smoothed differential `dW_i(x, ψ) = V(smoothedTimeTestKernel b hb i x ψ)`. -/
def smoothedDifferential {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) : Ω → ℝ :=
  V (smoothedTimeTestKernel b hb i x ψ)

/-- Definitional expansion of `smoothedDifferential`. -/
theorem smoothedDifferential_def {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) :
    smoothedDifferential V b hb i x ψ = V (smoothedTimeTestKernel b hb i x ψ) := by
  rw [smoothedDifferential]

/-- Pointwise evaluation of `smoothedDifferential`. -/
@[simp]
theorem smoothedDifferential_apply {Ω : Type*}
    (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)) (b : ℝ) (hb : 0 < b) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) (ψ : Lp ℝ 2 (volume : Measure ℝ)) (ω : Ω) :
    smoothedDifferential V b hb i x ψ ω = V (smoothedTimeTestKernel b hb i x ψ) ω := by
  rw [smoothedDifferential]

/-- Space-time covariance identity tested against temporal `L²` functions `ψ₁, ψ₂`. -/
theorem smoothedDifferential_covariance_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hV : ProbabilityTheory.IsIsonormalProcess V P) {b : ℝ} (hb : 0 < b)
    (i j : Fin 3) (x y : EuclideanSpace ℝ (Fin 3))
    (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, smoothedDifferential V b hb i x ψ₁ ω *
        smoothedDifferential V b hb j y ψ₂ ω ∂P =
      if i = j then
        64 * b ^ 3 * (∫ t : ℝ, ψ₁ t * ψ₂ t) *
          ∫ x' : EuclideanSpace ℝ (Fin 3),
            screenedGreen b (x - x') * screenedGreen b (y - x')
      else 0 := by
  simp_rw [smoothedDifferential_apply]
  rw [hV.integral_mul (smoothedTimeTestKernel b hb i x ψ₁) (smoothedTimeTestKernel b hb j y ψ₂),
    PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single i]
    · rw [L2.inner_def]
      have hae : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
            inner ℝ (smoothedTimeTestKernel b hb i x ψ₁ i p)
              (smoothedTimeTestKernel b hb i y ψ₂ i p)) =ᵐ[volume]
          fun p ↦ (64 * b ^ 3) *
            ((screenedGreen b (x - p.1) * screenedGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) := by
        filter_upwards [coeFn_smoothedTimeTestKernel_self b hb i x ψ₁,
          coeFn_smoothedTimeTestKernel_self b hb i y ψ₂] with p hp₁ hp₂
        rw [hp₁, hp₂, RCLike.inner_apply, starRingEnd_apply, star_trivial]
        calc (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (y - p.1) * ψ₂ p.2) *
              (8 * b ^ (3 / 2 : ℝ) * screenedGreen b (x - p.1) * ψ₁ p.2)
            = ((8 * b ^ (3 / 2 : ℝ)) * (8 * b ^ (3 / 2 : ℝ))) *
                ((screenedGreen b (x - p.1) * screenedGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) :=
              by ring
          _ = 64 * b ^ 3 *
                ((screenedGreen b (x - p.1) * screenedGreen b (y - p.1)) * (ψ₁ p.2 * ψ₂ p.2)) :=
              by rw [rpow_three_halves_mul_self hb]
      rw [integral_congr_ae hae, integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun x' ↦ screenedGreen b (x - x') * screenedGreen b (y - x'))
          (fun t ↦ ψ₁ t * ψ₂ t)]
      ring
    · intro k _ hki
      simp [smoothedTimeTestKernel_apply, hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · have hkj : k ≠ j := fun h ↦ hij (hki ▸ h)
      simp [smoothedTimeTestKernel_apply, hkj]
    · simp [smoothedTimeTestKernel_apply, hki]

end SpaceTimeField

/-! ### 4. Non-Vacuous Existence of Space-Time and Spatial White Noise Processes -/

section Existence

private lemma countable_of_orthonormal_separable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {ι : Type*}
    {v : ι → E} (hv : Orthonormal ℝ v) : Countable ι := by
  have hdisj : Pairwise fun i j : ι ↦
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball] at hxi hxj
    have hinner : inner ℝ (v i) (-v j) = 0 := by rw [inner_neg_right, hv.2 hij, neg_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v i) (-v j) hinner
    rw [norm_neg, hv.1 i, hv.1 j, ← sub_eq_add_neg] at hpyth
    have hdist_sq : dist (v i) (v j) * dist (v i) (v j) = 2 := by
      rw [dist_eq_norm]; linarith
    have htri : dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
    have hlt : dist (v i) (v j) < 1 := by
      rw [dist_comm (v i) x] at htri; linarith
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

private lemma exists_isIsonormalProcess_of_separable (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : H →ₗ[ℝ] (Ω → ℝ)), ProbabilityTheory.IsIsonormalProcess V P := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H)
  have hw : Countable w := countable_of_orthonormal_separable b.orthonormal
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat w
  let v : w → PaperLib.ProbabilityTheory.WienerH := fun i ↦ TauCeti.hermiteHilbertBasis ℝ (e i)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have hbasis := (TauCeti.hermiteHilbertBasis ℝ).orthonormal
    rw [orthonormal_iff_ite] at hbasis
    simpa only [v, he_inj.eq_iff] using hbasis (e i) (e j)
  let T : H →ₗᵢ[ℝ] PaperLib.ProbabilityTheory.WienerH :=
    hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  let V : H →ₗ[ℝ] (PaperLib.ProbabilityTheory.WienerOmega → ℝ) :=
    PaperLib.ProbabilityTheory.wienerIso.comp T.toLinearMap
  refine ⟨PaperLib.ProbabilityTheory.WienerOmega, inferInstance, inferInstance,
    PaperLib.ProbabilityTheory.wienerSeqMeasure, V, ?_⟩
  rw [ProbabilityTheory.isIsonormalProcess_iff]
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmeas := PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso.measurable (T h)
  have hlaw := PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso.hasLaw (T h)
  have hnn : ‖T h‖₊ = ‖h‖₊ := Subtype.ext (T.norm_map h)
  rw [hnn] at hlaw
  exact ⟨hmeas, hlaw⟩

/-- Non-vacuous existence of an isonormal Gaussian process over `SpaceTimeNoiseH`. -/
theorem exists_isIsonormalProcess_spaceTimeNoiseH :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpaceTimeNoiseH →ₗ[ℝ] (Ω → ℝ)), ProbabilityTheory.IsIsonormalProcess V P := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3) × ℝ))) := inferInstance
  have : TopologicalSpace.SeparableSpace SpaceTimeNoiseH := inferInstance
  exact exists_isIsonormalProcess_of_separable SpaceTimeNoiseH

/-- Non-vacuous existence of an isonormal Gaussian process over `SpatialNoiseH`. -/
theorem exists_isIsonormalProcess_spatialNoiseH :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : SpatialNoiseH →ₗ[ℝ] (Ω → ℝ)), ProbabilityTheory.IsIsonormalProcess V P := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := inferInstance
  have : TopologicalSpace.SeparableSpace SpatialNoiseH := inferInstance
  exact exists_isIsonormalProcess_of_separable SpatialNoiseH

end Existence

/-! ### 5. Kok (2017) Structured-Grid Comparison -/

section KokComparison

private lemma factoredGreen1D_neg (b x : ℝ) :
    factoredGreen1D b (-x) = factoredGreen1D b x := by
  simp [factoredGreen1D_def]

/-- The 1D screened-Laplacian Green's kernel `factoredGreen1D b` is integrable on `ℝ` for
`b > 0`. -/
theorem integrable_factoredGreen1D {b : ℝ} (hb : 0 < b) :
    Integrable (factoredGreen1D b) volume := by
  have hfn : factoredGreen1D b = fun x ↦ (2 * b)⁻¹ * Real.exp (-|x| / b) :=
    funext (factoredGreen1D_def b)
  rw [hfn, ← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : Set.EqOn (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (-|x| / b))
        (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (b⁻¹ * x)) (Set.Iic 0) := by
      intro x hx
      dsimp only
      rw [abs_of_nonpos hx]
      congr 2; ring
    have h1 : IntegrableOn (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (b⁻¹ * x)) (Set.Iic 0) :=
      (integrableOn_exp_mul_Iic (inv_pos.mpr hb) 0).const_mul (2 * b)⁻¹
    exact h1.congr_fun hcongr.symm measurableSet_Iic
  · have hcongr : Set.EqOn (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (-|x| / b))
        (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (-b⁻¹ * x)) (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp only
      rw [abs_of_pos hx]
      congr 2; ring
    have h1 : IntegrableOn (fun x : ℝ ↦ (2 * b)⁻¹ * Real.exp (-b⁻¹ * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) 0).const_mul (2 * b)⁻¹
    exact h1.congr_fun hcongr.symm measurableSet_Ioi

private lemma integrable_factoredGreen1D_conv {b : ℝ} (hb : 0 < b) (r : ℝ) :
    Integrable (fun x' : ℝ ↦ factoredGreen1D b (r - x') * factoredGreen1D b x') volume := by
  have hmeas : AEStronglyMeasurable
      (fun x' : ℝ ↦ factoredGreen1D b (r - x') * factoredGreen1D b x') volume := by
    have hfn : factoredGreen1D b = fun x ↦ (2 * b)⁻¹ * Real.exp (-|x| / b) :=
      funext (factoredGreen1D_def b)
    rw [hfn]
    fun_prop
  refine ((integrable_factoredGreen1D hb).const_mul (2 * b)⁻¹).mono' hmeas
    (Filter.Eventually.of_forall fun x' ↦ ?_)
  have h1 : 0 ≤ factoredGreen1D b (r - x') := by
    rw [factoredGreen1D_def]
    positivity
  have h1le : factoredGreen1D b (r - x') ≤ (2 * b)⁻¹ := by
    rw [factoredGreen1D_def]
    have hexp : Real.exp (-|r - x'| / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hb.le
    calc (2 * b)⁻¹ * Real.exp (-|r - x'| / b)
        ≤ (2 * b)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * b)⁻¹ := mul_one _
  have h2 : 0 ≤ factoredGreen1D b x' := by
    rw [factoredGreen1D_def]
    positivity
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  exact mul_le_mul_of_nonneg_right h1le h2

private lemma factoredGreen1D_self_convolution_nonneg {b : ℝ} (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x' : ℝ, factoredGreen1D b (r - x') * factoredGreen1D b x' =
      (4 * b)⁻¹ * (1 + r / b) * Real.exp (-r / b) := by
  let f : ℝ → ℝ := fun x' ↦ factoredGreen1D b (r - x') * factoredGreen1D b x'
  have hint : Integrable f volume := integrable_factoredGreen1D_conv hb r
  have hsplit1 : ∫ x' : ℝ, f x' =
      (∫ x' in Set.Iic (0 : ℝ), f x') + (∫ x' in Set.Ioi (0 : ℝ), f x') := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hsplit2 : (∫ x' in Set.Ioi (0 : ℝ), f x') =
      (∫ x' in Set.Ioc (0 : ℝ) r, f x') + (∫ x' in Set.Ioi r, f x') := by
    have hunion : Set.Ioc (0 : ℝ) r ∪ Set.Ioi r = Set.Ioi (0 : ℝ) := by
      rw [Set.Ioc_union_Ioi (le_sup_of_le_right le_rfl), min_eq_left hr]
    rw [← hunion]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn
  have hIic : (∫ x' in Set.Iic (0 : ℝ), f x') =
      (8 * b)⁻¹ * Real.exp (-r / b) := by
    have hcongr : Set.EqOn f
        (fun x' : ℝ ↦ ((2 * b)⁻¹ ^ 2 * Real.exp (-r / b)) * Real.exp ((2 / b) * x'))
        (Set.Iic 0) := by
      intro x' (hx' : x' ≤ 0)
      have hrx' : 0 ≤ r - x' := sub_nonneg.mpr (hx'.trans hr)
      dsimp only [f]
      rw [factoredGreen1D_def, factoredGreen1D_def, abs_of_nonneg hrx', abs_of_nonpos hx']
      have hexp : Real.exp (-(r - x') / b) * Real.exp (-(-x') / b) =
          Real.exp (-r / b) * Real.exp ((2 / b) * x') := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc (2 * b)⁻¹ * Real.exp (-(r - x') / b) * ((2 * b)⁻¹ * Real.exp (-(-x') / b))
          = (2 * b)⁻¹ ^ 2 * (Real.exp (-(r - x') / b) * Real.exp (-(-x') / b)) := by ring
        _ = (2 * b)⁻¹ ^ 2 * Real.exp (-r / b) * Real.exp ((2 / b) * x') := by
            rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_exp_mul_Iic (by positivity) 0, mul_zero, Real.exp_zero]
    field_simp [hb.ne']
    ring
  have hIoc : (∫ x' in Set.Ioc (0 : ℝ) r, f x') =
      (4 * b ^ 2)⁻¹ * r * Real.exp (-r / b) := by
    have hcongr : Set.EqOn f
        (fun _ : ℝ ↦ (2 * b)⁻¹ ^ 2 * Real.exp (-r / b)) (Set.Ioc 0 r) := by
      intro x' hx'
      have hx0 : 0 < x' := hx'.1
      have hxr : x' ≤ r := hx'.2
      dsimp only [f]
      rw [factoredGreen1D_def, factoredGreen1D_def, abs_of_nonneg (sub_nonneg.mpr hxr),
        abs_of_pos hx0]
      have hexp : Real.exp (-(r - x') / b) * Real.exp (-x' / b) = Real.exp (-r / b) := by
        rw [← Real.exp_add]
        congr 1; ring
      calc (2 * b)⁻¹ * Real.exp (-(r - x') / b) * ((2 * b)⁻¹ * Real.exp (-x' / b))
          = (2 * b)⁻¹ ^ 2 * (Real.exp (-(r - x') / b) * Real.exp (-x' / b)) := by ring
        _ = (2 * b)⁻¹ ^ 2 * Real.exp (-r / b) := by rw [hexp]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    field_simp [hb.ne']
    ring
  have hIoi : (∫ x' in Set.Ioi r, f x') =
      (8 * b)⁻¹ * Real.exp (-r / b) := by
    have hcongr : Set.EqOn f
        (fun x' : ℝ ↦ ((2 * b)⁻¹ ^ 2 * Real.exp (r / b)) * Real.exp (-(2 / b) * x'))
        (Set.Ioi r) := by
      intro x' (hx' : r < x')
      have hx0 : 0 < x' := lt_of_le_of_lt hr hx'
      dsimp only [f]
      rw [factoredGreen1D_def, factoredGreen1D_def, abs_of_neg (sub_neg.mpr hx'), abs_of_pos hx0]
      have hexp : Real.exp (-(-(r - x')) / b) * Real.exp (-x' / b) =
          Real.exp (r / b) * Real.exp (-(2 / b) * x') := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc (2 * b)⁻¹ * Real.exp (-(-(r - x')) / b) * ((2 * b)⁻¹ * Real.exp (-x' / b))
          = (2 * b)⁻¹ ^ 2 * (Real.exp (-(-(r - x')) / b) * Real.exp (-x' / b)) := by ring
        _ = (2 * b)⁻¹ ^ 2 * Real.exp (r / b) * Real.exp (-(2 / b) * x') := by
            rw [hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) r]
    have hexp : Real.exp (r / b) * Real.exp (-(2 / b) * r) = Real.exp (-r / b) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc (2 * b)⁻¹ ^ 2 * Real.exp (r / b) * (-Real.exp (-(2 / b) * r) / -(2 / b))
        = (2 * b)⁻¹ ^ 2 / (2 / b) * (Real.exp (r / b) * Real.exp (-(2 / b) * r)) := by ring
      _ = (8 * b)⁻¹ * Real.exp (-r / b) := by
          rw [hexp]
          field_simp [hb.ne']
          ring
  rw [hsplit1, hsplit2, hIic, hIoc, hIoi]
  field_simp [hb.ne']
  ring

/-- Exact self-convolution of the 1D screened-Laplacian Green's function. -/
theorem factoredGreen1D_self_convolution {b : ℝ} (hb : 0 < b) (r : ℝ) :
    ∫ x' : ℝ, factoredGreen1D b (r - x') * factoredGreen1D b x' =
      (4 * b)⁻¹ * (1 + |r| / b) * Real.exp (-|r| / b) := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    exact factoredGreen1D_self_convolution_nonneg hb hr
  · have hr' : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    have hneg : (∫ x' : ℝ, factoredGreen1D b (r - x') * factoredGreen1D b x') =
        ∫ x' : ℝ, factoredGreen1D b (-r - x') * factoredGreen1D b x' := by
      rw [← integral_neg_eq_self (fun x' ↦ factoredGreen1D b (r - x') * factoredGreen1D b x')]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
      dsimp only
      have h1 : factoredGreen1D b (r - -x') = factoredGreen1D b (-r - x') := by
        rw [← factoredGreen1D_neg b (-r - x')]
        congr 1; ring
      rw [h1, factoredGreen1D_neg]
    rw [hneg, abs_of_neg (not_le.mp hr)]
    exact factoredGreen1D_self_convolution_nonneg hb hr'

/-- Exact self-convolution of the 3D factored Green's kernel `factoredGreen b` equals
`(64 b³)⁻¹ kokApproxCorrelation b r`. -/
theorem factoredGreen_self_convolution_scaled {b : ℝ} (hb : 0 < b)
    (r : EuclideanSpace ℝ (Fin 3)) :
    64 * b ^ 3 *
        ∫ x' : EuclideanSpace ℝ (Fin 3), factoredGreen b (r - x') * factoredGreen b x' =
      kokApproxCorrelation b r := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have heq : (∫ x' : EuclideanSpace ℝ (Fin 3), factoredGreen b (r - x') * factoredGreen b x') =
      ∫ y : Fin 3 → ℝ,
        ∏ k : Fin 3, factoredGreen1D b (r k - y k) * factoredGreen1D b (y k) := by
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [factoredGreen_def, PiLp.sub_apply, MeasurableEquiv.toLp_apply,
      Finset.prod_mul_distrib]
  rw [heq, integral_fintype_prod_volume_eq_prod
    (fun k t ↦ factoredGreen1D b (r k - t) * factoredGreen1D b t)]
  have hfac : ∀ k : Fin 3,
      (∫ t : ℝ, factoredGreen1D b (r k - t) * factoredGreen1D b t) =
        (4 * b)⁻¹ * ((1 + |r k| / b) * Real.exp (-|r k| / b)) := fun k ↦ by
    rw [factoredGreen1D_self_convolution hb (r k)]
    ring
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← kokApproxCorrelation_def]
  field_simp [hb.ne']
  ring

private lemma exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun s ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)
  have hf_cont : ContinuousOn f (Set.Ici 0) := (by fun_prop : Continuous f).continuousOn
  have hf_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (-1 + s + Real.exp (-s)) (interior (Set.Ici (0 : ℝ))) s := by
    intro s _
    have hd : HasDerivAt f (-1 + s + Real.exp (-s)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + s) s := by
        have hpoly : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (2 * s ^ 1 / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        convert hpoly.add hsq using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      convert h1.sub h2 using 1
      ring
    exact hd.hasDerivWithinAt
  have hf_nonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ -1 + s + Real.exp (-s) := by
    intro s _
    have hadd := Real.add_one_le_exp (-s)
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont hf_deriv hf_nonneg
  have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [f] at h0
  norm_num at h0
  linarith

private lemma cubic_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hg_cont : ContinuousOn g (Set.Ici 0) := (by fun_prop : Continuous g).continuousOn
  have hg_deriv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt g ((1 - s + s ^ 2 / 2) - Real.exp (-s))
        (interior (Set.Ici (0 : ℝ))) s := by
    intro s _
    have hd : HasDerivAt g ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
          (-1 + s - s ^ 2 / 2) s := by
        have hp1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
        have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (2 * s ^ 1 / 2) s :=
          (hasDerivAt_pow 2 s).div_const 2
        have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (3 * s ^ 2 / 6) s :=
          (hasDerivAt_pow 3 s).div_const 6
        convert (hp1.add hp2).sub hp3 using 1
        ring
      convert h1.sub h2 using 1
      ring
    exact hd.hasDerivWithinAt
  have hg_nonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ (1 - s + s ^ 2 / 2) - Real.exp (-s) := by
    intro s hs
    rw [interior_Ici] at hs
    linarith [exp_neg_le_quadratic hs.le]
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont hg_deriv hg_nonneg
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma abs_kok1D_sub_gauss1D_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |(1 + u) * Real.exp (-u) - Real.exp (-u ^ 2 / 2)| ≤ u ^ 3 := by
  have hlow_g : 1 - u ^ 2 / 2 ≤ Real.exp (-u ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-u ^ 2 / 2)]
  have hup_g : Real.exp (-u ^ 2 / 2) ≤ 1 - u ^ 2 / 2 + u ^ 4 / 8 := by
    have h2 := exp_neg_le_quadratic (show 0 ≤ u ^ 2 / 2 by positivity)
    calc Real.exp (-u ^ 2 / 2)
        = Real.exp (-(u ^ 2 / 2)) := by congr 1; ring
      _ ≤ 1 - u ^ 2 / 2 + (u ^ 2 / 2) ^ 2 / 2 := h2
      _ = 1 - u ^ 2 / 2 + u ^ 4 / 8 := by ring
  have hup_k : (1 + u) * Real.exp (-u) ≤ 1 - u ^ 2 / 2 + u ^ 3 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hu0) (show 0 ≤ 1 + u by linarith)
    have hpol : (1 + u) * (1 - u + u ^ 2 / 2) = 1 - u ^ 2 / 2 + u ^ 3 / 2 := by ring
    linarith
  have hlow_k : 1 - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 6 ≤ (1 + u) * Real.exp (-u) := by
    have h3 := mul_le_mul_of_nonneg_left (cubic_le_exp_neg hu0) (show 0 ≤ 1 + u by linarith)
    have hpol : (1 + u) * (1 - u + u ^ 2 / 2 - u ^ 3 / 6) =
        1 - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 6 := by ring
    linarith
  rw [abs_le]
  constructor
  · have hdiff : u ^ 3 / 3 - u ^ 4 / 6 - u ^ 4 / 8 = u ^ 3 * (1 / 3 - 7 / 24 * u) := by ring
    have hpos : 0 ≤ u ^ 3 * (1 / 3 - 7 / 24 * u) :=
      mul_nonneg (pow_nonneg hu0 3) (by linarith)
    linarith
  · have hnonneg : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    linarith

private lemma abs_prod_three_sub_le {a₀ a₁ a₂ c₀ c₁ c₂ : ℝ}
    (_ha₀ : 0 ≤ a₀) (_ha₀' : a₀ ≤ 1) (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (ha₂' : a₂ ≤ 1) (hc₀ : 0 ≤ c₀) (hc₀' : c₀ ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1) (_hc₂ : 0 ≤ c₂) (_hc₂' : c₂ ≤ 1) :
    |a₀ * a₁ * a₂ - c₀ * c₁ * c₂| ≤ |a₀ - c₀| + |a₁ - c₁| + |a₂ - c₂| := by
  have hid : a₀ * a₁ * a₂ - c₀ * c₁ * c₂ =
      (a₀ - c₀) * (a₁ * a₂) + c₀ * ((a₁ - c₁) * a₂) + (c₀ * c₁) * (a₂ - c₂) := by ring
  rw [hid]
  have ha12 : a₁ * a₂ ≤ 1 := by
    calc a₁ * a₂ ≤ 1 * a₂ := mul_le_mul_of_nonneg_right ha₁' ha₂
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ha₂' zero_le_one
      _ = 1 := one_mul 1
  have hc01 : c₀ * c₁ ≤ 1 := by
    calc c₀ * c₁ ≤ 1 * c₁ := mul_le_mul_of_nonneg_right hc₀' hc₁
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hc₁' zero_le_one
      _ = 1 := one_mul 1
  have h1 : |(a₀ - c₀) * (a₁ * a₂)| ≤ |a₀ - c₀| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha₁ ha₂)]
    exact mul_le_of_le_one_right (abs_nonneg _) ha12
  have h2 : |c₀ * ((a₁ - c₁) * a₂)| ≤ |a₁ - c₁| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg ha₂]
    calc c₀ * (|a₁ - c₁| * a₂)
        ≤ 1 * (|a₁ - c₁| * 1) :=
          mul_le_mul hc₀' (mul_le_mul_of_nonneg_left ha₂' (abs_nonneg _)) (by positivity)
            zero_le_one
      _ = |a₁ - c₁| := by ring
  have h3 : |(c₀ * c₁) * (a₂ - c₂)| ≤ |a₂ - c₂| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc₀ hc₁)]
    exact mul_le_of_le_one_left (abs_nonneg _) hc01
  linarith [abs_add_le ((a₀ - c₀) * (a₁ * a₂) + c₀ * ((a₁ - c₁) * a₂)) ((c₀ * c₁) * (a₂ - c₂)),
    abs_add_le ((a₀ - c₀) * (a₁ * a₂)) (c₀ * ((a₁ - c₁) * a₂))]

/-- Kok (2017) short-range comparison: the structured-grid correlation matches the isotropic
Gaussian correlation `exp (-‖r‖² / (2 b²))` up to `O(‖r‖³)` as `r → 0`. -/
theorem kokApproxCorrelation_sub_gaussianCorrelation_isBigO {b : ℝ} (hb : 0 < b) :
    (fun r : EuclideanSpace ℝ (Fin 3) ↦ kokApproxCorrelation b r - gaussianCorrelation b r) =O[
        𝓝 (0 : EuclideanSpace ℝ (Fin 3))]
      fun r ↦ ‖r‖ ^ 3 := by
  refine IsBigO.of_bound (3 * b⁻¹ ^ 3) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 3)) hb] with r hr
  rw [mem_ball_zero_iff] at hr
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg r) 3)]
  have hnorm_sq : ‖r‖ ^ 2 = (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hgauss : gaussianCorrelation b r =
      Real.exp (-(r 0 / b) ^ 2 / 2) * Real.exp (-(r 1 / b) ^ 2 / 2) *
        Real.exp (-(r 2 / b) ^ 2 / 2) := by
    rw [gaussianCorrelation_def, hnorm_sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hkok : kokApproxCorrelation b r =
      ((1 + |r 0| / b) * Real.exp (-|r 0| / b)) *
        ((1 + |r 1| / b) * Real.exp (-|r 1| / b)) *
        ((1 + |r 2| / b) * Real.exp (-|r 2| / b)) := by
    rw [kokApproxCorrelation_def, Fin.prod_univ_three]
  have hk_bound : ∀ k : Fin 3,
      |(1 + |r k| / b) * Real.exp (-|r k| / b) - Real.exp (-(r k / b) ^ 2 / 2)| ≤
        b⁻¹ ^ 3 * ‖r‖ ^ 3 := by
    intro k
    have hcoord : |r k| ≤ ‖r‖ := PiLp.norm_apply_le r k
    have hu0 : 0 ≤ |r k| / b := by positivity
    have hu1 : |r k| / b ≤ 1 := (div_le_one hb).mpr (hcoord.trans hr.le)
    have hexp_eq : Real.exp (-(r k / b) ^ 2 / 2) = Real.exp (-(|r k| / b) ^ 2 / 2) := by
      congr 1
      rw [div_pow, div_pow, sq_abs]
    have hexp_eq2 : Real.exp (-|r k| / b) = Real.exp (-(|r k| / b)) := by
      congr 1; ring
    rw [hexp_eq, hexp_eq2]
    calc |(1 + |r k| / b) * Real.exp (-(|r k| / b)) - Real.exp (-(|r k| / b) ^ 2 / 2)|
        ≤ (|r k| / b) ^ 3 := abs_kok1D_sub_gauss1D_le hu0 hu1
      _ ≤ (‖r‖ / b) ^ 3 := pow_le_pow_left₀ hu0 (div_le_div_of_nonneg_right hcoord hb.le) 3
      _ = b⁻¹ ^ 3 * ‖r‖ ^ 3 := by rw [div_eq_mul_inv, mul_pow, mul_comm]
  have hk_01 : ∀ k : Fin 3,
      0 ≤ (1 + |r k| / b) * Real.exp (-|r k| / b) ∧
        (1 + |r k| / b) * Real.exp (-|r k| / b) ≤ 1 := by
    intro k
    refine ⟨by positivity, ?_⟩
    have h1 : 1 + |r k| / b ≤ Real.exp (|r k| / b) := by
      linarith [Real.add_one_le_exp (|r k| / b)]
    calc (1 + |r k| / b) * Real.exp (-|r k| / b)
        ≤ Real.exp (|r k| / b) * Real.exp (-|r k| / b) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          have hz : |r k| / b + -|r k| / b = 0 := by ring
          rw [hz, Real.exp_zero]
  have hg_01 : ∀ k : Fin 3,
      0 ≤ Real.exp (-(r k / b) ^ 2 / 2) ∧ Real.exp (-(r k / b) ^ 2 / 2) ≤ 1 := by
    intro k
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  rw [hkok, hgauss]
  calc |((1 + |r 0| / b) * Real.exp (-|r 0| / b)) *
          ((1 + |r 1| / b) * Real.exp (-|r 1| / b)) *
          ((1 + |r 2| / b) * Real.exp (-|r 2| / b)) -
          Real.exp (-(r 0 / b) ^ 2 / 2) * Real.exp (-(r 1 / b) ^ 2 / 2) *
          Real.exp (-(r 2 / b) ^ 2 / 2)|
      ≤ |(1 + |r 0| / b) * Real.exp (-|r 0| / b) - Real.exp (-(r 0 / b) ^ 2 / 2)| +
        |(1 + |r 1| / b) * Real.exp (-|r 1| / b) - Real.exp (-(r 1 / b) ^ 2 / 2)| +
        |(1 + |r 2| / b) * Real.exp (-|r 2| / b) - Real.exp (-(r 2 / b) ^ 2 / 2)| :=
        abs_prod_three_sub_le (hk_01 0).1 (hk_01 0).2 (hk_01 1).1 (hk_01 1).2
          (hk_01 2).1 (hk_01 2).2 (hg_01 0).1 (hg_01 0).2 (hg_01 1).1 (hg_01 1).2
          (hg_01 2).1 (hg_01 2).2
    _ ≤ b⁻¹ ^ 3 * ‖r‖ ^ 3 + b⁻¹ ^ 3 * ‖r‖ ^ 3 + b⁻¹ ^ 3 * ‖r‖ ^ 3 :=
        add_le_add (add_le_add (hk_bound 0) (hk_bound 1)) (hk_bound 2)
    _ = 3 * b⁻¹ ^ 3 * ‖r‖ ^ 3 := by ring

end KokComparison

end Papers.arxiv_2508_17958

end
