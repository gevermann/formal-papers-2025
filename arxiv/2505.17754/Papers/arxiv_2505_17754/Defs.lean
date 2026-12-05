module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Surface-Encoded Partial
   Coherence Transformation: Modeling Source Coherence Effects in Wave Optics", arXiv:2505.17754
   (v1), https://arxiv.org/abs/2505.17754. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerCoherence
public import PaperLib.Analysis.Fourier.FresnelPropagator
public import PaperLib.Analysis.Fourier.RadialAiry

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Operators, Geometry, Spatial Filtering, and Admissible Kernels for SECT

This module formalizes the foundational definitions, geometric path approximations, integral and
`L²` Fourier-multiplier operators, spatial-filtering identities, admissible coherence kernels, and
polychromatic extensions of the Surface-Encoded Coherence Transformation (SECT) framework from
`arXiv:2505.17754v1` (`PCT_12.tex`, Section 2).

## Main declarations

* `Papers.«arxiv-2505.17754».Plane2D`, `Papers.«arxiv-2505.17754».Space3D`: canonical two- and
  three-dimensional Euclidean transverse/spatial coordinate spaces.
* `Papers.«arxiv-2505.17754».mutualCoherence`,
  `Papers.«arxiv-2505.17754».spatialMutualCoherence`,
  `Papers.«arxiv-2505.17754».coherentMutualCoherence`,
  `Papers.«arxiv-2505.17754».separableMutualCoherence`: space-time ensemble mutual coherence,
  stationary spatial mutual coherence, rank-one coherent specialization, and space-time separable
  factorization.
* `Papers.«arxiv-2505.17754».IsParaxialRegime`,
  `Papers.«arxiv-2505.17754».exactAxialDistance`,
  `Papers.«arxiv-2505.17754».paraxialAxialDistance`,
  `Papers.«arxiv-2505.17754».paraxialAxialDistance_sub_exactAxialDistance_bounds`: paraxial lateral
  extent condition and exact fourth-order remainder bounds between Euclidean and paraxial optical
  paths.
* `Papers.«arxiv-2505.17754».wavenumber`, `Papers.«arxiv-2505.17754».reflectionOp`,
  `Papers.«arxiv-2505.17754».normalIncidencePhase`,
  `Papers.«arxiv-2505.17754».sphericalMirrorPhase`: optical wavenumber and surface reflection
  operators for general height profiles and spherical mirrors.
* `Papers.«arxiv-2505.17754».surfaceCoherenceOp`,
  `Papers.«arxiv-2505.17754».stationarySurfaceOp`,
  `Papers.«arxiv-2505.17754».stationarySurfaceCLM`,
  `Papers.«arxiv-2505.17754».surfaceMutualCoherence`,
  `Papers.«arxiv-2505.17754».encodedSurfaceMutualCoherence`: surface-encoded coherence operators at
  both field-convolution and mutual-coherence levels.
* `Papers.«arxiv-2505.17754».paraxialFresnelKernel`,
  `Papers.«arxiv-2505.17754».paraxialPropOp`,
  `Papers.«arxiv-2505.17754».paraxialPropCLM`,
  `Papers.«arxiv-2505.17754».paraxialPropLIE`,
  `Papers.«arxiv-2505.17754».coeFn_paraxialPropCLM_toLp`,
  `Papers.«arxiv-2505.17754».exactPropKernel`,
  `Papers.«arxiv-2505.17754».curvedSurfacePropOp`,
  `Papers.«arxiv-2505.17754».propagatedMutualCoherence`,
  `Papers.«arxiv-2505.17754».curvedPropagatedMutualCoherence`: paraxial Fresnel and exact
  three-dimensional spherical-wave propagation operators on fields and mutual coherence functions.
* `Papers.«arxiv-2505.17754».totalCoherenceKernel`,
  `Papers.«arxiv-2505.17754».totalCoherenceOp`,
  `Papers.«arxiv-2505.17754».integral_comp_surfaceCoherenceOp_eq_totalCoherenceOp`,
  `Papers.«arxiv-2505.17754».stationaryTotalCLM`,
  `Papers.«arxiv-2505.17754».fourier_stationarySurfaceOp`,
  `Papers.«arxiv-2505.17754».fourier_totalCoherenceKernel_stationary`: combined SECT kernel,
  Fubini operator composition, and spatial-filtering convolution theorems.
* `Papers.«arxiv-2505.17754».IsAdmissibleCoherenceKernel`,
  `Papers.«arxiv-2505.17754».gaussianCoherenceKernel`,
  `Papers.«arxiv-2505.17754».isAdmissibleCoherenceKernel_gaussianCoherenceKernel`,
  `Papers.«arxiv-2505.17754».polychromaticCoherenceOp`: admissible coherence kernels, concrete
  Gaussian verification, and polychromatic spectral superposition.

## Source correspondence

Corresponds to `arXiv:2505.17754v1` (`PCT_12.tex`), Section 2.1
(`\label{eq:cross_spectral_density}`, `\label{eq:maximum_propagation_distance_condition}`),
Sections 2.3--2.7, Section 2.8 (`\label{sec:Relation_to_Spatial_Filtering_Theory}`), Section 2.9
(Definition of Admissible Coherence Kernel), Section 2.10, and Figures 1--3
(`\label{fig:Exact_vs_Paraxial_Path_Calculation}`,
`\label{fig:Regions_of_Validity_for_Paraxial_Approximation}`). All results are proved under standard
Lean axioms; statement discrepancies in downstream sections are recorded in
`README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Convolution ENNReal FourierTransform InnerProductSpace Topology

namespace Papers.arxiv_2505_17754

/-! ### Transverse and Spatial Coordinate Spaces -/

/-- Transverse two-dimensional Euclidean plane `ℝ²` used for planar apertures and detectors. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean space `ℝ³` used for curved reflecting and detection surfaces. -/
abbrev Space3D : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Coherence Function Formalism and Paraxial Path Geometry -/

/-- Space-time mutual coherence function `Γ(r₁, r₂, τ) = ∫ conj(U(ω, r₁, t)) U(ω, r₂, t + τ) dμ(ω)`
of a complex scalar optical field ensemble `(Ω, μ)`. -/
def mutualCoherence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℝ → ℂ) (r₁ r₂ : Plane2D) (t τ : ℝ) : ℂ :=
  ∫ ω, starRingEnd ℂ (U ω r₁ t) * U ω r₂ (t + τ) ∂μ

/-- Unfolding identity for `mutualCoherence`. -/
theorem mutualCoherence_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℝ → ℂ) :
    mutualCoherence μ U =
      fun r₁ r₂ t τ ↦ ∫ ω, starRingEnd ℂ (U ω r₁ t) * U ω r₂ (t + τ) ∂μ := by
  unfold mutualCoherence; rfl

@[simp, grind =]
theorem mutualCoherence_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℝ → ℂ) (r₁ r₂ : Plane2D) (t τ : ℝ) :
    mutualCoherence μ U r₁ r₂ t τ =
      ∫ ω, starRingEnd ℂ (U ω r₁ t) * U ω r₂ (t + τ) ∂μ := by
  unfold mutualCoherence; rfl

/-- Equal-time spatial mutual coherence function `Γ(r₁, r₂) = ∫ conj(U(ω, r₁)) U(ω, r₂) dμ(ω)` of a
quasi-monochromatic scalar optical field ensemble. -/
def spatialMutualCoherence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  ∫ ω, starRingEnd ℂ (U ω r₁) * U ω r₂ ∂μ

/-- Unfolding identity for `spatialMutualCoherence`. -/
theorem spatialMutualCoherence_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℂ) :
    spatialMutualCoherence μ U = fun r₁ r₂ ↦ ∫ ω, starRingEnd ℂ (U ω r₁) * U ω r₂ ∂μ := by
  unfold spatialMutualCoherence; rfl

@[simp, grind =]
theorem spatialMutualCoherence_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    spatialMutualCoherence μ U r₁ r₂ = ∫ ω, starRingEnd ℂ (U ω r₁) * U ω r₂ ∂μ := by
  unfold spatialMutualCoherence; rfl

/-- Rank-one spatial mutual coherence `conj(U r₁) * U r₂` of a deterministic coherent field. -/
def coherentMutualCoherence (U : Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  starRingEnd ℂ (U r₁) * U r₂

/-- Unfolding identity for `coherentMutualCoherence`. -/
theorem coherentMutualCoherence_def (U : Plane2D → ℂ) :
    coherentMutualCoherence U = fun r₁ r₂ ↦ starRingEnd ℂ (U r₁) * U r₂ := by
  unfold coherentMutualCoherence; rfl

@[simp, grind =]
theorem coherentMutualCoherence_apply (U : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    coherentMutualCoherence U r₁ r₂ = starRingEnd ℂ (U r₁) * U r₂ := by
  unfold coherentMutualCoherence; rfl

/-- Space-time separable mutual coherence function `Γ(r₁, r₂, τ) = γ(r₁, r₂) φ(τ)`. -/
def separableMutualCoherence (γ : Plane2D → Plane2D → ℂ) (φ : ℝ → ℂ)
    (r₁ r₂ : Plane2D) (τ : ℝ) : ℂ :=
  γ r₁ r₂ * φ τ

/-- Unfolding identity for `separableMutualCoherence`. -/
theorem separableMutualCoherence_def (γ : Plane2D → Plane2D → ℂ) (φ : ℝ → ℂ) :
    separableMutualCoherence γ φ = fun r₁ r₂ τ ↦ γ r₁ r₂ * φ τ := by
  unfold separableMutualCoherence; rfl

@[simp, grind =]
theorem separableMutualCoherence_apply (γ : Plane2D → Plane2D → ℂ) (φ : ℝ → ℂ)
    (r₁ r₂ : Plane2D) (τ : ℝ) :
    separableMutualCoherence γ φ r₁ r₂ τ = γ r₁ r₂ * φ τ := by
  unfold separableMutualCoherence; rfl

/-- For a deterministic field realization on a probability space, `spatialMutualCoherence` equals
`coherentMutualCoherence`. -/
theorem spatialMutualCoherence_deterministic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    spatialMutualCoherence μ (fun _ ↦ U) r₁ r₂ = coherentMutualCoherence U r₁ r₂ := by
  simp [spatialMutualCoherence_apply, coherentMutualCoherence_apply]

/-- Hermitian symmetry of `coherentMutualCoherence`. -/
theorem coherentMutualCoherence_hermitian (U : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    starRingEnd ℂ (coherentMutualCoherence U r₂ r₁) = coherentMutualCoherence U r₁ r₂ := by
  simp [coherentMutualCoherence_apply, mul_comm]

/-- Diagonal evaluation `coherentMutualCoherence U r r = ‖U r‖²`. -/
theorem coherentMutualCoherence_diag (U : Plane2D → ℂ) (r : Plane2D) :
    coherentMutualCoherence U r r = ((‖U r‖ ^ 2 : ℝ) : ℂ) := by
  rw [coherentMutualCoherence_apply, mul_comm, Complex.mul_conj']
  push_cast
  rfl

/-- Quantitative paraxial regime predicate `max(L_surface, L_detector) ≤ ε * z` at positive
propagation distance `z > 0` and angular tolerance `ε > 0`. -/
def IsParaxialRegime (L_surface L_detector z ε : ℝ) : Prop :=
  0 < z ∧ 0 ≤ L_surface ∧ 0 ≤ L_detector ∧ max L_surface L_detector ≤ ε * z

/-- Unfolding equivalence for `IsParaxialRegime`. -/
@[simp, grind =]
theorem isParaxialRegime_iff (L_surface L_detector z ε : ℝ) :
    IsParaxialRegime L_surface L_detector z ε ↔
      0 < z ∧ 0 ≤ L_surface ∧ 0 ≤ L_detector ∧ max L_surface L_detector ≤ ε * z := by
  unfold IsParaxialRegime; rfl

/-- Exact Euclidean propagation distance `√(z² + ‖Δr‖²)` between planar aperture and detector points
separated axially by `z` and transversely by `Δr`. -/
def exactAxialDistance (z : ℝ) (Δr : Plane2D) : ℝ :=
  Real.sqrt (z ^ 2 + ‖Δr‖ ^ 2)

/-- Unfolding identity for `exactAxialDistance`. -/
theorem exactAxialDistance_def (z : ℝ) :
    exactAxialDistance z = fun Δr ↦ Real.sqrt (z ^ 2 + ‖Δr‖ ^ 2) := by
  unfold exactAxialDistance; rfl

@[simp, grind =]
theorem exactAxialDistance_apply (z : ℝ) (Δr : Plane2D) :
    exactAxialDistance z Δr = Real.sqrt (z ^ 2 + ‖Δr‖ ^ 2) := by
  unfold exactAxialDistance; rfl

/-- Paraxial quadratic path approximation `z + ‖Δr‖² / (2 z)`. -/
def paraxialAxialDistance (z : ℝ) (Δr : Plane2D) : ℝ :=
  z + ‖Δr‖ ^ 2 / (2 * z)

/-- Unfolding identity for `paraxialAxialDistance`. -/
theorem paraxialAxialDistance_def (z : ℝ) :
    paraxialAxialDistance z = fun Δr ↦ z + ‖Δr‖ ^ 2 / (2 * z) := by
  unfold paraxialAxialDistance; rfl

@[simp, grind =]
theorem paraxialAxialDistance_apply (z : ℝ) (Δr : Plane2D) :
    paraxialAxialDistance z Δr = z + ‖Δr‖ ^ 2 / (2 * z) := by
  unfold paraxialAxialDistance; rfl

/-- Exact fourth-order error bounds between the paraxial quadratic path approximation and the exact
Euclidean distance: for `z > 0`,
`0 ≤ (z + ‖Δr‖² / (2 z)) - √(z² + ‖Δr‖²) ≤ ‖Δr‖⁴ / (8 z³)`. -/
theorem paraxialAxialDistance_sub_exactAxialDistance_bounds {z : ℝ} (hz : 0 < z) (Δr : Plane2D) :
    0 ≤ paraxialAxialDistance z Δr - exactAxialDistance z Δr ∧
      paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ ‖Δr‖ ^ 4 / (8 * z ^ 3) := by
  rw [paraxialAxialDistance_apply, exactAxialDistance_apply]
  set p := z + ‖Δr‖ ^ 2 / (2 * z)
  set s := Real.sqrt (z ^ 2 + ‖Δr‖ ^ 2)
  have hz_le_p : z ≤ p := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))
  have hz_le_s : z ≤ s := by
    rw [← Real.sqrt_sq hz.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hsum_pos : 0 < p + s := by linarith
  have hsq_diff : p ^ 2 - s ^ 2 = ‖Δr‖ ^ 4 / (4 * z ^ 2) := by
    have hs2 : s ^ 2 = z ^ 2 + ‖Δr‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [hs2]
    dsimp [p]
    field_simp [hz.ne']
    ring
  have hdiff_eq : p - s = (‖Δr‖ ^ 4 / (4 * z ^ 2)) / (p + s) := by
    rw [← hsq_diff, sq_sub_sq, mul_div_cancel_left₀ _ hsum_pos.ne']
  rw [hdiff_eq]
  refine ⟨div_nonneg (by positivity) hsum_pos.le, ?_⟩
  have h2z_le : 2 * z ≤ p + s := by linarith
  calc (‖Δr‖ ^ 4 / (4 * z ^ 2)) / (p + s)
      ≤ (‖Δr‖ ^ 4 / (4 * z ^ 2)) / (2 * z) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2z_le
    _ = ‖Δr‖ ^ 4 / (8 * z ^ 3) := by
        field_simp [hz.ne']
        ring

/-! ### Reflection, Surface-Encoded Coherence (`SECT_S`), and Propagation (`SECT_P`) Operators -/

/-- Optical wavenumber `k = 2π / λ` associated with wavelength `λ`. -/
def wavenumber (lam : ℝ) : ℝ :=
  2 * Real.pi / lam

/-- Unfolding identity for `wavenumber`. -/
theorem wavenumber_def : wavenumber = fun lam ↦ 2 * Real.pi / lam := by
  unfold wavenumber; rfl

@[simp, grind =]
theorem wavenumber_apply (lam : ℝ) : wavenumber lam = 2 * Real.pi / lam := by
  unfold wavenumber; rfl

/-- Surface reflection operator `(R(U))(r) = R(r) exp(i φ_s(r)) U(r)` with complex reflection
amplitude `R` and surface phase profile `φ_s`. -/
def reflectionOp (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  R r * Complex.exp (Complex.I * (φ_s r : ℂ)) * U r

/-- Unfolding identity for `reflectionOp`. -/
theorem reflectionOp_def (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U : Plane2D → ℂ) :
    reflectionOp R φ_s U = fun r ↦ R r * Complex.exp (Complex.I * (φ_s r : ℂ)) * U r := by
  unfold reflectionOp; rfl

@[simp, grind =]
theorem reflectionOp_apply (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U : Plane2D → ℂ) (r : Plane2D) :
    reflectionOp R φ_s U r = R r * Complex.exp (Complex.I * (φ_s r : ℂ)) * U r := by
  unfold reflectionOp; rfl

/-- Pointwise norm `‖reflectionOp R φ_s U r‖ = ‖R r‖ * ‖U r‖` since `|exp(i φ_s(r))| = 1`. -/
theorem norm_reflectionOp (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U : Plane2D → ℂ) (r : Plane2D) :
    ‖reflectionOp R φ_s U r‖ = ‖R r‖ * ‖U r‖ := by
  rw [reflectionOp_apply, norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- Normal-incidence reflective phase profile `φ_s(r) = 2 k h_s(r)` for surface height `h_s`. -/
def normalIncidencePhase (lam : ℝ) (h_s : Plane2D → ℝ) (r : Plane2D) : ℝ :=
  2 * wavenumber lam * h_s r

/-- Unfolding identity for `normalIncidencePhase`. -/
theorem normalIncidencePhase_def (lam : ℝ) (h_s : Plane2D → ℝ) :
    normalIncidencePhase lam h_s = fun r ↦ 2 * wavenumber lam * h_s r := by
  unfold normalIncidencePhase; rfl

@[simp, grind =]
theorem normalIncidencePhase_apply (lam : ℝ) (h_s : Plane2D → ℝ) (r : Plane2D) :
    normalIncidencePhase lam h_s r = 2 * wavenumber lam * h_s r := by
  unfold normalIncidencePhase; rfl

/-- Paraxial curvature-induced phase `φ_s(r) = 2 k (‖r‖² / (2 R_curv))` for a spherical mirror of
radius of curvature `R_curv`. -/
def sphericalMirrorPhase (lam R_curv : ℝ) (r : Plane2D) : ℝ :=
  2 * wavenumber lam * (‖r‖ ^ 2 / (2 * R_curv))

/-- Unfolding identity for `sphericalMirrorPhase`. -/
theorem sphericalMirrorPhase_def (lam R_curv : ℝ) :
    sphericalMirrorPhase lam R_curv = fun r ↦ 2 * wavenumber lam * (‖r‖ ^ 2 / (2 * R_curv)) := by
  unfold sphericalMirrorPhase; rfl

@[simp, grind =]
theorem sphericalMirrorPhase_apply (lam R_curv : ℝ) (r : Plane2D) :
    sphericalMirrorPhase lam R_curv r = 2 * wavenumber lam * (‖r‖ ^ 2 / (2 * R_curv)) := by
  unfold sphericalMirrorPhase; rfl

/-- General linear integral surface-encoded coherence operator
`(C_S U)(r) = ∫ K_S(r, r') U(r') dr'`. -/
def surfaceCoherenceOp (K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  ∫ r', K_S r r' * U r'

/-- Unfolding identity for `surfaceCoherenceOp`. -/
theorem surfaceCoherenceOp_def (K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) :
    surfaceCoherenceOp K_S U = fun r ↦ ∫ r', K_S r r' * U r' := by
  unfold surfaceCoherenceOp; rfl

@[simp, grind =]
theorem surfaceCoherenceOp_apply (K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) :
    surfaceCoherenceOp K_S U r = ∫ r', K_S r r' * U r' := by
  unfold surfaceCoherenceOp; rfl

/-- Spatially stationary convolution surface coherence operator `(k_S * U)(r)`. -/
def stationarySurfaceOp (k_S : Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  MeasureTheory.kernelConvOp k_S U r

/-- Unfolding identity for `stationarySurfaceOp`. -/
theorem stationarySurfaceOp_def (k_S : Plane2D → ℂ) (U : Plane2D → ℂ) :
    stationarySurfaceOp k_S U = MeasureTheory.kernelConvOp k_S U := by
  unfold stationarySurfaceOp; rfl

@[simp, grind =]
theorem stationarySurfaceOp_apply (k_S : Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) :
    stationarySurfaceOp k_S U r = ∫ r', k_S (r - r') * U r' := by
  unfold stationarySurfaceOp
  rw [MeasureTheory.kernelConvOp_apply]

/-- `stationarySurfaceOp k_S` coincides with `surfaceCoherenceOp` for the translation-invariant
kernel `(r, r') ↦ k_S (r - r')`. -/
theorem stationarySurfaceOp_eq_surfaceCoherenceOp (k_S : Plane2D → ℂ) (U : Plane2D → ℂ) :
    stationarySurfaceOp k_S U = surfaceCoherenceOp (fun r r' ↦ k_S (r - r')) U := by
  ext r
  rw [stationarySurfaceOp_apply, surfaceCoherenceOp_apply]

/-- Bounded `L²(ℝ²; ℂ)` Fourier-multiplier realization of the stationary surface coherence
operator for `k_S ∈ L¹(ℝ²; ℂ)`. -/
def stationarySurfaceCLM (k_S : Plane2D → ℂ) (hk_S : Integrable k_S) :
    Lp ℂ 2 (volume : Measure Plane2D) →L[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  MeasureTheory.convMultiplierCLM k_S hk_S

/-- Unfolding identity for `stationarySurfaceCLM`. -/
theorem stationarySurfaceCLM_def (k_S : Plane2D → ℂ) (hk_S : Integrable k_S) :
    stationarySurfaceCLM k_S hk_S = MeasureTheory.convMultiplierCLM k_S hk_S := by
  unfold stationarySurfaceCLM; rfl

/-- On `L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, `stationarySurfaceCLM k_S hk_S` agrees almost everywhere with the
pointwise convolution `stationarySurfaceOp k_S`. -/
theorem coeFn_stationarySurfaceCLM_toLp {k_S : Plane2D → ℂ} (hk_S : Integrable k_S)
    {U : Plane2D → ℂ} (hU₁ : Integrable U) (hU₂ : MemLp U 2) :
    (⇑(stationarySurfaceCLM k_S hk_S (hU₂.toLp U)) : Plane2D → ℂ) =ᵐ[volume]
      stationarySurfaceOp k_S U := by
  rw [stationarySurfaceCLM_def, stationarySurfaceOp_def]
  exact MeasureTheory.coeFn_convMultiplierCLM_toLp hk_S hU₁ hU₂

/-- Surface mutual-coherence modulation `Γ_S(r₁, r₂) = K_S(r₁, r₂) Γ_in(r₁, r₂)` encoding spatial
coherence correlations onto an incident mutual coherence function `Γ_in`. -/
def surfaceMutualCoherence (K_S Γ_in : Plane2D → Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  K_S r₁ r₂ * Γ_in r₁ r₂

/-- Unfolding identity for `surfaceMutualCoherence`. -/
theorem surfaceMutualCoherence_def (K_S Γ_in : Plane2D → Plane2D → ℂ) :
    surfaceMutualCoherence K_S Γ_in = fun r₁ r₂ ↦ K_S r₁ r₂ * Γ_in r₁ r₂ := by
  unfold surfaceMutualCoherence; rfl

@[simp, grind =]
theorem surfaceMutualCoherence_apply (K_S Γ_in : Plane2D → Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    surfaceMutualCoherence K_S Γ_in r₁ r₂ = K_S r₁ r₂ * Γ_in r₁ r₂ := by
  unfold surfaceMutualCoherence; rfl

/-- Surface mutual-coherence function produced by reflecting a coherent incident field `U_i` and
imprinting the surface coherence kernel `K_S`. -/
def encodedSurfaceMutualCoherence (K_S : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_i : Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  surfaceMutualCoherence K_S (coherentMutualCoherence (reflectionOp R φ_s U_i)) r₁ r₂

/-- Unfolding identity for `encodedSurfaceMutualCoherence`. -/
theorem encodedSurfaceMutualCoherence_def (K_S : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_i : Plane2D → ℂ) :
    encodedSurfaceMutualCoherence K_S R φ_s U_i =
      surfaceMutualCoherence K_S (coherentMutualCoherence (reflectionOp R φ_s U_i)) := by
  unfold encodedSurfaceMutualCoherence; rfl

@[simp, grind =]
theorem encodedSurfaceMutualCoherence_apply (K_S : Plane2D → Plane2D → ℂ)
    (R : Plane2D → ℂ) (φ_s : Plane2D → ℝ) (U_i : Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    encodedSurfaceMutualCoherence K_S R φ_s U_i r₁ r₂ =
      K_S r₁ r₂ * (starRingEnd ℂ (reflectionOp R φ_s U_i r₁) * reflectionOp R φ_s U_i r₂) := by
  unfold encodedSurfaceMutualCoherence
  rw [surfaceMutualCoherence_apply, coherentMutualCoherence_apply]

/-- Paraxial Fresnel propagation kernel
`h_paraxial(r, r', z, λ) = (exp(i k z) / (i λ z)) * exp(i (k / (2 z)) ‖r - r'‖²)`. -/
def paraxialFresnelKernel (z lam : ℝ) (r r' : Plane2D) : ℂ :=
  (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) /
      (Complex.I * ((lam * z : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (((wavenumber lam / (2 * z)) * ‖r - r'‖ ^ 2 : ℝ) : ℂ))

/-- Unfolding identity for `paraxialFresnelKernel`. -/
theorem paraxialFresnelKernel_def (z lam : ℝ) :
    paraxialFresnelKernel z lam = fun r r' ↦
      (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) /
          (Complex.I * ((lam * z : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((wavenumber lam / (2 * z)) * ‖r - r'‖ ^ 2 : ℝ) : ℂ)) := by
  unfold paraxialFresnelKernel; rfl

@[simp, grind =]
theorem paraxialFresnelKernel_apply (z lam : ℝ) (r r' : Plane2D) :
    paraxialFresnelKernel z lam r r' =
      (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) /
          (Complex.I * ((lam * z : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((wavenumber lam / (2 * z)) * ‖r - r'‖ ^ 2 : ℝ) : ℂ)) := by
  unfold paraxialFresnelKernel; rfl

/-- Pointwise paraxial Fresnel propagation operator
`(P_z U)(r) = ∫ h_paraxial(r, r', z, λ) U(r') dr'`. -/
def paraxialPropOp (z lam : ℝ) (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  ∫ r', paraxialFresnelKernel z lam r r' * U r'

/-- Unfolding identity for `paraxialPropOp`. -/
theorem paraxialPropOp_def (z lam : ℝ) (U : Plane2D → ℂ) :
    paraxialPropOp z lam U = fun r ↦ ∫ r', paraxialFresnelKernel z lam r r' * U r' := by
  unfold paraxialPropOp; rfl

@[simp, grind =]
theorem paraxialPropOp_apply (z lam : ℝ) (U : Plane2D → ℂ) (r : Plane2D) :
    paraxialPropOp z lam U r = ∫ r', paraxialFresnelKernel z lam r r' * U r' := by
  unfold paraxialPropOp; rfl

/-- Exact algebraic reduction of `paraxialPropOp z lam` to the canonical two-dimensional Fresnel
integral operator `MeasureTheory.fresnelIntegralOp2D (π / (λ z))`. -/
theorem paraxialPropOp_eq_fresnelIntegralOp2D {z lam : ℝ} (hz : z ≠ 0) (hlam : lam ≠ 0)
    (U : Plane2D → ℂ) (r : Plane2D) :
    paraxialPropOp z lam U r =
      (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) /
          (Complex.I * ((lam * z : ℝ) : ℂ))) *
        MeasureTheory.fresnelIntegralOp2D (Real.pi / (lam * z)) U r := by
  rw [paraxialPropOp_apply, MeasureTheory.fresnelIntegralOp2D_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  rw [paraxialFresnelKernel_apply, MeasureTheory.fresnelIntegralKernel2D_apply, mul_assoc]
  congr 2
  have harg : wavenumber lam / (2 * z) = Real.pi / (lam * z) := by
    rw [wavenumber_apply]
    field_simp [hz, hlam]
  rw [harg]

/-- Unitary `L²(ℝ²; ℂ)` paraxial Fresnel propagation operator
`exp(i k z) • Lp.fresnelMultiplierCLM (π λ z)`. -/
def paraxialPropCLM (z lam : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) →L[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
    MeasureTheory.Lp.fresnelMultiplierCLM (Real.pi * lam * z)

/-- Unfolding identity for `paraxialPropCLM`. -/
theorem paraxialPropCLM_def (z lam : ℝ) :
    paraxialPropCLM z lam =
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
        MeasureTheory.Lp.fresnelMultiplierCLM (Real.pi * lam * z) := by
  unfold paraxialPropCLM; rfl

@[simp, grind =]
theorem paraxialPropCLM_apply (z lam : ℝ) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    paraxialPropCLM z lam u =
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
        MeasureTheory.Lp.fresnelMultiplierCLM (Real.pi * lam * z) u := by
  unfold paraxialPropCLM; rfl

/-- Norm preservation `‖paraxialPropCLM z lam u‖ = ‖u‖` on `L²(ℝ²; ℂ)`. -/
theorem norm_paraxialPropCLM_apply (z lam : ℝ) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    ‖paraxialPropCLM z lam u‖ = ‖u‖ := by
  rw [paraxialPropCLM_apply, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
    MeasureTheory.Lp.norm_fresnelMultiplierCLM_apply]

/-- Inner-product preservation for `paraxialPropCLM` on `L²(ℝ²; ℂ)`. -/
theorem inner_paraxialPropCLM_apply (z lam : ℝ) (u v : Lp ℂ 2 (volume : Measure Plane2D)) :
    inner ℂ (paraxialPropCLM z lam u) (paraxialPropCLM z lam v) = inner ℂ u v := by
  rw [paraxialPropCLM_apply, paraxialPropCLM_apply, inner_smul_left, inner_smul_right,
    MeasureTheory.Lp.inner_fresnelMultiplierCLM_apply, ← mul_assoc]
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj', mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    simp
  rw [hunit, one_mul]

private lemma paraxialPropLIE_left_inv (z lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    Complex.exp (-Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
        (MeasureTheory.Lp.fresnelMultiplierLIE (Real.pi * lam * z)).symm
          (paraxialPropCLM z lam u) = u := by
  rw [paraxialPropCLM_apply, map_smul, smul_smul, ← Complex.exp_add]
  have hzero : -Complex.I * ((wavenumber lam * z : ℝ) : ℂ) +
      Complex.I * ((wavenumber lam * z : ℝ) : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_smul]
  exact (MeasureTheory.Lp.fresnelMultiplierLIE (Real.pi * lam * z)).symm_apply_apply u

private lemma paraxialPropLIE_right_inv (z lam : ℝ)
    (v : Lp ℂ 2 (volume : Measure Plane2D)) :
    paraxialPropCLM z lam
        (Complex.exp (-Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
          (MeasureTheory.Lp.fresnelMultiplierLIE (Real.pi * lam * z)).symm v) = v := by
  rw [map_smul, paraxialPropCLM_apply, smul_comm,
    ← MeasureTheory.Lp.fresnelMultiplierLIE_apply,
    (MeasureTheory.Lp.fresnelMultiplierLIE (Real.pi * lam * z)).apply_symm_apply,
    smul_smul, ← Complex.exp_add]
  have hzero : Complex.I * ((wavenumber lam * z : ℝ) : ℂ) +
      -Complex.I * ((wavenumber lam * z : ℝ) : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_smul]

/-- Unitary linear isometry equivalence on `L²(ℝ²; ℂ)` induced by `paraxialPropCLM z lam`. -/
def paraxialPropLIE (z lam : ℝ) :
    Lp ℂ 2 (volume : Measure Plane2D) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Plane2D) where
  toLinearMap := (paraxialPropCLM z lam).toLinearMap
  invFun v := Complex.exp (-Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) •
    (MeasureTheory.Lp.fresnelMultiplierLIE (Real.pi * lam * z)).symm v
  left_inv := paraxialPropLIE_left_inv z lam
  right_inv := paraxialPropLIE_right_inv z lam
  norm_map' := norm_paraxialPropCLM_apply z lam

@[simp]
theorem paraxialPropLIE_apply (z lam : ℝ) (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    paraxialPropLIE z lam u = paraxialPropCLM z lam u := by
  unfold paraxialPropLIE; rfl

/-- Pointwise-to-`L²` paraxial Fresnel bridge: for `z > 0`, `λ > 0`, and
`U ∈ L¹(ℝ²; ℂ) ∩ L²(ℝ²; ℂ)`, `paraxialPropCLM z lam (hU₂.toLp U)` agrees Lebesgue-almost
everywhere with the pointwise Fresnel integral `paraxialPropOp z lam U`. -/
theorem coeFn_paraxialPropCLM_toLp {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    {U : Plane2D → ℂ} (hU₁ : Integrable U) (hU₂ : MemLp U 2) :
    (⇑(paraxialPropCLM z lam (hU₂.toLp U)) : Plane2D → ℂ) =ᵐ[volume]
      paraxialPropOp z lam U := by
  have hα : 0 < Real.pi / (lam * z) := div_pos Real.pi_pos (mul_pos hlam hz)
  have hbridge := MeasureTheory.fresnelIntegralOp2D_ae_eq_fresnelMultiplierCLM hα hU₁ hU₂
  have hc : Real.pi ^ 2 / (Real.pi / (lam * z)) = Real.pi * lam * z := by
    field_simp [Real.pi_ne_zero, hlam.ne', hz.ne']
  have hden : Real.pi / (Real.pi / (lam * z)) = lam * z := by
    field_simp [Real.pi_ne_zero, hlam.ne', hz.ne']
  rw [paraxialPropCLM_apply, ← hc]
  filter_upwards [Lp.coeFn_smul (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)))
      (MeasureTheory.Lp.fresnelMultiplierCLM (Real.pi ^ 2 / (Real.pi / (lam * z))) (hU₂.toLp U)),
    hbridge] with r hsmul hbr
  rw [hsmul, Pi.smul_apply, smul_eq_mul, ← hbr, hden,
    paraxialPropOp_eq_fresnelIntegralOp2D hz.ne' hlam.ne' U r]
  ring

/-- Exact three-dimensional spherical-wave propagation kernel
`h_exact(r_d, r_s, λ) = (1 / (i λ ‖r_d - r_s‖)) * exp(i k ‖r_d - r_s‖)`. -/
def exactPropKernel (lam : ℝ) (r_d r_s : Space3D) : ℂ :=
  (1 / (Complex.I * ((lam * ‖r_d - r_s‖ : ℝ) : ℂ))) *
    Complex.exp (Complex.I * ((wavenumber lam * ‖r_d - r_s‖ : ℝ) : ℂ))

/-- Unfolding identity for `exactPropKernel`. -/
theorem exactPropKernel_def (lam : ℝ) :
    exactPropKernel lam = fun r_d r_s ↦
      (1 / (Complex.I * ((lam * ‖r_d - r_s‖ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((wavenumber lam * ‖r_d - r_s‖ : ℝ) : ℂ)) := by
  unfold exactPropKernel; rfl

@[simp, grind =]
theorem exactPropKernel_apply (lam : ℝ) (r_d r_s : Space3D) :
    exactPropKernel lam r_d r_s =
      (1 / (Complex.I * ((lam * ‖r_d - r_s‖ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((wavenumber lam * ‖r_d - r_s‖ : ℝ) : ℂ)) := by
  unfold exactPropKernel; rfl

/-- Inverse-distance modulus law `‖exactPropKernel lam r_d r_s‖ = 1 / (λ * ‖r_d - r_s‖)` for
`λ > 0` and distinct spatial points `r_d ≠ r_s`. -/
theorem norm_exactPropKernel {lam : ℝ} (hlam : 0 < lam) {r_d r_s : Space3D} (hne : r_d ≠ r_s) :
    ‖exactPropKernel lam r_d r_s‖ = 1 / (lam * ‖r_d - r_s‖) := by
  have hd : 0 < ‖r_d - r_s‖ := norm_sub_pos_iff.mpr hne
  rw [exactPropKernel_apply, norm_mul, mul_comm Complex.I ((wavenumber lam * ‖r_d - r_s‖ : ℝ) : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_pos hlam hd).le]

/-- Curved-surface propagation integral `(P U)(r_d) = ∫ h_exact(r_d, r_s, λ) U(r_s) dμ_S(r_s)`
with respect to a surface area measure `μ_S` on `ℝ³`. -/
def curvedSurfacePropOp (μ_S : Measure Space3D) (lam : ℝ) (U : Space3D → ℂ) (r_d : Space3D) : ℂ :=
  ∫ r_s, exactPropKernel lam r_d r_s * U r_s ∂μ_S

/-- Unfolding identity for `curvedSurfacePropOp`. -/
theorem curvedSurfacePropOp_def (μ_S : Measure Space3D) (lam : ℝ) (U : Space3D → ℂ) :
    curvedSurfacePropOp μ_S lam U =
      fun r_d ↦ ∫ r_s, exactPropKernel lam r_d r_s * U r_s ∂μ_S := by
  unfold curvedSurfacePropOp; rfl

@[simp, grind =]
theorem curvedSurfacePropOp_apply (μ_S : Measure Space3D) (lam : ℝ) (U : Space3D → ℂ)
    (r_d : Space3D) :
    curvedSurfacePropOp μ_S lam U r_d = ∫ r_s, exactPropKernel lam r_d r_s * U r_s ∂μ_S := by
  unfold curvedSurfacePropOp; rfl

/-- Four-point planar mutual-coherence propagation integral
`Γ_d(r₁, r₂) = ∫ ∫ conj(h(r₁, r₁')) h(r₂, r₂') Γ_S(r₁', r₂') dr₂' dr₁'`. -/
def propagatedMutualCoherence (h Γ_S : Plane2D → Plane2D → ℂ) (r₁ r₂ : Plane2D) : ℂ :=
  ∫ r₁', ∫ r₂', starRingEnd ℂ (h r₁ r₁') * h r₂ r₂' * Γ_S r₁' r₂'

/-- Unfolding identity for `propagatedMutualCoherence`. -/
theorem propagatedMutualCoherence_def (h Γ_S : Plane2D → Plane2D → ℂ) :
    propagatedMutualCoherence h Γ_S =
      fun r₁ r₂ ↦ ∫ r₁', ∫ r₂', starRingEnd ℂ (h r₁ r₁') * h r₂ r₂' * Γ_S r₁' r₂' := by
  unfold propagatedMutualCoherence; rfl

@[simp, grind =]
theorem propagatedMutualCoherence_apply (h Γ_S : Plane2D → Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    propagatedMutualCoherence h Γ_S r₁ r₂ =
      ∫ r₁', ∫ r₂', starRingEnd ℂ (h r₁ r₁') * h r₂ r₂' * Γ_S r₁' r₂' := by
  unfold propagatedMutualCoherence; rfl

/-- Four-point curved-surface mutual-coherence propagation integral over surface area measure
`μ_S`. -/
def curvedPropagatedMutualCoherence (μ_S : Measure Space3D) (lam : ℝ)
    (Γ_S : Space3D → Space3D → ℂ) (r_d1 r_d2 : Space3D) : ℂ :=
  ∫ r_s1, ∫ r_s2,
    starRingEnd ℂ (exactPropKernel lam r_d1 r_s1) * exactPropKernel lam r_d2 r_s2 *
      Γ_S r_s1 r_s2 ∂μ_S ∂μ_S

/-- Unfolding identity for `curvedPropagatedMutualCoherence`. -/
theorem curvedPropagatedMutualCoherence_def (μ_S : Measure Space3D) (lam : ℝ)
    (Γ_S : Space3D → Space3D → ℂ) :
    curvedPropagatedMutualCoherence μ_S lam Γ_S = fun r_d1 r_d2 ↦
      ∫ r_s1, ∫ r_s2,
        starRingEnd ℂ (exactPropKernel lam r_d1 r_s1) * exactPropKernel lam r_d2 r_s2 *
          Γ_S r_s1 r_s2 ∂μ_S ∂μ_S := by
  unfold curvedPropagatedMutualCoherence; rfl

@[simp, grind =]
theorem curvedPropagatedMutualCoherence_apply (μ_S : Measure Space3D) (lam : ℝ)
    (Γ_S : Space3D → Space3D → ℂ) (r_d1 r_d2 : Space3D) :
    curvedPropagatedMutualCoherence μ_S lam Γ_S r_d1 r_d2 =
      ∫ r_s1, ∫ r_s2,
        starRingEnd ℂ (exactPropKernel lam r_d1 r_s1) * exactPropKernel lam r_d2 r_s2 *
          Γ_S r_s1 r_s2 ∂μ_S ∂μ_S := by
  unfold curvedPropagatedMutualCoherence; rfl

/-! ### Combined Formulation and Spatial Filtering Theory -/

/-- Combined total coherence kernel `K_tot(r, r') = ∫ h(r, r'') K_S(r'', r') dr''`. -/
def totalCoherenceKernel (h K_S : Plane2D → Plane2D → ℂ) (r r' : Plane2D) : ℂ :=
  ∫ r'', h r r'' * K_S r'' r'

/-- Unfolding identity for `totalCoherenceKernel`. -/
theorem totalCoherenceKernel_def (h K_S : Plane2D → Plane2D → ℂ) :
    totalCoherenceKernel h K_S = fun r r' ↦ ∫ r'', h r r'' * K_S r'' r' := by
  unfold totalCoherenceKernel; rfl

@[simp, grind =]
theorem totalCoherenceKernel_apply (h K_S : Plane2D → Plane2D → ℂ) (r r' : Plane2D) :
    totalCoherenceKernel h K_S r r' = ∫ r'', h r r'' * K_S r'' r' := by
  unfold totalCoherenceKernel; rfl

/-- Total coherence integral operator `(C_tot U)(r) = ∫ K_tot(r, r') U(r') dr'`. -/
def totalCoherenceOp (h K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  ∫ r', totalCoherenceKernel h K_S r r' * U r'

/-- Unfolding identity for `totalCoherenceOp`. -/
theorem totalCoherenceOp_def (h K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) :
    totalCoherenceOp h K_S U = fun r ↦ ∫ r', totalCoherenceKernel h K_S r r' * U r' := by
  unfold totalCoherenceOp; rfl

@[simp, grind =]
theorem totalCoherenceOp_apply (h K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D) :
    totalCoherenceOp h K_S U r = ∫ r', totalCoherenceKernel h K_S r r' * U r' := by
  unfold totalCoherenceOp; rfl

/-- Fubini associativity of sequential surface encoding followed by integral propagation:
`∫ r'', h(r, r'') * (C_S U)(r'') = (C_tot U)(r)` whenever `(r'', r') ↦ h(r, r'') K_S(r'', r') U(r')`
is integrable on `ℝ² × ℝ²`. -/
theorem integral_comp_surfaceCoherenceOp_eq_totalCoherenceOp
    (h K_S : Plane2D → Plane2D → ℂ) (U : Plane2D → ℂ) (r : Plane2D)
    (hint : Integrable (fun p : Plane2D × Plane2D ↦ h r p.1 * K_S p.1 p.2 * U p.2)) :
    (∫ r'', h r r'' * surfaceCoherenceOp K_S U r'') = totalCoherenceOp h K_S U r := by
  have h1 : (∫ r'', h r r'' * surfaceCoherenceOp K_S U r'') =
      ∫ r'', ∫ r', h r r'' * K_S r'' r' * U r' := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r'' ↦ ?_)
    dsimp only
    rw [surfaceCoherenceOp_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ by dsimp only; ring)
  have h2 : totalCoherenceOp h K_S U r = ∫ r', ∫ r'', h r r'' * K_S r'' r' * U r' := by
    rw [totalCoherenceOp_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
    dsimp only
    rw [totalCoherenceKernel_apply, ← integral_mul_const]
  rw [h1, h2, integral_integral_swap hint]

/-- Combined `L²(ℝ²; ℂ)` operator `C_tot = P_z ∘ C_S` for a stationary integrable surface kernel
`k_S` followed by unitary paraxial Fresnel propagation `paraxialPropCLM z lam`. -/
def stationaryTotalCLM (z lam : ℝ) (k_S : Plane2D → ℂ) (hk_S : Integrable k_S) :
    Lp ℂ 2 (volume : Measure Plane2D) →L[ℂ] Lp ℂ 2 (volume : Measure Plane2D) :=
  (paraxialPropCLM z lam).comp (stationarySurfaceCLM k_S hk_S)

/-- Unfolding identity for `stationaryTotalCLM`. -/
theorem stationaryTotalCLM_def (z lam : ℝ) (k_S : Plane2D → ℂ) (hk_S : Integrable k_S) :
    stationaryTotalCLM z lam k_S hk_S =
      (paraxialPropCLM z lam).comp (stationarySurfaceCLM k_S hk_S) := by
  unfold stationaryTotalCLM; rfl

@[simp, grind =]
theorem stationaryTotalCLM_apply (z lam : ℝ) (k_S : Plane2D → ℂ) (hk_S : Integrable k_S)
    (u : Lp ℂ 2 (volume : Measure Plane2D)) :
    stationaryTotalCLM z lam k_S hk_S u =
      paraxialPropCLM z lam (stationarySurfaceCLM k_S hk_S u) := by
  unfold stationaryTotalCLM; rfl

/-- Spatial-filtering convolution theorem for `stationarySurfaceOp`:
`𝓕 (stationarySurfaceOp k_S U) ν = 𝓕 k_S ν * 𝓕 U ν` for `k_S, U ∈ L¹(ℝ²; ℂ)`. -/
theorem fourier_stationarySurfaceOp {k_S U : Plane2D → ℂ}
    (hk_S : Integrable k_S) (hU : Integrable U) (ν : Plane2D) :
    𝓕 (stationarySurfaceOp k_S U) ν = 𝓕 k_S ν * 𝓕 U ν := by
  rw [stationarySurfaceOp_def, MeasureTheory.kernelConvOp_eq_convolution,
    Real.fourier_mul_convolution_eq hk_S hU ν]

/-- Spatial-filtering convolution theorem for the translation-invariant combined kernel:
when `h(r, r'') = h₀(r - r'')` and `K_S(r'', r') = k_S(r'' - r')` with `h₀, k_S ∈ L¹(ℝ²; ℂ)`,
`totalCoherenceKernel` depends only on `r - r'` and its Fourier transform factors as
`𝓕 h₀ ν * 𝓕 k_S ν`. -/
theorem fourier_totalCoherenceKernel_stationary {h₀ k_S : Plane2D → ℂ}
    (hh₀ : Integrable h₀) (hk_S : Integrable k_S) (ν : Plane2D) :
    𝓕 (fun r ↦ totalCoherenceKernel (fun x y ↦ h₀ (x - y)) (fun x y ↦ k_S (x - y)) r 0) ν =
      𝓕 h₀ ν * 𝓕 k_S ν := by
  have heq : (fun r ↦ totalCoherenceKernel (fun x y ↦ h₀ (x - y))
      (fun x y ↦ k_S (x - y)) r 0) = MeasureTheory.kernelConvOp h₀ k_S := by
    ext r
    simp [totalCoherenceKernel_apply, MeasureTheory.kernelConvOp_apply]
  rw [heq, MeasureTheory.kernelConvOp_eq_convolution,
    Real.fourier_mul_convolution_eq hh₀ hk_S ν]

/-! ### Admissible Coherence Kernels and Polychromatic Superposition -/

/-- An admissible spatial coherence kernel `K : ℝ² → ℝ² → ℂ` with positive coherence length `ρ_c`
satisfies Hermiticity, continuous quadratic-form positive semidefiniteness, unit diagonal
normalization `K(r, r) = 1`, and radial spectral scaling `K(r, r') = f(‖r - r'‖ / ρ_c)`. -/
def IsAdmissibleCoherenceKernel (K : Plane2D → Plane2D → ℂ) (ρ_c : ℝ) : Prop :=
  0 < ρ_c ∧
    (∀ r r', K r r' = starRingEnd ℂ (K r' r)) ∧
    (∀ ψ : Plane2D → ℂ, Integrable ψ →
      0 ≤ (∫ r, ∫ r', starRingEnd ℂ (ψ r) * K r r' * ψ r').re ∧
        (∫ r, ∫ r', starRingEnd ℂ (ψ r) * K r r' * ψ r').im = 0) ∧
    (∀ r, K r r = 1) ∧
    (∃ f : ℝ → ℂ, ∀ r r', K r r' = f (‖r - r'‖ / ρ_c))

/-- Unfolding equivalence for `IsAdmissibleCoherenceKernel`. -/
@[simp, grind =]
theorem isAdmissibleCoherenceKernel_iff (K : Plane2D → Plane2D → ℂ) (ρ_c : ℝ) :
    IsAdmissibleCoherenceKernel K ρ_c ↔
      0 < ρ_c ∧
        (∀ r r', K r r' = starRingEnd ℂ (K r' r)) ∧
        (∀ ψ : Plane2D → ℂ, Integrable ψ →
          0 ≤ (∫ r, ∫ r', starRingEnd ℂ (ψ r) * K r r' * ψ r').re ∧
            (∫ r, ∫ r', starRingEnd ℂ (ψ r) * K r r' * ψ r').im = 0) ∧
        (∀ r, K r r = 1) ∧
        (∃ f : ℝ → ℂ, ∀ r r', K r r' = f (‖r - r'‖ / ρ_c)) := by
  unfold IsAdmissibleCoherenceKernel; rfl

/-- Gaussian surface coherence kernel `K_S(r, r') = exp(-‖r - r'‖² / (2 ρ_c²))`. -/
def gaussianCoherenceKernel (ρ_c : ℝ) (r r' : Plane2D) : ℂ :=
  Complex.exp (-(((‖r - r'‖ ^ 2 / (2 * ρ_c ^ 2) : ℝ)) : ℂ))

/-- Unfolding identity for `gaussianCoherenceKernel`. -/
theorem gaussianCoherenceKernel_def (ρ_c : ℝ) :
    gaussianCoherenceKernel ρ_c = fun r r' ↦
      Complex.exp (-(((‖r - r'‖ ^ 2 / (2 * ρ_c ^ 2) : ℝ)) : ℂ)) := by
  unfold gaussianCoherenceKernel; rfl

@[simp, grind =]
theorem gaussianCoherenceKernel_apply (ρ_c : ℝ) (r r' : Plane2D) :
    gaussianCoherenceKernel ρ_c r r' =
      Complex.exp (-(((‖r - r'‖ ^ 2 / (2 * ρ_c ^ 2) : ℝ)) : ℂ)) := by
  unfold gaussianCoherenceKernel; rfl

/-- Identification of `gaussianCoherenceKernel ρ_c` as the Bochner--Fourier coherence kernel of a
strictly positive integrable two-dimensional Gaussian spectral density. -/
theorem gaussianCoherenceKernel_eq_fourierSpectrumKernel {ρ_c : ℝ} (hρ : 0 < ρ_c)
    (r r' : Plane2D) :
    gaussianCoherenceKernel ρ_c r r' =
      MeasureTheory.fourierSpectrumKernel
        (fun ξ : Plane2D ↦ (MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) ξ).re)
        r r' := by
  have hε : (1 / (2 * Real.pi * ρ_c) : ℝ) ≠ 0 := by positivity
  have hcast : (fun ξ : Plane2D ↦
      (((MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) ξ).re : ℝ) : ℂ)) =
      MeasureTheory.unitGaussian2D (1 / (2 * Real.pi * ρ_c)) := by
    ext ξ
    rw [MeasureTheory.unitGaussian2D_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [MeasureTheory.fourierSpectrumKernel_apply, hcast,
    MeasureTheory.fourier_unitGaussian2D hε (r - r'), gaussianCoherenceKernel_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, hρ.ne']

/-- For every `ρ_c > 0`, `gaussianCoherenceKernel ρ_c` is an admissible coherence kernel. -/
theorem isAdmissibleCoherenceKernel_gaussianCoherenceKernel {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    IsAdmissibleCoherenceKernel (gaussianCoherenceKernel ρ_c) ρ_c := by
  rw [isAdmissibleCoherenceKernel_iff]
  let ε : ℝ := 1 / (2 * Real.pi * ρ_c)
  let g : Plane2D → ℝ := fun ξ ↦ (MeasureTheory.unitGaussian2D ε ξ).re
  have hg_int : Integrable g := (MeasureTheory.integrable_unitGaussian2D ε).re
  have hg_nonneg : ∀ ξ : Plane2D, 0 ≤ g ξ := fun ξ ↦ by
    change 0 ≤ (MeasureTheory.unitGaussian2D ε ξ).re
    rw [MeasureTheory.unitGaussian2D_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  refine ⟨hρ, ?_, ?_, ?_, ?_⟩
  · intro r r'
    rw [gaussianCoherenceKernel_eq_fourierSpectrumKernel hρ,
      gaussianCoherenceKernel_eq_fourierSpectrumKernel hρ]
    exact (MeasureTheory.fourierSpectrumKernel_hermitian hg_int r r').symm
  · intro ψ hψ
    have heq : (∫ r, ∫ r', starRingEnd ℂ (ψ r) * gaussianCoherenceKernel ρ_c r r' * ψ r') =
        ∫ r, ∫ r', starRingEnd ℂ (ψ r) * MeasureTheory.fourierSpectrumKernel g r r' * ψ r' := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun r' ↦ ?_)
      dsimp only [g, ε]
      rw [gaussianCoherenceKernel_eq_fourierSpectrumKernel hρ]
    rw [heq]
    exact ⟨MeasureTheory.re_integral_conj_mul_fourierSpectrumKernel_nonneg hg_int hg_nonneg hψ,
      MeasureTheory.im_integral_conj_mul_fourierSpectrumKernel_eq_zero hg_int hψ⟩
  · intro r
    simp [gaussianCoherenceKernel_apply]
  · refine ⟨fun t ↦ Complex.exp (-(((t ^ 2 / 2 : ℝ)) : ℂ)), fun r r' ↦ ?_⟩
    rw [gaussianCoherenceKernel_apply]
    congr 2
    push_cast
    field_simp [hρ.ne']

/-- Polychromatic coherence operator `(C_poly U)(r) = ∫ W(λ) (C_tot(λ) U)(r) dλ` integrating
monochromatic total coherence operators against spectral weight `W`. -/
def polychromaticCoherenceOp (W : ℝ → ℂ) (C_tot : ℝ → (Plane2D → ℂ) → Plane2D → ℂ)
    (U : Plane2D → ℂ) (r : Plane2D) : ℂ :=
  ∫ lam, W lam * C_tot lam U r

/-- Unfolding identity for `polychromaticCoherenceOp`. -/
theorem polychromaticCoherenceOp_def (W : ℝ → ℂ) (C_tot : ℝ → (Plane2D → ℂ) → Plane2D → ℂ)
    (U : Plane2D → ℂ) :
    polychromaticCoherenceOp W C_tot U = fun r ↦ ∫ lam, W lam * C_tot lam U r := by
  unfold polychromaticCoherenceOp; rfl

@[simp, grind =]
theorem polychromaticCoherenceOp_apply (W : ℝ → ℂ) (C_tot : ℝ → (Plane2D → ℂ) → Plane2D → ℂ)
    (U : Plane2D → ℂ) (r : Plane2D) :
    polychromaticCoherenceOp W C_tot U r = ∫ lam, W lam * C_tot lam U r := by
  unfold polychromaticCoherenceOp; rfl

end Papers.arxiv_2505_17754
